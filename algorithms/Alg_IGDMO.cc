#include "Alg_IGDMO.h"
#include <algorithm>    // std::max

extern "C" {
#include "moocore_nd.h"
}

#include "local_bounds.hpp"
using local_bounds::BoundSet;
using local_bounds::Point;
using local_bounds::Objective;

using namespace openwbo;
//using namespace NSPACE;
using NSPACE::toLit;

//#define __DEBUG__


/************************************************************************************************
 //
 // Utils for model management
 //
 ************************************************************************************************/ 

/*_________________________________________________________________________________________________
  |
  |  saveModel : (currentModel : vec<lbool>&)  ->  [void]
  |  
  |  Description:
  |		 
  |    Saves the current model found by the SAT solver.
  |
  |  Pre-conditions:
  |    * Assumes that 'nbInitialVariables' has been initialized.
  |    * Assumes that 'currentModel' is not empty.
  |
  |  Post-conditions:
  |    * 'model' is updated to the current model.
  |    * 'nbSatisfiable' is increased by 1.
  |
  |________________________________________________________________________________________________@*/
void IGDMO::saveModel(vec<lbool> &currentModel){
  //assert (n_initial_vars != 0);
  assert (currentModel.size() != 0);
  
  model.clear();
  // Only store the value of the variables that belong to the original MaxSAT formula.
  for (int i = 0; i < maxsat_formula->nVars(); i++){
    model.push(currentModel[i]);
  }
  
  nbSatisfiable++;
}


/*******************************************************************************************
 //
 // IGDMO search
 //
 *******************************************************************************************/ 



// Call to the SAT solver...

lbool IGDMO::solve() {
  nbSatCalls++;  
#ifdef SIMP
  return ((SimpSolver*)solver)->solveLimited(assumptions);
#else
  return solver->solveLimited(assumptions);
#endif
}



void IGDMO::search_MO() {

    answerType = _UNKNOWN_;
    solver = buildSolverMO();  
    bool resform = checkSatisfiability();
        
	// If the problem is SAT, then encode the objective function(s)
    if (resform) {
        updateMOEncoding();
    }
    updateStats();

    if (resform) {
        printf("c search\n");
        IGDSearchMO();
    }
    else
        printf("c No more solutions!\n");
    printf("c Done searching\n");
    
    if (nondom.size() > 0)
        answerType = _OPTIMUM_;
    else
        answerType = _UNSATISFIABLE_;
 
    printAnswer(answerType);
    exit(answerType);
    
}



void IGDMO::blockNonDominatingRegion(uint64_t * objix, int nObj, Lit tmpLit) {
    vec<Lit> d_cl;
    vec<Lit> r_cl;
    r_cl.push(tmpLit);
    for (int di = 0; di < nObj; di++) {
        int j = objix[di];
        if (j > 0) {
            int jmax = objRootLits[di].size()-1;
            int ji = j < jmax ? j+1 : jmax; // FIXME +1 to ensure pareto compliance?
            d_cl.push(tmpLit);
            d_cl.push(objRootLits[di][ji].second);
            r_cl.push(objRootLits[di][j].second);
            solver->addClause(d_cl);
            blockedPointsTotal++;
            d_cl.clear();
//                 printf("block z%d\n", var(objRootLits[di][j].second)+1);
#ifdef __DEBUG__
            printf("c block non dominating region %d [%lu][var: %d]\n", di, objRootLits[di][j].first, var(objRootLits[di][j].second));
#endif
        }
    }
    solver->addClause(r_cl);
    blockedPointsTotal++;
}



void IGDMO::blockDominatedRegion(uint64_t * objix, int nObj) {
    vec<Lit> d_cl;
    std::vector<uint32_t> point;
    for (int di = 0; di < nObj; di++) {
        int j = objix[di];
        if (j > 0) {
            d_cl.push(objRootLits[di][j].second);
//                 printf("block z%d\n", var(objRootLits[di][j].second)+1);
#ifdef __DEBUG__
            point.push_back(objRootLits[di][j].first);
            printf("c block region %d [%lu][var: %d]\n", di, objRootLits[di][j].first, var(objRootLits[di][j].second));
#endif
        }
    }
    solver->addClause(d_cl);
    blockedPointsTotal++;
#ifdef __DEBUG__
    point.push_back(0);
    blockedPoints.push_back(point);
#endif
    //totalPoints++; same/nearly same as ncalls in stats
    
}



uint64_t IGDMO::igdDistance(int ri, const uint64_t * objv, int nObj) {
    uint64_t dist = 0;
    std::vector<uint64_t> refPoint = refPoints[ri];
    for (int di = 0; di < nObj; di++) {
        if (objv[di] > refPoint[di]) {
            uint64_t dif = objv[di] - refPoint[di];
            dist += dif * dif;
        }
    }
#ifdef __DEBUG__
    printf("c igd distance to ref point %d: %lu\n", ri, dist);
#endif
    return dist;
}



void IGDMO::initializeDistances(const uint64_t * objv, uint64_t * objix, int nObj) {
    uint64_t dist;
    std::shared_ptr<uint64_t[]> point(new uint64_t[nObj]);
    std::copy(objv, objv + nObj, point.get());
    std::pair<uint64_t, double> dists;
    if (ignoreDistUS)
        saveEfficientSol(solver->model, objv);

    /*bestPoints.reserve(refPoints.size());
    bestDistances.reserve(refPoints.size());
    boxPoints.reserve(refPoints.size());*/
    for (size_t ri = 0; ri < refPoints.size(); ri++) {
        if (!ignoreDistUS)
            saveEfficientSol(solver->model, objv);
        dist = igdDistance(ri, objv, nObj);
        dists = {dist, std::sqrt(dist)};
        bestPoints.push_back(point);
        bestDistances.push_back(dists);
        for (int di = 0; di < nObj; di++) {
            boxPoints.push_back(static_cast<double>(refPoints[ri][di] + std::floor(getDistances(ri).second + 1)));
        }
        curveInts.push_back(0);
        curveUpdate.push_back(true);
    }
}



void IGDMO::updateDistances(const uint64_t * objv, uint64_t * objix, int nObj) {
    uint64_t dist;
    std::shared_ptr<uint64_t[]> point(new uint64_t[nObj]);
    std::copy(objv, objv + nObj, point.get());
    std::pair<uint64_t, double> dists;
    bool unblocked = false;

    if (dynamicRefPoints || ignoreDistUS)
        saveEfficientSol(solver->model, objv, true);

    for (size_t ri = r_first; ri < refPoints.size(); ri++) { // TODO Could change this to ri = r_first, but would barely improve times
        dist = igdDistance(ri, objv, nObj);
        if (dynamicRefPoints && dist == 0) {
            updateRefPoints2D(nObj);

#ifdef __DEBUG__
            printf("c found point with distance 0 for ref point %zu, updating reference points\n", ri);
            for (size_t rj = 0; rj < refPoints.size(); rj++) {
                printf("c ref point %zu: (", rj);
                for (int di = 0; di < nObj; di++)
                    printf("%s%lu", di == 0 ? "" : ", ", refPoints[rj][di]);
                printf(") ");
                printf(" best point: (");
                for (int di = 0; di < nObj; di++)
                    printf("%s%lu", di == 0 ? "" : ", ", bestPoints[rj][di]);
                printf(") ");
                printf(" distance^2 = %lu\n", bestDistances[rj].first);
            }
#endif

            break;
        }
        if (dist >= getDistances(ri).first && !iterative && checkUnblocked(ri, objv, nObj))
            unblocked = true;
        if (dist < bestDistances[ri].first || checkDominance(ri, objv, nObj)) {
            if (dist < getDistances(ri).first)
                curveUpdate[ri] = true;
            if (!dynamicRefPoints && !ignoreDistUS) // Saves only best point per reference point
                updateEfficientSol(solver->model, objv, ri);
            dists = {dist, std::sqrt(dist)};
            bestPoints[ri] = point;
            bestDistances[ri] = dists;
            for (int di = 0; di < nObj; di++) {
                boxPoints[ri * nObj + di] = static_cast<double>(refPoints[ri][di] + std::floor(getDistances(ri).second + 1));
            }
        }
    }

    if (iterative)
        unblocked = checkUnblocked(r_first, objv, nObj);

    if (unblocked) unblockedPoints++;
}



std::pair<uint64_t, double> IGDMO::getDistances(int ri) {
    std::pair<uint64_t, double> dists = bestDistances[ri];
    if (!ignoreDistUS && igdUnsatSat && dists.first > distUS.first)
        return distUS;
    else
        return dists;
}



bool IGDMO::checkUnblocked(int ri, const uint64_t * objv, int nObj) {
    for (int di = 0; di < nObj; di++) {
        if (objv[di] < refPoints[ri][di] || objv[di] > refPoints[ri][di] + std::ceil(getDistances(ri).second))
            return false;
    }
#ifdef __DEBUG__
    printf("c unblocked point found for ref point %d\n", ri);
#endif
    return true;
}



bool IGDMO::checkDominance(int ri, const uint64_t * objv, int nObj) {
    for (int di = 0; di < nObj; di++) {
        if (objv[di] > bestPoints[ri][di])
            return false;
    }
    return true;
}



bool IGDMO::checkDistances() {
    for (size_t i = 0; i < bestDistances.size(); i++) {
        if (bestDistances[i].first > 0)
            return false;
    }
    return true;
}



bool IGDMO::checkDistancesUS() {
    if (igdUnsatSat) {
        for (size_t i = r_first; i < r_last; i++) {
            if (bestDistances[i].first > distUS.first) {
                return false;
            }
        }
    }
    return true;
}



// General blocking function + find limits first
void IGDMO::findLimBlockRegion(int nObj, Lit tmpLit) {
    if (nObj == 2) {
        findObjRootLimX();
        findObjRootLimY();
        blockCurves2D(nObj, tmpLit);
    }
    else {
        findObjRootLimD(nObj);
        blockRegion(nObj, tmpLit);
    }
}



// General blocking function that calls a more specific one
void IGDMO::blockRegion(int nObj, Lit tmpLit) {
    if (iterative)
        blockRegionItr(nObj, tmpLit);
    else
        blockRegionSim(nObj, tmpLit);
}



// Block regions iteratively (one reference point at a time)
void IGDMO::blockRegionItr(int nObj, Lit tmpLit) {
    double startTime = cpuTime();
    double endTime;
    vec<Lit> d_cl;
    uint64_t objv;
    Lit objvLit;
    std::vector<uint32_t> point;
    for (int di = 0; di < nObj; di++) {
        d_cl.push(tmpLit);
        objv = static_cast<uint64_t>(refPoints[r_first][di] + std::floor(getDistances(r_first).second + 1));
        objvLit = findObjRootLitMap(objv, di);
        if (objvLit == lit_Error) {
            d_cl.clear();
            continue;
        }
        d_cl.push(objvLit);
        solver->addClause(d_cl);
        blockedPointsTotal++;
        d_cl.clear();
//#ifdef __DEBUG__
            //point.push_back(objRootLits[di][j].first); fix later for debugging
            //printf("c block region %d [%lu][var: %d]\n", di, objRootLits[di][j].first, var(objRootLits[di][j].second));
//#endif
    }
#ifdef __DEBUG__
    //fix later for debugging, incorrect (empty rn)
    point.push_back(0);
    blockedPoints.push_back(point);
#endif
    endTime = cpuTime();
    igdmotimes[0].first++;
    igdmotimes[0].second += (endTime - startTime);
}



// Block regions simultaneously (local nadir points)
void IGDMO::blockRegionSim(int nObj, Lit tmpLit, double eps) {
    double startTime = cpuTime();
    double endTime;
    vec<Lit> d_cl;
    bool addClause;
    std::vector<unsigned char> maskND(refPoints.size(), 0);
    double boundCoordinate;
    uint64_t objv;
    Lit objvLit;
#ifdef __DEBUG__
    std::vector<uint32_t> point(nObj, 0);
    point.push_back(r_first);

    printf("c edges\n");
    for (size_t ri = 0; ri < refPoints.size(); ri++) {
        printf("c point %lu: (", ri);
        for (int di = 0; di < nObj; di++) {
            if (di > 0) printf(", ");
            printf("%f", boxPoints[ri * nObj + di]);
        }
        printf(")\n");
    }
#endif

    // filter dominated points
    size_t n_nd = moocore_nondominated_mask_all_same(
        boxPoints.data(), // flattened array
        refPoints.size(),
        nObj,
        1, // maximise
        maskND.data()
    );

#ifdef __DEBUG__
    printf("c dominated mask points: %lu\n", n_nd);
    for (size_t ri = 0; ri < refPoints.size(); ri++) {
        printf("c point %lu -> %s\n", ri, maskND[ri] ? "ok" : "filter");
    }
    printf("c filtered points\n");
    for (size_t ri = 0; ri < refPoints.size(); ri++) {
        if (!maskND[ri]) continue;
        printf("c box point %lu: (", ri);
        for (int di = 0; di < nObj; di++) {
            if (di > 0) printf(", ");
            printf("%f", boxPoints[ri * nObj + di]);
        }
        printf(")\n");
    }
#endif

    // initialize bounds
    std::vector<double> ideal(nObj, 0.0);
    BoundSet<double, Objective::MAXIMIZE> bounds(ideal);

    for (size_t ri = 0; ri < refPoints.size(); ri++) {
        if (!maskND[ri]) continue;
        std::vector<double> point(nObj);
        for (int di = 0; di < nObj; di++)
            point[di] = boxPoints[ri * nObj + di];
        bounds.update_re(Point<double>("p", point));
    }

#ifdef __DEBUG__
    printf("c total lower bounds: %lu\n", bounds.bounds().size());
#endif

    // process bounds
    for (const auto& b : bounds.bounds()) {
#ifdef __DEBUG__
        printf("c bound coordinates: (");
#endif
        d_cl.push(tmpLit);
        bool addClause = false;

        for (int di = 0; di < nObj; di++) {
#ifdef __DEBUG__
            printf("%lu", static_cast<uint64_t>(std::ceil(b.coordinates[di]-eps)));
            if (di < nObj - 1) printf(", ");
#endif
            double boundCoordinate = b.coordinates[di];
            if (!std::isfinite(boundCoordinate) || boundCoordinate <= 0) continue;

            objv = static_cast<uint64_t>(std::ceil(boundCoordinate-eps));
            objvLit = findObjRootLitMap(objv, di);
            if (objvLit == lit_Error) {
                addClause = false;
                break;
            }

            d_cl.push(objvLit);
            addClause = true;
        }
#ifdef __DEBUG__
        printf(")\n");
#endif
        if (addClause) solver->addClause(d_cl);
        blockedPointsTotal++;
        d_cl.clear();
    }

    endTime = cpuTime();
    igdmotimes[0].first++;
    igdmotimes[0].second += (endTime - startTime);
}



// Not used anymore/old
void IGDMO::blockCurves2D(int nObj, Lit tmpLit) {
    double startTime = cpuTime();
    double endTime;
    int step, nsteps, rj;
    uint64_t x, y, x_max, x_int, x_mid;
    bool last_point = false;
    vec<Lit> d_cl;
    
    step = 1;
    nsteps = nrpointspr+1;
    x = refPoints[r_first][0];
    y = getObjvParetoCompliant(r_first, 1);
    x_max = getObjvParetoCompliant(r_last-1, 0);
    if (x_max >= objRootLits[0].back().first) // quickfix for problem that happened when generating initial reference sets
        x_max = objRootLits[0].back().first;
    x_int = 0;
    x_mid = 0;

    // First point
    if (curveUpdate[r_first] || iterative) {
        updateObjRootLimY(y);
        y = objRootLits[1][y_lim].first;
        d_cl.push(tmpLit);
        d_cl.push(objRootLits[1][y_lim].second);
        solver->addClause(d_cl);
        blockedPointsTotal++;
        d_cl.clear();
#ifdef __DEBUG__
        blockedPoints.push_back({0, static_cast<uint32_t>(y), r_first});
        printf("c block (0, %lu)\n", y);
#endif
    }

    xi_lim = x_lim;
    yi_lim = y_lim;

    for (size_t ri = r_first; ri < r_last; ri++) {

        if (ri < r_last - 1) {
            if (!curveUpdate[ri] && !curveUpdate[ri+1]) {
                x = curveInts[ri];
                continue;
            }
            x_mid = 0;
            x_int = curveIntersection2D(ri, ri+1, nObj);
            if (x_int == 0)
                continue;
            if (x == x_int) {
                curveInts[ri] = x_int;
                curveUpdate[ri] = false;
                continue;
            }
            if (curveUpdate[ri] && !curveUpdate[ri+1] && curveInts[ri] > x_int) {
                x_mid = x_int;
                x_int = curveInts[ri];
            }
            else if (!curveUpdate[ri] && curveUpdate[ri+1] && curveInts[ri] <= x_int) {
                x = curveInts[ri];
                if (x == x_int)
                    continue;
            }
#ifdef __DEBUG__
            printf("c approx curve ref points (%zu, %zu) x %lu x_int %lu x_int_old %lu x_mid %lu update ri %d update ri+1 %d\n", ri, ri+1, x, x_int, curveInts[ri], x_mid, static_cast<int>(curveUpdate[ri]), static_cast<int>(curveUpdate[ri+1]));
#endif
        }
        else {
            if (!curveUpdate[ri])
                continue;
            last_point = true;
            x_int = x_max;
        }

        if (nsteps > 0)
            step = std::ceil(static_cast<double>(x_mid == 0 ? x_int - x : x_mid - x) / nsteps);

        x_int = x_int < x_max ? x_int : x_max; // quickfix, should never happen except with bad reference sets

        while (x < x_int) {
            // Find x value in objRootLits
            xi_lim = findObjRootLit(x, 0, xi_lim);
            x = objRootLits[0][xi_lim].first;

            // Calculate and block respective y value
            rj = (x < x_mid || x_mid == 0) ? ri : ri + 1;
            y = blockCurvePoint2D(rj, x, y, tmpLit);

            // Update x value
            if (x < refPoints[rj][0])
                x = refPoints[rj][0];
            else if (x_mid != 0 && x < x_mid && x + step >= x_mid) {
                x = x_mid;
                if (nsteps > 0)
                    step = std::ceil(static_cast<double>(curveInts[ri+1] - x_mid) / nsteps);
            }
            else
                x += step;
        }

        if (x > x_int)
            x = x_int;

        if (x_mid == 0)
            curveInts[ri] = x_int;
        else
            curveInts[ri] = x_mid;
    }

    // Last point
    if (last_point) {
        xi_lim = findObjRootLit(x_max, 0, xi_lim);
        x = objRootLits[0][xi_lim].first;
        d_cl.push(tmpLit);
        d_cl.push(objRootLits[0][xi_lim].second);
        solver->addClause(d_cl);
        blockedPointsTotal++;
        d_cl.clear();
#ifdef __DEBUG__
        blockedPoints.push_back({static_cast<uint32_t>(x), 0, static_cast<uint32_t>(r_last-1)});
        printf("c block (%lu, 0)\n", x);
#endif
    }

#ifdef __DEBUG__
    saveCurrentDistances(nObj);
#endif

    endTime = cpuTime();
    igdmotimes[0].first++;
    igdmotimes[0].second += (endTime - startTime);
}



// This ensures pareto compliance only when necessary, to block as many points as possible
uint64_t IGDMO::getObjvParetoCompliant(int ri, int di) {
    std::pair<uint64_t, double> dists = getDistances(ri);
    uint64_t objv = refPoints[ri][di];
    if (dynamicRefPoints)
        objv += static_cast<uint64_t>(std::floor(dists.second + 1)); // +1 to ensure pareto compliance
    else {
        objv += static_cast<uint64_t>(std::ceil(dists.second));
        if (bestPoints[ri][di] == objv && dists.second == std::ceil(dists.second) && (!igdUnsatSat || bestDistances[ri].first <= distUS.first))
            objv++;
    }
    return objv;
}



uint64_t IGDMO::blockCurvePoint2D(int ri, uint64_t x, uint64_t last_y, Lit tmpLit) {
    uint64_t y;
    uint64_t r_x = refPoints[ri][0];
    uint64_t r_y = refPoints[ri][1];
    std::pair<uint64_t, double> dists = getDistances(ri);

    // Calculate respective y value
    if (x < r_x)
        y = getObjvParetoCompliant(ri, 1);
    else if (x == r_x)
        y = r_y + static_cast<uint64_t>(std::ceil(dists.second));
    else
        y = r_y + static_cast<uint64_t>(std::ceil(std::sqrt(dists.first - (x - r_x) * (x - r_x))));

    // Find y value in objRootLits
    yi_lim = findObjRootLitInv(y, 1, yi_lim);
    y = objRootLits[1][yi_lim].first;

    // Add clause if y value changed
    if (y < last_y) {
        last_y = y;
        vec<Lit> d_cl;
        d_cl.push(tmpLit);
        d_cl.push(objRootLits[0][xi_lim].second);
        d_cl.push(objRootLits[1][yi_lim].second);
        solver->addClause(d_cl);
        blockedPointsTotal++;
        curveUpdate[ri] = false;
#ifdef __DEBUG__
        blockedPoints.push_back({static_cast<uint32_t>(x), static_cast<uint32_t>(y), static_cast<uint32_t>(ri)});
        printf("c block (%lu, %lu)\n", x, y);
#endif
    }

    return last_y;
}



uint64_t IGDMO::curveIntersection2D(int ri, int rj, int nObj, double eps) {
    std::vector<uint64_t> ref_i = refPoints[ri];
    std::vector<uint64_t> ref_j = refPoints[rj];
    std::pair<uint64_t, double> dist_i = getDistances(ri);
    std::pair<uint64_t, double> dist_j = getDistances(rj);
    double x, y, dif;
    uint64_t x_int = 0;
    int64_t dx = ref_j[0] - ref_i[0];
    int64_t dy = ref_j[1] - ref_i[1];
    uint64_t dist = dx * dx + dy * dy;
    double dist_sqrt = std::sqrt(dist);

    // Curve-curve intersection
    if (dist_sqrt <= dist_i.second + dist_j.second &&
        dist_sqrt >= (dist_i.second > dist_j.second ? dist_i.second - dist_j.second : dist_j.second - dist_i.second)) {
        
        double a = (dist_i.first - static_cast<double>(dist_j.first) + dist) / (2*dist_sqrt);
        double h = std::sqrt(std::max(0.0, dist_i.first - a*a));

        double x = ref_i[0] + a * (dx) / dist_sqrt;
        double y = ref_i[1] + a * (dy) / dist_sqrt;

        double rx = - dy * (h / dist_sqrt);
        double ry = dx * (h / dist_sqrt);

        // Possible intersections
        double p1[2] = {x - rx, y - ry};
        double p2[2] = {x + rx, y + ry};

        bool p1_valid = validateIntersection(p1, ri, rj, nObj);
        bool p2_valid = validateIntersection(p2, ri, rj, nObj);
#ifdef __DEBUG__
        printf("c curve intersection (possible points): p = (%f, %f) or (%f, %f)\n", p1[0], p1[1], p2[0], p2[1]);
#endif
        if (p1_valid && !p2_valid && p1[0] <= p2[0])
            return static_cast<uint64_t>(std::ceil(p1[0] - eps));
        if (p2_valid)
            return static_cast<uint64_t>(std::ceil(p2[0] - eps));
    }

    // Line-line intersection
    if (ref_i[0] + dist_i.second <= ref_j[0] && ref_j[1] + dist_j.second <= ref_i[1]) {
        if (ref_j[1] + dist_j.second == ref_i[1])
            x_int = ref_i[0] + static_cast<uint64_t>(std::ceil(dist_i.second));
        else // ref_j[1] + dist_j.second < ref_i[1]
            x_int = getObjvParetoCompliant(ri, 0);
#ifdef __DEBUG__
        printf("c line-line intersection: ri = (%lu, %lu) rj = (%lu, %lu) x = %lu\n", ref_i[0], ref_i[1], ref_j[0], ref_j[1], x_int);
#endif        
        return x_int;
    }

    if (ref_i[0] + dist_i.second <= ref_j[0] + dist_j.second) {
        // Curve-line intersection
        y = ref_j[1] + dist_j.second;
        if (ref_i[1] < y && ref_i[1] + dist_i.second >= y) {
            dif = y - static_cast<double>(ref_i[1]);
            x = ref_i[0] + std::sqrt(dist_i.first - (dif * dif));
            if (ref_j[0] > x) {
#ifdef __DEBUG__
                printf("c curve-line intersection: x = %f y = %f\n", x, y);
#endif
                return static_cast<uint64_t>(std::ceil(x));
            }
        }
        // Line-curve intersection
        x = ref_i[0] + dist_i.second;
        if (ref_j[0] < x && ref_j[0] + dist_j.second >= x) {
            dif = x - static_cast<double>(ref_j[0]);
            y = ref_j[1] + std::sqrt(dist_j.first - (dif * dif));
            if (ref_i[1] > y) {
#ifdef __DEBUG__
                printf("c line-curve intersection: x = %f y = %f\n", x, y);
#endif
                x_int = getObjvParetoCompliant(ri, 0);
                return x_int;
            }
        }
    }

    return x_int; // No intersection found (0)
}



bool IGDMO::nearlyEqualLess(uint64_t ri, double pi, double eps) {
    return (pi < ri) && !(std::fabs(static_cast<double>(ri) - pi) < eps);
}



bool IGDMO::validateIntersection(double * p, int ri, int rj, int nObj) {
    for (int di = 0; di < nObj; di++) {
        if (nearlyEqualLess(refPoints[ri][di], p[di]) || nearlyEqualLess(refPoints[rj][di], p[di]))
            return false;
    }
    return true;
}



Lit IGDMO::findObjRootLitLinear(uint64_t objv, int di) {
    for (size_t j = 0; j < objRootLits[di].size(); j++) {
        if (objRootLits[di][j].first >= objv)
            return objRootLits[di][j].second;
    }
    return objRootLits[di].back().second;
}



// Useful functions for finding objv and limits in objRootLits to waste less time in large problems
Lit IGDMO::findObjRootLitMap(uint64_t objv, int di) {
    std::map<uint64_t, Lit>::iterator it = objRootLitsMap[di].lower_bound(objv);
    if (it == objRootLitsMap[di].end() || it->first < objv || var(it->second) == 0) return lit_Error;
#ifdef __DEBUG__
    printf("obj=%d requested=%lu returned=%lu var=%d\n", di, objv, it->first, var(it->second));
#endif
    return it->second;
}

// Old functions mostly used in 2 objectives
int IGDMO::findObjRootLit(uint64_t objv, int di, int lim) {
    for (size_t i = lim; i < objRootLits[di].size(); i++)
        if (objRootLits[di][i].first >= objv) return i;
    return objRootLits[di].size()-1;
}



int IGDMO::findObjRootLitInv(uint64_t objv, int di, int lim) {
    for (size_t i = lim; i > 1; i -= 1)
        if (objRootLits[di][i-1].first < objv) return i;
    return 0;
}



void IGDMO::findObjRootLimD(int nObj) {
    d_lims.clear();
    for (int di = 0; di < nObj; di++) {
        uint64_t objv = refPoints[r_first][di];
        int lim = findObjRootLit(objv, di, 0);
        d_lims.push_back(lim);
    }
}



void IGDMO::findObjRootLimX() {
    uint64_t x_min = refPoints[r_first][0];
    x_lim = findObjRootLit(x_min, 0, 1);
}



void IGDMO::findObjRootLimY() {
    uint64_t y_max = getObjvParetoCompliant(r_first, 1);
    y_lim = findObjRootLit(y_max, 1, 1);
}



void IGDMO::updateObjRootLimY(uint64_t y) {
    y_lim = findObjRootLitInv(y, 1, y_lim);
}



void IGDMO::saveCurrentDistances(int nObj) {
    std::vector<std::vector<uint32_t>> refDists;
    refDists.push_back(std::vector<uint32_t>{});
    for (size_t i = 0; i < refPoints.size(); i++) {
        std::vector<uint32_t> dists;
        for (int di = 0; di < nObj; di++) {
            dists.push_back(static_cast<uint32_t>(refPoints[i][di]));
        }
        dists.push_back(static_cast<uint32_t>(bestDistances[i].first));
        refDists.push_back(dists);
    }
    igdmostats.push_back(refDists);
    igdmostats.push_back(blockedPoints);
    blockedPoints.clear();
}



// Initial reference set when no file provided, helps find edges and/or closest point to origin first
void IGDMO::initializeRefPoints(int nObj) {
    // By default looks for edge points + closest point to origin if no kOut provided
    if (kOut <= 0)
        kOut = nObj + 1;
    std::vector<uint64_t> r0(nObj, 1);
    std::vector<uint64_t> r1(nObj, 2);
    if (kOut == 1)
        refPoints.push_back(r0);
    else if (nObj == 2) {
        // TODO Could be a bit better by replacing the 0s with objRootLits[i][1].first
        // Would need to check if objRootLits[i].size() > 1, and r0/r1 would also not be as simple
        std::vector<uint64_t> rxMin = {0, objRootLits[1][objRootLits[1].size()-1].first};
        std::vector<uint64_t> ryMin = {objRootLits[0][objRootLits[0].size()-1].first, 0};
        if (kOut == 2) {
            refPoints.push_back(rxMin);
            refPoints.push_back(ryMin);
        }
        else {
            refPoints.push_back(rxMin);
            refPoints.push_back(r1);
            refPoints.push_back(ryMin);
        }
    }
    else {
        // Some default behaviour nObj > 2 but not properly implemented or tested
        for (int di = 0; di < nObj; di++) {
            refPoints.push_back(r0);
            refPoints[di][di] = objRootLits[di][objRootLits[di].size()-1].first;
        }
        if (kOut >= nObj + 1)
            refPoints.push_back(r1);
    }
    if (!iterative) {
        r_first = 0;
        r_last = refPoints.size();
    }
}


// Generates a reference set based on the current nondominated points found (2 objectives only)
void IGDMO::generateRefPoints2D(int nObj) {
    double startTime = cpuTime();
    double endTime;
    std::vector<uint64_t> refPoint;
    std::vector<uint64_t*> path = nondom;
    std::sort(path.begin(), path.end(), [](const uint64_t* a, const uint64_t* b) { return a[0] < b[0]; });
    std::shared_ptr<uint64_t[]> point;
    uint64_t distIGD;
    std::pair<uint64_t, double> distsIGD;
    
    // First point
    refPoint = std::vector<uint64_t>(path.front(), path.front() + nObj);
    for (int di = 0; di < nObj; di++) {
        if (refPoint[di] > 0)
            refPoint[di]--;
    }
    refPoints.push_back(refPoint);

    point = std::shared_ptr<uint64_t[]>(new uint64_t[nObj]);
    std::copy(path.front(), path.front() + nObj, point.get());
    distIGD = igdDistance(refPoints.size() - 1, point.get(), nObj);
    distsIGD = {distIGD, std::sqrt(distIGD)};

    bestPoints.push_back(point);
    bestDistances.push_back(distsIGD);
    curveInts.push_back(0);
    curveUpdate.push_back(true);

    if (kOut == 1) {
        endTime = cpuTime();
        igdmotimes[1].first++;
        igdmotimes[1].second += (endTime - startTime);
        return;
    }

    // Intermediate points
    std::vector<double> dists;
    double step, dist, distTotal = 0.0;
    for (size_t i = 0; i < path.size() - 1; i++) {
        int64_t dx = path[i+1][0] - path[i][0];
        int64_t dy = path[i+1][1] - path[i][1];
        dist = std::sqrt(dx * dx + dy * dy);
        dists.push_back(dist);
        distTotal += dist;
    }

    step = distTotal / (kOut - 1);
    dist = 0.0;
    size_t dist_i = 0;

    for (int i = 1; i < kOut - 1; i++) {
        double dist_is = i * step;

        while (dist_i < dists.size() && dist_is - dist > dists[dist_i])
            dist += dists[dist_i++];

        if (dist_i >= dists.size())
            break;

        double t = (dist_is - dist) / dists[dist_i];

        uint64_t * p1 = path[dist_i];
        uint64_t * p2 = path[dist_i + 1];

        int64_t p_dx = p2[0] - p1[0];
        int64_t p_dy = p2[1] - p1[1];

        uint64_t x = static_cast<uint64_t>(std::ceil(p1[0] + t * p_dx));
        uint64_t y = static_cast<uint64_t>(std::ceil(p1[1] + t * p_dy));

        x = (x > 0) ? x - 1 : 0;
        y = (y > 0) ? y - 1 : 0;

        refPoints.push_back({x, y});
        findBestPoint(nObj);
    }

    // Last point
    refPoint = std::vector<uint64_t>(path.back(), path.back() + nObj);
    for (int di = 0; di < nObj; di++) {
        if (refPoint[di] > 0)
            refPoint[di]--;
    }
    refPoints.push_back(refPoint);

    point = std::shared_ptr<uint64_t[]>(new uint64_t[nObj]);
    std::copy(path.back(), path.back() + nObj, point.get());
    distIGD = igdDistance(refPoints.size() - 1, point.get(), nObj);
    distsIGD = {distIGD, std::sqrt(distIGD)};

    bestPoints.push_back(point);
    bestDistances.push_back(distsIGD);
    curveInts.push_back(0);
    curveUpdate.push_back(true);

    if (!iterative) {
        r_first = 0;
        r_last = refPoints.size();
    }

    endTime = cpuTime();
    igdmotimes[1].first++;
    igdmotimes[1].second += (endTime - startTime);
}



// Finds the bestPoint and bestDistance based on the nondominated point closest to the last reference point generated
void IGDMO::findBestPoint(int nObj) {
    int ni = 0;
    int ri = refPoints.size() - 1;
    uint64_t distIGD, distMIN = UINT64_MAX;

    for (size_t i = 0; i < nondom.size(); i++) {
        distIGD = igdDistance(ri, nondom[i], nObj);
        if (distIGD < distMIN) {
            distMIN = distIGD;
            ni = i;
        }
        // Should never happen in the context in which it's used
        if (distMIN == 0) break;
    }

    std::shared_ptr<uint64_t[]> point(new uint64_t[nObj]);
    std::copy(nondom[ni], nondom[ni] + nObj, point.get());
    std::pair<uint64_t, double> distsIGD = {distMIN, std::sqrt(distMIN)};

    bestPoints.push_back(point);
    bestDistances.push_back(distsIGD);
    curveInts.push_back(0);
    curveUpdate.push_back(true);
}



// Updates the intermediate points of the reference set based on nondom
void IGDMO::updateRefPoints2D(int nObj) {
    double startTime = cpuTime();
    double endTime;
    std::vector<uint64_t> refPoint;
    std::vector<uint64_t*> path = nondom;
    std::sort(path.begin(), path.end(), [](const uint64_t* a, const uint64_t* b) { return a[0] < b[0]; });

    /* Code in this comment is never needed since we always find edge points at the start
    // Adding this makes it work for generic starting reference sets, however not finding edges won't ensure full coverage
    // First point
    std::shared_ptr<uint64_t[]> point;
    uint64_t distIGD;
    std::pair<uint64_t, double> distsIGD;
    refPoint = std::vector<uint64_t>(path.front(), path.front() + static_cast<size_t>(nObj));
    for (int di = 0; di < nObj; di++) {
        if (refPoint[di] > 0)
            refPoint[di]--;
    }

    if (refPoints.front() != refPoint) {
        refPoints.front() = refPoint;

        point = std::shared_ptr<uint64_t[]>(new uint64_t[nObj]);
        std::copy(path.front(), path.front() + nObj, point.get());
        distIGD = igdDistance(0, point.get(), nObj);
        distsIGD = {distIGD, std::sqrt(distIGD)};

        bestPoints.front() = point;
        bestDistances.front() = distsIGD;
    }
    */
    
    curveInts.front() = 0;
    curveUpdate.front() = true;

    // Intermediate points
    size_t ri = 1;
    std::vector<double> dists;
    double step, dist, distTotal = 0.0;
    for (size_t i = 0; i < path.size() - 1; i++) {
        int64_t dx = path[i+1][0] - path[i][0];
        int64_t dy = path[i+1][1] - path[i][1];
        dist = std::sqrt(dx * dx + dy * dy);
        dists.push_back(dist);
        distTotal += dist;
    }

    step = distTotal / (kOut - 1);
    dist = 0.0;
    size_t dist_i = 0;

    for (int i = 1; i < kOut - 1; i++) {
        double dist_is = i * step;

        while (dist_i < dists.size() && dist_is - dist > dists[dist_i])
            dist += dists[dist_i++];

        if (dist_i >= dists.size())
            break;

        double t = (dist_is - dist) / dists[dist_i];

        uint64_t * p1 = path[dist_i];
        uint64_t * p2 = path[dist_i + 1];

        int64_t p_dx = p2[0] - p1[0];
        int64_t p_dy = p2[1] - p1[1];

        uint64_t x = static_cast<uint64_t>(std::ceil(p1[0] + t * p_dx));
        uint64_t y = static_cast<uint64_t>(std::ceil(p1[1] + t * p_dy));

        x = (x > 0) ? x - 1 : 0;
        y = (y > 0) ? y - 1 : 0;

        refPoint = {x, y};
        if (refPoints[ri] != refPoint) {
            refPoints[ri] = refPoint;
            updateBestPoint(ri, nObj);
        }
        curveInts[ri] = 0;
        curveUpdate[ri] = true;
        ri++;
    }

    curveInts.back() = 0;
    curveUpdate.back() = true;
    updatedRefPoints = true;

    /* Code in this comment not needed for the same reason as first point
    // Last point
    refPoint = std::vector<uint64_t>(path.back(), path.back() + static_cast<size_t>(nObj));
    for (int di = 0; di < nObj; di++) {
        if (refPoint[di] > 0)
            refPoint[di]--;
    }

    if (refPoints.back() != refPoint) {
        refPoints.back() = refPoint;

        point = std::shared_ptr<uint64_t[]>(new uint64_t[nObj]);
        std::copy(path.back(), path.back() + nObj, point.get());
        distIGD = igdDistance(refPoints.size() - 1, point.get(), nObj);
        distsIGD = {distIGD, std::sqrt(distIGD)};

        bestPoints.back() = point;
        bestDistances.back() = distsIGD;
    }
    */

    endTime = cpuTime();
    igdmotimes[1].first++;
    igdmotimes[1].second += (endTime - startTime);
}



// Updates bestPoint and bestDistance based on closest point in nondom to reference point ri
void IGDMO::updateBestPoint(size_t ri, int nObj) {
    int ni = 0;
    uint64_t distIGD, distMIN = UINT64_MAX;

    for (size_t i = 0; i < nondom.size(); i++) {
        distIGD = igdDistance(ri, nondom[i], nObj);
        if (distIGD < distMIN) {
            distMIN = distIGD;
            ni = i;
        }
        // Should never happen in the context in which it's used
        if (distMIN == 0) break;
    }

    std::shared_ptr<uint64_t[]> point(new uint64_t[nObj]);
    std::copy(nondom[ni], nondom[ni] + nObj, point.get());
    std::pair<uint64_t, double> distsIGD = {distMIN, std::sqrt(distMIN)};

    bestPoints[ri] = point;
    bestDistances[ri] = distsIGD;
}



void IGDMO::activateLit(Lit lit) {
    vec<Lit> d_cl;
    d_cl.push(lit);
    solver->addClause(d_cl);
}



bool IGDMO::IGDSearchMO() {
#ifdef __DEBUG__
    printf("c IGDSearchMO\n");
#endif
    lbool res = l_True;
    Lit blockLit;

    assumptions.clear();
    addAssumptMOFormulation();

    // Time stats for some relevant functions
    for (int i = 0; i < 2; i++) {
        igdmotimes.push_back({0, 0.0});
    }
    double runtime = cpuTime();
  
    //uint64_t costModel = _maxWeight;
    int nObj = maxsat_formula->nObjFunctions();
    uint64_t objix[nObj];
    uint64_t objv[nObj];
    uint64_t ap_objv[nObj];
    bool terminate = false;

    // Iterative version
    if (iterative) {
        r_first = 0;
        r_last = 1;
    } else {
        r_first = 0;
        r_last = refPoints.size();
    }

    // Insist on finding a non-dominated point
    if (focusnd != 0) {
        blockLit = mkLit(solver->nVars(), false);
        newSATVariable(solver);
        assumptions.push(~blockLit);

        while (res == l_True) {
            evalModel(solver->model, objv, ap_objv);
            evalToIndex(ap_objv, objix);
            blockNonDominatingRegion(objix, nObj, blockLit);
            res = solve();
        }
        
        if (res == l_Undef) {
            printf("c Warn1: SAT Solver exit due to conflict budget.\n");
            return false;
        }

        assumptions.clear();
        activateLit(blockLit);
        focusnd--;
    }
    else {
        evalModel(solver->model, objv, ap_objv);
        evalToIndex(ap_objv, objix);
    }

    // If no reference set provided, generate an initial one of size kOut
    if (refPoints.size() == 0) {
        exit(-1);
        // TODO This could maybe be more efficient with an UnsatSat approach to find edge points
        ignoreDistUS = true;
        initializeRefPoints(nObj);
        initializeDistances(objv, objix, nObj);
        blockDominatedRegion(objix, nObj);
        blockLit = mkLit(solver->nVars(), false);
        newSATVariable(solver);
        assumptions.push(~blockLit);
        blockRegion(nObj, blockLit); //findLimBlockRegion(nObj, blockLit); //replaced with blockregion since limits are pointless now

        // Find closest points to initial reference set but using a blockLit
        while (!terminate) {
            res = solve();
            if (res == l_True) {
                answerType = _SATISFIABLE_;
                evalModel(solver->model, objv, ap_objv);
                evalToIndex(ap_objv, objix);
                updateDistances(objv, objix, nObj);
                blockDominatedRegion(objix, nObj);
                blockRegion(nObj, blockLit);
            }
            else if (res == l_Undef) {
                printf("c Warn1: SAT Solver exit due to conflict budget.\n");
                return false;
            }
            else {
                // TODO Could separate iterative on initial reference set from iterative on main loop
                if (!iterative)
                    terminate = true;
                else {
                    r_first++;
                    r_last++;
                    if (r_last > refPoints.size()) {
                        r_first = 0;
                        r_last = 1;
                        terminate = true;
                    }
                    else {
                        assumptions.clear();
                        activateLit(blockLit);
                        blockLit = mkLit(solver->nVars(), false);
                        newSATVariable(solver);
                        assumptions.push(~blockLit);
                        blockRegion(nObj, blockLit); //findLimBlockRegion(nObj, blockLit); // replaced with blockregion
                    }
                }
            }
        }
        assumptions.clear();
        activateLit(blockLit);
        ignoreDistUS = false;
        dynamicRefPoints = true;
        
        if (nObj == 2) {
            refPoints.clear();
            bestPoints.clear();
            bestDistances.clear();
            curveInts.clear();
            curveUpdate.clear();
            generateRefPoints2D(nObj);
        }

#ifdef __DEBUG__
        printf("c generated initial reference set of size %zu\n", refPoints.size());
        for (size_t ri = 0; ri < refPoints.size(); ri++) {
            printf("c ref point %zu: (", ri);
            for (int di = 0; di < nObj; di++) {
                printf("%lu", refPoints[ri][di]);
                if (di < nObj - 1) printf(", ");
            }
            printf(")\n");
        }
#endif

    }
    else {
        initializeDistances(objv, objix, nObj);
        blockDominatedRegion(objix, nObj);
    }

    blockLit = mkLit(solver->nVars(), false);
    newSATVariable(solver);
    assumptions.push(~blockLit);
    blockRegion(nObj, blockLit); //findLimBlockRegion(nObj, blockLit); //replaced with blockregion

    //solver->my_print();
    terminate = checkDistances();
    while(!terminate) {
        
        res = solve();
#ifdef __DEBUG__
        printf("c solved\n");
#endif
        if (res == l_Undef) {
            printf("c Warn1: SAT Solver exit due to conflict budget.\n");
            return false;
        }
        if (res == l_True) {
#ifdef __DEBUG__
            printf("c sat\n");
#endif
            saveModel(solver->model);

            answerType = _SATISFIABLE_;
            //solver->my_print();
                
            //eval
            evalModel(solver->model, objv, ap_objv);
            evalToIndex(ap_objv, objix);

#ifdef __DEBUG__
            printf("objv:");
            for (int di = 0; di < nObj; di++) {
                printf(" %lu", objv[di]);
            }
            printf("\nobjix:");
            for (int di = 0; di < nObj; di++) {
                printf(" %lu", objix[di]);
            }
            printf("\n");
#endif    
            printf("c o");
            for (int di = 0; di < nObj; di++) {
                printf(" %lu", objv[di]);
            }
            printf("\t[");
            for (int di = 0; di < nObj; di++) {
                printf(" %ld", objv[di]+maxsat_formula->getObjFunction(di)->_const);
            }
            printf("]\n");
            fflush(stdout);
            
            updateDistances(objv, objix, nObj);
            if (updatedRefPoints && dynamicRefPoints) {
                updatedRefPoints = false;
                /*if (nObj == 2)
                    findObjRootLimY();
                else
                    findObjRootLimD(nObj);*/ //to be removed later
                if (iterative) {
                    r_first = 0; // Could start from 1 instead but this is safer
                    r_last = 1;
                }
                else {
                    r_first = 0;
                    r_last = refPoints.size();
                }
                assumptions.clear();
                activateLit(blockLit);
                blockLit = mkLit(solver->nVars(), false);
                newSATVariable(solver);
                assumptions.push(~blockLit);
                // CAREFUL when resetting assumption, never re-initialize before resetting (i.e. Lit lit = reset(lit))
            }
            blockDominatedRegion(objix, nObj);
            blockRegion(nObj, blockLit);
            terminate = checkDistances();
            
        }
        else {
#ifdef __DEBUG__
            printf("c unsat\n");
#endif
            terminate = checkDistancesUS();

            if (!terminate) {
#ifdef __DEBUG__
                printf("c increasing distances by %lu\n", distUSInc);
#endif
                if (distUSInc == 0)
                    igdUnsatSat = false;
                else {
                    distUS.second += distUSInc;
                    distUS.first = distUS.second * distUS.second;
                }
                for (size_t ci = 0; ci < curveUpdate.size(); ci++) {
                    // FIXME maybe do this only for reference points where the reference point itself or one of the neighbours still has a "fake" distance
                    // FIXME2 did once but times were somehow worse... so reverted
                    curveUpdate[ci] = true;
                }
                /*if (nObj == 2)
                    findObjRootLimY();
                else
                    findObjRootLimD(nObj);*/ //temporarily removed, not needed anymore (old 2 objectives version needs this though)
                assumptions.clear();
                activateLit(blockLit);
                blockLit = mkLit(solver->nVars(), false);
                newSATVariable(solver);
                assumptions.push(~blockLit);
                blockRegion(nObj, blockLit);
            }
            else if (iterative) {
#ifdef __DEBUG__
                printf("c moving to next reference point(s)\n");
#endif
                r_first++;
                r_last++;
                if (r_last > refPoints.size()) {
                    r_first = 0;
                    r_last = 1;
                    terminate = true;
                }
                else {
                    assumptions.clear();
                    activateLit(blockLit);
                    blockLit = mkLit(solver->nVars(), false);
                    newSATVariable(solver);
                    assumptions.push(~blockLit);
                    blockRegion(nObj, blockLit); //findLimBlockRegion(nObj, blockLit); //replaced with blockregion
                    terminate = false;
                }
            }
        }
    }



    for (size_t i = 0; i < nondom.size(); i++) {
        printf("o");
        for (int di = 0; di < nObj; di++) {
            printf(" %ld", nondom[i][di]+maxsat_formula->getObjFunction(di)->_const);
        }
        printf("\n");
        fflush(stdout);
    }
    
    runtime = cpuTime();
    printf("c no more optimal solutions left (time: %.3f)\n", runtime - initialTime);
  
    assumptions.clear();
    activateLit(blockLit);
  
    if (nondom.size() == 0) {
        printf("c UNSAT\n");
        answerType = _UNSATISFIABLE_;
        return false;
    }
    else
        answerType = _OPTIMUM_;
    
    return true;
}

// ------------------------------------------------------------------- //
// ------------------------------------------------------------------- //



//fubs - function upper bounds (may be to restrictive and may exclude some opt sols)
void IGDMO::updateMOEncoding(){
    nreencodes++;
    if(enc_is_kp_based() || encoder.getPBEncoding() == _PB_GTE_ || encoder.getPBEncoding() == _PB_IGTE_){
        printf("c updateMOEncoding\n");
//         solver->my_print();
//         assumptions.clear();
        for(int i = 0; i < maxsat_formula->nObjFunctions(); i++){
    //             gtes.push(GTE());
//             printf("c %d needs reencoding? RHS: %lu, fubs: %lu\n", i, igtes[i].getRHS(), fubs[i]);
            if(enc_is_kp_based()){
                    
                if(objRootLits[i].size() > 0){
//                     objRootLits[i].clear();
                    printf("c clear encoding of obj. funct. %d\n", i);
                    if(enc_is_kp_based()){
//                         kps[i].clearedEncoding(solver); //TODO
                    }
                }
                
                printf("\nc encode (function %d upper bound: %lu)\n", i, fubs[i]);
                maxsat_formula->getObjFunction(i)->my_print(maxsat_formula->getIndexToName());
                
                wlit_mapt rootLits;
                if(maxsat_formula->getObjFunction(i)->_lits.size() >= 1){
                    if(enc_is_kp_based()){
                        //kps[i].setApproxRatio(solver, epsilon, approxMode); //remover? perguntar
//                         kps[i].setNameToIndex(maxsat_formula->getNameToIndex());
                        kps[i].encode(solver, maxsat_formula->getObjFunction(i)->_lits, maxsat_formula->getObjFunction(i)->_coeffs, fubs[i]);
                    }else if(encoder.getPBEncoding() == _PB_GTE_){
                        gtes[i].encode(solver, maxsat_formula->getObjFunction(i)->_lits, maxsat_formula->getObjFunction(i)->_coeffs, fubs[i]);
                    }
                    
                    if(enc_is_kp_based())
                        rootLits = kps[i].getRootLits();
                    else if(encoder.getPBEncoding() == _PB_GTE_)
                        rootLits = gtes[i].getRootLits();
                   
                }else{
                    rootLits.insert(wlit_pairt(maxsat_formula->getObjFunction(i)->_coeffs[0], maxsat_formula->getObjFunction(i)->_lits[0]));
                }
                    
                int o = 0;
                vec<Lit> clause;
                //order encoding (objRootLit == d <=> f(x) < d)
                if(enc_is_kp_based()){
                    objRootLits[i].clear();
                    wlit_mapt::iterator prev;
                    size_t j=0;
                    if(objRootLits[i].size() == 0){
                        objRootLits[i].push_back(std::pair<uint64_t, Lit>(kps[i].getMinimum(), toLit(0))); //sentinel
                    }
                    for (wlit_mapt::iterator rit = rootLits.begin(); rit != rootLits.end(); rit++, j++){
                        objRootLits[i].push_back(std::pair<uint64_t, Lit>(rit->first+1, rit->second));
                       
                            
                    }
                    if(objRootLits[i].back().first < fubs[i])
                        objRootLits[i].push_back(std::pair<uint64_t, Lit>(fubs[i], kps[i].getValRootLit(solver, fubs[i]-1)));
                    
                }else{
                    wlit_mapt::reverse_iterator prev;
                    //se x_d = 1, entao a sol tera de ser <= d
                    for (wlit_mapt::reverse_iterator rit = rootLits.rbegin(); rit != rootLits.rend(); rit++){
            //                 objRootLits[i].push_back(std::pair<uint64_t, Lit>(rit->first, rit->second));
        #ifdef __DEBUG__
                        printf("\t[%lu] ",rit->first);
                        if (sign(rit->second))
                            printf("~");
                        printf("y%d\n", var(rit->second)+1);
        #endif
                        if(o > 0){
                            clause.push(~prev->second);
                            clause.push(rit->second);
                            solver->addClause(clause);
                            clause.clear();
                        }
                        prev = rit;
                        o++;
                    }
                    
                    
        //             printf("Inverse literals:\n");
                    size_t j=0;
                    Lit p;
                    
                    if(objRootLits[i].size() == 0){
                        objRootLits[i].push_back(std::pair<uint64_t, Lit>(0, toLit(0))); //sentinel
                    }
                    
                    for (wlit_mapt::iterator rit = rootLits.begin(); rit != rootLits.end(); rit++, j++){
                        if(objRootLits[i].size() > j+1){
    //                         printf("Lit %lu %lu\n", rit->first, objRootLits[i][j+1].first);
                            p = objRootLits[i][j+1].second;
                        }else{
    //                         printf("Lit %lu\n", rit->first);
                            p = mkLit(solver->nVars(), false);
                        }
                        newSATVariable(solver);
                        //~p \/ ~rit->second
                        clause.push(~rit->second);
                        clause.push(~p);
                        solver->addClause(clause);
                        clause.clear();
                        //p \/ rit->second)
                        clause.push(rit->second);
                        clause.push(p);
                        solver->addClause(clause);
                        clause.clear();
        #ifdef __DEBUG__
                        printf("\t[%lu] ",rit->first);
                        printf("y%d - z%d\n", var(rit->second)+1, var(p)+1);
        #endif                
        //                 objRootLits[i].push_back(std::pair<uint64_t, Lit>(rit->first, rit->second));
                        if(objRootLits[i].size() <= j+1){
                            objRootLits[i].push_back(std::pair<uint64_t, Lit>(rit->first, p));
                        }
                    }
                }
                
            }
        }
        for (int i = 0; i < maxsat_formula->nObjFunctions(); i++) {
            objRootLitsMap[i].clear();
            for (size_t j = 0; j < objRootLits[i].size(); j++) {
                objRootLitsMap[i][objRootLits[i][j].first] = objRootLits[i][j].second;
            }
        }
    }
    
#ifdef __DEBUG__
  printRootLit(maxsat_formula->nObjFunctions());
#endif                
// exit(1);
}


//adiciona as assumptions, todas as variaveis de relaxacao associadas as funcoes objectivo
// (que, por exemplo, permitem desactivar o encoding)
void IGDMO::addAssumptMOFormulation(bool constraints_only, bool omitRHS){
//     printf("c addAssumptMOFormulation\n");

    if(enc_is_kp_based()){
        for(int i = 0; i < maxsat_formula->nObjFunctions(); i++){ 
            std::vector<Lit> assumpts;
                assumpts = kps[i].getAssumptions();
            for(size_t z = 0; z < assumpts.size(); z++){
                if(constraints_only)
                    assumptions.push(~assumpts[z]);
                else
                    assumptions.push(assumpts[z]);
            }
        }
        
    }
}



void IGDMO::printRootLit(int d){
    size_t maxvs = 5;
    for(int di = 0; di < d; di++){
        printf("c [IGDMO] printRootLit[%d] (%lu)\n", di, objRootLits[di].size());
//         printf("obj %d:", di);
        for(size_t i = 0; i < objRootLits[di].size(); i++){
            if(i < maxvs || i > objRootLits[di].size() - maxvs)
                printf(" [%lu] z%d", objRootLits[di][i].first, var(objRootLits[di][i].second)+1);
            else if (i == maxvs) printf(" ...");
        }
        printf("\n");
    }
}



void IGDMO::printRootLitModel(int d){
    printf("c [IGDMO] printRootLitModel\n");
    for(int di = 0; di < d; di++){
        size_t i = 0;
        printf("obj %d:", di);
        while(i < objRootLits[di].size()){
            if(solver->modelValue(var(objRootLits[di][i].second)) == l_True)
                printf(" [%lu] z%d", objRootLits[di][i].first, var(objRootLits[di][i].second));
            else
             printf(" [%lu] ~z%d", objRootLits[di][i].first, var(objRootLits[di][i].second));
            i++;
        }
        printf("\n");
    }
}



// Public search method
StatusCode IGDMO::search() {
    search_MO();
    printStats();
    printf("done\n");
    // Make sure the conflict budget is turned off.
    solver->budgetOff();  
  return answerType;
}



/************************************************************************************************
 //
 // Utils for printing
 //
 ************************************************************************************************/ 



void IGDMO::evalModel(vec<lbool> &currentModel, uint64_t * objv, uint64_t *ap_objv){
    Lit l;
    for(int di = 0; di < maxsat_formula->nObjFunctions(); di++){
        
        
        if(enc_is_kp_based() && kps[di].hasCreatedEncoding()){
            kps[di].evalModel(currentModel, objv, ap_objv, di);
        }else{
            objv[di] = 0;
            PBObjFunction * objf = maxsat_formula->getObjFunction(di);
            for(int i = 0; i < objf->_lits.size(); i++){
                l = objf->_lits[i];
                
                if ((sign(l) && currentModel[var(l)] == l_False) || 
                    (!sign(l) && currentModel[var(l)] == l_True)) {
                    objv[di] += objf->_coeffs[i];
    //                 printf(" %cx%d", (sign(l)) ? '-':' ', var(l)+1);
                }
            }
            ap_objv[di] = objv[di];
//         printf("\n");
        }
    }
}



void IGDMO::evalToIndex(uint64_t * objv, uint64_t * objix){
    
    for(int di = 0; di <  maxsat_formula->nObjFunctions(); di++){
        objix[di] = 0;
        size_t i = 1;
        while(i < objRootLits[di].size() && objv[di] >= objRootLits[di][i].first){
            objix[di] = i;
            i++;
        }
        
    }
}



// Prints the best satisfying model. Assumes that 'model' is not empty.
void IGDMO::printModel(){
  
  assert (model.size() != 0);
  
  printf("v ");
  for (int i = 0; i < model.size(); i++){
    if (model[i] == l_True) printf("%d ",i+1);
    else printf("%d ",-(i+1));
  }
  printf("\n");
}



/************************************************************************************************
 //
 // Other protected methods
 //
 ************************************************************************************************/ 



Solver *IGDMO::buildSolverMO() {

    printf("c [IGDMO] buildSolverMO -- nVars: %d nHard: %d nSoft: %d nPB: %d nObj: %d\n",
           maxsat_formula->nVars(), maxsat_formula->nHard(), maxsat_formula->nSoft(),
           maxsat_formula->nPB(), maxsat_formula->nObjFunctions());
    
  vec<bool> seen;
  seen.growTo(maxsat_formula->nVars(), false);

  Solver *S = newSATSolver();
  
  for (int i = 0; i < maxsat_formula->nVars(); i++)
    newSATVariable(S);
  
  for (int i = 0; i < maxsat_formula->nHard(); i++)
    S->addClause(maxsat_formula->getHardClause(i).clause);

  
  solver = S;
//   printf("c Encode PB constraints\n");

  for (int i = 0; i < maxsat_formula->nPB(); i++) {
    Encoder *enc = new Encoder(_INCREMENTAL_NONE_, encoding,
                               _AMO_LADDER_, pb_encoding); //AG

    assert(maxsat_formula->getPBConstraint(i)->_sign);

    enc->encodePB(S, maxsat_formula->getPBConstraint(i)->_lits,
                  maxsat_formula->getPBConstraint(i)->_coeffs,
                  maxsat_formula->getPBConstraint(i)->_rhs);
    delete enc;
  }

//   printf("c Encode cardinality constraints\n");
  for (int i = 0; i < maxsat_formula->nCard(); i++) {
//     Encoder *enc = new Encoder(_INCREMENTAL_NONE_, _CARD_MTOTALIZER_,
//                                _AMO_LADDER_, _PB_GTE_); //original
    Encoder *enc = new Encoder(_INCREMENTAL_NONE_, encoding,
                               _AMO_LADDER_, pb_encoding); //encoding

    if (maxsat_formula->getCardinalityConstraint(i)->_rhs == 1) {
      enc->encodeAMO(S, maxsat_formula->getCardinalityConstraint(i)->_lits);
    } else {
#ifdef __DEBUG__
      printf("c [IGDMO] buildSolverMO] encodeCardinality() constraint\n\t");
      maxsat_formula->getCardinalityConstraint(i)->my_print(maxsat_formula->getIndexToName());
#endif
      
      enc->encodeCardinality(S,
                             maxsat_formula->getCardinalityConstraint(i)->_lits,
                             maxsat_formula->getCardinalityConstraint(i)->_rhs);
    }

    delete enc;
  }

  vec<Lit> clause;
  
//   printf("c Encode soft constraints\n");
  for (int i = 0; i < maxsat_formula->nSoft(); i++) {
//       DPRINTF("c [Alg_LinearSU: rebuildSolver] add soft clause to SAT solver\n");
      
//     if (maxsat_formula->getSoftClause(i).weight < min_weight)
//       continue;

    clause.clear();
    maxsat_formula->getSoftClause(i).clause.copyTo(clause);

    for (int j = 0; j < maxsat_formula->getSoftClause(i).relaxation_vars.size();
         j++) {
      clause.push(maxsat_formula->getSoftClause(i).relaxation_vars[j]);
    }

    S->addClause(clause);
  }
  
//   printf("c Encode objective functions\n");
  int nObj = maxsat_formula->nObjFunctions();
  
  for(int di = 0; di < nObj; di++){ fubs[di] = 0; fubs_ix[di] = UINT64_MAX; }
  for(int di = 0; di < nObj; di++){ flbs[di] = 0; flbs_ix[di] = 0; }
  
  
  return S;
}



uint64_t IGDMO::getTighterUB(int di){
    
//     maxsat_formula->my_print();
    
    int n = maxsat_formula->nVars();
    PBObjFunction * objf = maxsat_formula->getObjFunction(di);
    
    uint64_t * coeffs = (uint64_t *) calloc(n, sizeof(uint64_t));
    bool * signs = (bool *) calloc(n, sizeof(bool));
    lbool * set = (lbool *) calloc(n, sizeof(lbool));
    int ix;
    std::map<int,int> var2ix; // map vars to indices (in case the vars in the objf are not consecutive
                              // and do not start in x1)
    int nix = 0;
    
    //obter as vars usadas na funcao obj, os seus coefs e sinais
    for(int j = 0; j < objf->_lits.size(); j++){
        //TODO: Contemplar o caso em que a funcao objectivo repete a var?
        ix = nix;
        var2ix[var(objf->_lits[j])] = ix;
        nix++;
        
        coeffs[ix] = objf->_coeffs[j];
        signs[ix] = sign(objf->_lits[j]); //sinal na funcao obj
        set[ix] = solver->value(objf->_lits[j]); //valor da variavel, true or false, ou nao foi definido
    }
    
    uint64_t maxc;
    int maxi;
    Lit maxl;
    Lit l;
    for(int i = 0; i < maxsat_formula->nCard(); i++){
        Card * c = maxsat_formula->getCardinalityConstraint(i);
        
//         printf("\n"); c->print();
        
        int64_t rhs = c->_rhs;
        
        //TODO: Adaptar o <= 1 para <= rhs (quando rhs > 1)
        if(rhs == 0){
            printf(" <= 0!\n");
        }else if(rhs == 1){
            int sel = 0;
            maxc = 0, maxi = -1;
            for(int j = 0; j < c->_lits.size(); j++){
                
                ix = var2ix[var(c->_lits[j])];
                l = c->_lits[j];
                
                if(solver->value(l) != l_Undef){
//                     printf("%d set in solver\n", ix);
                    sel++;
                    set[ix] = solver->value(l);
                }
                
                if(set[ix] == l_Undef){
//                     printf("%d not set yet\n", ix);
                    if(sel < rhs){
//                         printf("\tstill empty spaces\n");
                        if(sign(l) == signs[ix]){
                            if(coeffs[ix] > maxc){
                                if(maxi >= 0){
//                                     printf("\tmax is not %lu (ix: %d)\n", maxc, maxi);
                                    set[maxi] = (sign(maxl)) ? l_True : l_False;
                                    //tem de ter um valor tal que o lit l seja falso
                                }
                                maxc = coeffs[ix];
                                maxi = ix;
                                maxl = l;
//                                 printf("\tnew max: %lu (ix: %d)\n", maxc, ix);
                            }else{
                                set[ix] = (sign(l)) ? l_True : l_False;
                            }
                        }
                                
                    
                    }else{
                        set[ix] = (sign(l)) ? l_True : l_False;
                        //tem de ter um valor tal que o lit l seja falso
                    }
                }
            }
            
            if(maxi >= 0 && sel < rhs){
                set[maxi] = (!sign(maxl)) ? l_True : l_False;
                    //tem de ter um valor tal que o lit l seja verdadeiro
//                 printf("maxc: %lu (maxi: %d)\n", maxc, maxi);
                
            }
            
        }
//         printf("maxc, sum: %lu %lu\n", maxc, sum);
    }
    
    uint64_t fub = 0;
    
    int undef = 0;
    for(int j = 0; j < objf->_lits.size(); j++){
        
        ix = var2ix[var(objf->_lits[j])];
        
        if(set[ix] == l_Undef) undef++;
        
        if(set[ix] == l_Undef
            || (set[ix] == l_True)){
            
            fub += coeffs[ix];
//             printf("add %lu (%d)\n", coeffs[ix], ix);
        }
    }
#ifdef __DEBUG__
    printf("old, new fub: %lu %lu (undef: %d/%d)\n", maxsat_formula->getObjFunction(di)->getUB(), fub, undef, objf->_lits.size());
#endif
    
    free(coeffs);
    free(signs);
    free(set);
    
    return fub;
}



//encodes the objective functions only if there is, at least, one feasible solution (and return true)
bool IGDMO::checkSatisfiability(){
  printf("c [checkSatisfiability]\n");
//     solver->my_print();
    
  int nObj = maxsat_formula->nObjFunctions();

  uint64_t objv[nObj], ap_objv[nObj];
  
//   bool res = findNextMCS();
  printf("c first call to solver\n");
  
  assumptions.clear();
  bool constraints_only = true;
  addAssumptMOFormulation(constraints_only); //omit obj functions encoding (in case this is after a reencode)
  
  lbool res = solve();

  if(res != l_True)
      return false;
  evalModel(solver->model, objv, ap_objv);
  //saveEfficientSol(solver->model, objv, true);  
  printf("c oi"); for(int di = 0; di < nObj; di++) printf(" %lu", objv[di]); printf("\n");

  if(nreencodes == 0){
    for(int di = 0; di < nObj; di++) 
        fubs[di] = getTighterUB(di);
  }
  //before 12/2020
  //for(int di = 0; di < nObj; di++) fubs[di] = maxsat_formula->getObjFunction(di)->getUB();
    
  return true;
}



void IGDMO::updateStats(){
    printf("c lobjstats obj nvars, nclauses, nrootvars\n");
    int nev = 0, nec = 0, nerv = 0;
    runstats[_nencvars_] = 0;
    runstats[_nencclauses_] = 0;
    runstats[_nencrootvars_] = 0;
    runstats[_nreencodes_] = nreencodes;
        
    for(int i = 0; i < maxsat_formula->nObjFunctions(); i++){
        
        if(enc_is_kp_based())
            kps[i].getEncodeSizes(&nev, &nec, &nerv);
        else if(encoder.getPBEncoding() == _PB_GTE_)
            gtes[i].getEncodeSizes(&nev, &nec, &nerv);
        runstats[_nencvars_] += nev;
        runstats[_nencclauses_] += nec;
        runstats[_nencrootvars_] += nerv;
        printf("c objstats %d %d %d %d\n", i+1, nev, nec, nerv);
    }
}
