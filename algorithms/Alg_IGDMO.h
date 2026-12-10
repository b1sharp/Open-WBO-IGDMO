#ifndef IGDMO_h
#define IGDMO_h

#ifdef SIMP
#include "simp/SimpSolver.h"
#else
#include "core/Solver.h"
#endif

#include "../Encoder.h"
#include "../MaxSAT.h"
#include "utils/System.h"
#include <utility>
#include <map>
#include <set>
#include <vector>
#include <limits>

#define MAXDIM 10

namespace openwbo {
  
  class IGDMO : public MaxSAT {
    
  public:
    IGDMO(int verb = _VERBOSITY_MINIMAL_, int enc = _CARD_MTOTALIZER_, int pb = _PB_SWC_, int pbobjf = _PB_GTE_, bool itr = false, int nrpoints=-1, int focus=1, int dist=-1, int distInc=0, int k=0) {
      solver = NULL;
      verbosity = verb;
      
      nbCores = 0;
      nbSatisfiable = 0;
      nbSatCalls = 0;
      sumSizeCores = 0;
      
      pb_encoding = pb;
//       encoding = enc;
      encoder.setCardEncoding(encoding);
//     encoder.setPBEncoding(pb);
      encoder.setPBEncoding(pbobjf);
      answerType = _UNKNOWN_;
      
      nreencodes = 0;
      
      iterative = itr;

      nrpointspr = nrpoints;
      focusnd = focus;
      kOut = k;

      igdUnsatSat = false;

      if (dist >= 0) {
        //only integer input dist for now, but algorithm could also work with double dist input
        distUS = {dist * dist, dist}; //cast dist to double here?
        distUSInc = distInc;
        igdUnsatSat = true;
      }

      dynamicRefPoints = false;
      updatedRefPoints = false;
      ignoreDistUS = false;

    }
    
    ~IGDMO(){
      if (solver != NULL)
        delete solver;
    }
    
    StatusCode search(); // IGDMO search.
    //void printAnswer(int type); // Print the answer.


    //Solver* getSolver();
    void updateStats();
    //MO part
    void updateMOEncoding();
    bool checkSatisfiability(); // was updateMOFormulationIfSAT();
    void addAssumptMOFormulation(bool constraints_only=false, bool omitRHS=false);
    
    bool IGDSearchMO();
    
    void getObjRootLits(uint64_t * objv, uint64_t * objix, uint64_t * exact_objix, int nObj);
    
    uint64_t getTighterUB(int di);
    
  protected:
    // Rebuild MaxSAT solver
    //
    Solver * buildSolver();
    
    lbool solve();                                      // SAT solver call
    
    // Utils for model management
    //
    void saveModel(vec<lbool> &currentModel);           // Saves a Model.
    
    // init methods
    void init();
    
    // Utils for printing
    //
    void printModel();                                  // Print the last model.
    void printSmallestModel();                          // Print the best satisfying model.
    void printStats();                                  // Print search statistics.
    
    //MO
    Solver * buildSolverMO();
    void printRootLit(int d);
    void printRootLitModel(int d);
    void getPoint(uint64_t * ix, int d, uint64_t * out);
    void fixLBpoint(uint64_t * lb, uint64_t * ptdom, int d);
    
    void blockNonDominatingRegion(uint64_t * objix, int nObj, Lit tmpLit);
    void blockDominatedRegion(uint64_t * objix, int nObj);

    uint64_t igdDistance(int ri, const uint64_t * objv, int nObj);
    void initializeDistances(const uint64_t * objv, uint64_t * objix, int nObj);
    void updateDistances(const uint64_t * objv, uint64_t * objix, int nObj);
    std::pair<uint64_t, double> getDistances(int ri);
    bool checkUnblocked(int ri, const uint64_t * objv, int nObj);
    bool checkDominance(int ri, const uint64_t * objv, int nObj);
    bool checkDistances();
    bool checkDistancesUS();

    void findLimBlockRegion(int nObj, Lit tmpLit);
    void blockRegion(int nObj, Lit tmpLit);
    void blockRegionItr(int nObj, Lit tmpLit);
    void blockRegionSim(int nObj, Lit tmpLit, double eps = 1e-6);
    void blockCurves2D(int nObj, Lit tmpLit);
    
    uint64_t getObjvParetoCompliant(int ri, int di);
    uint64_t blockCurvePoint2D(int ri, uint64_t x, uint64_t last_y, Lit tmpLit);
    uint64_t curveIntersection2D(int ri, int rj, int nObj, double eps = 1e-6);
    bool validateIntersection(double * p, int ri, int rj, int nObj);
    bool nearlyEqualLess(uint64_t ri, double pi, double eps = 1e-6);

    Lit findObjRootLitLinear(uint64_t objv, int di);
    Lit findObjRootLitMap(uint64_t objv, int di);
    int findObjRootLit(uint64_t objv, int di, int lim);
    int findObjRootLitInv(uint64_t objv, int di, int lim);
    void findObjRootLimD(int nObj);
    void findObjRootLimX();
    void findObjRootLimY();
    void updateObjRootLimY(uint64_t y);

    void saveCurrentDistances(int nObj);

    void initializeRefPoints(int nObj);
    void generateRefPoints2D(int nObj);
    void findBestPoint(int nObj);
    void updateRefPoints2D(int nObj);
    void updateBestPoint(size_t ri, int nObj);

    void activateLit(Lit tmpLit);

    void search_MO();
    void evalModel(vec<lbool> &currentModel, uint64_t * objv, uint64_t * ap_objv);
    void evalToIndex(uint64_t * objv, uint64_t * objix);
    
    void update_assumpt_n_mcs(Lit mcsesBlockLit, uint64_t * objix, uint64_t * lastobjix, int nObj);
    
  protected:
    // ------------------------------------------------------------------- //
    
    bool enc_is_kp_based(){return encoder.getPBEncoding() == _PB_KP_ || encoder.getPBEncoding() == _PB_KP_MINISATP_;}
      
    //Data Structures
    
    // SAT solver and MaxSAT database
    //
    Solver* solver;                                     // SAT solver used as a black box.
    //int verbosity;                                    // Controls the verbosity of the solver.
    
    // Core extraction 
    //
    std::map<Lit,int> coreMapping;                      // Maps the assumption literal to the number of the soft clause.
    vec<Lit> assumptions;                               // Stores the assumptions
    vec<int> _prevAssumptions;

    // MO support
    Encoder encoder; // Interface for the encoder of constraints to CNF.
    int encoding;    // Encoding for cardinality constraints.
    int pb_encoding;
    GTE gtes[MAXDIM]; //max MAXDIM objectives
    KPA kps[MAXDIM]; //max MAXDIM objectives
    std::vector<std::pair<uint64_t, Lit>> objRootLits[MAXDIM]; //(value, lit)
    std::map<uint64_t, Lit> objRootLitsMap[MAXDIM];
    StatusCode answerType;

    bool improvePhase;
    
    uint64_t fubs[MAXDIM];
    uint64_t flbs[MAXDIM];
    uint64_t fubs_ix[MAXDIM];
    uint64_t flbs_ix[MAXDIM];

    int nreencodes;

    size_t r_first;
    size_t r_last;

    int nrpointspr;
    int focusnd;

    int x_lim;
    int y_lim;
    int xi_lim;
    int yi_lim;

    std::vector<int> d_lims; // for nObj > 2

    //std::vector<std::shared_ptr<uint64_t[]>> bestPoints; // moved to MaxSAT.h to be able to filter output
    std::vector<double> boxPoints; // flattened vector of size refPoints.size() x nObj
    std::vector<std::pair<uint64_t, double>> bestDistances;
    std::vector<uint64_t> curveInts;
    std::vector<bool> curveUpdate;

    std::pair<uint64_t, double> distUS = {0, 0.0};
    uint64_t distUSInc = 0;
    bool igdUnsatSat;
    bool ignoreDistUS;
    bool dynamicRefPoints;
    bool updatedRefPoints;
  };
    
}

#endif
 
