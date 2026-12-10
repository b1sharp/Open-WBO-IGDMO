#include "Alg_MCSMO.h"
#include <algorithm>    // std::max

using namespace openwbo;
//using namespace NSPACE;
using NSPACE::toLit;

// #define __DEBUG__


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
void MCSMO::saveModel(vec<lbool> &currentModel){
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
 // MCSMO search
 //
 *******************************************************************************************/ 



// Call to the SAT solver...

lbool MCSMO::solve() {
  nbSatCalls++;  
#ifdef SIMP
  return ((SimpSolver*)solver)->solveLimited(assumptions);
#else
  return solver->solveLimited(assumptions);
#endif
}



void MCSMO::search_MO(int strategy){

    //Build solver
    double epsthreshold = 1 + 1e-4;
    
    solver = buildSolverMO();    
    
    bool resform, terminate=false;
    
    answerType = _UNKNOWN_;
    
    bool permanentBlock = false;
    
    
    while(!terminate){
        
        // check if the problem is satisfiable (hard clauses only)
        resform = checkSatisfiability();
        
	// If the problem is SAT, then encode the objective function(s)
        if(resform){
            updateMOEncoding();   //aqui e esquecido o encoding anterior, caso seja refeito
        }
        
        updateStats();
        
        if(resform){
            printf("c search\n");
            switch(strategy){
                case 20: MCSSearchMO(); break;
                case 21: permanentBlock = true;
                         assert(approxMode == _ap_outvars_);
                         MCSSearchMO(permanentBlock); break;
                
                default:
                    printf("Wrong strategy!\n");
                    exit(EXIT_FAILURE);
            }
        }else{
            printf("c No more solutions!\n");
        }
        printf("c Done searching\n");
        printf("c epsilon: %f\n", epsilon);
        printf("c reductionFactor: %f\n", redFactor);
        if(epsilon <= 1 
            || redFactor <= 0 
            || (!resform &&
                (permanentBlock 
                || (approxMode == _ap_coeffs_ && apObjectivesAreExact())))){
//         if(epsilon <= 1 || redFactor < 0){
            terminate = true;
            printf("c time to terminate\n");
        }else{
            updateExpectedApprox(epsilon, nreencodes);
            if(epsilon <= epsthreshold)
                epsilon = 1;
            else
                epsilon = 1 + (epsilon-1)/redFactor;
            printf("c REENCODE epsilon = %f\n", epsilon);
        }
    }
    
    if(nondom.size() > 0){
        
        if(permanentBlock && redFactor > 0){
            
            printf("c LBset = current_nondom\n");
            clearLowerBoundSet();
            for(size_t i = 0; i < nondom.size(); i++)
                updateLowerBoundSet(nondom[i], false, nreencodes);
        }
        if(redFactor > 0)
            updateExpectedApprox(1, nreencodes);
        else
            updateExpectedApprox(epsilon, nreencodes);

        answerType = _OPTIMUM_;
    }else{
        if(nreencodes == 0){
            answerType = _UNSATISFIABLE_;
        }else if(nreencodes == 1){
            clearLowerBoundSet();
        }
    }
 
    printAnswer(answerType);
    exit(answerType);
    
}



void MCSMO::tmpBlockDominatedRegion(uint64_t * objix, int nObj, Lit tmplit){
    vec<Lit> d_cl;
    d_cl.push(tmplit);
    for(int di = 0; di < nObj; di++){
        int j = objix[di];
        if(j > 0){
            d_cl.push(objRootLits[di][j].second);
//                 printf("block z%d\n", var(objRootLits[di][j].second)+1);
#ifdef __DEBUG__
                printf("c tmp-block %d [%lu][var: %d]\n", di, objRootLits[di][j].first, var(objRootLits[di][j].second));
#endif
        }
    }
    solver->addClause(d_cl);
}



void MCSMO::blockDominatedRegion(uint64_t * objix, int nObj){
    vec<Lit> d_cl;
    for(int di = 0; di < nObj; di++){
        int j = objix[di];
        if(j > 0){
            d_cl.push(objRootLits[di][j].second);
//                 printf("block z%d\n", var(objRootLits[di][j].second)+1);
#ifdef __DEBUG__
                printf("c block %d [%lu][var: %d]\n", di, objRootLits[di][j].first, var(objRootLits[di][j].second));
#endif
        }
    }
    solver->addClause(d_cl);
}


void MCSMO::activateLit(Lit lit){
    vec<Lit> d_cl;
    d_cl.push(lit);
    solver->addClause(d_cl);
}




void MCSMO::getNewObjRootLitsAndBlock(uint64_t * objv, uint64_t * objix, int nObj){
    Lit l;
    std::vector<std::pair<uint64_t, Lit>>::iterator it;
    vec<Lit> d_cl;
    
    for(int i = 0; i < nObj; i++){
        if(objix[i] > 0 && objRootLits[i][objix[i]].first != objv[i]){
            l = kps[i].getValRootLit(solver, objv[i]-1);
            
            
            d_cl.push(l);
#ifdef __DEBUG__
                printf("c block2-1 %d [%lu][var: %d]\n", i, objv[i]-1, var(l));
#endif
            
        }else{
                
            if(objix[i] > 0){
                d_cl.push(objRootLits[i][objix[i]].second);
#ifdef __DEBUG__
                printf("c block2-2 %d [%lu][var: %d]\n", i,  objRootLits[i][objix[i]].first, var(objRootLits[i][objix[i]].second));
#endif
            }
        }
    }
        
    solver->addClause(d_cl);    
}




bool MCSMO::apObjectivesAreExact(){
    assert(approxMode == _ap_coeffs_);
    printf("c [MCSMO] is the approx function exact?\n");
    
    for(int di = 0; di < maxsat_formula->nObjFunctions(); di++){
        if(enc_is_kp_based() 
            && kps[di].hasCreatedEncoding() 
            && !kps[di].apFunctionIsExact()){
                
                printf("c No (%d)!\n", di);
                return false;
        }
    }
    printf("c Yes!\n");
    return true;
}



bool MCSMO::MCSSearchMO(bool permanentBlock) {
#ifdef __DEBUG__
  printf("c MCSSearchMO\n");
#endif
  lbool res = l_True;

  assumptions.clear();
  addAssumptMOFormulation();
  
  
  double runtime = cpuTime();
  
//   uint64_t costModel = _maxWeight;
  int nObj = maxsat_formula->nObjFunctions();
  
 vec<Lit> d_cl;
  uint64_t lastblock[nObj];
  uint64_t objix[nObj];
  uint64_t lastobjix[nObj];
  uint64_t ap_objv[nObj];
  uint64_t objv[nObj];
  uint64_t last_ndom[nObj];
  
  bool terminate = false;
  bool foundSolution = false;
  
  for(int i = 0; i < nObj; i++){
    lastblock[i] = objRootLits[i].size();
    lastobjix[i] = objRootLits[i].size()-1;
  }
    
//   assumptions.clear();
  Lit blockLit_focus = mkLit(solver->nVars(), false);
  newSATVariable(solver);
  Lit blockLit_dom = mkLit(solver->nVars(), false);
  newSATVariable(solver);
  
  assumptions.push(~blockLit_focus);
  assumptions.push(~blockLit_dom);
  
  if(permanentBlock){
      //so bloqueia a ultima solucao que e a que foi encontrada na ultima sat call e ainda nao foi
      //bloqueada
      evalModel(solver->model, objv, ap_objv);
        //para actualizar o lower bound set
        evalToIndex(ap_objv, objix);
        getPoint(objix, nObj, last_ndom);
        updateLowerBoundSet(last_ndom, true, nreencodes);
        // e bloquear regiao dentro da aprox
        tmpBlockDominatedRegion(objix, nObj, blockLit_dom);
        
        foundSolution = true; // para que o a regiao dominada por esta solucao seja bloqueada mais abaixo
  
  }else if(effsols.size() > 0){
        //if the objective functions were reencoded
      for(size_t i = 0; i < effsols.size(); i++){
          //TODO: Tornar isto mais eficiente! 
          vec<lbool> model;
          lbool * modeli = effsols[i].first;
          for(int j = 0; j < maxsat_formula->nVars(); j++)
              model.push(modeli[j]);
          //TODO: Evitar re-avaliar o modelo... isto pode ser demorado...
          for(int di = 0; di < maxsat_formula->nObjFunctions(); di++)
            kps[di].evalModel(model, objv, ap_objv, di);
          evalToIndex(ap_objv, objix);

            //para actualizar o lower bound set
            getPoint(objix, nObj, last_ndom);
            updateLowerBoundSet(last_ndom, true, nreencodes);
          
          tmpBlockDominatedRegion(objix, nObj, blockLit_dom);
#ifdef __DEBUG__
          printf("\n");
#endif
      }
  }

  //   solver->my_print();
    
  while(!terminate) {
    
    while(res == l_True) {
        
        res = solve();
#ifdef __DEBUG__
        printf("c solved\n");
#endif
        if(res == l_Undef) {
            printf("c Warn1: SAT Solver exit due to conflict budget.\n");
            return false;
        }
        if(res == l_True){
#ifdef __DEBUG__
            printf("c sat\n");
#endif
            saveModel(solver->model); //include o nbSatisfiable++

            answerType = _SATISFIABLE_;
        //   solver->my_print();
            foundSolution = true;
            
            //eval
            evalModel(solver->model, objv, ap_objv);
            evalToIndex(ap_objv, objix);
            for(int di = 0; di < nObj; di++){
                lastblock[di] = objix[di]+1;
            }
            
#ifdef __DEBUG__
            printf("objv:");
            for(int di = 0; di < nObj; di++){
                printf(" %lu", objv[di]);
            }
            printf("\nobjix:");
            for(int di = 0; di < nObj; di++){
                printf(" %lu", objix[di]);
            }
            printf("\n");
                
            printf("lastbjix:");
            for(int di = 0; di < nObj; di++){
                printf(" %lu", lastobjix[di]);
            }
            printf("\n");
            
#endif    
    
            printf("c o");
            for(int di = 0; di < nObj; di++){
                printf(" %lu", objv[di]);
            }
            printf("\t[");
            for(int di = 0; di < nObj; di++){
                printf(" %ld", objv[di]+maxsat_formula->getObjFunction(di)->_const);
            }
            printf("]\n");
            fflush(stdout);
            
            //TODO: Fazer de forma diferente, para adicionar apenas pontos nao dominados,
            //e, no maximo, adicionar um ponto possivelmente nao optimo (a ultima solucao gerada
            //antes da interrupcao)
            uint64_t last_ndom[nObj];
            getPoint(objix, nObj, last_ndom);
        
            updateLowerBoundSet(last_ndom, true, nreencodes);
            saveEfficientSol(solver->model, objv, true);
                      
            update_assumpt_n_mcs(blockLit_focus, objix, lastobjix, nObj);
                            
            for(int i = 0; i < nObj; i++)
                lastobjix[i] = objix[i];
            
        }else{
#ifdef __DEBUG__
            printf("c unsat\n");
#endif
        }
        
    }
    
    if(foundSolution){
        
        printf("o");
        for(int di = 0; di < nObj; di++){
            printf(" %ld", objv[di]+maxsat_formula->getObjFunction(di)->_const);
        }
            printf("\n");
        fflush(stdout);
        
        runtime = cpuTime();
        printf("c new optimal solution (time: %.3f)\n", runtime - initialTime);
        

        activateLit(blockLit_focus);
        
        //add new tmp clause
        blockLit_focus = mkLit(solver->nVars(), false);
        newSATVariable(solver);
        assumptions.clear();
        addAssumptMOFormulation();
        assumptions.push(~blockLit_focus);
        assumptions.push(~blockLit_dom);
        
        if(epsilon > 1 && approxMode == _ap_outvars_){
            //block region dominated by the last solution found
            tmpBlockDominatedRegion(objix, nObj, blockLit_dom);
            
            if(permanentBlock){
                printf("c mandatory block\n");
                getNewObjRootLitsAndBlock(objv, objix, nObj);
            }
        }
        else{ 
            blockDominatedRegion(objix, nObj);
        }
        
        res = l_True;
        terminate = false;
        foundSolution = false;
                
        for(int i = 0; i < nObj; i++){
            lastobjix[i] = objRootLits[i].size()-1;
        }

    }else{
        terminate = true;
    }

  }
  
  assumptions.clear();
  activateLit(blockLit_dom);
  activateLit(blockLit_focus);
  

//   epsilon = 1;
  if (nondom.size() == 0) {
        printf("c UNSAT\n");
        answerType=_UNSATISFIABLE_;
        return false;
    }else{
        answerType = _OPTIMUM_;
    }
  return true;
//     return false;

}




void MCSMO::update_assumpt_n_mcs(Lit mcsesBlockLit, uint64_t * objix, uint64_t * lastobjix, int nObj){
    //update block
    vec<Lit> d_cl;
    d_cl.push(mcsesBlockLit);
    for(int i = 0; i < nObj; i++){
        
        if(lastobjix[i] > 0){
            uint64_t j;
            for(j = lastobjix[i]; j > 0 && j > objix[i]; j--){
                assumptions.push((objRootLits[i][j].second));            
            }
//             printf("i,j: %d %d\n", i,j);
            for(; j > 0; j--){
                d_cl.push(objRootLits[i][j].second);
            }
        }
    }
    solver->addClause(d_cl);
}




// ------------------------------------------------------------------- //
// ------------------------------------------------------------------- //



//fubs - function upper bounds (may be to restrictive and may exclude some opt sols)
void MCSMO::updateMOEncoding(){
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
                        kps[i].setApproxRatio(solver, epsilon, approxMode);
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
    }
    
#ifdef __DEBUG__
  printRootLit(maxsat_formula->nObjFunctions());
#endif                
// exit(1);
}


//adiciona as assumptions, todas as variaveis de relaxacao associadas as funcoes objectivo
// (que, por exemplo, permitem desactivar o encoding)
void MCSMO::addAssumptMOFormulation(bool constraints_only, bool omitRHS){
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



void MCSMO::getPoint(uint64_t * ix, int d, uint64_t * out){
//     uint64_t * pt = (out == NULL) ? new uint64_t[d] : out;
//     uint64_t * pt ;
    for(int di = 0; di < d; di++){
// //         pt[di] = objRootLits[di][ix[di]-1].first;
//         printf("[MCSMO::getPoint] ix[%d]: %lu\n", di, ix[di]);
//         printf("objRootLits[%d].size(): %lu\n", di, objRootLits[di].size());
        if(ix[di] >= objRootLits[di].size()){
            out[di] = UINT_MAX;
        }else{
            out[di] = objRootLits[di][ix[di]].first;
        }
        
//         printf("objval: %lu\n", pt[di]);
    }
//     return pt;
}


void MCSMO::printRootLit(int d){
    size_t maxvs = 5;
    for(int di = 0; di < d; di++){
        printf("c [MCSMO] printRootLit[%d] (%lu)\n", di, objRootLits[di].size());
//         printf("obj %d:", di);
        for(size_t i = 0; i < objRootLits[di].size(); i++){
            if(i < maxvs || i > objRootLits[di].size() - maxvs)
                printf(" [%lu] z%d", objRootLits[di][i].first, var(objRootLits[di][i].second)+1);
            else if (i == maxvs) printf(" ...");
        }
        printf("\n");
    }
}


void MCSMO::printRootLitModel(int d){
    printf("c [MCSMO] printRootLitModel\n");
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
StatusCode MCSMO::search() {
  
    search_MO(sstrategy);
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



void MCSMO::evalModel(vec<lbool> &currentModel, uint64_t * objv, uint64_t *ap_objv){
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

void MCSMO::evalToIndex(uint64_t * objv, uint64_t * objix){
    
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
void MCSMO::printModel(){
  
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



Solver *MCSMO::buildSolverMO() {

    printf("c [MCSMO] buildSolverMO -- nVars: %d nHard: %d nSoft: %d nPB: %d nObj: %d\n",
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
      printf("c [MCSMO] buildSolverMO] encodeCardinality() constraint\n\t");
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




uint64_t MCSMO::getTighterUB(int di){
    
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
bool MCSMO::checkSatisfiability(){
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
  saveEfficientSol(solver->model, objv, true);  
  printf("c oi"); for(int di = 0; di < nObj; di++) printf(" %lu", objv[di]); printf("\n");

  if(nreencodes == 0){
    for(int di = 0; di < nObj; di++) 
        fubs[di] = getTighterUB(di);
  }
  //before 12/2020
  //for(int di = 0; di < nObj; di++) fubs[di] = maxsat_formula->getObjFunction(di)->getUB();
    
  return true;
}




void MCSMO::updateStats(){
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
