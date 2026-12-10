
// #define PARTIAL
#ifndef PARTIAL

#include "Alg_UnsatSatMO.h"	
#include <algorithm>    // std::max

using namespace openwbo;
//using namespace NSPACE;
using NSPACE::toLit;

void UnsatSatMO::search_MO(int strategy){
    
  //     printf("\t\tc strategic_search\n");
  //     printf("c eps: %f\n", epsilon);
    
  //Build solver
  double epsthreshold = 1 + 1e-4;
    
  solver = buildSolverMO();    
    
  bool res, resform, terminate=false;
    
  answerType = _UNKNOWN_;
    
  bool permanentBlock = false;
    
    
  while(!terminate){
    //encode obj functions
        
//     resform = updateMOFormulationIfSAT();
    resform = checkSatisfiability();
    // If the problem is SAT, then encode the objective function(s)
    if(resform){
        updateMOEncoding(); //aqui e esquecido o encoding anterior, caso seja refeito
    }
        
    if(resform){
  
      printf("c search\n");
      switch(strategy){
      case 20: res = searchPMinimalMO(); break;
                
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
    if((permanentBlock && !resform) || epsilon <= 1 || redFactor < 0){
      terminate = true;
      printf("c time to terminate\n");
    }else{
      if(epsilon <= epsthreshold)
	epsilon = 1;
      else
	epsilon = 1 + (epsilon-1)/redFactor;
      printf("c REENCODE epsilon = %f\n", epsilon);
    }
  }
    
  if(nondom.size() > 0){
        
    if(epsilon <= 1){
      printf("c LBset = PF\n");
      clearLowerBoundSet();
      for(size_t i = 0; i < nondom.size(); i++)
	updateLowerBoundSet(nondom[i], false, 0);
    }
    answerType = _OPTIMUM_;
  }else{
    if(nreencodes == 1)
      clearLowerBoundSet();
  }
 
  printAnswer(answerType);
  exit(answerType);
    
}


bool UnsatSatMO::searchPMinimalMO() {
  lbool sat = l_True;

  double runtime = cpuTime();
  int nObj = maxsat_formula->nObjFunctions();
  
  uint64_t objix[nObj];
  uint64_t lastobjix[nObj];
  uint64_t ap_objv[nObj];
  uint64_t objv[nObj];
  
  for(int i = 0; i < nObj; i++){
    lastobjix[i] = objRootLits[i].size();
  }
    
  sat = solve();
  while(sat == l_True) {
    while(sat == l_True) {
      evalModel(solver->model, objv, ap_objv);
      evalToIndex(ap_objv, objix);

      printf("c o");
      for(int di = 0; di < nObj; di++){
	printf(" %lu", objv[di]);
      }
      printf("\n");
      fflush(stdout);
      uint64_t last_ndom[nObj];
      getPoint(objix, nObj, last_ndom);
        
      saveEfficientSol(solver->model, objv, true);
                            
      for(int i = 0; i < nObj; i++)
	lastobjix[i] = objix[i];

      assumeDominatingRegion(objix, nObj);
      sat = solve();
    }

    runtime = cpuTime();
    printf("c new optimal solution (time: %.3f)\n", runtime - initialTime);
    blockDominatedRegion(objix, nObj);
    assumptions.clear();
    sat = solve();
  }

  if (nondom.size() == 0) {
    printf("c UNSAT\n");
    answerType=_UNSATISFIABLE_;
    return false;
  }else{
    answerType = _OPTIMUM_;
  }
  
  return true;
}


void UnsatSatMO::assumeDominatingRegion(uint64_t * objix, int nObj) {
  assumptions.clear();
  for(int di = 0; di < nObj; di++){
        int j = objix[di];
        if(j > 0){
            assumptions.push(objRootLits[di][j].second);
#ifdef __DEBUG__
                printf("assume all %d [%lu][var: %d]\n", di, objRootLits[di][j].first, var(objRootLits[di][j].second));
#endif

        }
    }
}



#endif
#undef PARTIAL

