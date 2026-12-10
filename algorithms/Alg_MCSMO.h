#ifndef MCSMO_h
#define MCSMO_h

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

#define MAXDIM 10

namespace openwbo {
    
  
  class MCSMO : public MaxSAT {
    
  public:
    MCSMO(int verb = _VERBOSITY_MINIMAL_,
           int enc = _CARD_MTOTALIZER_, int pb = _PB_SWC_, int pbobjf = _PB_GTE_, int apmode = _ap_outvars_, double eps = 1, int searchStrat=3, double redFact=-1){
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
      epsilon = eps;
      approxMode = apmode;
      answerType = _UNKNOWN_;
      sstrategy = searchStrat;
      
      redFactor = redFact;
      nreencodes = 0;
    }
    
    ~MCSMO(){
      if (solver != NULL)
        delete solver;
    }
    
    StatusCode search();                                      // MCSMO search.
//     void printAnswer(int type);                         // Print the answer.


//     Solver* getSolver();
    void updateStats();
    //MO part
    void updateMOEncoding();
    bool checkSatisfiability(); // was updateMOFormulationIfSAT();
    void addAssumptMOFormulation(bool constraints_only=false, bool omitRHS=false);
    
    bool MCSSearchMO(bool permanentBlock=false);
    
    void getObjRootLits(uint64_t * objv, uint64_t * objix, uint64_t * exact_objix, int nObj);
    void getNewObjRootLitsAndBlock(uint64_t * objv, uint64_t * objix, int nObj);
    
    uint64_t getTighterUB(int di);
    
    bool apObjectivesAreExact();
    
    
  protected:
    
    // Rebuild MaxSAT solver
    //
    Solver * buildSolver();
    
    lbool solve();                                      // SAT solver call
    
    // Utils for model management
    //
    void saveModel(vec<lbool> &currentModel);             // Saves a Model.
    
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
    
    void tmpBlockDominatedRegion(uint64_t * objix, int nObj, Lit tmplit);
    void blockDominatedRegion(uint64_t * objix, int nObj);
    
    void activateLit(Lit tmplit);
    
    void search_MO(int strategy);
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
//     int verbosity;                                      // Controls the verbosity of the solver.
    
    
    // Core extraction 
    //
    std::map<Lit,int> coreMapping;                      // Maps the assumption literal to the number of the soft clause.
    vec<Lit> assumptions;                               // Stores the assumptions to be used in the extraction of the core.
    vec<int> _prevAssumptions;
    


    // MO support
    Encoder encoder; // Interface for the encoder of constraints to CNF.
    int encoding;    // Encoding for cardinality constraints.
    int pb_encoding;
    GTE gtes[MAXDIM]; //max MAXDIM objectives
    KPA kps[MAXDIM]; //max MAXDIM objectives
    std::vector<std::pair<uint64_t, Lit>> objRootLits[MAXDIM]; //(value, lit)
    double epsilon;
    StatusCode answerType;

    bool approxMode;
    bool improvePhase;
    int sstrategy; //search strategy
    double redFactor;
    
    
    uint64_t fubs[MAXDIM];
    uint64_t flbs[MAXDIM];
    uint64_t fubs_ix[MAXDIM];
    uint64_t flbs_ix[MAXDIM];
    
    int nreencodes;
  };
    
}

#endif
 
