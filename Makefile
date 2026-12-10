# Define which solver to use as backend, this can be a name of a file in the
# solvers directory.
SOLVER     ?= glucose4.1
#
# The following values should be defined in the included file:
# VERSION    = core or simp 
# SOLVERNAME = name of the SAT solver
# SOLVERDIR  = subdirectory of the SAT solver
# NSPACE     = namespace of the SAT solver
#

include $(PWD)/solvers/$(SOLVER).mk

# THE REMAINING OF THE MAKEFILE SHOULD BE LEFT UNCHANGED
EXEC       = open-wbo
DEPDIR     += mtl utils core
DEPDIR     +=  ../../encodings ../../algorithms ../../graph ../../classifier
DEPDIR     += external_code/local-bounds-mo/src
MROOT      ?= $(PWD)/solvers/$(SOLVERDIR)
LFLAGS     += -lgmpxx -lgmp \
              $(PWD)/external_code/moocore/c/libmoocore.a \
              $(PWD)/external_code/moocore/wrapper/libmoocorewrap.a
INCLUDES   += -I$(PWD)/external_code/local-bounds-mo/include \
              -I$(PWD)/external_code/moocore/wrapper
CFLAGS     += -Wall -Wno-parentheses -std=c++17 -DNSPACE=$(NSPACE) -DSOLVERNAME=$(SOLVERNAME) -DVERSION=$(VERSION)
CFLAGS     += $(INCLUDES)
CXXFLAGS   += $(INCLUDES)
ifeq ($(SANITIZER),asan)
CFLAGS     += -fsanitize=address
LFLAGS     += -fsanitize=address
LFLAGS     += -fuse-ld=gold
endif
ifeq ($(SANITIZER),undef)
CFLAGS     += -fsanitize=undefined -fsanitize-undefined-trap-on-error
LFLAGS     += -fsanitize=undefined
LFLAGS     += -fuse-ld=gold
endif
ifeq ($(VERSION),simp)
DEPDIR     += simp
CFLAGS     += -DSIMP=1 
ifeq ($(SOLVERDIR),glucored)
LFLAGS     += -pthread
CFLAGS     += -DGLUCORED
DEPDIR     += reducer glucored
endif
endif

# Some solvers do not have a template.mk file any more
# E.g.: Minisat or Riss
ifeq ($(SOLVERDIR),$(filter $(SOLVERDIR),minisat riss))
include $(PWD)/mtl/template.mk
else
include $(MROOT)/mtl/template.mk
endif
