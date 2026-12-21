# Shared parameters of the FP instruction cosim (sourced by model_digests.sh and ci/arm/fp_cosim.sh).
# Changing any of these requires regenerating tests/fp_cosim/digests.txt (tests/fp_cosim/model_digests.sh).
FP_COSIM_SEED=20261221
FP_COSIM_N=${FP_COSIM_N:-10000000}         # cases per form (directed cases first, then seeded random)
FP_COSIM_CHUNK=100000        # cases per digest chunk
FP_COSIM_FORMS=${FP_COSIM_FORMS:-"fadd_s fadd_4s fadda_s faddp_s"}
