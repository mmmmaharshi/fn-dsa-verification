PY := .venv/bin/python
LEAN_BIN := $(HOME)/.elan/toolchains/leanprover--lean4---v4.36.0/bin

.PHONY: all audit lean test-c test-newton test-stage32 status visualize serve test-kernel-approx-exp

all: audit lean

audit:
	$(PY) src/precision_audit.py | tee artifacts/precision_audit.log
	$(PY) src/range_audit.py | tee artifacts/range_audit.log
	$(PY) src/bridge_numbers.py | tee artifacts/bridge_numbers.log
	$(PY) src/certifying_range.py | tee artifacts/certifying_range.log
	$(PY) src/certifying_components.py | tee artifacts/certifying_components.log
	$(PY) src/certifying_full_chain.py | tee artifacts/certifying_full_chain.log
	$(PY) experiments/gamma_gap/analyze.py | tee artifacts/gamma_gap_summary.log

lean:
	cd lean && PATH=$(LEAN_BIN):$$PATH lake build 2>&1 | tee ../artifacts/lean_build.log

test-newton:
	$(PY) experiments/newton_check/check_newton.py | tee artifacts/newton_check.log
	$(PY) experiments/newton_check/check_newton_sweep.py | tee artifacts/newton_sweep_stdout.log
	$(PY) experiments/newton_check/counterexamples.py | tee artifacts/newton_counterexamples.log

test-c:
	mkdir -p artifacts
	./code/fixed-point-c/build/test_falcon > artifacts/test_fixed_point_c.log 2>&1
	./code/c-fn-dsa-fx32.64/test_fndsa > artifacts/test_c_fn_dsa_fx3264.log 2>&1
	cd code/Falcon-FxP-M4 && ./test_fndsa > ../../artifacts/test_Falcon_FxP_M4.log 2>&1
	@echo "C self-tests: OK"

status:
	@sed -n '1,120p' notes/00-status.md

visualize:
	$(PY) src/progress_visualizer.py

serve:
	$(PY) src/progress_server.py

test-stage32:
	gcc -O3 -march=native experiments/newton_check/exhaustive_stage32.c -o experiments/newton_check/exhaustive_stage32
	./experiments/newton_check/exhaustive_stage32 | tee artifacts/exhaustive_stage32.log

test-verifier-supersession:
	cd lean && PATH=$(LEAN_BIN):$$PATH lake env lean Checks/VerifierSupersession.lean

test-kernel-approx-exp:
	cd lean && PATH=$(LEAN_BIN):$$PATH lake env lean Checks/KernelApproxExpCheck.lean | tee ../artifacts/kernel_approx_exp_check.log
