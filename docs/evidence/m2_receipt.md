# Project AETHER Milestone 2 Verification Receipt

Defaults: `scope: CPU_ONLY`, `gpu_verdict: NOT_RUN`, `xid_delta: N/A`, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: [neg_ctrl_branchA_allows_eta1_ne_one, neg_ctrl_branchB_allows_eta1_ne_one, neg_ctrl_maxwell_cone_broken_when_eta1_ne_one, neg_ctrl_maxwell_branch_switch_at_v_4_5, neg_ctrl_dirac_kinetic_ne_rest_consistent, neg_ctrl_bianchi_allows_split_cGW_cKappa, neg_ctrl_newtonian_limit_independent_of_cGW, neg_ctrl_alpha_depends_on_tagged_cEM]`

**Author:** M. Drake Stapleton
**Milestone:** M2 (Reverse-Engineering Einstein 1905, Maxwell vs Lorentz, Dirac/alpha & GR Sectors)
**CPU Scope & Verdict:** `CPU_ONLY` (`cpu_verdict: PASS`, `M3-M6 PLANNED`)
**Canonical Digest:** `AETHER_M2_DIGEST=0x40decedf00346840`

## Toolchain, Inspector & Astra 6.3 Audit

| Component | Pin / Verdict |
|---|---|
| Lean 4 | `leanprover/lean4:v4.36.0` (Mac `arm64-apple-darwin24.6.0` & Spark `aarch64-unknown-linux-gnu`) |
| `omega-inspector --strict` | `rc=0 CLEAN` (`functions=97`, `param_over6=0`, `decl_after_fn=0`, `reg_over=0`, `err16_syntax=0`, `unbounded_while=0`) |
| `Astra 6.3` (`gpt-6.3-astra`) | `PASS` (session `01a27500-c405-74e1-a5e9-cedcc70b91b0`) |
| Mac == Spark Canonical Output | `cmp -s` bit-exact (`docs/evidence/m2_mac_output.txt == docs/evidence/m2_spark_output.txt`) |
| Mac == Spark Lean Axioms | `cmp -s` bit-exact (`docs/evidence/m2_lean_axioms.txt == docs/evidence/m2_spark_lean.txt`) |

## Lean 4 Proof & Broken-Model Controls (`proofs/AetherEinsteinAudit.lean`)

- **Core Theorems (`12/12` verified):** `einstein_branchA_cEM_cancels`, `einstein_branchA_from_kinetic_diff`, `einstein_branchB_from_momentum`, `einstein_branches_AB_force_universality`, `einstein_four_momentum_consistency_iff`, `maxwell_oriented_cone_invariance_iff`, `maxwell_both_branches_cone_invariance_iff`, `dirac_rest_limit_independent_of_ckin`, `dirac_massless_slope_independent_of_crest`, `alpha_em_independent_of_cQ_kin`, `gr_bianchi_conservation_independent_of_kappa`, `gr_newtonian_limit_coupling_iff`.
- **Broken-Model Negative Controls (`8/8` refuted + `1/1` compile rejection):** `neg_ctrl_branchA_allows_eta1_ne_one`, `neg_ctrl_branchB_allows_eta1_ne_one`, `neg_ctrl_maxwell_cone_broken_when_eta1_ne_one`, `neg_ctrl_maxwell_branch_switch_at_v_4_5`, `neg_ctrl_dirac_kinetic_ne_rest_consistent`, `neg_ctrl_bianchi_allows_split_cGW_cKappa`, `neg_ctrl_newtonian_limit_independent_of_cGW`, `neg_ctrl_alpha_depends_on_tagged_cEM`, plus `proofs/NegativeCompileCheckM2.lean.in` rejected by `lean --stdin` (`exit 1`).

```json
{
  "scope": "CPU_ONLY",
  "accelerator": "NOT_RUN",
  "verdict": "NOT_RUN",
  "gpu_verdict": "NOT_RUN",
  "xid_delta": "N/A",
  "sorry_count": 0,
  "native_decide_count": 0,
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "broken_model_controls": [
    {"name": "neg_ctrl_branchA_allows_eta1_ne_one", "refuted": true},
    {"name": "neg_ctrl_branchB_allows_eta1_ne_one", "refuted": true},
    {"name": "neg_ctrl_maxwell_cone_broken_when_eta1_ne_one", "refuted": true},
    {"name": "neg_ctrl_maxwell_branch_switch_at_v_4_5", "refuted": true},
    {"name": "neg_ctrl_dirac_kinetic_ne_rest_consistent", "refuted": true},
    {"name": "neg_ctrl_bianchi_allows_split_cGW_cKappa", "refuted": true},
    {"name": "neg_ctrl_newtonian_limit_independent_of_cGW", "refuted": true},
    {"name": "neg_ctrl_alpha_depends_on_tagged_cEM", "refuted": true}
  ]
}
```
