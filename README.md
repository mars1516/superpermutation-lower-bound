# Elementary +1 Lower Bound Improvement for Superpermutations (Lean 4)

Companion Lean 4 core formalization and LaTeX manuscript for:

> **An Elementary $+1$ Lower Bound Improvement for Superpermutations via Spanning Forest Covering and $3$-Loop Monodromy Rigidity**  
> Hyeondam Min (December 2026)

## Verified Results (Zero `sorry`, Core Axioms Only)

All theorems in `SuperpermutationLowerBound.lean` compile cleanly under Lean 4 (`v4.37.1`) with zero external dependencies (no Mathlib required) and zero `sorry`:

- **Lemma 2.1 (`shift2_eq_step2_shift1`)**: Exact $2$-loop coupling identity $\mathrm{shift}_2(\pi) = \mathrm{step}_2(\mathrm{shift}_1(\pi))$, plus exit-vertex identities (`step2_prev_eq`, `shift1_exitv_eq_prev`).
- **Lemma 3.1 (`forest_union_identity`, `forest_covering_mono`, `covering_implies_c_add_K_ge`, `broken_strict_penalty`)**: Spanning forest covering bound and strict integer excess penalty $c + K \ge (n-2)! + 1$ for $K \ge 1$.
- **Lemma 4.1 (`w3_overlap_case1`–`5`, `step3_monodromy_closes`)**: Explicit common $1$-cycle witnesses for all five colliding weight-$3$ exits and exact period-$(n-2)$ monodromy closure of $\mathrm{step}_3$.
- **Corollary 4.2 (`intact_2loop_chains_lower_bound`)**: Chain-counting lower bound for intact $2$-loops.
- **Theorem 5.1 (`main_theorem_lower_bound`)**: Case synthesis yielding $s(n) \ge n! + (n-1)! + (n-2)! + n - 2$ for all $n \ge 5$.

## Build & Verify

```bash
lake build
lean SuperpermutationLowerBound.lean
```

## Files

- `SuperpermutationLowerBound.lean` — Core Lean 4 formalization and `#print axioms` audit
- `paper/superpermutation_lower_bound.tex` — LaTeX manuscript source
- `paper/superpermutation_lower_bound.pdf` — Compiled PDF manuscript
