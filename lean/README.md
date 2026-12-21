# CompactMC — Lean 4.36.0 Formalization

Formal verification of the analytic, spectral, topological, and metric-comparison core of:

> **Jianrui Zhang**, *Topological Realization, Ray–Knight Compactification, and Branch-Point Obstructions for Pseudofinite Reversible Markov Chains*.

## Toolchain & Dependencies

- **Lean:** `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- **Mathlib:** pinned in `lakefile.toml` and `lake-manifest.json` (`rev = fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Options:** `autoImplicit = false`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`

## Building with Lake

```bash
lake exe cache get
lake build
```

## Module Overview

| Module | Dependencies | Description |
| :--- | :--- | :--- |
| `CompactMC/Core.lean` | Mathlib | Core definitions, spectral bounds, two-atom dichotomy, $(UD) \iff \exists (A_w)$ |
| `CompactMC/Weights.lean` | `Core` | Aldous spectral identity, log-power divergence, impossibility of universal weights, $w^*$ repair ($\le 1/4$) |
| `CompactMC/Realizations.lean` | Mathlib | Circle kernel positivity/divergence, block-fractal bounds, finite irreducible reversible chains |
| `CompactMC/RayCompactification.lean` | `Core` | Resolvent-invariant $C^*$-algebra, Bochner resolvent, $G_\delta$ Polish non-branching set $K_0$, $C(K)$-Feller criteria |
| `CompactMC/StrongFeller.lean` | `Core` | Compact Hilbert box, strong Feller Lipschitz continuity, uniform time continuity, Feller at $0$ |
| `CompactMC/StarNoGo.lean` | Mathlib | Two-hub weighted star secular roots, $C_0$-Feller No-Go theorem, `sqrtstar` divergence & leaf-jump bounds |
| `CompactMC/MetricComparison.lean` | `Core` | Infinite $d_{w^*}$-diameter, $d_w \leftrightarrow d_K$ comparison with tail tightness, bounded $d_\psi$ equivalence |

## Verification Guarantees

- All 7 modules compile with **0 errors** and **0 warnings** under Lean 4.36.0.
- Zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or `partial def`.
- All 134 public theorems and lemmas pass `#print axioms` using strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- Classical external results (Ray's theorem and Riesz–Markov–Kakutani representation) are isolated as explicit `structure` hypotheses.
