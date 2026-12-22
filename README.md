# Topological Realization, Ray–Knight Compactification, and Branch-Point Obstructions for Pseudofinite Reversible Markov Chains

**Author:** Jianrui Zhang  
**Problem Reference:** [David Aldous's Open Problem on Compactifications of Finite Reversible Markov Chains](https://www.stat.berkeley.edu/~aldous/Research/OP/compact.html) 

**Preprint:** [arXiv:2612.34790](https://arxiv.org/abs/2612.34790) (`math.PR`)  

This repository contains the manuscript, reproducible Python figure-generation script, and complete **Lean 4.36.0** (Mathlib) formalization resolving David Aldous's open problem on topological realizations and compactifications of limits of sequences of finite reversible Markov chains without $L^2$-cutoff.

---

## Summary of Main Results

1. **Spectral Breakdown & Impossibility of Universal Weights (Section 3):**
   - Exact spectral identity for Aldous's time-weighted $L^2$ transition-density metric:
     $$d(x_1,x_2)^2 = \sum_{i\in I} \frac{(\nu_i(x_1)-\nu_i(x_2))^2}{1 - 2\ln\lambda_i}.$$
   - Divergence $\mathbb{E}[d^2] = \infty$ for all admissible log-power spectra $\lambda_i = e^{-A(\ln(i+1))^p}$ ($p>1$), realized by explicit irreducible finite reversible chains with uniform stationary distributions.
   - No chain-independent measurable weight $w(t)>0$ yields $\sum_{i\in I} c_i < \infty$ universally.
   - The chain-dependent universal weight $w^*(t) = e^{-t}\min(1, G(2t)^{-2})$ succeeds universally with the sharp bound $\sum_{i\in I} c_i \le 1/4$.

2. **Unconditional Ray–Knight Compactification (Section 4):**
   - Without $L^\infty$ eigenfunction bounds, Gelfand duality on a separable resolvent-invariant commutative $C^*$-algebra produces a compact metric measure space $(K, d_K, \mu)$ carrying a Ray semigroup $(P_t)_{t\ge 0}$.
   - The non-branching set $K_0$ is a $G_\delta$ Polish space of full $\mu$-measure carrying a Borel right process.
   - Exact necessary and sufficient criteria for $C(K)$-Feller continuity.

3. **Strong Feller Regime (Section 5):**
   - Under condition $(A_w)$ ($\sum_{i\in I} c_i \|\nu_i\|_{L^\infty(\pi)}^2 < \infty$), the semigroup is strong Feller and Lipschitz in the weighted Hilbert metric $d_w$, with uniform time continuity.

4. **Two-Hub Star Branch Point & $C_0$-Feller No-Go Theorem (Section 6):**
   - An explicit reversible two-hub weighted star (`star`) exhibits a Ray branch point $z \in K \setminus K_0$ with $P_{0+}(z,\cdot) = \frac{1}{2}(\delta_{\Phi_w(a)} + \delta_{\Phi_w(b)}) \ne \delta_z$.
   - `star` admits **no** locally compact Hausdorff $C_0$-Feller realization, disproving the literal Feller conjecture in general.
   - Strict regularity hierarchy: $(A_{w^*}) \subsetneq (UD) = \bigcup_{w\text{ adm.}} (A_w) \subsetneq \text{Def. 2.6}$ (witnessed by `star` and `sqrtstar`).

5. **Metric Comparison (Section 7):**
   - Infinite diameter $\operatorname{diam}(\Omega_0, d_{w^*}) = +\infty$ on `star`.
   - Local equivalence between $d_w$ and $d_K$ under uniform $\ell^2$-tail tightness, and failure without it.
   - Bounded rescaled metric $d_\psi$ using $\psi_i = \arctan\circ\nu_i$ with $d_\psi \le \pi/2$, uniformly equivalent to $d_K$ when $\{\Gamma(\psi_i)\}$ separates points of $K$.

---

## Lean 4.36.0 Formalization

The formalization resides in [`lean/CompactMC/`](lean/CompactMC/) and comprises **7 modules** (10,101 lines, **134 public theorems and lemmas**) compiled against **Lean 4.36.0** and Mathlib (`rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with:

- **0 errors**, **0 warnings**
- **0 `sorry`**, **0 `admit`**, **0 custom `axiom`s**
- Every public theorem/lemma depends strictly on subsets of Lean's three standard axioms: `[propext, Classical.choice, Quot.sound]`.

| Module | Section(s) | Main Formalized Content |
| :--- | :---: | :--- |
| `CompactMC/Core.lean` | 2, 5, 6 | Pseudofinite chain structures, spectral identity helpers, two-atom dichotomy, $(UD) \iff \exists (A_w)$ |
| `CompactMC/Weights.lean` | 3 | Aldous spectral identity, log-power divergence, no-universal-weight theorem, universal $w^*$ repair ($\le 1/4$), phase boundary |
| `CompactMC/Realizations.lean` | 3 | Circle kernel positivity & divergence, block-fractal kernel bounds, explicit finite reversible chains & divergence |
| `CompactMC/RayCompactification.lean` | 4 | Resolvent-invariant $C^*$-algebra, Bochner resolvent, Gelfand separation, $G_\delta$ Polish $K_0$, $C(K)$-Feller equivalence |
| `CompactMC/StrongFeller.lean` | 5 | Hilbert box compactness, $L^2$ Lipschitz extension, strong Feller regularity, uniform time continuity, Feller at $0$ |
| `CompactMC/StarNoGo.lean` | 6 | Two-hub star secular roots & eigenfunction bounds, topology-independent $C_0$-Feller No-Go theorem, `sqrtstar` divergence |
| `CompactMC/MetricComparison.lean` | 7 | Infinite $d_{w^*}$-diameter, $d_w \leftrightarrow d_K$ local comparison under tail tightness, bounded $d_\psi$ continuity & equivalence |

Classical external theorems (Ray's theorem and the Riesz–Markov–Kakutani dual representation) are isolated explicitly as `structure` hypotheses rather than axioms.

---

## Reproducing the Formalization and Figures

### Build & Verify Lean 4 Modules

```bash
cd lean
lake exe cache get
lake build
```

On Windows PowerShell, you can also run the verification script `lean/build_and_verify.ps1` (after adjusting the local toolchain/cache paths at the top if needed).

### Reproduce Figures

```bash
python paper/make_figures.py
```

This regenerates all six figures in `paper/figures/` (`fig1_lower_cutoff.png` through `fig6_metric_diameter.png`).

---

## AI Assistance & Disclaimer

**AI assistance.** Mathematical exploration, proof development, numerical verification, iterative critical review, and manuscript preparation were conducted with substantial assistance from **DeepSeek V4.1 Flash 1017**, **Gemini 4 Hydrogen**, and **Gemini 4 Neon**. This manuscript was developed with substantial AI assistance and is accordingly released as an open preprint and formal artifact, with no plans for traditional journal submission.

**Disclaimer.** This work was conducted independently by the author in a personal capacity, without the use of employer resources, and does not represent the views, sponsorship, or endorsement of Jiangsu Hengrui Pharmaceuticals Co., Ltd.

---

## License

This repository is licensed under the **MIT + NO CLAUDE License (MITNC-1.0)** (`LicenseRef-MITNC-1.0`). See [`LICENSE`](LICENSE) for full terms.
