import CompactMC.Core

set_option autoImplicit false

open scoped Topology BigOperators Matrix
open MeasureTheory Set Filter

namespace CompactMC

/-!
# Metric Comparison: Infinite `d_{w*}`-Diameter, Non-Circular Tail-Tightness Converse, and `d_ψ`

This module formalizes Section 7 of `paper/manuscript.md`:

- **Section 7 (Theorem 7.1)**: `infinite_dwStar_diameter`
- **Section 7 (Proposition 7.2(a))**: `l2_diff_tendsto_zero_of_dw_tendsto`,
  `dw_tendsto_implies_resolvent_tendsto`
- **Section 7 (Proposition 7.2(b))**: `matrix_invertible_near_one`,
  `bounded_prefixes_of_tail_tight`, `bounded_prefixes_from_P1_and_tail_tight`,
  `dw_tendsto_of_coord_tendsto_and_tail_tight`
- **Section 7 (Proposition 7.3)**: `dpsi_bound_pi_sq_div_four`, `dPsi`, `dPsi_self`,
  `dPsi_nonneg`, `dPsi_comm`, `dPsi_triangle`, `dPsi_continuous`, `dPsi_eq_zero_iff`,
  `WithDPsi`, `metricSpaceOfDPsi`, `dpsi_continuous_pseudometric_and_uniform_equiv`
-/

/-! ## 0. Elementary Helpers -/

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => -Real.exp (-a * t) / a) (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const a).continuousOn
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-a * t) / a) (Real.exp (-a * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have h1 := hlin.exp.neg.div_const a
    exact h1.congr_deriv (by field_simp [ha.ne'])
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-a * t) / a) atTop (nhds 0) := by
    have hmul : Tendsto (fun t : ℝ => a * t) atTop atTop := tendsto_id.const_mul_atTop ha
    have h1 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) := by
      have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      simpa [Function.comp_def, neg_mul] using hcomp
    simpa using h1.neg.div_const a
  exact integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt (by simp)) hderiv (fun _ _ => le_of_lt (Real.exp_pos _)) hlim

private lemma pow_three_le_two_pow {n : ℕ} (hn : 10 ≤ n) : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hge : (10 : ℝ) ≤ ((k + 10 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ k + 10)
    have hstep : (((k + 1 + 10 : ℕ) : ℝ)) ^ 3 ≤ 2 * ((k + 10 : ℕ) : ℝ) ^ 3 := by
      have hcast : ((k + 1 + 10 : ℕ) : ℝ) = ((k + 10 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hnonneg : 0 ≤ ((k + 10 : ℕ) : ℝ) ^ 2 * (((k + 10 : ℕ) : ℝ) - 10) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    have hpow : (2 : ℝ) ^ (k + 1 + 10) = 2 * (2 : ℝ) ^ (k + 10) := by
      rw [show k + 1 + 10 = (k + 10) + 1 by omega, pow_succ]; ring
    rw [hpow]
    linarith [ih (by omega)]

private lemma sqrt_sum_add_sq_le {s : Finset ℕ} (a b : ℕ → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have hA_nn : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB_nn : 0 ≤ ∑ i ∈ s, (b i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hprod_le : ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
    have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤
        (Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      exact hcs
    have hrhs_nn : 0 ≤ Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq hrhs_nn)
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, (a i) ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, (b i) ^ 2) := by
    have h := Finset.sum_congr (s₁ := s) rfl (fun i _ => show (a i + b i) ^ 2 = (a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2 by ring)
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_le : ∑ i ∈ s, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    linarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsum_le

/-! ## 1. Theorem 7.1 — Infinite `d_{w*}`-Diameter -/

/-- **Theorem 7.1 (`paper/manuscript.md`, Section 7):**
If `c n ≥ C₁ / (2^n * n^2)` and `|ν_diff n| ≥ C₂ * 2^n` for all `n ≥ 1` (with `C₁, C₂ > 0`),
then `c n * (ν_diff n)^2 → +∞` as `n → ∞`, so the weighted metric `d_{w*}` has infinite diameter. -/
theorem infinite_dwStar_diameter (c ν_diff : ℕ → ℝ)
    (hc_lb : ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n → C₁ / ((2 : ℝ) ^ n * (n : ℝ) ^ 2) ≤ c n)
    (hν_lb : ∃ C₂ > 0, ∀ n : ℕ, 1 ≤ n → C₂ * (2 : ℝ) ^ n ≤ |ν_diff n|) :
    Tendsto (fun n : ℕ => c n * (ν_diff n) ^ 2) atTop atTop := by
  obtain ⟨C₁, hC₁, hC₁_lb⟩ := hc_lb
  obtain ⟨C₂, hC₂, hC₂_lb⟩ := hν_lb
  have hlin : Tendsto (fun n : ℕ => (C₁ * C₂ ^ 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 10] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hc_ge := hC₁_lb n hn1
  have hν_ge : C₂ ^ 2 * ((2 : ℝ) ^ n) ^ 2 ≤ (ν_diff n) ^ 2 := by
    have h1 := hC₂_lb n hn1
    have hsq := mul_self_le_mul_self (by positivity) h1
    rw [← sq, ← sq, sq_abs, mul_pow] at hsq
    exact hsq
  have hprod : C₁ * C₂ ^ 2 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) ≤ c n * (ν_diff n) ^ 2 := by
    have h1 : (C₁ / ((2 : ℝ) ^ n * (n : ℝ) ^ 2)) * (C₂ ^ 2 * ((2 : ℝ) ^ n) ^ 2) ≤
        c n * (ν_diff n) ^ 2 :=
      mul_le_mul hc_ge hν_ge (by positivity) (le_trans (by positivity) hc_ge)
    have hsimp : (C₁ / ((2 : ℝ) ^ n * (n : ℝ) ^ 2)) * (C₂ ^ 2 * ((2 : ℝ) ^ n) ^ 2) =
        C₁ * C₂ ^ 2 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
      field_simp [h2n_pos.ne', hn_pos.ne']
    linarith
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
    calc (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ n := pow_three_le_two_pow hn
  have hmul : C₁ * C₂ ^ 2 * (n : ℝ) ≤ C₁ * C₂ ^ 2 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hn_le (by positivity)
  linarith

/-! ## 2. Proposition 7.2(a)–(b) — Local Comparison & Non-Circular Tail-Tightness Converse -/

/-- **Proposition 7.2(a), `L²` Step (`paper/manuscript.md`, Section 7):**
By Lemma 5.1 (`l2_diff_le_dw_div_W`), `d_w(x_n, x) → 0` implies
`‖p_t(x_n, ·) - p_t(x, ·)‖_{L²}^2 → 0` for every `t > 0`. -/
theorem l2_diff_tendsto_zero_of_dw_tendsto
    (S : SpectralData) (aw : AdmissibleWeight S)
    (ν_diff : ℕ → ℕ → ℝ)
    (hsum : ∀ n : ℕ, Summable (fun i => aw.c i * (ν_diff n i) ^ 2))
    (hdw : Tendsto (fun n : ℕ => ∑' i, aw.c i * (ν_diff n i) ^ 2) atTop (nhds 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∑' i, (S.lam i) ^ (2 * t) * (ν_diff n i) ^ 2) atTop (nhds 0) := by
  have hdiv : Tendsto (fun n : ℕ => (∑' i, aw.c i * (ν_diff n i) ^ 2) / aw.W t) atTop (nhds 0) := by
    simpa using hdw.div_const (aw.W t)
  refine squeeze_zero
    (fun n => tsum_nonneg (fun i => mul_nonneg (S.rpow_nonneg i _) (sq_nonneg _)))
    (fun n => (l2_diff_le_dw_div_W S aw (ν_diff n) (hsum n) ht).2)
    hdiv

/-- **Proposition 7.2(a), Resolvent Convergence (`paper/manuscript.md`, Section 7):**
If `d_w(x_n, x) → 0`, then for any bounded observable (`|g| ≤ M`) with kernel difference
`g_diff n t = P_t g(x_n) - P_t g(x)`, dominated convergence against `e^{-rt}` gives
`R_r g(x_n) - R_r g(x) → 0` for every `r > 0`. -/
theorem dw_tendsto_implies_resolvent_tendsto
    (S : SpectralData) (aw : AdmissibleWeight S)
    (ν_diff : ℕ → ℕ → ℝ)
    (hsum : ∀ n : ℕ, Summable (fun i => aw.c i * (ν_diff n i) ^ 2))
    (hdw : Tendsto (fun n : ℕ => ∑' i, aw.c i * (ν_diff n i) ^ 2) atTop (nhds 0))
    (g_diff : ℕ → ℝ → ℝ) {M r : ℝ} (_hM : 0 ≤ M) (hr : 0 < r)
    (hmeas : ∀ n : ℕ, AEStronglyMeasurable (g_diff n) (volume.restrict (Ioi (0 : ℝ))))
    (hcs : ∀ n t, 0 < t →
      |g_diff n t| ≤ M * Real.sqrt (∑' i, (S.lam i) ^ (2 * t) * (ν_diff n i) ^ 2))
    (hbdd : ∀ n t, 0 < t → |g_diff n t| ≤ 2 * M) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * g_diff n t) atTop (nhds 0) := by
  have h0 : (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by simp
  nth_rw 2 [h0]
  have hhexp : Continuous (fun t : ℝ => Real.exp (-r * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ => Real.exp (-r * t) * (2 * M))
    (fun n => hhexp.aestronglyMeasurable.mul (hmeas n))
    ((integrableOn_exp_neg_mul_Ioi hr).mul_const (2 * M))
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hbdd n t (mem_Ioi.mp ht)) (le_of_lt (Real.exp_pos _)))
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hl2 := l2_diff_tendsto_zero_of_dw_tendsto S aw ν_diff hsum hdw ht0
  have hsqrt : Tendsto (fun n : ℕ => M * Real.sqrt (∑' i, (S.lam i) ^ (2 * t) * (ν_diff n i) ^ 2))
      atTop (nhds 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hl2
    simpa [Real.sqrt_zero] using h1.const_mul M
  have hg_zero : Tendsto (fun n : ℕ => g_diff n t) atTop (nhds 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hcs n t ht0) hsqrt
  simpa using hg_zero.const_mul (Real.exp (-r * t))

/-- **Proposition 7.2(b), Invertibility Near the Identity (`paper/manuscript.md`, Section 7):**
If a sequence of real `J × J` matrices `A M` converges entrywise to `1`, then some `A M₀` is
invertible (`IsUnit (A M₀)`). -/
theorem matrix_invertible_near_one {J : ℕ} (A : ℕ → Matrix (Fin J) (Fin J) ℝ)
    (hA : Tendsto A atTop (nhds (1 : Matrix (Fin J) (Fin J) ℝ))) :
    ∃ M₀ : ℕ, IsUnit (A M₀) := by
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin J) (Fin J) ℝ → ℝ) :=
    continuous_id.matrix_det
  have hdet_lim : Tendsto (fun M : ℕ => (A M).det) atTop (nhds 1) := by
    simpa [Function.comp_def, Matrix.det_one] using (hdet_cont.tendsto 1).comp hA
  obtain ⟨M₀, hM₀⟩ := (hdet_lim.eventually (compl_singleton_mem_nhds one_ne_zero)).exists
  exact ⟨M₀, (Matrix.isUnit_iff_isUnit_det (A M₀)).mpr (isUnit_iff_ne_zero.mpr hM₀)⟩

/-- **Proposition 7.2(b), Non-Circular Bounded-Prefix Lemma (`paper/manuscript.md`, Section 7):**
From uniform tail tightness `∑_{j ≥ J} c_j ν_j(x_n)^2 ≤ 1`, positivity `λ_j > 0`, and a sequence
of matrices `A M → 1` with `|∑_{j < J} A M i j * (λ_j ν_j(x_n))| ≤ B M` uniformly in `n`,
the full `ℓ²` norms `(∑_{j < J} c_j ν_j(x_n)^2) + (∑_{j ≥ J} c_j ν_j(x_n)^2)` are uniformly bounded. -/
theorem bounded_prefixes_of_tail_tight
    (J : ℕ) (c lam : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
    (hc_nn : ∀ j : ℕ, 0 ≤ c j)
    (htail : ∀ n : ℕ, (∑' j : ℕ, if J ≤ j then c j * (ν j n) ^ 2 else 0) ≤ 1)
    (hlam_pos : ∀ j : ℕ, 0 < lam j)
    (A : ℕ → Matrix (Fin J) (Fin J) ℝ)
    (hA : Tendsto A atTop (nhds (1 : Matrix (Fin J) (Fin J) ℝ)))
    (B : ℕ → ℝ)
    (hbound : ∀ (M : ℕ) (i : Fin J) (n : ℕ),
      |∑ j : Fin J, A M i j * (lam j.val * ν j.val n)| ≤ B M) :
    ∃ C_star : ℝ, ∀ n : ℕ,
      (∑ j : Fin J, c j.val * (ν j.val n) ^ 2) +
        (∑' j : ℕ, if J ≤ j then c j * (ν j n) ^ 2 else 0) ≤ C_star := by
  obtain ⟨M₀, hM₀⟩ := matrix_invertible_near_one A hA
  have hdet : IsUnit (A M₀).det := (Matrix.isUnit_iff_isUnit_det (A M₀)).mp hM₀
  let Ainv : Matrix (Fin J) (Fin J) ℝ := (A M₀)⁻¹
  have hinv : Ainv * A M₀ = 1 := Matrix.nonsing_inv_mul (A M₀) hdet
  let K₀ : ℝ := max (B M₀) 0
  have hK₀_nn : 0 ≤ K₀ := le_max_right _ _
  let D : Fin J → ℝ := fun j => ((∑ i : Fin J, |Ainv j i|) * K₀) / lam j.val
  have hD_nn : ∀ j : Fin J, 0 ≤ D j := fun j =>
    div_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hK₀_nn)
      (le_of_lt (hlam_pos j.val))
  refine ⟨(∑ j : Fin J, c j.val * (D j) ^ 2) + 1, fun n => ?_⟩
  let v : Fin J → ℝ := fun j => lam j.val * ν j.val n
  let w : Fin J → ℝ := (A M₀).mulVec v
  have hv_eq : v = Ainv.mulVec w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hpref : ∑ j : Fin J, c j.val * (ν j.val n) ^ 2 ≤ ∑ j : Fin J, c j.val * (D j) ^ 2 := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hvj_bd : |v j| ≤ (∑ i : Fin J, |Ainv j i|) * K₀ := by
      have heq : v j = ∑ i : Fin J, Ainv j i * w i := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hv_eq j
      rw [heq]
      calc |∑ i : Fin J, Ainv j i * w i|
          ≤ ∑ i : Fin J, |Ainv j i * w i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin J, |Ainv j i| * |w i| := by
            refine Finset.sum_congr rfl (fun i _ => abs_mul _ _)
        _ ≤ ∑ i : Fin J, |Ainv j i| * K₀ := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hwi : |w i| ≤ K₀ := by
              have h1 : |w i| ≤ B M₀ := by
                simpa [w, v, Matrix.mulVec, dotProduct] using hbound M₀ i n
              exact le_trans h1 (le_max_left _ _)
            exact mul_le_mul_of_nonneg_left hwi (abs_nonneg _)
        _ = (∑ i : Fin J, |Ainv j i|) * K₀ := (Finset.sum_mul _ _ _).symm
    have hν_bd : |ν j.val n| ≤ D j := by
      dsimp [v] at hvj_bd
      rw [abs_mul, abs_of_pos (hlam_pos j.val)] at hvj_bd
      exact (le_div_iff₀' (hlam_pos j.val)).mpr hvj_bd
    have hsq : (ν j.val n) ^ 2 ≤ (D j) ^ 2 := by
      have h := mul_self_le_mul_self (abs_nonneg _) hν_bd
      rwa [← sq, sq_abs, ← sq] at h
    exact mul_le_mul_of_nonneg_left hsq (hc_nn j.val)
  exact add_le_add hpref (htail n)

/-- **Proposition 7.2(b), Explicit `(2 + W₁^(-1/2)) * M` Right-Hand Side Bound:**
Derives the uniform bound `|∑_{j < J} A M i j * (λ_j ν_j(x_n))| ≤ (2 + W₁^(-1/2)) * M`
from `|P₁ g_M^(i)(x_n)| ≤ M`, `|⟨g_M^(i), 1⟩| ≤ M`, Bessel's inequality `∑' j, (coeff M i j)^2 ≤ M^2`,
and the tail tightness bound `∑_{j ≥ J} c_j ν_j(x_n)^2 ≤ 1` via Cauchy–Schwarz and Lemma 5.1. -/
theorem bounded_prefixes_from_P1_and_tail_tight
    (J : ℕ) (c lam : ℕ → ℝ) (ν : ℕ → ℕ → ℝ) (W₁ : ℝ) (hW₁ : 0 < W₁)
    (hc_nn : ∀ j : ℕ, 0 ≤ c j)
    (htail_sum : ∀ n : ℕ, Summable (fun j : ℕ => if J ≤ j then c j * (ν j n) ^ 2 else 0))
    (htail : ∀ n : ℕ, (∑' j : ℕ, if J ≤ j then c j * (ν j n) ^ 2 else 0) ≤ 1)
    (hlam_pos : ∀ j : ℕ, 0 < lam j)
    (hlam_sq : ∀ j : ℕ, (lam j) ^ 2 ≤ c j / W₁)
    (A : ℕ → Matrix (Fin J) (Fin J) ℝ)
    (hA : Tendsto A atTop (nhds (1 : Matrix (Fin J) (Fin J) ℝ)))
    (P1_g : ℕ → Fin J → ℕ → ℝ)
    (inner_one : ℕ → Fin J → ℝ)
    (coeff : ℕ → Fin J → ℕ → ℝ)
    (hP1_bd : ∀ M i n, |P1_g M i n| ≤ (M : ℝ))
    (hone_bd : ∀ M i, |inner_one M i| ≤ (M : ℝ))
    (hcoeff_sum : ∀ M i, Summable (fun j : ℕ => (coeff M i j) ^ 2))
    (hcoeff_bd : ∀ M i, (∑' j : ℕ, (coeff M i j) ^ 2) ≤ (M : ℝ) ^ 2)
    (hspec_eq : ∀ M i n,
      (∑ j : Fin J, A M i j * (lam j.val * ν j.val n)) =
        P1_g M i n - inner_one M i -
          ∑' j : ℕ, if J ≤ j then lam j * coeff M i j * ν j n else 0) :
    ∃ C_star : ℝ, ∀ n : ℕ,
      (∑ j : Fin J, c j.val * (ν j.val n) ^ 2) +
        (∑' j : ℕ, if J ≤ j then c j * (ν j n) ^ 2 else 0) ≤ C_star := by
  refine bounded_prefixes_of_tail_tight J c lam ν hc_nn htail hlam_pos A hA
    (fun M => (2 + W₁ ^ (-(1 / 2 : ℝ))) * (M : ℝ)) (fun M i n => ?_)
  rw [hspec_eq M i n]
  -- Bound the tail series by `W₁^(-1/2) * M` via finite Cauchy–Schwarz.
  have htail_abs_bd :
      |∑' j : ℕ, if J ≤ j then lam j * coeff M i j * ν j n else 0| ≤
        W₁ ^ (-(1 / 2 : ℝ)) * (M : ℝ) := by
    have hlam_le : ∀ j : ℕ, lam j ≤ W₁ ^ (-(1 / 2 : ℝ)) * Real.sqrt (c j) := by
      intro j
      have h1 : (lam j) ^ 2 ≤ (W₁ ^ (-(1 / 2 : ℝ)) * Real.sqrt (c j)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hc_nn j)]
        nth_rw 2 [← Real.rpow_natCast]
        rw [← Real.rpow_mul (le_of_lt hW₁)]
        norm_num
        rw [Real.rpow_neg_one, inv_mul_eq_div]
        exact hlam_sq j
      have hrhs_nn : 0 ≤ W₁ ^ (-(1 / 2 : ℝ)) * Real.sqrt (c j) :=
        mul_nonneg (Real.rpow_nonneg (le_of_lt hW₁) _) (Real.sqrt_nonneg _)
      nlinarith [hlam_pos j]
    have hrange_le : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, |if J ≤ j then lam j * coeff M i j * ν j n else 0| ≤
          W₁ ^ (-(1 / 2 : ℝ)) * (M : ℝ) := by
      intro N
      have hpt : ∑ j ∈ Finset.range N, |if J ≤ j then lam j * coeff M i j * ν j n else 0| ≤
          W₁ ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ Finset.range N, |coeff M i j| *
              (if J ≤ j then Real.sqrt (c j) * |ν j n| else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun j _ => ?_)
        split_ifs
        · rw [abs_mul, abs_mul, abs_of_pos (hlam_pos j)]
          have h1 := mul_le_mul_of_nonneg_right (hlam_le j)
            (mul_nonneg (abs_nonneg (coeff M i j)) (abs_nonneg (ν j n)))
          calc lam j * |coeff M i j| * |ν j n|
              = lam j * (|coeff M i j| * |ν j n|) := by ring
            _ ≤ W₁ ^ (-(1 / 2 : ℝ)) * Real.sqrt (c j) * (|coeff M i j| * |ν j n|) := h1
            _ = W₁ ^ (-(1 / 2 : ℝ)) * (|coeff M i j| * (Real.sqrt (c j) * |ν j n|)) := by ring
        · simp
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun j => |coeff M i j|)
        (fun j => if J ≤ j then Real.sqrt (c j) * |ν j n| else 0)
      have hS1 : ∑ j ∈ Finset.range N, |coeff M i j| ^ 2 ≤ (M : ℝ) ^ 2 := by
        have heq : ∑ j ∈ Finset.range N, |coeff M i j| ^ 2 =
            ∑ j ∈ Finset.range N, (coeff M i j) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => sq_abs _)
        rw [heq]
        exact le_trans ((hcoeff_sum M i).sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _))
          (hcoeff_bd M i)
      have hS2 : ∑ j ∈ Finset.range N, (if J ≤ j then Real.sqrt (c j) * |ν j n| else 0) ^ 2 ≤ 1 := by
        have heq : ∑ j ∈ Finset.range N, (if J ≤ j then Real.sqrt (c j) * |ν j n| else 0) ^ 2 =
            ∑ j ∈ Finset.range N, (if J ≤ j then c j * (ν j n) ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs
          · rw [mul_pow, Real.sq_sqrt (hc_nn j), sq_abs]
          · simp
        rw [heq]
        exact le_trans ((htail_sum n).sum_le_tsum (Finset.range N)
          (fun j _ => by split_ifs; exact mul_nonneg (hc_nn j) (sq_nonneg _); exact le_rfl))
          (htail n)
      have hsum_sq : (∑ j ∈ Finset.range N, |coeff M i j| *
          (if J ≤ j then Real.sqrt (c j) * |ν j n| else 0)) ^ 2 ≤ (M : ℝ) ^ 2 := by
        calc _ ≤ (∑ j ∈ Finset.range N, |coeff M i j| ^ 2) *
                (∑ j ∈ Finset.range N, (if J ≤ j then Real.sqrt (c j) * |ν j n| else 0) ^ 2) := hcs
          _ ≤ (M : ℝ) ^ 2 * 1 := mul_le_mul hS1 hS2
                (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
          _ = (M : ℝ) ^ 2 := mul_one _
      have hsum_le_M : ∑ j ∈ Finset.range N, |coeff M i j| *
          (if J ≤ j then Real.sqrt (c j) * |ν j n| else 0) ≤ (M : ℝ) := by
        have hnn : 0 ≤ ∑ j ∈ Finset.range N, |coeff M i j| *
            (if J ≤ j then Real.sqrt (c j) * |ν j n| else 0) :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _)
            (by split_ifs; exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _); exact le_rfl))
        nlinarith [Nat.cast_nonneg (α := ℝ) M]
      exact le_trans hpt (mul_le_mul_of_nonneg_left hsum_le_M
        (Real.rpow_nonneg (le_of_lt hW₁) _))
    have hsum_abs : Summable (fun j : ℕ => ‖if J ≤ j then lam j * coeff M i j * ν j n else 0‖) :=
      summable_of_sum_range_le (fun _ => norm_nonneg _) (fun N => by
        simpa [Real.norm_eq_abs] using hrange_le N)
    calc |∑' j : ℕ, if J ≤ j then lam j * coeff M i j * ν j n else 0|
        = ‖∑' j : ℕ, if J ≤ j then lam j * coeff M i j * ν j n else 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j : ℕ, ‖if J ≤ j then lam j * coeff M i j * ν j n else 0‖ :=
          norm_tsum_le_tsum_norm hsum_abs
      _ ≤ W₁ ^ (-(1 / 2 : ℝ)) * (M : ℝ) :=
          hsum_abs.tsum_le_of_sum_range_le (fun N => by simpa [Real.norm_eq_abs] using hrange_le N)
  have htri1 := abs_sub (P1_g M i n - inner_one M i)
    (∑' j : ℕ, if J ≤ j then lam j * coeff M i j * ν j n else 0)
  have htri2 := abs_sub (P1_g M i n) (inner_one M i)
  linarith [hP1_bd M i n, hone_bd M i]

/-- **Proposition 7.2(b), Tail Split & Fatou `4ε` Finish (`paper/manuscript.md`, Section 7):**
Given coordinatewise convergence `ν i n → ν_lim i` and uniform `ℓ²`-tail tightness, the limit
sequence inherits the same tail bounds and `∑' i, c i * (ν i n - ν_lim i)^2 → 0`. -/
theorem dw_tendsto_of_coord_tendsto_and_tail_tight
    (c : ℕ → ℝ) (hc_nn : ∀ i : ℕ, 0 ≤ c i)
    (ν : ℕ → ℕ → ℝ) (ν_lim : ℕ → ℝ)
    (hcoord : ∀ i : ℕ, Tendsto (fun n : ℕ => ν i n) atTop (nhds (ν_lim i)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ n : ℕ,
      Summable (fun i : ℕ => if J ≤ i then c i * (ν i n) ^ 2 else 0) ∧
      (∑' i : ℕ, if J ≤ i then c i * (ν i n) ^ 2 else 0) ≤ ε) :
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      Summable (fun i : ℕ => if J ≤ i then c i * (ν_lim i) ^ 2 else 0) ∧
      (∑' i : ℕ, if J ≤ i then c i * (ν_lim i) ^ 2 else 0) ≤ ε) ∧
    (∀ n : ℕ, Summable (fun i : ℕ => c i * (ν i n - ν_lim i) ^ 2)) ∧
    Tendsto (fun n : ℕ => ∑' i : ℕ, c i * (ν i n - ν_lim i) ^ 2) atTop (nhds 0) := by
  -- Step 1: Fatou for `tsum` of non-negative reals transfers tail tightness to `ν_lim`.
  have hlim_tight : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      Summable (fun i : ℕ => if J ≤ i then c i * (ν_lim i) ^ 2 else 0) ∧
      (∑' i : ℕ, if J ≤ i then c i * (ν_lim i) ^ 2 else 0) ≤ ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := htight ε hε
    have hrange : ∀ N : ℕ,
        ∑ i ∈ Finset.range N, (if J ≤ i then c i * (ν_lim i) ^ 2 else 0) ≤ ε := by
      intro N
      have hlim_N : Tendsto (fun n : ℕ =>
          ∑ i ∈ Finset.range N, (if J ≤ i then c i * (ν i n) ^ 2 else 0)) atTop
          (nhds (∑ i ∈ Finset.range N, (if J ≤ i then c i * (ν_lim i) ^ 2 else 0))) := by
        induction N with
        | zero => simp
        | succ k ih =>
          simp only [Finset.sum_range_succ]
          refine ih.add ?_
          split_ifs
          · exact ((hcoord k).pow 2).const_mul (c k)
          · exact tendsto_const_nhds
      exact le_of_tendsto' hlim_N (fun n =>
        le_trans ((hJ n).1.sum_le_tsum (Finset.range N)
          (fun i _ => by split_ifs; exact mul_nonneg (hc_nn i) (sq_nonneg _); exact le_rfl))
          (hJ n).2)
    have hsum_lim : Summable (fun i : ℕ => if J ≤ i then c i * (ν_lim i) ^ 2 else 0) :=
      summable_of_sum_range_le
        (fun i => by split_ifs; exact mul_nonneg (hc_nn i) (sq_nonneg _); exact le_rfl) hrange
    exact ⟨J, hsum_lim, hsum_lim.tsum_le_of_sum_range_le hrange⟩
  -- Step 2: Summability of `c i * (ν i n - ν_lim i)^2` for every `n`.
  have hsum_diff : ∀ n : ℕ, Summable (fun i : ℕ => c i * (ν i n - ν_lim i) ^ 2) := by
    obtain ⟨J₁, hJ₁⟩ := htight 1 zero_lt_one
    obtain ⟨J₂, hJ₂_sum, _⟩ := hlim_tight 1 zero_lt_one
    let J := max J₁ J₂
    intro n
    rw [← summable_nat_add_iff J]
    have h1 : Summable (fun k : ℕ => c (k + J) * (ν (k + J) n) ^ 2) := by
      have hs := (summable_nat_add_iff J).mpr (hJ₁ n).1
      refine hs.congr (fun k => ?_)
      have hge : J₁ ≤ k + J := le_trans (le_max_left J₁ J₂) (Nat.le_add_left J k)
      rw [ite_eq_left hge]
    have h2 : Summable (fun k : ℕ => c (k + J) * (ν_lim (k + J)) ^ 2) := by
      have hs := (summable_nat_add_iff J).mpr hJ₂_sum
      refine hs.congr (fun k => ?_)
      have hge : J₂ ≤ k + J := le_trans (le_max_right J₁ J₂) (Nat.le_add_left J k)
      rw [ite_eq_left hge]
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hc_nn _) (sq_nonneg _))
      (fun k => ?_) ((h1.mul_left 2).add (h2.mul_left 2))
    nlinarith [hc_nn (k + J), sq_nonneg (ν (k + J) n + ν_lim (k + J))]
  -- Step 3: `4ε` tail split finish.
  refine ⟨hlim_tight, hsum_diff, ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / 5
  have hε : 0 < ε := by positivity
  obtain ⟨J₁, hJ₁⟩ := htight ε hε
  obtain ⟨J₂, hJ₂_sum, hJ₂_le⟩ := hlim_tight ε hε
  let J := max J₁ J₂
  have hpref_lim : Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range J, c i * (ν i n - ν_lim i) ^ 2) atTop (nhds 0) := by
    induction J with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      have hterm : Tendsto (fun n : ℕ => c k * (ν k n - ν_lim k) ^ 2) atTop (nhds 0) := by
        have h1 := (((hcoord k).sub (tendsto_const_nhds (x := ν_lim k))).pow 2).const_mul (c k)
        simpa [sub_self] using h1
      simpa using ih.add hterm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpref_lim) ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun i => mul_nonneg (hc_nn i) (sq_nonneg _)))]
  rw [← (hsum_diff n).sum_add_tsum_nat_add J]
  have hpref_lt : ∑ i ∈ Finset.range J, c i * (ν i n - ν_lim i) ^ 2 < ε := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hc_nn i) (sq_nonneg _)))] at h
  have htail_1 : ∑' k : ℕ, c (k + J) * (ν (k + J) n) ^ 2 ≤ ε := by
    have hsum_k : Summable (fun k : ℕ => c (k + J) * (ν (k + J) n) ^ 2) := by
      refine ((summable_nat_add_iff J).mpr (hJ₁ n).1).congr (fun k => ?_)
      rw [ite_eq_left (le_trans (le_max_left J₁ J₂) (Nat.le_add_left J k))]
    have hle_full : ∑' k : ℕ, c (k + J) * (ν (k + J) n) ^ 2 ≤
        ∑' i : ℕ, if J₁ ≤ i then c i * (ν i n) ^ 2 else 0 := by
      refine hsum_k.tsum_le_of_sum_range_le (fun m => ?_)
      calc ∑ k ∈ Finset.range m, c (k + J) * (ν (k + J) n) ^ 2
          = ∑ k ∈ Finset.range m, (if J₁ ≤ k + J then c (k + J) * (ν (k + J) n) ^ 2 else 0) :=
              Finset.sum_congr rfl (fun k _ => by rw [ite_eq_left (le_trans (le_max_left J₁ J₂) (Nat.le_add_left J k))])
        _ = ∑ i ∈ (Finset.range m).image (· + J), (if J₁ ≤ i then c i * (ν i n) ^ 2 else 0) := by
              rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
        _ ≤ ∑' i : ℕ, if J₁ ≤ i then c i * (ν i n) ^ 2 else 0 :=
              (hJ₁ n).1.sum_le_tsum _ (fun i _ => by split_ifs; exact mul_nonneg (hc_nn i) (sq_nonneg _); exact le_rfl)
    exact le_trans hle_full (hJ₁ n).2
  have htail_2 : ∑' k : ℕ, c (k + J) * (ν_lim (k + J)) ^ 2 ≤ ε := by
    have hsum_k : Summable (fun k : ℕ => c (k + J) * (ν_lim (k + J)) ^ 2) := by
      refine ((summable_nat_add_iff J).mpr hJ₂_sum).congr (fun k => ?_)
      rw [ite_eq_left (le_trans (le_max_right J₁ J₂) (Nat.le_add_left J k))]
    have hle_full : ∑' k : ℕ, c (k + J) * (ν_lim (k + J)) ^ 2 ≤
        ∑' i : ℕ, if J₂ ≤ i then c i * (ν_lim i) ^ 2 else 0 := by
      refine hsum_k.tsum_le_of_sum_range_le (fun m => ?_)
      calc ∑ k ∈ Finset.range m, c (k + J) * (ν_lim (k + J)) ^ 2
          = ∑ k ∈ Finset.range m, (if J₂ ≤ k + J then c (k + J) * (ν_lim (k + J)) ^ 2 else 0) :=
              Finset.sum_congr rfl (fun k _ => by rw [ite_eq_left (le_trans (le_max_right J₁ J₂) (Nat.le_add_left J k))])
        _ = ∑ i ∈ (Finset.range m).image (· + J), (if J₂ ≤ i then c i * (ν_lim i) ^ 2 else 0) := by
              rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
        _ ≤ ∑' i : ℕ, if J₂ ≤ i then c i * (ν_lim i) ^ 2 else 0 :=
              hJ₂_sum.sum_le_tsum _ (fun i _ => by split_ifs; exact mul_nonneg (hc_nn i) (sq_nonneg _); exact le_rfl)
    exact le_trans hle_full hJ₂_le
  have hsum_1 : Summable (fun k : ℕ => c (k + J) * (ν (k + J) n) ^ 2) :=
    ((summable_nat_add_iff J).mpr (hJ₁ n).1).congr (fun k => by
      rw [ite_eq_left (le_trans (le_max_left J₁ J₂) (Nat.le_add_left J k))])
  have hsum_2 : Summable (fun k : ℕ => c (k + J) * (ν_lim (k + J)) ^ 2) :=
    ((summable_nat_add_iff J).mpr hJ₂_sum).congr (fun k => by
      rw [ite_eq_left (le_trans (le_max_right J₁ J₂) (Nat.le_add_left J k))])
  have htail_diff : ∑' k : ℕ, c (k + J) * (ν (k + J) n - ν_lim (k + J)) ^ 2 ≤ 4 * ε := by
    calc ∑' k : ℕ, c (k + J) * (ν (k + J) n - ν_lim (k + J)) ^ 2
        ≤ ∑' k : ℕ, (2 * (c (k + J) * (ν (k + J) n) ^ 2) + 2 * (c (k + J) * (ν_lim (k + J)) ^ 2)) :=
            Summable.tsum_le_tsum
              (fun k => by nlinarith [hc_nn (k + J), sq_nonneg (ν (k + J) n + ν_lim (k + J))])
              ((summable_nat_add_iff J).mpr (hsum_diff n))
              ((hsum_1.mul_left 2).add (hsum_2.mul_left 2))
      _ = 2 * (∑' k : ℕ, c (k + J) * (ν (k + J) n) ^ 2) +
            2 * (∑' k : ℕ, c (k + J) * (ν_lim (k + J)) ^ 2) := by
            rw [(hsum_1.mul_left 2).tsum_add (hsum_2.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 4 * ε := by linarith
  have h5 : 5 * ε = δ := by dsimp [ε]; ring
  linarith

/-! ## 3. Proposition 7.3 — Bounded Rescaling `d_ψ` and Uniform Equivalence on Compact `K` -/

/-- **Proposition 7.3, `π² / 4` Universal Bound (`paper/manuscript.md`, Section 7):**
For `c i ≥ 0` with `∑' i, c i ≤ 1 / 4` and `ψ i x = arctan (ν i x)`:
1. `|ψ i x₁ - ψ i x₂| ≤ π`;
2. `c i * (ψ i x₁ - ψ i x₂)^2` is summable;
3. `∑' i, c i * (ψ i x₁ - ψ i x₂)^2 ≤ π^2 / 4`. -/
theorem dpsi_bound_pi_sq_div_four {α : Type*} (c : ℕ → ℝ) (ν : ℕ → α → ℝ)
    (hc_nn : ∀ i : ℕ, 0 ≤ c i) (hc_sum : Summable c) (hc_le : ∑' i : ℕ, c i ≤ 1 / 4) :
    let ψ : ℕ → α → ℝ := fun i x => Real.arctan (ν i x)
    (∀ i x₁ x₂, |ψ i x₁ - ψ i x₂| ≤ Real.pi) ∧
    (∀ x₁ x₂, Summable (fun i : ℕ => c i * (ψ i x₁ - ψ i x₂) ^ 2)) ∧
    (∀ x₁ x₂, ∑' i : ℕ, c i * (ψ i x₁ - ψ i x₂) ^ 2 ≤ Real.pi ^ 2 / 4) := by
  intro ψ
  have hdiff : ∀ i x₁ x₂, |ψ i x₁ - ψ i x₂| ≤ Real.pi := fun i x₁ x₂ => by
    have h1 := Real.arctan_lt_pi_div_two (ν i x₁)
    have h2 := Real.neg_pi_div_two_lt_arctan (ν i x₁)
    have h3 := Real.arctan_lt_pi_div_two (ν i x₂)
    have h4 := Real.neg_pi_div_two_lt_arctan (ν i x₂)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : ∀ i x₁ x₂, (ψ i x₁ - ψ i x₂) ^ 2 ≤ Real.pi ^ 2 := fun i x₁ x₂ => by
    have h := mul_self_le_mul_self (abs_nonneg _) (hdiff i x₁ x₂)
    rwa [← sq, sq_abs, ← sq] at h
  have hsum : ∀ x₁ x₂, Summable (fun i : ℕ => c i * (ψ i x₁ - ψ i x₂) ^ 2) := fun x₁ x₂ =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hc_nn i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left (hsq i x₁ x₂) (hc_nn i))
      (hc_sum.mul_right (Real.pi ^ 2))
  have hbd : ∀ x₁ x₂, ∑' i : ℕ, c i * (ψ i x₁ - ψ i x₂) ^ 2 ≤ Real.pi ^ 2 / 4 := fun x₁ x₂ => by
    calc ∑' i : ℕ, c i * (ψ i x₁ - ψ i x₂) ^ 2
        ≤ ∑' i : ℕ, c i * Real.pi ^ 2 :=
            Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hsq i x₁ x₂) (hc_nn i))
              (hsum x₁ x₂) (hc_sum.mul_right (Real.pi ^ 2))
      _ = (∑' i : ℕ, c i) * Real.pi ^ 2 := tsum_mul_right
      _ ≤ (1 / 4 : ℝ) * Real.pi ^ 2 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg Real.pi)
      _ = Real.pi ^ 2 / 4 := by ring
  exact ⟨hdiff, hsum, hbd⟩

/-- The bounded spectral pseudometric `d_ψ(z, z') = √(∑' i, c_i * (g_i(z) - g_i(z'))^2)`. -/
noncomputable def dPsi {K : Type*} [TopologicalSpace K]
    (c : ℕ → ℝ) (g : ℕ → C(K, ℝ)) (z z' : K) : ℝ :=
  Real.sqrt (∑' i : ℕ, c i * (g i z - g i z') ^ 2)

private lemma summable_dPsi_sq {K : Type*} [TopologicalSpace K]
    (c : ℕ → ℝ) (g : ℕ → C(K, ℝ))
    (hc_nn : ∀ i : ℕ, 0 ≤ c i) (hc_sum : Summable c)
    (hg_bd : ∀ i z, |g i z| ≤ Real.pi / 2) (z z' : K) :
    Summable (fun i : ℕ => c i * (g i z - g i z') ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hc_nn i) (sq_nonneg _))
    (fun i => ?_) (hc_sum.mul_right (Real.pi ^ 2))
  have hdiff : |g i z - g i z'| ≤ Real.pi := by
    have htri := abs_sub (g i z) (g i z')
    linarith [hg_bd i z, hg_bd i z']
  have hsq : (g i z - g i z') ^ 2 ≤ Real.pi ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg _) hdiff
    rwa [← sq, sq_abs, ← sq] at h
  exact mul_le_mul_of_nonneg_left hsq (hc_nn i)

lemma dPsi_self {K : Type*} [TopologicalSpace K] (c : ℕ → ℝ) (g : ℕ → C(K, ℝ)) (z : K) :
    dPsi c g z z = 0 := by
  simp [dPsi]

lemma dPsi_nonneg {K : Type*} [TopologicalSpace K] (c : ℕ → ℝ) (g : ℕ → C(K, ℝ)) (z z' : K) :
    0 ≤ dPsi c g z z' :=
  Real.sqrt_nonneg _

lemma dPsi_comm {K : Type*} [TopologicalSpace K] (c : ℕ → ℝ) (g : ℕ → C(K, ℝ)) (z z' : K) :
    dPsi c g z z' = dPsi c g z' z := by
  unfold dPsi
  congr 1; congr 1; ext i; ring

lemma dPsi_triangle {K : Type*} [TopologicalSpace K]
    (c : ℕ → ℝ) (g : ℕ → C(K, ℝ))
    (hc_nn : ∀ i : ℕ, 0 ≤ c i) (hc_sum : Summable c)
    (hg_bd : ∀ i z, |g i z| ≤ Real.pi / 2) (x y z : K) :
    dPsi c g x z ≤ dPsi c g x y + dPsi c g y z := by
  have hs_xz := summable_dPsi_sq c g hc_nn hc_sum hg_bd x z
  have hs_xy := summable_dPsi_sq c g hc_nn hc_sum hg_bd x y
  have hs_yz := summable_dPsi_sq c g hc_nn hc_sum hg_bd y z
  have hsq_le : ∑' i : ℕ, c i * (g i x - g i z) ^ 2 ≤ (dPsi c g x y + dPsi c g y z) ^ 2 := by
    refine hs_xz.tsum_le_of_sum_range_le (fun N => ?_)
    let a : ℕ → ℝ := fun i => Real.sqrt (c i) * (g i x - g i y)
    let b : ℕ → ℝ := fun i => Real.sqrt (c i) * (g i y - g i z)
    have hmink := sqrt_sum_add_sq_le (s := Finset.range N) a b
    have hLHS : ∑ i ∈ Finset.range N, (a i + b i) ^ 2 =
        ∑ i ∈ Finset.range N, c i * (g i x - g i z) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by
        dsimp [a, b]
        rw [show Real.sqrt (c i) * (g i x - g i y) + Real.sqrt (c i) * (g i y - g i z) =
            Real.sqrt (c i) * (g i x - g i z) by ring, mul_pow, Real.sq_sqrt (hc_nn i)])
    have hA : ∑ i ∈ Finset.range N, (a i) ^ 2 ≤ ∑' i : ℕ, c i * (g i x - g i y) ^ 2 := by
      have heq : ∑ i ∈ Finset.range N, (a i) ^ 2 = ∑ i ∈ Finset.range N, c i * (g i x - g i y) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => by dsimp [a]; rw [mul_pow, Real.sq_sqrt (hc_nn i)])
      rw [heq]
      exact hs_xy.sum_le_tsum (Finset.range N) (fun i _ => mul_nonneg (hc_nn i) (sq_nonneg _))
    have hB : ∑ i ∈ Finset.range N, (b i) ^ 2 ≤ ∑' i : ℕ, c i * (g i y - g i z) ^ 2 := by
      have heq : ∑ i ∈ Finset.range N, (b i) ^ 2 = ∑ i ∈ Finset.range N, c i * (g i y - g i z) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => by dsimp [b]; rw [mul_pow, Real.sq_sqrt (hc_nn i)])
      rw [heq]
      exact hs_yz.sum_le_tsum (Finset.range N) (fun i _ => mul_nonneg (hc_nn i) (sq_nonneg _))
    rw [hLHS] at hmink
    have h1 : Real.sqrt (∑ i ∈ Finset.range N, c i * (g i x - g i z) ^ 2) ≤
        dPsi c g x y + dPsi c g y z :=
      le_trans hmink (add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB))
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rwa [← sq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => mul_nonneg (hc_nn i) (sq_nonneg _))),
      ← sq] at hsq
  rw [← Real.sqrt_sq (add_nonneg (dPsi_nonneg c g x y) (dPsi_nonneg c g y z))]
  exact Real.sqrt_le_sqrt hsq_le

/-- Continuity of `d_ψ` on `K × K` by Weierstrass M-test (`continuous_tsum`). -/
theorem dPsi_continuous {K : Type*} [TopologicalSpace K]
    (c : ℕ → ℝ) (g : ℕ → C(K, ℝ))
    (hc_nn : ∀ i : ℕ, 0 ≤ c i) (hc_sum : Summable c)
    (hg_bd : ∀ i z, |g i z| ≤ Real.pi / 2) :
    Continuous (fun p : K × K => dPsi c g p.1 p.2) := by
  refine Real.continuous_sqrt.comp ?_
  refine continuous_tsum (u := fun i : ℕ => c i * Real.pi ^ 2) ?_ (hc_sum.mul_right _) ?_
  · intro i
    exact continuous_const.mul ((((g i).continuous.comp continuous_fst).sub
      ((g i).continuous.comp continuous_snd)).pow 2)
  · intro i p
    rw [Real.norm_of_nonneg (mul_nonneg (hc_nn i) (sq_nonneg _))]
    have hdiff : |g i p.1 - g i p.2| ≤ Real.pi := by
      linarith [abs_sub (g i p.1) (g i p.2), hg_bd i p.1, hg_bd i p.2]
    have hsq : (g i p.1 - g i p.2) ^ 2 ≤ Real.pi ^ 2 := by
      have h := mul_self_le_mul_self (abs_nonneg _) hdiff
      rwa [← sq, sq_abs, ← sq] at h
    exact mul_le_mul_of_nonneg_left hsq (hc_nn i)

lemma dPsi_eq_zero_iff {K : Type*} [TopologicalSpace K]
    (c : ℕ → ℝ) (g : ℕ → C(K, ℝ))
    (hc_pos : ∀ i : ℕ, 0 < c i) (hc_sum : Summable c)
    (hg_bd : ∀ i z, |g i z| ≤ Real.pi / 2)
    (hsep : ∀ z₁ z₂ : K, (∀ i : ℕ, g i z₁ = g i z₂) → z₁ = z₂) (z₁ z₂ : K) :
    dPsi c g z₁ z₂ = 0 ↔ z₁ = z₂ := by
  constructor
  · intro h0
    have hsum := summable_dPsi_sq c g (fun i => le_of_lt (hc_pos i)) hc_sum hg_bd z₁ z₂
    have htsum_nn : 0 ≤ ∑' i : ℕ, c i * (g i z₁ - g i z₂) ^ 2 :=
      tsum_nonneg (fun i => mul_nonneg (le_of_lt (hc_pos i)) (sq_nonneg _))
    have htsum_0 : ∑' i : ℕ, c i * (g i z₁ - g i z₂) ^ 2 = 0 := by
      unfold dPsi at h0
      exact (Real.sqrt_eq_zero htsum_nn).mp h0
    refine hsep z₁ z₂ (fun i => ?_)
    have hle := hsum.le_tsum i (fun j _ => mul_nonneg (le_of_lt (hc_pos j)) (sq_nonneg _))
    rw [htsum_0] at hle
    have hsq0 : (g i z₁ - g i z₂) ^ 2 = 0 := by
      nlinarith [hc_pos i, sq_nonneg (g i z₁ - g i z₂)]
    linarith [sq_eq_zero_iff.mp hsq0]
  · rintro rfl; exact dPsi_self c g z₁

/-- Type copy of `K` carrying the bounded spectral metric `d_ψ`, avoiding instance diamonds with `d_K`. -/
@[ext]
structure WithDPsi (K : Type*) where
  val : K

/-- The genuine `MetricSpace` structure induced by `d_ψ` on `WithDPsi K`. -/
@[instance_reducible]
noncomputable def metricSpaceOfDPsi {K : Type*} [TopologicalSpace K]
    (c : ℕ → ℝ) (g : ℕ → C(K, ℝ))
    (hc_pos : ∀ i : ℕ, 0 < c i) (hc_sum : Summable c)
    (hg_bd : ∀ i z, |g i z| ≤ Real.pi / 2)
    (hsep : ∀ z₁ z₂ : K, (∀ i : ℕ, g i z₁ = g i z₂) → z₁ = z₂) :
    MetricSpace (WithDPsi K) where
  dist w₁ w₂ := dPsi c g w₁.val w₂.val
  dist_self w := dPsi_self c g w.val
  dist_comm w₁ w₂ := dPsi_comm c g w₁.val w₂.val
  dist_triangle w₁ w₂ w₃ :=
    dPsi_triangle c g (fun i => le_of_lt (hc_pos i)) hc_sum hg_bd w₁.val w₂.val w₃.val
  eq_of_dist_eq_zero h :=
    WithDPsi.ext ((dPsi_eq_zero_iff c g hc_pos hc_sum hg_bd hsep _ _).mp h)

private lemma uniformContinuous_of_continuous_compact {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ p : X × X,
      dist p.1 p.2 < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f p.1) (f p.2) := by
    intro n
    obtain ⟨x, y, hxy, hfxy⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(x, y), hxy, hfxy⟩
  let x : ℕ → X := fun n => (Classical.choose (hex n)).1
  let y : ℕ → X := fun n => (Classical.choose (hex n)).2
  have hxy : ∀ n, dist (x n) (y n) < 1 / ((n : ℝ) + 1) := fun n => (Classical.choose_spec (hex n)).1
  have hfxy : ∀ n, ε ≤ dist (f (x n)) (f (y n)) := fun n => (Classical.choose_spec (hex n)).2
  obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (x n))
  have hdist_xy0 : Tendsto (fun n => dist (x (φ n)) (y (φ n))) atTop (nhds 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => le_of_lt (hxy (φ n)))
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have hy_lim : Tendsto (y ∘ φ) atTop (nhds a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hsum0 : Tendsto (fun n => dist (x (φ n)) (y (φ n)) + dist (x (φ n)) a) atTop (nhds 0) := by
      simpa using hdist_xy0.add (tendsto_iff_dist_tendsto_zero.mp hφ_lim)
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hsum0
    have h := dist_triangle (y (φ n)) (x (φ n)) a
    rwa [dist_comm (y (φ n)) (x (φ n))] at h
  have hfx_lim : Tendsto (fun n => f (x (φ n))) atTop (nhds (f a)) := (hf.tendsto a).comp hφ_lim
  have hfy_lim : Tendsto (fun n => f (y (φ n))) atTop (nhds (f a)) := (hf.tendsto a).comp hy_lim
  have hdist_f0 : Tendsto (fun n => dist (f (x (φ n))) (f (y (φ n)))) atTop (nhds 0) := by
    simpa [dist_self] using hfx_lim.dist hfy_lim
  have hle0 : ε ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hdist_f0 (fun n => hfxy (φ n))
  linarith

/-- **Proposition 7.3(a)–(b) (`paper/manuscript.md`, Section 7):**
On a compact metric space `(K, d_K)`, if `c_i > 0` is summable and `g_i ∈ C(K, ℝ)` satisfy
`|g_i| ≤ π / 2` and separate points of `K`, then `d_ψ` is a continuous metric on `K × K`,
induces the exact same topology as `d_K`, and yields a uniform equivalence `K ≃ᵤ WithDPsi K`
with `dist (e z) (e z') = d_ψ z z'`. -/
theorem dpsi_continuous_pseudometric_and_uniform_equiv
    {K : Type*} [MetricSpace K] [CompactSpace K]
    (c : ℕ → ℝ) (g : ℕ → C(K, ℝ))
    (hc_pos : ∀ i : ℕ, 0 < c i) (hc_sum : Summable c)
    (hg_bd : ∀ i z, |g i z| ≤ Real.pi / 2)
    (hsep : ∀ z₁ z₂ : K, (∀ i : ℕ, g i z₁ = g i z₂) → z₁ = z₂) :
    letI : MetricSpace (WithDPsi K) :=
      metricSpaceOfDPsi c g hc_pos hc_sum hg_bd hsep
    Continuous (fun p : K × K => dPsi c g p.1 p.2) ∧
    (∀ z₁ z₂ : K, dPsi c g z₁ z₂ = 0 ↔ z₁ = z₂) ∧
    (∀ U : Set K, IsOpen U ↔ IsOpen (WithDPsi.val ⁻¹' U)) ∧
    ∃ e : K ≃ᵤ WithDPsi K,
      (∀ z : K, (e z).val = z) ∧
      (∀ z₁ z₂ : K, dist (e z₁) (e z₂) = dPsi c g z₁ z₂) := by
  let : MetricSpace (WithDPsi K) := metricSpaceOfDPsi c g hc_pos hc_sum hg_bd hsep
  have hcont_d : Continuous (fun p : K × K => dPsi c g p.1 p.2) :=
    dPsi_continuous c g (fun i => le_of_lt (hc_pos i)) hc_sum hg_bd
  have h_to_cont : Continuous (WithDPsi.mk : K → WithDPsi K) := by
    rw [Metric.continuous_iff]
    intro z ε hε
    have hpt : ContinuousAt (fun w : K => dPsi c g w z) z :=
      (hcont_d.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hpt ε hε
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    have h := hδ hw
    rw [dPsi_self, Real.dist_eq, sub_zero, abs_of_nonneg (dPsi_nonneg c g w z)] at h
    exact h
  have h_from_cont : Continuous (WithDPsi.val : WithDPsi K → K) := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hcomp : IsCompact ((WithDPsi.mk : K → WithDPsi K) '' C) :=
      hC.isCompact.image h_to_cont
    have heq : (WithDPsi.val : WithDPsi K → K) ⁻¹' C = (WithDPsi.mk : K → WithDPsi K) '' C := by
      ext w
      constructor
      · intro hw; exact ⟨w.val, hw, by cases w; rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact hz
    rw [heq]
    exact hcomp.isClosed
  have : CompactSpace (WithDPsi K) :=
    ⟨by
      have heq : (Set.univ : Set (WithDPsi K)) = (WithDPsi.mk : K → WithDPsi K) '' Set.univ := by
        ext w; simp only [mem_univ, mem_image, true_and, true_iff]; exact ⟨w.val, by cases w; rfl⟩
      rw [heq]
      exact isCompact_univ.image h_to_cont⟩
  have h_open_iff : ∀ U : Set K, IsOpen U ↔ IsOpen ((WithDPsi.val : WithDPsi K → K) ⁻¹' U) := by
    intro U
    constructor
    · exact fun hU => h_from_cont.isOpen_preimage U hU
    · intro hU
      have h := h_to_cont.isOpen_preimage ((WithDPsi.val : WithDPsi K → K) ⁻¹' U) hU
      exact h
  let e : K ≃ᵤ WithDPsi K :=
    { toFun := WithDPsi.mk
      invFun := WithDPsi.val
      left_inv := fun _ => rfl
      right_inv := fun w => by cases w; rfl
      uniformContinuous_toFun := uniformContinuous_of_continuous_compact h_to_cont
      uniformContinuous_invFun := uniformContinuous_of_continuous_compact h_from_cont }
  exact ⟨hcont_d, dPsi_eq_zero_iff c g hc_pos hc_sum hg_bd hsep, h_open_iff,
    e, fun _ => rfl, fun _ _ => rfl⟩

/-! ## 4. Axiom Verification

```lean
#print axioms CompactMC.infinite_dwStar_diameter
#print axioms CompactMC.l2_diff_tendsto_zero_of_dw_tendsto
#print axioms CompactMC.dw_tendsto_implies_resolvent_tendsto
#print axioms CompactMC.matrix_invertible_near_one
#print axioms CompactMC.bounded_prefixes_of_tail_tight
#print axioms CompactMC.bounded_prefixes_from_P1_and_tail_tight
#print axioms CompactMC.dw_tendsto_of_coord_tendsto_and_tail_tight
#print axioms CompactMC.dpsi_bound_pi_sq_div_four
#print axioms CompactMC.dPsi_triangle
#print axioms CompactMC.dPsi_continuous
#print axioms CompactMC.dpsi_continuous_pseudometric_and_uniform_equiv
```
-/

end CompactMC
