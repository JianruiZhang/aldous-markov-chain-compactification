import CompactMC.Core

set_option autoImplicit false

open scoped Topology BigOperators
open MeasureTheory Set Filter

namespace CompactMC

/-!
# Aldous's Metric Breakdown, Impossibility of Universal Weights, and the `w*` Repair

This module formalizes Sections 3.1 and 3.3 of `paper/manuscript.md`:

- **Section 3.1**:
  - **Theorem 3.1**: `integral_pow_mul_exp_neg`, `aldous_spectral_identity_ennreal`
  - **Corollary 3.2**: `aldous_second_moment_iff`
  - **Corollary 3.3**: `logPowLam`, `logPow_admissible_iff`, `logPow_aldous_diverges`
- **Section 3.3**:
  - **Theorem 3.8**: `no_universal_weight` (and `no_universal_weight_real`)
  - **Theorem 3.9**: `elem_quarter_bound`, `wStar`, `universal_repair_wStar`,
    `universal_repair_wStar_sharp`, `class_uniform_repair`
  - **Proposition 3.10**: `L_expInv`, `L_expInv_upper_bound`, `L_expInv_lower_bound`,
    `expInv_phase_boundary`
-/

/-! ## 0. Elementary Exponential & Series Helpers -/

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi b) := by
  have hcont : ContinuousOn (fun t : ℝ => -Real.exp (-a * t) / a) (Ici b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const a).continuousOn
  have hderiv : ∀ x ∈ Ioi b,
      HasDerivAt (fun t : ℝ => -Real.exp (-a * t) / a) (Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-a * t) / a)
        (-(Real.exp (-a * x) * (-a)) / a) x := by
      have hlin : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      exact hlin.exp.neg.div_const a
    refine h1.congr_deriv ?_
    field_simp [ha.ne']
  have hnonneg : ∀ x ∈ Ioi b, 0 ≤ Real.exp (-a * x) := fun x _ => le_of_lt (Real.exp_pos _)
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-a * t) / a) atTop (nhds 0) := by
    have hmul : Tendsto (fun t : ℝ => a * t) atTop atTop :=
      Tendsto.const_mul_atTop ha tendsto_id
    have h1 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) := by
      have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      simpa [Function.comp_def, neg_mul] using hcomp
    simpa using (h1.neg.div_const a)
  exact integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt (by simp)) hderiv hnonneg hlim

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ t in Ioi b, Real.exp (-a * t) = Real.exp (-a * b) / a := by
  have hderiv : ∀ x ∈ Ici b,
      HasDerivAt (fun t : ℝ => -Real.exp (-a * t) / a) (Real.exp (-a * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have h1 := hlin.exp.neg.div_const a
    refine h1.congr_deriv ?_
    field_simp [ha.ne']
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-a * t) / a) atTop (nhds 0) := by
    have hmul : Tendsto (fun t : ℝ => a * t) atTop atTop :=
      Tendsto.const_mul_atTop ha tendsto_id
    have h1 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) := by
      have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      simpa [Function.comp_def, neg_mul] using hcomp
    simpa using (h1.neg.div_const a)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_Ioi ha b) hlim
  rw [h]; ring

private lemma integral_exp_neg_Ioi_zero :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
  have h := integral_exp_neg_mul_Ioi zero_lt_one 0
  simpa using h

private lemma not_summable_one_div_nat_add_one :
    ¬ Summable (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) := by
  intro h
  have h0 : Summable (fun i : ℕ => (1 : ℝ) / (i : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using h
  exact Real.not_summable_one_div_natCast h0

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1) ^ 2) := by
  have h : Summable (fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2) := by
    simp
  have hshift := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using hshift

private lemma log_rpow_le_mul {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ p ≤ p ^ p * x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : (1 / p) * Real.log x ≤ x ^ (1 / p) := by
    have hrpow_pos : 0 < x ^ (1 / p) := Real.rpow_pos_of_pos hx_pos _
    have hlog_eq : Real.log (x ^ (1 / p)) = (1 / p) * Real.log x := by
      rw [Real.log_rpow hx_pos]
    have hle := Real.log_le_sub_one_of_pos hrpow_pos
    linarith
  have h2 : Real.log x ≤ p * x ^ (1 / p) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
    have hcancel : p * ((1 / p) * Real.log x) = Real.log x := by field_simp [hp.ne']
    linarith
  calc (Real.log x) ^ p
      ≤ (p * x ^ (1 / p)) ^ p := Real.rpow_le_rpow hlog_nn h2 (le_of_lt hp)
    _ = p ^ p * (x ^ (1 / p)) ^ p :=
        Real.mul_rpow (le_of_lt hp) (Real.rpow_nonneg (le_of_lt hx_pos) _)
    _ = p ^ p * x := by
        rw [← Real.rpow_mul (le_of_lt hx_pos), one_div_mul_cancel hp.ne', Real.rpow_one]

/-! ## 1. Theorem 3.1 & Corollary 3.2 (Spectral Identity & Second Moment) -/

/-- **Theorem 3.1, Laplace Integral (`paper/manuscript.md`, Section 3.1):**
For `0 < λ ≤ 1`, `∫ t in (0, ∞), λ^(2t) * exp(-t) dt = 1 / (1 + 2 * (-log λ))`. -/
theorem integral_pow_mul_exp_neg {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1) :
    ∫ t in Ioi (0 : ℝ), lam ^ (2 * t) * Real.exp (-t) = 1 / (1 + 2 * (-Real.log lam)) := by
  have hs_nn : 0 ≤ -Real.log lam := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hpos) hle)
  have ha_pos : 0 < 1 + 2 * (-Real.log lam) := by linarith
  have heq : (fun t : ℝ => lam ^ (2 * t) * Real.exp (-t)) =
      fun t : ℝ => Real.exp (-(1 + 2 * (-Real.log lam)) * t) := by
    ext t
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  simpa using integral_exp_neg_mul_Ioi ha_pos 0

/-- **Theorem 3.1, `ENNReal` Spectral Identity (`paper/manuscript.md`, Section 3.1):**
For eigenvalues `0 < λ_i ≤ 1` and squared eigenfunction increments `Δ₂ i : ℝ≥0∞`,
`∫⁻ t in (0, ∞), (∑' i, λ_i^(2t) Δ₂ i) e^{-t} dt = ∑' i, Δ₂ i / (1 + 2 (-log λ_i))`. -/
theorem aldous_spectral_identity_ennreal (lam : ℕ → ℝ)
    (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1) (Δ₂ : ℕ → ENNReal) :
    ∫⁻ t in Ioi (0 : ℝ),
        (∑' i, ENNReal.ofReal ((lam i) ^ (2 * t)) * Δ₂ i) * ENNReal.ofReal (Real.exp (-t)) =
      ∑' i, Δ₂ i * ENNReal.ofReal (1 / (1 + 2 * (-Real.log (lam i)))) := by
  have hrewrite :
      (fun t : ℝ => (∑' i, ENNReal.ofReal ((lam i) ^ (2 * t)) * Δ₂ i) *
        ENNReal.ofReal (Real.exp (-t))) =
      fun t : ℝ => ∑' i, Δ₂ i * ENNReal.ofReal ((lam i) ^ (2 * t) * Real.exp (-t)) := by
    ext t
    rw [← ENNReal.tsum_mul_right]
    congr 1; ext i
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt (hlam i).1) _)]
    ring
  rw [hrewrite]
  have hmeas : ∀ i : ℕ,
      AEMeasurable (fun t : ℝ => Δ₂ i * ENNReal.ofReal ((lam i) ^ (2 * t) * Real.exp (-t)))
        (volume.restrict (Ioi (0 : ℝ))) := by
    intro i
    refine AEMeasurable.const_mul ?_ (Δ₂ i)
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    have hcont : Continuous (fun t : ℝ => (lam i) ^ (2 * t) * Real.exp (-t)) :=
      (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ => Or.inl (ne_of_gt (hlam i).1))).mul (Real.continuous_exp.comp continuous_neg)
    exact hcont.measurable.aemeasurable
  rw [lintegral_tsum hmeas]
  congr 1; ext i
  have hf_meas : Measurable (fun t : ℝ => ENNReal.ofReal ((lam i) ^ (2 * t) * Real.exp (-t))) := by
    have hcont : Continuous (fun t : ℝ => (lam i) ^ (2 * t) * Real.exp (-t)) :=
      (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ => Or.inl (ne_of_gt (hlam i).1))).mul (Real.continuous_exp.comp continuous_neg)
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  rw [lintegral_const_mul (Δ₂ i) hf_meas]
  congr 1
  have hpos := (hlam i).1
  have hle := (hlam i).2
  have ha_pos : 0 < 1 + 2 * (-Real.log (lam i)) := by
    have := Real.log_nonpos (le_of_lt hpos) hle; linarith
  have hint : IntegrableOn (fun t : ℝ => (lam i) ^ (2 * t) * Real.exp (-t)) (Ioi 0) := by
    have heq : (fun t : ℝ => (lam i) ^ (2 * t) * Real.exp (-t)) =
        fun t : ℝ => Real.exp (-(1 + 2 * (-Real.log (lam i))) * t) := by
      ext t; rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]; congr 1; ring
    rw [heq]
    exact integrableOn_exp_neg_mul_Ioi ha_pos 0
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ => (lam i) ^ (2 * t) * Real.exp (-t) :=
    Eventually.of_forall (fun t =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hpos) _) (le_of_lt (Real.exp_pos _)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_pow_mul_exp_neg hpos hle]

/-- **Corollary 3.2 (`paper/manuscript.md`, Section 3.1):**
If `s_i > 0` for `i ≥ 1` and `∑' i, exp(-s_i)` converges, then
`∑_{i ≥ 1} 1 / (1 + 2 s_i) < ∞` if and only if `∑_{i ≥ 1} 1 / s_i < ∞`. -/
theorem aldous_second_moment_iff (s : ℕ → ℝ) (hs_pos : ∀ i, 1 ≤ i → 0 < s i)
    (hs_sum : Summable (fun i : ℕ => Real.exp (-s i))) :
    Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else 1 / (1 + 2 * s i)) ↔
    Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else 1 / s i) := by
  have hlim : Tendsto (fun i : ℕ => Real.exp (-s i)) atTop (nhds 0) := hs_sum.tendsto_atTop_zero
  have hev : ∀ᶠ i : ℕ in atTop, 1 ≤ s i := by
    have h1 : ∀ᶠ i : ℕ in atTop, Real.exp (-s i) < Real.exp (-1) :=
      hlim.eventually (gt_mem_nhds (Real.exp_pos _))
    filter_upwards [h1] with i hi
    have hlt : -s i < -1 := Real.exp_lt_exp.mp hi
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  constructor
  · intro h1
    rw [← summable_nat_add_iff (N + 1)] at h1 ⊢
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (h1.mul_left 3)
    · have hk : k + (N + 1) ≠ 0 := by omega
      simp only [hk, ↓reduceIte]
      exact div_nonneg zero_le_one (le_of_lt (hs_pos _ (by omega)))
    · have hk : k + (N + 1) ≠ 0 := by omega
      have hs1 : 1 ≤ s (k + (N + 1)) := hN (k + (N + 1)) (by omega)
      simp only [hk, ↓reduceIte]
      have hpos1 : 0 < s (k + (N + 1)) := by linarith
      have hpos2 : 0 < 1 + 2 * s (k + (N + 1)) := by linarith
      rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2]
      linarith
  · intro h2
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (h2.mul_left (1 / 2 : ℝ))
    · by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have := hs_pos i (Nat.one_le_iff_ne_zero.mpr hi)
        exact div_nonneg zero_le_one (by linarith)
    · by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hpos1 : 0 < s i := hs_pos i (Nat.one_le_iff_ne_zero.mpr hi)
        have hpos2 : 0 < 1 + 2 * s i := by linarith
        rw [one_div_mul_one_div, div_le_div_iff₀ hpos2 (by linarith)]
        linarith

/-! ## 2. Corollary 3.3 (Log-Power Admissibility & Divergence) -/

/-- Log-power eigenvalue sequence `λ_i = exp(-A (log(i+1))^p)` for `i ≥ 1` and `λ_0 = 1`. -/
noncomputable def logPowLam (A p : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else Real.exp (-A * (Real.log ((i : ℝ) + 1)) ^ p)

/-- **Corollary 3.3, Part 1 (`paper/manuscript.md`, Section 3.1):**
For `A > 0`, the log-power sequence `λ_i = exp(-A (log(i+1))^p)` satisfies the trace-class
condition `∀ t > 0, ∑' i, λ_i^t < ∞` if and only if `1 < p`. -/
theorem logPow_admissible_iff {A p : ℝ} (hA : 0 < A) :
    (∀ t : ℝ, 0 < t → Summable (fun i : ℕ => (logPowLam A p i) ^ t)) ↔ 1 < p := by
  constructor
  · intro hadm
    by_contra hp
    push Not at hp
    have hsum := hadm (1 / A) (by positivity)
    rw [← summable_nat_add_iff 2] at hsum
    have hdiv : ¬ Summable (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) := by
      intro hc
      exact not_summable_one_div_nat_add_one ((summable_nat_add_iff 2).mp hc)
    apply hdiv
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum
    have hk0 : k + 2 ≠ 0 := by omega
    simp only [logPowLam, hk0, ↓reduceIte]
    rw [← Real.exp_mul]
    have harg : -A * (Real.log (((k + 2 : ℕ) : ℝ) + 1)) ^ p * (1 / A) =
        -(Real.log (((k + 2 : ℕ) : ℝ) + 1)) ^ p := by field_simp [hA.ne']
    rw [harg]
    have h3 : (3 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have he3 : Real.exp 1 ≤ ((k + 2 : ℕ) : ℝ) + 1 := by
      have := Real.exp_one_lt_d9; linarith
    have hlog1 : 1 ≤ Real.log (((k + 2 : ℕ) : ℝ) + 1) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he3)
    have hrpow : (Real.log (((k + 2 : ℕ) : ℝ) + 1)) ^ p ≤ Real.log (((k + 2 : ℕ) : ℝ) + 1) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog1 hp
    have hexp_le : Real.exp (-Real.log (((k + 2 : ℕ) : ℝ) + 1)) ≤
        Real.exp (-(Real.log (((k + 2 : ℕ) : ℝ) + 1)) ^ p) :=
      Real.exp_le_exp.mpr (neg_le_neg hrpow)
    rwa [Real.exp_neg, Real.exp_log (by linarith), inv_eq_one_div] at hexp_le
  · intro hp t ht
    have hpm1 : 0 < p - 1 := by linarith
    have hlim : Tendsto (fun i : ℕ => (Real.log ((i : ℝ) + 1)) ^ (p - 1)) atTop atTop := by
      have hlog : Tendsto (fun i : ℕ => Real.log ((i : ℝ) + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (tendsto_rpow_atTop hpm1).comp hlog
    have hev : ∀ᶠ i : ℕ in atTop, 2 / (A * t) ≤ (Real.log ((i : ℝ) + 1)) ^ (p - 1) ∧ 2 ≤ i :=
      (hlim.eventually_ge_atTop (2 / (A * t))).and (eventually_ge_atTop 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    rw [← summable_nat_add_iff N]
    have hdom : Summable (fun k : ℕ => (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 2) :=
      (summable_nat_add_iff N).mpr summable_one_div_nat_add_one_sq
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
    · exact Real.rpow_nonneg (by unfold logPowLam; split_ifs; norm_num; exact le_of_lt (Real.exp_pos _)) t
    · obtain ⟨hge, hk2⟩ := hN (k + N) (by omega)
      have hk0 : k + N ≠ 0 := by omega
      simp only [logPowLam, hk0, ↓reduceIte]
      rw [← Real.exp_mul]
      have hx_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 1 := by positivity
      have hk2' : (2 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast hk2
      have hlog_pos : 0 < Real.log (((k + N : ℕ) : ℝ) + 1) :=
        Real.log_pos (by linarith)
      have hmul : 2 ≤ A * t * (Real.log (((k + N : ℕ) : ℝ) + 1)) ^ (p - 1) := by
        have := (div_le_iff₀ (mul_pos hA ht)).mp hge
        linarith
      have hpow_eq : (Real.log (((k + N : ℕ) : ℝ) + 1)) ^ p =
          (Real.log (((k + N : ℕ) : ℝ) + 1)) ^ (p - 1) * Real.log (((k + N : ℕ) : ℝ) + 1) := by
        rw [← Real.rpow_add_one (ne_of_gt hlog_pos)]; ring_nf
      have hineq : 2 * Real.log (((k + N : ℕ) : ℝ) + 1) ≤
          A * (Real.log (((k + N : ℕ) : ℝ) + 1)) ^ p * t := by
        rw [hpow_eq]
        nlinarith
      have hexp : Real.exp (-A * (Real.log (((k + N : ℕ) : ℝ) + 1)) ^ p * t) ≤
          Real.exp (-2 * Real.log (((k + N : ℕ) : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hrhs : Real.exp (-2 * Real.log (((k + N : ℕ) : ℝ) + 1)) =
          1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
        rw [show (-2 : ℝ) * Real.log (((k + N : ℕ) : ℝ) + 1) =
            -(Real.log (((k + N : ℕ) : ℝ) + 1) + Real.log (((k + N : ℕ) : ℝ) + 1)) by ring,
          Real.exp_neg, Real.exp_add, Real.exp_log hx_pos, ← sq, inv_eq_one_div]
      linarith

/-- **Corollary 3.3, Part 2 (`paper/manuscript.md`, Section 3.1):**
For every `A > 0` and `p > 1`, the Aldous second-moment series
`∑' i, 1 / (1 + 2 A (log(i+1))^p)` diverges. -/
theorem logPow_aldous_diverges {A p : ℝ} (hA : 0 < A) (hp : 1 < p) :
    ¬ Summable (fun i : ℕ => 1 / (1 + 2 * A * (Real.log ((i : ℝ) + 1)) ^ p)) := by
  intro hsum
  have hp0 : 0 < p := by linarith
  let C : ℝ := 1 + 2 * A * p ^ p
  have hC_pos : 0 < C := by positivity
  apply not_summable_one_div_nat_add_one
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hsum.mul_left C)
  have hx1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
  have hlog_le : (Real.log ((i : ℝ) + 1)) ^ p ≤ p ^ p * ((i : ℝ) + 1) :=
    log_rpow_le_mul hp0 hx1
  have hden_le : 1 + 2 * A * (Real.log ((i : ℝ) + 1)) ^ p ≤ C * ((i : ℝ) + 1) := by
    dsimp [C]; nlinarith
  have hden_pos : 0 < 1 + 2 * A * (Real.log ((i : ℝ) + 1)) ^ p := by
    have : 0 ≤ (Real.log ((i : ℝ) + 1)) ^ p := Real.rpow_nonneg (Real.log_nonneg hx1) p
    nlinarith [hA, mul_nonneg (le_of_lt hA) this]
  rw [mul_one_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1) hden_pos]
  linarith

/-! ## 3. Theorem 3.8 (No Universal Chain-Independent Weight) -/

/-- **Theorem 3.8 (`paper/manuscript.md`, Section 3.3):**
For every measurable weight `w : ℝ → ℝ` with `∀ t > 0, 0 < w t`, there exists a valid
`SpectralData` `S` whose weighted spectral sum diverges in `ℝ≥0∞`:
`∑' i ≥ 1, ∫⁻ t in (0, ∞), λ_i^(2t) w(t) dt = ⊤`. -/
theorem no_universal_weight (w : ℝ → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ t : ℝ, 0 < t → 0 < w t) :
    ∃ S : SpectralData,
      ∑' i : ℕ, (if i = 0 then (0 : ENNReal) else
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((S.lam i) ^ (2 * t) * w t)) = ⊤ := by
  by_cases hcase : ∃ s₀ : ℝ, 0 < s₀ ∧
      ¬ IntegrableOn (fun t : ℝ => Real.exp (-2 * s₀ * t) * w t) (Ioi 0)
  · -- **Case 1:** Some Laplace integral diverges; place `s₁ = min s₀ (1/2)` at index 1.
    obtain ⟨s₀, hs₀_pos, hs₀_nint⟩ := hcase
    let s₁ : ℝ := min s₀ (1 / 2)
    have hs₁_pos : 0 < s₁ := lt_min hs₀_pos (by norm_num)
    have hs₁_le_s₀ : s₁ ≤ s₀ := min_le_left _ _
    have hs₁_le_half : s₁ ≤ 1 / 2 := min_le_right _ _
    have hs₁_nint : ¬ IntegrableOn (fun t : ℝ => Real.exp (-2 * s₁ * t) * w t) (Ioi 0) := by
      intro hint
      apply hs₀_nint
      refine hint.mono' ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          hw_meas).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hw_pos t ht0)))]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt (hw_pos t ht0))
    have hlam1_ge_half : (1 / 2 : ℝ) ≤ Real.exp (-s₁) := by
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have he4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-s₁) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at h1
      have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [one_div] at hexp_half ⊢; exact inv_anti₀ (Real.exp_pos _) hexp_half
      linarith
    let α : ℝ := (1 - Real.exp (-s₁)) * (1 - Real.exp (-1))
    have hα_pos : 0 < α := by
      have h1 : Real.exp (-s₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact mul_pos (by linarith) (by linarith)
    have hα_le_lam1 : α ≤ Real.exp (-s₁) := by
      have h1 : 1 - Real.exp (-s₁) ≤ Real.exp (-s₁) := by linarith
      have h2 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
      have h3 : 0 ≤ 1 - Real.exp (-s₁) := by
        linarith [Real.exp_lt_one_iff.mpr (show -s₁ < 0 by linarith)]
      nlinarith
    let lamFun : ℕ → ℝ := fun i =>
      match i with
      | 0 => 1
      | 1 => Real.exp (-s₁)
      | k + 2 => α * (Real.exp (-1)) ^ k
    have hlam_nonneg : ∀ i, 0 ≤ lamFun i := by
      intro i; rcases i with _ | _ | k
      · norm_num [lamFun]
      · exact le_of_lt (Real.exp_pos _)
      · exact mul_nonneg (le_of_lt hα_pos) (pow_nonneg (le_of_lt (Real.exp_pos _)) _)
    have hlam_anti : Antitone lamFun := by
      refine antitone_nat_of_succ_le (fun i => ?_)
      rcases i with _ | _ | k
      · simp only [lamFun]; exact le_of_lt (Real.exp_lt_one_iff.mpr (by linarith))
      · simp only [lamFun, pow_zero, mul_one]; exact hα_le_lam1
      · simp only [lamFun, pow_succ]
        have h1 : Real.exp (-1) ≤ 1 := le_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))
        have h2 : 0 ≤ α * (Real.exp (-1)) ^ k :=
          mul_nonneg (le_of_lt hα_pos) (pow_nonneg (le_of_lt (Real.exp_pos _)) _)
        nlinarith
    have hlam_le_one : ∀ i, lamFun i ≤ 1 := fun i => hlam_anti (Nat.zero_le i)
    have hlam_pow_sum : ∀ t : ℝ, 0 < t → Summable (fun i => (lamFun i) ^ t) := by
      intro t ht
      rw [← summable_nat_add_iff 2]
      have hgeom : Summable (fun k : ℕ => (Real.exp (-t)) ^ k) :=
        summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
          (Real.exp_lt_one_iff.mpr (by linarith))
      have heq : (fun k : ℕ => (lamFun (k + 2)) ^ t) =
          fun k : ℕ => α ^ t * (Real.exp (-t)) ^ k := by
        ext k
        simp only [lamFun]
        rw [Real.mul_rpow (le_of_lt hα_pos) (pow_nonneg (le_of_lt (Real.exp_pos _)) _)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (Real.exp_pos _)),
          ← Real.exp_mul, ← Real.exp_nat_mul]
        congr 1; ring
      simp_rw [heq]
      exact hgeom.mul_left (α ^ t)
    have hlam_norm : ∑' i, lamFun i = 2 := by
      have hsum : Summable lamFun := by
        simpa [Real.rpow_one] using hlam_pow_sum 1 zero_lt_one
      rw [← hsum.sum_add_tsum_nat_add 2]
      have hhead : ∑ i ∈ Finset.range 2, lamFun i = 1 + Real.exp (-s₁) := by
        simp [Finset.sum_range_succ, lamFun]
      have htail : ∑' k : ℕ, lamFun (k + 2) = 1 - Real.exp (-s₁) := by
        simp only [lamFun]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
          (Real.exp_lt_one_iff.mpr (by norm_num))]
        dsimp [α]
        have hne : 1 - Real.exp (-1) ≠ 0 :=
          ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
        field_simp [hne]
      linarith
    let S : SpectralData :=
      { lam := lamFun
        lam_zero := rfl
        lam_nonneg := hlam_nonneg
        lam_le_one := hlam_le_one
        lam_antitone := hlam_anti
        summable_pow := hlam_pow_sum
        norm_one := hlam_norm }
    refine ⟨S, ?_⟩
    have hterm1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((S.lam 1) ^ (2 * t) * w t) = ⊤ := by
      have heq : ∀ t : ℝ, (S.lam 1) ^ (2 * t) * w t = Real.exp (-2 * s₁ * t) * w t := by
        intro t
        change (Real.exp (-s₁)) ^ (2 * t) * w t = _
        rw [← Real.exp_mul]; congr 2; ring
      simp_rw [heq]
      by_contra hne_top
      apply hs₁_nint
      refine ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        hw_meas).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.mpr hne_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hw_pos t ht))
    exact top_le_iff.mp (by
      calc (⊤ : ENNReal) = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((S.lam 1) ^ (2 * t) * w t) :=
            hterm1.symm
        _ = (if (1 : ℕ) = 0 then (0 : ENNReal) else
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((S.lam 1) ^ (2 * t) * w t)) := by simp
        _ ≤ ∑' i : ℕ, (if i = 0 then (0 : ENNReal) else
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((S.lam i) ^ (2 * t) * w t)) :=
            le_tsum (f := fun i : ℕ => if i = 0 then (0 : ENNReal) else
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((S.lam i) ^ (2 * t) * w t)) 1)
  · -- **Case 2:** All Laplace integrals converge; invert `φ(s) = -log L_w(2s)`.
    push Not at hcase
    let L_w : ℝ → ℝ := fun u => ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * w t
    let φ : ℝ → ℝ := fun s => -Real.log (L_w (2 * s))
    have hint_L : ∀ u : ℝ, 0 < u →
        IntegrableOn (fun t : ℝ => Real.exp (-u * t) * w t) (Ioi 0) := by
      intro u hu
      have h := hcase (u / 2) (half_pos hu)
      simpa [show -2 * (u / 2) = -u by ring] using h
    have hL_pos : ∀ u : ℝ, 0 < u → 0 < L_w u := by
      intro u hu
      dsimp [L_w]
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint_L u hu)).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hw_pos t ht))
      · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t => Real.exp (-u * t) * w t) ∩ Ioi 0 :=
          fun t ht => ⟨ne_of_gt (mul_pos (Real.exp_pos _) (hw_pos t ht)), ht⟩
        exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    have hL_strictAnti : StrictAntiOn L_w (Ioi 0) := by
      intro u₁ hu₁ u₂ hu₂ hlt
      have hdiff_int : IntegrableOn
          (fun t : ℝ => (Real.exp (-u₁ * t) - Real.exp (-u₂ * t)) * w t) (Ioi 0) := by
        have h := (hint_L u₁ hu₁).sub (hint_L u₂ hu₂)
        exact h.congr_fun (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
      have hdiff_pos : 0 < ∫ t in Ioi (0 : ℝ), (Real.exp (-u₁ * t) - Real.exp (-u₂ * t)) * w t := by
        refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hdiff_int).mpr ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          have hle : Real.exp (-u₂ * t) ≤ Real.exp (-u₁ * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_nonneg (by linarith) (le_of_lt (hw_pos t ht0))
        · have hsub : Ioi (0 : ℝ) ⊆ Function.support
              (fun t => (Real.exp (-u₁ * t) - Real.exp (-u₂ * t)) * w t) ∩ Ioi 0 := by
            intro t ht
            have ht0 : 0 < t := mem_Ioi.mp ht
            have hlt_exp : Real.exp (-u₂ * t) < Real.exp (-u₁ * t) :=
              Real.exp_lt_exp.mpr (by nlinarith)
            exact ⟨ne_of_gt (mul_pos (by linarith) (hw_pos t ht0)), ht⟩
          exact lt_of_lt_of_le (by simp) (measure_mono hsub)
      have hsub_eq : ∫ t in Ioi (0 : ℝ), (Real.exp (-u₁ * t) - Real.exp (-u₂ * t)) * w t =
          L_w u₁ - L_w u₂ := by
        have heq : (fun t : ℝ => (Real.exp (-u₁ * t) - Real.exp (-u₂ * t)) * w t) =
            fun t : ℝ => Real.exp (-u₁ * t) * w t - Real.exp (-u₂ * t) * w t := by
          ext t; ring
        rw [heq, integral_sub (hint_L u₁ hu₁) (hint_L u₂ hu₂)]
      linarith
    have hL_cont : ContinuousOn L_w (Ioi 0) := by
      intro u₀ hu₀
      have hu₀_pos : 0 < u₀ := mem_Ioi.mp hu₀
      have hcont_at : ContinuousAt L_w u₀ := by
        refine continuousAt_of_dominated
          (bound := fun t => Real.exp (-(u₀ / 2) * t) * w t) ?_ ?_ (hint_L (u₀ / 2) (half_pos hu₀_pos)) ?_
        · refine Eventually.of_forall (fun u => ?_)
          exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
            hw_meas).aestronglyMeasurable
        · filter_upwards [eventually_gt_nhds (half_lt_self hu₀_pos)] with u hu
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hw_pos t ht0)))]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt (hw_pos t ht0))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          exact ((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul
            continuous_const).continuousAt
      exact hcont_at.continuousWithinAt
    have hL_tendsto_zero : Tendsto L_w atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t => Real.exp (-1 * t) * w t) ?_ ?_ (hint_L 1 zero_lt_one) ?_
      · refine Eventually.of_forall (fun u => ?_)
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          hw_meas).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hw_pos t ht0)))]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt (hw_pos t ht0))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        have h1 : Tendsto (fun u : ℝ => Real.exp (-u * t)) atTop (nhds 0) := by
          have hmul : Tendsto (fun u : ℝ => u * t) atTop atTop :=
            Tendsto.atTop_mul_const ht0 tendsto_id
          have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
          simpa [Function.comp_def, neg_mul] using hcomp
        simpa using h1.mul_const (w t)
    have hφ_strictMono : StrictMonoOn φ (Ioi 0) := by
      intro s₁ hs₁ s₂ hs₂ hlt
      have hL_lt : L_w (2 * s₂) < L_w (2 * s₁) :=
        hL_strictAnti (by simp only [mem_Ioi] at hs₁ ⊢; linarith)
          (by simp only [mem_Ioi] at hs₂ ⊢; linarith) (by linarith)
      have hlog_lt : Real.log (L_w (2 * s₂)) < Real.log (L_w (2 * s₁)) :=
        Real.log_lt_log (hL_pos (2 * s₂) (by linarith [mem_Ioi.mp hs₂])) hL_lt
      dsimp [φ]; linarith
    have hφ_cont : ContinuousOn φ (Ioi 0) := by
      have hcomp : ContinuousOn (fun s => L_w (2 * s)) (Ioi 0) :=
        hL_cont.comp (continuous_const.mul continuous_id).continuousOn
          (fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith)
      refine (ContinuousOn.log hcomp ?_).neg
      intro s hs
      exact ne_of_gt (hL_pos (2 * s) (by linarith [mem_Ioi.mp hs]))
    have hφ_tendsto_top : Tendsto φ atTop atTop := by
      have h2 : Tendsto (fun s : ℝ => L_w (2 * s)) atTop (nhdsWithin 0 (Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hL_tendsto_zero.comp (Tendsto.const_mul_atTop zero_lt_two tendsto_id), ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        exact hL_pos (2 * s) (by linarith)
      have hlog : Tendsto (fun s : ℝ => Real.log (L_w (2 * s))) atTop atBot :=
        Real.tendsto_log_nhdsGT_zero.comp h2
      exact tendsto_neg_atBot_atTop.comp hlog
    -- Sublinear growth `φ(s) = o(s)`: for any `ε > 0`, eventually `φ(s) ≤ ε * s`.
    have hφ_sublinear : ∀ ε : ℝ, 0 < ε → ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ s : ℝ, S₀ ≤ s → φ s ≤ ε * s := by
      intro ε hε
      let δ : ℝ := ε / 4
      have hδ_pos : 0 < δ := by positivity
      have hw_int_Ioc : IntegrableOn w (Ioc 0 δ) := by
        refine ((hint_L 2 zero_lt_two).mono_set Ioc_subset_Ioi_self).const_mul (Real.exp (2 * δ))
          |>.mono' hw_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_of_nonneg (le_of_lt (hw_pos t ht.1))]
        have h1 : 1 ≤ Real.exp (2 * δ) * Real.exp (-2 * t) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [ht.2])
        have h2 : w t ≤ (Real.exp (2 * δ) * Real.exp (-2 * t)) * w t := by
          nlinarith [hw_pos t ht.1]
        linarith
      let Aδ : ℝ := ∫ t in Ioc 0 δ, w t
      have hAδ_pos : 0 < Aδ := by
        dsimp [Aδ]
        refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hw_int_Ioc).mpr ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact le_of_lt (hw_pos t ht.1)
        · have hsub : Ioc 0 δ ⊆ Function.support w ∩ Ioc 0 δ :=
            fun t ht => ⟨ne_of_gt (hw_pos t ht.1), ht⟩
          exact lt_of_lt_of_le (by simp [Real.volume_Ioc, hδ_pos]) (measure_mono hsub)
      have hφ_le_bound : ∀ s : ℝ, 0 < s → φ s ≤ 2 * s * δ - Real.log Aδ := by
        intro s hs
        have hL_ge : Real.exp (-2 * s * δ) * Aδ ≤ L_w (2 * s) := by
          calc Real.exp (-2 * s * δ) * Aδ
              = ∫ t in Ioc 0 δ, Real.exp (-2 * s * δ) * w t := by
                  dsimp [Aδ]; rw [integral_const_mul]
            _ ≤ ∫ t in Ioc 0 δ, Real.exp (-(2 * s) * t) * w t := by
                  refine setIntegral_mono_on (hw_int_Ioc.const_mul _)
                    ((hint_L (2 * s) (by linarith)).mono_set Ioc_subset_Ioi_self)
                    measurableSet_Ioc ?_
                  intro t ht
                  exact mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (le_of_lt (hw_pos t ht.1))
            _ ≤ L_w (2 * s) := by
                  refine setIntegral_mono_set (hint_L (2 * s) (by linarith)) ?_
                    (Eventually.of_forall (fun _ ht => Ioc_subset_Ioi_self ht))
                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hw_pos t ht))
        have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hAδ_pos) hL_ge
        rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hAδ_pos), Real.log_exp] at hlog
        dsimp [φ]; linarith
      let S₀ : ℝ := max 1 ((|Real.log Aδ| + 1) / (ε / 2))
      refine ⟨S₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs => ?_⟩
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hs
      have h1 := hφ_le_bound s hs_pos
      have h2 : (|Real.log Aδ| + 1) / (ε / 2) ≤ s := le_trans (le_max_right _ _) hs
      have h3 : |Real.log Aδ| + 1 ≤ s * (ε / 2) := (div_le_iff₀ (half_pos hε)).mp h2
      have h4 : -Real.log Aδ ≤ |Real.log Aδ| := neg_le_abs _
      dsimp [δ] at h1
      linarith [h3]
    -- Pick `s₁ > 0` so that `A₁ := φ s₁` satisfies `exp(-s₁) + exp(-s₂(A₁)) > 1`.
    have hex_ivt : ∀ (a y : ℝ), 0 < a → φ a ≤ y → ∃ s ∈ Ici a, φ s = y := by
      intro a y ha hy
      obtain ⟨b, hb_ge, hb_y⟩ :=
        ((eventually_ge_atTop a).and (hφ_tendsto_top.eventually_ge_atTop y)).exists
      obtain ⟨s, hs_mem, hs_eq⟩ :=
        intermediate_value_Icc hb_ge (hφ_cont.mono (fun x hx => lt_of_lt_of_le ha hx.1)) ⟨hy, hb_y⟩
      exact ⟨s, hs_mem.1, hs_eq⟩
    have hex_sb : ∃ s_b ∈ Ici (1 : ℝ), φ s_b = φ 1 + Real.log 2 :=
      hex_ivt 1 (φ 1 + Real.log 2) zero_lt_one
        (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    obtain ⟨s_b, hs_b_ge, hs_b_eq⟩ := hex_sb
    have hs_b_pos : 0 < s_b := lt_of_lt_of_le zero_lt_one hs_b_ge
    let η : ℝ := Real.exp (-s_b)
    have hη_pos : 0 < η := Real.exp_pos _
    have hη_lt_one : η < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let s₁ : ℝ := min 1 (-Real.log (1 - η / 2))
    have hs₁_pos : 0 < s₁ := by
      apply lt_min zero_lt_one
      have hlt1 : 1 - η / 2 < 1 := by linarith
      have hpos1 : 0 < 1 - η / 2 := by linarith
      exact neg_pos.mpr (Real.log_neg hpos1 hlt1)
    have hs₁_le_one : s₁ ≤ 1 := min_le_left _ _
    have hexp_s₁ : 1 - η < Real.exp (-s₁) := by
      have hle : s₁ ≤ -Real.log (1 - η / 2) := min_le_right _ _
      have h1 : Real.exp (Real.log (1 - η / 2)) ≤ Real.exp (-s₁) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_log (by linarith)] at h1
      linarith
    let A₁ : ℝ := φ s₁
    -- Inverse `φInv y` for `y ≥ A₁` solving `φ (φInv y) = y`.
    have hex_inv : ∀ (y : ℝ), A₁ ≤ y → ∃ s ∈ Ici s₁, φ s = y := fun y hy =>
      hex_ivt s₁ y hs₁_pos hy
    let φInv : ℝ → ℝ := fun y =>
      if hy : A₁ ≤ y then Classical.choose (hex_inv y hy) else s₁
    have hφInv_ge : ∀ {y : ℝ}, A₁ ≤ y → s₁ ≤ φInv y := by
      intro y hy; simp only [φInv, hy, ↓reduceDIte]
      exact (Classical.choose_spec (hex_inv y hy)).1
    have hφInv_pos : ∀ {y : ℝ}, A₁ ≤ y → 0 < φInv y := fun hy =>
      lt_of_lt_of_le hs₁_pos (hφInv_ge hy)
    have hφInv_eq : ∀ {y : ℝ}, A₁ ≤ y → φ (φInv y) = y := by
      intro y hy; simp only [φInv, hy, ↓reduceDIte]
      exact (Classical.choose_spec (hex_inv y hy)).2
    have hφInv_mono : ∀ {y₁ y₂ : ℝ}, A₁ ≤ y₁ → y₁ ≤ y₂ → φInv y₁ ≤ φInv y₂ := by
      intro y₁ y₂ hy₁ hle
      have hy₂ : A₁ ≤ y₂ := le_trans hy₁ hle
      by_contra hgt
      push Not at hgt
      have hlt : y₂ < y₁ := by
        rw [← hφInv_eq hy₂, ← hφInv_eq hy₁]
        exact hφ_strictMono (hφInv_pos hy₂) (hφInv_pos hy₁) hgt
      linarith
    have hφInv_cont : ContinuousOn φInv (Ici A₁) := by
      intro y₀ hy₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let s₀ := φInv y₀
      have hs₀_ge : s₁ ≤ s₀ := hφInv_ge hy₀
      have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hs₁_pos hs₀_ge
      have hφ_hi : y₀ < φ (s₀ + ε / 2) := by
        rw [← hφInv_eq hy₀]
        exact hφ_strictMono hs₀_pos (add_pos hs₀_pos (half_pos hε)) (lt_add_of_pos_right s₀ (half_pos hε))
      by_cases hbd : y₀ = A₁
      · refine ⟨φ (s₀ + ε / 2) - y₀, by linarith, fun y hy hdist => ?_⟩
        have hy_ge : y₀ ≤ y := by rw [hbd]; exact hy
        have hy_lt : y < φ (s₀ + ε / 2) := by
          rw [Real.dist_eq, abs_lt] at hdist; linarith
        have hs_ge : s₀ ≤ φInv y := hφInv_mono hy₀ hy_ge
        have hs_lt : φInv y < s₀ + ε / 2 := by
          by_contra hge; push Not at hge
          have hle' : φ (s₀ + ε / 2) ≤ y := by
            rw [← hφInv_eq hy]
            rcases eq_or_lt_of_le hge with heq | hlt
            · rw [heq]
            · exact le_of_lt (hφ_strictMono (add_pos hs₀_pos (half_pos hε)) (hφInv_pos hy) hlt)
          linarith
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · have hy₀_gt : A₁ < y₀ := lt_of_le_of_ne hy₀ (Ne.symm hbd)
        have hs₀_gt : s₁ < s₀ := by
          rcases eq_or_lt_of_le hs₀_ge with heq | hlt
          · exfalso; have h_eq : φ s₀ = y₀ := hφInv_eq hy₀; rw [← heq] at h_eq; change A₁ = y₀ at h_eq; exact (ne_of_lt hy₀_gt) h_eq
          · exact hlt
        let ε' := min (ε / 2) ((s₀ - s₁) / 2)
        have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by linarith)
        have hs_lo_ge : s₁ < s₀ - ε' := by
          have : ε' ≤ (s₀ - s₁) / 2 := min_le_right _ _
          linarith
        have hs_lo_pos : 0 < s₀ - ε' := lt_trans hs₁_pos hs_lo_ge
        have hφ_lo : φ (s₀ - ε') < y₀ := by
          rw [← hφInv_eq hy₀]
          exact hφ_strictMono hs_lo_pos hs₀_pos (sub_lt_self s₀ hε'_pos)
        let δ := min (y₀ - φ (s₀ - ε')) (φ (s₀ + ε / 2) - y₀)
        refine ⟨δ, lt_min (by linarith) (by linarith), fun y hy hdist => ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hy_gt : φ (s₀ - ε') < y := by
          have : δ ≤ y₀ - φ (s₀ - ε') := min_le_left _ _
          linarith
        have hy_lt : y < φ (s₀ + ε / 2) := by
          have : δ ≤ φ (s₀ + ε / 2) - y₀ := min_le_right _ _
          linarith
        have hs_gt : s₀ - ε' < φInv y := by
          by_contra hle; push Not at hle
          have hle' : φ (φInv y) ≤ φ (s₀ - ε') := by
            rcases eq_or_lt_of_le hle with heq | hlt
            · rw [heq]
            · exact le_of_lt (hφ_strictMono (hφInv_pos hy) hs_lo_pos hlt)
          rw [hφInv_eq hy] at hle'; linarith
        have hs_lt : φInv y < s₀ + ε / 2 := by
          by_contra hge; push Not at hge
          have hle' : φ (s₀ + ε / 2) ≤ y := by
            rw [← hφInv_eq hy]
            rcases eq_or_lt_of_le hge with heq | hlt
            · rw [heq]
            · exact le_of_lt (hφ_strictMono (add_pos hs₀_pos (half_pos hε)) (hφInv_pos hy) hlt)
          linarith
        have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    -- Superlinear growth of `φInv`: for any `C > 0`, eventually `φInv y ≥ C * y`.
    have hφInv_superlinear : ∀ C : ℝ, 0 < C → ∃ Y₀ : ℝ, A₁ ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y → C * y ≤ φInv y := by
      intro C hC
      obtain ⟨S₀, hS₀_pos, hS₀⟩ := hφ_sublinear (1 / C) (by positivity)
      let Y₀ := max A₁ (max 0 (φ S₀ + 1))
      refine ⟨Y₀, le_max_left _ _, fun y hy => ?_⟩
      have hy_A₁ : A₁ ≤ y := le_trans (le_max_left _ _) hy
      have hy_φS₀ : φ S₀ < y := by
        have : φ S₀ + 1 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
        linarith
      have hs_ge : S₀ ≤ φInv y := by
        by_contra hlt; push Not at hlt
        have hφ_lt : y < φ S₀ := by
          rw [← hφInv_eq hy_A₁]
          exact hφ_strictMono (hφInv_pos hy_A₁) hS₀_pos hlt
        linarith
      have hbound := hS₀ (φInv y) hs_ge
      rw [hφInv_eq hy_A₁] at hbound
      have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hC)
      have hcancel : C * (1 / C * φInv y) = φInv y := by field_simp [hC.ne']
      linarith
    -- Summability of `exp(-t * φInv (A + log i))` for any `A ≥ A₁` and `t > 0`.
    have hsum_pow : ∀ (A : ℝ), A₁ ≤ A → ∀ (t : ℝ), 0 < t →
        Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else Real.exp (-t * φInv (A + Real.log (i : ℝ)))) := by
      intro A hA t ht
      obtain ⟨Y₀, _, hY₀⟩ := hφInv_superlinear (4 / t) (by positivity)
      have hlog_top : Tendsto (fun i : ℕ => Real.log (i : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hev : ∀ᶠ i : ℕ in atTop,
          Y₀ - A ≤ Real.log (i : ℝ) ∧ 2 * |A| ≤ Real.log (i : ℝ) ∧ 2 ≤ i :=
        (hlog_top.eventually_ge_atTop (Y₀ - A)).and
          ((hlog_top.eventually_ge_atTop (2 * |A|)).and (eventually_ge_atTop 2))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      rw [← summable_nat_add_iff N]
      have hdom : Summable (fun k : ℕ => (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2) := by
        have h : Summable (fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2) := by
          simp
        exact (summable_nat_add_iff N).mpr h
      refine Summable.of_nonneg_of_le (fun k => by split_ifs; exact le_rfl; exact le_of_lt (Real.exp_pos _))
        (fun k => ?_) hdom
      obtain ⟨h1, h2, hk2⟩ := hN (k + N) (by omega)
      have hk0 : k + N ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]
      have hge_Y₀ : Y₀ ≤ A + Real.log ((k + N : ℕ) : ℝ) := by linarith
      have hφ_ge := hY₀ (A + Real.log ((k + N : ℕ) : ℝ)) hge_Y₀
      have hhalf : Real.log ((k + N : ℕ) : ℝ) / 2 ≤ A + Real.log ((k + N : ℕ) : ℝ) := by
        have := neg_abs_le A; linarith
      have htφ : 2 * Real.log ((k + N : ℕ) : ℝ) ≤ t * φInv (A + Real.log ((k + N : ℕ) : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hφ_ge (le_of_lt ht)
        have hcancel : t * (4 / t * (A + Real.log ((k + N : ℕ) : ℝ))) =
            4 * (A + Real.log ((k + N : ℕ) : ℝ)) := by field_simp [ht.ne']
        linarith
      have hexp : Real.exp (-t * φInv (A + Real.log ((k + N : ℕ) : ℝ))) ≤
          Real.exp (-2 * Real.log ((k + N : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hrhs : Real.exp (-2 * Real.log ((k + N : ℕ) : ℝ)) =
          1 / ((k + N : ℕ) : ℝ) ^ 2 := by
        have hpos_k : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
        rw [show (-2 : ℝ) * Real.log ((k + N : ℕ) : ℝ) =
            -(Real.log ((k + N : ℕ) : ℝ) + Real.log ((k + N : ℕ) : ℝ)) by ring,
          Real.exp_neg, Real.exp_add, Real.exp_log hpos_k, ← sq, inv_eq_one_div]
      linarith
    -- Define `F(A) = ∑' i ≥ 1, exp(-φInv (A + log i))` on `Ici A₁`.
    let F : ℝ → ℝ := fun A =>
      ∑' i : ℕ, if i = 0 then (0 : ℝ) else Real.exp (-φInv (A + Real.log (i : ℝ)))
    have hF_cont : ContinuousOn F (Ici A₁) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hf : ∀ i : ℕ, Continuous
          (fun x : Ici A₁ => if i = 0 then (0 : ℝ) else Real.exp (-φInv ((x : ℝ) + Real.log (i : ℝ)))) := by
        intro i
        by_cases hi : i = 0
        · simpa [hi] using (continuous_const : Continuous (fun _ : Ici A₁ => (0 : ℝ)))
        · simp only [hi, ↓reduceIte]
          have hlog_nn : 0 ≤ Real.log (i : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
          have hmaps : Continuous (fun x : Ici A₁ => φInv ((x : ℝ) + Real.log (i : ℝ))) := by
            refine continuous_iff_continuousAt.mpr (fun x => ?_)
            have hmem : (x : ℝ) + Real.log (i : ℝ) ∈ Ici A₁ :=
              mem_Ici.mpr (by have hx : A₁ ≤ (x : ℝ) := mem_Ici.mp x.2; linarith)
            have hadd : Continuous (fun y : Ici A₁ => (y : ℝ) + Real.log (i : ℝ)) :=
              continuous_subtype_val.add continuous_const
            exact (hφInv_cont _ hmem).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
                (fun y : Ici A₁ => (y : ℝ) + Real.log (i : ℝ)) hadd.continuousAt
                (Eventually.of_forall (fun y => mem_Ici.mpr (by have hy : A₁ ≤ (y : ℝ) := mem_Ici.mp y.2; linarith))))
          exact Real.continuous_exp.comp hmaps.neg
      have hle : ∀ (i : ℕ) (x : Ici A₁),
          ‖if i = 0 then (0 : ℝ) else Real.exp (-φInv ((x : ℝ) + Real.log (i : ℝ)))‖ ≤
            if i = 0 then (0 : ℝ) else Real.exp (-φInv (A₁ + Real.log (i : ℝ))) := by
        intro i x
        by_cases hi : i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
          have hlog_nn : 0 ≤ Real.log (i : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
          have hx : A₁ ≤ (x : ℝ) := mem_Ici.mp x.2
          exact Real.exp_le_exp.mpr (neg_le_neg (hφInv_mono (by linarith) (by linarith)))
      have hsum1 := hsum_pow A₁ le_rfl 1 zero_lt_one
      have hsum1' : Summable (fun i : ℕ =>
          if i = 0 then (0 : ℝ) else Real.exp (-φInv (A₁ + Real.log (i : ℝ)))) := by
        simpa [neg_one_mul] using hsum1
      exact continuous_tsum hf hsum1' hle
    have hF_A₁_gt : 1 < F A₁ := by
      have hsum1 : Summable (fun i : ℕ =>
          if i = 0 then (0 : ℝ) else Real.exp (-φInv (A₁ + Real.log (i : ℝ)))) := by
        simpa [neg_one_mul] using hsum_pow A₁ le_rfl 1 zero_lt_one
      have hle_sum : (∑ i ∈ Finset.range 3,
          if i = 0 then (0 : ℝ) else Real.exp (-φInv (A₁ + Real.log (i : ℝ)))) ≤ F A₁ :=
        hsum1.sum_le_tsum (Finset.range 3) (fun i _ => by
          split_ifs; exact le_rfl; exact le_of_lt (Real.exp_pos _))
      have h1_eq : φInv (A₁ + Real.log (1 : ℝ)) = s₁ := by
        rw [Real.log_one, add_zero]
        have heq := hφInv_eq (le_rfl : A₁ ≤ A₁)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (ne_of_lt (hφ_strictMono (hφInv_pos le_rfl) hs₁_pos hlt)) heq
        · exact (ne_of_gt (hφ_strictMono hs₁_pos (hφInv_pos le_rfl) hgt)) heq
      have h2_le : φInv (A₁ + Real.log (2 : ℝ)) ≤ s_b := by
        have hge : A₁ ≤ A₁ + Real.log 2 := by
          linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        by_contra hgt; push Not at hgt
        have heq2 : φ (φInv (A₁ + Real.log 2)) = A₁ + Real.log 2 := hφInv_eq hge
        have hlt : φ s_b < φ (φInv (A₁ + Real.log 2)) := hφ_strictMono hs_b_pos (hφInv_pos hge) hgt
        have hφ1 : A₁ ≤ φ 1 := by
          rcases eq_or_lt_of_le hs₁_le_one with heq | hlt'
          · dsimp [A₁]; rw [heq]
          · exact le_of_lt (hφ_strictMono hs₁_pos (mem_Ioi.mpr zero_lt_one) hlt')
        linarith [hlt, heq2, hs_b_eq, hφ1]
      have hexp2 : η ≤ Real.exp (-φInv (A₁ + Real.log (2 : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg h2_le)
      have hsum3 : (∑ i ∈ Finset.range 3,
          if i = 0 then (0 : ℝ) else Real.exp (-φInv (A₁ + Real.log (i : ℝ)))) =
          Real.exp (-φInv (A₁ + Real.log (1 : ℝ))) + Real.exp (-φInv (A₁ + Real.log (2 : ℝ))) := by
        simp [Finset.sum_range_succ]
      rw [hsum3, h1_eq] at hle_sum
      linarith
    have hF_tendsto_zero : Tendsto F atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑' (_ : ℕ), (0 : ℝ) := by simp
      rw [h0]
      have hsum1 : Summable (fun i : ℕ =>
          if i = 0 then (0 : ℝ) else Real.exp (-φInv (A₁ + Real.log (i : ℝ)))) := by
        simpa [neg_one_mul] using hsum_pow A₁ le_rfl 1 zero_lt_one
      refine tendsto_tsum_of_dominated_convergence hsum1 (fun i => ?_) ?_
      · by_cases hi : i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          have hlog_nn : 0 ≤ Real.log (i : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
          have hφInv_top : Tendsto (fun A : ℝ => φInv (A + Real.log (i : ℝ))) atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro b
            obtain ⟨Y₀, _, hY₀⟩ := hφInv_superlinear 1 zero_lt_one
            refine ⟨max (max A₁ Y₀) (max 1 b), fun A hA => ?_⟩
            have h1 : Y₀ ≤ A + Real.log (i : ℝ) := by
              have := le_trans (le_max_right A₁ Y₀) (le_trans (le_max_left _ _) hA); linarith
            have h2 := hY₀ (A + Real.log (i : ℝ)) h1
            have h3 : b ≤ A := le_trans (le_max_right 1 b) (le_trans (le_max_right _ _) hA)
            linarith
          exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hφInv_top
      · filter_upwards [eventually_ge_atTop A₁] with A hA
        intro i
        by_cases hi : i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
          have hlog_nn : 0 ≤ Real.log (i : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
          exact Real.exp_le_exp.mpr (neg_le_neg (hφInv_mono (by linarith) (by linarith)))
    -- Apply IVT to find `A* ≥ A₁` with `F(A*) = 1`.
    obtain ⟨A₂, hA₂_ge, hF_A₂_lt⟩ : ∃ A₂ : ℝ, A₁ ≤ A₂ ∧ F A₂ < 1 := by
      have hev := (eventually_ge_atTop A₁).and (hF_tendsto_zero.eventually (gt_mem_nhds zero_lt_one))
      obtain ⟨A₂, h1, h2⟩ := hev.exists
      exact ⟨A₂, h1, h2⟩
    have h1_mem : (1 : ℝ) ∈ Icc (F A₂) (F A₁) := ⟨le_of_lt hF_A₂_lt, le_of_lt hF_A₁_gt⟩
    obtain ⟨Astar, hAstar_mem, hF_Astar⟩ :=
      intermediate_value_Icc' hA₂_ge (hF_cont.mono (fun x hx => hx.1)) h1_mem
    have hAstar_ge : A₁ ≤ Astar := hAstar_mem.1
    -- Construct `S : SpectralData` from `Astar`.
    let lamFun : ℕ → ℝ := fun i =>
      if i = 0 then 1 else Real.exp (-φInv (Astar + Real.log (i : ℝ)))
    have hlam_nonneg : ∀ i, 0 ≤ lamFun i := fun i => by
      dsimp [lamFun]; split_ifs; norm_num; exact le_of_lt (Real.exp_pos _)
    have hlam_anti : Antitone lamFun := by
      refine antitone_nat_of_succ_le (fun i => ?_)
      by_cases hi : i = 0
      · subst hi
        simp only [lamFun, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hA1 : A₁ ≤ Astar + Real.log ((0 + 1 : ℕ) : ℝ) := by norm_num; exact hAstar_ge
        exact le_of_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hφInv_pos hA1)))
      · have hi1 : i + 1 ≠ 0 := by omega
        simp only [lamFun, hi, hi1, ↓reduceIte]
        have hpos_i : (0 : ℝ) < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
        have hlog_nn : 0 ≤ Real.log (i : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
        have hlog_le : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
          Real.log_le_log hpos_i (by push_cast; linarith)
        exact Real.exp_le_exp.mpr (neg_le_neg (hφInv_mono (by linarith) (by linarith)))
    have hlam_le_one : ∀ i, lamFun i ≤ 1 := fun i => hlam_anti (Nat.zero_le i)
    have hlam_pow_sum : ∀ t : ℝ, 0 < t → Summable (fun i => (lamFun i) ^ t) := by
      intro t ht
      have h1 := (hasSum_ite_eq 0 (1 : ℝ)).summable.add (hsum_pow Astar hAstar_ge t ht)
      refine h1.congr (fun i => ?_)
      by_cases hi : i = 0
      · subst hi; simp [lamFun]
      · simp only [lamFun, hi, ↓reduceIte, zero_add]
        rw [← Real.exp_mul]; congr 1; ring
    have hlam_norm : ∑' i, lamFun i = 2 := by
      have hsum1 : Summable (fun i : ℕ =>
          if i = 0 then (0 : ℝ) else Real.exp (-φInv (Astar + Real.log (i : ℝ)))) := by
        simpa [neg_one_mul] using hsum_pow Astar hAstar_ge 1 zero_lt_one
      have heq : lamFun = fun i : ℕ =>
          (if i = 0 then (1 : ℝ) else 0) +
            (if i = 0 then (0 : ℝ) else Real.exp (-φInv (Astar + Real.log (i : ℝ)))) := by
        ext i; by_cases hi : i = 0 <;> simp [lamFun, hi]
      rw [heq, (hasSum_ite_eq 0 (1 : ℝ)).summable.tsum_add hsum1, (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq]
      change 1 + F Astar = 2
      linarith
    let S : SpectralData :=
      { lam := lamFun
        lam_zero := rfl
        lam_nonneg := hlam_nonneg
        lam_le_one := hlam_le_one
        lam_antitone := hlam_anti
        summable_pow := hlam_pow_sum
        norm_one := hlam_norm }
    refine ⟨S, ?_⟩
    -- Compute each term `i ≥ 1`: it equals `ENNReal.ofReal (exp(-Astar) / i)`.
    have hterm : ∀ i : ℕ, 1 ≤ i →
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((S.lam i) ^ (2 * t) * w t) =
          ENNReal.ofReal (Real.exp (-Astar) / (i : ℝ)) := by
      intro i hi
      have hi0 : i ≠ 0 := by omega
      have hlog_nn : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast hi)
      have hy_ge : A₁ ≤ Astar + Real.log (i : ℝ) := by linarith
      let si := φInv (Astar + Real.log (i : ℝ))
      have hsi_pos : 0 < si := hφInv_pos hy_ge
      have heq_f : ∀ t : ℝ, (S.lam i) ^ (2 * t) * w t = Real.exp (-(2 * si) * t) * w t := by
        intro t
        simp only [S, lamFun, hi0, ↓reduceIte, si]
        rw [← Real.exp_mul]; congr 2; ring
      simp_rw [heq_f]
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun t : ℝ => Real.exp (-(2 * si) * t) * w t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hw_pos t ht))
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_L (2 * si) (by linarith)) hnn]
      congr 1
      have hφ_eq : -Real.log (L_w (2 * si)) = Astar + Real.log (i : ℝ) := hφInv_eq hy_ge
      have hL_eq : L_w (2 * si) = Real.exp (-Astar) / (i : ℝ) := by
        have h1 : Real.log (L_w (2 * si)) = -(Astar + Real.log (i : ℝ)) := by linarith
        have h2 := congrArg Real.exp h1
        rw [Real.exp_log (hL_pos (2 * si) (by linarith)), neg_add, Real.exp_add,
          Real.exp_neg (Real.log (i : ℝ)),
          Real.exp_log (by exact_mod_cast hi : (0 : ℝ) < (i : ℝ)), ← div_eq_mul_inv] at h2
        exact h2
      exact hL_eq
    -- Sum diverges in `ENNReal` because `∑ 1/i = ∞`.
    by_contra hne_top
    have hsum_nnreal : Summable (fun i : ℕ =>
        if i = 0 then (0 : ℝ) else Real.exp (-Astar) / (i : ℝ)) := by
      let b : ℕ → NNReal := fun i =>
        ⟨if i = 0 then (0 : ℝ) else Real.exp (-Astar) / (i : ℝ),
          by split_ifs; exact le_rfl; exact div_nonneg (le_of_lt (Real.exp_pos _)) (Nat.cast_nonneg _)⟩
      have hb_ne_top : ∑' i : ℕ, (b i : ENNReal) ≠ ⊤ := by
        convert hne_top using 1
        congr 1; ext i
        by_cases hi : i = 0
        · simp [b, hi]; rfl
        · dsimp only [b]; simp only [hi, ↓reduceIte]
          rw [hterm i (Nat.one_le_iff_ne_zero.mpr hi)]
          exact (ENNReal.ofReal_eq_coe_nnreal
            (div_nonneg (le_of_lt (Real.exp_pos _)) (Nat.cast_nonneg _))).symm
      exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hb_ne_top)
    have hdiv : Summable (fun i : ℕ => (1 : ℝ) / (i : ℝ)) := by
      have h := hsum_nnreal.mul_left (Real.exp Astar)
      refine h.congr (fun i => ?_)
      by_cases hi : i = 0
      · subst hi; simp
      · simp only [hi, ↓reduceIte]
        rw [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact Real.not_summable_one_div_natCast hdiv

/-- **Theorem 3.8, Real/Bochner Form (`paper/manuscript.md`, Section 3.3):**
For every measurable weight `w > 0` on `(0, ∞)`, there exists `S : SpectralData` such that either
some `c_i` fails to be integrable or the real series `∑_{i ≥ 1} c_i` diverges. -/
theorem no_universal_weight_real (w : ℝ → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ t : ℝ, 0 < t → 0 < w t) :
    ∃ S : SpectralData,
      (∃ i : ℕ, 1 ≤ i ∧ ¬ IntegrableOn (fun t : ℝ => (S.lam i) ^ (2 * t) * w t) (Ioi 0)) ∨
      ¬ Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else
        ∫ t in Ioi (0 : ℝ), (S.lam i) ^ (2 * t) * w t) := by
  obtain ⟨S, htop⟩ := no_universal_weight w hw_meas hw_pos
  refine ⟨S, ?_⟩
  by_cases hint : ∀ i : ℕ, 1 ≤ i → IntegrableOn (fun t : ℝ => (S.lam i) ^ (2 * t) * w t) (Ioi 0)
  · right
    intro hsum
    let a : ℕ → ℝ := fun i =>
      if i = 0 then 0 else ∫ t in Ioi (0 : ℝ), (S.lam i) ^ (2 * t) * w t
    have ha_nn : ∀ i, 0 ≤ a i := by
      intro i; dsimp [a]; split_ifs
      · exact le_rfl
      · exact setIntegral_nonneg measurableSet_Ioi (fun t ht =>
          mul_nonneg (S.rpow_nonneg i _) (le_of_lt (hw_pos t ht)))
    have hlt_top : ∑' i : ℕ, ENNReal.ofReal (a i) < ⊤ := by
      let b : ℕ → NNReal := fun i => ⟨a i, ha_nn i⟩
      have hb : Summable b := NNReal.summable_coe.mp hsum
      have hne : ∑' i : ℕ, (b i : ENNReal) ≠ ⊤ :=
        ENNReal.tsum_coe_ne_top_iff_summable.mpr hb
      have heq : ∑' i : ℕ, ENNReal.ofReal (a i) = ∑' i : ℕ, (b i : ENNReal) := by
        congr 1; ext i; exact ENNReal.ofReal_eq_coe_nnreal (ha_nn i)
      simp_rw [heq]; exact lt_top_iff_ne_top.mpr hne
    have hmatch : ∑' i : ℕ, ENNReal.ofReal (a i) =
        ∑' i : ℕ, (if i = 0 then (0 : ENNReal) else
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((S.lam i) ^ (2 * t) * w t)) := by
      congr 1; ext i
      by_cases hi : i = 0
      · simp [a, hi]
      · simp only [a, hi, ↓reduceIte]
        have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
            fun t : ℝ => (S.lam i) ^ (2 * t) * w t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (S.rpow_nonneg i _) (le_of_lt (hw_pos t ht))
        exact ofReal_integral_eq_lintegral_ofReal (hint i (Nat.one_le_iff_ne_zero.mpr hi)) hnn
    rw [hmatch, htop] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  · left
    push Not at hint
    exact hint

/-! ## 4. Theorem 3.9 (Universal Chain-Dependent Repair `w*`, Sharp Bound `1/4`) -/

/-- Elementary sharp inequality `(u - 1) / u^2 ≤ 1 / 4` for `u ≥ 1`, with equality at `u = 2`. -/
theorem elem_quarter_bound (u : ℝ) (hu : 1 ≤ u) : (u - 1) / u ^ 2 ≤ 1 / 4 := by
  have hpos : 0 < u ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (u - 2)]

/-- Universal chain-dependent repair weight `w*(t) = exp(-t) * min 1 (Z(2t)^(-2))`. -/
noncomputable def wStar (S : SpectralData) (t : ℝ) : ℝ :=
  Real.exp (-t) * min 1 ((S.trace (2 * t)) ^ (-2 : ℝ))

lemma wStar_eq_div (S : SpectralData) {t : ℝ} (ht : 0 < t) :
    wStar S t = Real.exp (-t) / (S.trace (2 * t)) ^ 2 := by
  have h1 : 1 ≤ S.trace (2 * t) := S.one_le_trace (by linarith)
  have hpos : 0 < S.trace (2 * t) := lt_of_lt_of_le zero_lt_one h1
  have hrpow : (S.trace (2 * t)) ^ (-2 : ℝ) = ((S.trace (2 * t)) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpos),
      Real.rpow_natCast]
  have hle1 : ((S.trace (2 * t)) ^ 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    nlinarith
  unfold wStar
  rw [hrpow, min_eq_right hle1, div_eq_mul_inv]

private lemma continuousOn_trace_two_mul (S : SpectralData) :
    ContinuousOn (fun t => S.trace (2 * t)) (Ioi 0) :=
  S.continuousOn_trace.comp (continuous_const.mul continuous_id).continuousOn
    (fun t ht => by simp only [mem_Ioi] at ht ⊢; linarith)

private lemma continuousOn_wStar (S : SpectralData) : ContinuousOn (wStar S) (Ioi 0) := by
  have htrace := continuousOn_trace_two_mul S
  refine (Real.continuous_exp.comp continuous_neg).continuousOn.mul
    (continuousOn_const.inf (htrace.rpow_const (fun t ht => Or.inl ?_)))
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (S.one_le_trace (by linarith [mem_Ioi.mp ht])))

private lemma wStar_pos (S : SpectralData) (t : ℝ) (ht : 0 < t) : 0 < wStar S t := by
  rw [wStar_eq_div S ht]
  exact div_pos (Real.exp_pos (-t))
    (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (S.one_le_trace (by linarith))))

private lemma integrableOn_trace_mul_wStar (S : SpectralData) :
    IntegrableOn (fun t => S.trace (2 * t) * wStar S t) (Ioi 0) := by
  have htrace := continuousOn_trace_two_mul S
  have hw_cont := continuousOn_wStar S
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi zero_lt_one 0).congr_fun (fun t _ => by simp) measurableSet_Ioi
  refine hexp_int.mono' ((htrace.mul hw_cont).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have h1 : 1 ≤ S.trace (2 * t) := S.one_le_trace (by linarith)
  rw [wStar_eq_div S ht0, Real.norm_of_nonneg (mul_nonneg (by linarith) (div_nonneg (le_of_lt (Real.exp_pos _)) (by positivity)))]
  have hsimpl : S.trace (2 * t) * (Real.exp (-t) / (S.trace (2 * t)) ^ 2) =
      Real.exp (-t) / S.trace (2 * t) := by
    have hne : S.trace (2 * t) ≠ 0 := by linarith
    field_simp [hne]
  rw [hsimpl]
  exact div_le_self (le_of_lt (Real.exp_pos _)) h1

/-- `wStar S` packaged as an `AdmissibleWeight S`. -/
noncomputable def wStarWeight (S : SpectralData) : AdmissibleWeight S where
  w := wStar S
  continuousOn_w := continuousOn_wStar S
  w_pos := wStar_pos S
  integrable_trace_mul_w := integrableOn_trace_mul_wStar S

/-- **Theorem 3.9 (`paper/manuscript.md`, Section 3.3):**
For every `S : SpectralData`, the universal repair weight `w*(t) = exp(-t) / Z(2t)^2` satisfies
`∑' i ≥ 1, c_i(w*) ≤ 1 / 4`. -/
theorem universal_repair_wStar (S : SpectralData) :
    Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else (wStarWeight S).c i) ∧
    (∑' i : ℕ, if i = 0 then (0 : ℝ) else (wStarWeight S).c i) ≤ 1 / 4 := by
  let aw := wStarWeight S
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℕ → ℝ → ℝ := fun i t => if i = 0 then 0 else (S.lam i) ^ (2 * t) * aw.w t
  let g : ℕ → ℝ → ENNReal := fun i t => ENNReal.ofReal (f i t)
  have hg_meas : ∀ i, AEMeasurable (g i) μ₀ := by
    intro i
    apply ENNReal.measurable_ofReal.comp_aemeasurable
    by_cases hi : i = 0
    · simp [f, hi]
    · have hcont : ContinuousOn (f i) (Ioi 0) := by
        simp only [f, hi, ↓reduceIte]
        exact (S.continuousOn_rpow_two_mul i).mul aw.continuousOn_w
      exact (hcont.aestronglyMeasurable measurableSet_Ioi).aemeasurable
  have htonelli : ∫⁻ t, ∑' i, g i t ∂μ₀ = ∑' i, ∫⁻ t, g i t ∂μ₀ := lintegral_tsum hg_meas
  have hterm_eq : ∀ i, ∫⁻ t, g i t ∂μ₀ = ENNReal.ofReal (if i = 0 then 0 else aw.c i) := by
    intro i
    by_cases hi : i = 0
    · simp [g, f, hi]
    · simp only [g, f, hi, ↓reduceIte]
      have hnn : 0 ≤ᵐ[μ₀] fun t => (S.lam i) ^ (2 * t) * aw.w t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg ht)
      exact (ofReal_integral_eq_lintegral_ofReal (aw.integrableOn_pow_mul_w i) hnn).symm
  have hlhs_le : ∫⁻ t, ∑' i, g i t ∂μ₀ ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have h1 : ∫⁻ t, ∑' i, g i t ∂μ₀ ≤
        ∫⁻ t, ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-t)) ∂μ₀ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hsum_t : Summable (fun i => f i t) := by
        have h := (S.summable_pow (2 * t) (by linarith)).mul_right (aw.w t)
        refine Summable.of_nonneg_of_le (fun i => by
            dsimp [f]; split_ifs; exact le_rfl; exact mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg ht0))
          (fun i => by
            dsimp [f]; split_ifs with hi
            · subst hi; exact mul_nonneg (S.rpow_nonneg 0 _) (aw.w_nonneg ht0)
            · exact le_rfl) h
      have hf_nn : ∀ i, 0 ≤ f i t := fun i => by
        dsimp [f]; split_ifs; exact le_rfl; exact mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg ht0)
      have htsum_eq : ∑' i, f i t = (S.trace (2 * t) - 1) * aw.w t := by
        have hsplit : ∑' i, (S.lam i) ^ (2 * t) =
            1 + ∑' i, (if i = 0 then (0 : ℝ) else (S.lam i) ^ (2 * t)) := by
          have hsub : Summable (fun i => if i = 0 then (0 : ℝ) else (S.lam i) ^ (2 * t)) :=
            Summable.of_nonneg_of_le
              (fun i => by split_ifs; exact le_rfl; exact S.rpow_nonneg i _)
              (fun i => by split_ifs with hi; subst hi; exact S.rpow_nonneg 0 _; exact le_rfl)
              (S.summable_pow (2 * t) (by linarith))
          have hadd := (hasSum_ite_eq 0 (1 : ℝ)).summable.tsum_add hsub
          rw [(hasSum_ite_eq 0 (1 : ℝ)).tsum_eq] at hadd
          rw [← hadd]
          congr 1; ext i; by_cases hi : i = 0
          · subst hi; simp [S.lam_zero]
          · simp [hi]
        have hmul : ∑' i, f i t = (∑' i, if i = 0 then (0 : ℝ) else (S.lam i) ^ (2 * t)) * aw.w t := by
          rw [← tsum_mul_right]
          congr 1; ext i; dsimp [f]; split_ifs <;> ring
        unfold SpectralData.trace at *
        rw [hmul, hsplit]
        ring
      rw [show ∑' i, g i t = ENNReal.ofReal (∑' i, f i t) from
        (ENNReal.ofReal_tsum_of_nonneg hf_nn hsum_t).symm, htsum_eq]
      apply ENNReal.ofReal_le_ofReal
      change (S.trace (2 * t) - 1) * wStar S t ≤ (1 / 4 : ℝ) * Real.exp (-t)
      rw [wStar_eq_div S ht0]
      have hq := elem_quarter_bound (S.trace (2 * t)) (S.one_le_trace (by linarith))
      calc (S.trace (2 * t) - 1) * (Real.exp (-t) / (S.trace (2 * t)) ^ 2)
          = ((S.trace (2 * t) - 1) / (S.trace (2 * t)) ^ 2) * Real.exp (-t) := by ring
        _ ≤ (1 / 4 : ℝ) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right hq (le_of_lt (Real.exp_pos _))
    have h2 : ∫⁻ t, ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-t)) ∂μ₀ =
        ENNReal.ofReal (1 / 4 : ℝ) := by
      have hint : IntegrableOn (fun t : ℝ => (1 / 4 : ℝ) * Real.exp (-t)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi zero_lt_one 0 |>.congr_fun (fun t _ => by simp)
          measurableSet_Ioi).const_mul (1 / 4 : ℝ)
      have hnn : 0 ≤ᵐ[μ₀] fun t : ℝ => (1 / 4 : ℝ) * Real.exp (-t) :=
        Eventually.of_forall (fun t => by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
        integral_exp_neg_Ioi_zero, mul_one]
    exact le_trans h1 (le_of_eq h2)
  have hsum_le_enn : ∑' i : ℕ, ENNReal.ofReal (if i = 0 then (0 : ℝ) else aw.c i) ≤
      ENNReal.ofReal (1 / 4 : ℝ) := by
    have : ∑' i : ℕ, ENNReal.ofReal (if i = 0 then (0 : ℝ) else aw.c i) =
        ∑' i, ∫⁻ t, g i t ∂μ₀ := by congr 1; ext i; exact (hterm_eq i).symm
    rw [this, ← htonelli]
    exact hlhs_le
  have ha_nn : ∀ i : ℕ, 0 ≤ (if i = 0 then (0 : ℝ) else aw.c i) := fun i => by
    split_ifs; exact le_rfl; exact aw.c_nonneg i
  let b : ℕ → NNReal := fun i => ⟨if i = 0 then 0 else aw.c i, ha_nn i⟩
  have hb_ne_top : ∑' i, (b i : ENNReal) ≠ ⊤ := by
    have heq : ∑' i, (b i : ENNReal) =
        ∑' i, ENNReal.ofReal (if i = 0 then (0 : ℝ) else aw.c i) := by
      congr 1; ext i; exact (ENNReal.ofReal_eq_coe_nnreal (ha_nn i)).symm
    rw [heq]
    exact ne_of_lt (lt_of_le_of_lt hsum_le_enn ENNReal.ofReal_lt_top)
  have hsum : Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else aw.c i) :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hb_ne_top)
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn hsum] at hsum_le_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hsum_le_enn

/-- **Theorem 3.9, Sharpness (`paper/manuscript.md`, Section 3.3):**
Equality `∑' i ≥ 1, c_i(w*) = 1 / 4` holds whenever `λ₁ = 1`. -/
theorem universal_repair_wStar_sharp (S : SpectralData) (h1 : S.lam 1 = 1) :
    (∑' i : ℕ, if i = 0 then (0 : ℝ) else (wStarWeight S).c i) = 1 / 4 := by
  have hzero : ∀ i : ℕ, 2 ≤ i → S.lam i = 0 := eq_zero_of_lam_one_eq_one S h1
  have htrace2 : ∀ t : ℝ, 0 < t → S.trace (2 * t) = 2 := by
    intro t ht
    unfold SpectralData.trace
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, S.lam_zero, h1]; norm_num
    · intro i hi
      have hi2 : 2 ≤ i := by simp only [Finset.mem_range, not_lt] at hi; exact hi
      rw [hzero i hi2, Real.zero_rpow (ne_of_gt (by linarith))]
  have hc1 : (wStarWeight S).c 1 = 1 / 4 := by
    unfold AdmissibleWeight.c
    have heq : EqOn (fun t => (S.lam 1) ^ (2 * t) * (wStarWeight S).w t)
        (fun t => (1 / 4 : ℝ) * Real.exp (-t)) (Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      change (S.lam 1) ^ (2 * t) * wStar S t = _
      rw [h1, Real.one_rpow, one_mul, wStar_eq_div S ht0, htrace2 t ht0]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one]
  have hci : ∀ i : ℕ, 2 ≤ i → (wStarWeight S).c i = 0 := by
    intro i hi
    unfold AdmissibleWeight.c
    have heq : EqOn (fun t => (S.lam i) ^ (2 * t) * (wStarWeight S).w t) (fun _ => 0) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [hzero i hi, Real.zero_rpow (ne_of_gt (by linarith [mem_Ioi.mp ht])), zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_zero]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, hc1]
  · intro i hi
    have hi2 : 2 ≤ i := by simp only [Finset.mem_range, not_lt] at hi; exact hi
    have hi0 : i ≠ 0 := by omega
    simp [hi0, hci i hi2]

/-- **Theorem 3.9, Class-Uniform Repair (`paper/manuscript.md`, Section 3.3):**
If `S.trace (2 * t) ≤ B (2 * t)` for all `t > 0` with `B` continuous on `Ioi 0`, then
`w_B(t) = exp(-t) * min 1 (B(2t)⁻¹)` is an `AdmissibleWeight S` with `∑' i ≥ 1, c_i(w_B) ≤ 1`. -/
theorem class_uniform_repair (S : SpectralData) (B : ℝ → ℝ)
    (hB_cont : ContinuousOn B (Ioi 0)) (hB_ge : ∀ t : ℝ, 0 < t → S.trace (2 * t) ≤ B (2 * t)) :
    ∃ aw : AdmissibleWeight S,
      (∀ t : ℝ, aw.w t = Real.exp (-t) * min 1 (B (2 * t))⁻¹) ∧
      Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else aw.c i) ∧
      (∑' i : ℕ, if i = 0 then (0 : ℝ) else aw.c i) ≤ 1 := by
  have hB_ge1 : ∀ t : ℝ, 0 < t → 1 ≤ B (2 * t) := fun t ht =>
    le_trans (S.one_le_trace (by linarith)) (hB_ge t ht)
  let wB : ℝ → ℝ := fun t => Real.exp (-t) * min 1 (B (2 * t))⁻¹
  have hwB_eq : ∀ t : ℝ, 0 < t → wB t = Real.exp (-t) / B (2 * t) := by
    intro t ht
    have h1 := hB_ge1 t ht
    have hinv : (B (2 * t))⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr h1
    dsimp [wB]; rw [min_eq_right hinv, div_eq_mul_inv]
  have hwB_cont : ContinuousOn wB (Ioi 0) := by
    have hcomp : ContinuousOn (fun t => B (2 * t)) (Ioi 0) :=
      hB_cont.comp (continuous_const.mul continuous_id).continuousOn
        (fun t ht => by simp only [mem_Ioi] at ht ⊢; linarith)
    have hdiv : ContinuousOn (fun t => Real.exp (-t) / B (2 * t)) (Ioi 0) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.div hcomp
        (fun t ht => by linarith [hB_ge1 t ht])
    exact hdiv.congr (fun t ht => hwB_eq t ht)
  have hwB_pos : ∀ t : ℝ, 0 < t → 0 < wB t := fun t ht => by
    rw [hwB_eq t ht]; exact div_pos (Real.exp_pos _) (by linarith [hB_ge1 t ht])
  have hwB_int : IntegrableOn (fun t => S.trace (2 * t) * wB t) (Ioi 0) := by
    have htrace : ContinuousOn (fun t => S.trace (2 * t)) (Ioi 0) :=
      S.continuousOn_trace.comp (continuous_const.mul continuous_id).continuousOn
        (fun t ht => by simp only [mem_Ioi] at ht ⊢; linarith)
    have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi zero_lt_one 0).congr_fun (fun t _ => by simp) measurableSet_Ioi
    refine hexp_int.mono' ((htrace.mul hwB_cont).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [hwB_eq t ht0, Real.norm_of_nonneg (mul_nonneg (S.trace_nonneg _)
      (div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [hB_ge1 t ht0])))]
    have hle := hB_ge t ht0
    have hBpos : 0 < B (2 * t) := by linarith [hB_ge1 t ht0]
    calc S.trace (2 * t) * (Real.exp (-t) / B (2 * t))
        = (S.trace (2 * t) / B (2 * t)) * Real.exp (-t) := by ring
      _ ≤ 1 * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right ((div_le_one hBpos).mpr hle) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-t) := one_mul _
  let aw : AdmissibleWeight S :=
    { w := wB
      continuousOn_w := hwB_cont
      w_pos := hwB_pos
      integrable_trace_mul_w := hwB_int }
  refine ⟨aw, fun _ => rfl, ?_⟩
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℕ → ℝ → ℝ := fun i t => if i = 0 then 0 else (S.lam i) ^ (2 * t) * aw.w t
  let g : ℕ → ℝ → ENNReal := fun i t => ENNReal.ofReal (f i t)
  have hg_meas : ∀ i, AEMeasurable (g i) μ₀ := by
    intro i
    apply ENNReal.measurable_ofReal.comp_aemeasurable
    by_cases hi : i = 0
    · simp [f, hi]
    · have hcont : ContinuousOn (f i) (Ioi 0) := by
        simp only [f, hi, ↓reduceIte]
        exact (S.continuousOn_rpow_two_mul i).mul aw.continuousOn_w
      exact (hcont.aestronglyMeasurable measurableSet_Ioi).aemeasurable
  have htonelli : ∫⁻ t, ∑' i, g i t ∂μ₀ = ∑' i, ∫⁻ t, g i t ∂μ₀ := lintegral_tsum hg_meas
  have hterm_eq : ∀ i, ∫⁻ t, g i t ∂μ₀ = ENNReal.ofReal (if i = 0 then 0 else aw.c i) := by
    intro i
    by_cases hi : i = 0
    · simp [g, f, hi]
    · simp only [g, f, hi, ↓reduceIte]
      have hnn : 0 ≤ᵐ[μ₀] fun t => (S.lam i) ^ (2 * t) * aw.w t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg ht)
      exact (ofReal_integral_eq_lintegral_ofReal (aw.integrableOn_pow_mul_w i) hnn).symm
  have hlhs_le : ∫⁻ t, ∑' i, g i t ∂μ₀ ≤ ENNReal.ofReal 1 := by
    have h1 : ∫⁻ t, ∑' i, g i t ∂μ₀ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) ∂μ₀ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hsum_t : Summable (fun i => f i t) :=
        Summable.of_nonneg_of_le
          (fun i => by dsimp [f]; split_ifs; exact le_rfl; exact mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg ht0))
          (fun i => by dsimp [f]; split_ifs with hi; subst hi; exact mul_nonneg (S.rpow_nonneg 0 _) (aw.w_nonneg ht0); exact le_rfl)
          ((S.summable_pow (2 * t) (by linarith)).mul_right (aw.w t))
      have hf_nn : ∀ i, 0 ≤ f i t := fun i => by
        dsimp [f]; split_ifs; exact le_rfl; exact mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg ht0)
      rw [show ∑' i, g i t = ENNReal.ofReal (∑' i, f i t) from
        (ENNReal.ofReal_tsum_of_nonneg hf_nn hsum_t).symm]
      apply ENNReal.ofReal_le_ofReal
      have hle_tr : ∑' i, f i t ≤ S.trace (2 * t) * aw.w t := by
        unfold SpectralData.trace
        rw [← tsum_mul_right]
        exact Summable.tsum_le_tsum (fun i => by
          dsimp [f]; split_ifs with hi; subst hi; exact mul_nonneg (S.rpow_nonneg 0 _) (aw.w_nonneg ht0); exact le_rfl)
          hsum_t ((S.summable_pow (2 * t) (by linarith)).mul_right (aw.w t))
      have hBpos : 0 < B (2 * t) := by linarith [hB_ge1 t ht0]
      calc ∑' i, f i t
          ≤ S.trace (2 * t) * wB t := hle_tr
        _ = (S.trace (2 * t) / B (2 * t)) * Real.exp (-t) := by rw [hwB_eq t ht0]; ring
        _ ≤ 1 * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right ((div_le_one hBpos).mpr (hB_ge t ht0))
              (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-t) := one_mul _
    have h2 : ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) ∂μ₀ = ENNReal.ofReal 1 := by
      have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi zero_lt_one 0).congr_fun (fun t _ => by simp) measurableSet_Ioi
      have hnn : 0 ≤ᵐ[μ₀] fun t : ℝ => Real.exp (-t) :=
        Eventually.of_forall (fun t => le_of_lt (Real.exp_pos _))
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_exp_neg_Ioi_zero]
    exact le_trans h1 (le_of_eq h2)
  have hsum_le_enn : ∑' i : ℕ, ENNReal.ofReal (if i = 0 then (0 : ℝ) else aw.c i) ≤
      ENNReal.ofReal 1 := by
    have : ∑' i : ℕ, ENNReal.ofReal (if i = 0 then (0 : ℝ) else aw.c i) =
        ∑' i, ∫⁻ t, g i t ∂μ₀ := by congr 1; ext i; exact (hterm_eq i).symm
    rw [this, ← htonelli]
    exact hlhs_le
  have ha_nn : ∀ i : ℕ, 0 ≤ (if i = 0 then (0 : ℝ) else aw.c i) := fun i => by
    split_ifs; exact le_rfl; exact aw.c_nonneg i
  let b : ℕ → NNReal := fun i => ⟨if i = 0 then 0 else aw.c i, ha_nn i⟩
  have hb_ne_top : ∑' i, (b i : ENNReal) ≠ ⊤ := by
    have heq : ∑' i, (b i : ENNReal) =
        ∑' i, ENNReal.ofReal (if i = 0 then (0 : ℝ) else aw.c i) := by
      congr 1; ext i; exact (ENNReal.ofReal_eq_coe_nnreal (ha_nn i)).symm
    rw [heq]
    exact ne_of_lt (lt_of_le_of_lt hsum_le_enn ENNReal.ofReal_lt_top)
  have hsum : Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else aw.c i) :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hb_ne_top)
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn hsum] at hsum_le_enn
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hsum_le_enn

/-! ## 5. Proposition 3.10 (`exp(-t - 1/t)` Phase Boundary at `p = 2, A = 1/8`) -/

/-- Laplace transform of the super-exponentially damped weight `exp(-1/t)` on `(0, ∞)`:
`L_expInv(u) = ∫ t in (0, ∞), exp(-u * t - 1 / t) dt`. -/
noncomputable def L_expInv (u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-u * t - 1 / t)

private lemma integrableOn_exp_neg_mul_sub_inv {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => Real.exp (-u * t - 1 / t)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-u * t - 1 / t)) (Ioi 0) :=
    Real.continuous_exp.comp_continuousOn
      ((continuous_const.mul continuous_id).continuousOn.sub
        (continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (mem_Ioi.mp ht))))
  refine (integrableOn_exp_neg_mul_Ioi hu 0).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  exact Real.exp_le_exp.mpr (by have : 0 < 1 / t := one_div_pos.mpr (mem_Ioi.mp ht); linarith)

/-- **Proposition 3.10, Elementary Upper Bound (`paper/manuscript.md`, Section 3.3):**
For all `u ≥ 1`, `L_expInv u ≤ (2 * exp 1 + 1) * u^(-3/4) * exp(-2 * √u)`. -/
theorem L_expInv_upper_bound {u : ℝ} (hu : 1 ≤ u) :
    L_expInv u ≤ (2 * Real.exp 1 + 1) * u ^ (-(3 / 4 : ℝ)) * Real.exp (-2 * Real.sqrt u) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let r : ℝ := Real.sqrt u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
  have hr_sq : r ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
  let t0 : ℝ := 1 / r
  have ht0_pos : 0 < t0 := one_div_pos.mpr hr_pos
  let c : ℝ := Real.sqrt 2 * u ^ (3 / 4 : ℝ)
  have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.rpow_pos_of_pos hu_pos _)
  have hc_sq : c ^ 2 = 2 * u ^ (3 / 2 : ℝ) := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt hu_pos)]
    norm_num
  have h1_eq : Real.exp (-2 * r) = Real.exp (-2 * Real.sqrt u) := rfl
  -- Split `Ioi 0` into `Ioc 0 t0`, `Ioc t0 (2 * t0)`, and `Ioi (2 * t0)`.
  have hint := integrableOn_exp_neg_mul_sub_inv hu_pos
  have hsplit1 : L_expInv u =
      (∫ t in Ioc 0 (2 * t0), Real.exp (-u * t - 1 / t)) +
      (∫ t in Ioi (2 * t0), Real.exp (-u * t - 1 / t)) := by
    unfold L_expInv
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (by linarith))),
      Ioc_union_Ioi_eq_Ioi (by linarith)]
  have hsplit2 : ∫ t in Ioc 0 (2 * t0), Real.exp (-u * t - 1 / t) =
      (∫ t in Ioc 0 t0, Real.exp (-u * t - 1 / t)) +
      (∫ t in Ioc t0 (2 * t0), Real.exp (-u * t - 1 / t)) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (fun t ht => lt_trans ht0_pos ht.1)),
      Ioc_union_Ioc_eq_Ioc (le_of_lt ht0_pos) (by linarith)]
  -- Key pointwise bound on `(0, 2 * t0]`: `exp(-u*t - 1/t) ≤ exp(1 - 2*r) * exp(-c * |t - t0|)`.
  have hpt : ∀ t ∈ Ioc 0 (2 * t0),
      Real.exp (-u * t - 1 / t) ≤
        Real.exp (1 - 2 * r) * Real.exp (-c * |t - t0|) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ 2 * t0 := ht.2
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiff : u * t + 1 / t - 2 * r = (r * t - 1) ^ 2 / t := by
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      field_simp [ht_ne]
      nlinarith [hr_sq]
    have hquad_ge : (u ^ (3 / 2 : ℝ) / 2) * (t - t0) ^ 2 ≤ (r * t - 1) ^ 2 / t := by
      have hrt : r * t - 1 = r * (t - t0) := by
        dsimp [t0]; field_simp [hr_pos.ne']
      rw [hrt, mul_pow, hr_sq]
      have hnum : u * (t - t0) ^ 2 / (2 * t0) ≤ u * (t - t0) ^ 2 / t :=
        div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hu_pos) (sq_nonneg _)) ht_pos ht_le
      have hcoef : u / (2 * t0) = u ^ (3 / 2 : ℝ) / 2 := by
        dsimp [t0]
        rw [show r = u ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow u]
        have h1 : u * u ^ (1 / 2 : ℝ) = u ^ (3 / 2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one u]
          rw [← Real.rpow_add hu_pos 1 (1 / 2)]; norm_num
        field_simp [Real.rpow_pos_of_pos hu_pos (1 / 2 : ℝ) |>.ne']
        linarith
      calc (u ^ (3 / 2 : ℝ) / 2) * (t - t0) ^ 2
          = u * (t - t0) ^ 2 / (2 * t0) := by rw [← hcoef]; ring
        _ ≤ u * (t - t0) ^ 2 / t := hnum
    -- Use `x^2 ≥ 2*|x| - 1` for `x = (c / 2) * |t - t0|`.
    have hlin_sq : c * |t - t0| - 1 ≤ (u ^ (3 / 2 : ℝ) / 2) * (t - t0) ^ 2 := by
      have hsq_eq : (c / 2 * |t - t0|) ^ 2 = (u ^ (3 / 2 : ℝ) / 2) * (t - t0) ^ 2 := by
        rw [mul_pow, div_pow, hc_sq, sq_abs]; ring
      nlinarith [sq_nonneg (c / 2 * |t - t0| - 1)]
    linarith
  -- Bound 1: integral on `Ioc 0 t0`.
  have hI1 : ∫ t in Ioc 0 t0, Real.exp (-u * t - 1 / t) ≤
      (Real.exp (1 - 2 * r) / c) := by
    have hmono : (∫ t in Ioc 0 t0, Real.exp (-u * t - 1 / t)) ≤
        ∫ t in Ioc 0 t0, Real.exp (1 - 2 * r) * Real.exp (-c * (t0 - t)) := by
      refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) ?_ measurableSet_Ioc ?_
      · exact (Continuous.integrableOn_Ioc (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))))
      · intro t ht
        have habs : |t - t0| = t0 - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
        have h := hpt t ⟨ht.1, by linarith [ht.2]⟩
        rwa [habs] at h
    have heval : ∫ t in Ioc 0 t0, Real.exp (-c * (t0 - t)) = (1 - Real.exp (-c * t0)) / c := by
      rw [← intervalIntegral.integral_of_le (le_of_lt ht0_pos)]
      have hderiv : ∀ x ∈ uIcc 0 t0,
          HasDerivAt (fun t : ℝ => Real.exp (-c * (t0 - t)) / c) (Real.exp (-c * (t0 - x))) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => -c * (t0 - t)) c x := by
          have h1 : HasDerivAt (fun t : ℝ => t0 - t) (-1) x :=
            ((hasDerivAt_const x t0).sub (hasDerivAt_id x)).congr_deriv (by ring)
          exact (h1.const_mul (-c)).congr_deriv (by ring)
        have h2 := hlin.exp.div_const c
        refine h2.congr_deriv ?_
        field_simp [hc_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))) _ _)]
      simp [sub_div]
    rw [integral_const_mul, heval] at hmono
    have hle1 : (1 - Real.exp (-c * t0)) / c ≤ 1 / c :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c * t0)]) (le_of_lt hc_pos)
    calc ∫ t in Ioc 0 t0, Real.exp (-u * t - 1 / t)
        ≤ Real.exp (1 - 2 * r) * ((1 - Real.exp (-c * t0)) / c) := hmono
      _ ≤ Real.exp (1 - 2 * r) * (1 / c) :=
          mul_le_mul_of_nonneg_left hle1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (1 - 2 * r) / c := mul_one_div _ _
  -- Bound 2: integral on `Ioc t0 (2 * t0)`.
  have hI2 : ∫ t in Ioc t0 (2 * t0), Real.exp (-u * t - 1 / t) ≤
      (Real.exp (1 - 2 * r) / c) := by
    have hmono : (∫ t in Ioc t0 (2 * t0), Real.exp (-u * t - 1 / t)) ≤
        ∫ t in Ioc t0 (2 * t0), Real.exp (1 - 2 * r) * Real.exp (-c * (t - t0)) := by
      refine setIntegral_mono_on
        (hint.mono_set (fun t ht => lt_trans ht0_pos ht.1)) ?_ measurableSet_Ioc ?_
      · exact (Continuous.integrableOn_Ioc (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))))
      · intro t ht
        have habs : |t - t0| = t - t0 := abs_of_nonneg (by linarith [ht.1])
        have h := hpt t ⟨lt_trans ht0_pos ht.1, ht.2⟩
        rwa [habs] at h
    have heval : ∫ t in Ioc t0 (2 * t0), Real.exp (-c * (t - t0)) = (1 - Real.exp (-c * t0)) / c := by
      rw [← intervalIntegral.integral_of_le (by linarith : t0 ≤ 2 * t0)]
      have hderiv : ∀ x ∈ uIcc t0 (2 * t0),
          HasDerivAt (fun t : ℝ => -Real.exp (-c * (t - t0)) / c) (Real.exp (-c * (x - t0))) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => -c * (t - t0)) (-c) x := by
          have h1 : HasDerivAt (fun t : ℝ => t - t0) 1 x :=
            ((hasDerivAt_id x).sub (hasDerivAt_const x t0)).congr_deriv (by ring)
          exact (h1.const_mul (-c)).congr_deriv (by ring)
        have h2 := hlin.exp.neg.div_const c
        refine h2.congr_deriv ?_
        field_simp [hc_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))) _ _)]
      have hsub : 2 * t0 - t0 = t0 := by ring
      rw [hsub, sub_self, mul_zero, Real.exp_zero]
      ring
    rw [integral_const_mul, heval] at hmono
    have hle1 : (1 - Real.exp (-c * t0)) / c ≤ 1 / c :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c * t0)]) (le_of_lt hc_pos)
    calc ∫ t in Ioc t0 (2 * t0), Real.exp (-u * t - 1 / t)
        ≤ Real.exp (1 - 2 * r) * ((1 - Real.exp (-c * t0)) / c) := hmono
      _ ≤ Real.exp (1 - 2 * r) * (1 / c) :=
          mul_le_mul_of_nonneg_left hle1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (1 - 2 * r) / c := mul_one_div _ _
  -- Bound 3: tail integral on `Ioi (2 * t0)`.
  have hI3 : ∫ t in Ioi (2 * t0), Real.exp (-u * t - 1 / t) ≤
      u ^ (-(3 / 4 : ℝ)) * Real.exp (-2 * r) := by
    have hmono : (∫ t in Ioi (2 * t0), Real.exp (-u * t - 1 / t)) ≤
        ∫ t in Ioi (2 * t0), Real.exp (-u * t) := by
      refine setIntegral_mono_on
        (hint.mono_set (Ioi_subset_Ioi (by linarith)))
        (integrableOn_exp_neg_mul_Ioi hu_pos (2 * t0)) measurableSet_Ioi ?_
      intro t ht
      have ht_pos : 0 < t := lt_trans (by linarith) (mem_Ioi.mp ht)
      exact Real.exp_le_exp.mpr (by have : 0 < 1 / t := one_div_pos.mpr ht_pos; linarith)
    rw [integral_exp_neg_mul_Ioi hu_pos (2 * t0)] at hmono
    have harg : -u * (2 * t0) = -2 * r := by
      dsimp [t0]; field_simp [hr_pos.ne']; linarith [hr_sq]
    rw [harg] at hmono
    have hu_inv : 1 / u ≤ u ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hu_pos), one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _)
        (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (3 / 4 : ℝ) ≤ 1))
    calc ∫ t in Ioi (2 * t0), Real.exp (-u * t - 1 / t)
        ≤ Real.exp (-2 * r) / u := hmono
      _ = (1 / u) * Real.exp (-2 * r) := by ring
      _ ≤ u ^ (-(3 / 4 : ℝ)) * Real.exp (-2 * r) :=
          mul_le_mul_of_nonneg_right hu_inv (le_of_lt (Real.exp_pos _))
  -- Combine bounds 1, 2, 3 using `1 / c ≤ u^(-3/4)` (since `√2 ≥ 1`).
  have hinv_c : 1 / c ≤ u ^ (-(3 / 4 : ℝ)) := by
    dsimp [c]
    rw [Real.rpow_neg (le_of_lt hu_pos), one_div]
    refine inv_anti₀ (Real.rpow_pos_of_pos hu_pos _) ?_
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.rpow_pos_of_pos hu_pos (3 / 4 : ℝ)]
  have hI12 : Real.exp (1 - 2 * r) / c ≤
      Real.exp 1 * u ^ (-(3 / 4 : ℝ)) * Real.exp (-2 * r) := by
    rw [show (1 : ℝ) - 2 * r = 1 + (-2 * r) by ring, Real.exp_add]
    calc Real.exp 1 * Real.exp (-2 * r) / c
        = Real.exp 1 * (1 / c) * Real.exp (-2 * r) := by ring
      _ ≤ Real.exp 1 * u ^ (-(3 / 4 : ℝ)) * Real.exp (-2 * r) := by
          gcongr
  rw [hsplit1, hsplit2]
  linarith

/-- **Proposition 3.10, Elementary Lower Bound (`paper/manuscript.md`, Section 3.3):**
For all `u ≥ 1`, `exp(-1) * u^(-3/4) * exp(-2 * √u) ≤ L_expInv u`. -/
theorem L_expInv_lower_bound {u : ℝ} (hu : 1 ≤ u) :
    Real.exp (-1) * u ^ (-(3 / 4 : ℝ)) * Real.exp (-2 * Real.sqrt u) ≤ L_expInv u := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let r : ℝ := Real.sqrt u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
  have hr_sq : r ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
  let t0 : ℝ := 1 / r
  let len : ℝ := u ^ (-(3 / 4 : ℝ))
  have ht0_pos : 0 < t0 := one_div_pos.mpr hr_pos
  have hlen_pos : 0 < len := Real.rpow_pos_of_pos hu_pos _
  have hsub : Ioc t0 (t0 + len) ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans ht0_pos ht.1
  have hint := integrableOn_exp_neg_mul_sub_inv hu_pos
  have h1 : ∫ t in Ioc t0 (t0 + len), Real.exp (-1 - 2 * r) ≤
      ∫ t in Ioc t0 (t0 + len), Real.exp (-u * t - 1 / t) := by
    have : IsFiniteMeasure (volume.restrict (Ioc t0 (t0 + len))) :=
      ⟨by simp⟩
    refine setIntegral_mono_on (integrable_const (Real.exp (-1 - 2 * r)))
      (hint.mono_set hsub) measurableSet_Ioc ?_
    intro t ht
    apply Real.exp_le_exp.mpr
    have ht_ge : t0 ≤ t := le_of_lt ht.1
    have ht_pos : 0 < t := lt_trans ht0_pos ht.1
    have hs_nn : 0 ≤ t - t0 := by linarith
    have hs_le : t - t0 ≤ len := by linarith [ht.2]
    have hdiff : u * t + 1 / t - 2 * r = u * (t - t0) ^ 2 / t := by
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      dsimp [t0]; field_simp [ht_ne, hr_ne]; rw [← hr_sq]; ring
    have hbound : u * (t - t0) ^ 2 / t ≤ 1 := by
      have h1 : u * (t - t0) ^ 2 / t ≤ u * len ^ 2 / t0 := by
        have hnum : u * (t - t0) ^ 2 ≤ u * len ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hs_le) (le_of_lt hu_pos)
        exact div_le_div₀ (by positivity) hnum ht0_pos ht_ge
      have heq : u * len ^ 2 / t0 = 1 := by
        dsimp [len, t0]
        rw [show r = u ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow u, div_div_eq_mul_div, div_one,
          ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu_pos)]
        nth_rw 1 [← Real.rpow_one u]
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
        norm_num
      linarith
    linarith
  have h2 : ∫ t in Ioc t0 (t0 + len), Real.exp (-u * t - 1 / t) ≤ L_expInv u := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall (fun _ ht => hsub ht))
    exact Eventually.of_forall (fun t => le_of_lt (Real.exp_pos _))
  have h3 : ∫ _ in Ioc t0 (t0 + len), Real.exp (-1 - 2 * r) =
      len * Real.exp (-1 - 2 * r) := by
    rw [setIntegral_const, smul_eq_mul]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (le_of_lt hlen_pos)]
  rw [h3, show (-1 : ℝ) - 2 * r = -1 + (-2 * r) by ring, Real.exp_add] at h1
  linarith

private lemma summable_one_div_mul_log_rpow_three_halves :
    Summable (fun i : ℕ => (1 : ℝ) / (((i + 2 : ℕ) : ℝ) * (Real.log ((i + 2 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))) := by
  let g : ℝ → ℝ := fun x => -2 * (Real.log x) ^ (-(1 / 2 : ℝ))
  have hstep : ∀ k : ℕ,
      (1 : ℝ) / (((k + 3 : ℕ) : ℝ) * (Real.log ((k + 3 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) ≤
        g ((k + 3 : ℕ) : ℝ) - g ((k + 2 : ℕ) : ℝ) := by
    intro k
    have ha : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hab : ((k + 2 : ℕ) : ℝ) < ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
    have hderiv : ∀ x ∈ Ioo (((k + 2 : ℕ) : ℝ)) (((k + 3 : ℕ) : ℝ)),
        HasDerivAt g (1 / (x * (Real.log x) ^ (3 / 2 : ℝ))) x := by
      intro x hx
      have hx1 : 1 < x := by linarith [hx.1]
      have hx_pos : 0 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have h1 : HasDerivAt (fun y : ℝ => (Real.log y) ^ (-(1 / 2 : ℝ)))
          (-(1 / 2 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ) - 1) * x⁻¹) x := by
        have hlogd := Real.hasDerivAt_log (ne_of_gt hx_pos)
        exact (hlogd.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (ne_of_gt hlog_pos))).congr_deriv (by ring)
      have h2 := h1.const_mul (-2 : ℝ)
      refine h2.congr_deriv ?_
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (le_of_lt hlog_pos)]
      field_simp [hx_pos.ne', (Real.rpow_pos_of_pos hlog_pos (3 / 2 : ℝ)).ne']
    have hcont : ContinuousOn g (Icc (((k + 2 : ℕ) : ℝ)) (((k + 3 : ℕ) : ℝ))) := by
      refine continuousOn_const.mul ?_
      refine ContinuousOn.rpow_const ?_ (fun x hx => Or.inl (ne_of_gt (Real.log_pos (by linarith [hx.1]))))
      exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (by linarith [hx.1]))
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun x => 1 / (x * (Real.log x) ^ (3 / 2 : ℝ))) hab hcont hderiv
    have hsub1 : (((k + 3 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ)) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc_eq
    rw [← hc_eq]
    have hc_pos : 0 < c := by linarith [hc_mem.1]
    have hlog_c_pos : 0 < Real.log c := Real.log_pos (by linarith [hc_mem.1])
    have hlog_le : Real.log c ≤ Real.log ((k + 3 : ℕ) : ℝ) :=
      Real.log_le_log hc_pos (le_of_lt hc_mem.2)
    have hrpow_le : (Real.log c) ^ (3 / 2 : ℝ) ≤ (Real.log ((k + 3 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hlog_c_pos) hlog_le (by norm_num)
    exact one_div_le_one_div_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos hlog_c_pos _))
      (mul_le_mul (le_of_lt hc_mem.2) hrpow_le (le_of_lt (Real.rpow_pos_of_pos hlog_c_pos _))
        (by positivity))
  have hsum_shift : Summable (fun k : ℕ =>
      (1 : ℝ) / (((k + 3 : ℕ) : ℝ) * (Real.log ((k + 3 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))) := by
    refine summable_of_sum_range_le (c := 2 * (Real.log 2) ^ (-(1 / 2 : ℝ)))
      (fun k => by
        have hlog : 0 < Real.log ((k + 3 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
        exact div_nonneg zero_le_one (mul_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hlog _))))
      (fun n => ?_)
    calc ∑ k ∈ Finset.range n,
            (1 : ℝ) / (((k + 3 : ℕ) : ℝ) * (Real.log ((k + 3 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
        ≤ ∑ k ∈ Finset.range n, (g ((k + 3 : ℕ) : ℝ) - g ((k + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun k _ => hstep k)
      _ = g ((n + 2 : ℕ) : ℝ) - g (2 : ℝ) := by
          convert Finset.sum_range_sub (fun k => g ((k + 2 : ℕ) : ℝ)) n using 2
      _ ≤ 2 * (Real.log 2) ^ (-(1 / 2 : ℝ)) := by
          have hg_nonpos : g ((n + 2 : ℕ) : ℝ) ≤ 0 := by
            dsimp [g]
            have hlog : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
            have : 0 ≤ (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_nonneg (le_of_lt hlog) _
            linarith
          dsimp [g] at hg_nonpos ⊢
          linarith
  exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hsum_shift)

/-- **Proposition 3.10 (`paper/manuscript.md`, Section 3.3):**
For `s_i = B + A * (log(i+1))^p` with `A > 0` and `p > 1`, the Laplace-weighted series
`∑' i, L_expInv (2 * s_i + 1)` converges if and only if `p > 2` or (`p = 2` and `A ≥ 1/8`). -/
theorem expInv_phase_boundary {A B p : ℝ} (hA : 0 < A) (hp : 1 < p) :
    Summable (fun i : ℕ => L_expInv (2 * (B + A * (Real.log ((i : ℝ) + 1)) ^ p) + 1)) ↔
    (2 < p ∨ (p = 2 ∧ 1 / 8 ≤ A)) := by
  let u : ℕ → ℝ := fun i => 2 * (B + A * (Real.log ((i : ℝ) + 1)) ^ p) + 1
  have hu_top : Tendsto u atTop atTop := by
    have hlog : Tendsto (fun i : ℕ => Real.log ((i : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow : Tendsto (fun i : ℕ => (Real.log ((i : ℝ) + 1)) ^ p) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < p)).comp hlog
    have hmul : Tendsto (fun i : ℕ => (2 * A) * (Real.log ((i : ℝ) + 1)) ^ p) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hrpow
    have hadd : Tendsto (fun i : ℕ => (2 * A) * (Real.log ((i : ℝ) + 1)) ^ p + (2 * B + 1))
        atTop atTop := hmul.atTop_add tendsto_const_nhds
    refine hadd.congr (fun i => by dsimp [u]; ring)
  have hu_ge1 : ∀ᶠ i : ℕ in atTop, 1 ≤ u i := hu_top.eventually_ge_atTop 1
  constructor
  · -- `→`: Show divergence if `p < 2` or (`p = 2` and `A < 1/8`).
    intro hsum
    by_contra hnot
    push Not at hnot
    obtain ⟨hp_le2, hA_lt⟩ := hnot
    -- In either case, eventually `u i^(-3/4) * exp(-2 * √(u i)) ≥ 1 / (i + 1)`.
    have hlow : ∀ᶠ i : ℕ in atTop,
        Real.exp (-1) * ((1 : ℝ) / ((i : ℝ) + 1)) ≤ L_expInv (u i) := by
      have hlog_top : Tendsto (fun i : ℕ => Real.log ((i : ℝ) + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rcases lt_or_eq_of_le hp_le2 with hp_lt2 | rfl
      · -- `1 < p < 2`: `2 * √(u i) + (3/4) * log(u i) ≤ log(i + 1)` eventually.
        have hq : 0 < 2 - p := by linarith
        have hdiv_top : Tendsto (fun i : ℕ => (Real.log ((i : ℝ) + 1)) ^ (2 - p)) atTop atTop :=
          (tendsto_rpow_atTop hq).comp hlog_top
        let K : ℝ := 2 * A + |2 * B + 1| + 1
        have hK_pos : 0 < K := by positivity
        have hev : ∀ᶠ i : ℕ in atTop,
            1 ≤ u i ∧ 16 * K ≤ (Real.log ((i : ℝ) + 1)) ^ (2 - p) ∧
            3 ≤ Real.log ((i : ℝ) + 1) ∧
            (Real.log ((i : ℝ) + 1)) ^ (3 / 2 : ℝ) ≤ Real.exp (Real.log ((i : ℝ) + 1) / 4) := by
          have h1 : ∀ᶠ i : ℕ in atTop,
              (Real.log ((i : ℝ) + 1)) ^ (3 / 2 : ℝ) ≤ Real.exp (Real.log ((i : ℝ) + 1) / 4) := by
            have hlim : Tendsto (fun x : ℝ => x ^ (3 / 2 : ℝ) / Real.exp (x / 4)) atTop (nhds 0) := by
              have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
              have hcomp : Tendsto (fun x : ℝ => (x / 4) ^ 2 * Real.exp (-(x / 4))) atTop (nhds 0) :=
                h.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
              refine squeeze_zero_norm' ?_ (by simpa using hcomp.const_mul 16)
              filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
              rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) (le_of_lt (Real.exp_pos _))),
                div_eq_mul_inv, ← Real.exp_neg]
              have hle : x ^ (3 / 2 : ℝ) ≤ x ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
              rw [Real.rpow_two] at hle
              have heq : 16 * ((x / 4) ^ 2 * Real.exp (-(x / 4))) = x ^ 2 * Real.exp (-(x / 4)) := by ring
              simp_rw [heq]
              exact mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
            filter_upwards [(hlim.comp hlog_top).eventually (gt_mem_nhds zero_lt_one)] with i hi
            exact le_of_lt ((div_lt_one (Real.exp_pos _)).mp hi)
          exact hu_ge1.and ((hdiv_top.eventually_ge_atTop (16 * K)).and
            ((hlog_top.eventually_ge_atTop 3).and h1))
        filter_upwards [hev] with i ⟨hu1, hpow_ge, hlog3, hexp_dom⟩
        have hL := L_expInv_lower_bound hu1
        let x := Real.log ((i : ℝ) + 1)
        have hx_pos : 0 < x := by linarith
        have hu_le : u i ≤ K * x ^ p := by
          have hx_ge1 : 1 ≤ x ^ p := Real.one_le_rpow (by linarith) (by linarith)
          have habs : 2 * B + 1 ≤ |2 * B + 1| := le_abs_self _
          calc u i = 2 * A * x ^ p + (2 * B + 1) := by dsimp [u]; ring
            _ ≤ 2 * A * x ^ p + |2 * B + 1| * 1 := by linarith
            _ ≤ 2 * A * x ^ p + |2 * B + 1| * x ^ p := by gcongr
            _ ≤ K * x ^ p := by dsimp [K]; nlinarith [hx_ge1]
        have h16u : 16 * u i ≤ x ^ 2 := by
          have h1 : 16 * K * x ^ p ≤ x ^ (2 - p) * x ^ p :=
            mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg (le_of_lt hx_pos) p)
          have h2 : x ^ (2 - p) * x ^ p = x ^ 2 := by
            rw [← Real.rpow_add hx_pos]; norm_num
          nlinarith
        have h2sqrt : 2 * Real.sqrt (u i) ≤ x / 2 := by
          have hsq : (2 * Real.sqrt (u i)) ^ 2 ≤ (x / 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
          nlinarith [Real.sqrt_nonneg (u i)]
        have hu_rpow_le : (u i) ^ (3 / 4 : ℝ) ≤ x ^ (3 / 2 : ℝ) := by
          have hu_x2 : u i ≤ x ^ 2 := by linarith
          calc (u i) ^ (3 / 4 : ℝ)
              ≤ (x ^ 2) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) hu_x2 (by norm_num)
            _ = x ^ (3 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]; norm_num
        have hu_neg_ge : Real.exp (-(x / 4)) ≤ (u i) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.exp_neg]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) (le_trans hu_rpow_le hexp_dom)
        have hexp_ge : Real.exp (-(x / 2)) ≤ Real.exp (-2 * Real.sqrt (u i)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hprod : (1 : ℝ) / ((i : ℝ) + 1) ≤ (u i) ^ (-(3 / 4 : ℝ)) * Real.exp (-2 * Real.sqrt (u i)) := by
          have h1 : Real.exp (-x) ≤ Real.exp (-(x / 4)) * Real.exp (-(x / 2)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-x) = 1 / ((i : ℝ) + 1) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
          rw [h2] at h1
          exact le_trans h1 (mul_le_mul hu_neg_ge hexp_ge (le_of_lt (Real.exp_pos _))
            (Real.rpow_nonneg (by linarith) _))
        have hmul := mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.exp_pos (-1)))
        linarith
      · -- `p = 2` and `A < 1/8`: `2 * √(2*A) < 1`, so `u i^(-3/4) * exp(-2*√(u i)) ≥ 1/(i+1)` eventually.
        have hA_lt' : A < 1 / 8 := hA_lt rfl
        let θ : ℝ := 2 * Real.sqrt (2 * A)
        have hθ_lt1 : θ < 1 := by
          have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
          have hsq : θ ^ 2 < 1 ^ 2 := by
            dsimp [θ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
          nlinarith
        let δ : ℝ := (1 - θ) / 2
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        have hev : ∀ᶠ i : ℕ in atTop,
            1 ≤ u i ∧ 1 ≤ Real.log ((i : ℝ) + 1) ∧
            2 * Real.sqrt (u i) ≤ (θ + δ / 2) * Real.log ((i : ℝ) + 1) ∧
            (u i) ^ (3 / 4 : ℝ) ≤ Real.exp ((δ / 2) * Real.log ((i : ℝ) + 1)) := by
          have h1 : ∀ᶠ i : ℕ in atTop,
              2 * Real.sqrt (u i) ≤ (θ + δ / 2) * Real.log ((i : ℝ) + 1) := by
            have hgap : 0 < (θ + δ / 2) ^ 2 - 8 * A := by
              have hθsq : θ ^ 2 = 8 * A := by
                dsimp [θ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
              nlinarith [Real.sqrt_nonneg (2 * A)]
            filter_upwards [hu_ge1, hlog_top.eventually_ge_atTop
              (max 1 (Real.sqrt ((|4 * (2 * B + 1)| + 1) / ((θ + δ / 2) ^ 2 - 8 * A))))] with i hu1 hlog
            have hx_ge1 : 1 ≤ Real.log ((i : ℝ) + 1) := le_trans (le_max_left _ _) hlog
            have hsq_ge : (|4 * (2 * B + 1)| + 1) / ((θ + δ / 2) ^ 2 - 8 * A) ≤
                (Real.log ((i : ℝ) + 1)) ^ 2 := by
              have h2 := le_trans (le_max_right _ _) hlog
              have h2_sq := mul_self_le_mul_self (Real.sqrt_nonneg _) h2
              rw [← sq, Real.sq_sqrt (by positivity), ← sq] at h2_sq
              exact h2_sq
            have h4u : 4 * u i ≤ (θ + δ / 2) ^ 2 * (Real.log ((i : ℝ) + 1)) ^ 2 := by
              have hmul := (div_le_iff₀ hgap).mp hsq_ge
              rw [mul_sub, mul_comm _ ((θ + δ / 2) ^ 2), mul_comm _ (8 * A)] at hmul
              have habs : 4 * (2 * B + 1) ≤ |4 * (2 * B + 1)| := le_abs_self _
              have hu_eq : 4 * u i = 8 * A * (Real.log ((i : ℝ) + 1)) ^ 2 + 4 * (2 * B + 1) := by
                dsimp [u]; rw [Real.rpow_two]; ring
              calc 4 * u i
                  = 8 * A * (Real.log ((i : ℝ) + 1)) ^ 2 + 4 * (2 * B + 1) := hu_eq
                _ ≤ 8 * A * (Real.log ((i : ℝ) + 1)) ^ 2 + |4 * (2 * B + 1)| := by
                    linarith [habs]
                _ ≤ (θ + δ / 2) ^ 2 * (Real.log ((i : ℝ) + 1)) ^ 2 := by linarith only [hmul]
            have hsq : (2 * Real.sqrt (u i)) ^ 2 ≤ ((θ + δ / 2) * Real.log ((i : ℝ) + 1)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by linarith), mul_pow]; linarith
            have hrhs_nn : 0 ≤ (θ + δ / 2) * Real.log ((i : ℝ) + 1) :=
              mul_nonneg (by dsimp [θ]; linarith [Real.sqrt_nonneg (2 * A)]) (by linarith)
            nlinarith [Real.sqrt_nonneg (u i)]
          have h2 : ∀ᶠ i : ℕ in atTop,
              (u i) ^ (3 / 4 : ℝ) ≤ Real.exp ((δ / 2) * Real.log ((i : ℝ) + 1)) := by
            let K : ℝ := 2 * A + |2 * B + 1| + 1
            have hK_pos : 0 < K := by positivity
            have hlim : Tendsto (fun x : ℝ => (K * x ^ 2) / Real.exp ((δ / 2) * x)) atTop (nhds 0) := by
              have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
              have hcomp : Tendsto (fun x : ℝ => ((δ / 2) * x) ^ 2 * Real.exp (-((δ / 2) * x)))
                  atTop (nhds 0) :=
                h.comp (Tendsto.const_mul_atTop (half_pos hδ_pos) tendsto_id)
              have hscaled := hcomp.const_mul (K / (δ / 2) ^ 2)
              rw [mul_zero] at hscaled
              refine hscaled.congr (fun x => ?_)
              have hne : (δ / 2) ^ 2 ≠ 0 := by positivity
              rw [Real.exp_neg]
              field_simp [hne, (Real.exp_pos ((δ / 2) * x)).ne']
            filter_upwards [hu_ge1, hlog_top.eventually_ge_atTop 1,
              (hlim.comp hlog_top).eventually (gt_mem_nhds zero_lt_one)] with i hu1 hx1 hlt
            have hu_le : u i ≤ K * (Real.log ((i : ℝ) + 1)) ^ 2 := by
              have hsq1 : 1 ≤ (Real.log ((i : ℝ) + 1)) ^ 2 := by nlinarith
              have habs : 2 * B + 1 ≤ |2 * B + 1| := le_abs_self _
              calc u i = 2 * A * (Real.log ((i : ℝ) + 1)) ^ 2 + (2 * B + 1) := by
                    dsimp [u]; rw [Real.rpow_two]; ring
                _ ≤ 2 * A * (Real.log ((i : ℝ) + 1)) ^ 2 + |2 * B + 1| * 1 := by linarith
                _ ≤ 2 * A * (Real.log ((i : ℝ) + 1)) ^ 2 + |2 * B + 1| * (Real.log ((i : ℝ) + 1)) ^ 2 := by gcongr
                _ ≤ K * (Real.log ((i : ℝ) + 1)) ^ 2 := by dsimp [K]; linarith
            have hle1 : (u i) ^ (3 / 4 : ℝ) ≤ u i := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
            have hle2 : K * (Real.log ((i : ℝ) + 1)) ^ 2 ≤ Real.exp ((δ / 2) * Real.log ((i : ℝ) + 1)) :=
              le_of_lt ((div_lt_one (Real.exp_pos _)).mp hlt)
            linarith
          exact hu_ge1.and ((hlog_top.eventually_ge_atTop 1).and (h1.and h2))
        filter_upwards [hev] with i ⟨hu1, hx1, h2sqrt, hu_dom⟩
        have hL := L_expInv_lower_bound hu1
        let x := Real.log ((i : ℝ) + 1)
        have hu_neg_ge : Real.exp (-(δ / 2 * x)) ≤ (u i) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.exp_neg]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) hu_dom
        have hexp_ge : Real.exp (-((θ + δ / 2) * x)) ≤ Real.exp (-2 * Real.sqrt (u i)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hprod : (1 : ℝ) / ((i : ℝ) + 1) ≤ (u i) ^ (-(3 / 4 : ℝ)) * Real.exp (-2 * Real.sqrt (u i)) := by
          have h1 : Real.exp (-x) ≤ Real.exp (-(δ / 2 * x)) * Real.exp (-((θ + δ / 2) * x)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            dsimp [δ]; nlinarith
          have h2 : Real.exp (-x) = 1 / ((i : ℝ) + 1) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
          rw [h2] at h1
          exact le_trans h1 (mul_le_mul hu_neg_ge hexp_ge (le_of_lt (Real.exp_pos _))
            (Real.rpow_nonneg (by linarith) _))
        have hmul := mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.exp_pos (-1)))
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlow
    have hsum_shift : Summable (fun k : ℕ => L_expInv (u (k + N))) :=
      (summable_nat_add_iff N).mpr hsum
    have hsum_harm : Summable (fun k : ℕ => (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1)) := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (hsum_shift.mul_left (Real.exp 1))
      have h := hN (k + N) (by omega)
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos 1))
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact not_summable_one_div_nat_add_one ((summable_nat_add_iff N).mp hsum_harm)
  · -- `←`: Show convergence when `p > 2` or (`p = 2` and `A ≥ 1/8`).
    intro hcond
    have hlog_top : Tendsto (fun i : ℕ => Real.log ((i : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rcases hcond with hp_gt2 | ⟨rfl, hA_ge⟩
    · -- Case `p > 2`: eventually `2 * √(u i) ≥ 2 * log(i + 1)`, so `L_expInv (u i) ≤ C / (i + 1)^2`.
      have hq : 0 < p - 2 := by linarith
      have hpow_top : Tendsto (fun i : ℕ => (Real.log ((i : ℝ) + 1)) ^ (p - 2)) atTop atTop :=
        (tendsto_rpow_atTop hq).comp hlog_top
      have hev : ∀ᶠ i : ℕ in atTop,
          1 ≤ u i ∧ 1 ≤ Real.log ((i : ℝ) + 1) ∧
          (2 + |2 * B + 1|) / A ≤ (Real.log ((i : ℝ) + 1)) ^ (p - 2) :=
        hu_ge1.and ((hlog_top.eventually_ge_atTop 1).and
          (hpow_top.eventually_ge_atTop ((2 + |2 * B + 1|) / A)))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      rw [← summable_nat_add_iff N]
      have hdom : Summable (fun k : ℕ =>
          (2 * Real.exp 1 + 1) * ((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 2)) :=
        ((summable_nat_add_iff N).mpr summable_one_div_nat_add_one_sq).mul_left _
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
      · exact setIntegral_nonneg measurableSet_Ioi (fun _ _ => le_of_lt (Real.exp_pos _))
      · obtain ⟨hu1, hx1, hpow⟩ := hN (k + N) (by omega)
        let x := Real.log (((k + N : ℕ) : ℝ) + 1)
        have hx_pos : 0 < x := by linarith
        have hu_ge : x ^ 2 ≤ u (k + N) := by
          have hmul : 2 + |2 * B + 1| ≤ A * x ^ (p - 2) := by
            dsimp [x] at hpow ⊢; linarith [(div_le_iff₀ hA).mp hpow]
          have hmul2 : (2 + |2 * B + 1|) * x ^ 2 ≤ A * x ^ p := by
            have h1 := mul_le_mul_of_nonneg_right hmul (sq_nonneg x)
            have h2 : x ^ (p - 2) * x ^ 2 = x ^ p := by
              rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; ring_nf
            rw [mul_assoc, h2] at h1
            exact h1
          have hx_sq1 : 1 ≤ x ^ 2 := by nlinarith
          have habs : -(2 * B + 1) ≤ |2 * B + 1| := neg_le_abs _
          have habs_nn : 0 ≤ |2 * B + 1| := abs_nonneg _
          dsimp [u]; nlinarith
        have h2sqrt : 2 * x ≤ 2 * Real.sqrt (u (k + N)) := by
          have : x ≤ Real.sqrt (u (k + N)) := by
            rw [← Real.sqrt_sq (le_of_lt hx_pos)]; exact Real.sqrt_le_sqrt hu_ge
          linarith
        have hU := L_expInv_upper_bound hu1
        have hu_neg_le : (u (k + N)) ^ (-(3 / 4 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by linarith), inv_le_one₀ (Real.rpow_pos_of_pos (by linarith) _)]
          exact Real.one_le_rpow hu1 (by norm_num)
        have hexp_le : Real.exp (-2 * Real.sqrt (u (k + N))) ≤
            1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
          have h1 : Real.exp (-2 * Real.sqrt (u (k + N))) ≤ Real.exp (-2 * x) :=
            Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-2 * x) = 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
            rw [show (-2 : ℝ) * x = -(x + x) by ring, Real.exp_neg, Real.exp_add,
              Real.exp_log (by positivity), ← sq, inv_eq_one_div]
          linarith
        calc L_expInv (u (k + N))
            ≤ (2 * Real.exp 1 + 1) * (u (k + N)) ^ (-(3 / 4 : ℝ)) *
                Real.exp (-2 * Real.sqrt (u (k + N))) := hU
          _ ≤ (2 * Real.exp 1 + 1) * 1 * (1 / (((k + N : ℕ) : ℝ) + 1) ^ 2) := by
              gcongr
          _ = (2 * Real.exp 1 + 1) * (1 / (((k + N : ℕ) : ℝ) + 1) ^ 2) := by ring
    · -- Case `p = 2` and `A ≥ 1/8`: `L_expInv (u i) ≤ C / ((i+1) * (log(i+1))^(3/2))`.
      let C_abs : ℝ := |4 * (2 * B + 1)|
      have hev : ∀ᶠ i : ℕ in atTop,
          1 ≤ u i ∧ max 2 ((C_abs + 1) / 2) ≤ Real.log ((i : ℝ) + 1) ∧
          (1 / 8 : ℝ) * (Real.log ((i : ℝ) + 1)) ^ 2 ≤ u i ∧ 1 ≤ i := by
        have h1 : ∀ᶠ i : ℕ in atTop, (1 / 8 : ℝ) * (Real.log ((i : ℝ) + 1)) ^ 2 ≤ u i := by
          filter_upwards [hlog_top.eventually_ge_atTop (max 1 (Real.sqrt (8 * |2 * B + 1|)))] with i hlog
          have hsq : 8 * |2 * B + 1| ≤ (Real.log ((i : ℝ) + 1)) ^ 2 := by
            have h2 := le_trans (le_max_right _ _) hlog
            have h2_sq := mul_self_le_mul_self (Real.sqrt_nonneg _) h2
            rw [← sq, Real.sq_sqrt (by positivity), ← sq] at h2_sq
            exact h2_sq
          have habs : -(2 * B + 1) ≤ |2 * B + 1| := neg_le_abs _
          dsimp [u]; rw [Real.rpow_two]; nlinarith
        exact hu_ge1.and ((hlog_top.eventually_ge_atTop (max 2 ((C_abs + 1) / 2))).and
          (h1.and (eventually_ge_atTop 1)))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      rw [← summable_nat_add_iff (N + 1)]
      let M : ℝ := (2 * Real.exp 1 + 1) * (8 : ℝ) ^ (3 / 4 : ℝ) * Real.exp 1
      have hdom : Summable (fun k : ℕ =>
          M * ((1 : ℝ) / (((k + (N + 1) : ℕ) : ℝ) + 1) *
            ((Real.log (((k + (N + 1) : ℕ) : ℝ) + 1)) ^ (3 / 2 : ℝ))⁻¹)) := by
        have hbase := (summable_nat_add_iff N).mpr summable_one_div_mul_log_rpow_three_halves
        refine (hbase.mul_left M).congr (fun k => ?_)
        have hnat : ((k + N + 2 : ℕ) : ℝ) = ((k + (N + 1) : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hnat, one_div, mul_inv]
        ring
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
      · exact setIntegral_nonneg measurableSet_Ioi (fun _ _ => le_of_lt (Real.exp_pos _))
      · obtain ⟨hu1, hlog_ge, hu_quad, _⟩ := hN (k + (N + 1)) (by omega)
        let x := Real.log (((k + (N + 1) : ℕ) : ℝ) + 1)
        have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hlog_ge
        have hx_pos : 0 < x := by linarith
        have h4u_ge : (x - 1) ^ 2 ≤ 4 * u (k + (N + 1)) := by
          have hxC : (C_abs + 1) / 2 ≤ x := le_trans (le_max_right _ _) hlog_ge
          have habs : -(4 * (2 * B + 1)) ≤ C_abs := neg_le_abs _
          have hu_eq : 4 * u (k + (N + 1)) = 8 * A * x ^ 2 + 4 * (2 * B + 1) := by
            dsimp [u]; rw [Real.rpow_two]; ring
          have h8A : x ^ 2 ≤ 8 * A * x ^ 2 := by
            have h1 : 1 ≤ 8 * A := by linarith
            simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
          have hB : 1 - 2 * x ≤ 4 * (2 * B + 1) := by linarith [hxC, habs]
          calc (x - 1) ^ 2 = x ^ 2 + (-2 * x + 1) := by ring
            _ ≤ 8 * A * x ^ 2 + 4 * (2 * B + 1) := add_le_add h8A (by linarith [hB])
            _ = 4 * u (k + (N + 1)) := hu_eq.symm
        have h2sqrt : x - 1 ≤ 2 * Real.sqrt (u (k + (N + 1))) := by
          have h1 : x - 1 ≤ Real.sqrt (4 * u (k + (N + 1))) := by
            rw [← Real.sqrt_sq (by linarith : 0 ≤ x - 1)]; exact Real.sqrt_le_sqrt h4u_ge
          have h2 : Real.sqrt (4 * u (k + (N + 1))) = 2 * Real.sqrt (u (k + (N + 1))) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
          linarith
        have hexp_le : Real.exp (-2 * Real.sqrt (u (k + (N + 1)))) ≤
            Real.exp 1 * (1 / (((k + (N + 1) : ℕ) : ℝ) + 1)) := by
          have h1 : Real.exp (-2 * Real.sqrt (u (k + (N + 1)))) ≤ Real.exp (1 - x) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity),
            inv_eq_one_div] at h1
          exact h1
        have hu_neg_le : (u (k + (N + 1))) ^ (-(3 / 4 : ℝ)) ≤
            (8 : ℝ) ^ (3 / 4 : ℝ) * (x ^ (3 / 2 : ℝ))⁻¹ := by
          rw [Real.rpow_neg (by linarith)]
          have h1 : ((1 / 8 : ℝ) * x ^ 2) ^ (3 / 4 : ℝ) ≤ (u (k + (N + 1))) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hu_quad (by norm_num)
          have h2 : ((1 / 8 : ℝ) * x ^ 2) ^ (3 / 4 : ℝ) =
              ((8 : ℝ) ^ (3 / 4 : ℝ))⁻¹ * x ^ (3 / 2 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (sq_nonneg x), one_div,
              Real.inv_rpow (by norm_num), ← Real.rpow_natCast,
              ← Real.rpow_mul (le_of_lt hx_pos)]
            norm_num
          rw [h2] at h1
          have hinv := inv_anti₀ (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))
            (Real.rpow_pos_of_pos hx_pos _)) h1
          rwa [mul_inv, inv_inv] at hinv
        have hU := L_expInv_upper_bound hu1
        calc L_expInv (u (k + (N + 1)))
            ≤ (2 * Real.exp 1 + 1) * (u (k + (N + 1))) ^ (-(3 / 4 : ℝ)) *
                Real.exp (-2 * Real.sqrt (u (k + (N + 1)))) := hU
          _ ≤ (2 * Real.exp 1 + 1) * ((8 : ℝ) ^ (3 / 4 : ℝ) * (x ^ (3 / 2 : ℝ))⁻¹) *
                (Real.exp 1 * (1 / (((k + (N + 1) : ℕ) : ℝ) + 1))) := by
              have hC : 0 ≤ 2 * Real.exp 1 + 1 := by positivity
              have hmul1 := mul_le_mul hu_neg_le hexp_le
                (le_of_lt (Real.exp_pos _)) (by positivity)
              nlinarith
          _ = M * ((1 : ℝ) / (((k + (N + 1) : ℕ) : ℝ) + 1) * (x ^ (3 / 2 : ℝ))⁻¹) := by
              dsimp [M]; ring

/-! ## 6. Axiom Verification

```lean
#print axioms CompactMC.integral_pow_mul_exp_neg
#print axioms CompactMC.aldous_spectral_identity_ennreal
#print axioms CompactMC.aldous_second_moment_iff
#print axioms CompactMC.logPow_admissible_iff
#print axioms CompactMC.logPow_aldous_diverges
#print axioms CompactMC.no_universal_weight
#print axioms CompactMC.no_universal_weight_real
#print axioms CompactMC.elem_quarter_bound
#print axioms CompactMC.universal_repair_wStar
#print axioms CompactMC.universal_repair_wStar_sharp
#print axioms CompactMC.class_uniform_repair
#print axioms CompactMC.L_expInv_upper_bound
#print axioms CompactMC.L_expInv_lower_bound
#print axioms CompactMC.expInv_phase_boundary
```
-/

end CompactMC
