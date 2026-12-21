import Mathlib

set_option autoImplicit false

open scoped Topology BigOperators
open MeasureTheory Set Filter

namespace CompactMC

/-!
# Core Definitions, Degenerate Cases, Monotonicity, and `(UD) ↔ ∃ w, (A_w)`

This module formalizes the foundational structures and core theorems from
`paper/manuscript.md`:

- **Section 2.1**: `SpectralData`, `AdmissibleWeight`, `CondUD`, `D_func`, `CondA`,
  and **Proposition 2.1(1)** (`eq_zero_of_lam_one_eq_one`, `two_atom_dichotomy`).
- **Section 5**: **Lemma 5.1** (`pow_mul_W_le_c`, `pow_le_c_div_W`, `l2_diff_le_dw_div_W`).
- **Section 6.4**: **Proposition 6.7(1)** (`condUD_iff_exists_condA`).
-/

/-! ## 1. Shared Core Structures -/

/-- Abstract eigenvalue sequence of a pseudofinite reversible Markov chain
(cf. `paper/manuscript.md`, Section 2.1). -/
structure SpectralData where
  lam : ℕ → ℝ
  lam_zero : lam 0 = 1
  lam_nonneg : ∀ i, 0 ≤ lam i
  lam_le_one : ∀ i, lam i ≤ 1
  lam_antitone : Antitone lam
  summable_pow : ∀ t : ℝ, 0 < t → Summable (fun i => (lam i) ^ t)
  norm_one : ∑' i, lam i = 2

namespace SpectralData

/-- Spectral trace `Z(t) = ∑' i, (lam i) ^ t` for `t > 0`. -/
noncomputable def trace (S : SpectralData) (t : ℝ) : ℝ :=
  ∑' i, (S.lam i) ^ t

/-- Spectral decay rate `s_i = -log (lam i)` (meaningful when `lam i > 0`). -/
noncomputable def decayRate (S : SpectralData) (i : ℕ) : ℝ :=
  -Real.log (S.lam i)

/-- Indices `i ≥ 1` with strictly positive eigenvalue `lam i > 0`. -/
def supportIdx (S : SpectralData) : Type :=
  {i : ℕ // 1 ≤ i ∧ 0 < S.lam i}

lemma summable_lam (S : SpectralData) : Summable S.lam := by
  have h := S.summable_pow 1 zero_lt_one
  simpa [Real.rpow_one] using h

lemma rpow_nonneg (S : SpectralData) (i : ℕ) (t : ℝ) : 0 ≤ (S.lam i) ^ t :=
  Real.rpow_nonneg (S.lam_nonneg i) t

lemma rpow_le_one (S : SpectralData) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : (S.lam i) ^ t ≤ 1 :=
  Real.rpow_le_one (S.lam_nonneg i) (S.lam_le_one i) ht

lemma rpow_antitone_right (S : SpectralData) (i : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (S.lam i) ^ t ≤ (S.lam i) ^ s := by
  rcases eq_or_lt_of_le (S.lam_nonneg i) with h0 | hpos
  · rw [← h0, Real.zero_rpow (ne_of_gt (lt_of_lt_of_le hs hst)), Real.zero_rpow (ne_of_gt hs)]
  · exact Real.rpow_le_rpow_of_exponent_ge hpos (S.lam_le_one i) hst

lemma continuousOn_rpow_two_mul (S : SpectralData) (i : ℕ) :
    ContinuousOn (fun t : ℝ => (S.lam i) ^ (2 * t)) (Ioi 0) := by
  rcases eq_or_lt_of_le (S.lam_nonneg i) with h0 | hpos
  · refine ContinuousOn.congr (f := fun _ => (0 : ℝ)) continuousOn_const ?_
    intro t ht
    rw [← h0]; dsimp only
    exact Real.zero_rpow (ne_of_gt (by linarith [mem_Ioi.mp ht] : (0 : ℝ) < 2 * t))
  · exact (continuous_const.rpow (continuous_const.mul continuous_id)
      (fun _ => Or.inl (ne_of_gt hpos))).continuousOn

lemma one_le_trace (S : SpectralData) {t : ℝ} (ht : 0 < t) : 1 ≤ S.trace t := by
  unfold trace
  have h0 : (S.lam 0) ^ t = 1 := by rw [S.lam_zero, Real.one_rpow]
  rw [← h0]
  exact (S.summable_pow t ht).le_tsum 0 (fun i _ => S.rpow_nonneg i t)

lemma trace_nonneg (S : SpectralData) (t : ℝ) : 0 ≤ S.trace t :=
  tsum_nonneg (fun i => S.rpow_nonneg i t)

lemma trace_antitoneOn (S : SpectralData) : AntitoneOn S.trace (Ioi 0) := by
  intro s hs t ht hst
  exact Summable.tsum_le_tsum
    (fun i => S.rpow_antitone_right i hs hst)
    (S.summable_pow t ht)
    (S.summable_pow s hs)

lemma continuousOn_trace (S : SpectralData) : ContinuousOn S.trace (Ioi 0) := by
  intro t₀ ht₀
  have hr : 0 < t₀ / 2 := half_pos ht₀
  have hcont_sub : Continuous (Set.domRestrict (Ioi (t₀ / 2)) S.trace) := by
    have hf : ∀ i : ℕ, Continuous (fun x : Ioi (t₀ / 2) => (S.lam i) ^ (x : ℝ)) := by
      intro i
      rcases eq_or_lt_of_le (S.lam_nonneg i) with h0 | hpos
      · refine Continuous.congr (f := fun _ => (0 : ℝ)) continuous_const ?_
        intro x
        rw [← h0, Real.zero_rpow (ne_of_gt (lt_trans hr (mem_Ioi.mp x.2)))]
      · exact continuous_const.rpow continuous_subtype_val (fun _ => Or.inl (ne_of_gt hpos))
    have hle : ∀ (i : ℕ) (x : Ioi (t₀ / 2)), ‖(S.lam i) ^ (x : ℝ)‖ ≤ (S.lam i) ^ (t₀ / 2) := by
      intro i x
      rw [Real.norm_of_nonneg (S.rpow_nonneg i _)]
      exact S.rpow_antitone_right i hr (le_of_lt (mem_Ioi.mp x.2))
    exact continuous_tsum hf (S.summable_pow (t₀ / 2) hr) hle
  have hcont_on : ContinuousOn S.trace (Ioi (t₀ / 2)) :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  exact (hcont_on.continuousAt (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith [mem_Ioi.mp ht₀])))).continuousWithinAt

end SpectralData

/-- An admissible weight function `w` on `(0, ∞)` for a spectral chain `S`
(cf. `paper/manuscript.md`, Section 3.3 & Section 5). -/
structure AdmissibleWeight (S : SpectralData) where
  w : ℝ → ℝ
  continuousOn_w : ContinuousOn w (Ioi 0)
  w_pos : ∀ t : ℝ, 0 < t → 0 < w t
  integrable_trace_mul_w : IntegrableOn (fun t => S.trace (2 * t) * w t) (Ioi 0)

namespace AdmissibleWeight

variable {S : SpectralData}

/-- Cumulative weight `W(t) = ∫ s in (0, t], w(s) ds`. -/
noncomputable def W (aw : AdmissibleWeight S) (t : ℝ) : ℝ :=
  ∫ s in Ioc 0 t, aw.w s

/-- Weighted spectral coefficient `c_i = ∫ t in (0, ∞), λ_i^(2t) w(t) dt`. -/
noncomputable def c (aw : AdmissibleWeight S) (i : ℕ) : ℝ :=
  ∫ t in Ioi 0, (S.lam i) ^ (2 * t) * aw.w t

lemma w_nonneg (aw : AdmissibleWeight S) {t : ℝ} (ht : 0 < t) : 0 ≤ aw.w t :=
  le_of_lt (aw.w_pos t ht)

lemma integrableOn_w_Ioi (aw : AdmissibleWeight S) : IntegrableOn aw.w (Ioi 0) := by
  refine aw.integrable_trace_mul_w.mono'
    (aw.continuousOn_w.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (aw.w_nonneg ht)]
  have h1 : 1 ≤ S.trace (2 * t) := S.one_le_trace (by linarith [mem_Ioi.mp ht])
  nlinarith [aw.w_pos t ht]

lemma integrableOn_w_Ioc (aw : AdmissibleWeight S) (t : ℝ) : IntegrableOn aw.w (Ioc 0 t) :=
  aw.integrableOn_w_Ioi.mono_set Ioc_subset_Ioi_self

lemma integrableOn_pow_mul_w (aw : AdmissibleWeight S) (i : ℕ) :
    IntegrableOn (fun t => (S.lam i) ^ (2 * t) * aw.w t) (Ioi 0) := by
  refine aw.integrable_trace_mul_w.mono'
    (((S.continuousOn_rpow_two_mul i).mul aw.continuousOn_w).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 0 < 2 * t := by linarith [mem_Ioi.mp ht]
  have hle : (S.lam i) ^ (2 * t) ≤ S.trace (2 * t) :=
    (S.summable_pow (2 * t) ht2).le_tsum i (fun j _ => S.rpow_nonneg j (2 * t))
  rw [Real.norm_of_nonneg (mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg ht))]
  exact mul_le_mul_of_nonneg_right hle (aw.w_nonneg ht)

lemma W_pos (aw : AdmissibleWeight S) {t : ℝ} (ht : 0 < t) : 0 < aw.W t := by
  unfold W
  have hsub_icc : Icc (t / 2) t ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le (half_pos ht) hs.1
  have hcont_icc : ContinuousOn aw.w (Icc (t / 2) t) := aw.continuousOn_w.mono hsub_icc
  obtain ⟨s₀, hs₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) hcont_icc
  have hm_pos : 0 < aw.w s₀ := aw.w_pos s₀ (hsub_icc hs₀)
  have hsub_ioc : Ioc (t / 2) t ⊆ Ioc 0 t := fun s hs => ⟨lt_trans (half_pos ht) hs.1, hs.2⟩
  have h1 : (∫ s in Ioc (t / 2) t, aw.w s₀) ≤ ∫ s in Ioc (t / 2) t, aw.w s := by
    have : IsFiniteMeasure (volume.restrict (Ioc (t / 2) t)) :=
      ⟨by simp⟩
    refine setIntegral_mono_on (integrable_const (aw.w s₀))
      ((aw.integrableOn_w_Ioc t).mono_set hsub_ioc) measurableSet_Ioc ?_
    intro s hs
    exact hmin ⟨le_of_lt hs.1, hs.2⟩
  have h2 : (∫ s in Ioc (t / 2) t, aw.w s) ≤ ∫ s in Ioc 0 t, aw.w s := by
    refine setIntegral_mono_set (aw.integrableOn_w_Ioc t) ?_
      (Eventually.of_forall (fun _ hs => hsub_ioc hs))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact aw.w_nonneg hs.1
  have h3 : (∫ _ in Ioc (t / 2) t, aw.w s₀) = (t - t / 2) * aw.w s₀ := by
    rw [setIntegral_const, smul_eq_mul]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ t - t / 2)]
  have hpos : 0 < (t - t / 2) * aw.w s₀ := mul_pos (by linarith) hm_pos
  linarith

lemma c_nonneg (aw : AdmissibleWeight S) (i : ℕ) : 0 ≤ aw.c i :=
  setIntegral_nonneg measurableSet_Ioi (fun _ ht =>
    mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg ht))

end AdmissibleWeight

/-- Uniform-diagonal condition `(UD)` (cf. `paper/manuscript.md`, Section 6.4):
for all `t > 0`, `∑_{i ≥ 1} λ_i^(2t) ‖ν_i‖_∞^2 < ∞`. -/
def CondUD (S : SpectralData) (normInf : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    Summable (fun i : ℕ => if i = 0 then 0 else (S.lam i) ^ (2 * t) * (normInf i) ^ 2)

/-- Uniform-diagonal series `D(t) = ∑_{i ≥ 1} λ_i^(2t) ‖ν_i‖_∞^2`. -/
noncomputable def D_func (S : SpectralData) (normInf : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' i : ℕ, if i = 0 then 0 else (S.lam i) ^ (2 * t) * (normInf i) ^ 2

/-- Weighted condition `(A_w)` (cf. `paper/manuscript.md`, Section 5 & Section 6.4):
`∑_{i ≥ 1} c_i ‖ν_i‖_∞^2 < ∞`. -/
def CondA (S : SpectralData) (W : AdmissibleWeight S) (normInf : ℕ → ℝ) : Prop :=
  Summable (fun i : ℕ => if i = 0 then 0 else W.c i * (normInf i) ^ 2)

/-! ## 2. Theorem 1 — Proposition 2.1(1) (Degenerate Case `λ₁ = 1` & Two-Atom Dichotomy) -/

/-- **Proposition 2.1(1), Part 1 (`paper/manuscript.md`, Section 2.1):**
In `SpectralData`, if `λ₁ = 1`, then `λᵢ = 0` for all `i ≥ 2`. -/
theorem eq_zero_of_lam_one_eq_one (S : SpectralData) (h1 : S.lam 1 = 1) :
    ∀ i : ℕ, 2 ≤ i → S.lam i = 0 := by
  have hsum : Summable S.lam := S.summable_lam
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hhead : ∑ i ∈ Finset.range 2, S.lam i = 2 := by
    simp [Finset.sum_range_succ, S.lam_zero, h1]
    norm_num
  rw [hhead, S.norm_one] at hsplit
  have htail_zero : ∑' i, S.lam (i + 2) = 0 := by linarith
  have htail_sum : Summable (fun i => S.lam (i + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hle : S.lam (k + 2) ≤ ∑' j, S.lam (j + 2) :=
    htail_sum.le_tsum k (fun j _ => S.lam_nonneg (j + 2))
  linarith [S.lam_nonneg (k + 2)]

/-- **Proposition 2.1(1), Part 2 (`paper/manuscript.md`, Section 2.1):**
If `ν₁` is a zero-mean, unit-variance measurable function on a probability space `(Ω, μ)`
satisfying `1 + ν₁(x) ν₁(y) ≥ 0` for `(μ × μ)`-almost every `(x, y)`, then there exist
`M > 0` and `m > 0` with `M * m = 1` such that `ν₁ ∈ {M, -m}` almost everywhere. -/
theorem two_atom_dichotomy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν₁ : Ω → ℝ}
    (hmeas : Measurable ν₁)
    (hmean : ∫ x, ν₁ x ∂μ = 0)
    (hvar : ∫ x, (ν₁ x) ^ 2 ∂μ = 1)
    (hpos : ∀ᵐ p ∂(μ.prod μ), 0 ≤ 1 + ν₁ p.1 * ν₁ p.2) :
    ∃ M m : ℝ, 0 < M ∧ 0 < m ∧ M * m = 1 ∧ ∀ᵐ x ∂μ, ν₁ x = M ∨ ν₁ x = -m := by
  have hint_sq : Integrable (fun x => (ν₁ x) ^ 2) μ := by
    by_contra h
    rw [integral_undef h] at hvar
    norm_num at hvar
  have hint : Integrable ν₁ μ := by
    refine ((integrable_const (1 : ℝ)).add hint_sq).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_abs (ν₁ x), sq_nonneg (|ν₁ x| - 1)]
  -- Helper: no pair of positive-measure sets can make `1 + ν₁ x * ν₁ y < 0` everywhere on `A ×ˢ B`.
  have hprod_contra : ∀ (A B : Set Ω), MeasurableSet A → MeasurableSet B →
      μ A ≠ 0 → μ B ≠ 0 → (∀ x ∈ A, ∀ y ∈ B, 1 + ν₁ x * ν₁ y < 0) → False := by
    intro A B _ _ hμA hμB hlt
    have hsub : A ×ˢ B ⊆ {p : Ω × Ω | ¬ (0 ≤ 1 + ν₁ p.1 * ν₁ p.2)} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact not_le.mpr (hlt x hx y hy)
    have hzero : (μ.prod μ) (A ×ˢ B) = 0 := measure_mono_null hsub hpos
    rw [Measure.prod_prod] at hzero
    exact mul_ne_zero hμA hμB hzero
  -- Step 1: `ν₁` takes strictly positive and strictly negative values on positive-measure sets.
  have h_not_ae_zero : ¬ (ν₁ =ᵐ[μ] 0) := by
    intro h0
    have hsq0 : (fun x => (ν₁ x) ^ 2) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [h0] with x hx
      have hx' : ν₁ x = 0 := hx
      simp [hx']
    rw [integral_congr_ae hsq0, integral_zero] at hvar
    norm_num at hvar
  have hpos_meas : μ {x | 0 < ν₁ x} ≠ 0 := by
    intro hzero
    have hle : ∀ᵐ x ∂μ, 0 ≤ -ν₁ x := by
      have : ∀ᵐ x ∂μ, ν₁ x ≤ 0 := by
        rw [ae_iff]
        simpa [not_le] using hzero
      filter_upwards [this] with x hx
      linarith
    have hint_neg : ∫ x, -ν₁ x ∂μ = 0 := by rw [integral_neg, hmean, neg_zero]
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hle hint.neg).mp hint_neg
    apply h_not_ae_zero
    filter_upwards [h0] with x hx
    have hx' : -ν₁ x = 0 := hx
    show ν₁ x = 0
    linarith
  have hneg_meas : μ {x | ν₁ x < 0} ≠ 0 := by
    intro hzero
    have hle : ∀ᵐ x ∂μ, 0 ≤ ν₁ x := by
      rw [ae_iff]
      simpa [not_le] using hzero
    exact h_not_ae_zero ((integral_eq_zero_iff_of_nonneg_ae hle hint).mp hmean)
  -- Extract quantitative positive-measure tails `{ν₁ ≥ c₂}` and `{ν₁ ≤ -c₁}`.
  have hex_neg : ∃ c₁ : ℝ, 0 < c₁ ∧ μ {x | ν₁ x ≤ -c₁} ≠ 0 := by
    by_contra h
    push Not at h
    have hunion : {x | ν₁ x < 0} ⊆ ⋃ n : ℕ, {x | ν₁ x ≤ -(1 / ((n : ℝ) + 1))} := by
      intro x hx
      change ν₁ x < 0 at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
      exact mem_iUnion.mpr ⟨n, show ν₁ x ≤ -(1 / ((n : ℝ) + 1)) by linarith⟩
    have hnull : μ (⋃ n : ℕ, {x | ν₁ x ≤ -(1 / ((n : ℝ) + 1))}) = 0 :=
      measure_iUnion_null (fun n => h (1 / ((n : ℝ) + 1)) (by positivity))
    exact hneg_meas (measure_mono_null hunion hnull)
  have hex_pos : ∃ c₂ : ℝ, 0 < c₂ ∧ μ {x | c₂ ≤ ν₁ x} ≠ 0 := by
    by_contra h
    push Not at h
    have hunion : {x | 0 < ν₁ x} ⊆ ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ ν₁ x} := by
      intro x hx
      change 0 < ν₁ x at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact mem_iUnion.mpr ⟨n, show 1 / ((n : ℝ) + 1) ≤ ν₁ x by linarith⟩
    have hnull : μ (⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ ν₁ x}) = 0 :=
      measure_iUnion_null (fun n => h (1 / ((n : ℝ) + 1)) (by positivity))
    exact hpos_meas (measure_mono_null hunion hnull)
  obtain ⟨c₁, hc₁_pos, hc₁_meas⟩ := hex_neg
  obtain ⟨c₂, hc₂_pos, hc₂_meas⟩ := hex_pos
  -- Step 2: `ν₁` is a.e. bounded above by `1 / c₁` and below by `-(1 / c₂)`.
  have hae_upper : ∀ᵐ x ∂μ, ν₁ x ≤ 1 / c₁ := by
    rw [ae_iff]
    by_contra hμA
    have hA : MeasurableSet {x | ¬ (ν₁ x ≤ 1 / c₁)} :=
      (measurableSet_le hmeas measurable_const).compl
    have hB : MeasurableSet {x | ν₁ x ≤ -c₁} :=
      measurableSet_le hmeas measurable_const
    refine hprod_contra _ _ hA hB hμA hc₁_meas ?_
    intro x hx y hy
    have hx' : 1 / c₁ < ν₁ x := not_le.mp hx
    have h1 : ν₁ x * (-c₁) < (1 / c₁) * (-c₁) :=
      mul_lt_mul_of_neg_right hx' (neg_lt_zero.mpr hc₁_pos)
    have h2 : ν₁ x * ν₁ y ≤ ν₁ x * (-c₁) :=
      mul_le_mul_of_nonneg_left hy (le_of_lt (lt_trans (by positivity) hx'))
    have h3 : (1 / c₁) * (-c₁) = -1 := by field_simp [hc₁_pos.ne']
    linarith
  have hae_lower : ∀ᵐ x ∂μ, -(1 / c₂) ≤ ν₁ x := by
    rw [ae_iff]
    by_contra hμB
    have hA : MeasurableSet {x | c₂ ≤ ν₁ x} :=
      measurableSet_le measurable_const hmeas
    have hB : MeasurableSet {x | ¬ (-(1 / c₂) ≤ ν₁ x)} :=
      (measurableSet_le measurable_const hmeas).compl
    refine hprod_contra _ _ hA hB hc₂_meas hμB ?_
    intro x hx y hy
    have hx' : c₂ ≤ ν₁ x := hx
    have hy' : ν₁ y < -(1 / c₂) := not_le.mp hy
    have h1 : c₂ * ν₁ y < c₂ * (-(1 / c₂)) :=
      mul_lt_mul_of_pos_left hy' hc₂_pos
    have hy_neg : ν₁ y < 0 := lt_trans hy' (neg_lt_zero.mpr (by positivity))
    have h2 : ν₁ x * ν₁ y ≤ c₂ * ν₁ y := by nlinarith
    have h3 : c₂ * (-(1 / c₂)) = -1 := by field_simp [hc₂_pos.ne']
    linarith
  -- Step 3: Define essential supremum `M` and essential infimum `-m`.
  let U : Set ℝ := {c : ℝ | ∀ᵐ x ∂μ, ν₁ x ≤ c}
  let L : Set ℝ := {c : ℝ | ∀ᵐ x ∂μ, c ≤ ν₁ x}
  let M : ℝ := sInf U
  let m : ℝ := -(sSup L)
  have hU_nonempty : U.Nonempty := ⟨1 / c₁, hae_upper⟩
  have hU_bdd : ∀ c ∈ U, c₂ ≤ c := by
    intro c hc
    by_contra hlt
    have hsub : {x | c₂ ≤ ν₁ x} ⊆ {x | ¬ (ν₁ x ≤ c)} := fun x hx =>
      not_le.mpr (lt_of_lt_of_le (not_le.mp hlt) hx)
    exact hc₂_meas (measure_mono_null hsub hc)
  have hM_pos : 0 < M := lt_of_lt_of_le hc₂_pos (le_csInf hU_nonempty hU_bdd)
  have hL_nonempty : L.Nonempty := ⟨-(1 / c₂), hae_lower⟩
  have hL_bdd : ∀ c ∈ L, c ≤ -c₁ := by
    intro c hc
    by_contra hlt
    have hsub : {x | ν₁ x ≤ -c₁} ⊆ {x | ¬ (c ≤ ν₁ x)} := fun x hx =>
      not_le.mpr (lt_of_le_of_lt hx (not_le.mp hlt))
    exact hc₁_meas (measure_mono_null hsub hc)
  have hm_pos : 0 < m := by
    have : sSup L ≤ -c₁ := csSup_le hL_nonempty hL_bdd
    change 0 < -(sSup L)
    linarith
  -- `ν₁ ≤ M` a.e. and `-m ≤ ν₁` a.e.
  have hae_le_M : ∀ᵐ x ∂μ, ν₁ x ≤ M := by
    have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, ν₁ x ≤ M + 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : M < M + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right M (by positivity)
      obtain ⟨u, huU, hu_lt⟩ := exists_lt_of_csInf_lt hU_nonempty hlt
      filter_upwards [huU] with x hx
      linarith
    filter_upwards [ae_all_iff.mpr hall] with x hx
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hx n]
  have hae_ge_neg_m : ∀ᵐ x ∂μ, -m ≤ ν₁ x := by
    have hsup_eq : sSup L = -m := by simp [m]
    have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, -m - 1 / ((n : ℝ) + 1) ≤ ν₁ x := by
      intro n
      have hlt : -m - 1 / ((n : ℝ) + 1) < sSup L := by
        rw [hsup_eq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨l, hlL, hl_gt⟩ := exists_lt_of_lt_csSup hL_nonempty hlt
      filter_upwards [hlL] with x hx
      linarith
    filter_upwards [ae_all_iff.mpr hall] with x hx
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hx n]
  -- Essential neighborhoods of `M` and `-m` have positive measure.
  have hM_nbhd : ∀ ε : ℝ, 0 < ε → μ {x | M - ε < ν₁ x} ≠ 0 := by
    intro ε hε hzero
    have hmem : M - ε ∈ U := by
      show ∀ᵐ x ∂μ, ν₁ x ≤ M - ε
      rw [ae_iff]
      simpa [not_le] using hzero
    have hle : M ≤ M - ε := csInf_le ⟨c₂, hU_bdd⟩ hmem
    linarith
  have hm_nbhd : ∀ ε : ℝ, 0 < ε → μ {x | ν₁ x < -m + ε} ≠ 0 := by
    intro ε hε hzero
    have hmem : -m + ε ∈ L := by
      show ∀ᵐ x ∂μ, -m + ε ≤ ν₁ x
      rw [ae_iff]
      simpa [not_le] using hzero
    have hle : -m + ε ≤ sSup L := le_csSup ⟨-c₁, hL_bdd⟩ hmem
    have hsup_eq : sSup L = -m := by simp [m]
    linarith
  -- Step 4: `M * m ≤ 1`.
  have hMm_le : M * m ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let ε : ℝ := min (M / 2) (min (m / 2) ((M * m - 1) / (2 * (M + m))))
    have hε_pos : 0 < ε := by
      apply lt_min (half_pos hM_pos)
      apply lt_min (half_pos hm_pos)
      exact div_pos (by linarith) (by linarith)
    have hε_M : ε ≤ M / 2 := min_le_left _ _
    have hε_m : ε ≤ m / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_prod : ε ≤ (M * m - 1) / (2 * (M + m)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hprod_gt : 1 < (M - ε) * (m - ε) := by
      have h1 : ε * (M + m) ≤ (M * m - 1) / 2 := by
        have hpos_sum : 0 < 2 * (M + m) := by linarith
        have := (le_div_iff₀ hpos_sum).mp hε_prod
        linarith
      nlinarith [sq_nonneg ε]
    have hA : MeasurableSet {x | M - ε < ν₁ x} :=
      measurableSet_lt measurable_const hmeas
    have hB : MeasurableSet {x | ν₁ x < -m + ε} :=
      measurableSet_lt hmeas measurable_const
    refine hprod_contra _ _ hA hB (hM_nbhd ε hε_pos) (hm_nbhd ε hε_pos) ?_
    intro x hx y hy
    have hx' : M - ε < ν₁ x := hx
    have hy' : ν₁ y < -m + ε := hy
    have hMε_pos : 0 < M - ε := by linarith
    have hmε_pos : 0 < m - ε := by linarith
    have h1 : ν₁ x * ν₁ y < (M - ε) * (-(m - ε)) := by
      nlinarith
    linarith
  -- Step 5: Integrate `g x = (M - ν₁ x) * (ν₁ x + m) ≥ 0` to get `1 ≤ M * m`, hence `M * m = 1`
  -- and `g = 0` a.e.
  let g : Ω → ℝ := fun x => (M - ν₁ x) * (ν₁ x + m)
  have hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hae_le_M, hae_ge_neg_m] with x hxM hxm
    exact mul_nonneg (by linarith) (by linarith)
  have hg_eq : g = fun x => -(ν₁ x) ^ 2 + (M - m) * ν₁ x + M * m := by
    ext x; dsimp [g]; ring
  have hg_int : Integrable g μ := by
    rw [hg_eq]
    exact (hint_sq.neg.add (hint.const_mul (M - m))).add (integrable_const (M * m))
  have hg_integral : ∫ x, g x ∂μ = M * m - 1 := by
    have h_neg_int : Integrable (fun x => -(ν₁ x) ^ 2) μ := hint_sq.neg
    have h_mul_int : Integrable (fun x => (M - m) * ν₁ x) μ := hint.const_mul (M - m)
    simp only [hg_eq]
    rw [integral_add (show Integrable (fun x => -ν₁ x ^ 2 + (M - m) * ν₁ x) μ from h_neg_int.add h_mul_int)
        (integrable_const (M * m)),
      integral_add h_neg_int h_mul_int,
      integral_neg, integral_const_mul, integral_const, smul_eq_mul]
    simp [Measure.real, measure_univ, hvar, hmean]
    ring
  have hMm_ge : 1 ≤ M * m := by
    have h0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg_nonneg
    linarith
  have hMm_eq : M * m = 1 := le_antisymm hMm_le hMm_ge
  have hg_int_zero : ∫ x, g x ∂μ = 0 := by linarith
  have hg_ae_zero : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_int_zero
  refine ⟨M, m, hM_pos, hm_pos, hMm_eq, ?_⟩
  filter_upwards [hg_ae_zero] with x hx
  have hmul : (M - ν₁ x) * (ν₁ x + m) = 0 := hx
  rcases mul_eq_zero.mp hmul with h1 | h2
  · left; linarith
  · right; linarith

/-! ## 3. Theorem 2 — Lemma 5.1 (Monotonicity Comparison) -/

/-- **Lemma 5.1, Pointwise Form (`paper/manuscript.md`, Section 5):**
For every `i : ℕ` and `t > 0`, `λ_i^(2t) * W(t) ≤ c_i`. -/
theorem pow_mul_W_le_c (S : SpectralData) (aw : AdmissibleWeight S) (i : ℕ)
    {t : ℝ} (_ht : 0 < t) :
    (S.lam i) ^ (2 * t) * aw.W t ≤ aw.c i := by
  have h1 : (S.lam i) ^ (2 * t) * aw.W t = ∫ s in Ioc 0 t, (S.lam i) ^ (2 * t) * aw.w s := by
    unfold AdmissibleWeight.W
    rw [integral_const_mul]
  have h2 : (∫ s in Ioc 0 t, (S.lam i) ^ (2 * t) * aw.w s) ≤
      ∫ s in Ioc 0 t, (S.lam i) ^ (2 * s) * aw.w s := by
    refine setIntegral_mono_on ((aw.integrableOn_w_Ioc t).const_mul _)
      ((aw.integrableOn_pow_mul_w i).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
    intro s hs
    exact mul_le_mul_of_nonneg_right
      (S.rpow_antitone_right i (by linarith [hs.1]) (by linarith [hs.2]))
      (aw.w_nonneg hs.1)
  have h3 : (∫ s in Ioc 0 t, (S.lam i) ^ (2 * s) * aw.w s) ≤
      ∫ s in Ioi 0, (S.lam i) ^ (2 * s) * aw.w s := by
    refine setIntegral_mono_set (aw.integrableOn_pow_mul_w i) ?_
      (Eventually.of_forall (fun _ hs => Ioc_subset_Ioi_self hs))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (S.rpow_nonneg i _) (aw.w_nonneg hs)
  unfold AdmissibleWeight.c
  linarith

/-- **Lemma 5.1, Ratio Form (`paper/manuscript.md`, Section 5):**
For every `i : ℕ` and `t > 0`, `λ_i^(2t) ≤ c_i / W(t)`. -/
theorem pow_le_c_div_W (S : SpectralData) (aw : AdmissibleWeight S) (i : ℕ)
    {t : ℝ} (ht : 0 < t) :
    (S.lam i) ^ (2 * t) ≤ aw.c i / aw.W t :=
  (le_div_iff₀ (aw.W_pos ht)).mpr (pow_mul_W_le_c S aw i ht)

/-- **Lemma 5.1, `L^2` Comparison (`paper/manuscript.md`, Section 5):**
If `∑' i, c_i * (Δ i)^2` converges, then for every `t > 0`, `∑' i, λ_i^(2t) * (Δ i)^2` converges
and is bounded above by `(∑' i, c_i * (Δ i)^2) / W(t)`. -/
theorem l2_diff_le_dw_div_W (S : SpectralData) (aw : AdmissibleWeight S)
    (Δ : ℕ → ℝ) (hsum : Summable (fun i => aw.c i * (Δ i) ^ 2))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i => (S.lam i) ^ (2 * t) * (Δ i) ^ 2) ∧
    (∑' i, (S.lam i) ^ (2 * t) * (Δ i) ^ 2) ≤ (∑' i, aw.c i * (Δ i) ^ 2) / aw.W t := by
  have hle : ∀ i, (S.lam i) ^ (2 * t) * (Δ i) ^ 2 ≤ (aw.W t)⁻¹ * (aw.c i * (Δ i) ^ 2) := by
    intro i
    have h := mul_le_mul_of_nonneg_right (pow_le_c_div_W S aw i ht) (sq_nonneg (Δ i))
    calc (S.lam i) ^ (2 * t) * (Δ i) ^ 2
        ≤ (aw.c i / aw.W t) * (Δ i) ^ 2 := h
      _ = (aw.W t)⁻¹ * (aw.c i * (Δ i) ^ 2) := by ring
  have hsum_rhs : Summable (fun i => (aw.W t)⁻¹ * (aw.c i * (Δ i) ^ 2)) :=
    hsum.mul_left (aw.W t)⁻¹
  have hsum_lhs : Summable (fun i => (S.lam i) ^ (2 * t) * (Δ i) ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (S.rpow_nonneg i _) (sq_nonneg _)) hle hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' i, (S.lam i) ^ (2 * t) * (Δ i) ^ 2
      ≤ ∑' i, (aw.W t)⁻¹ * (aw.c i * (Δ i) ^ 2) :=
        Summable.tsum_le_tsum hle hsum_lhs hsum_rhs
    _ = (aw.W t)⁻¹ * ∑' i, aw.c i * (Δ i) ^ 2 := tsum_mul_left
    _ = (∑' i, aw.c i * (Δ i) ^ 2) / aw.W t := inv_mul_eq_div _ _

/-! ## 4. Theorem 3 — Proposition 6.7(1) (`(UD) ↔ ∃ w, (A_w)`) -/

private lemma D_func_nonneg (S : SpectralData) (normInf : ℕ → ℝ) (t : ℝ) :
    0 ≤ D_func S normInf t := by
  unfold D_func
  refine tsum_nonneg (fun i => ?_)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (S.rpow_nonneg i _) (sq_nonneg _)

private lemma continuousOn_D_func (S : SpectralData) (normInf : ℕ → ℝ)
    (hUD : CondUD S normInf) :
    ContinuousOn (D_func S normInf) (Ioi 0) := by
  intro t₀ ht₀
  have hr : 0 < t₀ / 2 := half_pos ht₀
  have hcont_sub : Continuous (Set.domRestrict (Ioi (t₀ / 2)) (D_func S normInf)) := by
    have hf : ∀ i : ℕ, Continuous
        (fun x : Ioi (t₀ / 2) => if i = 0 then (0 : ℝ) else (S.lam i) ^ (2 * (x : ℝ)) * (normInf i) ^ 2) := by
      intro i
      by_cases hi : i = 0
      · simpa [hi] using (continuous_const : Continuous (fun _ : Ioi (t₀ / 2) => (0 : ℝ)))
      · simp only [hi, ↓reduceIte]
        rcases eq_or_lt_of_le (S.lam_nonneg i) with h0 | hpos
        · refine Continuous.congr (f := fun _ => (0 : ℝ)) continuous_const ?_
          intro x
          have hx : t₀ / 2 < (x : ℝ) := mem_Ioi.mp x.2
          rw [← h0, Real.zero_rpow (ne_of_gt (by linarith)), zero_mul]
        · exact (continuous_const.rpow (continuous_const.mul continuous_subtype_val)
            (fun _ => Or.inl (ne_of_gt hpos))).mul continuous_const
    have hle : ∀ (i : ℕ) (x : Ioi (t₀ / 2)),
        ‖if i = 0 then (0 : ℝ) else (S.lam i) ^ (2 * (x : ℝ)) * (normInf i) ^ 2‖ ≤
          if i = 0 then (0 : ℝ) else (S.lam i) ^ (2 * (t₀ / 2)) * (normInf i) ^ 2 := by
      intro i x
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hx : t₀ / 2 < (x : ℝ) := mem_Ioi.mp x.2
        rw [Real.norm_of_nonneg (mul_nonneg (S.rpow_nonneg i _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (S.rpow_antitone_right i (by linarith) (by linarith))
          (sq_nonneg _)
    exact continuous_tsum hf (hUD (t₀ / 2) hr) hle
  have hcont_on : ContinuousOn (D_func S normInf) (Ioi (t₀ / 2)) :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  exact (hcont_on.continuousAt (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith [mem_Ioi.mp ht₀])))).continuousWithinAt

private lemma integrableOn_exp_neg_Ioi_zero :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => -Real.exp (-t)) (Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).neg.continuousOn
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-x) * -1)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg
    exact h1.congr_deriv (by ring)
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-x) := fun x _ => le_of_lt (Real.exp_pos _)
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  exact integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt (by simp)) hderiv hpos hlim

private lemma trace_two_mul_le_one_add_D_func (S : SpectralData) (normInf : ℕ → ℝ)
    (hnorm : ∀ i, 1 ≤ i → 1 ≤ normInf i) (hUD : CondUD S normInf) {t : ℝ} (ht : 0 < t) :
    S.trace (2 * t) ≤ 1 + D_func S normInf t := by
  let g : ℕ → ℝ := fun i =>
    (if i = 0 then (1 : ℝ) else 0) +
      (if i = 0 then (0 : ℝ) else (S.lam i) ^ (2 * t) * (normInf i) ^ 2)
  have hite_sum : HasSum (fun i : ℕ => if i = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 (1 : ℝ)
  have hg_sum : Summable g := hite_sum.summable.add (hUD t ht)
  have hle : ∀ i : ℕ, (S.lam i) ^ (2 * t) ≤ g i := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [g, S.lam_zero]
    · simp only [g, hi, ↓reduceIte, zero_add]
      have h1 : 1 ≤ normInf i := hnorm i (Nat.one_le_iff_ne_zero.mpr hi)
      have hsq : 1 ≤ (normInf i) ^ 2 := by nlinarith
      nlinarith [S.rpow_nonneg i (2 * t)]
  have htsum_g : ∑' i, g i = 1 + D_func S normInf t := by
    unfold g D_func
    rw [hite_sum.summable.tsum_add (hUD t ht), hite_sum.tsum_eq]
  rw [← htsum_g]
  exact Summable.tsum_le_tsum hle (S.summable_pow (2 * t) (by linarith)) hg_sum

/-- **Proposition 6.7(1) (`paper/manuscript.md`, Section 6.4):**
Assuming `‖νᵢ‖_∞ ≥ 1` for all `i ≥ 1`, the uniform-diagonal condition `(UD)` holds if and only if
there exists an admissible weight `W` satisfying `(A_w)`. -/
theorem condUD_iff_exists_condA (S : SpectralData) (normInf : ℕ → ℝ)
    (hnorm : ∀ i, 1 ≤ i → 1 ≤ normInf i) :
    CondUD S normInf ↔ ∃ W : AdmissibleWeight S, CondA S W normInf := by
  constructor
  · intro hUD
    -- Construct the explicit weight `w(t) = exp(-t) / (1 + D(t))`.
    let wfun : ℝ → ℝ := fun t => Real.exp (-t) / (1 + D_func S normInf t)
    have hD_cont : ContinuousOn (D_func S normInf) (Ioi 0) :=
      continuousOn_D_func S normInf hUD
    have hw_cont : ContinuousOn wfun (Ioi 0) := by
      refine (Real.continuous_exp.comp continuous_neg).continuousOn.div
        (continuousOn_const.add hD_cont) ?_
      intro t _
      linarith [D_func_nonneg S normInf t]
    have hw_pos : ∀ t : ℝ, 0 < t → 0 < wfun t := fun t _ =>
      div_pos (Real.exp_pos _) (by linarith [D_func_nonneg S normInf t])
    have hw_int : IntegrableOn (fun t => S.trace (2 * t) * wfun t) (Ioi 0) := by
      have htrace_cont : ContinuousOn (fun t => S.trace (2 * t)) (Ioi 0) :=
        S.continuousOn_trace.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by simp only [mem_Ioi] at ht ⊢; linarith)
      refine integrableOn_exp_neg_Ioi_zero.mono'
        ((htrace_cont.mul hw_cont).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (S.trace_nonneg _) (le_of_lt (hw_pos t ht)))]
      have htr := trace_two_mul_le_one_add_D_func S normInf hnorm hUD ht
      have hden_pos : 0 < 1 + D_func S normInf t := by linarith [D_func_nonneg S normInf t]
      calc S.trace (2 * t) * wfun t
          = (S.trace (2 * t) / (1 + D_func S normInf t)) * Real.exp (-t) := by
              dsimp [wfun]; ring
        _ ≤ 1 * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr htr) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-t) := one_mul _
    let aw : AdmissibleWeight S :=
      { w := wfun
        continuousOn_w := hw_cont
        w_pos := hw_pos
        integrable_trace_mul_w := hw_int }
    refine ⟨aw, ?_⟩
    -- Prove `CondA S aw normInf` via Tonelli (`lintegral_tsum`).
    let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
    let f : ℕ → ℝ → ℝ := fun i t =>
      if i = 0 then 0 else (S.lam i) ^ (2 * t) * (normInf i) ^ 2 * aw.w t
    let g : ℕ → ℝ → ENNReal := fun i t => ENNReal.ofReal (f i t)
    have hf_meas : ∀ i, AEMeasurable (g i) μ₀ := by
      intro i
      apply ENNReal.measurable_ofReal.comp_aemeasurable
      by_cases hi : i = 0
      · simp [f, hi]
      · have hcont : ContinuousOn (f i) (Ioi 0) := by
          simp only [f, hi, ↓reduceIte]
          exact ((S.continuousOn_rpow_two_mul i).mul continuousOn_const).mul aw.continuousOn_w
        exact (hcont.aestronglyMeasurable measurableSet_Ioi).aemeasurable
    have htonelli : ∫⁻ t, ∑' i, g i t ∂μ₀ = ∑' i, ∫⁻ t, g i t ∂μ₀ :=
      lintegral_tsum hf_meas
    -- Bound the LHS by `∫⁻ t in Ioi 0, ofReal (exp (-t)) < ⊤`.
    have hlhs_le : ∫⁻ t, ∑' i, g i t ∂μ₀ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) ∂μ₀ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hf_nonneg : ∀ i, 0 ≤ f i t := by
        intro i; dsimp [f]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (S.rpow_nonneg i _) (sq_nonneg _)) (aw.w_nonneg ht)
      have hf_sum : Summable (fun i => f i t) := by
        have h := (hUD t ht).mul_right (aw.w t)
        refine h.congr (fun i => ?_)
        dsimp [f]; split_ifs <;> ring
      have htsum_eq : ∑' i, g i t = ENNReal.ofReal (D_func S normInf t * aw.w t) := by
        dsimp [g]
        rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum]
        congr 1
        unfold D_func
        rw [← tsum_mul_right]
        congr 1; ext i; dsimp [f]; split_ifs <;> ring
      rw [htsum_eq]
      apply ENNReal.ofReal_le_ofReal
      have hD_nn : 0 ≤ D_func S normInf t := D_func_nonneg S normInf t
      have hden_pos : 0 < 1 + D_func S normInf t := by linarith
      calc D_func S normInf t * aw.w t
          = (D_func S normInf t / (1 + D_func S normInf t)) * Real.exp (-t) := by
              change D_func S normInf t * (Real.exp (-t) / (1 + D_func S normInf t)) = _
              ring
        _ ≤ 1 * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr (by linarith))
                (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-t) := one_mul _
    have hexp_lt_top : ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) ∂μ₀ < ⊤ := by
      have h := integrableOn_exp_neg_Ioi_zero.2
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun t => le_of_lt (Real.exp_pos _)))] at h
      exact h
    have hsum_lt_top : ∑' i, ∫⁻ t, g i t ∂μ₀ < ⊤ := by
      rw [← htonelli]
      exact lt_of_le_of_lt hlhs_le hexp_lt_top
    -- Identify each term `∫⁻ t, g i t ∂μ₀` with `ENNReal.ofReal (if i = 0 then 0 else aw.c i * (normInf i)^2)`.
    let a : ℕ → ℝ := fun i => if i = 0 then 0 else aw.c i * (normInf i) ^ 2
    have ha_nonneg : ∀ i, 0 ≤ a i := by
      intro i; dsimp [a]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (aw.c_nonneg i) (sq_nonneg _)
    have hterm_eq : ∀ i, ∫⁻ t, g i t ∂μ₀ = ENNReal.ofReal (a i) := by
      intro i
      by_cases hi : i = 0
      · simp [g, f, a, hi]
      · simp only [g, f, a, hi, ↓reduceIte]
        have hf_int : Integrable (fun t => (S.lam i) ^ (2 * t) * (normInf i) ^ 2 * aw.w t) μ₀ := by
          have h := (aw.integrableOn_pow_mul_w i).mul_const ((normInf i) ^ 2)
          refine h.congr (Eventually.of_forall (fun t => ?_))
          ring
        have hf_nn : 0 ≤ᵐ[μ₀] fun t => (S.lam i) ^ (2 * t) * (normInf i) ^ 2 * aw.w t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (mul_nonneg (S.rpow_nonneg i _) (sq_nonneg _)) (aw.w_nonneg ht)
        rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
        congr 1
        have hre : (fun t => (S.lam i) ^ (2 * t) * (normInf i) ^ 2 * aw.w t) =
            fun t => ((S.lam i) ^ (2 * t) * aw.w t) * (normInf i) ^ 2 := by
          ext t; ring
        rw [hre, integral_mul_const]
        rfl
    have hofReal_ne_top : ∑' i, ENNReal.ofReal (a i) ≠ ⊤ := by
      have : ∑' i, ENNReal.ofReal (a i) = ∑' i, ∫⁻ t, g i t ∂μ₀ := by
        congr 1; ext i; exact (hterm_eq i).symm
      rw [this]
      exact ne_of_lt hsum_lt_top
    let b : ℕ → NNReal := fun i => ⟨a i, ha_nonneg i⟩
    have hb_ne_top : ∑' i, (b i : ENNReal) ≠ ⊤ := by
      convert hofReal_ne_top using 1
      congr 1; ext i
      exact (ENNReal.ofReal_eq_coe_nnreal (ha_nonneg i)).symm
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hb_ne_top)
  · rintro ⟨aw, hA⟩ t ht
    have hle : ∀ i : ℕ,
        (if i = 0 then (0 : ℝ) else (S.lam i) ^ (2 * t) * (normInf i) ^ 2) ≤
          (aw.W t)⁻¹ * (if i = 0 then (0 : ℝ) else aw.c i * (normInf i) ^ 2) := by
      intro i
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have h := mul_le_mul_of_nonneg_right (pow_le_c_div_W S aw i ht) (sq_nonneg (normInf i))
        calc (S.lam i) ^ (2 * t) * (normInf i) ^ 2
            ≤ (aw.c i / aw.W t) * (normInf i) ^ 2 := h
          _ = (aw.W t)⁻¹ * (aw.c i * (normInf i) ^ 2) := by ring
    exact Summable.of_nonneg_of_le
      (fun i => by split_ifs; exact le_rfl; exact mul_nonneg (S.rpow_nonneg i _) (sq_nonneg _))
      hle (hA.mul_left (aw.W t)⁻¹)

/-! ## 5. Axiom Verification

Uncomment or run via `lean` to verify that all main theorems depend only on the three standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```lean
#print axioms CompactMC.eq_zero_of_lam_one_eq_one
#print axioms CompactMC.two_atom_dichotomy
#print axioms CompactMC.pow_le_c_div_W
#print axioms CompactMC.l2_diff_le_dw_div_W
#print axioms CompactMC.condUD_iff_exists_condA
```
-/

end CompactMC
