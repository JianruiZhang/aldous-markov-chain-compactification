import CompactMC.Core

set_option autoImplicit false

open scoped Topology BigOperators NNReal ENNReal
open MeasureTheory Set Filter

namespace CompactMC

/-!
# The Strong-Feller Regime Under Condition `(A_w)`

This module formalizes Section 5 of `paper/manuscript.md`:

- **Section 5.1 (Proposition 5.2(c))**: `hilbertBox`, `tailEllipsoid`, `hilbertBox_subset_tailEllipsoid`,
  `isCompact_hilbertBox`, `isCompact_closure_image_Phi`
- **Section 5.2 (Proposition 5.3)**: `lipschitz_extension_L2`, `nonneg_and_mass_one_of_L2_limit`,
  `strongFeller_lipschitz`, `uniform_time_continuity_condA`
- **Section 5.3 (Theorem 5.5)**: `monomial_telescoping`, `pos_op_cauchy_schwarz`,
  `variance_identity_bound`, `feller_at_zero_iff_sq_eigenfunctions`
-/

/-! ## 1. Proposition 5.2(c) — Compactness of the Hilbert Box & Tail-Controlled Ellipsoid -/

/-- The tail-controlled ellipsoid `E_Σ ⊂ ℓ²(ℕ)` determined by a summable sequence `b ≥ 0`. -/
def tailEllipsoid (b : ℕ → ℝ) : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {z | ∀ k : ℕ, ∑' i : ℕ, (if k ≤ i then (z i) ^ 2 else 0) ≤ ∑' i : ℕ, (if k ≤ i then b i else 0)}

/-- The coordinatewise Hilbert box `{z ∈ ℓ²(ℕ) | ∀ i, |z i| ≤ √(b i)}`. -/
def hilbertBox (b : ℕ → ℝ) : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {z | ∀ i : ℕ, |z i| ≤ Real.sqrt (b i)}

private lemma lp2_summable_sq (z : lp (fun _ : ℕ => ℝ) 2) : Summable (fun i : ℕ => (z i) ^ 2) := by
  have h := (lp.memℓp z).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine h.congr (fun i => ?_)
  simp [Real.norm_eq_abs]

private lemma lp2_norm_sq (z : lp (fun _ : ℕ => ℝ) 2) : ‖z‖ ^ 2 = ∑' i : ℕ, (z i) ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hto]
  have htsum_eq : (∑' i : ℕ, ‖z i‖ ^ (2 : ℝ)) = ∑' i : ℕ, (z i) ^ 2 := by
    congr 1; ext i; simp [Real.norm_eq_abs]
  rw [htsum_eq, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg (fun i => sq_nonneg (z i)))]
  norm_num

private lemma continuous_eval_lp2 (i : ℕ) :
    Continuous (fun z : lp (fun _ : ℕ => ℝ) 2 => z i) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε, hε, fun w hw => ?_⟩
  rw [Real.dist_eq]
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (w - z) i
  have hsub : (w - z) i = w i - z i := rfl
  rw [hsub, Real.norm_eq_abs] at h
  rw [dist_eq_norm] at hw
  exact lt_of_le_of_lt h hw

lemma hilbertBox_subset_tailEllipsoid {b : ℕ → ℝ} (hb : Summable b) (hb0 : ∀ i, 0 ≤ b i) :
    hilbertBox b ⊆ tailEllipsoid b := by
  intro z hz k
  have hsum_z : Summable (fun i : ℕ => if k ≤ i then (z i) ^ 2 else 0) :=
    Summable.of_nonneg_of_le
      (fun i => by split_ifs; exact sq_nonneg _; exact le_rfl)
      (fun i => by split_ifs; exact le_rfl; exact sq_nonneg _)
      (lp2_summable_sq z)
  have hsum_b : Summable (fun i : ℕ => if k ≤ i then b i else 0) :=
    Summable.of_nonneg_of_le
      (fun i => by split_ifs; exact hb0 i; exact le_rfl)
      (fun i => by split_ifs; exact le_rfl; exact hb0 i)
      hb
  refine Summable.tsum_le_tsum (fun i => ?_) hsum_z hsum_b
  split_ifs
  · have h1 := hz i
    have hsq := mul_self_le_mul_self (abs_nonneg (z i)) h1
    rw [← sq, sq_abs, ← sq, Real.sq_sqrt (hb0 i)] at hsq
    exact hsq
  · exact le_rfl

/-- **Proposition 5.2(c), Hilbert Box Compactness (`paper/manuscript.md`, Section 5.1):**
If `b : ℕ → ℝ` is summable and non-negative, then `hilbertBox b ⊂ ℓ²(ℕ)` is compact. -/
theorem isCompact_hilbertBox {b : ℕ → ℝ} (hb : Summable b) (hb0 : ∀ i, 0 ≤ b i) :
    IsCompact (hilbertBox b) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  have hclosed : IsClosed (hilbertBox b) := by
    have heq : hilbertBox b = ⋂ i : ℕ, {z : lp (fun _ : ℕ => ℝ) 2 | |z i| ≤ Real.sqrt (b i)} := by
      ext z; simp [hilbertBox]
    rw [heq]
    exact isClosed_iInter (fun i =>
      isClosed_le (continuous_abs.comp (continuous_eval_lp2 i)) continuous_const)
  refine ⟨?_, hclosed.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  -- Step 1: Choose `N` so that the tail `∑' k, b (k + N) < (ε / 4)^2`.
  have htail_lim : Tendsto (fun N : ℕ => ∑' k : ℕ, b (k + N)) atTop (nhds 0) := by
    have heq : (fun N : ℕ => ∑' k : ℕ, b (k + N)) =
        fun N : ℕ => (∑' i : ℕ, b i) - ∑ i ∈ Finset.range N, b i := by
      ext N; linarith [hb.sum_add_tsum_nat_add N]
    rw [heq]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' i : ℕ, b i)).sub hb.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 4) ^ 2))).exists
  -- Step 2: Cover the compact finite box `Fin N → [-√(b i), √(b i)]` by `r`-balls.
  let BN : Set (Fin N → ℝ) :=
    Set.pi Set.univ (fun i : Fin N => Icc (-Real.sqrt (b i.val)) (Real.sqrt (b i.val)))
  have hBN_compact : IsCompact BN := isCompact_univ_pi (fun _ => isCompact_Icc)
  let r : ℝ := ε / (4 * ((N : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp hBN_compact.totallyBounded r hr_pos
  -- Step 3: Embed each `c ∈ F` into `lp (fun _ : ℕ => ℝ) 2` by zero-padding.
  let embed : (Fin N → ℝ) → lp (fun _ : ℕ => ℝ) 2 := fun c =>
    ⟨fun i => if h : i < N then c ⟨i, h⟩ else 0, by
      change Memℓp (fun i => if h : i < N then c ⟨i, h⟩ else 0) 2
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      refine summable_of_ne_finset_zero (s := Finset.range N) (fun i hi => ?_)
      have hge : ¬ (i < N) := by simp only [Finset.mem_range] at hi; exact hi
      simp [hge]⟩
  refine ⟨embed '' F, hF_fin.image embed, ?_⟩
  intro z hz
  let zN : Fin N → ℝ := fun i => z i.val
  have hzN_mem : zN ∈ BN := by
    intro i _
    have h := abs_le.mp (hz i.val)
    exact ⟨h.1, h.2⟩
  have hcov := hF_cov hzN_mem
  simp only [mem_iUnion, exists_prop] at hcov
  obtain ⟨c, hcF, hzc⟩ := hcov
  refine mem_iUnion₂.mpr ⟨embed c, ⟨c, hcF, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  -- Bound `‖z - embed c‖^2 = ∑' i, ((z - embed c) i)^2 < ε^2`.
  have hsq_lt : ‖z - embed c‖ ^ 2 < ε ^ 2 := by
    rw [lp2_norm_sq (z - embed c)]
    have hsum_diff := lp2_summable_sq (z - embed c)
    rw [← hsum_diff.sum_add_tsum_nat_add N]
    have hhead : ∑ i ∈ Finset.range N, ((z - embed c) i) ^ 2 ≤ (ε / 4) ^ 2 := by
      have hterm : ∀ i ∈ Finset.range N, ((z - embed c) i) ^ 2 ≤ r ^ 2 := by
        intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        have heq : (z - embed c) i = zN ⟨i, hiN⟩ - c ⟨i, hiN⟩ := by
          change z i - (if h : i < N then c ⟨i, h⟩ else 0) = _
          rw [dite_eq_left hiN]
        rw [heq]
        have hdist_i : |zN ⟨i, hiN⟩ - c ⟨i, hiN⟩| < r := by
          have h1 := dist_le_pi_dist zN c ⟨i, hiN⟩
          rw [Metric.mem_ball] at hzc
          rw [Real.dist_eq] at h1
          exact lt_of_le_of_lt h1 hzc
        have hsq := mul_self_le_mul_self (abs_nonneg _) (le_of_lt hdist_i)
        rwa [← sq, sq_abs, ← sq] at hsq
      calc ∑ i ∈ Finset.range N, ((z - embed c) i) ^ 2
          ≤ ∑ _i ∈ Finset.range N, r ^ 2 := Finset.sum_le_sum hterm
        _ = (N : ℝ) * r ^ 2 := by simp
        _ ≤ ((N : ℝ) + 1) ^ 2 * r ^ 2 := by
            have hN_le : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
            exact mul_le_mul_of_nonneg_right hN_le (sq_nonneg r)
        _ = (ε / 4) ^ 2 := by
            dsimp [r]; field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
    have htail : ∑' k : ℕ, ((z - embed c) (k + N)) ^ 2 ≤ ∑' k : ℕ, b (k + N) := by
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff N).mpr hsum_diff)
        ((summable_nat_add_iff N).mpr hb)
      have heq : (z - embed c) (k + N) = z (k + N) := by
        change z (k + N) - (if h : k + N < N then c ⟨k + N, h⟩ else 0) = _
        have hnot : ¬ (k + N < N) := by omega
        rw [dite_eq_right hnot, sub_zero]
      rw [heq]
      have hsq := mul_self_le_mul_self (abs_nonneg (z (k + N))) (hz (k + N))
      rwa [← sq, sq_abs, ← sq, Real.sq_sqrt (hb0 (k + N))] at hsq
    nlinarith
  nlinarith [norm_nonneg (z - embed c)]

/-- **Proposition 5.2(c), Compactness of the Closure of `Φ_w(Ω₀)` (`paper/manuscript.md`, Section 5.1):**
Any subset `S` contained in `hilbertBox b` has compact closure in `ℓ²(ℕ)`. -/
theorem isCompact_closure_image_Phi {b : ℕ → ℝ} (hb : Summable b) (hb0 : ∀ i, 0 ≤ b i)
    {S : Set (lp (fun _ : ℕ => ℝ) 2)} (hS : S ⊆ hilbertBox b) :
    IsCompact (closure S) := by
  have hcomp := isCompact_hilbertBox hb hb0
  exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hS hcomp.isClosed)

/-! ## 2. Proposition 5.3 — `L²` Lipschitz Extension & Quantitative Strong Feller -/

/-- **Proposition 5.3, Lipschitz Extension (`paper/manuscript.md`, Section 5.2):**
Every `C`-Lipschitz map `g : D → L2` from a dense subset `D ⊆ K` into a complete metric space
`L2` extends uniquely to a `C`-Lipschitz map `gExt : K → L2`. -/
theorem lipschitz_extension_L2 {K L2 : Type*} [MetricSpace K] [MetricSpace L2] [CompleteSpace L2]
    {D : Set K} (hD : Dense D) {C : ℝ≥0} {g : D → L2} (hg : LipschitzWith C g) :
    ∃! gExt : K → L2, (∀ x : D, gExt x.val = g x) ∧ LipschitzWith C gExt := by
  -- For each `z : K`, pick a sequence `dSeq z : ℕ → D` converging to `z`.
  have hex_d : ∀ (z : K) (n : ℕ), ∃ x : D, dist x.val z < 1 / ((n : ℝ) + 1) := by
    intro z n
    have hcl := Metric.mem_closure_iff.mp (hD z) (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨y, hy, hdist⟩ := hcl
    exact ⟨⟨y, hy⟩, by rwa [dist_comm]⟩
  let dSeq : K → ℕ → D := fun z n => Classical.choose (hex_d z n)
  have hdSeq_lim : ∀ z : K, Tendsto (fun n : ℕ => (dSeq z n).val) atTop (nhds z) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := Classical.choose_spec (hex_d z n)
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith
  have hCauchy : ∀ z : K, CauchySeq (fun n : ℕ => g (dSeq z n)) := fun z =>
    hg.uniformContinuous.comp_cauchySeq
      (Metric.cauchySeq_iff.mpr (fun ε hε => Metric.cauchySeq_iff.mp (hdSeq_lim z).cauchySeq ε hε))
  let gExt : K → L2 := fun z =>
    let : Nonempty L2 := ⟨g (dSeq z 0)⟩
    limUnder atTop (fun n : ℕ => g (dSeq z n))
  have hgExt_lim : ∀ z : K, Tendsto (fun n : ℕ => g (dSeq z n)) atTop (nhds (gExt z)) := by
    intro z
    let : Nonempty L2 := ⟨g (dSeq z 0)⟩
    exact (hCauchy z).tendsto_limUnder
  have hgExt_eq : ∀ x : D, gExt x.val = g x := by
    intro x
    have hlim : Tendsto (fun n : ℕ => g (dSeq x.val n)) atTop (nhds (g x)) := by
      have hd_sub : Tendsto (fun n : ℕ => dSeq x.val n) atTop (nhds x) :=
        tendsto_subtype_rng.mpr (hdSeq_lim x.val)
      exact (hg.continuous.tendsto x).comp hd_sub
    exact tendsto_nhds_unique (hgExt_lim x.val) hlim
  have hgExt_lip : LipschitzWith C gExt := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    have hL : Tendsto (fun n : ℕ => dist (g (dSeq z₁ n)) (g (dSeq z₂ n))) atTop
        (nhds (dist (gExt z₁) (gExt z₂))) :=
      (hgExt_lim z₁).dist (hgExt_lim z₂)
    have hR : Tendsto (fun n : ℕ => (C : ℝ) * dist (dSeq z₁ n).val (dSeq z₂ n).val) atTop
        (nhds ((C : ℝ) * dist z₁ z₂)) :=
      ((hdSeq_lim z₁).dist (hdSeq_lim z₂)).const_mul (C : ℝ)
    exact le_of_tendsto_of_tendsto' hL hR (fun n => hg.dist_le_mul (dSeq z₁ n) (dSeq z₂ n))
  refine ⟨gExt, ⟨hgExt_eq, hgExt_lip⟩, ?_⟩
  rintro h ⟨hh_eq, hh_lip⟩
  funext z
  have hh_lim : Tendsto (fun n : ℕ => h (dSeq z n).val) atTop (nhds (h z)) :=
    (hh_lip.continuous.tendsto z).comp (hdSeq_lim z)
  have heq_seq : (fun n : ℕ => h (dSeq z n).val) = fun n : ℕ => g (dSeq z n) :=
    funext (fun n => hh_eq (dSeq z n))
  rw [heq_seq] at hh_lim
  exact tendsto_nhds_unique hh_lim (hgExt_lim z)

private lemma integral_sq_eq_norm_Lp2_sq
    {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} (f : Lp ℝ 2 π) :
    ∫ x, (f x) ^ 2 ∂π = ‖f‖ ^ 2 := by
  have hmem : MemLp f 2 π := Lp.memLp f
  have hint_sq : Integrable (fun x => (f x) ^ 2) π := hmem.integrable_sq
  have hnorm : ‖f‖ = (eLpNorm f 2 π).toReal := Lp.norm_def f
  rw [hnorm]
  unfold eLpNorm eLpNorm'
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, ENNReal.ofNat_ne_top, hmem.aestronglyMeasurable]
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hto, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂π = ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂π := by
    refine lintegral_congr (fun x => ?_)
    simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun x => sq_nonneg (f x)))
    hint_sq.aestronglyMeasurable

private lemma integral_abs_le_norm_Lp2
    {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π] (f : Lp ℝ 2 π) :
    ∫ x, |f x| ∂π ≤ ‖f‖ := by
  have hmem : MemLp f 2 π := Lp.memLp f
  have hint_sq : Integrable (fun x => (f x) ^ 2) π := hmem.integrable_sq
  have hint_abs : Integrable (fun x => |f x|) π := (hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  let c : ℝ := ∫ x, |f x| ∂π
  have hnonneg : 0 ≤ ∫ x, (|f x| - c) ^ 2 ∂π :=
    integral_nonneg (fun x => sq_nonneg _)
  have hexp : (fun x => (|f x| - c) ^ 2) = fun x => (f x) ^ 2 - 2 * c * |f x| + c ^ 2 := by
    ext x; rw [sub_sq, sq_abs]; ring
  rw [hexp, integral_add (show Integrable (fun x => (f x) ^ 2 - 2 * c * |f x|) π from
      hint_sq.sub (hint_abs.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub hint_sq (hint_abs.const_mul (2 * c)), integral_const_mul, integral_const,
    smul_eq_mul, integral_sq_eq_norm_Lp2_sq f] at hnonneg
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hnonneg
  have hc_nn : 0 ≤ c := integral_nonneg (fun x => abs_nonneg (f x))
  have hsq : c ^ 2 ≤ ‖f‖ ^ 2 := by dsimp [c] at hnonneg ⊢; linarith
  nlinarith [norm_nonneg f]

/-- **Proposition 5.3, Preservation of Non-Negativity and Unit Mass (`paper/manuscript.md`, Section 5.2):**
An `L²(π)`-limit of a.e.-nonnegative unit-integral functions on a probability space is
a.e.-nonnegative and has integral `1`. -/
theorem nonneg_and_mass_one_of_L2_limit
    {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    (g : ℕ → Lp ℝ 2 π) (gLim : Lp ℝ 2 π)
    (htend : Tendsto g atTop (nhds gLim))
    (hnn : ∀ n : ℕ, 0 ≤ᵐ[π] g n)
    (hmass : ∀ n : ℕ, ∫ x, g n x ∂π = 1) :
    (0 ≤ᵐ[π] gLim) ∧ ∫ x, gLim x ∂π = 1 := by
  have hint_L1 : ∀ f : Lp ℝ 2 π, Integrable f π := fun f =>
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hnorm_lim : Tendsto (fun n : ℕ => ‖g n - gLim‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htend
  constructor
  · -- Show `∫ max (-gLim x) 0 = 0`, hence `max (-gLim x) 0 = 0` a.e.
    let negPart : Ω → ℝ := fun x => max (-gLim x) 0
    have hneg_int : Integrable negPart π := ((hint_L1 gLim).neg).sup (integrable_const 0)
    have hneg_nn : 0 ≤ᵐ[π] negPart := Eventually.of_forall (fun _ => le_max_right _ _)
    have hbound : ∀ n : ℕ, ∫ x, negPart x ∂π ≤ ‖g n - gLim‖ := by
      intro n
      have hsub_ae : ∀ᵐ x ∂π, (g n - gLim) x = g n x - gLim x := Lp.coeFn_sub (g n) gLim
      have hle_ae : ∀ᵐ x ∂π, negPart x ≤ |(g n - gLim) x| := by
        filter_upwards [hnn n, hsub_ae] with x hgx hsub
        rw [hsub]
        dsimp [negPart]
        refine max_le ?_ (abs_nonneg _)
        have hgx' : 0 ≤ g n x := hgx
        have h1 : -gLim x ≤ g n x - gLim x := by linarith
        exact le_trans h1 (le_abs_self _)
      have hint_diff : Integrable (fun x => |(g n - gLim) x|) π := (hint_L1 (g n - gLim)).norm
      exact le_trans (integral_mono_ae hneg_int hint_diff hle_ae) (integral_abs_le_norm_Lp2 (g n - gLim))
    have hint_le0 : ∫ x, negPart x ∂π ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_lim hbound
    have hint_ge0 : 0 ≤ ∫ x, negPart x ∂π := integral_nonneg (fun _ => le_max_right _ _)
    have hae0 : negPart =ᵐ[π] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hneg_nn hneg_int).mp (le_antisymm hint_le0 hint_ge0)
    filter_upwards [hae0] with x hx
    have hmax : max (-gLim x) 0 = 0 := hx
    have hle : -gLim x ≤ 0 := le_trans (le_max_left _ _) (le_of_eq hmax)
    linarith
  · -- Show `|1 - ∫ gLim| ≤ ‖g n - gLim‖ → 0`.
    have hbound : ∀ n : ℕ, |1 - ∫ x, gLim x ∂π| ≤ ‖g n - gLim‖ := by
      intro n
      rw [← hmass n, ← integral_sub (hint_L1 (g n)) (hint_L1 gLim)]
      have hsub_ae : (fun x => g n x - gLim x) =ᵐ[π] (fun x => (g n - gLim) x) :=
        (Lp.coeFn_sub (g n) gLim).symm
      rw [integral_congr_ae hsub_ae]
      calc |∫ x, (g n - gLim) x ∂π|
          = ‖∫ x, (g n - gLim) x ∂π‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖(g n - gLim) x‖ ∂π := norm_integral_le_integral_norm _
        _ = ∫ x, |(g n - gLim) x| ∂π := by simp [Real.norm_eq_abs]
        _ ≤ ‖g n - gLim‖ := integral_abs_le_norm_Lp2 (g n - gLim)
    have hle0 : |1 - ∫ x, gLim x ∂π| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_lim hbound
    have habs0 : |1 - ∫ x, gLim x ∂π| = 0 := le_antisymm hle0 (abs_nonneg _)
    linarith [abs_eq_zero.mp habs0]

/-- **Proposition 5.3, Quantitative Strong Feller Lipschitz Bound (`paper/manuscript.md`, Section 5.2):**
If `gExt : K → Lp ℝ 2 π` satisfies `dist (gExt z) (gExt z') ≤ W(t)^(-1/2) * dist z z'`, then for
every bounded measurable `f : Ω → ℝ` with `|f| ≤ M`,
`|∫ y, f y * gExt z y ∂π - ∫ y, f y * gExt z' y ∂π| ≤ M * W(t)^(-1/2) * dist z z'`. -/
theorem strongFeller_lipschitz
    {Ω K : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    [MetricSpace K]
    (S : SpectralData) (aw : AdmissibleWeight S) {t : ℝ} (_ht : 0 < t)
    (gExt : K → Lp ℝ 2 π)
    (hlip : ∀ z z' : K, dist (gExt z) (gExt z') ≤ (aw.W t) ^ (-(1 / 2 : ℝ)) * dist z z')
    (f : Ω → ℝ) (hf_meas : AEStronglyMeasurable f π) {M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ y : Ω, |f y| ≤ M) (z z' : K) :
    |∫ y, f y * gExt z y ∂π - ∫ y, f y * gExt z' y ∂π| ≤
      M * (aw.W t) ^ (-(1 / 2 : ℝ)) * dist z z' := by
  have hint_prod : ∀ w : K, Integrable (fun y => f y * gExt w y) π := by
    intro w
    have hL1 : Integrable (gExt w) π := (Lp.memLp (gExt w)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine (hL1.norm.const_mul M).mono' (hf_meas.mul (Lp.aestronglyMeasurable (gExt w))) ?_
    refine Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf_bdd y) (abs_nonneg _)
  rw [← integral_sub (hint_prod z) (hint_prod z')]
  have hcongr : (fun y => f y * gExt z y - f y * gExt z' y) =ᵐ[π]
      fun y => f y * (gExt z - gExt z') y := by
    filter_upwards [Lp.coeFn_sub (gExt z) (gExt z')] with y hy
    rw [hy, Pi.sub_apply]; ring
  rw [integral_congr_ae hcongr]
  have hint_diff : Integrable (fun y => |(gExt z - gExt z') y|) π :=
    ((Lp.memLp (gExt z - gExt z')).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  calc |∫ y, f y * (gExt z - gExt z') y ∂π|
      = ‖∫ y, f y * (gExt z - gExt z') y ∂π‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖f y * (gExt z - gExt z') y‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ y, M * |(gExt z - gExt z') y| ∂π := by
          refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
            (hint_diff.const_mul M) (Eventually.of_forall (fun y => ?_))
          dsimp only
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_bdd y) (abs_nonneg _)
    _ = M * ∫ y, |(gExt z - gExt z') y| ∂π := integral_const_mul M _
    _ ≤ M * ‖gExt z - gExt z'‖ := mul_le_mul_of_nonneg_left (integral_abs_le_norm_Lp2 _) hM
    _ = M * dist (gExt z) (gExt z') := by rw [dist_eq_norm]
    _ ≤ M * ((aw.W t) ^ (-(1 / 2 : ℝ)) * dist z z') := mul_le_mul_of_nonneg_left (hlip z z') hM
    _ = M * (aw.W t) ^ (-(1 / 2 : ℝ)) * dist z z' := by ring

/-- **Proposition 5.3, Uniform Time-Continuity Under `(A_w)` (`paper/manuscript.md`, Section 5.2):**
Under `CondA S aw normInf`, for every `s > 0`,
`∑_{i ≥ 1} (λ_i^t - λ_i^s)^2 ‖ν_i‖_∞^2 → 0` as `t → s`. -/
theorem uniform_time_continuity_condA (S : SpectralData) (aw : AdmissibleWeight S)
    (normInf : ℕ → ℝ) (hA : CondA S aw normInf) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ =>
      ∑' i : ℕ, if i = 0 then (0 : ℝ) else ((S.lam i) ^ t - (S.lam i) ^ s) ^ 2 * (normInf i) ^ 2)
      (nhds s) (nhds 0) := by
  have hr : 0 < s / 2 := half_pos hs
  let bound : ℕ → ℝ := fun i =>
    (aw.W (s / 2))⁻¹ * (if i = 0 then (0 : ℝ) else aw.c i * (normInf i) ^ 2)
  have hbound_sum : Summable bound := hA.mul_left (aw.W (s / 2))⁻¹
  have h0 : (0 : ℝ) = ∑' (_ : ℕ), (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun i => ?_) ?_
  · by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hcont_rpow : ContinuousAt (fun t : ℝ => (S.lam i) ^ t) s := by
        rcases eq_or_lt_of_le (S.lam_nonneg i) with h0 | hpos
        · have hev : (fun t : ℝ => (S.lam i) ^ t) =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
            filter_upwards [Ioi_mem_nhds hs] with t ht
            rw [← h0, Real.zero_rpow (ne_of_gt ht)]
          exact ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const hev.symm
        · exact (continuous_const.rpow continuous_id (fun _ => Or.inl hpos.ne')).continuousAt
      have hlim := ((hcont_rpow.sub (continuousAt_const (y := (S.lam i) ^ s))).pow 2).mul
        (continuousAt_const (y := (normInf i) ^ 2))
      have hlim' : Tendsto (fun t : ℝ => ((S.lam i) ^ t - (S.lam i) ^ s) ^ 2 * (normInf i) ^ 2)
          (nhds s) (nhds 0) := by
        convert hlim.tendsto using 1
        simp [sub_self]
      exact hlim'
  · filter_upwards [Ioi_mem_nhds (half_lt_self hs)] with t ht
    intro i
    by_cases hi : i = 0
    · simp [bound, hi]
    · simp only [bound, hi, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have ht_le : (S.lam i) ^ t ≤ (S.lam i) ^ (s / 2) :=
        S.rpow_antitone_right i hr (le_of_lt ht)
      have hs_le : (S.lam i) ^ s ≤ (S.lam i) ^ (s / 2) :=
        S.rpow_antitone_right i hr (by linarith)
      have hdiff_sq : ((S.lam i) ^ t - (S.lam i) ^ s) ^ 2 ≤ (S.lam i) ^ (2 * (s / 2)) := by
        have habs : |(S.lam i) ^ t - (S.lam i) ^ s| ≤ (S.lam i) ^ (s / 2) :=
          abs_le.mpr ⟨by linarith [S.rpow_nonneg i t], by linarith [S.rpow_nonneg i s]⟩
        have hsq := mul_self_le_mul_self (abs_nonneg _) habs
        rw [← sq, sq_abs, ← sq] at hsq
        nth_rw 2 [← Real.rpow_natCast] at hsq
        rw [← Real.rpow_mul (S.lam_nonneg i)] at hsq
        simpa [mul_comm (2 : ℝ) (s / 2)] using hsq
      have hpow_le := pow_le_c_div_W S aw i hr
      calc ((S.lam i) ^ t - (S.lam i) ^ s) ^ 2 * (normInf i) ^ 2
          ≤ (S.lam i) ^ (2 * (s / 2)) * (normInf i) ^ 2 :=
              mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _)
        _ ≤ (aw.c i / aw.W (s / 2)) * (normInf i) ^ 2 :=
              mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
        _ = (aw.W (s / 2))⁻¹ * (aw.c i * (normInf i) ^ 2) := by ring

/-! ## 3. Theorem 5.5 — Exact Feller-at-`0` Criterion Under Condition `(A_w)` -/

/-- **Theorem 5.5, Monomial Telescoping Identity (`paper/manuscript.md`, Section 5.3):**
For any `r : ℕ`, `f : Fin r → C(K, ℝ)`, and `y, z : K`,
`∏ j, f j y - ∏ j, f j z = ∑ j, (∏_{l < j} f l y) * (f j y - f j z) * (∏_{l > j} f l z)`. -/
theorem monomial_telescoping {K : Type*} [TopologicalSpace K] (r : ℕ)
    (f : Fin r → C(K, ℝ)) (y z : K) :
    (∏ j : Fin r, f j y) - (∏ j : Fin r, f j z) =
      ∑ j : Fin r,
        (∏ l ∈ Finset.univ.filter (fun l : Fin r => l < j), f l y) *
        (f j y - f j z) *
        (∏ l ∈ Finset.univ.filter (fun l : Fin r => j < l), f l z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ j : Fin r, f j.castSucc y) * f (Fin.last r) y -
        (∏ j : Fin r, f j.castSucc z) * f (Fin.last r) z =
        ((∏ j : Fin r, f j.castSucc y) - (∏ j : Fin r, f j.castSucc z)) * f (Fin.last r) z +
        (∏ j : Fin r, f j.castSucc y) * (f (Fin.last r) y - f (Fin.last r) z) := by ring
    rw [hsplit, ih (fun j => f j.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hlt : Finset.univ.filter (fun l : Fin (r + 1) => l < j.castSucc) =
          (Finset.univ.filter (fun l : Fin r => l < j)).map
            ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hl
          have hl_lt : l.val < r := lt_trans hl j.2
          exact ⟨⟨l.val, hl_lt⟩, hl, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ha
      have hgt : Finset.univ.filter (fun l : Fin (r + 1) => j.castSucc < l) =
          insert (Fin.last r) ((Finset.univ.filter (fun l : Fin r => j < l)).map
            ⟨Fin.castSucc, Fin.castSucc_injective r⟩) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hl
          by_cases hlast : l = Fin.last r
          · exact Or.inl hlast
          · right
            have hl_lt : l.val < r := by
              have hne : l.val ≠ r := fun h => hlast (Fin.ext h)
              omega
            exact ⟨⟨l.val, hl_lt⟩, hl, Fin.ext rfl⟩
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact j.2
          · exact ha
      have hnotmem : Fin.last r ∉ (Finset.univ.filter (fun l : Fin r => j < l)).map
          ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, not_exists, not_and]
        intro a _ h; exact absurd (congrArg Fin.val h) (ne_of_lt a.2)
      rw [hlt, Finset.prod_map, hgt, Finset.prod_insert hnotmem, Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk]
      ring
    · have hlt_last : Finset.univ.filter (fun l : Fin (r + 1) => l < Fin.last r) =
          Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hl; exact ⟨⟨l.val, hl⟩, Fin.ext rfl⟩
        · rintro ⟨a, rfl⟩; exact a.2
      have hgt_last : Finset.univ.filter (fun l : Fin (r + 1) => Fin.last r < l) = ∅ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact Fin.le_last l
      rw [hlt_last, Finset.prod_map, hgt_last, Finset.prod_empty, mul_one]
      rfl

/-- Cauchy–Schwarz inequality for a positive conservative linear operator `T` on `C(K, ℝ)`:
`(T g z)^2 ≤ T (g^2) z` for all `g : C(K, ℝ)` and `z : K`. -/
theorem pos_op_cauchy_schwarz {K : Type*} [MetricSpace K] [CompactSpace K]
    (T : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hpos : ∀ f : C(K, ℝ), (∀ y, 0 ≤ f y) → ∀ y, 0 ≤ T f y)
    (hcons : T 1 = 1) (g : C(K, ℝ)) (z : K) :
    (T g z) ^ 2 ≤ T (g ^ 2) z := by
  let c : ℝ := T g z
  have hsq_eq : (g - c • (1 : C(K, ℝ))) ^ 2 = g ^ 2 - (2 * c) • g + (c ^ 2) • (1 : C(K, ℝ)) := by
    ext y; simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]; ring
  have hnn : 0 ≤ T ((g - c • (1 : C(K, ℝ))) ^ 2) z :=
    hpos _ (fun y => sq_nonneg _) z
  rw [hsq_eq, map_add, map_sub, map_smul, map_smul, hcons, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, smul_eq_mul, mul_one] at hnn
  dsimp [c] at hnn ⊢
  nlinarith

/-- **Theorem 5.5, Variance Identity (`paper/manuscript.md`, Section 5.3):**
For a conservative operator `P t` with eigenfunction `νbar i` (`P t (νbar i) = λ_i^t • νbar i`),
`P t ((νbar i - const (νbar i z))^2) z = P t ((νbar i)^2) z - (νbar i z)^2 + 2 (1 - λ_i^t) (νbar i z)^2`. -/
theorem variance_identity_bound {K : Type*} [MetricSpace K] [CompactSpace K]
    (S : SpectralData) (P : ℝ → (C(K, ℝ) →L[ℝ] C(K, ℝ)))
    (hcons : ∀ t : ℝ, 0 < t → P t 1 = 1)
    (νbar : ℕ → C(K, ℝ))
    (heig : ∀ t : ℝ, 0 < t → ∀ i : ℕ, P t (νbar i) = (S.lam i) ^ t • νbar i)
    {t : ℝ} (ht : 0 < t) (i : ℕ) (z : K) :
    P t ((νbar i - ContinuousMap.const K (νbar i z)) ^ 2) z =
      P t ((νbar i) ^ 2) z - (νbar i z) ^ 2 + 2 * (1 - (S.lam i) ^ t) * (νbar i z) ^ 2 := by
  let c : ℝ := νbar i z
  have hsq_eq : (νbar i - ContinuousMap.const K c) ^ 2 =
      (νbar i) ^ 2 - (2 * c) • νbar i + (c ^ 2) • (1 : C(K, ℝ)) := by
    ext y; simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.const_apply,
      smul_eq_mul, mul_one]; ring
  rw [hsq_eq, map_add, map_sub, map_smul, map_smul, hcons t ht, heig t ht i,
    ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
  dsimp [c]; ring

/-- **Theorem 5.5 (`paper/manuscript.md`, Section 5.3):**
On a compact metric space `K` with a Markov contraction family `(P_t)_{t > 0}` and
point-separating continuous eigenfunctions `νbar : ℕ → C(K, ℝ)` (`λ_i > 0`),
strong continuity at `t = 0+` on all of `C(K, ℝ)` holds if and only if
`‖P_t ((νbar i)^2) - (νbar i)^2‖ → 0` as `t → 0+` for every `i : ℕ`. -/
theorem feller_at_zero_iff_sq_eigenfunctions {K : Type*} [MetricSpace K] [CompactSpace K]
    (S : SpectralData) (hlam_pos : ∀ i : ℕ, 0 < S.lam i)
    (P : ℝ → (C(K, ℝ) →L[ℝ] C(K, ℝ)))
    (hcontr : ∀ t : ℝ, 0 < t → ‖P t‖ ≤ 1)
    (hcons : ∀ t : ℝ, 0 < t → P t 1 = 1)
    (hpos : ∀ t : ℝ, 0 < t → ∀ f : C(K, ℝ), (∀ y, 0 ≤ f y) → ∀ y, 0 ≤ P t f y)
    (νbar : ℕ → C(K, ℝ))
    (hsep : ∀ z₁ z₂ : K, (∀ i : ℕ, νbar i z₁ = νbar i z₂) → z₁ = z₂)
    (heig : ∀ t : ℝ, 0 < t → ∀ i : ℕ, P t (νbar i) = (S.lam i) ^ t • νbar i) :
    (∀ f : C(K, ℝ), Tendsto (fun t : ℝ => ‖P t f - f‖) (nhdsWithin 0 (Ioi 0)) (nhds 0)) ↔
    (∀ i : ℕ, Tendsto (fun t : ℝ => ‖P t ((νbar i) ^ 2) - (νbar i) ^ 2‖)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  constructor
  · intro hAll i
    exact hAll ((νbar i) ^ 2)
  · intro hSq
    -- Helper: monotonicity of `P t` for `t > 0`.
    have hmono : ∀ {t : ℝ}, 0 < t → ∀ {f g : C(K, ℝ)}, (∀ y, f y ≤ g y) → ∀ y, P t f y ≤ P t g y := by
      intro t ht f g hfg y
      have h := hpos t ht (g - f) (fun w => sub_nonneg.mpr (hfg w)) y
      rw [map_sub, ContinuousMap.sub_apply] at h; linarith
    -- Define the uniform-vanishing-variance property on `C(K, ℝ)`.
    let HasVanishingVar : C(K, ℝ) → Prop := fun f =>
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
        ∀ z : K, P t ((f - ContinuousMap.const K (f z)) ^ 2) z ≤ ε
    -- Step 1: `HasVanishingVar` holds on every generator `νbar i`.
    have hgen_var : ∀ i : ℕ, HasVanishingVar (νbar i) := by
      intro i ε hε
      have hlam_lim : Tendsto (fun t : ℝ => 2 * |1 - (S.lam i) ^ t| * ‖νbar i‖ ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => (S.lam i) ^ t) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
          have hcont : Continuous (fun t : ℝ => (S.lam i) ^ t) :=
            continuous_const.rpow continuous_id (fun _ => Or.inl (hlam_pos i).ne')
          simpa [Real.rpow_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ => |1 - (S.lam i) ^ t|) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ)).sub h1).abs
        simpa using (h2.const_mul 2).mul_const (‖νbar i‖ ^ 2)
      have hsum_lim := (hSq i).add hlam_lim
      rw [add_zero] at hsum_lim
      filter_upwards [self_mem_nhdsWithin, hsum_lim.eventually (gt_mem_nhds hε)] with t ht hlt z
      rw [variance_identity_bound S P hcons νbar heig ht i z]
      have h1 : P t ((νbar i) ^ 2) z - (νbar i z) ^ 2 ≤ ‖P t ((νbar i) ^ 2) - (νbar i) ^ 2‖ := by
        have h := ContinuousMap.norm_coe_le_norm (P t ((νbar i) ^ 2) - (νbar i) ^ 2) z
        rw [ContinuousMap.sub_apply, ContinuousMap.pow_apply, Real.norm_eq_abs] at h
        exact le_trans (le_abs_self _) h
      have h2 : (νbar i z) ^ 2 ≤ ‖νbar i‖ ^ 2 := by
        have h := ContinuousMap.norm_coe_le_norm (νbar i) z
        rw [Real.norm_eq_abs] at h
        have hsq := mul_self_le_mul_self (abs_nonneg _) h
        rwa [← sq, sq_abs, ← sq] at hsq
      have h3 : 2 * (1 - (S.lam i) ^ t) * (νbar i z) ^ 2 ≤ 2 * |1 - (S.lam i) ^ t| * ‖νbar i‖ ^ 2 := by
        have ha : 1 - (S.lam i) ^ t ≤ |1 - (S.lam i) ^ t| := le_abs_self _
        calc 2 * (1 - (S.lam i) ^ t) * (νbar i z) ^ 2
            ≤ 2 * |1 - (S.lam i) ^ t| * (νbar i z) ^ 2 := by nlinarith [sq_nonneg (νbar i z)]
          _ ≤ 2 * |1 - (S.lam i) ^ t| * ‖νbar i‖ ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (abs_nonneg _))
      linarith
    -- Step 2: `HasVanishingVar` holds on the unital subalgebra `A := Algebra.adjoin ℝ (Set.range νbar)`.
    let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ (Set.range νbar)
    have hA_var : ∀ f ∈ A, HasVanishingVar f := by
      intro f hf
      refine Algebra.adjoin_induction (p := fun g _ => HasVanishingVar g) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨i, rfl⟩; exact hgen_var i
      · intro c ε hε
        filter_upwards [self_mem_nhdsWithin] with t ht z
        have hzero : (algebraMap ℝ C(K, ℝ) c - ContinuousMap.const K ((algebraMap ℝ C(K, ℝ) c) z)) ^ 2 = 0 := by
          ext y; simp
        rw [hzero, map_zero, ContinuousMap.zero_apply]
        exact le_of_lt hε
      · intro f₁ f₂ _ _ ih1 ih2 ε hε
        filter_upwards [self_mem_nhdsWithin, ih1 (ε / 4) (by linarith), ih2 (ε / 4) (by linarith)]
          with t ht h1 h2 z
        have hpt : ∀ y : K,
            ((f₁ + f₂ - ContinuousMap.const K ((f₁ + f₂) z)) ^ 2) y ≤
              ((2 : ℝ) • (f₁ - ContinuousMap.const K (f₁ z)) ^ 2 +
                (2 : ℝ) • (f₂ - ContinuousMap.const K (f₂ z)) ^ 2) y := by
          intro y
          simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
            ContinuousMap.const_apply, ContinuousMap.smul_apply, smul_eq_mul]
          nlinarith [sq_nonneg ((f₁ y - f₁ z) - (f₂ y - f₂ z))]
        have hle := hmono ht hpt z
        simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          smul_eq_mul] at hle
        change ((P t) ((f₁ + f₂ - ContinuousMap.const K ((f₁ + f₂) z)) ^ 2)) z ≤ _ at hle
        linarith [h1 z, h2 z]
      · intro f₁ f₂ _ _ ih1 ih2 ε hε
        let M1 : ℝ := ‖f₁‖ ^ 2 + 1
        let M2 : ℝ := ‖f₂‖ ^ 2 + 1
        have hM1_pos : 0 < M1 := by positivity
        have hM2_pos : 0 < M2 := by positivity
        filter_upwards [self_mem_nhdsWithin, ih1 (ε / (4 * M2)) (by positivity),
          ih2 (ε / (4 * M1)) (by positivity)] with t ht h1 h2 z
        have hpt : ∀ y : K,
            ((f₁ * f₂ - ContinuousMap.const K ((f₁ * f₂) z)) ^ 2) y ≤
              ((2 * M2) • (f₁ - ContinuousMap.const K (f₁ z)) ^ 2 +
                (2 * M1) • (f₂ - ContinuousMap.const K (f₂ z)) ^ 2) y := by
          intro y
          simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
            ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
            smul_eq_mul]
          have hf1_sq : (f₁ z) ^ 2 ≤ M1 := by
            have h := ContinuousMap.norm_coe_le_norm f₁ z
            rw [Real.norm_eq_abs] at h
            have hsq := mul_self_le_mul_self (abs_nonneg _) h
            rw [← sq, sq_abs, ← sq] at hsq
            dsimp [M1]; linarith
          have hf2_sq : (f₂ y) ^ 2 ≤ M2 := by
            have h := ContinuousMap.norm_coe_le_norm f₂ y
            rw [Real.norm_eq_abs] at h
            have hsq := mul_self_le_mul_self (abs_nonneg _) h
            rw [← sq, sq_abs, ← sq] at hsq
            dsimp [M2]; linarith
          have hdecomp : f₁ y * f₂ y - f₁ z * f₂ z =
              (f₁ y - f₁ z) * f₂ y + f₁ z * (f₂ y - f₂ z) := by ring
          rw [hdecomp]
          have h2ab : ((f₁ y - f₁ z) * f₂ y + f₁ z * (f₂ y - f₂ z)) ^ 2 ≤
              2 * ((f₁ y - f₁ z) ^ 2 * (f₂ y) ^ 2) + 2 * ((f₁ z) ^ 2 * (f₂ y - f₂ z) ^ 2) := by
            nlinarith [sq_nonneg ((f₁ y - f₁ z) * f₂ y - f₁ z * (f₂ y - f₂ z))]
          have hterm1 : (f₁ y - f₁ z) ^ 2 * (f₂ y) ^ 2 ≤ M2 * (f₁ y - f₁ z) ^ 2 := by
            nlinarith [sq_nonneg (f₁ y - f₁ z)]
          have hterm2 : (f₁ z) ^ 2 * (f₂ y - f₂ z) ^ 2 ≤ M1 * (f₂ y - f₂ z) ^ 2 := by
            nlinarith [sq_nonneg (f₂ y - f₂ z)]
          linarith
        have hle := hmono ht hpt z
        simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          smul_eq_mul] at hle
        have hb1 : (2 * M2) * P t ((f₁ - ContinuousMap.const K (f₁ z)) ^ 2) z ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_left (h1 z) (by positivity : 0 ≤ 2 * M2)
          have heq : 2 * M2 * (ε / (4 * M2)) = ε / 2 := by field_simp [hM2_pos.ne']; ring
          linarith
        have hb2 : (2 * M1) * P t ((f₂ - ContinuousMap.const K (f₂ z)) ^ 2) z ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_left (h2 z) (by positivity : 0 ≤ 2 * M1)
          have heq : 2 * M1 * (ε / (4 * M1)) = ε / 2 := by field_simp [hM1_pos.ne']; ring
          linarith
        linarith
    -- Step 3: `HasVanishingVar f` implies `‖P t f - f‖ → 0`.
    have hA_tend : ∀ f ∈ A, Tendsto (fun t : ℝ => ‖P t f - f‖) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      intro f hf
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [self_mem_nhdsWithin, hA_var f hf ((ε / 2) ^ 2) (by positivity)] with t ht hvar
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hnorm_le : ‖P t f - f‖ ≤ ε / 2 := by
        rw [ContinuousMap.norm_le _ (by linarith)]
        intro z
        rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
        have hcs := pos_op_cauchy_schwarz (P t) (hpos t ht) (hcons t ht)
          (f - ContinuousMap.const K (f z)) z
        have heq : P t (f - ContinuousMap.const K (f z)) z = P t f z - f z := by
          have hconst : ContinuousMap.const K (f z) = f z • (1 : C(K, ℝ)) := by
            ext y; simp
          rw [hconst, map_sub, map_smul, hcons t ht, ContinuousMap.sub_apply,
            ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
        rw [heq] at hcs
        have hsq : (P t f z - f z) ^ 2 ≤ (ε / 2) ^ 2 := le_trans hcs (hvar z)
        have habs_sq : |P t f z - f z| ^ 2 ≤ (ε / 2) ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (P t f z - f z)]
      linarith
    -- Step 4: `A` is dense in `C(K, ℝ)` by Stone–Weierstrass; extend by a `3ε` contraction argument.
    have hA_dense : A.topologicalClosure = ⊤ := by
      refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A ?_
      intro z₁ z₂ hne
      have hex : ∃ i : ℕ, νbar i z₁ ≠ νbar i z₂ := by
        by_contra hall; push Not at hall; exact hne (hsep z₁ z₂ hall)
      obtain ⟨i, hi⟩ := hex
      exact ⟨νbar i, ⟨νbar i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hf_cl : f ∈ closure (A : Set C(K, ℝ)) := by
      have : f ∈ (A.topologicalClosure : Set C(K, ℝ)) := by rw [hA_dense]; trivial
      exact this
    rw [Metric.mem_closure_iff] at hf_cl
    obtain ⟨g, hgA, hfg⟩ := hf_cl (ε / 3) (by linarith)
    have hfg_norm : ‖f - g‖ < ε / 3 := by rwa [dist_eq_norm] at hfg
    have hlim_g := Metric.tendsto_nhds.mp (hA_tend g hgA) (ε / 3) (by linarith)
    filter_upwards [self_mem_nhdsWithin, hlim_g] with t ht hg_err
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hg_err ⊢
    have hPfg : ‖P t (f - g)‖ ≤ ‖f - g‖ :=
      le_trans (ContinuousLinearMap.le_opNorm (P t) (f - g))
        (by nlinarith [hcontr t ht, norm_nonneg (f - g)])
    have hdecomp : P t f - f = P t (f - g) + (P t g - g) - (f - g) := by
      rw [map_sub]; abel
    rw [hdecomp]
    calc ‖P t (f - g) + (P t g - g) - (f - g)‖
        ≤ ‖P t (f - g) + (P t g - g)‖ + ‖f - g‖ := norm_sub_le _ _
      _ ≤ ‖P t (f - g)‖ + ‖P t g - g‖ + ‖f - g‖ := by gcongr; exact norm_add_le _ _
      _ < ε := by linarith

/-! ## 4. Axiom Verification

```lean
#print axioms CompactMC.isCompact_hilbertBox
#print axioms CompactMC.isCompact_closure_image_Phi
#print axioms CompactMC.lipschitz_extension_L2
#print axioms CompactMC.nonneg_and_mass_one_of_L2_limit
#print axioms CompactMC.strongFeller_lipschitz
#print axioms CompactMC.uniform_time_continuity_condA
#print axioms CompactMC.monomial_telescoping
#print axioms CompactMC.pos_op_cauchy_schwarz
#print axioms CompactMC.variance_identity_bound
#print axioms CompactMC.feller_at_zero_iff_sq_eigenfunctions
```
-/

end CompactMC
