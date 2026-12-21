import CompactMC.Core

set_option autoImplicit false

open scoped Topology BigOperators NNReal
open MeasureTheory Set Filter

namespace CompactMC

/-!
# Unconditional Ray Resolvent, Min-Stable Ray Cone, Non-Branching Set `K₀`, and Feller Criteria

This module formalizes Section 4 of `paper/manuscript.md` without any global axioms:
external classical theorems (Ray's theorem, Riesz–Markov–Kakutani signed-measure representation,
and the `L^∞` Bochner-resolvent construction of Lemma 4.1 / Prop. 4.2(part)) are packaged as
explicit structure hypotheses (`RationalResolvent`, `RaySemigroupOn`, `RieszDualRep`).

- **Section 4.1 (Lemma 4.1 & Proposition 4.2)**: abstracted into `RationalResolvent`, plus
  `B_tower`, `B_tower_le_succ`, `B_tower_closure_R_invariant`, `bochner_resolvent_norm_le`
- **Section 4.1 (Theorem 4.5)**: `resolvent_lip_rat`, `resolvent_extend_real`,
  `resolvent_extend_pos_conservative`
- **Section 4.1 (Lemma 4.6)**: `character_separation` (over the full iterated tower `closure (⋃ n, B_tower R F₀ n)`)
- **Section 4.2 (Proposition 4.8)**: `resolvent_range_norm_cont`
- **Section 4.3 (Theorem 4.9(a), 4.9(c))**: `RayResolvent`, `RaySemigroupOn`, `supermedian`,
  `supermedian_monotone`, `C1Term`, `C1_diff_dense`, `K0_isGδ`, `K0_polishSpace`, `P0_K0_eq_one`
- **Section 4.3–4.4 (Proposition 4.10(b)–(c), Theorem 4.11(2))**: `Cb_feller_of_preserves_C`,
  `not_C0_feller_of_branch_closed`, `RayResolvent.evalReal`, `range_U_eq_range_U_one`,
  `RieszDualRep`, `dense_range_U_one_of_K0_eq_univ`, `resolvent_norm_tendsto_on_range`,
  `resolvent_norm_tendsto_of_dense_range`, `ker_U_eq_bot_of_norm_tendsto`,
  `theorem_4_11_2_i_imp_ii`
-/

/-! ## 1. Core Structures -/

/-- Positive rational numbers `{r : ℚ // 0 < r}`. -/
abbrev PosRat : Type := {r : ℚ // 0 < r}

/-- Positive real numbers `{α : ℝ // 0 < α}`. -/
abbrev PosReal : Type := {α : ℝ // 0 < α}

/-- A resolvent family indexed by positive rationals on a real normed space `E`. -/
structure RationalResolvent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U_rat : PosRat → (E →L[ℝ] E)
  norm_le : ∀ r : PosRat, ‖U_rat r‖ ≤ (r.val : ℝ)⁻¹
  resolvent_id : ∀ r s : PosRat,
    U_rat r - U_rat s = ((s.val : ℝ) - (r.val : ℝ)) • (U_rat r).comp (U_rat s)

/-- A Ray resolvent on `C(K, ℝ)` for a compact metric space `K`
(cf. `paper/manuscript.md`, Section 4.1–4.2). -/
structure RayResolvent (K : Type*) [MetricSpace K] [CompactSpace K] where
  U : PosReal → (C(K, ℝ) →L[ℝ] C(K, ℝ))
  nonneg : ∀ (α : PosReal) (F : C(K, ℝ)), (∀ z, 0 ≤ F z) → ∀ z, 0 ≤ U α F z
  norm_le : ∀ α : PosReal, ‖U α‖ ≤ α.val⁻¹
  conservative : ∀ α : PosReal, U α 1 = α.val⁻¹ • (1 : C(K, ℝ))
  resolvent_id : ∀ α β : PosReal,
    U α - U β = (β.val - α.val) • (U α).comp (U β)
  separates_points : ∀ z₁ z₂ : K,
    (∀ (α : PosReal) (F : C(K, ℝ)), U α F z₁ = U α F z₂) → z₁ = z₂

namespace RayResolvent

variable {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)

lemma mono (α : PosReal) {F G : C(K, ℝ)} (hFG : ∀ z, F z ≤ G z) (z : K) :
    R.U α F z ≤ R.U α G z := by
  have hnn : ∀ w, 0 ≤ (G - F) w := fun w => sub_nonneg.mpr (hFG w)
  have h := R.nonneg α (G - F) hnn z
  rw [map_sub, ContinuousMap.sub_apply] at h
  linarith

lemma comm (α β : PosReal) : (R.U α).comp (R.U β) = (R.U β).comp (R.U α) := by
  by_cases h : α = β
  · subst h; rfl
  · have hne : β.val - α.val ≠ 0 := sub_ne_zero.mpr (fun heq => h (Subtype.ext heq.symm))
    have h1 := R.resolvent_id α β
    have h2 := R.resolvent_id β α
    have hsum : (β.val - α.val) • (R.U α).comp (R.U β) =
        (β.val - α.val) • (R.U β).comp (R.U α) := by
      have hneg : R.U α - R.U β = -(R.U β - R.U α) := by abel
      rw [h1, h2] at hneg
      have hsub : -((α.val - β.val) • (R.U β).comp (R.U α)) =
          (β.val - α.val) • (R.U β).comp (R.U α) := by module
      exact hneg.trans hsub
    exact smul_right_injective (C(K, ℝ) →L[ℝ] C(K, ℝ)) hne hsum

lemma lip (α β : PosReal) :
    ‖R.U α - R.U β‖ ≤ |β.val - α.val| / (α.val * β.val) := by
  rw [R.resolvent_id α β]
  have hsmul : ‖(β.val - α.val) • (R.U α).comp (R.U β)‖ ≤
      |β.val - α.val| * ‖(R.U α).comp (R.U β)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun F => ?_)
    rw [smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
  have hcomp : ‖(R.U α).comp (R.U β)‖ ≤ α.val⁻¹ * β.val⁻¹ :=
    le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (mul_le_mul (R.norm_le α) (R.norm_le β) (norm_nonneg _) (inv_nonneg.mpr (le_of_lt α.2)))
  calc ‖(β.val - α.val) • (R.U α).comp (R.U β)‖
      ≤ |β.val - α.val| * ‖(R.U α).comp (R.U β)‖ := hsmul
    _ ≤ |β.val - α.val| * (α.val⁻¹ * β.val⁻¹) :=
        mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)
    _ = |β.val - α.val| / (α.val * β.val) := by rw [div_eq_mul_inv, mul_inv]

lemma antitone_of_nonneg {α β : PosReal} (hαβ : α.val ≤ β.val)
    {F : C(K, ℝ)} (hF : ∀ z, 0 ≤ F z) (z : K) :
    R.U β F z ≤ R.U α F z := by
  have hid := congrFun (congrArg DFunLike.coe (congrArg (fun T => T F) (R.resolvent_id α β))) z
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at hid
  have hnn : 0 ≤ R.U α (R.U β F) z := R.nonneg α (R.U β F) (R.nonneg β F hF) z
  have hdiff : 0 ≤ (β.val - α.val) * R.U α (R.U β F) z := mul_nonneg (sub_nonneg.mpr hαβ) hnn
  linarith

/-- Extension of `R.U` to all of `ℝ` (set to `0` on `(-∞, 0]`) for continuous `α → atTop` limits. -/
noncomputable def evalReal (α : ℝ) : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  if h : 0 < α then R.U ⟨α, h⟩ else 0

@[simp] lemma evalReal_pos {α : ℝ} (hα : 0 < α) : R.evalReal α = R.U ⟨α, hα⟩ :=
  dite_eq_left hα

lemma range_U_eq_range_U_one (β : PosReal) :
    Set.range (R.U β) = Set.range (R.U ⟨1, zero_lt_one⟩) := by
  ext G
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F + (1 - β.val) • R.U β F, ?_⟩
    have hres := congrArg (fun T : C(K, ℝ) →L[ℝ] C(K, ℝ) => T F) (R.resolvent_id ⟨1, zero_lt_one⟩ β)
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply] at hres
    rw [map_add, map_smul]
    have hneg : (1 - β.val) • R.U ⟨1, zero_lt_one⟩ (R.U β F) =
        -((β.val - 1) • R.U ⟨1, zero_lt_one⟩ (R.U β F)) := by
      rw [← neg_smul, neg_sub]
    rw [hneg, ← hres]
    abel
  · rintro ⟨F, rfl⟩
    refine ⟨F + (β.val - 1) • R.U ⟨1, zero_lt_one⟩ F, ?_⟩
    have hres := congrArg (fun T : C(K, ℝ) →L[ℝ] C(K, ℝ) => T F) (R.resolvent_id β ⟨1, zero_lt_one⟩)
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply] at hres
    rw [map_add, map_smul]
    have hneg : (β.val - 1) • R.U β (R.U ⟨1, zero_lt_one⟩ F) =
        -((1 - β.val) • R.U β (R.U ⟨1, zero_lt_one⟩ F)) := by
      rw [← neg_smul, neg_sub]
    rw [hneg, ← hres]
    abel

end RayResolvent

/-- Output of Ray's theorem (Theorem 4.7 in `paper/manuscript.md`), packaged as an explicit
structure hypothesis with zero global axioms. -/
structure RaySemigroupOn (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (R : RayResolvent K) where
  P : ℝ≥0 → K → Measure K
  isProb : ∀ t z, IsProbabilityMeasure (P t z)
  aestronglyMeasurable_op : ∀ (F : C(K, ℝ)) (z : K),
    AEStronglyMeasurable (fun t : ℝ => ∫ y, F y ∂(P (Real.toNNReal t) z))
      (volume.restrict (Ioi (0 : ℝ)))
  laplace_eq : ∀ (α : PosReal) (F : C(K, ℝ)) (z : K),
    R.U α F z = ∫ t in Ioi (0 : ℝ), Real.exp (-α.val * t) * (∫ y, F y ∂(P (Real.toNNReal t) z))
  right_cont : ∀ (F : C(K, ℝ)) (z : K),
    ContinuousWithinAt (fun t : ℝ => ∫ y, F y ∂(P (Real.toNNReal t) z)) (Ici 0) 0
  P0_idempotent : ∀ (F : C(K, ℝ)) (z : K),
    Integrable (fun y => ∫ w, F w ∂(P 0 y)) (P 0 z) ∧
    ∫ y, (∫ w, F w ∂(P 0 y)) ∂(P 0 z) = ∫ y, F y ∂(P 0 z)
  Pt_P0_invariant : ∀ (t : ℝ≥0) (z : K) (A : Set K),
    MeasurableSet A → (∀ y, P 0 y A = 1) → P t z A = 1

namespace RaySemigroupOn

variable {K : Type*} [MetricSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R)

/-- Semigroup operator `P_t F(z) = ∫ y, F y ∂(P t z)`. -/
noncomputable def op (t : ℝ≥0) (F : C(K, ℝ)) (z : K) : ℝ :=
  ∫ y, F y ∂(S.P t z)

lemma abs_op_le (t : ℝ≥0) (F : C(K, ℝ)) (z : K) : |S.op t F z| ≤ ‖F‖ := by
  have := S.isProb t z
  unfold op
  calc |∫ y, F y ∂(S.P t z)|
      = ‖∫ y, F y ∂(S.P t z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖F y‖ ∂(S.P t z) := norm_integral_le_integral_norm _
    _ ≤ ∫ _y, ‖F‖ ∂(S.P t z) := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
          (integrable_const _) (Eventually.of_forall (fun y => ContinuousMap.norm_coe_le_norm F y))
    _ = ‖F‖ := by simp [Measure.real, measure_univ]

lemma op_mono (t : ℝ≥0) {F G : C(K, ℝ)} (hFG : ∀ y, F y ≤ G y) (z : K) :
    S.op t F z ≤ S.op t G z := by
  have := S.isProb t z
  exact integral_mono (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F))
    (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)) hFG

/-- From right-continuity at `0` and the Laplace identity,
`β * U_{c + β} F(z) → P_0 F(z)` as `β → ∞` for any `c ≥ 0`. -/
theorem tendsto_P0_of_shift {c : ℝ} (hc : 0 ≤ c) (F : C(K, ℝ)) (z : K) :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) + 1) * R.U ⟨c + ((n : ℝ) + 1), by positivity⟩ F z)
      atTop (nhds (S.op 0 F z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- By right-continuity at `0`, pick `δ > 0` where `|P_t F(z) - P_0 F(z)| < ε / 4`.
  have hrc := Metric.continuousWithinAt_iff.mp (S.right_cont F z) (ε / 4) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := hrc
  let f : ℝ → ℝ := fun t => ∫ y, F y ∂(S.P (Real.toNNReal t) z)
  have hf_bd : ∀ t : ℝ, |f t| ≤ ‖F‖ := fun t => S.abs_op_le (Real.toNNReal t) F z
  have hf0 : f 0 = S.op 0 F z := by simp [f, op]
  have hint_exp : ∀ (a : ℝ), 0 < a → IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) := by
    intro a ha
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
      have h1 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop ha tendsto_id)
      simpa using h1.neg.div_const a
    exact integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt Set.self_mem_Ici) hderiv
      (fun _ _ => le_of_lt (Real.exp_pos _)) hlim
  have hval_exp : ∀ (a : ℝ), 0 < a → ∀ b : ℝ,
      ∫ t in Ioi b, Real.exp (-a * t) = Real.exp (-a * b) / a := by
    intro a ha b
    have hcont : ContinuousOn (fun t : ℝ => -Real.exp (-a * t) / a) (Ici b) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const a).continuousOn
    have hderiv : ∀ x ∈ Ici b,
        HasDerivAt (fun t : ℝ => -Real.exp (-a * t) / a) (Real.exp (-a * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      have h1 := hlin.exp.neg.div_const a
      exact h1.congr_deriv (by field_simp [ha.ne'])
    have hlim : Tendsto (fun t : ℝ => -Real.exp (-a * t) / a) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop ha tendsto_id)
      simpa using h1.neg.div_const a
    have hint_b : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi b) :=
      integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt Set.self_mem_Ici)
        (fun x hx => hderiv x (le_of_lt (mem_Ioi.mp hx)))
        (fun _ _ => le_of_lt (Real.exp_pos _)) hlim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_b hlim
    rw [h]
    ring
  -- Choose `N` large enough so that `c / (c + N + 1) * ‖F‖ + 2 * ‖F‖ * exp(-(N + 1) * (δ / 2)) < ε / 4`.
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hlim_tail : Tendsto (fun n : ℕ =>
      (c / (c + ((n : ℝ) + 1))) * ‖F‖ + 2 * ‖F‖ * Real.exp (-((n : ℝ) + 1) * δ'))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => c / (c + ((n : ℝ) + 1))) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => c + ((n : ℝ) + 1)) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop hden
    have h2 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1) * δ')) atTop (nhds 0) := by
      have harg : Tendsto (fun n : ℕ => (((n : ℝ) + 1) * δ')) atTop atTop :=
        Tendsto.atTop_mul_const hδ'_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
    have hcomb := (h1.mul_const ‖F‖).add (h2.const_mul (2 * ‖F‖))
    simpa using hcomb
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_tail) (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  let β : ℝ := (n : ℝ) + 1
  let a : ℝ := c + β
  have hβ_pos : 0 < β := by positivity
  have ha_pos : 0 < a := by positivity
  have hint_prod : IntegrableOn (fun t : ℝ => Real.exp (-a * t) * f t) (Ioi 0) := by
    refine ((hint_exp a ha_pos).mul_const ‖F‖).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        (S.aestronglyMeasurable_op F z)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hf_bd t) (le_of_lt (Real.exp_pos _))
  have hint_const : IntegrableOn (fun t : ℝ => Real.exp (-a * t) * f 0) (Ioi 0) :=
    (hint_exp a ha_pos).mul_const (f 0)
  have hdiff_eq : a * R.U ⟨a, ha_pos⟩ F z - f 0 =
      a * ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * (f t - f 0) := by
    rw [S.laplace_eq ⟨a, ha_pos⟩ F z]
    have hconst_int : ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * f 0 = f 0 / a := by
      rw [integral_mul_const, hval_exp a ha_pos 0]; simp [div_eq_mul_inv, mul_comm]
    have hsub : (fun t : ℝ => Real.exp (-a * t) * (f t - f 0)) =
        fun t : ℝ => Real.exp (-a * t) * f t - Real.exp (-a * t) * f 0 := by ext t; ring
    rw [hsub, integral_sub hint_prod hint_const, hconst_int]
    dsimp only [f]
    field_simp [ha_pos.ne']
  -- Bound `|∫_{Ioi 0} exp(-a t) (f t - f 0)|` by splitting at `δ' = δ / 2`.
  have hint_sub : IntegrableOn (fun t : ℝ => Real.exp (-a * t) * (f t - f 0)) (Ioi 0) := by
    have h := hint_prod.sub hint_const
    refine h.congr (Eventually.of_forall (fun t => by dsimp; ring))
  have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * (f t - f 0) =
      (∫ t in Ioc 0 δ', Real.exp (-a * t) * (f t - f 0)) +
      (∫ t in Ioi δ', Real.exp (-a * t) * (f t - f 0)) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_sub.mono_set Ioc_subset_Ioi_self) (hint_sub.mono_set (Ioi_subset_Ioi (le_of_lt hδ'_pos))),
      Ioc_union_Ioi_eq_Ioi (le_of_lt hδ'_pos)]
  have hI1 : ‖∫ t in Ioc 0 δ', Real.exp (-a * t) * (f t - f 0)‖ ≤ (ε / 4) / a := by
    calc ‖∫ t in Ioc 0 δ', Real.exp (-a * t) * (f t - f 0)‖
        ≤ ∫ t in Ioc 0 δ', ‖Real.exp (-a * t) * (f t - f 0)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 δ', Real.exp (-a * t) * (ε / 4) := by
            refine setIntegral_mono_on (IntegrableOn.mono_set hint_sub.norm Ioc_subset_Ioi_self)
              (((hint_exp a ha_pos).mono_set Ioc_subset_Ioi_self).mul_const (ε / 4))
              measurableSet_Ioc ?_
            intro t ht
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hlt : |f t - f 0| < ε / 4 := by
              have hmem : t ∈ Ici (0 : ℝ) := le_of_lt ht.1
              have hdist : dist t 0 < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
                exact lt_of_le_of_lt ht.2 (half_lt_self hδ_pos)
              simpa [Real.dist_eq, f] using hδ hmem hdist
            exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (Real.exp_pos _))
      _ ≤ ∫ t in Ioi 0, Real.exp (-a * t) * (ε / 4) := by
            refine setIntegral_mono_set ((hint_exp a ha_pos).mul_const (ε / 4)) ?_
              (Eventually.of_forall (fun _ ht => Ioc_subset_Ioi_self ht))
            exact Eventually.of_forall (fun t => mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
      _ = (ε / 4) / a := by
            rw [integral_mul_const, hval_exp a ha_pos 0]; simp [div_eq_mul_inv, mul_comm]
  have hI2 : ‖∫ t in Ioi δ', Real.exp (-a * t) * (f t - f 0)‖ ≤
      (2 * ‖F‖ * Real.exp (-β * δ')) / a := by
    calc ‖∫ t in Ioi δ', Real.exp (-a * t) * (f t - f 0)‖
        ≤ ∫ t in Ioi δ', ‖Real.exp (-a * t) * (f t - f 0)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi δ', Real.exp (-a * t) * (2 * ‖F‖) := by
            refine setIntegral_mono_on (IntegrableOn.mono_set hint_sub.norm (Ioi_subset_Ioi (le_of_lt hδ'_pos)))
              (((hint_exp a ha_pos).mono_set (Ioi_subset_Ioi (le_of_lt hδ'_pos))).mul_const (2 * ‖F‖))
              measurableSet_Ioi ?_
            intro t _
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h2F : |f t - f 0| ≤ 2 * ‖F‖ := by
              calc |f t - f 0| ≤ |f t| + |f 0| := abs_sub _ _
                _ ≤ ‖F‖ + ‖F‖ := add_le_add (hf_bd t) (hf_bd 0)
                _ = 2 * ‖F‖ := by ring
            exact mul_le_mul_of_nonneg_left h2F (le_of_lt (Real.exp_pos _))
      _ = (2 * ‖F‖ * Real.exp (-a * δ')) / a := by
            rw [integral_mul_const, hval_exp a ha_pos δ']; ring
      _ ≤ (2 * ‖F‖ * Real.exp (-β * δ')) / a := by
            gcongr
            dsimp only [a]; nlinarith
  have hbound_a : |a * R.U ⟨a, ha_pos⟩ F z - f 0| ≤ ε / 4 + 2 * ‖F‖ * Real.exp (-β * δ') := by
    rw [hdiff_eq, abs_mul, abs_of_pos ha_pos, hsplit]
    have htri : |((∫ t in Ioc 0 δ', Real.exp (-a * t) * (f t - f 0)) +
        (∫ t in Ioi δ', Real.exp (-a * t) * (f t - f 0)))| ≤
        (ε / 4) / a + (2 * ‖F‖ * Real.exp (-β * δ')) / a := by
      calc |((∫ t in Ioc 0 δ', _) + (∫ t in Ioi δ', _))|
          ≤ ‖∫ t in Ioc 0 δ', Real.exp (-a * t) * (f t - f 0)‖ +
            ‖∫ t in Ioi δ', Real.exp (-a * t) * (f t - f 0)‖ := abs_add_le _ _
        _ ≤ (ε / 4) / a + (2 * ‖F‖ * Real.exp (-β * δ')) / a := add_le_add hI1 hI2
    have hmul := mul_le_mul_of_nonneg_left htri (le_of_lt ha_pos)
    have hrhs : a * ((ε / 4) / a + (2 * ‖F‖ * Real.exp (-β * δ')) / a) =
        ε / 4 + 2 * ‖F‖ * Real.exp (-β * δ') := by field_simp [ha_pos.ne']
    linarith
  have hshift : |β * R.U ⟨a, ha_pos⟩ F z - a * R.U ⟨a, ha_pos⟩ F z| ≤ (c / a) * ‖F‖ := by
    have heq : β * R.U ⟨a, ha_pos⟩ F z - a * R.U ⟨a, ha_pos⟩ F z = -(c * R.U ⟨a, ha_pos⟩ F z) := by
      dsimp [a]; ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg hc]
    have hU_bd : |R.U ⟨a, ha_pos⟩ F z| ≤ a⁻¹ * ‖F‖ := by
      calc |R.U ⟨a, ha_pos⟩ F z| = ‖R.U ⟨a, ha_pos⟩ F z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖R.U ⟨a, ha_pos⟩ F‖ := ContinuousMap.norm_coe_le_norm _ z
        _ ≤ ‖R.U ⟨a, ha_pos⟩‖ * ‖F‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ a⁻¹ * ‖F‖ := mul_le_mul_of_nonneg_right (R.norm_le ⟨a, ha_pos⟩) (norm_nonneg F)
    calc c * |R.U ⟨a, ha_pos⟩ F z| ≤ c * (a⁻¹ * ‖F‖) := mul_le_mul_of_nonneg_left hU_bd hc
      _ = (c / a) * ‖F‖ := by rw [div_eq_mul_inv, mul_assoc]
  have hN_lt : (c / a) * ‖F‖ + 2 * ‖F‖ * Real.exp (-β * δ') < ε / 4 := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  rw [Real.dist_eq, ← hf0]
  have htri2 : |β * R.U ⟨a, ha_pos⟩ F z - f 0| ≤
      |β * R.U ⟨a, ha_pos⟩ F z - a * R.U ⟨a, ha_pos⟩ F z| + |a * R.U ⟨a, ha_pos⟩ F z - f 0| :=
    abs_sub_le _ _ _
  linarith

end RaySemigroupOn

/-! ## 2. Theorem 4.5 — Operator-Norm Lipschitz Extension from `ℚ_{>0}` to `(0, ∞)` -/

/-- **Theorem 4.5, Rational Lipschitz Bound (`paper/manuscript.md`, Section 4.1):**
For any `RationalResolvent E` and `r, s ∈ ℚ_{>0}`,
`‖U_rat r - U_rat s‖ ≤ |s - r| / (r * s)`. -/
theorem resolvent_lip_rat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : RationalResolvent E) (r s : PosRat) :
    ‖R.U_rat r - R.U_rat s‖ ≤ |(s.val : ℝ) - (r.val : ℝ)| / ((r.val : ℝ) * (s.val : ℝ)) := by
  have hr : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast r.2
  have hs : (0 : ℝ) < (s.val : ℝ) := by exact_mod_cast s.2
  rw [R.resolvent_id r s, norm_smul, Real.norm_eq_abs]
  have hcomp : ‖(R.U_rat r).comp (R.U_rat s)‖ ≤ (r.val : ℝ)⁻¹ * (s.val : ℝ)⁻¹ :=
    le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (mul_le_mul (R.norm_le r) (R.norm_le s) (norm_nonneg _) (inv_nonneg.mpr (le_of_lt hr)))
  calc |(s.val : ℝ) - (r.val : ℝ)| * ‖(R.U_rat r).comp (R.U_rat s)‖
      ≤ |(s.val : ℝ) - (r.val : ℝ)| * ((r.val : ℝ)⁻¹ * (s.val : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)
    _ = |(s.val : ℝ) - (r.val : ℝ)| / ((r.val : ℝ) * (s.val : ℝ)) := by
        rw [div_eq_mul_inv, mul_inv]

/-- **Theorem 4.5, Extension to `(0, ∞)` (`paper/manuscript.md`, Section 4.1):**
On a Banach space `E`, every `RationalResolvent E` extends uniquely to a continuous resolvent
`U : PosReal → (E →L[ℝ] E)` preserving `‖U α‖ ≤ α⁻¹`, the Lipschitz bound
`‖U α - U β‖ ≤ |β - α| / (α * β)`, and the resolvent identity. -/
theorem resolvent_extend_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (R : RationalResolvent E) :
    ∃! U : PosReal → (E →L[ℝ] E),
      (∀ r : PosRat, U ⟨(r.val : ℝ), by exact_mod_cast r.2⟩ = R.U_rat r) ∧
      (∀ α : PosReal, ‖U α‖ ≤ α.val⁻¹) ∧
      (∀ α β : PosReal, ‖U α - U β‖ ≤ |β.val - α.val| / (α.val * β.val)) ∧
      (∀ α β : PosReal, U α - U β = (β.val - α.val) • (U α).comp (U β)) := by
  -- For each `α > 0`, pick a sequence `qSeq α : ℕ → PosRat` with `α < qSeq α n < α + 1/(n+1)`.
  have hex_q : ∀ (α : PosReal) (n : ℕ),
      ∃ q : PosRat, α.val < (q.val : ℝ) ∧ (q.val : ℝ) < α.val + 1 / ((n : ℝ) + 1) := by
    intro α n
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right α.val (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    have hq_pos : 0 < q := by exact_mod_cast lt_trans α.2 hq1
    exact ⟨⟨q, hq_pos⟩, hq1, hq2⟩
  let qSeq : PosReal → ℕ → PosRat := fun α n => Classical.choose (hex_q α n)
  have hqSeq_gt : ∀ (α : PosReal) (n : ℕ), α.val < ((qSeq α n).val : ℝ) := fun α n =>
    (Classical.choose_spec (hex_q α n)).1
  have hqSeq_lt : ∀ (α : PosReal) (n : ℕ),
      ((qSeq α n).val : ℝ) < α.val + 1 / ((n : ℝ) + 1) := fun α n =>
    (Classical.choose_spec (hex_q α n)).2
  have hqSeq_lim : ∀ α : PosReal, Tendsto (fun n : ℕ => ((qSeq α n).val : ℝ)) atTop (nhds α.val) := by
    intro α
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n => le_of_lt (hqSeq_gt α n)) (fun n => le_of_lt (hqSeq_lt α n))
  -- `n ↦ R.U_rat (qSeq α n)` is Cauchy in the Banach space `E →L[ℝ] E`.
  have hCauchy : ∀ α : PosReal, CauchySeq (fun n : ℕ => R.U_rat (qSeq α n)) := by
    intro α
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hqC := Metric.cauchySeq_iff.mp (hqSeq_lim α).cauchySeq (ε * α.val ^ 2)
      (mul_pos hε (sq_pos_of_pos α.2))
    obtain ⟨N, hN⟩ := hqC
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hlip := resolvent_lip_rat R (qSeq α m) (qSeq α n)
    have hprod : α.val ^ 2 ≤ ((qSeq α m).val : ℝ) * ((qSeq α n).val : ℝ) := by
      have hm' := hqSeq_gt α m
      have hn' := hqSeq_gt α n
      nlinarith [α.2]
    have hdist_q : |((qSeq α n).val : ℝ) - ((qSeq α m).val : ℝ)| < ε * α.val ^ 2 := by
      have h := hN n hn m hm
      rwa [Real.dist_eq] at h
    calc ‖R.U_rat (qSeq α m) - R.U_rat (qSeq α n)‖
        ≤ |((qSeq α n).val : ℝ) - ((qSeq α m).val : ℝ)| /
            (((qSeq α m).val : ℝ) * ((qSeq α n).val : ℝ)) := hlip
      _ ≤ |((qSeq α n).val : ℝ) - ((qSeq α m).val : ℝ)| / α.val ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos α.2) hprod
      _ < (ε * α.val ^ 2) / α.val ^ 2 :=
            div_lt_div_of_pos_right hdist_q (sq_pos_of_pos α.2)
      _ = ε := mul_div_cancel_right₀ ε (ne_of_gt (sq_pos_of_pos α.2))
  let U : PosReal → (E →L[ℝ] E) := fun α => limUnder atTop (fun n : ℕ => R.U_rat (qSeq α n))
  have hU_lim : ∀ α : PosReal, Tendsto (fun n : ℕ => R.U_rat (qSeq α n)) atTop (nhds (U α)) :=
    fun α => (hCauchy α).tendsto_limUnder
  -- Any sequence `r_n → α` satisfies `R.U_rat (r_n) → U α`.
  have hU_any : ∀ (α : PosReal) (r : ℕ → PosRat),
      Tendsto (fun n => ((r n).val : ℝ)) atTop (nhds α.val) →
      Tendsto (fun n => R.U_rat (r n)) atTop (nhds (U α)) := by
    intro α r hr
    have hdiff : Tendsto (fun n => R.U_rat (r n) - R.U_rat (qSeq α n)) atTop (nhds 0) := by
      have hzero : Tendsto (fun n => |((qSeq α n).val : ℝ) - ((r n).val : ℝ)| /
          (((r n).val : ℝ) * ((qSeq α n).val : ℝ))) atTop (nhds 0) := by
        have hnum : Tendsto (fun n => |((qSeq α n).val : ℝ) - ((r n).val : ℝ)|) atTop (nhds 0) := by
          simpa [sub_self] using ((hqSeq_lim α).sub hr).abs
        have hden : Tendsto (fun n => ((r n).val : ℝ) * ((qSeq α n).val : ℝ)) atTop (nhds (α.val * α.val)) :=
          hr.mul (hqSeq_lim α)
        convert hnum.div hden (mul_ne_zero α.2.ne' α.2.ne') using 1
        rw [zero_div]
      exact squeeze_zero_norm (fun n => resolvent_lip_rat R (r n) (qSeq α n)) hzero
    have hadd := hdiff.add (hU_lim α)
    simpa [sub_add_cancel] using hadd
  -- Verify all four properties for `U`.
  have hU_rat : ∀ r : PosRat, U ⟨(r.val : ℝ), by exact_mod_cast r.2⟩ = R.U_rat r := by
    intro r
    have h1 := hU_any ⟨(r.val : ℝ), by exact_mod_cast r.2⟩ (fun _ => r) tendsto_const_nhds
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hU_norm : ∀ α : PosReal, ‖U α‖ ≤ α.val⁻¹ := by
    intro α
    exact le_of_tendsto_of_tendsto' (hU_lim α).norm ((hqSeq_lim α).inv₀ α.2.ne')
      (fun n => R.norm_le (qSeq α n))
  have hU_lip : ∀ α β : PosReal, ‖U α - U β‖ ≤ |β.val - α.val| / (α.val * β.val) := by
    intro α β
    have hlimL := ((hU_lim α).sub (hU_lim β)).norm
    have hlimR : Tendsto (fun n => |((qSeq β n).val : ℝ) - ((qSeq α n).val : ℝ)| /
        (((qSeq α n).val : ℝ) * ((qSeq β n).val : ℝ))) atTop
        (nhds (|β.val - α.val| / (α.val * β.val))) :=
      (((hqSeq_lim β).sub (hqSeq_lim α)).abs).div ((hqSeq_lim α).mul (hqSeq_lim β))
        (mul_ne_zero α.2.ne' β.2.ne')
    exact le_of_tendsto_of_tendsto' hlimL hlimR (fun n => resolvent_lip_rat R (qSeq α n) (qSeq β n))
  have hU_res : ∀ α β : PosReal, U α - U β = (β.val - α.val) • (U α).comp (U β) := by
    intro α β
    have hlimL : Tendsto (fun n => R.U_rat (qSeq α n) - R.U_rat (qSeq β n)) atTop (nhds (U α - U β)) :=
      (hU_lim α).sub (hU_lim β)
    have hcomp_lim : Tendsto (fun n => (R.U_rat (qSeq α n)).comp (R.U_rat (qSeq β n)))
        atTop (nhds ((U α).comp (U β))) := by
      have hbilin : Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) :=
        (ContinuousLinearMap.compL ℝ E E E).continuous₂
      exact hbilin.continuousAt.tendsto.comp ((hU_lim α).prodMk_nhds (hU_lim β))
    have hlimR : Tendsto (fun n =>
        (((qSeq β n).val : ℝ) - ((qSeq α n).val : ℝ)) • (R.U_rat (qSeq α n)).comp (R.U_rat (qSeq β n)))
        atTop (nhds ((β.val - α.val) • (U α).comp (U β))) :=
      ((hqSeq_lim β).sub (hqSeq_lim α)).smul hcomp_lim
    have heq_fn : (fun n => R.U_rat (qSeq α n) - R.U_rat (qSeq β n)) =
        fun n => (((qSeq β n).val : ℝ) - ((qSeq α n).val : ℝ)) •
          (R.U_rat (qSeq α n)).comp (R.U_rat (qSeq β n)) :=
      funext (fun n => R.resolvent_id (qSeq α n) (qSeq β n))
    rw [heq_fn] at hlimL
    exact tendsto_nhds_unique hlimL hlimR
  refine ⟨U, ⟨hU_rat, hU_norm, hU_lip, hU_res⟩, ?_⟩
  -- Uniqueness: any extension `V` satisfying the same bounds agrees with `U`.
  rintro V ⟨hV_rat, _, hV_lip, _⟩
  funext α
  have hV_lim : Tendsto (fun n => V ⟨((qSeq α n).val : ℝ), by exact_mod_cast (qSeq α n).2⟩)
      atTop (nhds (V α)) := by
    have hdiff : Tendsto (fun n => V ⟨((qSeq α n).val : ℝ), by exact_mod_cast (qSeq α n).2⟩ - V α)
        atTop (nhds 0) := by
      have hzero : Tendsto (fun n => |α.val - ((qSeq α n).val : ℝ)| /
          (((qSeq α n).val : ℝ) * α.val)) atTop (nhds 0) := by
        have hnum : Tendsto (fun n => |α.val - ((qSeq α n).val : ℝ)|) atTop (nhds 0) := by
          simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := α.val)).sub (hqSeq_lim α)).abs
        have hden : Tendsto (fun n => ((qSeq α n).val : ℝ) * α.val) atTop (nhds (α.val * α.val)) :=
          (hqSeq_lim α).mul tendsto_const_nhds
        convert hnum.div hden (mul_ne_zero α.2.ne' α.2.ne') using 1
        rw [zero_div]
      exact squeeze_zero_norm
        (fun n => hV_lip ⟨((qSeq α n).val : ℝ), by exact_mod_cast (qSeq α n).2⟩ α) hzero
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := V α))
  have heq_seq : (fun n => V ⟨((qSeq α n).val : ℝ), by exact_mod_cast (qSeq α n).2⟩) =
      fun n => R.U_rat (qSeq α n) := funext (fun n => hV_rat (qSeq α n))
  rw [heq_seq] at hV_lim
  exact tendsto_nhds_unique hV_lim (hU_lim α)

/-- **Theorem 4.5, Preservation of Positivity and Conservativity on `C(K, ℝ)`:**
If `R : RationalResolvent C(K, ℝ)` is positive and conservative on `ℚ_{>0}`, then its unique
continuous extension `U` to `PosReal` is also positive and conservative. -/
theorem resolvent_extend_pos_conservative {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RationalResolvent C(K, ℝ)) (U : PosReal → (C(K, ℝ) →L[ℝ] C(K, ℝ)))
    (hU_rat : ∀ r : PosRat, U ⟨(r.val : ℝ), by exact_mod_cast r.2⟩ = R.U_rat r)
    (hU_lip : ∀ α β : PosReal, ‖U α - U β‖ ≤ |β.val - α.val| / (α.val * β.val))
    (hpos : ∀ (r : PosRat) (F : C(K, ℝ)), (∀ z, 0 ≤ F z) → ∀ z, 0 ≤ R.U_rat r F z)
    (hcons : ∀ r : PosRat, R.U_rat r 1 = (r.val : ℝ)⁻¹ • (1 : C(K, ℝ))) :
    (∀ (α : PosReal) (F : C(K, ℝ)), (∀ z, 0 ≤ F z) → ∀ z, 0 ≤ U α F z) ∧
    (∀ α : PosReal, U α 1 = α.val⁻¹ • (1 : C(K, ℝ))) := by
  have hex_seq : ∀ α : PosReal, ∃ q : ℕ → PosRat,
      Tendsto (fun n => ((q n).val : ℝ)) atTop (nhds α.val) := by
    intro α
    have h : ∀ n : ℕ, ∃ r : PosRat, α.val < (r.val : ℝ) ∧ (r.val : ℝ) < α.val + 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right α.val (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨⟨r, by exact_mod_cast lt_trans α.2 hr1⟩, hr1, hr2⟩
    refine ⟨fun n => Classical.choose (h n), ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n => le_of_lt (Classical.choose_spec (h n)).1)
      (fun n => le_of_lt (Classical.choose_spec (h n)).2)
  have hU_tendsto : ∀ (α : PosReal) (q : ℕ → PosRat),
      Tendsto (fun n => ((q n).val : ℝ)) atTop (nhds α.val) →
      Tendsto (fun n => R.U_rat (q n)) atTop (nhds (U α)) := by
    intro α q hq
    have hdiff : Tendsto (fun n => R.U_rat (q n) - U α) atTop (nhds 0) := by
      have hzero : Tendsto (fun n => |α.val - ((q n).val : ℝ)| /
          (((q n).val : ℝ) * α.val)) atTop (nhds 0) := by
        have hnum : Tendsto (fun n => |α.val - ((q n).val : ℝ)|) atTop (nhds 0) := by
          simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := α.val)).sub hq).abs
        have hden : Tendsto (fun n => ((q n).val : ℝ) * α.val) atTop (nhds (α.val * α.val)) :=
          hq.mul tendsto_const_nhds
        convert hnum.div hden (mul_ne_zero α.2.ne' α.2.ne') using 1
        rw [zero_div]
      exact squeeze_zero_norm (fun n => by
        rw [← hU_rat (q n)]
        exact hU_lip ⟨((q n).val : ℝ), by exact_mod_cast (q n).2⟩ α) hzero
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := U α))
  constructor
  · intro α F hF z
    obtain ⟨q, hq⟩ := hex_seq α
    have hlim_F : Tendsto (fun n => R.U_rat (q n) F) atTop (nhds (U α F)) :=
      ((ContinuousLinearMap.apply ℝ C(K, ℝ) F).continuous.tendsto (U α)).comp (hU_tendsto α q hq)
    have hlim_z : Tendsto (fun n => R.U_rat (q n) F z) atTop (nhds (U α F z)) :=
      ((ContinuousMap.evalCLM ℝ z).continuous.tendsto (U α F)).comp hlim_F
    exact ge_of_tendsto' hlim_z (fun n => hpos (q n) F hF z)
  · intro α
    obtain ⟨q, hq⟩ := hex_seq α
    have hlim_1 : Tendsto (fun n => R.U_rat (q n) 1) atTop (nhds (U α 1)) :=
      ((ContinuousLinearMap.apply ℝ C(K, ℝ) 1).continuous.tendsto (U α)).comp (hU_tendsto α q hq)
    have hlim_rhs : Tendsto (fun n => ((q n).val : ℝ)⁻¹ • (1 : C(K, ℝ))) atTop
        (nhds (α.val⁻¹ • (1 : C(K, ℝ)))) :=
      (hq.inv₀ α.2.ne').smul tendsto_const_nhds
    have heq : (fun n => R.U_rat (q n) 1) = fun n => ((q n).val : ℝ)⁻¹ • (1 : C(K, ℝ)) :=
      funext (fun n => hcons (q n))
    rw [heq] at hlim_1
    exact tendsto_nhds_unique hlim_1 hlim_rhs

/-! ## 3. Lemma 4.6 — Iterated Tower `B_∞` (`Proposition 4.2`) and Character Separation -/

/-- Iterated resolvent-generated subalgebra tower `B_0 ⊆ B_1 ⊆ ⋯`
(cf. `paper/manuscript.md`, Section 4.1, Eq. (4.2)). -/
def B_tower {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (R : RationalResolvent B) (F₀ : Set B) : ℕ → Subalgebra ℝ B
  | 0 => Algebra.adjoin ℝ {b : B | ∃ (r : PosRat) (f : B), f ∈ F₀ ∧ b = R.U_rat r f}
  | n + 1 =>
    Algebra.adjoin ℝ ((B_tower R F₀ n : Set B) ∪
      {b : B | ∃ (r : PosRat) (g : B), g ∈ B_tower R F₀ n ∧ b = R.U_rat r g})

lemma B_tower_le_succ {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (R : RationalResolvent B) (F₀ : Set B) (n : ℕ) :
    B_tower R F₀ n ≤ B_tower R F₀ (n + 1) :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

/-- **Proposition 4.2 (`R_r`-Invariance of `closure (⋃ n, B_tower R F₀ n)`):**
Every rational resolvent operator `R.U_rat r` preserves the norm closure of `B_∞`. -/
theorem B_tower_closure_R_invariant {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (R : RationalResolvent B) (F₀ : Set B) (r : PosRat) {g : B}
    (hg : g ∈ closure (⋃ n : ℕ, (B_tower R F₀ n : Set B))) :
    R.U_rat r g ∈ closure (⋃ n : ℕ, (B_tower R F₀ n : Set B)) := by
  have h := image_closure_subset_closure_image (s := ⋃ n : ℕ, (B_tower R F₀ n : Set B)) (R.U_rat r).continuous
  refine closure_mono ?_ (h ⟨g, hg, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n + 1, Algebra.subset_adjoin (Or.inr ⟨r, x, hn, rfl⟩)⟩

/-- **Lemma 4.1(1), Operator Norm Bound for Bochner Resolvents (`paper/manuscript.md`, Section 4.1):**
For any contraction family `P_t` on a Banach space `E` and `r > 0`,
`‖∫ t in (0, ∞), exp(-r t) • P_t g‖ ≤ r⁻¹ * ‖g‖`. -/
theorem bochner_resolvent_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (P : ℝ → (E →L[ℝ] E))
    (hP_contr : ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (g : E)
    (hint : IntegrableOn (fun t : ℝ => Real.exp (-r * t) • P t g) (Ioi 0)) :
    ‖∫ t in Ioi (0 : ℝ), Real.exp (-r * t) • P t g‖ ≤ r⁻¹ * ‖g‖ := by
  have hcont : ContinuousOn (fun t : ℝ => -Real.exp (-r * t) / r) (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const r).continuousOn
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-r * t) / r) (Real.exp (-r * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -r * t) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    exact hlin.exp.neg.div_const r |>.congr_deriv (by field_simp [hr.ne'])
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-r * t) / r) atTop (nhds 0) := by
    have hmul : Tendsto (fun t : ℝ => r * t) atTop atTop := tendsto_id.const_mul_atTop hr
    have h1 : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (nhds 0) := by
      have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      simpa [Function.comp_def, neg_mul] using hcomp
    simpa using h1.neg.div_const r
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-r * t)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt (by simp))
      (fun x hx => hderiv x (le_of_lt (mem_Ioi.mp hx)))
      (fun _ _ => le_of_lt (Real.exp_pos _)) hlim
  have hval_exp : ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) = r⁻¹ := by
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp hlim
    have heq : 0 - -Real.exp (-r * 0) / r = r⁻¹ := by
      simp only [mul_zero, Real.exp_zero, neg_div, sub_neg_eq_add, zero_add, one_div]
    linarith
  calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-r * t) • P t g‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-r * t) • P t g‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * ‖g‖ := by
          refine setIntegral_mono_on hint.norm (hint_exp.mul_const ‖g‖) measurableSet_Ioi ?_
          intro t ht
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
          have hPg : ‖P t g‖ ≤ ‖g‖ :=
            le_trans (ContinuousLinearMap.le_opNorm _ _)
              (by nlinarith [hP_contr t (le_of_lt (mem_Ioi.mp ht)), norm_nonneg g])
          exact mul_le_mul_of_nonneg_left hPg (le_of_lt (Real.exp_pos _))
    _ = r⁻¹ * ‖g‖ := by rw [integral_mul_const, hval_exp]

/-- **Lemma 4.6 (`paper/manuscript.md`, Section 4.1):**
Let `B` be a normed `ℝ`-algebra, `R : RationalResolvent B`, `F₀ ⊆ B`, and `A : Subalgebra ℝ B`
a subalgebra closed under `R.U_rat r` and contained in the norm closure of the iterated
resolvent-generated tower `B_∞ = ⋃ n, B_tower R F₀ n`. If two continuous `ℝ`-algebra homomorphisms
`χ₁ χ₂ : A →ₐ[ℝ] ℝ` agree on `R.U_rat r g` for all `r ∈ ℚ_{>0}` and `g ∈ A`, then `χ₁ = χ₂`. -/
theorem character_separation {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (R : RationalResolvent B) (F₀ : Set B) (A : Subalgebra ℝ B)
    (hR_mem : ∀ (r : PosRat) (g : B), g ∈ A → R.U_rat r g ∈ A)
    (hgen_mem : ∀ (r : PosRat) (f : B), f ∈ F₀ → R.U_rat r f ∈ A)
    (hA_gen : (A : Set B) ⊆ closure (⋃ n : ℕ, (B_tower R F₀ n : Set B)))
    (χ₁ χ₂ : A →ₐ[ℝ] ℝ) (hχ₁_cont : Continuous χ₁) (hχ₂_cont : Continuous χ₂)
    (hagree : ∀ (r : PosRat) (g : A),
      χ₁ ⟨R.U_rat r g.val, hR_mem r g.val g.2⟩ = χ₂ ⟨R.U_rat r g.val, hR_mem r g.val g.2⟩) :
    χ₁ = χ₂ := by
  -- Step 1: `χ₁` and `χ₂` agree on every base generator `R.U_rat r f` (`f ∈ F₀`).
  have hgen_eq : ∀ (r : PosRat) (f : B) (hf : f ∈ F₀),
      χ₁ ⟨R.U_rat r f, hgen_mem r f hf⟩ = χ₂ ⟨R.U_rat r f, hgen_mem r f hf⟩ := by
    intro r f hf
    let sSeq : ℕ → PosRat := fun n => ⟨(n : ℚ) + 1, by positivity⟩
    have hdiff_eq : ∀ n : ℕ,
        χ₁ ⟨R.U_rat r f, hgen_mem r f hf⟩ - χ₂ ⟨R.U_rat r f, hgen_mem r f hf⟩ =
        χ₁ ⟨R.U_rat (sSeq n) f, hgen_mem (sSeq n) f hf⟩ -
        χ₂ ⟨R.U_rat (sSeq n) f, hgen_mem (sSeq n) f hf⟩ := by
      intro n
      have hres := congrArg (fun T : B →L[ℝ] B => T f) (R.resolvent_id r (sSeq n))
      simp only [sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply] at hres
      let g_n : A := ⟨R.U_rat (sSeq n) f, hgen_mem (sSeq n) f hf⟩
      have hsub_A : (⟨R.U_rat r f, hgen_mem r f hf⟩ : A) - g_n =
          (((sSeq n).val : ℝ) - (r.val : ℝ)) • ⟨R.U_rat r g_n.val, hR_mem r g_n.val g_n.2⟩ := by
        ext; exact hres
      have h1 := congrArg χ₁ hsub_A
      have h2 := congrArg χ₂ hsub_A
      rw [map_sub, map_smul] at h1 h2
      rw [hagree r g_n] at h1
      linarith
    have hs_zero : Tendsto (fun n : ℕ => (⟨R.U_rat (sSeq n) f, hgen_mem (sSeq n) f hf⟩ : A))
        atTop (nhds 0) := by
      rw [tendsto_subtype_rng]
      have hnorm_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ‖f‖) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using h1.mul_const ‖f‖
      refine squeeze_zero_norm (fun n => ?_) hnorm_lim
      calc ‖R.U_rat (sSeq n) f‖
          ≤ ‖R.U_rat (sSeq n)‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((sSeq n).val : ℝ)⁻¹ * ‖f‖ :=
            mul_le_mul_of_nonneg_right (R.norm_le (sSeq n)) (norm_nonneg f)
        _ = ((n : ℝ) + 1)⁻¹ * ‖f‖ := by simp [sSeq]
    have hlim : Tendsto (fun n : ℕ =>
        χ₁ ⟨R.U_rat (sSeq n) f, hgen_mem (sSeq n) f hf⟩ -
        χ₂ ⟨R.U_rat (sSeq n) f, hgen_mem (sSeq n) f hf⟩) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => χ₁ ⟨R.U_rat (sSeq n) f, hgen_mem (sSeq n) f hf⟩)
          atTop (nhds (χ₁ 0)) := (hχ₁_cont.tendsto 0).comp hs_zero
      have h2 : Tendsto (fun n : ℕ => χ₂ ⟨R.U_rat (sSeq n) f, hgen_mem (sSeq n) f hf⟩)
          atTop (nhds (χ₂ 0)) := (hχ₂_cont.tendsto 0).comp hs_zero
      simpa [map_zero] using h1.sub h2
    have hconst : Tendsto (fun _ : ℕ =>
        χ₁ ⟨R.U_rat r f, hgen_mem r f hf⟩ - χ₂ ⟨R.U_rat r f, hgen_mem r f hf⟩) atTop (nhds 0) :=
      hlim.congr (fun n => (hdiff_eq n).symm)
    have hzero_eq : χ₁ ⟨R.U_rat r f, hgen_mem r f hf⟩ - χ₂ ⟨R.U_rat r f, hgen_mem r f hf⟩ = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst
    linarith
  -- Step 2: By induction on `n`, `B_tower R F₀ n ≤ A` and `χ₁ = χ₂` on `B_tower R F₀ n`.
  have htower_le : ∀ n : ℕ, B_tower R F₀ n ≤ A := by
    intro n
    induction n with
    | zero =>
      dsimp [B_tower]
      rw [Algebra.adjoin_le_iff]
      rintro b ⟨r, f, hf, rfl⟩
      exact hgen_mem r f hf
    | succ n ih =>
      dsimp [B_tower]
      rw [Algebra.adjoin_le_iff]
      rintro b (hb | ⟨r, g, hg, rfl⟩)
      · exact ih hb
      · exact hR_mem r g (ih hg)
  have htower_eq : ∀ (n : ℕ) (b : B) (hb : b ∈ B_tower R F₀ n),
      χ₁ ⟨b, htower_le n hb⟩ = χ₂ ⟨b, htower_le n hb⟩ := by
    intro n
    induction n with
    | zero =>
      intro b hb
      refine Algebra.adjoin_induction
        (p := fun x hx => χ₁ ⟨x, htower_le 0 hx⟩ = χ₂ ⟨x, htower_le 0 hx⟩)
        ?_ ?_ ?_ ?_ hb
      · rintro x ⟨r, f, hf, rfl⟩
        exact hgen_eq r f hf
      · intro c
        have h1 : (⟨algebraMap ℝ B c, htower_le 0 (algebraMap_mem _ c)⟩ : A) = algebraMap ℝ A c := rfl
        rw [h1, AlgHom.commutes, AlgHom.commutes]
      · intro x y hx hy ihx ihy
        have hadd : (⟨x + y, htower_le 0 (add_mem hx hy)⟩ : A) =
            ⟨x, htower_le 0 hx⟩ + ⟨y, htower_le 0 hy⟩ := rfl
        rw [hadd, map_add, map_add, ihx, ihy]
      · intro x y hx hy ihx ihy
        have hmul : (⟨x * y, htower_le 0 (mul_mem hx hy)⟩ : A) =
            ⟨x, htower_le 0 hx⟩ * ⟨y, htower_le 0 hy⟩ := rfl
        rw [hmul, map_mul, map_mul, ihx, ihy]
    | succ n ih =>
      intro b hb
      refine Algebra.adjoin_induction
        (p := fun x hx => χ₁ ⟨x, htower_le (n + 1) hx⟩ = χ₂ ⟨x, htower_le (n + 1) hx⟩)
        ?_ ?_ ?_ ?_ hb
      · rintro x (hx | ⟨r, g, hg, rfl⟩)
        · exact ih x hx
        · exact hagree r ⟨g, htower_le n hg⟩
      · intro c
        have h1 : (⟨algebraMap ℝ B c, htower_le (n + 1) (algebraMap_mem _ c)⟩ : A) = algebraMap ℝ A c := rfl
        rw [h1, AlgHom.commutes, AlgHom.commutes]
      · intro x y hx hy ihx ihy
        have hadd : (⟨x + y, htower_le (n + 1) (add_mem hx hy)⟩ : A) =
            ⟨x, htower_le (n + 1) hx⟩ + ⟨y, htower_le (n + 1) hy⟩ := rfl
        rw [hadd, map_add, map_add, ihx, ihy]
      · intro x y hx hy ihx ihy
        have hmul : (⟨x * y, htower_le (n + 1) (mul_mem hx hy)⟩ : A) =
            ⟨x, htower_le (n + 1) hx⟩ * ⟨y, htower_le (n + 1) hy⟩ := rfl
        rw [hmul, map_mul, map_mul, ihx, ihy]
  -- Step 3: Pass to the topological closure of `B_∞ = ⋃ n, B_tower R F₀ n`.
  have hunion_le : ∀ (b : B), b ∈ ⋃ n : ℕ, (B_tower R F₀ n : Set B) → b ∈ A := by
    intro b hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    exact htower_le n hn
  have hunion_eq : ∀ (b : B) (hb : b ∈ ⋃ n : ℕ, (B_tower R F₀ n : Set B)),
      χ₁ ⟨b, hunion_le b hb⟩ = χ₂ ⟨b, hunion_le b hb⟩ := by
    intro b hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    exact htower_eq n b hn
  ext a
  have ha_cl : a.val ∈ closure (⋃ n : ℕ, (B_tower R F₀ n : Set B)) := hA_gen a.2
  rw [Metric.mem_closure_iff] at ha_cl
  have hseq : ∀ k : ℕ, ∃ b ∈ ⋃ n : ℕ, (B_tower R F₀ n : Set B), dist a.val b < 1 / ((k : ℝ) + 1) :=
    fun k => ha_cl (1 / ((k : ℝ) + 1)) (by positivity)
  let bSeq : ℕ → A := fun k =>
    ⟨Classical.choose (hseq k), hunion_le _ (Classical.choose_spec (hseq k)).1⟩
  have hb_lim : Tendsto bSeq atTop (nhds a) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_comm]
    have hlt := (Classical.choose_spec (hseq k)).2
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith
  have h1 : Tendsto (fun k => χ₁ (bSeq k)) atTop (nhds (χ₁ a)) := (hχ₁_cont.tendsto a).comp hb_lim
  have h2 : Tendsto (fun k => χ₂ (bSeq k)) atTop (nhds (χ₂ a)) := (hχ₂_cont.tendsto a).comp hb_lim
  have heq_seq : (fun k => χ₁ (bSeq k)) = fun k => χ₂ (bSeq k) :=
    funext (fun k => hunion_eq (Classical.choose (hseq k)) (Classical.choose_spec (hseq k)).1)
  rw [heq_seq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ## 4. Proposition 4.8 — `L^∞`-Continuity on `Range(R_r)` -/

/-- **Proposition 4.8 (`paper/manuscript.md`, Section 4.2):**
For any contraction semigroup `P_t` on a Banach space `E` with Bochner resolvent
`R_r g = ∫ t in (0, ∞), exp(-r t) • P_t g`,
`‖R_r g - P_h (R_r g)‖ ≤ ((exp(r h) - 1) / r + exp(r h) * h) * ‖g‖`. -/
theorem resolvent_range_norm_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (P : ℝ → (E →L[ℝ] E))
    (hP_contr : ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ 1)
    (hP_semi : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (g : E)
    (hint : IntegrableOn (fun t : ℝ => Real.exp (-r * t) • P t g) (Ioi 0)) :
    let R_r_g : E := ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) • P t g
    ‖R_r_g - P h R_r_g‖ ≤ ((Real.exp (r * h) - 1) / r + Real.exp (r * h) * h) * ‖g‖ := by
  intro R_r_g
  -- Step 1: Rewrite `P h R_r_g = exp(r * h) • ∫ u in Ioi h, exp(-r * u) • P u g`.
  have hPh_eq : P h R_r_g = Real.exp (r * h) • ∫ u in Ioi h, Real.exp (-r * u) • P u g := by
    have hcomm : P h R_r_g = ∫ t in Ioi (0 : ℝ), P h (Real.exp (-r * t) • P t g) :=
      (ContinuousLinearMap.integral_comp_comm (P h) hint).symm
    have hfun : EqOn (fun t : ℝ => P h (Real.exp (-r * t) • P t g))
        (fun t : ℝ => Real.exp (r * h) • (Real.exp (-r * (t + h)) • P (t + h) g)) (Ioi 0) := by
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
      dsimp only
      rw [map_smul]
      have hsemi : P h (P t g) = P (t + h) g := by
        rw [add_comm t h, hP_semi h t (le_of_lt hh) ht0]
        rfl
      rw [hsemi, smul_smul, ← Real.exp_add]
      congr 2; ring
    rw [hcomm, setIntegral_congr_fun measurableSet_Ioi hfun, integral_smul]
    congr 1
    have hshift : ∫ t in Ioi (0 : ℝ), Real.exp (-r * (t + h)) • P (t + h) g =
        ∫ u in Ioi h, Real.exp (-r * u) • P u g := by
      have h_eq : ∫ u in Ioi h, Real.exp (-r * u) • P u g =
          ∫ u : ℝ, (Ioi h).indicator (fun u => Real.exp (-r * u) • P u g) u :=
        (integral_indicator measurableSet_Ioi).symm
      have h_eq0 : ∫ t in Ioi (0 : ℝ), Real.exp (-r * (t + h)) • P (t + h) g =
          ∫ t : ℝ, (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-r * (t + h)) • P (t + h) g) t :=
        (integral_indicator measurableSet_Ioi).symm
      rw [h_eq, h_eq0, ← integral_add_right_eq_self
        (fun u => (Ioi h).indicator (fun u => Real.exp (-r * u) • P u g) u) h]
      congr 1; ext t
      by_cases ht : 0 < t
      · have hth : h < t + h := by linarith
        simp [ht, hth]
      · have hth : ¬ h < t + h := by linarith
        simp [ht, hth]
    exact hshift
  -- Step 2: Split `R_r_g = ∫_{Ioc 0 h} + ∫_{Ioi h}`.
  have hsplit : R_r_g =
      (∫ t in Ioc 0 h, Real.exp (-r * t) • P t g) +
      (∫ t in Ioi h, Real.exp (-r * t) • P t g) := by
    dsimp [R_r_g]
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (le_of_lt hh))),
      Ioc_union_Ioi_eq_Ioi (le_of_lt hh)]
  have hdiff : R_r_g - P h R_r_g =
      (∫ t in Ioc 0 h, Real.exp (-r * t) • P t g) -
      (Real.exp (r * h) - 1) • (∫ u in Ioi h, Real.exp (-r * u) • P u g) := by
    rw [hPh_eq, hsplit, sub_smul, one_smul]
    abel
  -- Step 3: Bound the two terms.
  have hterm1 : ‖∫ t in Ioc 0 h, Real.exp (-r * t) • P t g‖ ≤ h * ‖g‖ := by
    calc ‖∫ t in Ioc 0 h, Real.exp (-r * t) • P t g‖
        ≤ ∫ t in Ioc 0 h, ‖Real.exp (-r * t) • P t g‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Ioc 0 h, ‖g‖ := by
            have : IsFiniteMeasure (volume.restrict (Ioc 0 h)) :=
              ⟨by simp⟩
            refine setIntegral_mono_on (IntegrableOn.mono_set hint.norm Ioc_subset_Ioi_self)
              (integrable_const ‖g‖) measurableSet_Ioc ?_
            intro t ht
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
            have hexp1 : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
            have hPg : ‖P t g‖ ≤ ‖g‖ :=
              le_trans (ContinuousLinearMap.le_opNorm _ _)
                (by nlinarith [hP_contr t (le_of_lt ht.1), norm_nonneg g])
            nlinarith [Real.exp_pos (-r * t), norm_nonneg (P t g)]
      _ = h * ‖g‖ := by
            rw [setIntegral_const, smul_eq_mul]
            simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (le_of_lt hh)]
  have hint_exp_h : IntegrableOn (fun u : ℝ => Real.exp (-r * u)) (Ioi h) := by
    have hcont : ContinuousOn (fun t : ℝ => -Real.exp (-r * t) / r) (Ici h) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const r).continuousOn
    have hderiv : ∀ x ∈ Ioi h,
        HasDerivAt (fun t : ℝ => -Real.exp (-r * t) / r) (Real.exp (-r * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => -r * t) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      have h1 := hlin.exp.neg.div_const r
      exact h1.congr_deriv (by field_simp [hr.ne'])
    have hlim : Tendsto (fun t : ℝ => -Real.exp (-r * t) / r) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (nhds 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hr tendsto_id)
      simpa using h1.neg.div_const r
    exact integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt Set.self_mem_Ici) hderiv
      (fun _ _ => le_of_lt (Real.exp_pos _)) hlim
  have hval_exp_h : ∫ u in Ioi h, Real.exp (-r * u) = Real.exp (-r * h) / r := by
    have hderiv : ∀ x ∈ Ici h,
        HasDerivAt (fun t : ℝ => -Real.exp (-r * t) / r) (Real.exp (-r * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => -r * t) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      have h1 := hlin.exp.neg.div_const r
      exact h1.congr_deriv (by field_simp [hr.ne'])
    have hlim : Tendsto (fun t : ℝ => -Real.exp (-r * t) / r) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (nhds 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hr tendsto_id)
      simpa using h1.neg.div_const r
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp_h hlim
    rw [h1]; ring
  have hterm2 : ‖(Real.exp (r * h) - 1) • ∫ u in Ioi h, Real.exp (-r * u) • P u g‖ ≤
      ((Real.exp (r * h) - 1) / r) * ‖g‖ := by
    have hexp_ge1 : 1 ≤ Real.exp (r * h) := Real.one_le_exp (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have htail : ‖∫ u in Ioi h, Real.exp (-r * u) • P u g‖ ≤ (Real.exp (-r * h) / r) * ‖g‖ := by
      calc ‖∫ u in Ioi h, Real.exp (-r * u) • P u g‖
          ≤ ∫ u in Ioi h, ‖Real.exp (-r * u) • P u g‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioi h, Real.exp (-r * u) * ‖g‖ := by
              refine setIntegral_mono_on (IntegrableOn.mono_set hint.norm (Ioi_subset_Ioi (le_of_lt hh)))
                (hint_exp_h.mul_const ‖g‖) measurableSet_Ioi ?_
              intro u hu
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
              have hPg : ‖P u g‖ ≤ ‖g‖ :=
                le_trans (ContinuousLinearMap.le_opNorm _ _)
                  (by nlinarith [hP_contr u (le_of_lt (lt_trans hh hu)), norm_nonneg g])
              exact mul_le_mul_of_nonneg_left hPg (le_of_lt (Real.exp_pos _))
        _ = (Real.exp (-r * h) / r) * ‖g‖ := by rw [integral_mul_const, hval_exp_h]
    have hexp_le1 : Real.exp (-r * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have htail1 : ‖∫ u in Ioi h, Real.exp (-r * u) • P u g‖ ≤ (1 / r) * ‖g‖ :=
      le_trans htail (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hexp_le1 (le_of_lt hr)) (norm_nonneg g))
    calc (Real.exp (r * h) - 1) * ‖∫ u in Ioi h, Real.exp (-r * u) • P u g‖
        ≤ (Real.exp (r * h) - 1) * ((1 / r) * ‖g‖) :=
          mul_le_mul_of_nonneg_left htail1 (by linarith)
      _ = ((Real.exp (r * h) - 1) / r) * ‖g‖ := by ring
  have hexp_ge1 : 1 ≤ Real.exp (r * h) := Real.one_le_exp (by positivity)
  have h1_weak : h * ‖g‖ ≤ Real.exp (r * h) * h * ‖g‖ := by
    have : 0 ≤ h * ‖g‖ := mul_nonneg (le_of_lt hh) (norm_nonneg g)
    nlinarith
  rw [hdiff]
  calc ‖(∫ t in Ioc 0 h, Real.exp (-r * t) • P t g) -
          (Real.exp (r * h) - 1) • ∫ u in Ioi h, Real.exp (-r * u) • P u g‖
      ≤ ‖∫ t in Ioc 0 h, Real.exp (-r * t) • P t g‖ +
        ‖(Real.exp (r * h) - 1) • ∫ u in Ioi h, Real.exp (-r * u) • P u g‖ := norm_sub_le _ _
    _ ≤ h * ‖g‖ + ((Real.exp (r * h) - 1) / r) * ‖g‖ := add_le_add hterm1 hterm2
    _ ≤ ((Real.exp (r * h) - 1) / r + Real.exp (r * h) * h) * ‖g‖ := by linarith

/-! ## 5. Theorem 4.9(a) & 4.9(c) — Min-Stable Rational Ray Cone `C₁`, `G_δ` Structure of `K₀`, and Invariance -/

/-- `α`-supermedian functions for a Ray resolvent `R` (`α ≥ 0`):
`β * U_{α + β} h ≤ h` pointwise for all `β > 0`. -/
def supermedian {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)
    (α : ℝ) (h : C(K, ℝ)) : Prop :=
  ∀ (β : ℝ) (_hβ : 0 < β) (hαβ : 0 < α + β) (z : K),
    β * R.U ⟨α + β, hαβ⟩ h z ≤ h z

lemma supermedian_one {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)
    {α : ℝ} (hα : 0 ≤ α) : supermedian R α 1 := by
  intro β hβ hαβ z
  rw [R.conservative ⟨α + β, hαβ⟩, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one, ← div_eq_mul_inv]
  exact (div_le_one hαβ).mpr (by linarith)

lemma supermedian_U {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)
    {α₀ α : ℝ} (hα₀ : 0 < α₀) (hα : α₀ ≤ α) {F : C(K, ℝ)} (hF : ∀ z, 0 ≤ F z) :
    supermedian R α (R.U ⟨α₀, hα₀⟩ F) := by
  intro β hβ hαβ z
  have hres := congrFun (congrArg DFunLike.coe
    (congrArg (fun T => T F) (R.resolvent_id ⟨α₀, hα₀⟩ ⟨α + β, hαβ⟩))) z
  have hcomm := congrFun (congrArg DFunLike.coe
    (congrArg (fun T => T F) (R.comm ⟨α₀, hα₀⟩ ⟨α + β, hαβ⟩))) z
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at hres hcomm
  rw [hcomm] at hres
  have hden : 0 < α + β - α₀ := by linarith
  have hnonneg : 0 ≤ R.U ⟨α + β, hαβ⟩ (R.U ⟨α₀, hα₀⟩ F) z :=
    R.nonneg ⟨α + β, hαβ⟩ _ (R.nonneg ⟨α₀, hα₀⟩ F hF) z
  have hU_nn : 0 ≤ R.U ⟨α + β, hαβ⟩ F z := R.nonneg ⟨α + β, hαβ⟩ F hF z
  have hmul : β * R.U ⟨α + β, hαβ⟩ (R.U ⟨α₀, hα₀⟩ F) z ≤
      (α + β - α₀) * R.U ⟨α + β, hαβ⟩ (R.U ⟨α₀, hα₀⟩ F) z :=
    mul_le_mul_of_nonneg_right (by linarith) hnonneg
  linarith

lemma supermedian_add {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)
    {α : ℝ} {h₁ h₂ : C(K, ℝ)} (h1 : supermedian R α h₁) (h2 : supermedian R α h₂) :
    supermedian R α (h₁ + h₂) := by
  intro β hβ hαβ z
  rw [map_add, ContinuousMap.add_apply, mul_add]
  exact add_le_add (h1 β hβ hαβ z) (h2 β hβ hαβ z)

lemma supermedian_smul {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)
    {α c : ℝ} (hc : 0 ≤ c) {h : C(K, ℝ)} (hh : supermedian R α h) :
    supermedian R α (c • h) := by
  intro β hβ hαβ z
  rw [map_smul, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left (hh β hβ hαβ z) hc
  linarith

lemma supermedian_inf {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)
    {α : ℝ} {h₁ h₂ : C(K, ℝ)} (h1 : supermedian R α h₁) (h2 : supermedian R α h₂) :
    supermedian R α (h₁ ⊓ h₂) := by
  intro β hβ hαβ z
  rw [ContinuousMap.inf_apply]
  refine le_min ?_ ?_
  · exact le_trans
      (mul_le_mul_of_nonneg_left (R.mono ⟨α + β, hαβ⟩ (fun w => min_le_left (h₁ w) (h₂ w)) z)
        (le_of_lt hβ))
      (h1 β hβ hαβ z)
  · exact le_trans
      (mul_le_mul_of_nonneg_left (R.mono ⟨α + β, hαβ⟩ (fun w => min_le_right (h₁ w) (h₂ w)) z)
        (le_of_lt hβ))
      (h2 β hβ hαβ z)

lemma supermedian_mono_param {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) {h : C(K, ℝ)} (hh_nn : ∀ z, 0 ≤ h z)
    (hh : supermedian R α₁ h) : supermedian R α₂ h := by
  intro β hβ hα₂β z
  have hα₁β : 0 < α₁ + β := by linarith
  have hle : R.U ⟨α₂ + β, hα₂β⟩ h z ≤ R.U ⟨α₁ + β, hα₁β⟩ h z :=
    R.antitone_of_nonneg (α := ⟨α₁ + β, hα₁β⟩) (β := ⟨α₂ + β, hα₂β⟩) (by linarith) hh_nn z
  exact le_trans (mul_le_mul_of_nonneg_left hle (le_of_lt hβ)) (hh β hβ hα₁β z)

/-- **Theorem 4.9, Supermedian Monotonicity (`paper/manuscript.md`, Section 4.3):**
If `h` is `α`-supermedian (`α ≥ 0`) and `0 < β₁ ≤ β₂`, then
`β₁ * U_{α + β₁} h(z) ≤ β₂ * U_{α + β₂} h(z)` for all `z ∈ K`. -/
theorem supermedian_monotone {K : Type*} [MetricSpace K] [CompactSpace K] (R : RayResolvent K)
    {α : ℝ} (hα : 0 ≤ α) {h : C(K, ℝ)} (hh : supermedian R α h)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (z : K) :
    β₁ * R.U ⟨α + β₁, by linarith⟩ h z ≤ β₂ * R.U ⟨α + β₂, by linarith⟩ h z := by
  have hα₁ : 0 < α + β₁ := by linarith
  have hα₂ : 0 < α + β₂ := by linarith
  have hres := congrFun (congrArg DFunLike.coe
    (congrArg (fun T => T h) (R.resolvent_id ⟨α + β₁, hα₁⟩ ⟨α + β₂, hα₂⟩))) z
  have hcomm := congrFun (congrArg DFunLike.coe
    (congrArg (fun T => T h) (R.comm ⟨α + β₁, hα₁⟩ ⟨α + β₂, hα₂⟩))) z
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at hres hcomm
  rw [hcomm] at hres
  have hmono : R.U ⟨α + β₂, hα₂⟩ (β₁ • R.U ⟨α + β₁, hα₁⟩ h) z ≤ R.U ⟨α + β₂, hα₂⟩ h z :=
    R.mono ⟨α + β₂, hα₂⟩ (fun w => hh β₁ hβ₁ hα₁ w) z
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at hmono
  have hmul : (β₂ - β₁) * (β₁ * R.U ⟨α + β₂, hα₂⟩ (R.U ⟨α + β₁, hα₁⟩ h) z) ≤
      (β₂ - β₁) * R.U ⟨α + β₂, hα₂⟩ h z :=
    mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hβ)
  have harg : (α + β₂) - (α + β₁) = β₂ - β₁ := by ring
  rw [harg] at hres
  have hstep : β₁ * R.U ⟨α + β₁, hα₁⟩ h z - β₁ * R.U ⟨α + β₂, hα₂⟩ h z =
      (β₂ - β₁) * (β₁ * R.U ⟨α + β₂, hα₂⟩ (R.U ⟨α + β₁, hα₁⟩ h) z) := by
    have := congrArg (fun x => β₁ * x) hres
    linarith
  linarith

/-- Syntax trees for the countable min-stable rational Ray cone `C₁`. -/
inductive C1Term : Type where
  | one : C1Term
  | res : PosRat → ℕ → C1Term
  | add : C1Term → C1Term → C1Term
  | smul : {q : ℚ // 0 ≤ q} → C1Term → C1Term
  | inf : C1Term → C1Term → C1Term

namespace C1Term

def depth : C1Term → ℕ
  | one => 0
  | res _ _ => 0
  | add t₁ t₂ => max t₁.depth t₂.depth + 1
  | smul _ t => t.depth + 1
  | inf t₁ t₂ => max t₁.depth t₂.depth + 1

private lemma countable_depth_le (d : ℕ) : ({t : C1Term | t.depth ≤ d}).Countable := by
  induction d with
  | zero =>
    have hsub : {t : C1Term | t.depth ≤ 0} ⊆
        ({C1Term.one} : Set C1Term) ∪ Set.range (fun p : PosRat × ℕ => C1Term.res p.1 p.2) := by
      intro t ht
      cases t with
      | one => exact Or.inl rfl
      | res r n => exact Or.inr ⟨(r, n), rfl⟩
      | add _ _ => simp [depth] at ht
      | smul _ _ => simp [depth] at ht
      | inf _ _ => simp [depth] at ht
    exact ((Set.countable_singleton _).union (Set.countable_range _)).mono hsub
  | succ d ih =>
    let S := {t : C1Term | t.depth ≤ d}
    have hsub : {t : C1Term | t.depth ≤ d + 1} ⊆
        S ∪ ((fun p : C1Term × C1Term => C1Term.add p.1 p.2) '' (S ×ˢ S)) ∪
        ((fun p : {q : ℚ // 0 ≤ q} × C1Term => C1Term.smul p.1 p.2) '' (Set.univ ×ˢ S)) ∪
        ((fun p : C1Term × C1Term => C1Term.inf p.1 p.2) '' (S ×ˢ S)) := by
      intro t ht
      cases t with
      | one => left; left; left; simp [S, depth]
      | res r n => left; left; left; simp [S, depth]
      | add t₁ t₂ =>
        simp only [mem_ofPred_eq, depth, Nat.add_le_add_iff_right, max_le_iff] at ht
        left; left; right; exact ⟨(t₁, t₂), ⟨ht.1, ht.2⟩, rfl⟩
      | smul q t =>
        simp only [mem_ofPred_eq, depth, Nat.add_le_add_iff_right] at ht
        left; right; exact ⟨(q, t), ⟨trivial, ht⟩, rfl⟩
      | inf t₁ t₂ =>
        simp only [mem_ofPred_eq, depth, Nat.add_le_add_iff_right, max_le_iff] at ht
        right; exact ⟨(t₁, t₂), ⟨ht.1, ht.2⟩, rfl⟩
    have hS2 : (S ×ˢ S).Countable := ih.prod ih
    have hqS : ((Set.univ : Set {q : ℚ // 0 ≤ q}) ×ˢ S).Countable :=
      (Set.to_countable Set.univ).prod ih
    exact (((ih.union (hS2.image _)).union (hqS.image _)).union (hS2.image _)).mono hsub

instance : Countable C1Term := by
  rw [← Set.countable_univ_iff]
  have huniv : (Set.univ : Set C1Term) = ⋃ d : ℕ, {t : C1Term | t.depth ≤ d} := by
    ext t; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]; exact ⟨t.depth, le_rfl⟩
  rw [huniv]
  exact Set.countable_iUnion countable_depth_le

/-- Evaluation of a `C1Term` as a continuous function on `K`. -/
noncomputable def eval {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RayResolvent K) (D_pos : ℕ → C(K, ℝ)) : C1Term → C(K, ℝ)
  | one => 1
  | res r n => R.U ⟨(r.val : ℝ), by exact_mod_cast r.2⟩ (D_pos n)
  | add t₁ t₂ => eval R D_pos t₁ + eval R D_pos t₂
  | smul q t => (q.val : ℝ) • eval R D_pos t
  | inf t₁ t₂ => eval R D_pos t₁ ⊓ eval R D_pos t₂

/-- Supermedian parameter `α_h ≥ 0` associated to a `C1Term`. -/
noncomputable def param : C1Term → ℝ
  | one => 0
  | res r _ => (r.val : ℝ)
  | add t₁ t₂ => max (param t₁) (param t₂)
  | smul _ t => param t
  | inf t₁ t₂ => max (param t₁) (param t₂)

lemma param_nonneg (t : C1Term) : 0 ≤ t.param := by
  induction t with
  | one => exact le_rfl
  | res r _ => exact le_of_lt (Rat.cast_pos.mpr r.2)
  | add _ _ ih1 ih2 => exact le_trans ih1 (le_max_left _ _)
  | smul _ _ ih => exact ih
  | inf _ _ ih1 ih2 => exact le_trans ih1 (le_max_left _ _)

lemma eval_nonneg {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RayResolvent K) (D_pos : ℕ → C(K, ℝ)) (hD : ∀ n z, 0 ≤ D_pos n z) (t : C1Term) (z : K) :
    0 ≤ t.eval R D_pos z := by
  induction t with
  | one => simp [eval]
  | res r n => exact R.nonneg ⟨(r.val : ℝ), by exact_mod_cast r.2⟩ (D_pos n) (hD n) z
  | add t₁ t₂ ih1 ih2 => exact add_nonneg ih1 ih2
  | smul q t ih =>
    have hq : (0 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast q.2
    exact mul_nonneg hq ih
  | inf t₁ t₂ ih1 ih2 => exact le_min ih1 ih2

lemma eval_supermedian {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RayResolvent K) (D_pos : ℕ → C(K, ℝ)) (hD : ∀ n z, 0 ≤ D_pos n z) (t : C1Term) :
    supermedian R t.param (t.eval R D_pos) := by
  induction t with
  | one => exact supermedian_one R le_rfl
  | res r n => exact supermedian_U R (Rat.cast_pos.mpr r.2) le_rfl (hD n)
  | add t₁ t₂ ih1 ih2 =>
    exact supermedian_add R
      (supermedian_mono_param R t₁.param_nonneg (le_max_left _ _) (eval_nonneg R D_pos hD t₁) ih1)
      (supermedian_mono_param R t₂.param_nonneg (le_max_right _ _) (eval_nonneg R D_pos hD t₂) ih2)
  | smul q t ih => exact supermedian_smul R (by exact_mod_cast q.2) ih
  | inf t₁ t₂ ih1 ih2 =>
    exact supermedian_inf R
      (supermedian_mono_param R t₁.param_nonneg (le_max_left _ _) (eval_nonneg R D_pos hD t₁) ih1)
      (supermedian_mono_param R t₂.param_nonneg (le_max_right _ _) (eval_nonneg R D_pos hD t₂) ih2)

end C1Term

/-- The rational Ray cone `C₁ = range (C1Term.eval R D_pos) ⊆ C(K, ℝ)`. -/
noncomputable def C1 {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RayResolvent K) (D_pos : ℕ → C(K, ℝ)) : Set C(K, ℝ) :=
  Set.range (C1Term.eval R D_pos)

/-- **Theorem 4.9, Lattice Stone–Weierstrass (`paper/manuscript.md`, Section 4.3):**
If `D_pos` is dense in `C₊(K)`, then `C₁ - C₁` is dense in `C(K, ℝ)`. -/
theorem C1_diff_dense {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RayResolvent K) (D_pos : ℕ → C(K, ℝ))
    (_hD_nn : ∀ n z, 0 ≤ D_pos n z)
    (hD_dense : ∀ (F : C(K, ℝ)), (∀ z, 0 ≤ F z) → ∀ ε > 0, ∃ n : ℕ, ‖F - D_pos n‖ < ε) :
    closure {F : C(K, ℝ) | ∃ h₁ ∈ C1 R D_pos, ∃ h₂ ∈ C1 R D_pos, F = h₁ - h₂} = Set.univ := by
  let L : Set C(K, ℝ) := {F : C(K, ℝ) | ∃ h₁ ∈ C1 R D_pos, ∃ h₂ ∈ C1 R D_pos, F = h₁ - h₂}
  let M : Set C(K, ℝ) := closure L
  have hM_closed : IsClosed M := isClosed_closure
  -- Algebraic & lattice closure properties of `L`.
  have h0_C1 : (0 : C(K, ℝ)) ∈ C1 R D_pos :=
    ⟨C1Term.smul ⟨0, le_rfl⟩ C1Term.one, by simp [C1Term.eval]⟩
  have h1_C1 : (1 : C(K, ℝ)) ∈ C1 R D_pos := ⟨C1Term.one, rfl⟩
  have hC1_add : ∀ {a b : C(K, ℝ)}, a ∈ C1 R D_pos → b ∈ C1 R D_pos → a + b ∈ C1 R D_pos := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩; exact ⟨C1Term.add t₁ t₂, rfl⟩
  have hC1_inf : ∀ {a b : C(K, ℝ)}, a ∈ C1 R D_pos → b ∈ C1 R D_pos → a ⊓ b ∈ C1 R D_pos := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩; exact ⟨C1Term.inf t₁ t₂, rfl⟩
  have hC1_smul : ∀ {q : ℚ}, 0 ≤ q → ∀ {a : C(K, ℝ)}, a ∈ C1 R D_pos → (q : ℝ) • a ∈ C1 R D_pos := by
    rintro q hq _ ⟨t, rfl⟩; exact ⟨C1Term.smul ⟨q, hq⟩ t, rfl⟩
  have hL_one : (1 : C(K, ℝ)) ∈ L := ⟨1, h1_C1, 0, h0_C1, by simp⟩
  have hL_neg : ∀ {f : C(K, ℝ)}, f ∈ L → -f ∈ L := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, by abel⟩
  have hL_add : ∀ {f g : C(K, ℝ)}, f ∈ L → g ∈ L → f + g ∈ L := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    exact ⟨a₁ + a₂, hC1_add ha₁ ha₂, b₁ + b₂, hC1_add hb₁ hb₂, by abel⟩
  have hL_smul_rat : ∀ (q : ℚ) {f : C(K, ℝ)}, f ∈ L → (q : ℝ) • f ∈ L := by
    rintro q _ ⟨a, ha, b, hb, rfl⟩
    rcases le_total 0 q with hq | hq
    · exact ⟨(q : ℝ) • a, hC1_smul hq ha, (q : ℝ) • b, hC1_smul hq hb, by rw [smul_sub]⟩
    · have hnq : 0 ≤ -q := neg_nonneg.mpr hq
      refine ⟨((-q : ℚ) : ℝ) • b, hC1_smul hnq hb, ((-q : ℚ) : ℝ) • a, hC1_smul hnq ha, ?_⟩
      ext z; simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, Rat.cast_neg, smul_eq_mul]; ring
  have hL_inf : ∀ {f g : C(K, ℝ)}, f ∈ L → g ∈ L → f ⊓ g ∈ L := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    refine ⟨(a₁ + b₂) ⊓ (a₂ + b₁), hC1_inf (hC1_add ha₁ hb₂) (hC1_add ha₂ hb₁),
      b₁ + b₂, hC1_add hb₁ hb₂, ?_⟩
    ext z
    simp only [ContinuousMap.inf_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply]
    rcases le_total (a₁ z - b₁ z) (a₂ z - b₂ z) with h1 | h1 <;>
      rcases le_total (a₁ z + b₂ z) (a₂ z + b₁ z) with h2 | h2 <;>
      simp [h1, h2] <;> linarith
  have hL_sup : ∀ {f g : C(K, ℝ)}, f ∈ L → g ∈ L → f ⊔ g ∈ L := by
    intro f g hf hg
    have heq : f ⊔ g = -((-f) ⊓ (-g)) := by
      ext z; simp only [ContinuousMap.sup_apply, ContinuousMap.neg_apply, ContinuousMap.inf_apply]
      rcases le_total (f z) (g z) with h | h <;>
        simp [h]
    rw [heq]; exact hL_neg (hL_inf (hL_neg hf) (hL_neg hg))
  -- Lift closure properties to `M = closure L`.
  have hM_one : (1 : C(K, ℝ)) ∈ M := subset_closure hL_one
  have hM_add : ∀ {f g : C(K, ℝ)}, f ∈ M → g ∈ M → f + g ∈ M := by
    intro f g hf hg
    have h := image_closure_subset_closure_image (f := fun p : C(K, ℝ) × C(K, ℝ) => p.1 + p.2)
      (s := L ×ˢ L) continuous_add
    have hmem : (f, g) ∈ closure (L ×ˢ L) := by rw [closure_prod_eq]; exact ⟨hf, hg⟩
    exact closure_mono (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hL_add ha hb) (h ⟨(f, g), hmem, rfl⟩)
  have hM_smul : ∀ (c : ℝ) {f : C(K, ℝ)}, f ∈ M → c • f ∈ M := by
    intro c f hf
    have hc_cl : c ∈ closure (Set.range (fun q : ℚ => (q : ℝ))) :=
      Rat.denseRange_cast c
    have h := image_closure_subset_closure_image (f := fun p : ℝ × C(K, ℝ) => p.1 • p.2)
      (s := (Set.range (fun q : ℚ => (q : ℝ))) ×ˢ L) continuous_smul
    have hmem : (c, f) ∈ closure ((Set.range (fun q : ℚ => (q : ℝ))) ×ˢ L) := by
      rw [closure_prod_eq]; exact ⟨hc_cl, hf⟩
    exact closure_mono (by rintro _ ⟨⟨_, g⟩, ⟨⟨q, rfl⟩, hg⟩, rfl⟩; exact hL_smul_rat q hg)
      (h ⟨(c, f), hmem, rfl⟩)
  have hM_sub : ∀ {f g : C(K, ℝ)}, f ∈ M → g ∈ M → f - g ∈ M := by
    intro f g hf hg
    rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
    exact hM_add hf (hM_smul (-1) hg)
  have hM_inf : ∀ {f g : C(K, ℝ)}, f ∈ M → g ∈ M → f ⊓ g ∈ M := by
    intro f g hf hg
    have hcont_inf : Continuous (fun p : C(K, ℝ) × C(K, ℝ) => p.1 ⊓ p.2) := by
      rw [Metric.continuous_iff]
      intro ⟨f₁, f₂⟩ ε hε
      refine ⟨ε, hε, fun ⟨g₁, g₂⟩ hlt => ?_⟩
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro z
      rw [ContinuousMap.sub_apply, ContinuousMap.inf_apply, ContinuousMap.inf_apply, Real.norm_eq_abs]
      have h1 : |g₁ z - f₁ z| < ε := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (g₁ - f₁) z)
        (by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hlt)
      have h2 : |g₂ z - f₂ z| < ε := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (g₂ - f₂) z)
        (by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hlt)
      rcases le_total (g₁ z) (g₂ z) with hg' | hg' <;> rcases le_total (f₁ z) (f₂ z) with hf' | hf' <;>
        simp only [min_eq_left, min_eq_right, hg', hf'] <;> rw [abs_lt] at h1 h2 ⊢ <;> constructor <;> linarith
    have h := image_closure_subset_closure_image (f := fun p : C(K, ℝ) × C(K, ℝ) => p.1 ⊓ p.2)
      (s := L ×ˢ L) hcont_inf
    have hmem : (f, g) ∈ closure (L ×ˢ L) := by rw [closure_prod_eq]; exact ⟨hf, hg⟩
    exact closure_mono (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hL_inf ha hb) (h ⟨(f, g), hmem, rfl⟩)
  have hM_sup : ∀ {f g : C(K, ℝ)}, f ∈ M → g ∈ M → f ⊔ g ∈ M := by
    intro f g hf hg
    have hcont_sup : Continuous (fun p : C(K, ℝ) × C(K, ℝ) => p.1 ⊔ p.2) := by
      rw [Metric.continuous_iff]
      intro ⟨f₁, f₂⟩ ε hε
      refine ⟨ε, hε, fun ⟨g₁, g₂⟩ hlt => ?_⟩
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro z
      rw [ContinuousMap.sub_apply, ContinuousMap.sup_apply, ContinuousMap.sup_apply, Real.norm_eq_abs]
      have h1 : |g₁ z - f₁ z| < ε := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (g₁ - f₁) z)
        (by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hlt)
      have h2 : |g₂ z - f₂ z| < ε := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (g₂ - f₂) z)
        (by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hlt)
      rcases le_total (g₁ z) (g₂ z) with hg' | hg' <;> rcases le_total (f₁ z) (f₂ z) with hf' | hf' <;>
        simp only [max_eq_left, max_eq_right, hg', hf'] <;> rw [abs_lt] at h1 h2 ⊢ <;> constructor <;> linarith
    have h := image_closure_subset_closure_image (f := fun p : C(K, ℝ) × C(K, ℝ) => p.1 ⊔ p.2)
      (s := L ×ˢ L) hcont_sup
    have hmem : (f, g) ∈ closure (L ×ˢ L) := by rw [closure_prod_eq]; exact ⟨hf, hg⟩
    exact closure_mono (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hL_sup ha hb) (h ⟨(f, g), hmem, rfl⟩)
  -- `M` separates points of `K`.
  have hM_sep : ∀ x y : K, x ≠ y → ∃ h ∈ M, h x ≠ h y := by
    intro x y hxy
    have hex : ∃ (α : PosReal) (F : C(K, ℝ)), R.U α F x ≠ R.U α F y := by
      by_contra hall; push Not at hall; exact hxy (R.separates_points x y hall)
    obtain ⟨α, F, hne⟩ := hex
    -- Decompose `F = F⁺ - F⁻` to get a non-negative `G` with `R.U α G x ≠ R.U α G y`.
    let Fpos : C(K, ℝ) := F ⊔ 0
    let Fneg : C(K, ℝ) := (-F) ⊔ 0
    have hF_eq : F = Fpos - Fneg := by
      ext z; simp only [Fpos, Fneg, ContinuousMap.sub_apply, ContinuousMap.sup_apply,
        ContinuousMap.neg_apply, ContinuousMap.zero_apply]
      rcases le_total 0 (F z) with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr]
    have hex_nn : ∃ G : C(K, ℝ), (∀ z, 0 ≤ G z) ∧ R.U α G x ≠ R.U α G y := by
      by_cases h1 : R.U α Fpos x ≠ R.U α Fpos y
      · exact ⟨Fpos, fun z => le_max_right _ _, h1⟩
      · push Not at h1
        refine ⟨Fneg, fun z => le_max_right _ _, fun h2 => hne ?_⟩
        rw [hF_eq, map_sub, ContinuousMap.sub_apply, ContinuousMap.sub_apply, h1, h2]
    obtain ⟨G, hG_nn, hG_ne⟩ := hex_nn
    let δ : ℝ := |R.U α G x - R.U α G y|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hG_ne)
    -- Approximate `α` by `r : PosRat` so `|R.U r G x - R.U r G y| > δ / 2`.
    have hex_r : ∃ r : PosRat, δ / 2 < |R.U ⟨(r.val : ℝ), by exact_mod_cast r.2⟩ G x -
        R.U ⟨(r.val : ℝ), by exact_mod_cast r.2⟩ G y| := by
      let η : ℝ := min (α.val / 2) (δ * α.val ^ 2 / (8 * (‖G‖ + 1)))
      have hη_pos : 0 < η := lt_min (half_pos α.2) (div_pos (mul_pos hδ_pos (sq_pos_of_pos α.2)) (by positivity))
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right α.val hη_pos)
      have hr_pos : 0 < r := by exact_mod_cast lt_trans α.2 hr1
      let r' : PosReal := ⟨(r : ℝ), by exact_mod_cast hr_pos⟩
      have hlip := R.lip α r'
      have hdiff_norm : ‖R.U α G - R.U r' G‖ ≤ δ / 8 := by
        have h1 : ‖R.U α G - R.U r' G‖ ≤ ‖R.U α - R.U r'‖ * ‖G‖ := by
          simpa [sub_apply] using ContinuousLinearMap.le_opNorm (R.U α - R.U r') G
        have hr_ge : α.val ≤ r'.val := le_of_lt hr1
        have hprod : α.val ^ 2 ≤ α.val * r'.val := by nlinarith [α.2]
        have habs_le : |r'.val - α.val| ≤ δ * α.val ^ 2 / (8 * (‖G‖ + 1)) := by
          rw [abs_of_pos (by linarith : 0 < r'.val - α.val)]
          exact le_trans (by linarith [hr2]) (min_le_right _ _)
        have h2 : |r'.val - α.val| / (α.val * r'.val) ≤ δ / (8 * (‖G‖ + 1)) := by
          calc |r'.val - α.val| / (α.val * r'.val)
              ≤ |r'.val - α.val| / α.val ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos α.2) hprod
            _ ≤ (δ * α.val ^ 2 / (8 * (‖G‖ + 1))) / α.val ^ 2 :=
                div_le_div_of_nonneg_right habs_le (sq_nonneg α.val)
            _ = δ / (8 * (‖G‖ + 1)) := by field_simp [α.2.ne']
        have h3 : (δ / (8 * (‖G‖ + 1))) * ‖G‖ ≤ δ / 8 := by
          have hG_lt : ‖G‖ ≤ ‖G‖ + 1 := by linarith
          calc (δ / (8 * (‖G‖ + 1))) * ‖G‖
              ≤ (δ / (8 * (‖G‖ + 1))) * (‖G‖ + 1) :=
                mul_le_mul_of_nonneg_left hG_lt (by positivity)
            _ = δ / 8 := by field_simp [show (‖G‖ + 1) ≠ 0 by positivity]
        exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right (le_trans hlip h2) (norm_nonneg G)) h3)
      have hx_err : |R.U α G x - R.U r' G x| ≤ δ / 8 :=
        le_trans (ContinuousMap.norm_coe_le_norm (R.U α G - R.U r' G) x) hdiff_norm
      have hy_err : |R.U α G y - R.U r' G y| ≤ δ / 8 :=
        le_trans (ContinuousMap.norm_coe_le_norm (R.U α G - R.U r' G) y) hdiff_norm
      refine ⟨⟨r, hr_pos⟩, ?_⟩
      have htri : |R.U α G x - R.U α G y| ≤
          |R.U α G x - R.U r' G x| + |R.U r' G x - R.U r' G y| + |R.U r' G y - R.U α G y| := by
        have h1 := abs_sub_le (R.U α G x) (R.U r' G x) (R.U α G y)
        have h2 := abs_sub_le (R.U r' G x) (R.U r' G y) (R.U α G y)
        linarith
      rw [abs_sub_comm (R.U r' G y)] at htri
      have hδ_eq : δ = |R.U α G x - R.U α G y| := rfl
      rw [← hδ_eq] at htri
      change δ / 2 < |R.U r' G x - R.U r' G y|
      linarith [hδ_pos]
    obtain ⟨r, hr⟩ := hex_r
    let r' : PosReal := ⟨(r.val : ℝ), by exact_mod_cast r.2⟩
    -- Approximate `G` by `D_pos n` using `hD_dense`.
    obtain ⟨n, hn⟩ := hD_dense G hG_nn (δ * r'.val / 8) (div_pos (mul_pos hδ_pos r'.2) (by norm_num))
    have hdiff_n : ‖R.U r' G - R.U r' (D_pos n)‖ < δ / 8 := by
      calc ‖R.U r' G - R.U r' (D_pos n)‖
          = ‖R.U r' (G - D_pos n)‖ := by rw [map_sub]
        _ ≤ ‖R.U r'‖ * ‖G - D_pos n‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ r'.val⁻¹ * ‖G - D_pos n‖ := mul_le_mul_of_nonneg_right (R.norm_le r') (norm_nonneg _)
        _ < r'.val⁻¹ * (δ * r'.val / 8) := mul_lt_mul_of_pos_left hn (inv_pos.mpr r'.2)
        _ = δ / 8 := by field_simp [r'.2.ne']
    have hx_err : |R.U r' G x - R.U r' (D_pos n) x| < δ / 8 :=
      lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (R.U r' G - R.U r' (D_pos n)) x) hdiff_n
    have hy_err : |R.U r' G y - R.U r' (D_pos n) y| < δ / 8 :=
      lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (R.U r' G - R.U r' (D_pos n)) y) hdiff_n
    refine ⟨R.U r' (D_pos n), subset_closure ⟨R.U r' (D_pos n), ⟨C1Term.res r n, rfl⟩, 0, h0_C1, by simp⟩, ?_⟩
    intro heq
    have htri : |R.U r' G x - R.U r' G y| ≤
        |R.U r' G x - R.U r' (D_pos n) x| + |R.U r' (D_pos n) x - R.U r' (D_pos n) y| +
        |R.U r' (D_pos n) y - R.U r' G y| := by
      have h1 := abs_sub_le (R.U r' G x) (R.U r' (D_pos n) x) (R.U r' G y)
      have h2 := abs_sub_le (R.U r' (D_pos n) x) (R.U r' (D_pos n) y) (R.U r' G y)
      linarith
    have hzero : |R.U r' (D_pos n) x - R.U r' (D_pos n) y| = 0 := by rw [heq, sub_self, abs_zero]
    rw [hzero, abs_sub_comm (R.U r' (D_pos n) y)] at htri
    change δ / 2 < |R.U r' G x - R.U r' G y| at hr
    have hsum_lt : |R.U r' G x - R.U r' (D_pos n) x| + 0 + |R.U r' G y - R.U r' (D_pos n) y| < δ / 4 := by
      linarith only [hx_err, hy_err]
    have hlt : |R.U r' G x - R.U r' G y| < δ / 4 := lt_of_le_of_lt htri hsum_lt
    linarith only [hδ_pos, hr, hlt]
  -- Kakutani–Stone lattice Stone–Weierstrass: `M = Set.univ`.
  ext f
  simp only [mem_univ, iff_true]
  by_cases hK : IsEmpty K
  · have hf0 : f = 0 := by ext z; exact hK.elim z
    rw [hf0]; exact subset_closure ⟨0, h0_C1, 0, h0_C1, by simp⟩
  rw [not_isEmpty_iff] at hK
  -- It suffices to show `∀ ε > 0, ∃ g ∈ M, ‖g - f‖ ≤ ε`.
  suffices h_cl : f ∈ closure M by
    rwa [hM_closed.closure_eq] at h_cl
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Two-point interpolation in `M`.
  have hinterp : ∀ x y : K, ∃ g ∈ M, g x = f x ∧ g y = f y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨f x • (1 : C(K, ℝ)), hM_smul (f x) hM_one, by simp, by simp⟩
    · obtain ⟨h, hhM, hh_ne⟩ := hM_sep x y hxy
      let c : ℝ := (f y - f x) / (h y - h x)
      let g : C(K, ℝ) := f x • (1 : C(K, ℝ)) + c • (h - h x • (1 : C(K, ℝ)))
      refine ⟨g, hM_add (hM_smul _ hM_one) (hM_smul _ (hM_sub hhM (hM_smul _ hM_one))), ?_, ?_⟩
      · simp [g]
      · simp only [g, c, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          ContinuousMap.sub_apply, smul_eq_mul, mul_one]
        have hne' : h y - h x ≠ 0 := sub_ne_zero.mpr (Ne.symm hh_ne)
        field_simp [hne']; ring
  -- Step 1: For each `x`, build `g_x ∈ M` with `g_x x = f x` and `∀ z, g_x z < f z + ε / 2`.
  have hex_gx : ∀ x : K, ∃ g ∈ M, g x = f x ∧ ∀ z : K, g z < f z + ε / 2 := by
    intro x
    let g_y : K → C(K, ℝ) := fun y => Classical.choose (hinterp x y)
    have hg_M : ∀ y, g_y y ∈ M := fun y => (Classical.choose_spec (hinterp x y)).1
    have hg_x : ∀ y, g_y y x = f x := fun y => (Classical.choose_spec (hinterp x y)).2.1
    have hg_y : ∀ y, g_y y y = f y := fun y => (Classical.choose_spec (hinterp x y)).2.2
    let U : K → Set K := fun y => {z : K | g_y y z < f z + ε / 2}
    have hU_open : ∀ y, IsOpen (U y) := fun y =>
      isOpen_lt (g_y y).continuous (f.continuous.add continuous_const)
    have hU_cov : (Set.univ : Set K) ⊆ ⋃ y : K, U y := by
      intro y _; exact mem_iUnion.mpr ⟨y, by dsimp [U]; rw [hg_y y]; linarith⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
    have hs_ne : s.Nonempty := by
      obtain ⟨z₀⟩ := hK
      have hz₀ := hs (mem_univ z₀)
      simp only [mem_iUnion] at hz₀
      obtain ⟨y, hy, _⟩ := hz₀
      exact ⟨y, hy⟩
    let gx : C(K, ℝ) := s.inf' hs_ne g_y
    have hgx_M : gx ∈ M := by
      refine Finset.inf'_induction (p := fun a => a ∈ M) hs_ne g_y (fun _ ha _ hb => hM_inf ha hb)
        (fun y _ => hg_M y)
    have hgx_x : gx x = f x := by
      change (s.inf' hs_ne g_y) x = f x
      have heval : (s.inf' hs_ne g_y) x = s.inf' hs_ne (fun y => g_y y x) := by
        have h_inf_eval : ∀ (t : Finset K) (ht : t.Nonempty),
            (t.inf' ht g_y) x = t.inf' ht (fun y => g_y y x) := by
          intro t ht
          induction ht using Finset.Nonempty.cons_induction with
          | singleton y => simp
          | cons y u hyu hu ih =>
            rw [Finset.inf'_cons hu g_y, ContinuousMap.inf_apply, ih, Finset.inf'_cons hu]
        exact h_inf_eval s hs_ne
      rw [heval]
      apply le_antisymm
      · obtain ⟨y₀, hy₀⟩ := hs_ne
        exact le_trans (Finset.inf'_le (fun y => g_y y x) hy₀) (le_of_eq (hg_x y₀))
      · exact Finset.le_inf' hs_ne _ (fun y _ => le_of_eq (hg_x y).symm)
    have hgx_lt : ∀ z : K, gx z < f z + ε / 2 := by
      intro z
      have hz := hs (mem_univ z)
      simp only [mem_iUnion] at hz
      obtain ⟨y, hy, hyz⟩ := hz
      have hle : gx z ≤ g_y y z := by
        have h1 : gx ≤ g_y y := Finset.inf'_le g_y hy
        exact h1 z
      exact lt_of_le_of_lt hle hyz
    exact ⟨gx, hgx_M, hgx_x, hgx_lt⟩
  -- Step 2: Take a finite supremum over `x` to get `g ∈ M` with `∀ z, f z - ε / 2 < g z < f z + ε / 2`.
  let gx : K → C(K, ℝ) := fun x => Classical.choose (hex_gx x)
  have hgx_M : ∀ x, gx x ∈ M := fun x => (Classical.choose_spec (hex_gx x)).1
  have hgx_x : ∀ x, gx x x = f x := fun x => (Classical.choose_spec (hex_gx x)).2.1
  have hgx_lt : ∀ x z, gx x z < f z + ε / 2 := fun x => (Classical.choose_spec (hex_gx x)).2.2
  let V : K → Set K := fun x => {z : K | f z - ε / 2 < gx x z}
  have hV_open : ∀ x, IsOpen (V x) := fun x =>
    isOpen_lt (f.continuous.sub continuous_const) (gx x).continuous
  have hV_cov : (Set.univ : Set K) ⊆ ⋃ x : K, V x := by
    intro x _; exact mem_iUnion.mpr ⟨x, by dsimp [V]; rw [hgx_x x]; linarith⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open hV_cov
  have ht_ne : t.Nonempty := by
    obtain ⟨z₀⟩ := hK
    have hz₀ := ht (mem_univ z₀)
    simp only [mem_iUnion] at hz₀
    obtain ⟨x, hx, _⟩ := hz₀
    exact ⟨x, hx⟩
  let g : C(K, ℝ) := t.sup' ht_ne gx
  have hg_M : g ∈ M :=
    Finset.sup'_induction (p := fun a => a ∈ M) ht_ne gx (fun _ ha _ hb => hM_sup ha hb)
      (fun x _ => hgx_M x)
  have hdist_le : dist f g ≤ ε / 2 := by
    rw [dist_eq_norm, ContinuousMap.norm_le _ (by linarith)]
    intro z
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_le]
    have hgt : f z - ε / 2 < g z := by
      have hz := ht (mem_univ z)
      simp only [mem_iUnion] at hz
      obtain ⟨x, hx, hxz⟩ := hz
      dsimp [V] at hxz
      have hle : gx x z ≤ g z := (Finset.le_sup' gx hx) z
      linarith
    have hlt : g z ≤ f z + ε / 2 := by
      have hsup_eq : g z = t.sup' ht_ne (fun x => gx x z) := by
        have h_sup_eval : ∀ (s : Finset K) (hs : s.Nonempty),
            (s.sup' hs gx) z = s.sup' hs (fun x => gx x z) := by
          intro s hs
          induction hs using Finset.Nonempty.cons_induction with
          | singleton x => simp
          | cons x u hxu hu ih =>
            rw [Finset.sup'_cons hu gx, ContinuousMap.sup_apply, ih, Finset.sup'_cons hu]
        exact h_sup_eval t ht_ne
      rw [hsup_eq]
      exact Finset.sup'_le ht_ne _ (fun x _ => le_of_lt (hgx_lt x z))
    constructor <;> linarith
  exact ⟨g, hg_M, lt_of_le_of_lt hdist_le (by linarith)⟩

/-- The non-branching set `K₀ = {z ∈ K | P₀(z, ·) = δ_z}` of a Ray semigroup. -/
def nonBranchingSet {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R) : Set K :=
  {z : K | ∀ F : C(K, ℝ), S.op 0 F z = F z}

/-- **Theorem 4.9(a) (`paper/manuscript.md`, Section 4.3):**
The non-branching set `K₀` is a `G_δ` subset of the compact metric space `K`. -/
theorem K0_isGδ {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R)
    (D_pos : ℕ → C(K, ℝ)) (hD_nn : ∀ n z, 0 ≤ D_pos n z)
    (hD_dense : ∀ (F : C(K, ℝ)), (∀ z, 0 ≤ F z) → ∀ ε > 0, ∃ n : ℕ, ‖F - D_pos n‖ < ε) :
    IsGδ (nonBranchingSet S) := by
  -- Step 1: For every `t : C1Term`, `S.op 0 (t.eval R D_pos) z ≤ t.eval R D_pos z` and the approximating
  -- sequence `f_n z = (n+1) * U_{α + n + 1} h z` increases monotonically to `S.op 0 h z`.
  have hle_P0 : ∀ (t : C1Term) (z : K), S.op 0 (t.eval R D_pos) z ≤ t.eval R D_pos z := by
    intro t z
    have hlim := S.tendsto_P0_of_shift t.param_nonneg (t.eval R D_pos) z
    exact le_of_tendsto' hlim (fun n =>
      t.eval_supermedian R D_pos hD_nn ((n : ℝ) + 1) (by positivity)
        (by linarith [t.param_nonneg]) z)
  have hopen_term : ∀ (t : C1Term) (k : ℕ),
      IsOpen {z : K | t.eval R D_pos z - S.op 0 (t.eval R D_pos) z < 1 / ((k : ℝ) + 1)} := by
    intro t k
    have heq : {z : K | t.eval R D_pos z - S.op 0 (t.eval R D_pos) z < 1 / ((k : ℝ) + 1)} =
        ⋃ n : ℕ, {z : K | t.eval R D_pos z -
          ((n : ℝ) + 1) * R.U ⟨t.param + ((n : ℝ) + 1), by linarith [t.param_nonneg]⟩
            (t.eval R D_pos) z < 1 / ((k : ℝ) + 1)} := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion]
      have hlim := S.tendsto_P0_of_shift t.param_nonneg (t.eval R D_pos) z
      have hmono : Monotone (fun n : ℕ =>
          ((n : ℝ) + 1) * R.U ⟨t.param + ((n : ℝ) + 1), by linarith [t.param_nonneg]⟩
            (t.eval R D_pos) z) := by
        intro m n hmn
        exact supermedian_monotone R t.param_nonneg (t.eval_supermedian R D_pos hD_nn)
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) z
      constructor
      · intro hlt
        have hev := hlim.eventually (lt_mem_nhds (by linarith :
          t.eval R D_pos z - 1 / ((k : ℝ) + 1) < S.op 0 (t.eval R D_pos) z))
        obtain ⟨n, hn⟩ := hev.exists
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hle : ((n : ℝ) + 1) * R.U ⟨t.param + ((n : ℝ) + 1), by linarith [t.param_nonneg]⟩
            (t.eval R D_pos) z ≤ S.op 0 (t.eval R D_pos) z :=
          ge_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun m hm => hmono hm⟩)
        linarith
    rw [heq]
    refine isOpen_iUnion (fun n => ?_)
    exact isOpen_lt
      ((t.eval R D_pos).continuous.sub
        (continuous_const.mul
          (R.U ⟨t.param + ((n : ℝ) + 1), by linarith [t.param_nonneg]⟩ (t.eval R D_pos)).continuous))
      continuous_const
  -- Step 2: `nonBranchingSet S = ⋂ t : C1Term, ⋂ k : ℕ, {z | t.eval z - P₀(t.eval) z < 1/(k+1)}`.
  have hK0_eq : nonBranchingSet S =
      ⋂ p : C1Term × ℕ,
        {z : K | p.1.eval R D_pos z - S.op 0 (p.1.eval R D_pos) z < 1 / ((p.2 : ℝ) + 1)} := by
    ext z
    simp only [nonBranchingSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hz ⟨t, k⟩
      rw [hz (t.eval R D_pos), sub_self]; positivity
    · intro hz F
      have hC1_eq : ∀ t : C1Term, S.op 0 (t.eval R D_pos) z = t.eval R D_pos z := by
        intro t
        have h1 := hle_P0 t z
        have h2 : t.eval R D_pos z - S.op 0 (t.eval R D_pos) z ≤ 0 := by
          refine le_of_forall_pos_le_add ?_
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          linarith [hz (t, k)]
        linarith
      -- Extend from `C₁` to `C₁ - C₁`, then by continuity to `closure (C₁ - C₁) = Set.univ`.
      let L : Set C(K, ℝ) := {G : C(K, ℝ) | ∃ h₁ ∈ C1 R D_pos, ∃ h₂ ∈ C1 R D_pos, G = h₁ - h₂}
      have hL_eq : ∀ G ∈ L, S.op 0 G z = G z := by
        rintro _ ⟨_, ⟨t₁, rfl⟩, _, ⟨t₂, rfl⟩, rfl⟩
        have := S.isProb 0 z
        unfold RaySemigroupOn.op
        simp only [ContinuousMap.sub_apply]
        rw [integral_sub
          ((t₁.eval R D_pos).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((t₂.eval R D_pos).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        change S.op 0 (t₁.eval R D_pos) z - S.op 0 (t₂.eval R D_pos) z = t₁.eval R D_pos z - t₂.eval R D_pos z
        rw [hC1_eq t₁, hC1_eq t₂]
      have hF_cl : F ∈ closure L := by
        rw [C1_diff_dense R D_pos hD_nn hD_dense]; exact mem_univ F
      rw [Metric.mem_closure_iff] at hF_cl
      have hdiff_zero : ∀ ε : ℝ, 0 < ε → |S.op 0 F z - F z| < ε := by
        intro ε hε
        obtain ⟨G, hGL, hFG⟩ := hF_cl (ε / 2) (half_pos hε)
        have hFG_norm : ‖F - G‖ < ε / 2 := by rwa [dist_eq_norm] at hFG
        have := S.isProb 0 z
        have h1 : |S.op 0 F z - S.op 0 G z| ≤ ‖F - G‖ := by
          have heq : S.op 0 F z - S.op 0 G z = S.op 0 (F - G) z := by
            unfold RaySemigroupOn.op
            simp only [ContinuousMap.sub_apply]
            rw [integral_sub
              (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
          rw [heq]; exact S.abs_op_le 0 (F - G) z
        have h2 : |F z - G z| ≤ ‖F - G‖ := ContinuousMap.norm_coe_le_norm (F - G) z
        rw [← hL_eq G hGL] at h2
        have htri := abs_sub_le (S.op 0 F z) (S.op 0 G z) (F z)
        rw [abs_sub_comm (S.op 0 G z) (F z)] at htri
        linarith
      by_contra hne
      have hpos : 0 < |S.op 0 F z - F z| := abs_pos.mpr (sub_ne_zero.mpr hne)
      exact lt_irrefl _ (hdiff_zero _ hpos)
  rw [hK0_eq]
  exact IsGδ.iInter_of_isOpen (fun p => hopen_term p.1 p.2)

/-- **Theorem 4.9(a), Polish Space Corollary (`paper/manuscript.md`, Section 4.3):**
As a `G_δ` subset of the compact metric space `K`, `K₀` is a Polish space. -/
theorem K0_polishSpace {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R)
    (D_pos : ℕ → C(K, ℝ)) (hD_nn : ∀ n z, 0 ≤ D_pos n z)
    (hD_dense : ∀ (F : C(K, ℝ)), (∀ z, 0 ≤ F z) → ∀ ε > 0, ∃ n : ℕ, ‖F - D_pos n‖ < ε) :
    PolishSpace (nonBranchingSet S) :=
  (K0_isGδ S D_pos hD_nn hD_dense).polishSpace

/-- **Theorem 4.9(c) (`paper/manuscript.md`, Section 4.3):**
For every `z ∈ K` and `t ≥ 0`, `P₀(z, K₀) = 1` and `P_t(z, K₀) = 1`. -/
theorem P0_K0_eq_one {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R)
    (D_pos : ℕ → C(K, ℝ)) (hD_nn : ∀ n z, 0 ≤ D_pos n z)
    (hD_dense : ∀ (F : C(K, ℝ)), (∀ z, 0 ≤ F z) → ∀ ε > 0, ∃ n : ℕ, ‖F - D_pos n‖ < ε) :
    (∀ z : K, S.P 0 z (nonBranchingSet S) = 1) ∧
    (∀ (t : ℝ≥0) (z : K), S.P t z (nonBranchingSet S) = 1) := by
  have hK0_meas : MeasurableSet (nonBranchingSet S) :=
    (K0_isGδ S D_pos hD_nn hD_dense).measurableSet
  have hP0_one : ∀ z : K, S.P 0 z (nonBranchingSet S) = 1 := by
    intro z
    have := S.isProb 0 z
    -- For each `t : C1Term`, `t.eval y - P₀(t.eval) y = 0` for `(P 0 z)`-a.e. `y`.
    have hae_term : ∀ t : C1Term, ∀ᵐ y ∂(S.P 0 z), S.op 0 (t.eval R D_pos) y = t.eval R D_pos y := by
      intro t
      have hnonneg : ∀ᵐ y ∂(S.P 0 z), 0 ≤ t.eval R D_pos y - S.op 0 (t.eval R D_pos) y := by
        refine Eventually.of_forall (fun y => ?_)
        have hlim := S.tendsto_P0_of_shift t.param_nonneg (t.eval R D_pos) y
        have hle := le_of_tendsto' hlim (fun n =>
          t.eval_supermedian R D_pos hD_nn ((n : ℝ) + 1) (by positivity)
            (by linarith [t.param_nonneg]) y)
        linarith
      have hint_h : Integrable (fun y => t.eval R D_pos y) (S.P 0 z) :=
        (t.eval R D_pos).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hP0 := S.P0_idempotent (t.eval R D_pos) z
      have hint_diff : Integrable (fun y => t.eval R D_pos y - S.op 0 (t.eval R D_pos) y) (S.P 0 z) :=
        hint_h.sub hP0.1
      have hint_zero : ∫ y, (t.eval R D_pos y - S.op 0 (t.eval R D_pos) y) ∂(S.P 0 z) = 0 := by
        dsimp only [RaySemigroupOn.op]
        rw [integral_sub hint_h hP0.1, hP0.2, sub_self]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_diff).mp hint_zero
      filter_upwards [hae0] with y hy
      have : t.eval R D_pos y - S.op 0 (t.eval R D_pos) y = 0 := hy
      linarith
    have hae_all : ∀ᵐ y ∂(S.P 0 z), y ∈ nonBranchingSet S := by
      filter_upwards [ae_all_iff.mpr hae_term] with y hy
      intro F
      let L : Set C(K, ℝ) := {G : C(K, ℝ) | ∃ h₁ ∈ C1 R D_pos, ∃ h₂ ∈ C1 R D_pos, G = h₁ - h₂}
      have hL_eq : ∀ G ∈ L, S.op 0 G y = G y := by
        rintro _ ⟨_, ⟨t₁, rfl⟩, _, ⟨t₂, rfl⟩, rfl⟩
        have := S.isProb 0 y
        unfold RaySemigroupOn.op
        simp only [ContinuousMap.sub_apply]
        rw [integral_sub
          ((t₁.eval R D_pos).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((t₂.eval R D_pos).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        change S.op 0 (t₁.eval R D_pos) y - S.op 0 (t₂.eval R D_pos) y = t₁.eval R D_pos y - t₂.eval R D_pos y
        rw [hy t₁, hy t₂]
      have hF_cl : F ∈ closure L := by
        rw [C1_diff_dense R D_pos hD_nn hD_dense]; exact mem_univ F
      rw [Metric.mem_closure_iff] at hF_cl
      by_contra hne
      have hpos : 0 < |S.op 0 F y - F y| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨G, hGL, hFG⟩ := hF_cl (|S.op 0 F y - F y| / 2) (half_pos hpos)
      have hFG_norm : ‖F - G‖ < |S.op 0 F y - F y| / 2 := by rwa [dist_eq_norm] at hFG
      have := S.isProb 0 y
      have h1 : |S.op 0 F y - S.op 0 G y| ≤ ‖F - G‖ := by
        have heq : S.op 0 F y - S.op 0 G y = S.op 0 (F - G) y := by
          unfold RaySemigroupOn.op
          simp only [ContinuousMap.sub_apply]
          rw [integral_sub
            (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        rw [heq]; exact S.abs_op_le 0 (F - G) y
      have h2 : |F y - G y| ≤ ‖F - G‖ := ContinuousMap.norm_coe_le_norm (F - G) y
      rw [← hL_eq G hGL] at h2
      have htri := abs_sub_le (S.op 0 F y) (S.op 0 G y) (F y)
      rw [abs_sub_comm (S.op 0 G y) (F y)] at htri
      linarith
    have hcompl_zero : S.P 0 z (nonBranchingSet S)ᶜ = 0 := by
      exact ae_iff.mp hae_all
    have hadd := measure_add_measure_compl hK0_meas (μ := S.P 0 z)
    rw [hcompl_zero, add_zero, measure_univ] at hadd
    exact hadd
  exact ⟨hP0_one, fun t z => S.Pt_P0_invariant t z (nonBranchingSet S) hK0_meas hP0_one⟩

/-! ## 6. Proposition 4.10(b)–(c) and Theorem 4.11(2) (`⇒`) -/

open Classical in
/-- **Proposition 4.10(b) (`paper/manuscript.md`, Section 4.3):**
If `P_t` preserves `C(K, ℝ)` and `P_t(z, K₀) = 1` for all `z ∈ K`, then `P_t` preserves
bounded continuous functions on `K₀` (`C_b`-Feller on `K₀`). -/
theorem Cb_feller_of_preserves_C {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R)
    (t : ℝ≥0)
    (hPres : ∀ F : C(K, ℝ), Continuous (fun z : K => S.op t F z))
    (hK0_meas : MeasurableSet (nonBranchingSet S))
    (hK0_one : ∀ z : K, S.P t z (nonBranchingSet S) = 1)
    (f : nonBranchingSet S → ℝ) (hf_cont : Continuous f)
    (M : ℝ) (hM : 0 ≤ M) (hf_bdd : ∀ y : nonBranchingSet S, |f y| ≤ M) :
    let fExt : K → ℝ := fun y => if hy : y ∈ nonBranchingSet S then f ⟨y, hy⟩ else 0
    (∀ z : nonBranchingSet S, |∫ y, fExt y ∂(S.P t z.val)| ≤ M) ∧
    Continuous (fun z : nonBranchingSet S => ∫ y, fExt y ∂(S.P t z.val)) := by
  intro fExt
  -- Helper: measurability and integrability of `gExt` for bounded continuous `g : K₀ → ℝ`.
  have hmeas_ext : ∀ (g : nonBranchingSet S → ℝ), Continuous g →
      Measurable (fun y : K => if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) := by
    intro g hg
    refine measurable_of_isOpen (fun U hU => ?_)
    have hpre_open : IsOpen (g ⁻¹' U) := hU.preimage hg
    rw [isOpen_induced_iff] at hpre_open
    obtain ⟨V, hV_open, hV_eq⟩ := hpre_open
    by_cases h0 : (0 : ℝ) ∈ U
    · have heq : (fun y : K => if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ⁻¹' U =
          (V ∩ nonBranchingSet S) ∪ (nonBranchingSet S)ᶜ := by
        ext y
        simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
        by_cases hy : y ∈ nonBranchingSet S
        · simp only [hy, dite_true, not_true_eq_false, or_false, and_true]
          have hmem : (⟨y, hy⟩ : nonBranchingSet S) ∈ Subtype.val ⁻¹' V ↔ (⟨y, hy⟩ : nonBranchingSet S) ∈ g ⁻¹' U := by
            rw [hV_eq]
          exact hmem.symm
        · simp [hy, h0]
      rw [heq]
      exact (hV_open.measurableSet.inter hK0_meas).union hK0_meas.compl
    · have heq : (fun y : K => if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ⁻¹' U =
          V ∩ nonBranchingSet S := by
        ext y
        simp only [mem_preimage, mem_inter_iff]
        by_cases hy : y ∈ nonBranchingSet S
        · simp only [hy, dite_true, and_true]
          have hmem : (⟨y, hy⟩ : nonBranchingSet S) ∈ Subtype.val ⁻¹' V ↔ (⟨y, hy⟩ : nonBranchingSet S) ∈ g ⁻¹' U := by
            rw [hV_eq]
          exact hmem.symm
        · simp [hy, h0]
      rw [heq]
      exact hV_open.measurableSet.inter hK0_meas
  have hint_ext : ∀ (g : nonBranchingSet S → ℝ), Continuous g →
      ∀ (B : ℝ), (∀ y, |g y| ≤ B) → ∀ z : K,
        Integrable (fun y : K => if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) (S.P t z) := by
    intro g hg B hB z
    have := S.isProb t z
    refine (integrable_const (max B 0)).mono' (hmeas_ext g hg).aestronglyMeasurable ?_
    refine Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ nonBranchingSet S
    · simp only [hy, dite_true]; exact le_trans (hB ⟨y, hy⟩) (le_max_left _ _)
    · simp only [hy, dite_false, abs_zero]; exact le_max_right _ _
  constructor
  · intro z
    have := S.isProb t z.val
    calc |∫ y, fExt y ∂(S.P t z.val)|
        = ‖∫ y, fExt y ∂(S.P t z.val)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖fExt y‖ ∂(S.P t z.val) := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, M ∂(S.P t z.val) := by
          refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
            (integrable_const M) (Eventually.of_forall (fun y => ?_))
          dsimp only
          rw [Real.norm_eq_abs]
          dsimp [fExt]
          split_ifs with hy
          · exact hf_bdd ⟨y, hy⟩
          · simp [hM]
      _ = M := by simp [Measure.real, measure_univ]
  · -- Prove continuity via sequential continuity (Portmanteau).
    rw [continuous_iff_seqContinuous]
    intro u z huz
    have huz_K : Tendsto (fun n => (u n).val) atTop (nhds z.val) :=
      continuous_subtype_val.continuousAt.tendsto.comp huz
    -- Step A: Upper semicontinuity on closed sets `C ⊆ K`.
    have hclosed : ∀ (C : Set K), IsClosed C → ∀ ε > 0,
        ∀ᶠ n : ℕ in atTop, (S.P t (u n).val C).toReal < (S.P t z.val C).toReal + ε := by
      intro C hC ε hε
      by_cases hCne : C.Nonempty
      · let φ : ℕ → C(K, ℝ) := fun k =>
          ⟨fun y => max 0 (1 - ((k : ℝ) + 1) * Metric.infDist y C),
            continuous_const.max (continuous_const.sub
              (continuous_const.mul (Metric.continuous_infDist_pt C)))⟩
        have hφ_bd : ∀ k y, 0 ≤ φ k y ∧ φ k y ≤ 1 := fun k y =>
          ⟨le_max_left _ _, max_le zero_le_one
            (sub_le_self 1 (mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
              Metric.infDist_nonneg))⟩
        have hφ_ind : ∀ k y, C.indicator (fun _ => (1 : ℝ)) y ≤ φ k y := by
          intro k y
          by_cases hy : y ∈ C
          · rw [Set.indicator_of_mem hy]
            simp only [φ, ContinuousMap.coe_mk, Metric.infDist_zero_of_mem hy, mul_zero, sub_zero,
              max_eq_right zero_le_one, le_rfl]
          · rw [Set.indicator_of_notMem hy]
            exact (hφ_bd k y).1
        have hφ_lim : ∀ y : K, Tendsto (fun k : ℕ => φ k y) atTop
            (nhds (C.indicator (fun _ => (1 : ℝ)) y)) := by
          intro y
          by_cases hy : y ∈ C
          · rw [Set.indicator_of_mem hy]
            refine tendsto_const_nhds.congr (fun k => ?_)
            simp [φ, Metric.infDist_zero_of_mem hy]
          · rw [Set.indicator_of_notMem hy]
            have hd_pos : 0 < Metric.infDist y C :=
              (hC.notMem_iff_infDist_pos hCne).mp hy
            have hev : ∀ᶠ k : ℕ in atTop, φ k y = 0 := by
              obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist y C)
              refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
              have hk' : 1 / Metric.infDist y C < (k : ℝ) + 1 := by
                have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                linarith
              have hmul : 1 < ((k : ℝ) + 1) * Metric.infDist y C := (div_lt_iff₀ hd_pos).mp hk'
              simp only [φ, ContinuousMap.coe_mk, max_eq_left (by linarith : 1 - ((k : ℝ) + 1) * Metric.infDist y C ≤ 0)]
            exact tendsto_const_nhds.congr' (hev.mono (fun _ h => h.symm))
        have := S.isProb t z.val
        have hint_lim : Tendsto (fun k : ℕ => S.op t (φ k) z.val) atTop
            (nhds (∫ y, C.indicator (fun _ => (1 : ℝ)) y ∂(S.P t z.val))) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun k => (φ k).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
            (fun k => Eventually.of_forall (fun y => by
              rw [Real.norm_of_nonneg (hφ_bd k y).1]; exact (hφ_bd k y).2))
            (Eventually.of_forall hφ_lim)
        have hind_eq : ∫ y, C.indicator (fun _ => (1 : ℝ)) y ∂(S.P t z.val) = (S.P t z.val C).toReal := by
          rw [integral_indicator hC.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
          rfl
        rw [hind_eq] at hint_lim
        obtain ⟨k, hk⟩ := (hint_lim.eventually (gt_mem_nhds (by linarith : (S.P t z.val C).toReal < (S.P t z.val C).toReal + ε / 2))).exists
        have hcont_k : Tendsto (fun n : ℕ => S.op t (φ k) (u n).val) atTop (nhds (S.op t (φ k) z.val)) :=
          ((hPres (φ k)).tendsto z.val).comp huz_K
        filter_upwards [hcont_k.eventually (gt_mem_nhds (by linarith : S.op t (φ k) z.val < S.op t (φ k) z.val + ε / 2))] with n hn
        have := S.isProb t (u n).val
        have hle_n : (S.P t (u n).val C).toReal ≤ S.op t (φ k) (u n).val := by
          have hind_n : (S.P t (u n).val C).toReal = ∫ y, C.indicator (fun _ => (1 : ℝ)) y ∂(S.P t (u n).val) := by
            rw [integral_indicator hC.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
          rw [hind_n]
          exact integral_mono ((integrable_const (1 : ℝ)).indicator hC.measurableSet)
            ((φ k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hφ_ind k)
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hCne
        subst hCne
        refine Eventually.of_forall (fun _ => by simp [hε])
    -- Step B: Lower semicontinuity on open sets `V ⊆ K`.
    have hopen : ∀ (V : Set K), IsOpen V → ∀ ε > 0,
        ∀ᶠ n : ℕ in atTop, (S.P t z.val V).toReal - ε < (S.P t (u n).val V).toReal := by
      intro V hV ε hε
      have hprob_compl : ∀ w : K, (S.P t w V).toReal = 1 - (S.P t w Vᶜ).toReal := by
        intro w
        have := S.isProb t w
        have hadd := measure_add_measure_compl hV.measurableSet (μ := S.P t w)
        rw [measure_univ] at hadd
        have htoReal := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htoReal
        linarith
      filter_upwards [hclosed Vᶜ hV.isClosed_compl ε hε] with n hn
      rw [hprob_compl (u n).val, hprob_compl z.val]
      linarith
    -- Step C: Lower semicontinuity of `∫ gExt` for continuous `g : K₀ → [0, 1]`.
    have hlsc : ∀ (g : nonBranchingSet S → ℝ), Continuous g → (∀ y, 0 ≤ g y ∧ g y ≤ 1) →
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
          (∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t z.val)) - ε <
          ∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t (u n).val) := by
      intro g hg hg01 ε hε
      let gExt : K → ℝ := fun y => if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
      let m1 : ℕ := m + 1
      have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by positivity
      -- For each `j ∈ Icc 1 m1`, lift the open set `{y ∈ K₀ | j / m1 < g y}` to an open `V j ⊆ K`.
      have hex_V : ∀ j : ℕ, ∃ V : Set K, IsOpen V ∧
          Subtype.val ⁻¹' V = {y : nonBranchingSet S | (j : ℝ) / (m1 : ℝ) < g y} := by
        intro j
        exact isOpen_induced_iff.mp (isOpen_lt continuous_const hg)
      let V : ℕ → Set K := fun j => Classical.choose (hex_V j)
      have hV_open : ∀ j, IsOpen (V j) := fun j => (Classical.choose_spec (hex_V j)).1
      have hV_eq : ∀ j (y : nonBranchingSet S), y.val ∈ V j ↔ (j : ℝ) / (m1 : ℝ) < g y := by
        intro j y
        have h := (Classical.choose_spec (hex_V j)).2
        have : y ∈ Subtype.val ⁻¹' V j ↔ y ∈ {y : nonBranchingSet S | (j : ℝ) / (m1 : ℝ) < g y} := by
          rw [h]
        exact this
      -- Pointwise sandwich on `K₀`: `S_m(y) ≤ gExt(y) ≤ S_m(y) + 1 / m1`.
      let Sm : K → ℝ := fun y =>
        ∑ j ∈ Finset.Icc (1 : ℕ) m1, ((1 : ℝ) / (m1 : ℝ)) * (V j).indicator (fun _ => (1 : ℝ)) y
      have hsand : ∀ y : K, y ∈ nonBranchingSet S →
          Sm y ≤ gExt y ∧ gExt y ≤ Sm y + 1 / (m1 : ℝ) := by
        intro y hy
        let y0 : nonBranchingSet S := ⟨y, hy⟩
        have hg_eq : gExt y = g y0 := dite_eq_left hy
        rw [hg_eq]
        let k : ℕ := ⌊g y0 * (m1 : ℝ)⌋₊
        have hk_le : k ≤ m1 := by
          have : g y0 * (m1 : ℝ) ≤ (m1 : ℝ) := by nlinarith [(hg01 y0).2]
          exact Nat.floor_le_of_le (by exact_mod_cast this)
        have hcount : ∑ j ∈ Finset.Icc 1 m1, (V j).indicator (fun _ => (1 : ℝ)) y =
            (((Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : (j : ℝ) / (m1 : ℝ) < g y0
          · rw [Set.indicator_of_mem ((hV_eq j y0).mpr hj), ite_eq_left hj]; simp
          · rw [Set.indicator_of_notMem (fun hm => hj ((hV_eq j y0).mp hm)), ite_eq_right hj]; simp
        have hSm_eq : Sm y = (1 / (m1 : ℝ)) *
            (((Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0)).card : ℝ) := by
          dsimp [Sm]; rw [← Finset.mul_sum, hcount]
        rw [hSm_eq]
        -- Either `g y0 * m1` is an integer or not, in both cases `c ≤ g y0 * m1 ≤ c + 1`.
        let c : ℕ := ((Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0)).card
        have hc_le : (c : ℝ) ≤ g y0 * (m1 : ℝ) := by
          by_cases hc0 : c = 0
          · rw [hc0]; simp [mul_nonneg (hg01 y0).1 (le_of_lt hm1_pos)]
          · have hmem : c ∈ (Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0) := by
              -- The filter is an initial segment `{1, ..., c}` of `Icc 1 m1`.
              have hseg : (Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0) = Finset.Icc 1 c := by
                have hdown : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ∈ (Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0) →
                    a ∈ (Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0) := by
                  intro a b ha hab hb
                  simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
                  refine ⟨⟨ha, le_trans hab hb.1.2⟩, lt_of_le_of_lt ?_ hb.2⟩
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt hm1_pos)
                -- Every element of the filter is `≤ c`? Prove by contradiction if some `b > c` is in filter.
                have hle_c : ∀ b ∈ (Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0), b ≤ c := by
                  intro b hb
                  by_contra hgt; push Not at hgt
                  have hsub : Finset.Icc 1 b ⊆ (Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0) :=
                    fun a ha => hdown a b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2 hb
                  have hcard := Finset.card_le_card hsub
                  simp only [Nat.card_Icc] at hcard
                  change b + 1 - 1 ≤ c at hcard; omega
                refine Finset.eq_of_subset_of_card_le (fun b hb => Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1, hle_c b hb⟩) ?_
                simp only [Nat.card_Icc]; change c + 1 - 1 ≤ c; omega
              rw [hseg]; exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hc0, le_rfl⟩
            have hlt := (Finset.mem_filter.mp hmem).2
            exact le_of_lt ((div_lt_iff₀ hm1_pos).mp hlt)
        have hge_c : g y0 * (m1 : ℝ) ≤ (c : ℝ) + 1 := by
          by_cases hcm : c = m1
          · rw [hcm]; nlinarith [(hg01 y0).2]
          · have hc_lt : c < m1 := by
              have hle : c ≤ (Finset.Icc 1 m1).card := Finset.card_filter_le _ _
              simp only [Nat.card_Icc] at hle; omega
            have hnmem : c + 1 ∉ (Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0) := by
              intro hmem
              have hsub : Finset.Icc 1 (c + 1) ⊆
                  (Finset.Icc 1 m1).filter (fun j : ℕ => (j : ℝ) / (m1 : ℝ) < g y0) := by
                intro a ha
                simp only [Finset.mem_Icc] at ha
                simp only [Finset.mem_filter, Finset.mem_Icc] at hmem ⊢
                refine ⟨⟨ha.1, by omega⟩, lt_of_le_of_lt ?_ hmem.2⟩
                exact div_le_div_of_nonneg_right (by exact_mod_cast ha.2) (le_of_lt hm1_pos)
              have hcard := Finset.card_le_card hsub
              simp only [Nat.card_Icc] at hcard
              change c + 1 + 1 - 1 ≤ c at hcard; omega
            simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_lt] at hnmem
            have hle := hnmem ⟨by omega, by omega⟩
            have := (le_div_iff₀ hm1_pos).mp hle
            push_cast at this; linarith
        constructor
        · rw [one_div_mul_eq_div]; exact (div_le_iff₀ hm1_pos).mpr hc_le
        · rw [one_div_mul_eq_div, ← add_div]; exact (le_div_iff₀ hm1_pos).mpr hge_c
      -- Integrate `Sm` on `S.P t w`.
      have h_int_sum : ∀ (w : K) (s : Finset ℕ) (φs : ℕ → K → ℝ),
          (∀ j ∈ s, Integrable (φs j) (S.P t w)) →
          Integrable (fun y => ∑ j ∈ s, φs j y) (S.P t w) ∧
          ∫ y, (∑ j ∈ s, φs j y) ∂(S.P t w) = ∑ j ∈ s, ∫ y, φs j y ∂(S.P t w) := by
        intro w s φs hφs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have ha_int := hφs a (Finset.mem_insert_self a s)
          have hs_int := ih (fun j hj => hφs j (Finset.mem_insert_of_mem hj))
          refine ⟨?_, ?_⟩
          · exact (ha_int.add hs_int.1).congr (Eventually.of_forall (fun y => by simp [Finset.sum_insert ha]))
          · simp_rw [Finset.sum_insert ha]
            rw [integral_add ha_int hs_int.1, hs_int.2]
      have hSm_int : ∀ w : K,
          ∫ y, Sm y ∂(S.P t w) = ∑ j ∈ Finset.Icc 1 m1, ((1 : ℝ) / (m1 : ℝ)) * (S.P t w (V j)).toReal := by
        intro w
        have := S.isProb t w
        dsimp [Sm]
        rw [(h_int_sum w (Finset.Icc 1 m1)
          (fun j y => ((1 : ℝ) / (m1 : ℝ)) * (V j).indicator (fun _ => (1 : ℝ)) y)
          (fun j _ => ((integrable_const (1 : ℝ)).indicator (hV_open j).measurableSet).const_mul _)).2]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [integral_const_mul, integral_indicator (hV_open j).measurableSet, setIntegral_const,
          smul_eq_mul, mul_one]; rfl
      have hSm_le : ∀ w : K, ∫ y, Sm y ∂(S.P t w) ≤ ∫ y, gExt y ∂(S.P t w) ∧
          ∫ y, gExt y ∂(S.P t w) ≤ (∫ y, Sm y ∂(S.P t w)) + 1 / (m1 : ℝ) := by
        intro w
        have := S.isProb t w
        have hae : ∀ᵐ y ∂(S.P t w), y ∈ nonBranchingSet S := by
          rw [ae_iff]
          have hadd := measure_add_measure_compl hK0_meas (μ := S.P t w)
          rw [hK0_one w, measure_univ] at hadd
          change S.P t w (nonBranchingSet S)ᶜ = 0
          exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
        have hint_Sm : Integrable Sm (S.P t w) :=
          (h_int_sum w (Finset.Icc 1 m1)
            (fun j y => ((1 : ℝ) / (m1 : ℝ)) * (V j).indicator (fun _ => (1 : ℝ)) y)
            (fun j _ => ((integrable_const (1 : ℝ)).indicator (hV_open j).measurableSet).const_mul _)).1
        have hint_g : Integrable gExt (S.P t w) :=
          hint_ext g hg 1 (fun y => by rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2) w
        constructor
        · exact integral_mono_ae hint_Sm hint_g (hae.mono (fun y hy => (hsand y hy).1))
        · have h := integral_mono_ae hint_g (hint_Sm.add (integrable_const (1 / (m1 : ℝ))))
            (hae.mono (fun y hy => (hsand y hy).2))
          change ∫ y, gExt y ∂(S.P t w) ≤ ∫ y, (Sm y + 1 / (m1 : ℝ)) ∂(S.P t w) at h
          rw [integral_add hint_Sm (integrable_const _), integral_const, smul_eq_mul] at h
          simpa [Measure.real, measure_univ] using h
      -- Combine finitely many open sets `V j` (`j ∈ Icc 1 m1`).
      have hall : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.Icc 1 m1,
          (S.P t z.val (V j)).toReal - ε / 3 < (S.P t (u n).val (V j)).toReal :=
        eventually_all_finset (Finset.Icc 1 m1) |>.mpr (fun j _ => hopen (V j) (hV_open j) (ε / 3) (by linarith))
      filter_upwards [hall] with n hn
      have hsum_gt : (∑ j ∈ Finset.Icc 1 m1, ((1 : ℝ) / (m1 : ℝ)) * (S.P t z.val (V j)).toReal) - ε / 3 <
          ∑ j ∈ Finset.Icc 1 m1, ((1 : ℝ) / (m1 : ℝ)) * (S.P t (u n).val (V j)).toReal := by
        have h1 : ∑ j ∈ Finset.Icc 1 m1, ((1 : ℝ) / (m1 : ℝ)) * ((S.P t z.val (V j)).toReal - ε / 3) <
            ∑ j ∈ Finset.Icc 1 m1, ((1 : ℝ) / (m1 : ℝ)) * (S.P t (u n).val (V j)).toReal := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr (by omega)) (fun j hj => ?_)
          exact mul_lt_mul_of_pos_left (hn j hj) (by positivity)
        have h2 : ∑ j ∈ Finset.Icc 1 m1, ((1 : ℝ) / (m1 : ℝ)) * ((S.P t z.val (V j)).toReal - ε / 3) =
            (∑ j ∈ Finset.Icc 1 m1, ((1 : ℝ) / (m1 : ℝ)) * (S.P t z.val (V j)).toReal) - ε / 3 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : ((m1 + 1 - 1 : ℕ) : ℝ) = (m1 : ℝ) := congrArg Nat.cast (by omega : m1 + 1 - 1 = m1)
          rw [hcard]
          field_simp [hm1_pos.ne']
        linarith
      have h1 := (hSm_le z.val).2
      have h2 := (hSm_le (u n).val).1
      rw [hSm_int z.val] at h1
      rw [hSm_int (u n).val] at h2
      have hm1_lt : 1 / (m1 : ℝ) < ε / 3 := by
        simpa [m1, Nat.cast_add, Nat.cast_one] using hm
      linarith
    -- Step D: Rescale `f` to `g ∈ [0, 1]` and apply Step C to `g` and `1 - g`.
    let scale : ℝ := 2 * M + 1
    have hscale_pos : 0 < scale := by positivity
    let g : nonBranchingSet S → ℝ := fun y => (f y + M) / scale
    have hg_cont : Continuous g := (hf_cont.add continuous_const).div_const scale
    have hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := by
      intro y
      have h := abs_le.mp (hf_bdd y)
      exact ⟨div_nonneg (by linarith) (le_of_lt hscale_pos),
        (div_le_one hscale_pos).mpr (by dsimp [scale]; linarith)⟩
    let g' : nonBranchingSet S → ℝ := fun y => 1 - g y
    have hg'_cont : Continuous g' := continuous_const.sub hg_cont
    have hg'01 : ∀ y, 0 ≤ g' y ∧ g' y ≤ 1 := fun y => ⟨by linarith [(hg01 y).2], by linarith [(hg01 y).1]⟩
    -- Express `∫ fExt` in terms of `∫ gExt` and `∫ g'Ext`.
    have hf_g_eq : ∀ w : K,
        ∫ y, fExt y ∂(S.P t w) =
          scale * (∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t w)) - M := by
      intro w
      have := S.isProb t w
      have hae : ∀ᵐ y ∂(S.P t w), y ∈ nonBranchingSet S := by
        rw [ae_iff]
        have hadd := measure_add_measure_compl hK0_meas (μ := S.P t w)
        rw [hK0_one w, measure_univ] at hadd
        have h0 : S.P t w (nonBranchingSet S)ᶜ = 0 :=
          (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
        exact h0
      have hint_g := hint_ext g hg_cont 1 (fun y => by rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2) w
      have hcongr : fExt =ᵐ[S.P t w]
          fun y => scale * (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) - M := by
        filter_upwards [hae] with y hy
        dsimp [fExt, g]
        rw [dite_eq_left hy, dite_eq_left hy]
        field_simp [hscale_pos.ne']; ring
      rw [integral_congr_ae hcongr, integral_sub (hint_g.const_mul scale) (integrable_const M),
        integral_const_mul, integral_const, smul_eq_mul]
      simp [Measure.real, measure_univ]
    have hg_g'_eq : ∀ w : K,
        (∫ y, (if hy : y ∈ nonBranchingSet S then g' ⟨y, hy⟩ else 0) ∂(S.P t w)) =
          1 - ∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t w) := by
      intro w
      have := S.isProb t w
      have hae : ∀ᵐ y ∂(S.P t w), y ∈ nonBranchingSet S := by
        rw [ae_iff]
        have hadd := measure_add_measure_compl hK0_meas (μ := S.P t w)
        rw [hK0_one w, measure_univ] at hadd
        have h0 : S.P t w (nonBranchingSet S)ᶜ = 0 :=
          (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
        exact h0
      have hint_g := hint_ext g hg_cont 1 (fun y => by rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2) w
      have hcongr : (fun y => if hy : y ∈ nonBranchingSet S then g' ⟨y, hy⟩ else 0) =ᵐ[S.P t w]
          fun y => 1 - (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) := by
        filter_upwards [hae] with y hy
        simp [g', hy]
      rw [integral_congr_ae hcongr, integral_sub (integrable_const (1 : ℝ)) hint_g,
        integral_const, smul_eq_mul]
      simp [Measure.real, measure_univ]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := hlsc g hg_cont hg01 (ε / scale) (div_pos hε hscale_pos)
    have h2 := hlsc g' hg'_cont hg'01 (ε / scale) (div_pos hε hscale_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hlow, hhi⟩ := hN n hn
    rw [hg_g'_eq z.val, hg_g'_eq (u n).val] at hhi
    dsimp only [Function.comp_def]
    rw [Real.dist_eq, hf_g_eq (u n).val, hf_g_eq z.val]
    have hdiff : (scale * ∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t (u n).val) - M) -
        (scale * ∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t z.val) - M) =
        scale * ((∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t (u n).val)) -
          (∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t z.val))) := by ring
    rw [hdiff, abs_mul, abs_of_pos hscale_pos]
    have habs : |(∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t (u n).val)) -
        (∫ y, (if hy : y ∈ nonBranchingSet S then g ⟨y, hy⟩ else 0) ∂(S.P t z.val))| < ε / scale :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    calc scale * |_| < scale * (ε / scale) := mul_lt_mul_of_pos_left habs hscale_pos
      _ = ε := mul_div_cancel₀ ε hscale_pos.ne'

/-- **Proposition 4.10(c) (`paper/manuscript.md`, Section 4.3):**
If the branch set `K \ K₀` is closed and nonempty (`z ∈ K \ K₀`), `K₀` is dense in `K`, and
`P₀(z, K₀) = 1`, then `(P_t)_{t > 0}` cannot preserve `C₀(K₀)` (continuous functions vanishing on
`K \ K₀`). -/
theorem not_C0_feller_of_branch_closed {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R)
    (hbranch_closed : IsClosed (nonBranchingSet S)ᶜ)
    (hK0_dense : Dense (nonBranchingSet S))
    (z : K) (hz : z ∈ (nonBranchingSet S)ᶜ)
    (hP0_K0 : S.P 0 z (nonBranchingSet S) = 1) :
    ¬ (∀ (F : C(K, ℝ)), (∀ w ∈ (nonBranchingSet S)ᶜ, F w = 0) →
        ∀ t : ℝ≥0, 0 < t → Tendsto (fun y : K => S.op t F y) (nhdsWithin z (nonBranchingSet S)) (nhds 0)) := by
  intro hC0
  have := S.isProb 0 z
  have hB_ne : (nonBranchingSet S)ᶜ.Nonempty := ⟨z, hz⟩
  -- Step 1: Write `K₀ = ⋃ n, L n` with compact `L n = {y | 1/(n+1) ≤ infDist y K₀ᶜ}`.
  let L : ℕ → Set K := fun n => {y : K | 1 / ((n : ℝ) + 1) ≤ Metric.infDist y (nonBranchingSet S)ᶜ}
  have hL_closed : ∀ n, IsClosed (L n) := fun n =>
    isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have hK0_union : nonBranchingSet S = ⋃ n : ℕ, L n := by
    ext y
    simp only [mem_iUnion, L, mem_ofPred_eq]
    constructor
    · intro hy
      have hd : 0 < Metric.infDist y (nonBranchingSet S)ᶜ :=
        (hbranch_closed.notMem_iff_infDist_pos hB_ne).mp (by simpa using hy)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      exact ⟨n, le_of_lt hn⟩
    · rintro ⟨n, hn⟩
      by_contra hy
      have hd0 : Metric.infDist y (nonBranchingSet S)ᶜ = 0 :=
        Metric.infDist_zero_of_mem hy
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hex_n : ∃ n : ℕ, S.P 0 z (L n) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : S.P 0 z (nonBranchingSet S) = 0 := by
      rw [hK0_union]; exact measure_iUnion_null hall
    rw [hP0_K0] at h0
    exact one_ne_zero h0
  obtain ⟨n₀, hn₀⟩ := hex_n
  have hL_ne : (L n₀).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hn₀
    exact hn₀ rfl
  -- Step 2: Explicit Urysohn function `F ∈ C(K, ℝ)` with `0 ≤ F ≤ 1`, `F|_{L n₀} = 1`, `F|_{K₀ᶜ} = 0`.
  have hden_pos : ∀ y : K, 0 < Metric.infDist y (nonBranchingSet S)ᶜ + Metric.infDist y (L n₀) := by
    intro y
    by_cases hy : y ∈ (nonBranchingSet S)ᶜ
    · have hnotL : y ∉ L n₀ := by
        intro hmem
        have : Metric.infDist y (nonBranchingSet S)ᶜ = 0 := Metric.infDist_zero_of_mem hy
        have hpos : (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) := by positivity
        dsimp [L] at hmem; linarith
      have hd2 : 0 < Metric.infDist y (L n₀) := ((hL_closed n₀).notMem_iff_infDist_pos hL_ne).mp hnotL
      linarith [Metric.infDist_nonneg (x := y) (s := (nonBranchingSet S)ᶜ)]
    · have hd1 : 0 < Metric.infDist y (nonBranchingSet S)ᶜ :=
        (hbranch_closed.notMem_iff_infDist_pos hB_ne).mp hy
      linarith [Metric.infDist_nonneg (x := y) (s := L n₀)]
  let F : C(K, ℝ) :=
    ⟨fun y => Metric.infDist y (nonBranchingSet S)ᶜ /
        (Metric.infDist y (nonBranchingSet S)ᶜ + Metric.infDist y (L n₀)),
      (Metric.continuous_infDist_pt _).div
        ((Metric.continuous_infDist_pt _).add (Metric.continuous_infDist_pt _))
        (fun y => (hden_pos y).ne')⟩
  have hF_nn : ∀ y, 0 ≤ F y := fun y =>
    div_nonneg Metric.infDist_nonneg (le_of_lt (hden_pos y))
  have hF_le1 : ∀ y, F y ≤ 1 := fun y =>
    (div_le_one (hden_pos y)).mpr (by linarith [Metric.infDist_nonneg (x := y) (s := L n₀)])
  have hF_L : ∀ y ∈ L n₀, F y = 1 := by
    intro y hy
    simp only [F, ContinuousMap.coe_mk, Metric.infDist_zero_of_mem hy, add_zero]
    have hd1 : 0 < Metric.infDist y (nonBranchingSet S)ᶜ := by
      dsimp [L] at hy; linarith [show (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) by positivity]
    exact div_self hd1.ne'
  have hF_B : ∀ w ∈ (nonBranchingSet S)ᶜ, F w = 0 := by
    intro w hw
    simp [F, Metric.infDist_zero_of_mem hw]
  -- Step 3: Pick `y_k ∈ K₀` with `y_k → z`.
  have hex_y : ∀ k : ℕ, ∃ y ∈ nonBranchingSet S, dist y z < 1 / ((k : ℝ) + 1) := by
    intro k
    have hcl : z ∈ closure (nonBranchingSet S) := hK0_dense z
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨y, hy, hdist⟩ := hcl (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨y, hy, by rwa [dist_comm]⟩
  let ySeq : ℕ → K := fun k => Classical.choose (hex_y k)
  have hy_mem : ∀ k, ySeq k ∈ nonBranchingSet S := fun k => (Classical.choose_spec (hex_y k)).1
  have hy_lim : Tendsto ySeq atTop (nhdsWithin z (nonBranchingSet S)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hy_mem⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk => ?_⟩
    have h1 := (Classical.choose_spec (hex_y k)).2
    have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith
  -- Step 4: For every `α > 0`, `R.U α F z = 0` by DCT.
  have hU_zero : ∀ α : PosReal, R.U α F z = 0 := by
    intro α
    have hlim_U : Tendsto (fun k : ℕ => R.U α F (ySeq k)) atTop (nhds (R.U α F z)) :=
      ((R.U α F).continuous.tendsto z).comp (tendsto_nhds_of_tendsto_nhdsWithin hy_lim)
    have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-α.val * t)) (Ioi 0) := by
      have hcont : ContinuousOn (fun t : ℝ => -Real.exp (-α.val * t) / α.val) (Ici 0) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const α.val).continuousOn
      have hderiv : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt (fun t : ℝ => -Real.exp (-α.val * t) / α.val) (Real.exp (-α.val * x)) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => -α.val * t) (-α.val) x := by
          simpa using (hasDerivAt_id x).const_mul (-α.val)
        have h1 := hlin.exp.neg.div_const α.val
        exact h1.congr_deriv (by field_simp [α.2.ne'])
      have hlim : Tendsto (fun t : ℝ => -Real.exp (-α.val * t) / α.val) atTop (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => Real.exp (-α.val * t)) atTop (nhds 0) := by
          simpa only [Function.comp_def, id_eq, neg_mul] using
            Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop α.2 tendsto_id)
        simpa using h1.neg.div_const α.val
      exact integrableOn_Ioi_deriv_of_nonneg (hcont.continuousWithinAt Set.self_mem_Ici) hderiv
        (fun _ _ => le_of_lt (Real.exp_pos _)) hlim
    have hlim_0 : Tendsto (fun k : ℕ => R.U α F (ySeq k)) atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by simp
      rw [h0]
      have heq : (fun k : ℕ => R.U α F (ySeq k)) =
          fun k : ℕ => ∫ t in Ioi (0 : ℝ), Real.exp (-α.val * t) * S.op (Real.toNNReal t) F (ySeq k) :=
        funext (fun k => S.laplace_eq α F (ySeq k))
      rw [heq]
      refine tendsto_integral_of_dominated_convergence
        (fun t : ℝ => Real.exp (-α.val * t) * ‖F‖) ?_ (hint_exp.mul_const ‖F‖) ?_ ?_
      · intro k
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
          (S.aestronglyMeasurable_op F (ySeq k))
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (S.abs_op_le _ F (ySeq k)) (le_of_lt (Real.exp_pos _))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : (0 : ℝ≥0) < Real.toNNReal t := Real.toNNReal_pos.mpr (mem_Ioi.mp ht)
        have hpt := (hC0 F hF_B (Real.toNNReal t) ht_pos).comp hy_lim
        simpa using hpt.const_mul (Real.exp (-α.val * t))
    exact tendsto_nhds_unique hlim_U hlim_0
  -- Step 5: Contradiction with `P₀ F z ≥ P₀(z, L n₀) > 0`.
  have hP0_zero : S.op 0 F z = 0 := by
    have hlim := S.tendsto_P0_of_shift le_rfl F z
    have hconst : (fun n : ℕ => ((n : ℝ) + 1) * R.U ⟨0 + ((n : ℝ) + 1), by positivity⟩ F z) =
        fun _ => 0 := funext (fun n => by rw [hU_zero, mul_zero])
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hP0_pos : 0 < S.op 0 F z := by
    have hle : (S.P 0 z (L n₀)).toReal ≤ S.op 0 F z := by
      have hind : (S.P 0 z (L n₀)).toReal = ∫ y, (L n₀).indicator (fun _ => (1 : ℝ)) y ∂(S.P 0 z) := by
        rw [integral_indicator (hL_closed n₀).measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [hind]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator (hL_closed n₀).measurableSet)
        (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)) (fun y => ?_)
      by_cases hy : y ∈ L n₀
      · rw [Set.indicator_of_mem hy, hF_L y hy]
      · rw [Set.indicator_of_notMem hy]; exact hF_nn y
    have hpos : 0 < (S.P 0 z (L n₀)).toReal :=
      ENNReal.toReal_pos hn₀ (measure_ne_top _ _)
    linarith
  linarith

/-- Jordan-decomposition interface for the Riesz–Markov–Kakutani theorem on `C(K, ℝ)^*`
(zero global axioms): every continuous linear functional `φ : StrongDual ℝ C(K, ℝ)` is
represented as the difference of integrals against two finite Borel measures `μPos φ, μNeg φ`. -/
structure RieszDualRep (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] where
  μPos : StrongDual ℝ C(K, ℝ) → Measure K
  μNeg : StrongDual ℝ C(K, ℝ) → Measure K
  isFinite_pos : ∀ φ, IsFiniteMeasure (μPos φ)
  isFinite_neg : ∀ φ, IsFiniteMeasure (μNeg φ)
  apply_eq : ∀ (φ : StrongDual ℝ C(K, ℝ)) (F : C(K, ℝ)),
    φ F = (∫ z, F z ∂(μPos φ)) - (∫ z, F z ∂(μNeg φ))

/-- **Theorem 4.11(2), `(i) ⇒ Density` (`paper/manuscript.md`, Section 4.4):**
If `K₀ = K` (no Ray branch points), then `Range(U 1)` is norm-dense in `C(K, ℝ)`
via dominated convergence against `RieszDualRep` and Hahn–Banach / Mazur separation. -/
theorem dense_range_U_one_of_K0_eq_univ {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R)
    (hRiesz : RieszDualRep K)
    (hK0 : nonBranchingSet S = Set.univ) :
    Dense (Set.range (R.U ⟨1, zero_lt_one⟩)) := by
  let V : Submodule ℝ C(K, ℝ) := LinearMap.range (R.U ⟨1, zero_lt_one⟩).toLinearMap
  have hV_coe : (V : Set C(K, ℝ)) = Set.range (R.U ⟨1, zero_lt_one⟩) := rfl
  intro F
  rw [← hV_coe]
  by_contra hnot
  -- Hahn–Banach / Mazur separation: isolate `F` from `closure V` by `φ : StrongDual ℝ C(K, ℝ)`.
  obtain ⟨φ, u, hφF, hφ_gt⟩ :=
    geometric_hahn_banach_point_closed V.convex.closure isClosed_closure hnot
  have hu_lt0 : u < 0 := by
    have h := hφ_gt 0 (subset_closure V.zero_mem)
    simpa [map_zero] using h
  have hφ_van : ∀ y ∈ V, φ y = 0 := by
    intro y hy
    by_contra hne
    let c : ℝ := (u - 1) / φ y
    have hmem : c • y ∈ closure (V : Set C(K, ℝ)) := subset_closure (V.smul_mem c hy)
    have hlt := hφ_gt (c • y) hmem
    rw [map_smul, smul_eq_mul] at hlt
    have hmul : c * φ y = u - 1 := div_mul_cancel₀ (u - 1) hne
    linarith
  -- Evaluate `φ` on `G_n = (n + 1) • U_{n + 1} F ∈ V`.
  let G : ℕ → C(K, ℝ) := fun n => ((n : ℝ) + 1) • R.U ⟨(n : ℝ) + 1, by positivity⟩ F
  have hφ_Gn : ∀ n : ℕ, φ (G n) = 0 := by
    intro n
    have hmem_range : R.U ⟨(n : ℝ) + 1, by positivity⟩ F ∈ Set.range (R.U ⟨1, zero_lt_one⟩) := by
      rw [← R.range_U_eq_range_U_one ⟨(n : ℝ) + 1, by positivity⟩]
      exact ⟨F, rfl⟩
    exact hφ_van (G n) (V.smul_mem ((n : ℝ) + 1) hmem_range)
  have hGn_pt : ∀ z : K, Tendsto (fun n : ℕ => G n z) atTop (nhds (F z)) := by
    intro z
    have hlim := S.tendsto_P0_of_shift le_rfl F z
    have hz : S.op 0 F z = F z := (hK0 ▸ mem_univ z) F
    rw [hz] at hlim
    refine hlim.congr (fun n => ?_)
    dsimp [G]
    simp only [zero_add]
  have hGn_bd : ∀ (n : ℕ) (z : K), ‖G n z‖ ≤ ‖F‖ := by
    intro n z
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ‖G n z‖ ≤ ‖G n‖ := ContinuousMap.norm_coe_le_norm _ z
      _ = ((n : ℝ) + 1) * ‖R.U ⟨(n : ℝ) + 1, hpos_n⟩ F‖ := by
            dsimp [G]; rw [norm_smul, Real.norm_of_nonneg (le_of_lt hpos_n)]
      _ ≤ ((n : ℝ) + 1) * (‖R.U ⟨(n : ℝ) + 1, hpos_n⟩‖ * ‖F‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (le_of_lt hpos_n)
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ‖F‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (R.norm_le ⟨(n : ℝ) + 1, hpos_n⟩) (norm_nonneg F))
              (le_of_lt hpos_n)
      _ = ‖F‖ := by field_simp [hpos_n.ne']
  have := hRiesz.isFinite_pos φ
  have := hRiesz.isFinite_neg φ
  have hpos_lim : Tendsto (fun n : ℕ => ∫ z, G n z ∂(hRiesz.μPos φ)) atTop
      (nhds (∫ z, F z ∂(hRiesz.μPos φ))) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => (G n).continuous.aestronglyMeasurable) (integrable_const ‖F‖)
      (fun n => Eventually.of_forall (fun z => hGn_bd n z))
      (Eventually.of_forall hGn_pt)
  have hneg_lim : Tendsto (fun n : ℕ => ∫ z, G n z ∂(hRiesz.μNeg φ)) atTop
      (nhds (∫ z, F z ∂(hRiesz.μNeg φ))) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => (G n).continuous.aestronglyMeasurable) (integrable_const ‖F‖)
      (fun n => Eventually.of_forall (fun z => hGn_bd n z))
      (Eventually.of_forall hGn_pt)
  have hφ_lim : Tendsto (fun n : ℕ => φ (G n)) atTop (nhds (φ F)) := by
    rw [hRiesz.apply_eq φ F]
    exact (hpos_lim.sub hneg_lim).congr (fun n => (hRiesz.apply_eq φ (G n)).symm)
  have hconst0 : (fun n : ℕ => φ (G n)) = fun _ => (0 : ℝ) := funext hφ_Gn
  rw [hconst0] at hφ_lim
  have hφF0 : φ F = 0 := tendsto_nhds_unique hφ_lim tendsto_const_nhds
  linarith

/-- **Theorem 4.11(2), Step 1 (`paper/manuscript.md`, Section 4.4):**
On `Range(U 1)`, `‖α • U α G - G‖ ≤ (‖U 1 H‖ + ‖H‖) / (α - 1)` for all `α > 1`,
hence `‖α • R.evalReal α G - G‖ → 0` continuously as `α → +∞`. -/
theorem resolvent_norm_tendsto_on_range {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RayResolvent K) (H : C(K, ℝ)) :
    let G := R.U ⟨1, zero_lt_one⟩ H
    (∀ (α : PosReal), 1 < α.val →
      ‖α.val • R.U α G - G‖ ≤ (‖G‖ + ‖H‖) / (α.val - 1)) ∧
    Tendsto (fun α : ℝ => ‖α • R.evalReal α G - G‖) atTop (nhds 0) := by
  intro G
  have hbound : ∀ (α : PosReal), 1 < α.val →
      ‖α.val • R.U α G - G‖ ≤ (‖G‖ + ‖H‖) / (α.val - 1) := by
    intro α hα1
    have hres := congrArg (fun T : C(K, ℝ) →L[ℝ] C(K, ℝ) => T H) (R.resolvent_id ⟨1, zero_lt_one⟩ α)
    have hcomm := congrArg (fun T : C(K, ℝ) →L[ℝ] C(K, ℝ) => T H) (R.comm ⟨1, zero_lt_one⟩ α)
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply] at hres hcomm
    rw [hcomm] at hres
    change G - R.U α H = (α.val - 1) • R.U α G at hres
    have hsub_ne : α.val - 1 ≠ 0 := by linarith
    have hid : α.val • R.U α G - G = (1 / (α.val - 1)) • G - (α.val / (α.val - 1)) • R.U α H := by
      have hU : R.U α G = (α.val - 1)⁻¹ • (G - R.U α H) := by
        rw [hres, inv_smul_smul₀ hsub_ne]
      rw [hU, smul_smul, smul_sub]
      ext z
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      field_simp [hsub_ne]; ring
    rw [hid]
    have hUαH : ‖R.U α H‖ ≤ α.val⁻¹ * ‖H‖ :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul_of_nonneg_right (R.norm_le α) (norm_nonneg H))
    calc ‖(1 / (α.val - 1)) • G - (α.val / (α.val - 1)) • R.U α H‖
        ≤ ‖(1 / (α.val - 1)) • G‖ + ‖(α.val / (α.val - 1)) • R.U α H‖ := norm_sub_le _ _
      _ = (1 / (α.val - 1)) * ‖G‖ + (α.val / (α.val - 1)) * ‖R.U α H‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / (α.val - 1)) * ‖G‖ + (α.val / (α.val - 1)) * (α.val⁻¹ * ‖H‖) := by
          gcongr
      _ = (‖G‖ + ‖H‖) / (α.val - 1) := by
          field_simp [α.2.ne', hsub_ne]
  refine ⟨hbound, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 2 (1 + (‖G‖ + ‖H‖ + 1) / ε), fun α hα => ?_⟩
  have hα_ge2 : 2 ≤ α := le_trans (le_max_left _ _) hα
  have hα_pos : 0 < α := by linarith
  have hα_gt1 : 1 < α := by linarith
  have hα_sub : (‖G‖ + ‖H‖ + 1) / ε ≤ α - 1 := by
    have := le_trans (le_max_right _ _) hα; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), R.evalReal_pos hα_pos]
  have hbd := hbound ⟨α, hα_pos⟩ hα_gt1
  have hlt : (‖G‖ + ‖H‖) / (α - 1) < ε := by
    rw [div_lt_iff₀ (by linarith)]
    have hmul : ‖G‖ + ‖H‖ + 1 ≤ (α - 1) * ε := (div_le_iff₀ hε).mp hα_sub
    linarith
  linarith

/-- **Theorem 4.11(2), Step 2 (`paper/manuscript.md`, Section 4.4):**
If `Range(U 1)` is norm-dense in `C(K, ℝ)`, then `‖α • R.evalReal α F - F‖ → 0` continuously
as `α → +∞` for every `F ∈ C(K, ℝ)`. -/
theorem resolvent_norm_tendsto_of_dense_range {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RayResolvent K) (hdense : Dense (Set.range (R.U ⟨1, zero_lt_one⟩))) (F : C(K, ℝ)) :
    Tendsto (fun α : ℝ => ‖α • R.evalReal α F - F‖) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcl : F ∈ closure (Set.range (R.U ⟨1, zero_lt_one⟩)) := hdense F
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨_, ⟨H, rfl⟩, hFG⟩ := hcl (ε / 3) (by linarith)
  let G := R.U ⟨1, zero_lt_one⟩ H
  have hFG_norm : ‖F - G‖ < ε / 3 := by rwa [dist_eq_norm] at hFG
  have hlimG := (resolvent_norm_tendsto_on_range R H).2
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlimG) (ε / 3) (by linarith)
  refine ⟨max 1 M, fun α hα => ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hα)
  have hα_geM : M ≤ α := le_trans (le_max_right _ _) hα
  let αp : PosReal := ⟨α, hα_pos⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), R.evalReal_pos hα_pos]
  have hG_err : ‖α • R.U αp G - G‖ < ε / 3 := by
    have h := hM α hα_geM
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), R.evalReal_pos hα_pos] at h
  have hU_err : ‖α • R.U αp (F - G)‖ ≤ ‖F - G‖ := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
    calc α * ‖R.U αp (F - G)‖
        ≤ α * (‖R.U αp‖ * ‖F - G‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (le_of_lt hα_pos)
      _ ≤ α * (α⁻¹ * ‖F - G‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (R.norm_le αp) (norm_nonneg _)) (le_of_lt hα_pos)
      _ = ‖F - G‖ := by field_simp [hα_pos.ne']
  have hdecomp : α • R.U αp F - F =
      α • R.U αp (F - G) + (α • R.U αp G - G) - (F - G) := by
    rw [map_sub, smul_sub]; abel
  rw [hdecomp]
  calc ‖α • R.U αp (F - G) + (α • R.U αp G - G) - (F - G)‖
      ≤ ‖α • R.U αp (F - G) + (α • R.U αp G - G)‖ + ‖F - G‖ := norm_sub_le _ _
    _ ≤ ‖α • R.U αp (F - G)‖ + ‖α • R.U αp G - G‖ + ‖F - G‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε := by linarith

/-- **Theorem 4.11(2), Step 3 (`paper/manuscript.md`, Section 4.4):**
If `‖α • R.evalReal α F - F‖ → 0` as `α → +∞` for every `F ∈ C(K, ℝ)`, then every `U α` is
injective (`LinearMap.ker (R.U α).toLinearMap = ⊥`). -/
theorem ker_U_eq_bot_of_norm_tendsto {K : Type*} [MetricSpace K] [CompactSpace K]
    (R : RayResolvent K)
    (htend : ∀ F : C(K, ℝ), Tendsto (fun α : ℝ => ‖α • R.evalReal α F - F‖) atTop (nhds 0))
    (α : PosReal) :
    LinearMap.ker (R.U α).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro F hF
  have hUF : R.U α F = 0 := hF
  have hU_all : ∀ β : PosReal, R.U β F = 0 := by
    intro β
    have hres := congrArg (fun T : C(K, ℝ) →L[ℝ] C(K, ℝ) => T F) (R.resolvent_id β α)
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hUF, map_zero, smul_zero, sub_zero] at hres
    exact hres
  have hlim := htend F
  have hev : (fun β : ℝ => ‖β • R.evalReal β F - F‖) =ᶠ[atTop] (fun _ => ‖F‖) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [R.evalReal_pos hβ, hU_all ⟨β, hβ⟩, smul_zero, zero_sub, norm_neg]
  have hconst : Tendsto (fun _ : ℝ => ‖F‖) atTop (nhds 0) := hlim.congr' hev
  have hnorm0 : ‖F‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact norm_eq_zero.mp hnorm0

/-- **Theorem 4.11(2), `(i) ⇒ (ii)` Complete Bridge (`paper/manuscript.md`, Section 4.4):**
If `K₀ = K` (no Ray branch points), then under `RieszDualRep K`:
1. `Range(U 1)` is norm-dense in `C(K, ℝ)`;
2. `‖α • R.evalReal α F - F‖ → 0` continuously as `α → +∞` for every `F ∈ C(K, ℝ)`;
3. every `R.U α` is injective. -/
theorem theorem_4_11_2_i_imp_ii {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {R : RayResolvent K} (S : RaySemigroupOn K R)
    (hRiesz : RieszDualRep K)
    (hK0 : nonBranchingSet S = Set.univ) :
    Dense (Set.range (R.U ⟨1, zero_lt_one⟩)) ∧
    (∀ F : C(K, ℝ), Tendsto (fun α : ℝ => ‖α • R.evalReal α F - F‖) atTop (nhds 0)) ∧
    (∀ α : PosReal, LinearMap.ker (R.U α).toLinearMap = ⊥) := by
  have hdense := dense_range_U_one_of_K0_eq_univ S hRiesz hK0
  have htend := resolvent_norm_tendsto_of_dense_range R hdense
  exact ⟨hdense, htend, ker_U_eq_bot_of_norm_tendsto R htend⟩

/-! ## 7. Axiom Verification

```lean
#print axioms CompactMC.B_tower_closure_R_invariant
#print axioms CompactMC.bochner_resolvent_norm_le
#print axioms CompactMC.resolvent_lip_rat
#print axioms CompactMC.resolvent_extend_real
#print axioms CompactMC.resolvent_extend_pos_conservative
#print axioms CompactMC.character_separation
#print axioms CompactMC.resolvent_range_norm_cont
#print axioms CompactMC.supermedian_monotone
#print axioms CompactMC.C1_diff_dense
#print axioms CompactMC.K0_isGδ
#print axioms CompactMC.K0_polishSpace
#print axioms CompactMC.P0_K0_eq_one
#print axioms CompactMC.Cb_feller_of_preserves_C
#print axioms CompactMC.not_C0_feller_of_branch_closed
#print axioms CompactMC.dense_range_U_one_of_K0_eq_univ
#print axioms CompactMC.resolvent_norm_tendsto_on_range
#print axioms CompactMC.resolvent_norm_tendsto_of_dense_range
#print axioms CompactMC.ker_U_eq_bot_of_norm_tendsto
#print axioms CompactMC.theorem_4_11_2_i_imp_ii
```
-/

end CompactMC



