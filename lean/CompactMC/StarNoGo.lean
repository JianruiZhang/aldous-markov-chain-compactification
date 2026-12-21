import Mathlib

set_option autoImplicit false

open scoped Topology BigOperators
open MeasureTheory Set Filter

namespace CompactMC

/-!
# Topology-Independent `C₀`-Feller No-Go Theorem & Two-Hub Star Spectral Analysis

This module formalizes Section 6 of `paper/manuscript.md` as a completely standalone file
with zero `sorry`, zero `admit`, and zero custom axioms:

- **Part A — Section 6.3 (Theorem 6.5)**: `onePointExtend`, `no_locally_compact_C0_feller_realization`
  (pure Mathlib topology on `OnePoint S` and `ZeroAtInftyContinuousMap S ℝ`, zero external axioms).
- **Part B — Sections 6.1, 6.2, 6.4**:
  - **Lemma 6.2(2)–(3)**: `Φ_star`, `star_root_in_bracket`, `star_root_lt_four_thirds`,
    `star_eigfn_norm_le_pow_two`
  - **Theorem 6.4(2)**: `exp_star_condA_wStar_impossible`
  - **Proposition 6.7(2)–(3)**: `sqrtstar_UD_diverges`, `exp_neg_mul_one_sub_exp_neg_le`,
    `leaf_jump_linf_bound`
-/

/-! ## Part A — Theorem 6.5: Topology-Independent `C₀`-Feller No-Go -/

/-- Continuous extension of `f ∈ C₀(S, ℝ)` to the Alexandroff one-point compactification
`OnePoint S`, mapping `OnePoint.infty ↦ 0` and `(x : OnePoint S) ↦ f x`. -/
def onePointExtend {S : Type*} [TopologicalSpace S] [T2Space S]
    (f : ZeroAtInftyContinuousMap S ℝ) : C(OnePoint S, ℝ) where
  toFun := OnePoint.rec (0 : ℝ) (fun x => f x)
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    let g : OnePoint S → ℝ := OnePoint.rec (0 : ℝ) (fun x => f x)
    have hpre : ((↑) : S → OnePoint S) ⁻¹' (g ⁻¹' U) = f ⁻¹' U := by
      ext x; rfl
    have hpre_open : IsOpen (((↑) : S → OnePoint S) ⁻¹' (g ⁻¹' U)) := by
      rw [hpre]; exact hU.preimage f.continuous
    have hcl : IsClosed (((↑) : S → OnePoint S) ⁻¹' (g ⁻¹' U))ᶜ := hpre_open.isClosed_compl
    have hcomp_imp : OnePoint.infty ∈ g ⁻¹' U →
        IsCompact (((↑) : S → OnePoint S) ⁻¹' (g ⁻¹' U))ᶜ := by
      intro h0U
      have h0 : (0 : ℝ) ∈ U := h0U
      have hmem : f ⁻¹' U ∈ cocompact S := f.zero_at_infty' (hU.mem_nhds h0)
      obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hmem
      exact hK_comp.of_isClosed_subset hcl (by
        rw [hpre]
        exact Set.compl_subset_comm.mp hK_sub)
    rw [OnePoint.isOpen_def]
    exact ⟨hcomp_imp, hpre_open⟩

@[simp] lemma onePointExtend_infty {S : Type*} [TopologicalSpace S] [T2Space S]
    (f : ZeroAtInftyContinuousMap S ℝ) :
    onePointExtend f OnePoint.infty = 0 := rfl

@[simp] lemma onePointExtend_coe {S : Type*} [TopologicalSpace S] [T2Space S]
    (f : ZeroAtInftyContinuousMap S ℝ) (x : S) :
    onePointExtend f (x : OnePoint S) = f x := rfl

/-- Restrict a continuous function `g : C(OnePoint S, ℝ)` vanishing at `OnePoint.infty`
to an element of `C₀(S, ℝ)`. -/
def restrictFromOnePoint {S : Type*} [TopologicalSpace S] [T2Space S]
    (g : C(OnePoint S, ℝ)) (hg : g OnePoint.infty = 0) : ZeroAtInftyContinuousMap S ℝ where
  toFun := fun x => g (x : OnePoint S)
  continuous_toFun := g.continuous.comp OnePoint.continuous_coe
  zero_at_infty' := by
    have htend_coe :
        Tendsto ((↑) : S → OnePoint S) (cocompact S) (nhds (OnePoint.infty : OnePoint S)) := by
      rw [Filter.tendsto_def]
      intro u hu
      obtain ⟨v, hvu, hv_open, hinf_v⟩ := mem_nhds_iff.mp hu
      have hcomp_v : IsCompact (((↑) : S → OnePoint S) ⁻¹' v)ᶜ := by
        rw [OnePoint.isOpen_def] at hv_open
        exact hv_open.1 hinf_v
      refine Filter.mem_of_superset ?_ (Set.preimage_mono hvu)
      refine mem_cocompact.mpr ⟨(((↑) : S → OnePoint S) ⁻¹' v)ᶜ, hcomp_v, ?_⟩
      simp
    have hcomp := (g.continuous.tendsto OnePoint.infty).comp htend_coe
    exact hg ▸ hcomp

@[simp] lemma restrictFromOnePoint_apply {S : Type*} [TopologicalSpace S] [T2Space S]
    (g : C(OnePoint S, ℝ)) (hg : g OnePoint.infty = 0) (x : S) :
    restrictFromOnePoint g hg x = g (x : OnePoint S) := rfl

lemma onePointExtend_restrictFromOnePoint {S : Type*} [TopologicalSpace S] [T2Space S]
    (g : C(OnePoint S, ℝ)) (hg : g OnePoint.infty = 0) (z : OnePoint S) :
    onePointExtend (restrictFromOnePoint g hg) z = g z := by
  refine OnePoint.rec ?_ ?_ z
  · simp [hg]
  · intro x; simp

/-- **Theorem 6.5 (Topology-Independent `C₀`-Feller No-Go, `paper/manuscript.md`, Section 6.3):**
There is no locally compact Hausdorff space `S` carrying distinct points `a ≠ b`, a sequence
`ℓ : ℕ → S`, and a family `P : ℝ → C₀(S, ℝ) → C₀(S, ℝ)` that is pointwise right-continuous at `0`
and splits along `ℓ` into the `50/50` average of `a` and `b` for every `t > 0`. -/
theorem no_locally_compact_C0_feller_realization
    (S : Type*) [TopologicalSpace S] [LocallyCompactSpace S] [T2Space S]
    (a b : S) (hab : a ≠ b) (ℓ : ℕ → S)
    (P : ℝ → ZeroAtInftyContinuousMap S ℝ → ZeroAtInftyContinuousMap S ℝ)
    (h_feller_zero : ∀ (f : ZeroAtInftyContinuousMap S ℝ) (y : S),
      Tendsto (fun t => P t f y) (nhdsWithin 0 (Ioi 0)) (nhds (f y)))
    (h_jump_split : ∀ (t : ℝ), 0 < t → ∀ (f : ZeroAtInftyContinuousMap S ℝ),
      Tendsto (fun n => P t f (ℓ n)) atTop (nhds ((P t f a + P t f b) / 2))) :
    False := by
  -- Step 1: Compactness of `OnePoint S` gives a cluster point `z` of `(ℓ n : OnePoint S)`.
  have : (Filter.map (fun n : ℕ => (ℓ n : OnePoint S)) atTop).NeBot :=
    Filter.map_neBot
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_clusterPt (f := Filter.map (fun n : ℕ => (ℓ n : OnePoint S)) atTop)
    (by simp)
  -- Step 2: For any `t > 0` and `f ∈ C₀(S, ℝ)`, continuity at `z` + `h_jump_split` forces
  -- `onePointExtend (P t f) z = (P t f a + P t f b) / 2`.
  have h_split_z : ∀ (t : ℝ), 0 < t → ∀ (f : ZeroAtInftyContinuousMap S ℝ),
      onePointExtend (P t f) z = (P t f a + P t f b) / 2 := by
    intro t ht f
    let g := onePointExtend (P t f)
    let F : Filter (OnePoint S) := nhds z ⊓ Filter.map (fun n : ℕ => (ℓ n : OnePoint S)) atTop
    have : F.NeBot := hz
    have h1 : Tendsto g F (nhds (g z)) := (g.continuous.tendsto z).mono_left inf_le_left
    have h2 : Tendsto g F (nhds ((P t f a + P t f b) / 2)) := by
      have hm : Tendsto g (Filter.map (fun n : ℕ => (ℓ n : OnePoint S)) atTop)
          (nhds ((P t f a + P t f b) / 2)) := by
        rw [Filter.tendsto_map'_iff]
        simpa [g, Function.comp_def] using h_jump_split t ht f
      exact hm.mono_left inf_le_right
    exact tendsto_nhds_unique h1 h2
  -- Step 3: Let `t → 0+` to get `onePointExtend f z = (f a + f b) / 2` for all `f ∈ C₀(S, ℝ)`.
  have h_avg : ∀ f : ZeroAtInftyContinuousMap S ℝ,
      onePointExtend f z = (f a + f b) / 2 := by
    intro f
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hRHS : Tendsto (fun t : ℝ => (P t f a + P t f b) / 2)
        (nhdsWithin 0 (Ioi 0)) (nhds ((f a + f b) / 2)) :=
      ((h_feller_zero f a).add (h_feller_zero f b)).div_const 2
    have hLHS : Tendsto (fun t : ℝ => onePointExtend (P t f) z)
        (nhdsWithin 0 (Ioi 0)) (nhds (onePointExtend f z)) := by
      refine OnePoint.rec ?_ ?_ z
      · simp
      · intro x
        simpa using h_feller_zero f x
    have hLHS' : Tendsto (fun t : ℝ => (P t f a + P t f b) / 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (onePointExtend f z)) :=
      hLHS.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact h_split_z t ht f)
    exact tendsto_nhds_unique hLHS' hRHS
  -- Helper: apply `h_avg` to any `g : C(OnePoint S, ℝ)` vanishing at `OnePoint.infty`.
  have h_avg_C : ∀ (g : C(OnePoint S, ℝ)), g OnePoint.infty = 0 →
      g z = (g (a : OnePoint S) + g (b : OnePoint S)) / 2 := by
    intro g hg
    have h := h_avg (restrictFromOnePoint g hg)
    rw [onePointExtend_restrictFromOnePoint] at h
    exact h
  -- Step 4: Rule out all four positions of `z` using Urysohn's lemma on compact Hausdorff `OnePoint S`.
  have hca : (a : OnePoint S) ≠ OnePoint.infty := OnePoint.coe_ne_infty a
  have hcb : (b : OnePoint S) ≠ OnePoint.infty := OnePoint.coe_ne_infty b
  have hcab : (a : OnePoint S) ≠ (b : OnePoint S) := fun h => hab (OnePoint.coe_eq_coe.mp h)
  revert h_avg_C
  refine OnePoint.rec ?_ ?_ z
  · -- Case `z = OnePoint.infty`: `0 = (1 + 1) / 2`.
    intro h_avg_C
    have hs : IsClosed ({OnePoint.infty} : Set (OnePoint S)) := isClosed_singleton
    have ht : IsClosed ({(a : OnePoint S), (b : OnePoint S)} : Set (OnePoint S)) :=
      isClosed_singleton.union isClosed_singleton
    have hd : Disjoint ({OnePoint.infty} : Set (OnePoint S))
        {(a : OnePoint S), (b : OnePoint S)} := by
      rw [Set.disjoint_left]
      rintro w rfl (h | h)
      · exact hca h.symm
      · exact hcb h.symm
    obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
    have h0 : g OnePoint.infty = 0 := hg0 (by simp)
    have ha1 : g (a : OnePoint S) = 1 := hg1 (by simp)
    have hb1 : g (b : OnePoint S) = 1 := hg1 (by simp)
    have heq := h_avg_C g h0
    linarith
  · intro x h_avg_C
    by_cases hxa : x = a
    · -- Case `z = some a`: `1 = (1 + 0) / 2`.
      subst hxa
      have hs : IsClosed ({OnePoint.infty, (b : OnePoint S)} : Set (OnePoint S)) :=
        isClosed_singleton.union isClosed_singleton
      have ht : IsClosed ({(x : OnePoint S)} : Set (OnePoint S)) := isClosed_singleton
      have hd : Disjoint ({OnePoint.infty, (b : OnePoint S)} : Set (OnePoint S))
          {(x : OnePoint S)} := by
        rw [Set.disjoint_left]
        rintro w (rfl | rfl) hw
        · exact hca hw.symm
        · exact hcab hw.symm
      obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
      have h0 : g OnePoint.infty = 0 := hg0 (by simp)
      have hb0 : g (b : OnePoint S) = 0 := hg0 (by simp)
      have ha1 : g (x : OnePoint S) = 1 := hg1 (by simp)
      have heq := h_avg_C g h0
      linarith
    · by_cases hxb : x = b
      · -- Case `z = some b`: `1 = (0 + 1) / 2`.
        subst hxb
        have hs : IsClosed ({OnePoint.infty, (a : OnePoint S)} : Set (OnePoint S)) :=
          isClosed_singleton.union isClosed_singleton
        have ht : IsClosed ({(x : OnePoint S)} : Set (OnePoint S)) := isClosed_singleton
        have hd : Disjoint ({OnePoint.infty, (a : OnePoint S)} : Set (OnePoint S))
            {(x : OnePoint S)} := by
          rw [Set.disjoint_left]
          rintro w (rfl | rfl) hw
          · exact hcb hw.symm
          · exact hcab hw
        obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
        have h0 : g OnePoint.infty = 0 := hg0 (by simp)
        have ha0 : g (a : OnePoint S) = 0 := hg0 (by simp)
        have hb1 : g (x : OnePoint S) = 1 := hg1 (by simp)
        have heq := h_avg_C g h0
        linarith
      · -- Case `z = some x` with `x ≠ a` and `x ≠ b`: `0 = (1 + 1) / 2`.
        have hs : IsClosed ({OnePoint.infty, (x : OnePoint S)} : Set (OnePoint S)) :=
          isClosed_singleton.union isClosed_singleton
        have ht : IsClosed ({(a : OnePoint S), (b : OnePoint S)} : Set (OnePoint S)) :=
          isClosed_singleton.union isClosed_singleton
        have hd : Disjoint ({OnePoint.infty, (x : OnePoint S)} : Set (OnePoint S))
            {(a : OnePoint S), (b : OnePoint S)} := by
          rw [Set.disjoint_left]
          rintro w (rfl | rfl) (h | h)
          · exact hca h.symm
          · exact hcb h.symm
          · exact hxa (OnePoint.coe_eq_coe.mp h)
          · exact hxb (OnePoint.coe_eq_coe.mp h)
        obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
        have h0 : g OnePoint.infty = 0 := hg0 (by simp)
        have hx0 : g (x : OnePoint S) = 0 := hg0 (by simp)
        have ha1 : g (a : OnePoint S) = 1 := hg1 (by simp)
        have hb1 : g (b : OnePoint S) = 1 := hg1 (by simp)
        have heq := h_avg_C g h0
        linarith

/-! ## Part B — Two-Hub Star Spectral Bounds & Regularity Hierarchy -/

/-! ### B.1. Lemma 6.2(2)–(3): Secular Equation and Exact `star` Bound -/

/-- Individual term `2^(-(m+2)) / (2^(m+1) - κ)` of the `star` secular function `Φ_star`. -/
noncomputable def starTerm (m : ℕ) (κ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(m + 2 : ℤ)) / ((2 : ℝ) ^ (m + 1) - κ)

/-- Secular function `Φ_star(κ) = ∑' m, 2^(-(m+2)) / (2^(m+1) - κ)` of the two-hub star chain. -/
noncomputable def Φ_star (κ : ℝ) : ℝ :=
  ∑' m : ℕ, starTerm m κ

private lemma zpow_neg_two_eq (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma starTerm_pos_of_lt {m : ℕ} {κ : ℝ} (h : κ < (2 : ℝ) ^ (m + 1)) :
    0 < starTerm m κ :=
  div_pos (by rw [show -(m + 2 : ℤ) = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]; positivity)
    (by linarith)

private lemma starTerm_tail_bound {n k : ℕ} {κ : ℝ} (hκ : κ ≤ (2 : ℝ) ^ (n + 2)) :
    0 ≤ starTerm (k + (n + 2)) κ ∧ starTerm (k + (n + 2)) κ ≤ ((2 : ℝ) ^ (k + n + 4))⁻¹ := by
  have hden_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + (n + 2) + 1) - κ := by
    have hpow : (2 : ℝ) ^ (n + 3) ≤ (2 : ℝ) ^ (k + (n + 2) + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h1 : (2 : ℝ) ^ (n + 2) ≥ 1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h2 : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
    linarith
  have hnum_eq : (2 : ℝ) ^ (-((k + (n + 2) : ℕ) + 2 : ℤ)) = ((2 : ℝ) ^ (k + n + 4))⁻¹ := by
    rw [show -((k + (n + 2) : ℕ) + 2 : ℤ) = -((k + n + 4 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg_two_eq]
  unfold starTerm
  rw [hnum_eq]
  exact ⟨div_nonneg (by positivity) (by linarith), div_le_self (by positivity) hden_ge⟩

private lemma summable_starTerm_tail {n : ℕ} {κ : ℝ} (hκ : κ ≤ (2 : ℝ) ^ (n + 2)) :
    Summable (fun k : ℕ => starTerm (k + (n + 2)) κ) := by
  have hgeom : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ (n + 4))⁻¹) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine Summable.of_nonneg_of_le (fun k => (starTerm_tail_bound hκ).1) (fun k => ?_) hgeom
  refine le_trans (starTerm_tail_bound hκ).2 (le_of_eq ?_)
  have hpow : (2 : ℝ) ^ (k + n + 4) = (2 : ℝ) ^ k * (2 : ℝ) ^ (n + 4) := by
    rw [← pow_add, add_assoc]
  rw [hpow, mul_inv, one_div, inv_pow]

private lemma summable_starTerm_of_le {n : ℕ} {κ : ℝ} (hκ : κ ≤ (2 : ℝ) ^ (n + 2)) :
    Summable (fun m : ℕ => starTerm m κ) :=
  (summable_nat_add_iff (n + 2)).mp (summable_starTerm_tail hκ)

private lemma Φ_star_split (n : ℕ) {κ : ℝ} (hκ : κ ≤ (2 : ℝ) ^ (n + 2)) :
    Φ_star κ =
      (∑ m ∈ Finset.range n, starTerm m κ) +
      starTerm n κ + starTerm (n + 1) κ +
      (∑' k : ℕ, starTerm (k + (n + 2)) κ) := by
  unfold Φ_star
  rw [← (summable_starTerm_of_le hκ).sum_add_tsum_nat_add (n + 2),
    Finset.sum_range_succ, Finset.sum_range_succ]

private lemma Φ_star_strictMonoOn_Ioo (n : ℕ) :
    StrictMonoOn Φ_star (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) := by
  intro x hx y hy hxy
  rw [Φ_star_split n (le_of_lt hx.2), Φ_star_split n (le_of_lt hy.2)]
  have hpref : ∑ m ∈ Finset.range n, starTerm m x ≤ ∑ m ∈ Finset.range n, starTerm m y := by
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hlt_x : (2 : ℝ) ^ (m + 1) < x := lt_of_le_of_lt hpow (lt_trans (by
      have : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
      exact this) hx.1)
    have hlt_y : (2 : ℝ) ^ (m + 1) < y := lt_trans hlt_x hxy
    have hnum_pos : 0 < (2 : ℝ) ^ (-(m + 2 : ℤ)) := by
      rw [show -(m + 2 : ℤ) = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]; positivity
    unfold starTerm
    rw [show (2 : ℝ) ^ (m + 1) - x = -(x - (2 : ℝ) ^ (m + 1)) by ring,
      show (2 : ℝ) ^ (m + 1) - y = -(y - (2 : ℝ) ^ (m + 1)) by ring, div_neg, div_neg]
    have hdiv := div_le_div_of_nonneg_left (le_of_lt hnum_pos) (by linarith : 0 < x - (2 : ℝ) ^ (m + 1))
      (by linarith : x - (2 : ℝ) ^ (m + 1) ≤ y - (2 : ℝ) ^ (m + 1))
    linarith
  have hn_lt : starTerm n x < starTerm n y := by
    have hnum_pos : 0 < (2 : ℝ) ^ (-(n + 2 : ℤ)) := by
      rw [show -(n + 2 : ℤ) = -((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]; positivity
    unfold starTerm
    rw [show (2 : ℝ) ^ (n + 1) - x = -(x - (2 : ℝ) ^ (n + 1)) by ring,
      show (2 : ℝ) ^ (n + 1) - y = -(y - (2 : ℝ) ^ (n + 1)) by ring, div_neg, div_neg]
    have hdiv := div_lt_div_of_pos_left hnum_pos (by linarith [hx.1] : 0 < x - (2 : ℝ) ^ (n + 1))
      (by linarith : x - (2 : ℝ) ^ (n + 1) < y - (2 : ℝ) ^ (n + 1))
    linarith
  have hn1_lt : starTerm (n + 1) x < starTerm (n + 1) y := by
    have hnum_pos : 0 < (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) := by
      rw [show -((n + 1 : ℕ) + 2 : ℤ) = -((n + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]; positivity
    unfold starTerm
    exact div_lt_div_of_pos_left hnum_pos (by linarith [hy.2]) (by linarith)
  have htail_le : ∑' k : ℕ, starTerm (k + (n + 2)) x ≤ ∑' k : ℕ, starTerm (k + (n + 2)) y := by
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_starTerm_tail (le_of_lt hx.2))
      (summable_starTerm_tail (le_of_lt hy.2))
    have hpow : (2 : ℝ) ^ (n + 2) < (2 : ℝ) ^ (k + (n + 2) + 1) :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hnum_pos : 0 < (2 : ℝ) ^ (-((k + (n + 2) : ℕ) + 2 : ℤ)) := by
      rw [show -((k + (n + 2) : ℕ) + 2 : ℤ) = -((k + n + 4 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]
      positivity
    unfold starTerm
    exact div_le_div_of_nonneg_left (le_of_lt hnum_pos) (by linarith [hy.2]) (by linarith)
  linarith

private lemma Φ_star_continuousOn_Ioo (n : ℕ) :
    ContinuousOn Φ_star (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) := by
  have heq : EqOn Φ_star
      (fun κ => (∑ m ∈ Finset.range n, starTerm m κ) + starTerm n κ + starTerm (n + 1) κ +
        ∑' k : ℕ, starTerm (k + (n + 2)) κ)
      (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) :=
    fun κ hκ => Φ_star_split n (le_of_lt hκ.2)
  refine ContinuousOn.congr ?_ heq
  have hpref : ContinuousOn (fun κ => ∑ m ∈ Finset.range n, starTerm m κ)
      (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) := by
    have hterm : ∀ m < n, ContinuousOn (starTerm m) (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) := by
      intro m hm_lt
      refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun κ hκ => ?_)
      have hpow : (2 : ℝ) ^ (m + 1) < (2 : ℝ) ^ (n + 1) :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      exact sub_ne_zero.mpr (ne_of_lt (lt_trans hpow hκ.1))
    have hsum_k : ∀ k ≤ n, ContinuousOn (fun κ => ∑ m ∈ Finset.range k, starTerm m κ)
        (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) := by
      intro k hk
      induction k with
      | zero => simp [continuousOn_const]
      | succ k ih =>
        simp only [Finset.sum_range_succ]
        exact (ih (Nat.le_of_succ_le hk)).add (hterm k hk)
    exact hsum_k n le_rfl
  have hn_cont : ContinuousOn (starTerm n) (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun κ hκ => sub_ne_zero.mpr (ne_of_lt hκ.1))
  have hn1_cont : ContinuousOn (starTerm (n + 1)) (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun κ hκ => sub_ne_zero.mpr (ne_of_gt hκ.2))
  have htail_cont : ContinuousOn (fun κ => ∑' k : ℕ, starTerm (k + (n + 2)) κ)
      (Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2))) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (u := fun k : ℕ => ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ (n + 4))⁻¹)
      (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      (fun k x => ?_)
    · refine continuous_const.div (continuous_const.sub continuous_subtype_val) (fun x => ?_)
      have hpow : (2 : ℝ) ^ (n + 2) < (2 : ℝ) ^ (k + (n + 2) + 1) :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      exact sub_ne_zero.mpr (ne_of_gt (lt_trans x.2.2 hpow))
    · have hb := starTerm_tail_bound (n := n) (k := k) (le_of_lt x.2.2)
      rw [Real.norm_of_nonneg hb.1]
      refine le_trans hb.2 (le_of_eq ?_)
      have hpow : (2 : ℝ) ^ (k + n + 4) = (2 : ℝ) ^ k * (2 : ℝ) ^ (n + 4) := by
        rw [← pow_add, add_assoc]
      rw [hpow, mul_inv, one_div, inv_pow]
  exact ((hpref.add hn_cont).add hn1_cont).add htail_cont

/-- **Lemma 6.2(2) (`paper/manuscript.md`, Section 6.1):**
For every `n : ℕ` (with `r_n = 2^(n+1)`), there exists a unique root
`κ_n ∈ (2^(n+1), 2^(n+2))` of the secular equation `Φ_star κ = -1/3`. -/
theorem star_root_in_bracket (n : ℕ) :
    ∃! κ : ℝ, κ ∈ Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2)) ∧ Φ_star κ = -(1 / 3 : ℝ) := by
  let a : ℝ := (2 : ℝ) ^ (n + 1)
  let b : ℝ := (2 : ℝ) ^ (n + 2)
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    dsimp [a, b]
    rw [show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by rw [pow_succ]; ring]
    linarith [ha_pos]
  have hαn_pos : 0 < (2 : ℝ) ^ (-(n + 2 : ℤ)) := by
    rw [show -(n + 2 : ℤ) = -((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]; positivity
  have hαn1_pos : 0 < (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) := by
    rw [show -((n + 1 : ℕ) + 2 : ℤ) = -((n + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]
    positivity
  -- Uniform lower bound on `Φ_star` prefix and upper bound on `Φ_star` tail on `Ioo a b`.
  let U_tail : ℝ := 2 * ((2 : ℝ) ^ (n + 4))⁻¹
  have htail_le : ∀ κ ∈ Ioo a b, ∑' k : ℕ, starTerm (k + (n + 2)) κ ≤ U_tail := by
    intro κ hκ
    have hgeom : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ (n + 4))⁻¹) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    calc ∑' k : ℕ, starTerm (k + (n + 2)) κ
        ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ (n + 4))⁻¹ := by
            refine Summable.tsum_le_tsum (fun k => ?_)
              (summable_starTerm_tail (le_of_lt hκ.2)) hgeom
            refine le_trans (starTerm_tail_bound (le_of_lt hκ.2)).2 (le_of_eq ?_)
            have hpow : (2 : ℝ) ^ (k + n + 4) = (2 : ℝ) ^ k * (2 : ℝ) ^ (n + 4) := by
              rw [← pow_add, add_assoc]
            rw [hpow, mul_inv, one_div, inv_pow]
      _ = U_tail := by
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            dsimp [U_tail]; norm_num
  have htail_nn : ∀ κ ∈ Ioo a b, 0 ≤ ∑' k : ℕ, starTerm (k + (n + 2)) κ := fun κ hκ =>
    tsum_nonneg (fun k => (starTerm_tail_bound (le_of_lt hκ.2)).1)
  have hpref_nonpos : ∀ κ ∈ Ioo a b, ∑ m ∈ Finset.range n, starTerm m κ ≤ 0 := by
    intro κ hκ
    refine Finset.sum_nonpos (fun m hm => ?_)
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hpow : (2 : ℝ) ^ (m + 1) < a :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    exact div_nonpos_of_nonneg_of_nonpos
      (by rw [show -(m + 2 : ℤ) = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]; positivity)
      (by linarith [hκ.1])
  have hpref_lb : ∀ κ ∈ Ioo a b, -(∑ m ∈ Finset.range n, (2 : ℝ) ^ (-(m + 2 : ℤ)) / (a - (2 : ℝ) ^ (m + 1))) ≤
      ∑ m ∈ Finset.range n, starTerm m κ := by
    intro κ hκ
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hpow : (2 : ℝ) ^ (m + 1) < a :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hnum_nn : 0 ≤ (2 : ℝ) ^ (-(m + 2 : ℤ)) := by
      rw [show -(m + 2 : ℤ) = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]; positivity
    unfold starTerm
    rw [show (2 : ℝ) ^ (m + 1) - κ = -(κ - (2 : ℝ) ^ (m + 1)) by ring, div_neg]
    have hdiv := div_le_div_of_nonneg_left hnum_nn (by linarith : 0 < a - (2 : ℝ) ^ (m + 1))
      (by linarith [hκ.1] : a - (2 : ℝ) ^ (m + 1) ≤ κ - (2 : ℝ) ^ (m + 1))
    linarith
  -- Choose `x₁ ∈ (a, (a+b)/2)` with `Φ_star x₁ < -1/3`.
  let U1 : ℝ := (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / ((b - a) / 2) + U_tail + 1
  have hU1_pos : 0 < U1 := by
    dsimp [U1, U_tail]; positivity
  let ε₁ : ℝ := min ((b - a) / 4) ((2 : ℝ) ^ (-(n + 2 : ℤ)) / (2 * U1))
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (by positivity)
  let x₁ : ℝ := a + ε₁
  have hx₁_mem : x₁ ∈ Ioo a b := ⟨by linarith, by have := min_le_left ((b - a) / 4) ((2 : ℝ) ^ (-(n + 2 : ℤ)) / (2 * U1)); linarith⟩
  have hx₁_val : Φ_star x₁ < -(1 / 3 : ℝ) := by
    rw [Φ_star_split n (le_of_lt hx₁_mem.2)]
    have h1 := hpref_nonpos x₁ hx₁_mem
    have h4 := htail_le x₁ hx₁_mem
    have h3 : starTerm (n + 1) x₁ ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / ((b - a) / 2) := by
      unfold starTerm
      have hden : (b - a) / 2 ≤ b - x₁ := by
        have := min_le_left ((b - a) / 4) ((2 : ℝ) ^ (-(n + 2 : ℤ)) / (2 * U1))
        dsimp [x₁]; linarith
      exact div_le_div_of_nonneg_left (le_of_lt hαn1_pos) (by linarith) hden
    have h2 : starTerm n x₁ ≤ -2 * U1 := by
      unfold starTerm
      have hε_le : ε₁ ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) / (2 * U1) := min_le_right _ _
      have hden_eq : (2 : ℝ) ^ (n + 1) - x₁ = -ε₁ := by dsimp [x₁, a]; ring
      rw [hden_eq, div_neg]
      have hmul : 2 * U1 * ε₁ ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * U1)).mp hε_le; linarith
      have hdiv : 2 * U1 ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) / ε₁ := (le_div_iff₀ hε₁_pos).mpr hmul
      linarith
    have hU_nn : 0 ≤ U_tail := by dsimp [U_tail]; positivity
    have hX_nn : 0 ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / ((b - a) / 2) := by positivity
    have hU1_eq : U1 = (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / ((b - a) / 2) + U_tail + 1 := rfl
    calc ∑ m ∈ Finset.range n, starTerm m x₁ + starTerm n x₁ + starTerm (n + 1) x₁ +
          ∑' k : ℕ, starTerm (k + (n + 2)) x₁
        ≤ 0 + (-2 * U1) + (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / ((b - a) / 2) + U_tail := by
          gcongr
      _ < -(1 / 3 : ℝ) := by rw [hU1_eq]; linarith
  -- Choose `x₂ ∈ ((a+b)/2, b)` with `-1/3 < Φ_star x₂`.
  let L_pref : ℝ := ∑ m ∈ Finset.range n, (2 : ℝ) ^ (-(m + 2 : ℤ)) / (a - (2 : ℝ) ^ (m + 1))
  have hL_pref_nn : 0 ≤ L_pref := by
    refine Finset.sum_nonneg (fun m hm => ?_)
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hpow : (2 : ℝ) ^ (m + 1) < a :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    exact div_nonneg (by rw [show -(m + 2 : ℤ) = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]; positivity)
      (by linarith)
  let U2 : ℝ := L_pref + (2 : ℝ) ^ (-(n + 2 : ℤ)) / ((b - a) / 2) + 1
  have hU2_pos : 0 < U2 := by positivity
  let ε₂ : ℝ := min ((b - a) / 4) ((2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / (2 * U2))
  have hε₂_pos : 0 < ε₂ := lt_min (by linarith) (by positivity)
  let x₂ : ℝ := b - ε₂
  have hx₂_mem : x₂ ∈ Ioo a b := ⟨by have := min_le_left ((b - a) / 4) ((2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / (2 * U2)); linarith, by linarith⟩
  have hx₂_val : -(1 / 3 : ℝ) < Φ_star x₂ := by
    rw [Φ_star_split n (le_of_lt hx₂_mem.2)]
    have h1 := hpref_lb x₂ hx₂_mem
    have h4 := htail_nn x₂ hx₂_mem
    have h2 : -((2 : ℝ) ^ (-(n + 2 : ℤ)) / ((b - a) / 2)) ≤ starTerm n x₂ := by
      unfold starTerm
      have hden : (b - a) / 2 ≤ x₂ - a := by
        have := min_le_left ((b - a) / 4) ((2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / (2 * U2))
        dsimp [x₂]; linarith
      rw [show (2 : ℝ) ^ (n + 1) - x₂ = -(x₂ - a) by dsimp [a]; ring, div_neg]
      have hdiv := div_le_div_of_nonneg_left (le_of_lt hαn_pos) (by linarith) hden
      linarith
    have h3 : 2 * U2 ≤ starTerm (n + 1) x₂ := by
      unfold starTerm
      have hε_le : ε₂ ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / (2 * U2) := min_le_right _ _
      have hden_eq : (2 : ℝ) ^ (n + 1 + 1) - x₂ = ε₂ := by dsimp [x₂, b]; ring
      rw [hden_eq]
      have hmul : 2 * U2 * ε₂ ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * U2)).mp hε_le; linarith
      exact (le_div_iff₀ hε₂_pos).mpr hmul
    dsimp [U2, L_pref] at h3 h1 ⊢
    have hL_nn : 0 ≤ ∑ m ∈ Finset.range n, (2 : ℝ) ^ (-(m + 2 : ℤ)) / (a - (2 : ℝ) ^ (m + 1)) := hL_pref_nn
    have hT_nn : 0 ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) / ((b - a) / 2) := by positivity
    linarith
  have hx₁₂ : x₁ ≤ x₂ := by
    have h1 := min_le_left ((b - a) / 4) ((2 : ℝ) ^ (-(n + 2 : ℤ)) / (2 * U1))
    have h2 := min_le_left ((b - a) / 4) ((2 : ℝ) ^ (-((n + 1 : ℕ) + 2 : ℤ)) / (2 * U2))
    dsimp [x₁, x₂]; linarith
  have hsub : Icc x₁ x₂ ⊆ Ioo a b := fun κ hκ => ⟨lt_of_lt_of_le hx₁_mem.1 hκ.1, lt_of_le_of_lt hκ.2 hx₂_mem.2⟩
  obtain ⟨κ, hκ_icc, hκ_eq⟩ := intermediate_value_Icc hx₁₂
    ((Φ_star_continuousOn_Ioo n).mono hsub) ⟨le_of_lt hx₁_val, le_of_lt hx₂_val⟩
  refine ⟨κ, ⟨hsub hκ_icc, hκ_eq⟩, ?_⟩
  rintro κ' ⟨hκ'_mem, hκ'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (Φ_star_strictMonoOn_Ioo n hκ'_mem (hsub hκ_icc) hlt)) (hκ'_eq.trans hκ_eq.symm)
  · exact (ne_of_gt (Φ_star_strictMonoOn_Ioo n (hsub hκ_icc) hκ'_mem hgt)) (hκ'_eq.trans hκ_eq.symm)

/-- **Lemma 6.2(3), Sharp Upper Bound (`paper/manuscript.md`, Section 6.1):**
For every `n : ℕ`, the secular root `κ_n ∈ (2^(n+1), 2^(n+2))` satisfies
`κ_n < (4 / 3) * 2^(n+1)`. -/
theorem star_root_lt_four_thirds (n : ℕ) {κ : ℝ}
    (hκ : κ ∈ Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2)))
    (heq : Φ_star κ = -(1 / 3 : ℝ)) :
    κ < (4 / 3 : ℝ) * (2 : ℝ) ^ (n + 1) := by
  let c : ℝ := (4 / 3 : ℝ) * (2 : ℝ) ^ (n + 1)
  have hc_mem : c ∈ Ioo ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    refine ⟨by dsimp [c]; linarith, ?_⟩
    dsimp [c]
    rw [show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by rw [pow_succ]; ring]
    linarith
  have hΦ_gt : -(1 / 3 : ℝ) < Φ_star c := by
    rw [Φ_star_split n (le_of_lt hc_mem.2)]
    have htail_nn : 0 ≤ ∑' k : ℕ, starTerm (k + (n + 2)) c :=
      tsum_nonneg (fun k => (starTerm_tail_bound (le_of_lt hc_mem.2)).1)
    rcases n with _ | k
    · -- Case `n = 0`: `c = 8/3`, `-3/8 + 3/32 = -9/32 > -1/3`.
      have ht0 : starTerm 0 c = -(3 / 8 : ℝ) := by
        unfold starTerm; dsimp [c]; norm_num
      have ht1 : starTerm 1 c = (3 / 32 : ℝ) := by
        unfold starTerm; dsimp [c]; norm_num
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, ht0, ht1]
      simp only [zero_add] at htail_nn
      have h932 : -(1 / 3 : ℝ) < -(3 / 8 : ℝ) + (3 / 32 : ℝ) := by norm_num
      exact lt_of_lt_of_le h932 (le_add_of_nonneg_right htail_nn)
    · -- Case `n = k + 1 ≥ 1`: `-3/2 * 4^(-(n+1)) - 3/5 * 2^(-(n+1)) ≥ -39/160 > -1/3`.
      have hn1_pos : 0 < starTerm (k + 1 + 1) c := by
        apply starTerm_pos_of_lt; exact hc_mem.2
      have htn : starTerm (k + 1) c = -(3 / 2 : ℝ) * ((4 : ℝ) ^ (k + 2))⁻¹ := by
        unfold starTerm
        have hnum : (2 : ℝ) ^ (-((k + 1 : ℕ) + 2 : ℤ)) = ((2 : ℝ) ^ (k + 3))⁻¹ := by
          rw [show -((k + 1 : ℕ) + 2 : ℤ) = -((k + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]
        have hden : (2 : ℝ) ^ (k + 1 + 1) - c = -((1 / 3 : ℝ) * (2 : ℝ) ^ (k + 2)) := by
          dsimp [c]; ring
        have h4 : (4 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) := by
          rw [← mul_pow]; norm_num
        rw [hnum, hden, h4, show (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) by rw [pow_succ]; ring]
        field_simp [show (2 : ℝ) ^ (k + 2) ≠ 0 by positivity]
      have hpref_ge : -(3 / 5 : ℝ) * ((2 : ℝ) ^ (k + 2))⁻¹ ≤ ∑ m ∈ Finset.range (k + 1), starTerm m c := by
        have hterm_ge : ∀ m ∈ Finset.range (k + 1),
            -(6 / (5 * (2 : ℝ) ^ (k + 2))) * ((2 : ℝ) ^ (m + 2))⁻¹ ≤ starTerm m c := by
          intro m hm
          have hm_lt : m < k + 1 := Finset.mem_range.mp hm
          have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have h2k : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          have hden_ge : (5 / 6 : ℝ) * (2 : ℝ) ^ (k + 2) ≤ c - (2 : ℝ) ^ (m + 1) := by
            dsimp [c]; linarith
          have hnum_eq : (2 : ℝ) ^ (-(m + 2 : ℤ)) = ((2 : ℝ) ^ (m + 2))⁻¹ := by
            rw [show -(m + 2 : ℤ) = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg_two_eq]
          unfold starTerm
          rw [hnum_eq, show (2 : ℝ) ^ (m + 1) - c = -(c - (2 : ℝ) ^ (m + 1)) by ring, div_neg]
          have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ ((2 : ℝ) ^ (m + 2))⁻¹)
            (by positivity : 0 < (5 / 6 : ℝ) * (2 : ℝ) ^ (k + 2)) hden_ge
          have heq' : ((2 : ℝ) ^ (m + 2))⁻¹ / ((5 / 6 : ℝ) * (2 : ℝ) ^ (k + 2)) =
              (6 / (5 * (2 : ℝ) ^ (k + 2))) * ((2 : ℝ) ^ (m + 2))⁻¹ := by
            field_simp [show (2 : ℝ) ^ (k + 2) ≠ 0 by positivity]
          linarith
        have hsum_geom : ∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ (m + 2))⁻¹ ≤ 1 / 2 := by
          have hgeom : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ m) * (1 / 4 : ℝ)) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
          have hle := hgeom.sum_le_tsum (Finset.range (k + 1)) (fun m _ => by positivity)
          have hcongr : ∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ (m + 2))⁻¹ =
              ∑ m ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ m) * (1 / 4 : ℝ) := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [pow_add, mul_inv, one_div, inv_pow]; norm_num
          rw [hcongr]
          refine le_trans hle (le_of_eq ?_)
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        calc -(3 / 5 : ℝ) * ((2 : ℝ) ^ (k + 2))⁻¹
            = -(6 / (5 * (2 : ℝ) ^ (k + 2))) * (1 / 2 : ℝ) := by
                field_simp [show (2 : ℝ) ^ (k + 2) ≠ 0 by positivity]; ring
          _ ≤ -(6 / (5 * (2 : ℝ) ^ (k + 2))) * ∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ (m + 2))⁻¹ := by
                have hc_pos : 0 ≤ 6 / (5 * (2 : ℝ) ^ (k + 2)) := by positivity
                nlinarith
          _ = ∑ m ∈ Finset.range (k + 1), -(6 / (5 * (2 : ℝ) ^ (k + 2))) * ((2 : ℝ) ^ (m + 2))⁻¹ := by
                rw [← Finset.mul_sum]
          _ ≤ ∑ m ∈ Finset.range (k + 1), starTerm m c := Finset.sum_le_sum hterm_ge
      have h4_le : ((4 : ℝ) ^ (k + 2))⁻¹ ≤ 1 / 16 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by
          calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
            _ ≤ (4 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega))
      have h2_le : ((2 : ℝ) ^ (k + 2))⁻¹ ≤ 1 / 4 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega))
      linarith
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · linarith
  · have hlt := Φ_star_strictMonoOn_Ioo n hc_mem hκ hgt
    linarith

/-- **Lemma 6.2(3), Exact `L^∞` Eigenfunction Bound (`paper/manuscript.md`, Section 6.1):**
For any `n : ℕ`, secular root `κ ∈ (2^(n+1), (4/3) * 2^(n+1))`, and hub value `A ∈ ℝ`, the
leaf eigenfunction `ν m = r_m * A / (r_m - κ)` (`r_m = 2^(m+1)`) normalized by
`2/3 * A^2 + ∑' m, 4^(-(m+1)) * (ν m)^2 = 1` satisfies
`|ν m| ≤ |ν n| ≤ 2^(n+1)` for all `m : ℕ`, and `|A| ≤ 2^(n+1)`. -/
theorem star_eigfn_norm_le_pow_two (n : ℕ) {κ A : ℝ}
    (hκ_gt : (2 : ℝ) ^ (n + 1) < κ)
    (hκ_lt : κ < (4 / 3 : ℝ) * (2 : ℝ) ^ (n + 1))
    (hnorm : (2 / 3 : ℝ) * A ^ 2 +
      ∑' m : ℕ, ((4 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1) * A / ((2 : ℝ) ^ (m + 1) - κ)) ^ 2 = 1) :
    let ν : ℕ → ℝ := fun m => (2 : ℝ) ^ (m + 1) * A / ((2 : ℝ) ^ (m + 1) - κ)
    (∀ m : ℕ, |ν m| ≤ |ν n|) ∧ |ν n| ≤ (2 : ℝ) ^ (n + 1) ∧ |A| ≤ (2 : ℝ) ^ (n + 1) := by
  intro ν
  have hrm_pos : ∀ m : ℕ, 0 < (2 : ℝ) ^ (m + 1) := fun _ => by positivity
  -- Step 1: Summability of the `L²` series (for `m ≥ n + 1`, `r_m / (r_m - κ) < 3`).
  have hsum : Summable (fun m : ℕ => ((4 : ℝ) ^ (m + 1))⁻¹ * (ν m) ^ 2) := by
    rw [← summable_nat_add_iff (n + 1)]
    have hgeom : Summable (fun k : ℕ => 9 * A ^ 2 * ((1 / 4 : ℝ) ^ k) * (4 : ℝ)⁻¹) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 * A ^ 2)).mul_right _
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
    let m := k + (n + 1)
    have hrm_ge : 2 * (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (m + 1) := by
      calc 2 * (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by dsimp [m]; omega)
    have hden_ge : (1 / 3 : ℝ) * (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) - κ := by linarith
    have hratio : (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - κ) ≤ 3 := by
      rw [div_le_iff₀ (by linarith [hrm_pos m])]
      linarith
    have hratio_nn : 0 ≤ (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - κ) :=
      div_nonneg (le_of_lt (hrm_pos m)) (by linarith [hrm_pos m])
    have hν_sq : (ν m) ^ 2 ≤ 9 * A ^ 2 := by
      have heq : ν m = ((2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - κ)) * A := by
        dsimp [ν]; ring
      rw [heq, mul_pow]
      have hsq : ((2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - κ)) ^ 2 ≤ 9 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg A)
    have h4_eq : ((4 : ℝ) ^ (m + 1))⁻¹ ≤ ((1 / 4 : ℝ) ^ k) * (4 : ℝ)⁻¹ := by
      have h1 : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by dsimp [m]; omega)
      have h2 := inv_anti₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1)) h1
      refine le_trans h2 (le_of_eq ?_)
      rw [pow_succ, mul_inv, one_div, inv_pow]
    calc ((4 : ℝ) ^ (m + 1))⁻¹ * (ν m) ^ 2
        ≤ ((4 : ℝ) ^ (m + 1))⁻¹ * (9 * A ^ 2) := mul_le_mul_of_nonneg_left hν_sq (by positivity)
      _ ≤ (((1 / 4 : ℝ) ^ k) * (4 : ℝ)⁻¹) * (9 * A ^ 2) :=
          mul_le_mul_of_nonneg_right h4_eq (by positivity)
      _ = 9 * A ^ 2 * ((1 / 4 : ℝ) ^ k) * (4 : ℝ)⁻¹ := by ring
  -- Step 2: `|ν n| ≤ 2^(n+1)` from `4^(-(n+1)) * (ν n)^2 ≤ 1`.
  have hνn_le : |ν n| ≤ (2 : ℝ) ^ (n + 1) := by
    have hterm_le : ((4 : ℝ) ^ (n + 1))⁻¹ * (ν n) ^ 2 ≤ 1 := by
      have h1 := hsum.le_tsum n (fun m _ => by positivity)
      have hA_nn : 0 ≤ (2 / 3 : ℝ) * A ^ 2 := by positivity
      linarith
    have h4_eq : (4 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4_eq] at hterm_le
    have hsq : (ν n) ^ 2 ≤ ((2 : ℝ) ^ (n + 1)) ^ 2 := by
      have hpos : 0 < ((2 : ℝ) ^ (n + 1)) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hterm_le (le_of_lt hpos)
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at this
      exact this
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (ν n), hrm_pos n]
  -- Step 3: `3 < r_n / (κ - r_n)`, so `|ν n| > 3 |A|`.
  have hcoef_n : 3 < (2 : ℝ) ^ (n + 1) / (κ - (2 : ℝ) ^ (n + 1)) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hνn_abs : |ν n| = ((2 : ℝ) ^ (n + 1) / (κ - (2 : ℝ) ^ (n + 1))) * |A| := by
    dsimp [ν]
    rw [show (2 : ℝ) ^ (n + 1) - κ = -(κ - (2 : ℝ) ^ (n + 1)) by ring, div_neg, abs_neg,
      abs_div, abs_mul, abs_of_pos (hrm_pos n), abs_of_pos (by linarith : 0 < κ - (2 : ℝ) ^ (n + 1))]
    ring
  have hA_le : |A| ≤ (2 : ℝ) ^ (n + 1) := by
    have : |A| ≤ |ν n| := by rw [hνn_abs]; nlinarith [abs_nonneg A]
    exact le_trans this hνn_le
  -- Step 4: `|ν m| ≤ |ν n|` for every `m : ℕ`.
  have hmax : ∀ m : ℕ, |ν m| ≤ |ν n| := by
    intro m
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · -- `m < n`: `r_m / (κ - r_m) ≤ r_n / (κ - r_n)`.
      have hrm_lt : (2 : ℝ) ^ (m + 1) < (2 : ℝ) ^ (n + 1) :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      have hνm_abs : |ν m| = ((2 : ℝ) ^ (m + 1) / (κ - (2 : ℝ) ^ (m + 1))) * |A| := by
        dsimp [ν]
        rw [show (2 : ℝ) ^ (m + 1) - κ = -(κ - (2 : ℝ) ^ (m + 1)) by ring, div_neg, abs_neg,
          abs_div, abs_mul, abs_of_pos (hrm_pos m), abs_of_pos (by linarith : 0 < κ - (2 : ℝ) ^ (m + 1))]
        ring
      have hcoef : (2 : ℝ) ^ (m + 1) / (κ - (2 : ℝ) ^ (m + 1)) ≤
          (2 : ℝ) ^ (n + 1) / (κ - (2 : ℝ) ^ (n + 1)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      rw [hνm_abs, hνn_abs]
      exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg A)
    · exact le_rfl
    · -- `m > n`: `r_m / (r_m - κ) ≤ 3 < r_n / (κ - r_n)`.
      have hrm_ge : 2 * (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (m + 1) := by
        calc 2 * (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hden_pos : 0 < (2 : ℝ) ^ (m + 1) - κ := by linarith
      have hνm_abs : |ν m| = ((2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - κ)) * |A| := by
        dsimp [ν]
        rw [abs_div, abs_mul, abs_of_pos (hrm_pos m), abs_of_pos hden_pos]
        ring
      have hcoef : (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - κ) ≤ 3 := by
        rw [div_le_iff₀ hden_pos]
        linarith
      rw [hνm_abs, hνn_abs]
      exact mul_le_mul_of_nonneg_right (le_trans hcoef (le_of_lt hcoef_n)) (abs_nonneg A)
  exact ⟨hmax, hνn_le, hA_le⟩

/-! ### B.2. Theorem 6.4(2): Cauchy–Schwarz Impossibility of `(A_{w*})` on Exponential Stars -/

/-- **Theorem 6.4(2) (`paper/manuscript.md`, Section 6.2):**
If `a, b : ℕ → ℝ` are strictly positive with `Summable a` and `b n ≥ C / (a n * n^2)` for all
`n ≥ 1` (for some `C > 0`), then `¬ Summable b`. -/
theorem exp_star_condA_wStar_impossible (a b : ℕ → ℝ)
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_sum : Summable a)
    (h_lb : ∃ C > 0, ∀ n ≥ 1, C / (a n * (n : ℝ) ^ 2) ≤ b n) :
    ¬ Summable b := by
  obtain ⟨C, hC_pos, hC_lb⟩ := h_lb
  intro hb_sum
  let A : ℝ := ∑' n, a n
  let B : ℝ := ∑' n, b n
  have hA_nn : 0 ≤ A := tsum_nonneg (fun n => le_of_lt (ha_pos n))
  have hB_nn : 0 ≤ B := tsum_nonneg (fun n => le_of_lt (hb_pos n))
  let M : ℝ := Real.sqrt (A * (B / C))
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
    refine summable_of_sum_range_le (c := M) (fun n => by positivity) (fun N => ?_)
    let s : Finset ℕ := Finset.Icc 1 (N - 1)
    have hsum_eq : ∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ) = ∑ n ∈ s, (1 : ℝ) / (n : ℝ) := by
      cases N with
      | zero => simp [s]
      | succ k =>
        have hset : Finset.range (k + 1) = insert 0 s := by
          ext n; simp only [s, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hset, Finset.sum_insert (by simp [s])]; simp
    rw [hsum_eq]
    -- Finite Cauchy–Schwarz on `s`.
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun n => Real.sqrt (a n))
      (fun n => 1 / (Real.sqrt (a n) * (n : ℝ)))
    have hprod_eq : ∑ n ∈ s, Real.sqrt (a n) * (1 / (Real.sqrt (a n) * (n : ℝ))) =
        ∑ n ∈ s, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hsq_ne : Real.sqrt (a n) ≠ 0 := (Real.sqrt_pos.mpr (ha_pos n)).ne'
      field_simp [hsq_ne]
    have hsq1 : ∑ n ∈ s, (Real.sqrt (a n)) ^ 2 ≤ A := by
      have heq : ∑ n ∈ s, (Real.sqrt (a n)) ^ 2 = ∑ n ∈ s, a n :=
        Finset.sum_congr rfl (fun n _ => Real.sq_sqrt (le_of_lt (ha_pos n)))
      rw [heq]
      exact ha_sum.sum_le_tsum s (fun n _ => le_of_lt (ha_pos n))
    have hsq2 : ∑ n ∈ s, (1 / (Real.sqrt (a n) * (n : ℝ))) ^ 2 ≤ B / C := by
      have hle : ∑ n ∈ s, (1 / (Real.sqrt (a n) * (n : ℝ))) ^ 2 ≤
          ∑ n ∈ s, b n / C := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have heq : (1 / (Real.sqrt (a n) * (n : ℝ))) ^ 2 = 1 / (a n * (n : ℝ) ^ 2) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt (ha_pos n))]
        rw [heq]
        have hb_le := hC_lb n hn1
        have hden_pos : 0 < a n * (n : ℝ) ^ 2 := mul_pos (ha_pos n) (sq_pos_of_pos hn_pos)
        rw [div_le_div_iff₀ hden_pos hC_pos]
        have := (div_le_iff₀ hden_pos).mp hb_le
        linarith
      refine le_trans hle ?_
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hb_sum.sum_le_tsum s (fun n _ => le_of_lt (hb_pos n)))
        (le_of_lt hC_pos)
    rw [hprod_eq] at hcs
    have hbound_sq : (∑ n ∈ s, (1 : ℝ) / (n : ℝ)) ^ 2 ≤ A * (B / C) :=
      le_trans hcs (mul_le_mul hsq1 hsq2
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hA_nn)
    rw [← Real.sqrt_sq (Finset.sum_nonneg (fun n _ => by positivity) :
      0 ≤ ∑ n ∈ s, (1 : ℝ) / (n : ℝ))]
    exact Real.sqrt_le_sqrt hbound_sq
  exact Real.not_summable_one_div_natCast hharm

/-! ### B.3. Proposition 6.7(2)–(3): `sqrtstar` Divergence and 3-Term Leaf-Jump Bound -/

/-- **Proposition 6.7(2) (`paper/manuscript.md`, Section 6.4):**
For any `c_* > 0` and `t > 0`, `4^n * exp(-2 * c_* * t * √n) → +∞` as `n → ∞`, so the
uniform-diagonal series `(UD)` diverges on `sqrtstar`. -/
theorem sqrtstar_UD_diverges {c_star t : ℝ} (_hc : 0 < c_star) (_ht : 0 < t) :
    Tendsto (fun n : ℕ => (4 : ℝ) ^ n * Real.exp (-2 * c_star * t * Real.sqrt (n : ℝ))) atTop atTop ∧
    ¬ Summable (fun n : ℕ => (4 : ℝ) ^ n * Real.exp (-2 * c_star * t * Real.sqrt (n : ℝ))) := by
  have htend : Tendsto (fun n : ℕ => (4 : ℝ) ^ n * Real.exp (-2 * c_star * t * Real.sqrt (n : ℝ)))
      atTop atTop := by
    have heq : (fun n : ℕ => (4 : ℝ) ^ n * Real.exp (-2 * c_star * t * Real.sqrt (n : ℝ))) =
        fun n : ℕ => Real.exp (Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) * Real.log 4 - 2 * c_star * t)) := by
      ext n
      nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      rw [mul_sub, ← mul_assoc, hsq]
      ring
    rw [heq]
    have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have harg_top : Tendsto (fun n : ℕ =>
        Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.log 4 - 2 * c_star * t)) atTop atTop := by
      refine Filter.tendsto_atTop.mpr (fun B => ?_)
      let M : ℝ := max 1 (max B ((2 * c_star * t + 1) / Real.log 4))
      obtain ⟨N, hN⟩ := exists_nat_gt (M ^ 2)
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hM_ge1 : 1 ≤ M := le_max_left _ _
      have hM_geB : B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hM_geC : (2 * c_star * t + 1) / Real.log 4 ≤ M :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hsq_le : M ^ 2 ≤ (n : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hsqrt_ge : M ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ M)]
        exact Real.sqrt_le_sqrt hsq_le
      have hlin_ge1 : 1 ≤ Real.sqrt (n : ℝ) * Real.log 4 - 2 * c_star * t := by
        have h1 : 2 * c_star * t + 1 ≤ M * Real.log 4 := (div_le_iff₀ hlog4).mp hM_geC
        nlinarith
      nlinarith
    exact Real.tendsto_exp_atTop.comp harg_top
  refine ⟨htend, fun hsum => ?_⟩
  have hzero := hsum.tendsto_atTop_zero
  have hev1 := htend.eventually_ge_atTop (1 : ℝ)
  have hev2 := hzero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, h1, h2⟩ := (hev1.and hev2).exists
  linarith

/-- Elementary inequality underlying the 3-term leaf-jump bound:
for all `r, t, h > 0`, `exp(-r * t) * (1 - exp(-r * h)) ≤ h / (e * t)`. -/
theorem exp_neg_mul_one_sub_exp_neg_le {r t h : ℝ} (hr : 0 < r) (ht : 0 < t) (hh : 0 < h) :
    Real.exp (-r * t) * (1 - Real.exp (-r * h)) ≤ h / (Real.exp 1 * t) := by
  have h1 : 1 - Real.exp (-r * h) ≤ r * h := by
    linarith [Real.add_one_le_exp (-r * h)]
  have h2 : r * t * Real.exp (-r * t) ≤ Real.exp (-1) := by
    have hle : r * t ≤ Real.exp (r * t - 1) := by linarith [Real.add_one_le_exp (r * t - 1)]
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-r * t)))
    rw [← Real.exp_add] at hmul
    have harg : r * t - 1 + -r * t = -1 := by ring
    rwa [harg] at hmul
  have h3 : r * Real.exp (-r * t) ≤ 1 / (Real.exp 1 * t) := by
    rw [Real.exp_neg] at h2
    rw [div_eq_mul_inv, mul_inv, one_mul]
    have hmul := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (le_of_lt ht))
    have hcancel : r * t * Real.exp (-r * t) * t⁻¹ = r * Real.exp (-r * t) := by
      field_simp [ht.ne']
    linarith
  calc Real.exp (-r * t) * (1 - Real.exp (-r * h))
      ≤ Real.exp (-r * t) * (r * h) := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    _ = h * (r * Real.exp (-r * t)) := by ring
    _ ≤ h * (1 / (Real.exp 1 * t)) := mul_le_mul_of_nonneg_left h3 (le_of_lt hh)
    _ = h / (Real.exp 1 * t) := mul_one_div _ _

/-- **Proposition 6.7(3) (`paper/manuscript.md`, Section 6.4):**
Exact 3-term strong-Markov leaf-jump `L^∞` continuity bound:
`|term1 + term2 + term3| ≤ 2 * M * (h / (e * t) + (1 - exp(-q_hub * h)))`. -/
theorem leaf_jump_linf_bound {r t h q_hub M : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hh : 0 < h) (hM : 0 ≤ M)
    (f_leaf : ℝ) (hf_leaf : |f_leaf| ≤ M)
    (g_diff g_tail : ℝ → ℝ)
    (hg_diff_int : IntegrableOn (fun u => Real.exp (-r * u) * g_diff u) (Ioc 0 t))
    (hg_tail_int : IntegrableOn (fun u => Real.exp (-r * u) * g_tail u) (Ioc t (t + h)))
    (hg_diff_bd : ∀ u ∈ Ioc 0 t, |g_diff u| ≤ 2 * M * (1 - Real.exp (-q_hub * h)))
    (hg_tail_bd : ∀ u ∈ Ioc t (t + h), |g_tail u| ≤ M) :
    |(Real.exp (-r * (t + h)) - Real.exp (-r * t)) * f_leaf +
      r * (∫ u in Ioc 0 t, Real.exp (-r * u) * g_diff u) +
      r * (∫ u in Ioc t (t + h), Real.exp (-r * u) * g_tail u)| ≤
      2 * M * (h / (Real.exp 1 * t) + (1 - Real.exp (-q_hub * h))) := by
  have hint_exp : ∀ a b : ℝ, a ≤ b →
      ∫ u in Ioc a b, Real.exp (-r * u) = (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
    intro a b hab
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun u : ℝ => -Real.exp (-r * u) / r) (Real.exp (-r * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun u : ℝ => -r * u) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      have h1 := hlin.exp.neg.div_const r
      exact h1.congr_deriv (by field_simp [hr.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (Real.continuous_exp.comp (continuous_const.mul continuous_id)) a b)]
    ring
  have hkern := exp_neg_mul_one_sub_exp_neg_le hr ht hh
  -- Term 1 bound: `≤ M * (h / (e * t))`.
  have hT1 : |(Real.exp (-r * (t + h)) - Real.exp (-r * t)) * f_leaf| ≤ M * (h / (Real.exp 1 * t)) := by
    have hfactor : Real.exp (-r * (t + h)) - Real.exp (-r * t) =
        -(Real.exp (-r * t) * (1 - Real.exp (-r * h))) := by
      have : Real.exp (-r * (t + h)) = Real.exp (-r * t) * Real.exp (-r * h) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have hnn : 0 ≤ Real.exp (-r * t) * (1 - Real.exp (-r * h)) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -r * h ≤ 0)])
    rw [hfactor, abs_mul, abs_neg, abs_of_nonneg hnn]
    calc Real.exp (-r * t) * (1 - Real.exp (-r * h)) * |f_leaf|
        ≤ (h / (Real.exp 1 * t)) * M := mul_le_mul hkern hf_leaf (abs_nonneg _) (by positivity)
      _ = M * (h / (Real.exp 1 * t)) := mul_comm _ _
  -- Term 2 bound: `≤ 2 * M * (1 - exp(-q_hub * h))`.
  have hT2 : |r * ∫ u in Ioc 0 t, Real.exp (-r * u) * g_diff u| ≤
      2 * M * (1 - Real.exp (-q_hub * h)) := by
    rw [abs_mul, abs_of_pos hr]
    let B : ℝ := 2 * M * (1 - Real.exp (-q_hub * h))
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hg_diff_bd t ⟨ht, le_rfl⟩)
    have hI : |∫ u in Ioc 0 t, Real.exp (-r * u) * g_diff u| ≤
        B * ((1 - Real.exp (-r * t)) / r) := by
      calc |∫ u in Ioc 0 t, Real.exp (-r * u) * g_diff u|
          = ‖∫ u in Ioc 0 t, Real.exp (-r * u) * g_diff u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u in Ioc 0 t, ‖Real.exp (-r * u) * g_diff u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioc 0 t, Real.exp (-r * u) * B := by
              refine setIntegral_mono_on hg_diff_int.norm
                ((Continuous.integrableOn_Ioc
                  (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul_const B)
                measurableSet_Ioc ?_
              intro u hu
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left (hg_diff_bd u hu) (le_of_lt (Real.exp_pos _))
        _ = B * ((1 - Real.exp (-r * t)) / r) := by
              rw [integral_mul_const, hint_exp 0 t (le_of_lt ht)]; simp [mul_comm]
    have hmul := mul_le_mul_of_nonneg_left hI (le_of_lt hr)
    have hcancel : r * (B * ((1 - Real.exp (-r * t)) / r)) = B * (1 - Real.exp (-r * t)) := by
      field_simp [hr.ne']
    rw [hcancel] at hmul
    exact le_trans hmul (mul_le_of_le_one_right hB_nn (by linarith [Real.exp_pos (-r * t)]))
  -- Term 3 bound: `≤ M * (h / (e * t))`.
  have hT3 : |r * ∫ u in Ioc t (t + h), Real.exp (-r * u) * g_tail u| ≤
      M * (h / (Real.exp 1 * t)) := by
    rw [abs_mul, abs_of_pos hr]
    have hI : |∫ u in Ioc t (t + h), Real.exp (-r * u) * g_tail u| ≤
        M * ((Real.exp (-r * t) - Real.exp (-r * (t + h))) / r) := by
      calc |∫ u in Ioc t (t + h), Real.exp (-r * u) * g_tail u|
          = ‖∫ u in Ioc t (t + h), Real.exp (-r * u) * g_tail u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u in Ioc t (t + h), ‖Real.exp (-r * u) * g_tail u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioc t (t + h), Real.exp (-r * u) * M := by
              refine setIntegral_mono_on hg_tail_int.norm
                ((Continuous.integrableOn_Ioc
                  (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul_const M)
                measurableSet_Ioc ?_
              intro u hu
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left (hg_tail_bd u hu) (le_of_lt (Real.exp_pos _))
        _ = M * ((Real.exp (-r * t) - Real.exp (-r * (t + h))) / r) := by
              rw [integral_mul_const, hint_exp t (t + h) (by linarith)]; ring
    have hmul := mul_le_mul_of_nonneg_left hI (le_of_lt hr)
    have hcancel : r * (M * ((Real.exp (-r * t) - Real.exp (-r * (t + h))) / r)) =
        M * (Real.exp (-r * t) * (1 - Real.exp (-r * h))) := by
      have hexp : Real.exp (-r * (t + h)) = Real.exp (-r * t) * Real.exp (-r * h) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; field_simp [hr.ne']
    rw [hcancel] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_left hkern hM)
  have htri1 := abs_add_le
    ((Real.exp (-r * (t + h)) - Real.exp (-r * t)) * f_leaf +
      r * ∫ u in Ioc 0 t, Real.exp (-r * u) * g_diff u)
    (r * ∫ u in Ioc t (t + h), Real.exp (-r * u) * g_tail u)
  have htri2 := abs_add_le
    ((Real.exp (-r * (t + h)) - Real.exp (-r * t)) * f_leaf)
    (r * ∫ u in Ioc 0 t, Real.exp (-r * u) * g_diff u)
  linarith

/-! ## Axiom Verification

```lean
#print axioms CompactMC.no_locally_compact_C0_feller_realization
#print axioms CompactMC.star_root_in_bracket
#print axioms CompactMC.star_root_lt_four_thirds
#print axioms CompactMC.star_eigfn_norm_le_pow_two
#print axioms CompactMC.exp_star_condA_wStar_impossible
#print axioms CompactMC.sqrtstar_UD_diverges
#print axioms CompactMC.exp_neg_mul_one_sub_exp_neg_le
#print axioms CompactMC.leaf_jump_linf_bound
```
-/

end CompactMC
