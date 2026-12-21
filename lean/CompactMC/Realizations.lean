import Mathlib

set_option autoImplicit false

open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise
open MeasureTheory Set Filter

namespace CompactMC

/-!
# Section 3 Realizations: Circle Chain, Breadth-First Dyadic Partitions, and Finite Chains

This module formalizes the three explicit realizations from Section 3:
1. The circle chain on `S^1` (`s_circle`, Fejér kernel `F_kern`, positivity via summation by parts,
   and pairwise divergence).
2. Breadth-first dyadic partitions on `[0, 1)` (`bfLevel`, `bfRem`, `bfAtom`, nestedness,
   and kernel/spectral bounds).
3. Finite reversible chains on `Fin (2 ^ m)` (`condExpMat`, `E`, `PiMat`, `Q_N`, `P_N`,
   semigroup/generator identities, and divergence).
-/

/-! ## Part 1: Circle Chain and Fejér Kernel -/

noncomputable def s_circle (C : ℝ) (x : ℝ) : ℝ :=
  C * ((Real.log (x + Real.exp 1)) ^ 2 - 1)

lemma s_circle_zero (C : ℝ) : s_circle C 0 = 0 := by
  simp [s_circle]

lemma s_circle_nonneg {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) : 0 ≤ s_circle C x := by
  unfold s_circle
  have hexp : Real.exp 1 ≤ x + Real.exp 1 := le_add_of_nonneg_left hx
  have hlog : 1 ≤ Real.log (x + Real.exp 1) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hsq : 1 ≤ (Real.log (x + Real.exp 1)) ^ 2 := by nlinarith
  exact mul_nonneg hC (sub_nonneg.mpr hsq)

theorem s_circle_strictMonoOn {C : ℝ} (hC : 0 < C) :
    StrictMonoOn (s_circle C) (Ici 0) := by
  intro x hx y hy hxy
  unfold s_circle
  have hx0 : 0 < x + Real.exp 1 := add_pos_of_nonneg_of_pos hx (Real.exp_pos 1)
  have hxy' : x + Real.exp 1 < y + Real.exp 1 := by linarith
  have hlog_lt : Real.log (x + Real.exp 1) < Real.log (y + Real.exp 1) :=
    Real.log_lt_log hx0 hxy'
  have hlog_ge : 1 ≤ Real.log (x + Real.exp 1) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_left hx)
  set a := Real.log (x + Real.exp 1)
  set b := Real.log (y + Real.exp 1)
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hsq 1) hC

private lemma hasDerivAt_s_circle (C : ℝ) {x : ℝ} (hx : 0 < x + Real.exp 1) :
    HasDerivAt (s_circle C) (2 * C * Real.log (x + Real.exp 1) / (x + Real.exp 1)) x := by
  have hadd : HasDerivAt (fun y : ℝ => y + Real.exp 1) 1 x :=
    (hasDerivAt_id x).add_const (Real.exp 1)
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y + Real.exp 1)) ((x + Real.exp 1)⁻¹) x := by
    simpa using hadd.log hx.ne'
  have hsq : HasDerivAt (fun y : ℝ => (Real.log (y + Real.exp 1)) ^ 2 - 1)
      (2 * Real.log (x + Real.exp 1) * (x + Real.exp 1)⁻¹) x := by
    have hpow := hlog.pow 2
    simpa [pow_one] using hpow.sub_const 1
  have hmul := hsq.const_mul C
  have hfun : (fun y : ℝ => C * ((Real.log (y + Real.exp 1)) ^ 2 - 1)) = s_circle C := rfl
  rw [hfun] at hmul
  convert hmul using 1
  ring

private lemma hasDerivAt_s_circle_deriv (C : ℝ) {x : ℝ} (hx : 0 < x + Real.exp 1) :
    HasDerivAt (fun y : ℝ => 2 * C * Real.log (y + Real.exp 1) / (y + Real.exp 1))
      (2 * C * (1 - Real.log (x + Real.exp 1)) / (x + Real.exp 1) ^ 2) x := by
  have hadd : HasDerivAt (fun y : ℝ => y + Real.exp 1) 1 x :=
    (hasDerivAt_id x).add_const (Real.exp 1)
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y + Real.exp 1)) ((x + Real.exp 1)⁻¹) x := by
    simpa using hadd.log hx.ne'
  have hnum : HasDerivAt (fun y : ℝ => 2 * C * Real.log (y + Real.exp 1))
      (2 * C * (x + Real.exp 1)⁻¹) x := hlog.const_mul (2 * C)
  have hdiv := hnum.div hadd hx.ne'
  convert hdiv using 1
  field_simp [hx.ne']

theorem s_circle_concave {C : ℝ} (hC : 0 < C) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (s_circle C) := by
  apply concaveOn_of_deriv2_nonpos (convex_Ici 0)
  · intro x hx
    have hx_pos : 0 < x + Real.exp 1 := add_pos_of_nonneg_of_pos hx (Real.exp_pos 1)
    exact (hasDerivAt_s_circle C hx_pos).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x + Real.exp 1 := add_pos hx (Real.exp_pos 1)
    exact (hasDerivAt_s_circle C hx_pos).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx_pos : 0 < x + Real.exp 1 := add_pos hx (Real.exp_pos 1)
    have hEq : deriv (s_circle C) =ᶠ[𝓝 x]
        (fun y : ℝ => 2 * C * Real.log (y + Real.exp 1) / (y + Real.exp 1)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hx] with y hy
      have hy_pos : 0 < y + Real.exp 1 := add_pos hy (Real.exp_pos 1)
      exact (hasDerivAt_s_circle C hy_pos).deriv
    exact ((hasDerivAt_s_circle_deriv C hx_pos).congr_of_eventuallyEq hEq).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx_pos : 0 < x + Real.exp 1 := add_pos hx (Real.exp_pos 1)
    have hEq : deriv (s_circle C) =ᶠ[𝓝 x]
        (fun y : ℝ => 2 * C * Real.log (y + Real.exp 1) / (y + Real.exp 1)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hx] with y hy
      have hy_pos : 0 < y + Real.exp 1 := add_pos hy (Real.exp_pos 1)
      exact (hasDerivAt_s_circle C hy_pos).deriv
    have hd2 : deriv^[2] (s_circle C) x =
        2 * C * (1 - Real.log (x + Real.exp 1)) / (x + Real.exp 1) ^ 2 :=
      ((hasDerivAt_s_circle_deriv C hx_pos).congr_of_eventuallyEq hEq).deriv
    rw [hd2]
    have hlog : 1 ≤ Real.log (x + Real.exp 1) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_left hx.le)
    have hnum : 2 * C * (1 - Real.log (x + Real.exp 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hlog)
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)

theorem exp_neg_convex : ConvexOn ℝ univ (fun x : ℝ => Real.exp (-x)) :=
  convexOn_exp.comp_linearMap (-LinearMap.id)

noncomputable def D_kern (k : ℕ) (θ : ℝ) : ℝ :=
  1 / 2 + ∑ j ∈ Finset.Icc 1 k, Real.cos (2 * Real.pi * (j : ℝ) * θ)

noncomputable def F_kern (m : ℕ) (θ : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1), D_kern k θ) / ((m : ℝ) + 1)

private lemma two_mul_sin_mul_D_kern (k : ℕ) (θ : ℝ) :
    2 * Real.sin (Real.pi * θ) * D_kern k θ =
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) := by
  induction k with
  | zero =>
    simp [D_kern]
    ring
  | succ k ih =>
    unfold D_kern
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    have hdecomp :
        1 / 2 + (∑ j ∈ Finset.Icc 1 k, Real.cos (2 * Real.pi * (j : ℝ) * θ) +
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ)) =
          D_kern k θ + Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ) := by
      unfold D_kern
      ring
    rw [hdecomp, mul_add, ih]
    have htrig :
        2 * Real.sin (Real.pi * θ) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ) =
          Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * θ) -
            Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) := by
      have ha : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * θ =
          2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ + Real.pi * θ := by
        push_cast; ring
      have hb : (2 * (k : ℝ) + 1) * Real.pi * θ =
          2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ - Real.pi * θ := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma four_mul_sin_sq_mul_sum_D_kern (m : ℕ) (θ : ℝ) :
    4 * (Real.sin (Real.pi * θ)) ^ 2 * (∑ k ∈ Finset.range (m + 1), D_kern k θ) =
      2 * (Real.sin (((m : ℝ) + 1) * Real.pi * θ)) ^ 2 := by
  have h1 :
      4 * (Real.sin (Real.pi * θ)) ^ 2 * (∑ k ∈ Finset.range (m + 1), D_kern k θ) =
        ∑ k ∈ Finset.range (m + 1),
          (2 * Real.sin (Real.pi * θ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := two_mul_sin_mul_D_kern k θ
    calc
      4 * (Real.sin (Real.pi * θ)) ^ 2 * D_kern k θ
          = 2 * Real.sin (Real.pi * θ) * (2 * Real.sin (Real.pi * θ) * D_kern k θ) := by ring
      _ = 2 * Real.sin (Real.pi * θ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) := by rw [hk]
  rw [h1]
  have h2 : ∀ k : ℕ,
      2 * Real.sin (Real.pi * θ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) =
        Real.cos (2 * (k : ℝ) * Real.pi * θ) -
          Real.cos (2 * ((k + 1 : ℕ) : ℝ) * Real.pi * θ) := by
    intro k
    have ha : 2 * (k : ℝ) * Real.pi * θ =
        (2 * (k : ℝ) + 1) * Real.pi * θ - Real.pi * θ := by ring
    have hb : 2 * ((k + 1 : ℕ) : ℝ) * Real.pi * θ =
        (2 * (k : ℝ) + 1) * Real.pi * θ + Real.pi * θ := by push_cast; ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [h2]
  rw [Finset.sum_range_sub' (fun k : ℕ => Real.cos (2 * (k : ℝ) * Real.pi * θ)) (m + 1)]
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero]
  have hcos : Real.cos (2 * ((m + 1 : ℕ) : ℝ) * Real.pi * θ) =
      1 - 2 * (Real.sin (((m : ℝ) + 1) * Real.pi * θ)) ^ 2 := by
    have harg : 2 * ((m + 1 : ℕ) : ℝ) * Real.pi * θ =
        2 * (((m : ℝ) + 1) * Real.pi * θ) := by push_cast; ring
    rw [harg, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (((m : ℝ) + 1) * Real.pi * θ)
    linarith
  linarith

theorem fejer_nonneg (m : ℕ) (θ : ℝ) : 0 ≤ F_kern m θ := by
  unfold F_kern
  refine div_nonneg ?_ (by positivity)
  by_cases hsin : Real.sin (Real.pi * θ) = 0
  · rw [Real.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨n, hn⟩
    have hD : ∀ k : ℕ, 0 ≤ D_kern k θ := by
      intro k
      unfold D_kern
      have hsum : ∑ j ∈ Finset.Icc 1 k, Real.cos (2 * Real.pi * (j : ℝ) * θ) = (k : ℝ) := by
        have hterm : ∀ j ∈ Finset.Icc 1 k, Real.cos (2 * Real.pi * (j : ℝ) * θ) = 1 := by
          intro j _
          have harg : 2 * Real.pi * (j : ℝ) * θ = ((2 * ((j : ℤ) * n) : ℤ) : ℝ) * Real.pi := by
            push_cast
            calc
              2 * Real.pi * (j : ℝ) * θ = 2 * (j : ℝ) * (Real.pi * θ) := by ring
              _ = 2 * (j : ℝ) * ((n : ℝ) * Real.pi) := by rw [← hn]
              _ = 2 * ((j : ℝ) * (n : ℝ)) * Real.pi := by ring
          rw [harg, Real.cos_int_mul_pi]
          have hsq : (-1 : ℝ) ^ (2 * ((j : ℤ) * n)) = ((-1 : ℝ) ^ (2 : ℤ)) ^ ((j : ℤ) * n) := by
            rw [← zpow_mul]
          rw [hsq]
          norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
        simp
      rw [hsum]
      positivity
    exact Finset.sum_nonneg fun k _ => hD k
  · have hpos : 0 < 4 * (Real.sin (Real.pi * θ)) ^ 2 := by positivity
    have hid := four_mul_sin_sq_mul_sum_D_kern m θ
    have hrhs : 0 ≤ 2 * (Real.sin (((m : ℝ) + 1) * Real.pi * θ)) ^ 2 := by positivity
    nlinarith

private lemma sum_by_parts_D_kern (b : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (b k - b (k + 1)) * D_kern k θ =
      ∑ k ∈ Finset.range N, (b k - 2 * b (k + 1) + b (k + 2)) * (((k : ℝ) + 1) * F_kern k θ) +
        (b N - b (N + 1)) * (((N : ℝ) + 1) * F_kern N θ) := by
  have hF : ∀ k : ℕ, ((k : ℝ) + 1) * F_kern k θ = ∑ j ∈ Finset.range (k + 1), D_kern j θ := by
    intro k
    unfold F_kern
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]
  simp_rw [hF]
  induction N with
  | zero => simp
  | succ N ih =>
    have hD : D_kern (N + 1) θ =
        ∑ j ∈ Finset.range (N + 2), D_kern j θ - ∑ j ∈ Finset.range (N + 1), D_kern j θ := by
      rw [Finset.sum_range_succ]
      ring
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [hD]
    have h1 : N + 1 + 1 = N + 2 := rfl
    rw [h1]
    ring

private lemma s_circle_convex_comp {C t : ℝ} (hC : 0 < C) (ht : 0 < t) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ => Real.exp (-t * s_circle C x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hs : s_circle C (a * x + b * y) ≥ a * s_circle C x + b * s_circle C y :=
    (s_circle_concave hC).2 hx hy ha hb hab
  have hneg : -t * s_circle C (a * x + b * y) ≤ a * (-t * s_circle C x) + b * (-t * s_circle C y) := by
    nlinarith
  calc
    Real.exp (-t * s_circle C (a * x + b * y))
        ≤ Real.exp (a * (-t * s_circle C x) + b * (-t * s_circle C y)) :=
      Real.exp_le_exp.mpr hneg
    _ ≤ a * Real.exp (-t * s_circle C x) + b * Real.exp (-t * s_circle C y) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma summable_exp_s_circle_mul {C t : ℝ} (hC : 0 < C) (ht : 0 < t) :
    Summable (fun k : ℕ => Real.exp (-t * s_circle C k) * ((k : ℝ) + 1)) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h' := (summable_nat_add_iff 1).mpr h
    simpa [Nat.cast_add, Nat.cast_one] using h'
  have hconst : Summable (fun k : ℕ => Real.exp (t * C) / ((k : ℝ) + 1) ^ 2) := by
    simpa [div_eq_mul_inv] using hbase.mul_left (Real.exp (t * C))
  have hlim : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + Real.exp 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev : ∀ᶠ k : ℕ in atTop, 3 ≤ t * C * Real.log ((k : ℝ) + Real.exp 1) :=
    (hlim.const_mul_atTop (mul_pos ht hC)).eventually_ge_atTop 3
  refine hconst.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with k hk
  have hpos_k : 0 < (k : ℝ) + 1 := by positivity
  have hge1 : 1 ≤ Real.log ((k : ℝ) + Real.exp 1) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hle_exp : (k : ℝ) + 1 ≤ (k : ℝ) + Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hlog_le : 3 * Real.log ((k : ℝ) + 1) ≤ t * C * (Real.log ((k : ℝ) + Real.exp 1)) ^ 2 := by
    have h1 : Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + Real.exp 1) :=
      Real.log_le_log hpos_k hle_exp
    have h2 : 3 * Real.log ((k : ℝ) + Real.exp 1) ≤
        t * C * (Real.log ((k : ℝ) + Real.exp 1)) ^ 2 := by
      calc
        3 * Real.log ((k : ℝ) + Real.exp 1)
            ≤ (t * C * Real.log ((k : ℝ) + Real.exp 1)) * Real.log ((k : ℝ) + Real.exp 1) :=
          mul_le_mul_of_nonneg_right hk (by linarith)
        _ = t * C * (Real.log ((k : ℝ) + Real.exp 1)) ^ 2 := by ring
    linarith
  have hexp_le : Real.exp (-t * C * (Real.log ((k : ℝ) + Real.exp 1)) ^ 2) ≤
      ((k : ℝ) + 1) ^ (-(3 : ℝ)) := by
    rw [Real.rpow_def_of_pos hpos_k]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [Real.norm_of_nonneg (by positivity)]
  unfold s_circle
  have hsplit : Real.exp (-t * (C * ((Real.log ((k : ℝ) + Real.exp 1)) ^ 2 - 1))) =
      Real.exp (t * C) * Real.exp (-t * C * (Real.log ((k : ℝ) + Real.exp 1)) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (t * C)).le
  have hmul2 := mul_le_mul_of_nonneg_right hmul hpos_k.le
  calc
    Real.exp (t * C) * Real.exp (-t * C * (Real.log ((k : ℝ) + Real.exp 1)) ^ 2) * ((k : ℝ) + 1)
        ≤ Real.exp (t * C) * ((k : ℝ) + 1) ^ (-(3 : ℝ)) * ((k : ℝ) + 1) := hmul2
    _ = Real.exp (t * C) / ((k : ℝ) + 1) ^ 2 := by
      have hr : ((k : ℝ) + 1) ^ (-(3 : ℝ)) * ((k : ℝ) + 1) = (((k : ℝ) + 1) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hpos_k.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hpos_k.ne']
      rw [mul_assoc, hr, div_eq_mul_inv]

private lemma summable_circle_kernel {C t : ℝ} (hC : 0 < C) (ht : 0 < t) (θ : ℝ) :
    Summable (fun k : ℕ =>
      (Real.exp (-t * s_circle C k) - Real.exp (-t * s_circle C (k + 1))) * D_kern k θ) := by
  have hexp := summable_exp_s_circle_mul hC ht
  refine (hexp.mul_left 2).of_norm_bounded fun k => ?_
  have hD_norm : ‖D_kern k θ‖ ≤ (k : ℝ) + 1 := by
    unfold D_kern
    rw [Real.norm_eq_abs]
    calc
      |1 / 2 + ∑ j ∈ Finset.Icc 1 k, Real.cos (2 * Real.pi * (j : ℝ) * θ)|
          ≤ |1 / 2| + |∑ j ∈ Finset.Icc 1 k, Real.cos (2 * Real.pi * (j : ℝ) * θ)| := abs_add_le _ _
      _ ≤ 1 / 2 + ∑ j ∈ Finset.Icc 1 k, |Real.cos (2 * Real.pi * (j : ℝ) * θ)| := by
        gcongr
        · norm_num
        · exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 1 / 2 + ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) := by
        gcongr with j _
        exact Real.abs_cos_le_one _
      _ ≤ (k : ℝ) + 1 := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
        linarith
  have hs_mono : s_circle C (k : ℝ) ≤ s_circle C ((k + 1 : ℕ) : ℝ) := by
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact ((s_circle_strictMonoOn hC) (mem_Ici.mpr (Nat.cast_nonneg k))
      (mem_Ici.mpr (Nat.cast_nonneg (k + 1))) hlt).le
  have hdiff_nonneg : 0 ≤ Real.exp (-t * s_circle C k) - Real.exp (-t * s_circle C (k + 1)) := by
    have hle : -t * s_circle C (k + 1) ≤ -t * s_circle C k := by push_cast at *; nlinarith
    linarith [Real.exp_le_exp.mpr hle]
  have hdiff_le : Real.exp (-t * s_circle C k) - Real.exp (-t * s_circle C (k + 1)) ≤
      Real.exp (-t * s_circle C k) := by
    linarith [Real.exp_pos (-t * s_circle C (k + 1))]
  rw [norm_mul, Real.norm_of_nonneg hdiff_nonneg]
  calc
    (Real.exp (-t * s_circle C k) - Real.exp (-t * s_circle C (k + 1))) * ‖D_kern k θ‖
        ≤ Real.exp (-t * s_circle C k) * ((k : ℝ) + 1) :=
      mul_le_mul hdiff_le hD_norm (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ 2 * (Real.exp (-t * s_circle C k) * ((k : ℝ) + 1)) := by
      have hpos : 0 ≤ Real.exp (-t * s_circle C k) * ((k : ℝ) + 1) := by positivity
      linarith

private lemma exp_s_circle_sec_diff {C t : ℝ} (hC : 0 < C) (ht : 0 < t) (k : ℕ) :
    0 ≤ Real.exp (-t * s_circle C k) - 2 * Real.exp (-t * s_circle C (k + 1)) +
      Real.exp (-t * s_circle C (k + 2)) := by
  have hconv := s_circle_convex_comp hC ht
  have hx : (k : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr (Nat.cast_nonneg k)
  have hy : ((k + 2 : ℕ) : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr (Nat.cast_nonneg (k + 2))
  have hconv_pt := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv_pt
  have harg : (1 / 2 : ℝ) * (k : ℝ) + (1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [harg] at hconv_pt
  push_cast at hconv_pt ⊢
  linarith

private noncomputable def b_circle (C t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-t * s_circle C k)

private lemma circle_D_kern_sum_nonneg {C t : ℝ} (hC : 0 < C) (ht : 0 < t) (θ : ℝ) :
    0 ≤ ∑' k : ℕ,
      (Real.exp (-t * s_circle C k) - Real.exp (-t * s_circle C (k + 1))) * D_kern k θ := by
  have hpartial : ∀ N : ℕ,
      0 ≤ ∑ k ∈ Finset.range (N + 1),
        (b_circle C t k - b_circle C t (k + 1)) * D_kern k θ := by
    intro N
    rw [sum_by_parts_D_kern (b_circle C t) N θ]
    refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) ?_
    · have hsec : 0 ≤ b_circle C t k - 2 * b_circle C t (k + 1) + b_circle C t (k + 2) := by
        simpa [b_circle, Nat.cast_add] using exp_s_circle_sec_diff hC ht k
      exact mul_nonneg hsec (mul_nonneg (by positivity) (fejer_nonneg k θ))
    · have hs_mono : s_circle C (N : ℝ) ≤ s_circle C ((N + 1 : ℕ) : ℝ) := by
        have hlt : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact ((s_circle_strictMonoOn hC) (mem_Ici.mpr (Nat.cast_nonneg N))
          (mem_Ici.mpr (Nat.cast_nonneg (N + 1))) hlt).le
      have hdiff : 0 ≤ b_circle C t N - b_circle C t (N + 1) := by
        dsimp only [b_circle]
        push_cast at hs_mono ⊢
        linarith [Real.exp_le_exp.mpr (by nlinarith : -t * s_circle C ((N : ℝ) + 1) ≤ -t * s_circle C (N : ℝ))]
      exact mul_nonneg hdiff (mul_nonneg (by positivity) (fejer_nonneg N θ))
  have hsum := (summable_circle_kernel hC ht θ).hasSum
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
      (b_circle C t k - b_circle C t (k + 1)) * D_kern k θ) atTop
      (𝓝 (∑' k : ℕ, (Real.exp (-t * s_circle C k) - Real.exp (-t * s_circle C (k + 1))) * D_kern k θ)) := by
    simpa [b_circle, Function.comp_def] using
      hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact ge_of_tendsto htend (Eventually.of_forall hpartial)

private lemma summable_circle_cos {C t : ℝ} (hC : 0 < C) (ht : 0 < t) (θ : ℝ) :
    Summable (fun k : ℕ =>
      Real.exp (-t * s_circle C ((k : ℝ) + 1)) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)) := by
  have h1 : Summable (fun k : ℕ =>
      Real.exp (-t * s_circle C ((k : ℝ) + 1)) * (((k : ℝ) + 1) + 1)) := by
    have hc := (summable_exp_s_circle_mul hC ht).comp_injective (add_left_injective 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hc
  refine h1.of_norm_bounded fun k => ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  have hcos : |Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)| ≤ ((k : ℝ) + 1) + 1 := by
    have hle1 := Real.abs_cos_le_one (2 * Real.pi * ((k : ℝ) + 1) * θ)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le

private lemma circle_cos_abel_identity (C t θ : ℝ) (N : ℕ) :
    1 + 2 * ∑ k ∈ Finset.range N,
      b_circle C t (k + 1) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ) =
      2 * ∑ k ∈ Finset.range N, (b_circle C t k - b_circle C t (k + 1)) * D_kern k θ +
        2 * b_circle C t N * D_kern N θ := by
  induction N with
  | zero =>
    simp [b_circle, s_circle_zero, D_kern]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, Finset.sum_range_succ]
    have hD : D_kern (N + 1) θ =
        D_kern N θ + Real.cos (2 * Real.pi * ((N : ℝ) + 1) * θ) := by
      unfold D_kern
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos N)]
      push_cast
      ring
    rw [hD]
    ring

theorem circle_kernel_nonneg {C t : ℝ} (hC : 0 < C) (ht : 0 < t) (θ : ℝ) :
    0 ≤ 1 + 2 * ∑' k : ℕ,
      Real.exp (-t * s_circle C ((k : ℝ) + 1)) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ) := by
  have hcos_sum := summable_circle_cos hC ht θ
  have hlim_lhs : Tendsto (fun N : ℕ =>
      1 + 2 * ∑ k ∈ Finset.range N,
        b_circle C t (k + 1) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)) atTop
      (𝓝 (1 + 2 * ∑' k : ℕ,
        Real.exp (-t * s_circle C ((k : ℝ) + 1)) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ))) := by
    have h0 := hcos_sum.hasSum.tendsto_sum_nat
    have h1 : (fun N : ℕ => 1 + 2 * ∑ k ∈ Finset.range N,
        b_circle C t (k + 1) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)) =
        (fun N : ℕ => 1 + 2 * ∑ k ∈ Finset.range N,
          Real.exp (-t * s_circle C ((k : ℝ) + 1)) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)) := by
      ext N; simp [b_circle, Nat.cast_add, Nat.cast_one]
    rw [h1]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  have hD_tail : Tendsto (fun N : ℕ => 2 * b_circle C t N * D_kern N θ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto (fun N : ℕ => 2 * (Real.exp (-t * s_circle C N) * ((N : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (summable_exp_s_circle_mul hC ht).tendsto_atTop_zero
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hmaj
    have hD_norm : ‖D_kern N θ‖ ≤ (N : ℝ) + 1 := by
      unfold D_kern
      rw [Real.norm_eq_abs]
      calc
        |1 / 2 + ∑ j ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (j : ℝ) * θ)|
            ≤ |1 / 2| + |∑ j ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (j : ℝ) * θ)| := abs_add_le _ _
        _ ≤ 1 / 2 + ∑ j ∈ Finset.Icc 1 N, |Real.cos (2 * Real.pi * (j : ℝ) * θ)| := by
          gcongr
          · norm_num
          · exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ 1 / 2 + ∑ _j ∈ Finset.Icc 1 N, (1 : ℝ) := by
          gcongr with j _
          exact Real.abs_cos_le_one _
        _ ≤ (N : ℝ) + 1 := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
          linarith
    dsimp only [b_circle]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      2 * Real.exp (-t * s_circle C N) * ‖D_kern N θ‖
          ≤ 2 * Real.exp (-t * s_circle C N) * ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hD_norm (by positivity)
      _ = 2 * (Real.exp (-t * s_circle C N) * ((N : ℝ) + 1)) := by ring
  have hlim_rhs : Tendsto (fun N : ℕ =>
      2 * ∑ k ∈ Finset.range N, (b_circle C t k - b_circle C t (k + 1)) * D_kern k θ +
        2 * b_circle C t N * D_kern N θ) atTop
      (𝓝 (2 * ∑' k : ℕ,
        (Real.exp (-t * s_circle C k) - Real.exp (-t * s_circle C (k + 1))) * D_kern k θ + 0)) := by
    have hD_sum : Tendsto (fun N : ℕ =>
        ∑ k ∈ Finset.range N, (b_circle C t k - b_circle C t (k + 1)) * D_kern k θ) atTop
        (𝓝 (∑' k : ℕ,
          (Real.exp (-t * s_circle C k) - Real.exp (-t * s_circle C (k + 1))) * D_kern k θ)) := by
      simpa [b_circle] using (summable_circle_kernel hC ht θ).hasSum.tendsto_sum_nat
    exact (tendsto_const_nhds.mul hD_sum).add hD_tail
  have heq_fn : (fun N : ℕ =>
      1 + 2 * ∑ k ∈ Finset.range N,
        b_circle C t (k + 1) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)) =
      (fun N : ℕ =>
        2 * ∑ k ∈ Finset.range N, (b_circle C t k - b_circle C t (k + 1)) * D_kern k θ +
          2 * b_circle C t N * D_kern N θ) := by
    ext N; exact circle_cos_abel_identity C t θ N
  rw [heq_fn] at hlim_lhs
  have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
  rw [heq, add_zero]
  exact mul_nonneg (by norm_num) (circle_D_kern_sum_nonneg hC ht θ)

private lemma abel_sum_cos (a S : ℕ → ℝ) (hS0 : S 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), a k * (S (k + 1) - S k) =
      a N * S (N + 1) + ∑ k ∈ Finset.range N, (a k - a (k + 1)) * S (k + 1) := by
  induction N with
  | zero => simp [hS0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem circle_pairwise_divergence {C : ℝ} (hC : 0 < C) {θ : ℝ} (hθ : ¬ ∃ z : ℤ, θ = z) :
    ¬ Summable (fun k : ℕ =>
      (Real.sin (Real.pi * ((k : ℝ) + 1) * θ)) ^ 2 / (1 + 2 * s_circle C ((k : ℝ) + 1))) := by
  have hsin : Real.sin (Real.pi * θ) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    rcases h0 with ⟨n, hn⟩
    apply hθ
    refine ⟨n, ?_⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  let a : ℕ → ℝ := fun k => (1 + 2 * s_circle C ((k : ℝ) + 1))⁻¹
  have ha_pos : ∀ k : ℕ, 0 < a k := by
    intro k
    have hs := s_circle_nonneg hC.le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    dsimp only [a]
    positivity
  have ha_anti : Antitone a := by
    intro m n hmn
    dsimp only [a]
    have hs_le : s_circle C ((m : ℝ) + 1) ≤ s_circle C ((n : ℝ) + 1) := by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact ((s_circle_strictMonoOn hC) (mem_Ici.mpr (by positivity))
          (mem_Ici.mpr (by positivity)) (by exact_mod_cast Nat.succ_lt_succ hlt)).le
    have hpos_m : 0 < 1 + 2 * s_circle C ((m : ℝ) + 1) := by
      have := s_circle_nonneg hC.le (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
      linarith
    exact inv_anti₀ hpos_m (by linarith)
  let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)
  have hS0 : S 0 = 0 := by simp [S]
  have hS_eq : ∀ N : ℕ, S N = D_kern N θ - 1 / 2 := by
    intro N
    induction N with
    | zero => simp [S, D_kern]
    | succ N ih =>
      dsimp only [S] at ih ⊢
      rw [Finset.sum_range_succ, ih]
      unfold D_kern
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos N)]
      push_cast
      ring
  let M : ℝ := (2 * |Real.sin (Real.pi * θ)|)⁻¹ + 1 / 2
  have hM_nonneg : 0 ≤ M := by positivity
  have hS_bound : ∀ N : ℕ, |S N| ≤ M := by
    intro N
    have htrig := two_mul_sin_mul_D_kern N θ
    have hsin_pos : 0 < 2 * |Real.sin (Real.pi * θ)| := by positivity
    have hD_bound : |D_kern N θ| ≤ (2 * |Real.sin (Real.pi * θ)|)⁻¹ := by
      have h1 : (2 * |Real.sin (Real.pi * θ)|) * |D_kern N θ| =
          |Real.sin ((2 * (N : ℝ) + 1) * Real.pi * θ)| := by
        calc
          (2 * |Real.sin (Real.pi * θ)|) * |D_kern N θ|
              = |2| * |Real.sin (Real.pi * θ)| * |D_kern N θ| := by
                rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = |2 * Real.sin (Real.pi * θ) * D_kern N θ| := by rw [abs_mul, abs_mul]
          _ = |Real.sin ((2 * (N : ℝ) + 1) * Real.pi * θ)| := by rw [htrig]
      have hle1 : (2 * |Real.sin (Real.pi * θ)|) * |D_kern N θ| ≤ 1 := by
        rw [h1]
        exact Real.abs_sin_le_one _
      rw [← one_div]
      exact (le_div_iff₀ hsin_pos).mpr (by linarith)
    rw [hS_eq N]
    calc
      |D_kern N θ - 1 / 2| ≤ |D_kern N θ| + |1 / 2| := abs_sub _ _
      _ ≤ (2 * |Real.sin (Real.pi * θ)|)⁻¹ + 1 / 2 := by
        gcongr
        norm_num
  have hcos_bound : ∀ N : ℕ,
      |∑ k ∈ Finset.range N, a k * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)| ≤ a 0 * M := by
    intro N
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
      exact mul_nonneg (ha_pos 0).le hM_nonneg
    | succ N =>
      have hrew : ∑ k ∈ Finset.range (N + 1), a k * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ) =
          ∑ k ∈ Finset.range (N + 1), a k * (S (k + 1) - S k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [S]
        rw [Finset.sum_range_succ]
        ring
      rw [hrew, abel_sum_cos a S hS0 N]
      calc
        |a N * S (N + 1) + ∑ k ∈ Finset.range N, (a k - a (k + 1)) * S (k + 1)|
            ≤ |a N * S (N + 1)| + |∑ k ∈ Finset.range N, (a k - a (k + 1)) * S (k + 1)| :=
          abs_add_le _ _
        _ ≤ a N * M + ∑ k ∈ Finset.range N, (a k - a (k + 1)) * M := by
          gcongr
          · rw [abs_mul, abs_of_pos (ha_pos N)]
            exact mul_le_mul_of_nonneg_left (hS_bound (N + 1)) (ha_pos N).le
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            have hdiff : 0 ≤ a k - a (k + 1) := sub_nonneg.mpr (ha_anti (Nat.le_succ k))
            rw [abs_mul, abs_of_nonneg hdiff]
            exact mul_le_mul_of_nonneg_left (hS_bound (k + 1)) hdiff
        _ = a N * M + (a 0 - a N) * M := by
          rw [← Finset.sum_mul, Finset.sum_range_sub' a N]
        _ = a 0 * M := by ring
  have hnot_sum_a : ¬ Summable a := by
    intro hsum_a
    let K : ℝ := 1 + 8 * C * (1 + Real.exp 1)
    have hK_pos : 0 < K := by positivity
    have hle_a : ∀ k : ℕ, K⁻¹ * ((k : ℝ) + 1)⁻¹ ≤ a k := by
      intro k
      have hy_pos : 0 < (k : ℝ) + 1 + Real.exp 1 := by positivity
      have hlog_sq : (Real.log ((k : ℝ) + 1 + Real.exp 1)) ^ 2 ≤
          4 * ((k : ℝ) + 1 + Real.exp 1) := by
        have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1 + Real.exp 1) := Real.sqrt_pos.mpr hy_pos
        have hlog_sqrt : Real.log (Real.sqrt ((k : ℝ) + 1 + Real.exp 1)) ≤
            Real.sqrt ((k : ℝ) + 1 + Real.exp 1) := by
          linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
        have hlog_eq : Real.log ((k : ℝ) + 1 + Real.exp 1) =
            2 * Real.log (Real.sqrt ((k : ℝ) + 1 + Real.exp 1)) := by
          have hsq : (Real.sqrt ((k : ℝ) + 1 + Real.exp 1)) ^ 2 = (k : ℝ) + 1 + Real.exp 1 :=
            Real.sq_sqrt hy_pos.le
          nth_rw 1 [← hsq, Real.log_pow]
          norm_num
        have hlog_nonneg : 0 ≤ Real.log ((k : ℝ) + 1 + Real.exp 1) := by
          rw [← Real.log_one]
          exact Real.log_le_log zero_lt_one (by linarith [Real.exp_pos 1])
        have hle2 : Real.log ((k : ℝ) + 1 + Real.exp 1) ≤
            2 * Real.sqrt ((k : ℝ) + 1 + Real.exp 1) := by linarith
        calc
          (Real.log ((k : ℝ) + 1 + Real.exp 1)) ^ 2
              ≤ (2 * Real.sqrt ((k : ℝ) + 1 + Real.exp 1)) ^ 2 := by nlinarith
          _ = 4 * (Real.sqrt ((k : ℝ) + 1 + Real.exp 1)) ^ 2 := by ring
          _ = 4 * ((k : ℝ) + 1 + Real.exp 1) := by rw [Real.sq_sqrt hy_pos.le]
      have hy_le : (k : ℝ) + 1 + Real.exp 1 ≤ (1 + Real.exp 1) * ((k : ℝ) + 1) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [Real.exp_pos 1]
      have hdenom_le : 1 + 2 * s_circle C ((k : ℝ) + 1) ≤ K * ((k : ℝ) + 1) := by
        unfold s_circle
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc
          1 + 2 * (C * ((Real.log ((k : ℝ) + 1 + Real.exp 1)) ^ 2 - 1))
              ≤ 1 + 2 * (C * (4 * ((1 + Real.exp 1) * ((k : ℝ) + 1)))) := by
            gcongr
            linarith
          _ ≤ 1 * ((k : ℝ) + 1) + 8 * C * (1 + Real.exp 1) * ((k : ℝ) + 1) := by
            nlinarith
          _ = K * ((k : ℝ) + 1) := by dsimp only [K]; ring
      have hpos1 : 0 < 1 + 2 * s_circle C ((k : ℝ) + 1) := by
        have := s_circle_nonneg hC.le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        linarith
      calc
        K⁻¹ * ((k : ℝ) + 1)⁻¹ = (K * ((k : ℝ) + 1))⁻¹ := by rw [mul_inv]
        _ ≤ (1 + 2 * s_circle C ((k : ℝ) + 1))⁻¹ := inv_anti₀ hpos1 hdenom_le
    have hsum_inv_mul : Summable (fun k : ℕ => K⁻¹ * ((k : ℝ) + 1)⁻¹) :=
      hsum_a.of_nonneg_of_le (fun k => by positivity) hle_a
    have hsum_inv : Summable (fun k : ℕ => ((k : ℝ) + 1)⁻¹) := by
      have hmul := hsum_inv_mul.mul_left K
      simpa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne'] using hmul
    have hsum_nat : Summable (fun k : ℕ => (k : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsum_inv
    exact Real.not_summable_natCast_inv hsum_nat
  intro hsum
  have hsum_nonneg : ∀ k : ℕ,
      0 ≤ (Real.sin (Real.pi * ((k : ℝ) + 1) * θ)) ^ 2 / (1 + 2 * s_circle C ((k : ℝ) + 1)) := by
    intro k
    have hs := s_circle_nonneg hC.le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    positivity
  have hpartial_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, a k * (1 / 2) ≤
        (∑' k : ℕ, (Real.sin (Real.pi * ((k : ℝ) + 1) * θ)) ^ 2 / (1 + 2 * s_circle C ((k : ℝ) + 1))) +
          1 / 2 * (a 0 * M) := by
    intro N
    have h1 : ∑ k ∈ Finset.range N,
        (Real.sin (Real.pi * ((k : ℝ) + 1) * θ)) ^ 2 / (1 + 2 * s_circle C ((k : ℝ) + 1)) ≤
        ∑' k : ℕ, (Real.sin (Real.pi * ((k : ℝ) + 1) * θ)) ^ 2 / (1 + 2 * s_circle C ((k : ℝ) + 1)) :=
      hsum.sum_le_tsum (Finset.range N) (fun k _ => hsum_nonneg k)
    have htrig_id : ∀ k : ℕ,
        (Real.sin (Real.pi * ((k : ℝ) + 1) * θ)) ^ 2 / (1 + 2 * s_circle C ((k : ℝ) + 1)) =
          a k * (1 / 2) - 1 / 2 * (a k * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)) := by
      intro k
      have hsq : (Real.sin (Real.pi * ((k : ℝ) + 1) * θ)) ^ 2 =
          (1 - Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ)) / 2 := by
        have h2 := Real.cos_two_mul (Real.pi * ((k : ℝ) + 1) * θ)
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * ((k : ℝ) + 1) * θ)
        have harg : 2 * (Real.pi * ((k : ℝ) + 1) * θ) = 2 * Real.pi * ((k : ℝ) + 1) * θ := by ring
        rw [harg] at h2
        linarith
      rw [hsq, div_eq_mul_inv]
      dsimp only [a]
      ring
    have hsum_id : ∑ k ∈ Finset.range N,
        (Real.sin (Real.pi * ((k : ℝ) + 1) * θ)) ^ 2 / (1 + 2 * s_circle C ((k : ℝ) + 1)) =
        ∑ k ∈ Finset.range N, a k * (1 / 2) -
          1 / 2 * ∑ k ∈ Finset.range N, a k * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ) := by
      simp_rw [htrig_id, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_id] at h1
    have h2 : 1 / 2 * ∑ k ∈ Finset.range N, a k * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * θ) ≤
        1 / 2 * (a 0 * M) := by
      have habs := abs_le.mp (hcos_bound N)
      linarith
    linarith
  have hsum_half : Summable (fun k : ℕ => a k * (1 / 2)) :=
    summable_of_sum_range_le (fun k => mul_nonneg (ha_pos k).le (by norm_num)) hpartial_le
  have hsum_a : Summable a := by
    have h2 := hsum_half.mul_right 2
    simpa [mul_assoc] using h2
  exact hnot_sum_a hsum_a

/-! ## Part 2: Breadth-First Dyadic Partitions on `[0, 1)` -/

def bfLevel (k : ℕ) : ℕ := Nat.log 2 (k + 1)

def bfRem (k : ℕ) : ℕ := k + 1 - 2 ^ bfLevel k

private lemma bfLevel_pow_le (k : ℕ) : 2 ^ bfLevel k ≤ k + 1 :=
  Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)

private lemma lt_bfLevel_pow_succ (k : ℕ) : k + 1 < 2 ^ (bfLevel k + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) (k + 1)

private lemma bfRem_lt (k : ℕ) : bfRem k < 2 ^ bfLevel k := by
  unfold bfRem
  have hlt := lt_bfLevel_pow_succ k
  rw [pow_succ'] at hlt
  omega

private lemma bf_split_eq (k : ℕ) : 2 ^ bfLevel k + bfRem k = k + 1 := by
  unfold bfRem
  have hle := bfLevel_pow_le k
  omega

noncomputable def bfLeft (k j : ℕ) : ℝ :=
  if j < 2 * bfRem k then (j : ℝ) / (2 : ℝ) ^ (bfLevel k + 1)
  else ((j - bfRem k : ℕ) : ℝ) / (2 : ℝ) ^ (bfLevel k)

noncomputable def bfAtomLen (k j : ℕ) : ℝ :=
  if j < 2 * bfRem k then ((2 : ℝ) ^ (bfLevel k + 1))⁻¹
  else ((2 : ℝ) ^ (bfLevel k))⁻¹

noncomputable def bfRight (k j : ℕ) : ℝ :=
  bfLeft k j + bfAtomLen k j

noncomputable def bfAtom (k j : ℕ) : Set ℝ :=
  Ico (bfLeft k j) (bfRight k j)

noncomputable def bfAtomIdx (k : ℕ) (x : ℝ) : ℕ :=
  if x < (bfRem k : ℝ) / (2 : ℝ) ^ (bfLevel k) then
    ⌊x * (2 : ℝ) ^ (bfLevel k + 1)⌋₊
  else
    bfRem k + ⌊x * (2 : ℝ) ^ (bfLevel k)⌋₊

private lemma bfAtomLen_pos (k j : ℕ) : 0 < bfAtomLen k j := by
  unfold bfAtomLen
  split_ifs <;> positivity

theorem bf_atom_length_lb (k j : ℕ) :
    1 / (2 * ((k : ℝ) + 1)) ≤ bfAtomLen k j := by
  have hpow : (2 : ℝ) ^ (bfLevel k + 1) ≤ 2 * ((k : ℝ) + 1) := by
    have hnat : 2 ^ bfLevel k ≤ k + 1 := bfLevel_pow_le k
    have hreal : (2 : ℝ) ^ bfLevel k ≤ (k : ℝ) + 1 := by exact_mod_cast hnat
    rw [pow_succ']
    linarith
  have hinv : 1 / (2 * ((k : ℝ) + 1)) ≤ ((2 : ℝ) ^ (bfLevel k + 1))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hpow
  unfold bfAtomLen
  split_ifs with h
  · exact hinv
  · refine hinv.trans (inv_anti₀ (by positivity) ?_)
    rw [pow_succ']
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ bfLevel k := by positivity
    linarith

private lemma two_mul_bfRem_le (k : ℕ) : 2 * bfRem k ≤ k + 1 := by
  unfold bfRem
  have hlt := lt_bfLevel_pow_succ k
  rw [pow_succ'] at hlt
  have hle := bfLevel_pow_le k
  omega

theorem bf_atom_count (k : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    bfAtomIdx k x < k + 1 ∧ x ∈ bfAtom k (bfAtomIdx k x) ∧
      ∀ j < k + 1, x ∈ bfAtom k j → j = bfAtomIdx k x := by
  rcases hx with ⟨hx0, hx1⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ bfLevel k := by positivity
  have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (bfLevel k + 1) := by positivity
  have hsplit := bf_split_eq k
  have hrem_lt := bfRem_lt k
  have h2rem_le := two_mul_bfRem_le k
  by_cases hlt : x < (bfRem k : ℝ) / (2 : ℝ) ^ bfLevel k
  · have hj_lt : ⌊x * (2 : ℝ) ^ (bfLevel k + 1)⌋₊ < 2 * bfRem k := by
      have hmul : x * (2 : ℝ) ^ (bfLevel k + 1) < ((2 * bfRem k : ℕ) : ℝ) := by
        have h1 : x * (2 : ℝ) ^ bfLevel k < (bfRem k : ℝ) := (lt_div_iff₀ hpow_pos).mp hlt
        push_cast
        rw [pow_succ']
        linarith
      exact (Nat.floor_lt (mul_nonneg hx0 hpow1_pos.le)).mpr hmul
    have hidx : bfAtomIdx k x = ⌊x * (2 : ℝ) ^ (bfLevel k + 1)⌋₊ := by
      simp [bfAtomIdx, hlt]
    have hmem : x ∈ bfAtom k (bfAtomIdx k x) := by
      rw [hidx]
      simp only [bfAtom, bfRight, bfLeft, bfAtomLen, hj_lt, ↓reduceIte, mem_Ico]
      constructor
      · exact (div_le_iff₀ hpow1_pos).mpr (Nat.floor_le (mul_nonneg hx0 hpow1_pos.le))
      · have hlt1 : x * (2 : ℝ) ^ (bfLevel k + 1) < (⌊x * (2 : ℝ) ^ (bfLevel k + 1)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [inv_eq_one_div, ← add_div]
        exact (lt_div_iff₀ hpow1_pos).mpr hlt1
    refine ⟨?_, hmem, ?_⟩
    · rw [hidx]; omega
    · intro j hj hxj
      rw [hidx]
      by_cases hj2 : j < 2 * bfRem k
      · simp only [bfAtom, bfRight, bfLeft, bfAtomLen, hj2, ↓reduceIte, mem_Ico] at hxj
        have h1 : (j : ℝ) ≤ x * (2 : ℝ) ^ (bfLevel k + 1) := (div_le_iff₀ hpow1_pos).mp hxj.1
        have h2 : x * (2 : ℝ) ^ (bfLevel k + 1) < (j : ℝ) + 1 := by
          have := hxj.2
          rw [inv_eq_one_div, ← add_div] at this
          exact (lt_div_iff₀ hpow1_pos).mp this
        exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩ |>.symm
      · exfalso
        simp only [bfAtom, bfRight, bfLeft, bfAtomLen, hj2, ↓reduceIte, mem_Ico] at hxj
        have hge : (bfRem k : ℝ) ≤ ((j - bfRem k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : bfRem k ≤ j - bfRem k)
        have hle1 : (bfRem k : ℝ) / (2 : ℝ) ^ bfLevel k ≤ x :=
          (div_le_div_of_nonneg_right hge hpow_pos.le).trans hxj.1
        linarith
  · have hge : (bfRem k : ℝ) / (2 : ℝ) ^ bfLevel k ≤ x := not_lt.mp hlt
    have hidx : bfAtomIdx k x = bfRem k + ⌊x * (2 : ℝ) ^ bfLevel k⌋₊ := by
      simp [bfAtomIdx, hlt]
    have hq_ge : bfRem k ≤ ⌊x * (2 : ℝ) ^ bfLevel k⌋₊ := by
      refine Nat.le_floor ?_
      exact (div_le_iff₀ hpow_pos).mp hge
    have hq_lt : ⌊x * (2 : ℝ) ^ bfLevel k⌋₊ < 2 ^ bfLevel k := by
      refine (Nat.floor_lt (mul_nonneg hx0 hpow_pos.le)).mpr ?_
      have : x * (2 : ℝ) ^ bfLevel k < 1 * (2 : ℝ) ^ bfLevel k :=
        mul_lt_mul_of_pos_right hx1 hpow_pos
      simpa using this
    have hnot_lt : ¬ (bfRem k + ⌊x * (2 : ℝ) ^ bfLevel k⌋₊ < 2 * bfRem k) := by omega
    have hmem : x ∈ bfAtom k (bfAtomIdx k x) := by
      rw [hidx]
      have hsub : bfRem k + ⌊x * (2 : ℝ) ^ bfLevel k⌋₊ - bfRem k = ⌊x * (2 : ℝ) ^ bfLevel k⌋₊ := by
        omega
      simp only [bfAtom, bfRight, bfLeft, bfAtomLen, hnot_lt, ↓reduceIte, hsub, mem_Ico]
      constructor
      · exact (div_le_iff₀ hpow_pos).mpr (Nat.floor_le (mul_nonneg hx0 hpow_pos.le))
      · have hlt1 : x * (2 : ℝ) ^ bfLevel k < (⌊x * (2 : ℝ) ^ bfLevel k⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [inv_eq_one_div, ← add_div]
        exact (lt_div_iff₀ hpow_pos).mpr hlt1
    refine ⟨?_, hmem, ?_⟩
    · rw [hidx]; omega
    · intro j hj hxj
      rw [hidx]
      by_cases hj2 : j < 2 * bfRem k
      · exfalso
        simp only [bfAtom, bfRight, bfLeft, bfAtomLen, hj2, ↓reduceIte, mem_Ico] at hxj
        have hlt_r : x < (2 * bfRem k : ℝ) / (2 : ℝ) ^ (bfLevel k + 1) := by
          have h1 := hxj.2
          rw [inv_eq_one_div, ← add_div] at h1
          have hle_j : (j : ℝ) + 1 ≤ 2 * (bfRem k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * bfRem k)
          exact h1.trans_le (div_le_div_of_nonneg_right hle_j hpow1_pos.le)
        have heq_r : (2 * (bfRem k : ℝ)) / (2 : ℝ) ^ (bfLevel k + 1) =
            (bfRem k : ℝ) / (2 : ℝ) ^ bfLevel k := by
          rw [pow_succ']
          field_simp [hpow_pos.ne']
        linarith
      · simp only [bfAtom, bfRight, bfLeft, bfAtomLen, hj2, ↓reduceIte, mem_Ico] at hxj
        have h1 : ((j - bfRem k : ℕ) : ℝ) ≤ x * (2 : ℝ) ^ bfLevel k :=
          (div_le_iff₀ hpow_pos).mp hxj.1
        have h2 : x * (2 : ℝ) ^ bfLevel k < ((j - bfRem k : ℕ) : ℝ) + 1 := by
          have := hxj.2
          rw [inv_eq_one_div, ← add_div] at this
          exact (lt_div_iff₀ hpow_pos).mp this
        have hfl : ⌊x * (2 : ℝ) ^ bfLevel k⌋₊ = j - bfRem k :=
          (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩
        rw [hfl]
        omega

def bfParent (k j : ℕ) : ℕ :=
  if k = 0 then 0
  else
    let r := bfRem (k - 1)
    if j < 2 * r then j
    else if j ≤ 2 * r + 1 then 2 * r
    else j - 1

private lemma bfAtom_subset_Ico_zero_one (k j : ℕ) (hj : j < k + 1) :
    bfAtom k j ⊆ Ico (0 : ℝ) 1 := by
  intro x hx
  simp only [bfAtom, bfRight, bfLeft, bfAtomLen, mem_Ico] at hx
  rcases hx with ⟨hx1, hx2⟩
  split_ifs at hx1 hx2 with h
  · constructor
    · exact le_trans (by positivity) hx1
    · have hpow1 : (0 : ℝ) < (2 : ℝ) ^ (bfLevel k + 1) := by positivity
      have hle : (j : ℝ) + 1 ≤ (2 : ℝ) ^ (bfLevel k + 1) := by
        have h1 : j + 1 ≤ 2 * bfRem k := h
        have h2 : 2 * bfRem k ≤ 2 ^ (bfLevel k + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left 2 (bfRem_lt k).le
        exact_mod_cast h1.trans h2
      have h3 : ((j : ℝ) + 1) / (2 : ℝ) ^ (bfLevel k + 1) ≤ 1 :=
        (div_le_one hpow1).mpr hle
      rw [inv_eq_one_div, ← add_div] at hx2
      exact hx2.trans_le h3
  · constructor
    · exact le_trans (by positivity) hx1
    · have hpow : (0 : ℝ) < (2 : ℝ) ^ bfLevel k := by positivity
      have hsplit := bf_split_eq k
      have hle : ((j - bfRem k : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ bfLevel k := by
        exact_mod_cast (by omega : j - bfRem k + 1 ≤ 2 ^ bfLevel k)
      have h3 : (((j - bfRem k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ bfLevel k ≤ 1 :=
        (div_le_one hpow).mpr hle
      rw [inv_eq_one_div, ← add_div] at hx2
      exact hx2.trans_le h3

theorem bf_nested {k j : ℕ} (hk : 1 ≤ k) (hj : j < k + 1) :
    bfParent k j < k ∧ bfAtom k j ⊆ bfAtom (k - 1) (bfParent k j) := by
  have hk0 : k ≠ 0 := by omega
  set l := bfLevel (k - 1)
  set r := bfRem (k - 1)
  have hr_lt : r < 2 ^ l := bfRem_lt (k - 1)
  have hsplit_prev : 2 ^ l + r = k := by
    have hsp := bf_split_eq (k - 1)
    dsimp only [l, r] at hsp ⊢
    omega
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (l + 1) := by positivity
  by_cases hwrap : r + 1 < 2 ^ l
  · have hlog : bfLevel k = l := by
      unfold bfLevel
      have h1 : l ≤ Nat.log 2 (k + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have h2 : Nat.log 2 (k + 1) < l + 1 := Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ']; omega)
      omega
    have hrem : bfRem k = r + 1 := by
      unfold bfRem
      rw [hlog]
      omega
    have hlt_parent : bfParent k j < k := by
      unfold bfParent
      simp only [hk0, ↓reduceIte]
      split_ifs <;> omega
    refine ⟨hlt_parent, fun x hx => ?_⟩
    simp only [bfAtom, bfRight, bfLeft, bfAtomLen, mem_Ico] at hx
    rw [hlog, hrem] at hx
    rcases hx with ⟨hx1, hx2⟩
    unfold bfParent
    simp only [hk0, ↓reduceIte, bfAtom, bfRight, bfLeft, bfAtomLen, mem_Ico,
      show bfLevel (k - 1) = l from rfl, show bfRem (k - 1) = r from rfl]
    change (if _ then _ else _) ≤ x ∧ x < (if _ then _ else _) + (if _ then _ else _)
    by_cases hj1 : j < 2 * r
    · have hj2 : j < 2 * (r + 1) := by omega
      simp only [hj1, hj2, ↓reduceIte] at hx1 hx2 ⊢
      exact ⟨hx1, hx2⟩
    · by_cases hj2 : j ≤ 2 * r + 1
      · have hj_lt : j < 2 * (r + 1) := by omega
        have hnot : ¬ (2 * r < 2 * r) := lt_irrefl _
        simp only [hj_lt, ↓reduceIte] at hx1 hx2
        simp only [hj1, hj2, hnot, ↓reduceIte]
        have hsub : 2 * r - r = r := by omega
        rw [hsub]
        have hleft_le : (r : ℝ) / (2 : ℝ) ^ l ≤ (j : ℝ) / (2 : ℝ) ^ (l + 1) := by
          have hle_nat : 2 * r ≤ j := by omega
          have h1 : (2 * (r : ℝ)) / (2 : ℝ) ^ (l + 1) ≤ (j : ℝ) / (2 : ℝ) ^ (l + 1) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hpow1_pos.le
          have h2 : (r : ℝ) / (2 : ℝ) ^ l = (2 * (r : ℝ)) / (2 : ℝ) ^ (l + 1) := by
            rw [pow_succ']; field_simp [hpow_pos.ne']
          linarith
        have hright_le : (j : ℝ) / (2 : ℝ) ^ (l + 1) + ((2 : ℝ) ^ (l + 1))⁻¹ ≤
            (r : ℝ) / (2 : ℝ) ^ l + ((2 : ℝ) ^ l)⁻¹ := by
          have hle_nat : j + 1 ≤ 2 * r + 2 := by omega
          have h1 : ((j : ℝ) + 1) / (2 : ℝ) ^ (l + 1) ≤ (2 * (r : ℝ) + 2) / (2 : ℝ) ^ (l + 1) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hpow1_pos.le
          have h2 : (2 * (r : ℝ) + 2) / (2 : ℝ) ^ (l + 1) = (r : ℝ) / (2 : ℝ) ^ l + ((2 : ℝ) ^ l)⁻¹ := by
            rw [pow_succ']; field_simp [hpow_pos.ne']
          rw [inv_eq_one_div, ← add_div]
          linarith
        exact ⟨hleft_le.trans hx1, hx2.trans_le hright_le⟩
      · have hj_not : ¬ (j < 2 * (r + 1)) := by omega
        have hj1_not : ¬ (j - 1 < 2 * r) := by omega
        simp only [hj_not, hj1, hj2, hj1_not, ↓reduceIte] at hx1 hx2 ⊢
        have hsub : j - (r + 1) = (j - 1) - r := by omega
        rw [hsub] at hx1 hx2
        exact ⟨hx1, hx2⟩
  · have hr_eq : r + 1 = 2 ^ l := by omega
    have hk1_eq : k + 1 = 2 ^ (l + 1) := by rw [pow_succ']; omega
    have hlog : bfLevel k = l + 1 := by
      unfold bfLevel
      rw [hk1_eq, Nat.log_pow (by norm_num)]
    have hrem : bfRem k = 0 := by
      unfold bfRem
      rw [hlog, hk1_eq, Nat.sub_self]
    have hlt_parent : bfParent k j < k := by
      unfold bfParent
      simp only [hk0, ↓reduceIte]
      split_ifs <;> omega
    refine ⟨hlt_parent, fun x hx => ?_⟩
    simp only [bfAtom, bfRight, bfLeft, bfAtomLen, mem_Ico] at hx
    rw [hlog, hrem] at hx
    simp only [mul_zero, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte] at hx
    rcases hx with ⟨hx1, hx2⟩
    unfold bfParent
    simp only [hk0, ↓reduceIte, bfAtom, bfRight, bfLeft, bfAtomLen, mem_Ico,
      show bfLevel (k - 1) = l from rfl, show bfRem (k - 1) = r from rfl]
    change (if _ then _ else _) ≤ x ∧ x < (if _ then _ else _) + (if _ then _ else _)
    by_cases hj1 : j < 2 * r
    · simp only [hj1, ↓reduceIte]
      exact ⟨hx1, hx2⟩
    · have hj2 : j ≤ 2 * r + 1 := by omega
      have hnot : ¬ (2 * r < 2 * r) := lt_irrefl _
      simp only [hj1, hj2, hnot, ↓reduceIte]
      have hsub : 2 * r - r = r := by omega
      rw [hsub]
      have hleft_le : (r : ℝ) / (2 : ℝ) ^ l ≤ (j : ℝ) / (2 : ℝ) ^ (l + 1) := by
        have hle_nat : 2 * r ≤ j := by omega
        have h1 : (2 * (r : ℝ)) / (2 : ℝ) ^ (l + 1) ≤ (j : ℝ) / (2 : ℝ) ^ (l + 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hpow1_pos.le
        have h2 : (r : ℝ) / (2 : ℝ) ^ l = (2 * (r : ℝ)) / (2 : ℝ) ^ (l + 1) := by
          rw [pow_succ']; field_simp [hpow_pos.ne']
        linarith
      have hright_le : (j : ℝ) / (2 : ℝ) ^ (l + 1) + ((2 : ℝ) ^ (l + 1))⁻¹ ≤
          (r : ℝ) / (2 : ℝ) ^ l + ((2 : ℝ) ^ l)⁻¹ := by
        have hle_nat : j + 1 ≤ 2 * r + 2 := by omega
        have h1 : ((j : ℝ) + 1) / (2 : ℝ) ^ (l + 1) ≤ (2 * (r : ℝ) + 2) / (2 : ℝ) ^ (l + 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hpow1_pos.le
        have h2 : (2 * (r : ℝ) + 2) / (2 : ℝ) ^ (l + 1) = (r : ℝ) / (2 : ℝ) ^ l + ((2 : ℝ) ^ l)⁻¹ := by
          rw [pow_succ']; field_simp [hpow_pos.ne']
        rw [inv_eq_one_div, ← add_div]
        linarith
      exact ⟨hleft_le.trans hx1, hx2.trans_le hright_le⟩

noncomputable def bfKernel (k : ℕ) (x y : ℝ) : ℝ :=
  if bfAtomIdx k x = bfAtomIdx k y then (bfAtomLen k (bfAtomIdx k x))⁻¹ else 0

theorem bf_kernel_bound (k : ℕ) (x y : ℝ) :
    0 ≤ bfKernel k x y ∧ bfKernel k x y ≤ 2 * ((k : ℝ) + 1) := by
  unfold bfKernel
  split_ifs with h
  · constructor
    · exact inv_nonneg.mpr (bfAtomLen_pos k _).le
    · have hlb := bf_atom_length_lb k (bfAtomIdx k x)
      have hinv := inv_anti₀ (by positivity) hlb
      simpa [one_div] using hinv
  · exact ⟨le_rfl, by positivity⟩

theorem bf_kernel_integral (k : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∫ y in Ico (0 : ℝ) 1, bfKernel k x y = 1 := by
  have hcount := bf_atom_count k hx
  set j := bfAtomIdx k x
  have hj_lt : j < k + 1 := hcount.1
  have hsub : bfAtom k j ⊆ Ico (0 : ℝ) 1 := bfAtom_subset_Ico_zero_one k j hj_lt
  have hcongr : EqOn (bfKernel k x)
      (Set.indicator (bfAtom k j) (fun _ => (bfAtomLen k j)⁻¹)) (Ico (0 : ℝ) 1) := by
    intro y hy
    have hy_count := bf_atom_count k hy
    by_cases hyj : y ∈ bfAtom k j
    · have heq : j = bfAtomIdx k y := hy_count.2.2 j hj_lt hyj
      change (if j = bfAtomIdx k y then (bfAtomLen k j)⁻¹ else 0) = _
      rw [ite_eq_left heq, Set.indicator_of_mem hyj]
    · have hne : j ≠ bfAtomIdx k y := by
        intro heq
        apply hyj
        rw [heq]
        exact hy_count.2.1
      change (if j = bfAtomIdx k y then (bfAtomLen k j)⁻¹ else 0) = _
      rw [ite_eq_right hne, Set.indicator_of_notMem hyj]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr]
  have hm_atom : MeasurableSet (bfAtom k j) := measurableSet_Ico
  rw [setIntegral_indicator hm_atom, inter_eq_self_of_subset_right hsub]
  rw [setIntegral_const, smul_eq_mul]
  unfold bfAtom bfRight
  have hlen : bfLeft k j + bfAtomLen k j - bfLeft k j = bfAtomLen k j := by ring
  rw [Measure.real_def, Real.volume_Ico, hlen, ENNReal.toReal_ofReal (bfAtomLen_pos k j).le]
  exact mul_inv_cancel₀ (bfAtomLen_pos k j).ne'

theorem bf_kernel_spectral_bound (lam : ℕ → ℝ) (_hlam0 : lam 0 = 1)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_anti : Antitone lam)
    {t : ℝ} (ht : 0 < t) (hsum : Summable (fun k : ℕ => (lam k) ^ t)) (x y : ℝ) :
    Summable (fun k : ℕ => ((lam k) ^ t - (lam (k + 1)) ^ t) * bfKernel k x y) ∧
    0 ≤ ∑' k : ℕ, ((lam k) ^ t - (lam (k + 1)) ^ t) * bfKernel k x y ∧
    ∑' k : ℕ, ((lam k) ^ t - (lam (k + 1)) ^ t) * bfKernel k x y ≤ 2 * ∑' k : ℕ, (lam k) ^ t := by
  let a : ℕ → ℝ := fun k => (lam k) ^ t
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k => (Real.rpow_pos_of_pos (hlam_pos k) t).le
  have ha_anti : Antitone a := fun m n hmn =>
    Real.rpow_le_rpow (hlam_pos n).le (hlam_anti hmn) ht.le
  have hdiff_nonneg : ∀ k : ℕ, 0 ≤ a k - a (k + 1) :=
    fun k => sub_nonneg.mpr (ha_anti (Nat.le_succ k))
  have hsbp : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (a k - a (k + 1)) * ((k : ℝ) + 1) =
        (∑ k ∈ Finset.range N, a k) - (N : ℝ) * a N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast
      ring
  have hpartial_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((lam k) ^ t - (lam (k + 1)) ^ t) * bfKernel k x y ≤
        2 * ∑' k : ℕ, (lam k) ^ t := by
    intro N
    calc
      ∑ k ∈ Finset.range N, (a k - a (k + 1)) * bfKernel k x y
          ≤ ∑ k ∈ Finset.range N, (a k - a (k + 1)) * (2 * ((k : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (bf_kernel_bound k x y).2 (hdiff_nonneg k)
      _ = 2 * ∑ k ∈ Finset.range N, (a k - a (k + 1)) * ((k : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = 2 * ((∑ k ∈ Finset.range N, a k) - (N : ℝ) * a N) := by rw [hsbp N]
      _ ≤ 2 * ∑ k ∈ Finset.range N, a k := by
        have hNa : 0 ≤ (N : ℝ) * a N := mul_nonneg (Nat.cast_nonneg N) (ha_nonneg N)
        linarith
      _ ≤ 2 * ∑' k : ℕ, a k := by
        gcongr
        exact hsum.sum_le_tsum (Finset.range N) (fun k _ => ha_nonneg k)
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ ((lam k) ^ t - (lam (k + 1)) ^ t) * bfKernel k x y :=
    fun k => mul_nonneg (hdiff_nonneg k) (bf_kernel_bound k x y).1
  have hsum_bf : Summable (fun k : ℕ => ((lam k) ^ t - (lam (k + 1)) ^ t) * bfKernel k x y) :=
    summable_of_sum_range_le hterm_nonneg hpartial_le
  refine ⟨hsum_bf, tsum_nonneg hterm_nonneg, ?_⟩
  exact le_of_tendsto hsum_bf.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial_le)

/-! ## Part 3: Finite Reversible Chains on `Fin (2 ^ m)` -/

noncomputable def condExpMat {n : ℕ} (f : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v =>
    if f u = f v then ((Finset.univ.filter (fun w => f w = f u)).card : ℝ)⁻¹ else 0

private lemma condExpMat_nonneg {n : ℕ} (f : Fin n → ℕ) (u v : Fin n) :
    0 ≤ condExpMat f u v := by
  unfold condExpMat
  simp only [Matrix.of_apply]
  split_ifs <;> positivity

private lemma condExpMat_mul_of_coarsening {n : ℕ} {f g : Fin n → ℕ}
    (hfg : ∀ u v, g u = g v → f u = f v) :
    condExpMat f * condExpMat g = condExpMat f := by
  ext u w
  rw [Matrix.mul_apply]
  unfold condExpMat
  simp only [Matrix.of_apply]
  by_cases hfuw : f u = f w
  · rw [ite_eq_left hfuw]
    have hzero : ∀ v : Fin n, g v ≠ g w →
        (if f u = f v then ((Finset.univ.filter (fun x => f x = f u)).card : ℝ)⁻¹ else 0) *
        (if g v = g w then ((Finset.univ.filter (fun x => g x = g v)).card : ℝ)⁻¹ else 0) = 0 := by
      intro v hv
      simp [hv]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => g v = g w)
      (fun v => (if f u = f v then ((Finset.univ.filter (fun x => f x = f u)).card : ℝ)⁻¹ else 0) *
        (if g v = g w then ((Finset.univ.filter (fun x => g x = g v)).card : ℝ)⁻¹ else 0))
    rw [← hpart]
    have hzero_sum : ∑ v ∈ Finset.univ.filter (fun v => ¬ (g v = g w)),
        (if f u = f v then ((Finset.univ.filter (fun x => f x = f u)).card : ℝ)⁻¹ else 0) *
        (if g v = g w then ((Finset.univ.filter (fun x => g x = g v)).card : ℝ)⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => hzero v (Finset.mem_filter.mp hv).2
    rw [hzero_sum, add_zero]
    have hcongr : ∑ v ∈ Finset.univ.filter (fun v => g v = g w),
        (if f u = f v then ((Finset.univ.filter (fun x => f x = f u)).card : ℝ)⁻¹ else 0) *
        (if g v = g w then ((Finset.univ.filter (fun x => g x = g v)).card : ℝ)⁻¹ else 0) =
        ∑ _v ∈ Finset.univ.filter (fun v => g v = g w),
          ((Finset.univ.filter (fun x => f x = f u)).card : ℝ)⁻¹ *
          ((Finset.univ.filter (fun x => g x = g w)).card : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hgw : g v = g w := (Finset.mem_filter.mp hv).2
      have hfu : f u = f v := hfuw.trans (hfg v w hgw).symm
      simp only [hfu, hgw, ↓reduceIte]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hc_pos : (0 : ℝ) < (Finset.univ.filter (fun v => g v = g w)).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, by simp⟩)
    field_simp [hc_pos.ne']
  · simp only [hfuw, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hgw : g v = g w
    · have hfv : f v = f w := hfg v w hgw
      have hne : f u ≠ f v := fun h => hfuw (h.trans hfv)
      simp [hne]
    · simp [hgw]

private lemma condExpMat_mul_coarsening_right {n : ℕ} {f g : Fin n → ℕ}
    (hfg : ∀ u v, g u = g v → f u = f v) :
    condExpMat g * condExpMat f = condExpMat f := by
  ext u w
  rw [Matrix.mul_apply]
  unfold condExpMat
  simp only [Matrix.of_apply]
  by_cases hfuw : f u = f w
  · rw [ite_eq_left hfuw]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => g u = g v)
      (fun v => (if g u = g v then ((Finset.univ.filter (fun x => g x = g u)).card : ℝ)⁻¹ else 0) *
        (if f v = f w then ((Finset.univ.filter (fun x => f x = f v)).card : ℝ)⁻¹ else 0))
    rw [← hpart]
    have hzero_sum : ∑ v ∈ Finset.univ.filter (fun v => ¬ (g u = g v)),
        (if g u = g v then ((Finset.univ.filter (fun x => g x = g u)).card : ℝ)⁻¹ else 0) *
        (if f v = f w then ((Finset.univ.filter (fun x => f x = f v)).card : ℝ)⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
    rw [hzero_sum, add_zero]
    have hcongr : ∑ v ∈ Finset.univ.filter (fun v => g u = g v),
        (if g u = g v then ((Finset.univ.filter (fun x => g x = g u)).card : ℝ)⁻¹ else 0) *
        (if f v = f w then ((Finset.univ.filter (fun x => f x = f v)).card : ℝ)⁻¹ else 0) =
        ∑ _v ∈ Finset.univ.filter (fun v => g u = g v),
          ((Finset.univ.filter (fun x => g x = g u)).card : ℝ)⁻¹ *
          ((Finset.univ.filter (fun x => f x = f u)).card : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hguv : g u = g v := (Finset.mem_filter.mp hv).2
      have hfuv : f u = f v := hfg u v hguv
      have hfw : f v = f w := hfuv.symm.trans hfuw
      simp only [hguv, hfw, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun x => f x = f v)).card =
          (Finset.univ.filter (fun x => f x = f u)).card := by
        congr 1; ext x; simp [hfuv]
      have hcard_w : (Finset.univ.filter (fun x => f x = f w)).card =
          (Finset.univ.filter (fun x => f x = f u)).card := by
        congr 1; ext x; simp [hfuw]
      rw [hcard_w]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hc_pos : (0 : ℝ) < (Finset.univ.filter (fun x => g x = g u)).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, by simp⟩)
    have hcard_symm : (Finset.univ.filter (fun v => g u = g v)).card =
        (Finset.univ.filter (fun x => g x = g u)).card := by
      congr 1; ext x; simp [eq_comm]
    rw [hcard_symm]
    field_simp [hc_pos.ne']
  · simp only [hfuw, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hguv : g u = g v
    · have hfuv : f u = f v := hfg u v hguv
      have hne : f v ≠ f w := fun h => hfuw (hfuv.trans h)
      simp [hne]
    · simp [hguv]

def bfBlock (m k : ℕ) (u : Fin (2 ^ m)) : ℕ :=
  if k < 2 ^ m - 1 then
    let l := bfLevel k
    let r := bfRem k
    if u.val < r * 2 ^ (m - l) then u.val / 2 ^ (m - l - 1)
    else r + u.val / 2 ^ (m - l)
  else u.val

noncomputable def E (m k : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  condExpMat (bfBlock m k)

private lemma bfBlock_coarsens_step (m k : ℕ) (u v : Fin (2 ^ m)) :
    bfBlock m (k + 1) u = bfBlock m (k + 1) v → bfBlock m k u = bfBlock m k v := by
  intro heq
  by_cases hk : k + 1 < 2 ^ m - 1
  · have hk0 : k < 2 ^ m - 1 := by omega
    let l := bfLevel k
    let r := bfRem k
    have hl_lt_m : l + 1 ≤ m := by
      by_contra hcon
      have hm_le : m ≤ l := by omega
      have h2m : 2 ^ m ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hm_le
      have h2l : 2 ^ l ≤ k + 1 := bfLevel_pow_le k
      omega
    have hpow_split : 2 ^ (m - l) = 2 ^ (m - l - 1) * 2 := by
      have hm_eq : m - l = (m - l - 1) + 1 := by omega
      nth_rw 1 [hm_eq]
      rw [pow_succ]
    have hpow_pos : 0 < 2 ^ (m - l - 1) := Nat.pow_pos (by norm_num)
    let qu := u.val / 2 ^ (m - l - 1)
    let qv := v.val / 2 ^ (m - l - 1)
    have hqu_div : u.val / 2 ^ (m - l) = qu / 2 := by
      rw [hpow_split, ← Nat.div_div_eq_div_mul]
    have hqv_div : v.val / 2 ^ (m - l) = qv / 2 := by
      rw [hpow_split, ← Nat.div_div_eq_div_mul]
    have hu_lt_iff : ∀ t : ℕ, u.val < t * 2 ^ (m - l) ↔ qu < 2 * t := by
      intro t
      rw [hpow_split, show t * (2 ^ (m - l - 1) * 2) = (2 * t) * 2 ^ (m - l - 1) by ring]
      exact ⟨fun h => Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h),
             fun h => (Nat.div_lt_iff_lt_mul hpow_pos).mp h⟩
    have hv_lt_iff : ∀ t : ℕ, v.val < t * 2 ^ (m - l) ↔ qv < 2 * t := by
      intro t
      rw [hpow_split, show t * (2 ^ (m - l - 1) * 2) = (2 * t) * 2 ^ (m - l - 1) by ring]
      exact ⟨fun h => Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h),
             fun h => (Nat.div_lt_iff_lt_mul hpow_pos).mp h⟩
    by_cases hwrap : r + 1 < 2 ^ l
    · have hlog : bfLevel (k + 1) = l := by
        unfold bfLevel
        have h1 : l ≤ Nat.log 2 (k + 1 + 1) := by
          refine Nat.le_log_of_pow_le (by norm_num) ?_
          have hle := bfLevel_pow_le k
          dsimp only [l]
          omega
        have h2 : Nat.log 2 (k + 1 + 1) < l + 1 := by
          refine Nat.log_lt_of_lt_pow (by omega) ?_
          have hsp := bf_split_eq k
          dsimp only [l, r] at hwrap ⊢
          rw [pow_succ']
          omega
        omega
      have hrem : bfRem (k + 1) = r + 1 := by
        unfold bfRem
        rw [hlog]
        have hsp := bf_split_eq k
        dsimp only [l, r]
        omega
      unfold bfBlock at heq ⊢
      simp only [hk, hk0, ↓reduceIte, hlog, hrem] at heq ⊢
      change (if u.val < r * 2 ^ (m - l) then qu else r + u.val / 2 ^ (m - l)) =
             (if v.val < r * 2 ^ (m - l) then qv else r + v.val / 2 ^ (m - l))
      change (if u.val < (r + 1) * 2 ^ (m - l) then qu else (r + 1) + u.val / 2 ^ (m - l)) =
             (if v.val < (r + 1) * 2 ^ (m - l) then qv else (r + 1) + v.val / 2 ^ (m - l)) at heq
      simp only [hu_lt_iff, hv_lt_iff, hqu_div, hqv_div] at heq ⊢
      split_ifs at heq ⊢ <;> omega
    · have hr_lt' : r < 2 ^ l := bfRem_lt k
      have hr_eq : r + 1 = 2 ^ l := by omega
      have hsplit_k : k + 1 + 1 = 2 ^ (l + 1) := by
        have hsp := bf_split_eq k
        dsimp only [l, r] at hr_eq ⊢
        rw [pow_succ']
        omega
      have hlog : bfLevel (k + 1) = l + 1 := by
        unfold bfLevel
        rw [hsplit_k, Nat.log_pow (by norm_num)]
      have hrem : bfRem (k + 1) = 0 := by
        unfold bfRem
        rw [hlog, hsplit_k, Nat.sub_self]
      unfold bfBlock at heq ⊢
      simp only [hk, hk0, ↓reduceIte, hlog, hrem, zero_mul, Nat.not_lt_zero, zero_add] at heq ⊢
      have hm_eq : m - (l + 1) = m - l - 1 := by omega
      rw [hm_eq] at heq
      change qu = qv at heq
      change (if u.val < r * 2 ^ (m - l) then qu else r + u.val / 2 ^ (m - l)) =
             (if v.val < r * 2 ^ (m - l) then qv else r + v.val / 2 ^ (m - l))
      simp only [hu_lt_iff, hv_lt_iff, hqu_div, hqv_div]
      split_ifs <;> omega
  · unfold bfBlock at heq
    simp only [hk, ↓reduceIte] at heq
    have huv : u = v := Fin.ext heq
    rw [huv]

private lemma bfBlock_coarsens {m k l : ℕ} (hkl : k ≤ l) :
    ∀ u v : Fin (2 ^ m), bfBlock m l u = bfBlock m l v → bfBlock m k u = bfBlock m k v := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact fun _ _ h => h
  | succ l ih =>
    by_cases hkl' : k ≤ l
    · intro u v h
      exact ih hkl' u v (bfBlock_coarsens_step m l u v h)
    · have : k = l + 1 := by omega
      subst this
      exact fun _ _ h => h

theorem E_mul_E (m k l : ℕ) : E m k * E m l = E m (min k l) := by
  unfold E
  rcases le_total k l with hkl | hlk
  · rw [min_eq_left hkl]
    exact condExpMat_mul_of_coarsening (bfBlock_coarsens hkl)
  · rw [min_eq_right hlk]
    exact condExpMat_mul_coarsening_right (bfBlock_coarsens hlk)

noncomputable def PiMat (m j : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  if j = 0 then E m 0 else E m j - E m (j - 1)

theorem PiMat_mul_PiMat (m i j : ℕ) :
    PiMat m i * PiMat m j = if i = j then PiMat m i else 0 := by
  unfold PiMat
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj
    simp [E_mul_E]
  · subst hi
    have hne : (0 : ℕ) ≠ j := Ne.symm hj
    simp only [↓reduceIte, hj, hne, mul_sub, E_mul_E, Nat.zero_min, sub_self]
  · subst hj
    have hne : i ≠ 0 := hi
    simp only [hi, ↓reduceIte, sub_mul, E_mul_E, Nat.min_zero, sub_self]
  · simp only [hi, hj, ↓reduceIte]
    rw [sub_mul, mul_sub, mul_sub, E_mul_E, E_mul_E, E_mul_E, E_mul_E]
    by_cases hij : i = j
    · subst hij
      have hmin1 : min i (i - 1) = i - 1 := min_eq_right (Nat.sub_le i 1)
      have hmin2 : min (i - 1) i = i - 1 := min_eq_left (Nat.sub_le i 1)
      simp
    · simp only [hij, ↓reduceIte]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : i ≤ j - 1 := by omega
        have h1 : min i j = i := min_eq_left hlt.le
        have h2 : min i (j - 1) = i := min_eq_left hle
        have h3 : min (i - 1) j = i - 1 := min_eq_left ((Nat.sub_le i 1).trans hlt.le)
        have h4 : min (i - 1) (j - 1) = i - 1 := min_eq_left ((Nat.sub_le i 1).trans hle)
        rw [h1, h2, h3, h4]
        abel
      · have hle : j ≤ i - 1 := by omega
        have h1 : min i j = j := min_eq_right hgt.le
        have h2 : min i (j - 1) = j - 1 := min_eq_right ((Nat.sub_le j 1).trans hgt.le)
        have h3 : min (i - 1) j = j := min_eq_right hle
        have h4 : min (i - 1) (j - 1) = j - 1 := min_eq_right ((Nat.sub_le j 1).trans hle)
        rw [h1, h2, h3, h4]
        abel

private lemma E_last_eq_one (m : ℕ) : E m (2 ^ m - 1) = 1 := by
  unfold E condExpMat bfBlock
  ext u v
  have hnot : ¬ (2 ^ m - 1 < 2 ^ m - 1) := lt_irrefl _
  simp only [Matrix.of_apply, hnot, ↓reduceIte, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp only
    have hfilt : Finset.univ.filter (fun w : Fin (2 ^ m) => w.val = u.val) = {u} := by
      ext w
      simp [Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
    norm_num
  · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    simp [hne, huv]

theorem sum_PiMat (m : ℕ) :
    ∑ j ∈ Finset.range (2 ^ m), PiMat m j = 1 := by
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), PiMat m j = E m N := by
    intro N
    induction N with
    | zero => simp [PiMat]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      unfold PiMat
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      abel
  have hsum_eq : ∑ j ∈ Finset.range (2 ^ m), PiMat m j =
      ∑ j ∈ Finset.range ((2 ^ m - 1) + 1), PiMat m j := by
    rw [Nat.sub_add_cancel hpos]
  rw [hsum_eq, hsum (2 ^ m - 1), E_last_eq_one]

private lemma condExpMat_trace_eq_card_image {n : ℕ} (f : Fin n → ℕ) :
    (condExpMat f).trace = ((Finset.univ.image f).card : ℝ) := by
  unfold Matrix.trace Matrix.diag condExpMat
  simp only [Matrix.of_apply, ↓reduceIte]
  have hfiber : ∀ c ∈ Finset.univ.image f,
      ∑ u ∈ Finset.univ.filter (fun w => f w = c),
        ((Finset.univ.filter (fun w => f w = f u)).card : ℝ)⁻¹ = 1 := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨u₀, _, hu₀⟩
    have hcongr : ∑ u ∈ Finset.univ.filter (fun w => f w = c),
        ((Finset.univ.filter (fun w => f w = f u)).card : ℝ)⁻¹ =
        ∑ _u ∈ Finset.univ.filter (fun w => f w = c),
          ((Finset.univ.filter (fun w => f w = c)).card : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hfu : f u = c := (Finset.mem_filter.mp hu).2
      simp [hfu]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hc_pos : (0 : ℝ) < (Finset.univ.filter (fun w => f w = c)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩⟩
    exact mul_inv_cancel₀ hc_pos.ne'
  have hsum_eq := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := f)
    (t := Finset.univ.image f) (fun u _ => Finset.mem_image_of_mem f (Finset.mem_univ u))
    (fun u => ((Finset.univ.filter (fun w => f w = f u)).card : ℝ)⁻¹)
  rw [← hsum_eq, Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma bfBlock_image_card (m k : ℕ) (hk : k < 2 ^ m) :
    (Finset.univ.image (bfBlock m k)).card = k + 1 := by
  by_cases hlast : k = 2 ^ m - 1
  · subst hlast
    have hfun : bfBlock m (2 ^ m - 1) = fun u : Fin (2 ^ m) => u.val := by
      ext u
      unfold bfBlock
      simp
    rw [hfun, Finset.card_image_of_injective Finset.univ Fin.val_injective, Finset.card_fin]
    omega
  · have hk1 : k < 2 ^ m - 1 := by omega
    let l := bfLevel k
    let r := bfRem k
    have hl_lt_m : l + 1 ≤ m := by
      by_contra hcon
      have hm_le : m ≤ l := by omega
      have h2m : 2 ^ m ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hm_le
      have h2l : 2 ^ l ≤ k + 1 := bfLevel_pow_le k
      omega
    have hpow_split : 2 ^ (m - l) = 2 ^ (m - l - 1) * 2 := by
      have hm_eq : m - l = (m - l - 1) + 1 := by omega
      nth_rw 1 [hm_eq]
      rw [pow_succ]
    have hpow_pos : 0 < 2 ^ (m - l - 1) := Nat.pow_pos (by norm_num)
    have hpow0_pos : 0 < 2 ^ (m - l) := Nat.pow_pos (by norm_num)
    have himg : Finset.univ.image (bfBlock m k) = Finset.range (k + 1) := by
      ext c
      rw [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨u, _, rfl⟩
        unfold bfBlock
        simp only [hk1, ↓reduceIte]
        split_ifs with hu
        · rw [hpow_split, show r * (2 ^ (m - l - 1) * 2) = 2 ^ (m - l - 1) * (2 * r) by ring] at hu
          have hdiv : u.val / 2 ^ (m - l - 1) < 2 * r := Nat.div_lt_of_lt_mul hu
          have h2r := two_mul_bfRem_le k
          dsimp only [l, r] at hdiv
          omega
        · have hdiv : u.val / 2 ^ (m - l) < 2 ^ l := by
            refine Nat.div_lt_of_lt_mul ?_
            calc
              u.val < 2 ^ m := u.isLt
              _ = 2 ^ (m - l) * 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hsplit : 2 ^ l + r = k + 1 := bf_split_eq k
          dsimp only [l, r] at hdiv hsplit
          omega
      · intro hc
        by_cases hc2r : c < 2 * r
        · let val := c * 2 ^ (m - l - 1)
          have hval_lt_r : val < r * 2 ^ (m - l) := by
            rw [hpow_split]
            calc
              c * 2 ^ (m - l - 1) < (2 * r) * 2 ^ (m - l - 1) :=
                Nat.mul_lt_mul_of_pos_right hc2r hpow_pos
              _ = r * (2 ^ (m - l - 1) * 2) := by ring
          have hval_lt_m : val < 2 ^ m := by
            calc
              val < r * 2 ^ (m - l) := hval_lt_r
              _ ≤ 2 ^ l * 2 ^ (m - l) := Nat.mul_le_mul_right _ (bfRem_lt k).le
              _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          refine ⟨⟨val, hval_lt_m⟩, Finset.mem_univ _, ?_⟩
          unfold bfBlock
          dsimp only [l, r, val] at hval_lt_r ⊢
          simp only [hk1, ↓reduceIte, hval_lt_r]
          exact Nat.mul_div_cancel _ hpow_pos
        · have hc_ge : 2 * r ≤ c := by omega
          have hsplit : 2 ^ l + r = k + 1 := bf_split_eq k
          let q := c - r
          have hq_ge : r ≤ q := by omega
          have hq_lt : q < 2 ^ l := by omega
          let val := q * 2 ^ (m - l)
          have hval_ge : ¬ (val < r * 2 ^ (m - l)) := by
            rw [not_lt]
            exact Nat.mul_le_mul_right _ hq_ge
          have hval_lt_m : val < 2 ^ m := by
            calc
              q * 2 ^ (m - l) < 2 ^ l * 2 ^ (m - l) :=
                Nat.mul_lt_mul_of_pos_right hq_lt hpow0_pos
              _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          refine ⟨⟨val, hval_lt_m⟩, Finset.mem_univ _, ?_⟩
          unfold bfBlock
          dsimp only [l, r, q, val] at hval_ge ⊢
          simp only [hk1, ↓reduceIte, hval_ge]
          rw [Nat.mul_div_cancel _ hpow0_pos]
          omega
    rw [himg, Finset.card_range]

theorem PiMat_trace (m j : ℕ) (hj : j < 2 ^ m) :
    (PiMat m j).trace = 1 := by
  unfold PiMat
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, E, condExpMat_trace_eq_card_image]
    rw [bfBlock_image_card m 0 (Nat.pow_pos (by norm_num))]
    norm_num
  · simp only [hj0, ↓reduceIte, Matrix.trace_sub, E, condExpMat_trace_eq_card_image]
    rw [bfBlock_image_card m j hj, bfBlock_image_card m (j - 1) (by omega)]
    have : 1 ≤ j := Nat.pos_of_ne_zero hj0
    push_cast [this]
    ring

noncomputable def Q_N (m : ℕ) (s : ℕ → ℝ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  - ∑ j : Fin (2 ^ m), s j.val • PiMat m j.val

noncomputable def P_N (m : ℕ) (s : ℕ → ℝ) (t : ℝ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  ∑ j : Fin (2 ^ m), Real.exp (-s j.val * t) • PiMat m j.val

private lemma condExpMat_transpose {n : ℕ} (f : Fin n → ℕ) :
    (condExpMat f)ᵀ = condExpMat f := by
  ext u v
  unfold condExpMat
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases huv : f u = f v
  · have hvu : f v = f u := huv.symm
    rw [ite_eq_left huv, ite_eq_left hvu]
    congr 3; ext w; simp only [huv]
  · have hvu : f v ≠ f u := fun h => huv h.symm
    rw [ite_eq_right huv, ite_eq_right hvu]

private lemma E_transpose (m k : ℕ) : (E m k)ᵀ = E m k :=
  condExpMat_transpose (bfBlock m k)

private lemma PiMat_transpose (m j : ℕ) : (PiMat m j)ᵀ = PiMat m j := by
  unfold PiMat
  split_ifs
  · exact E_transpose m 0
  · rw [Matrix.transpose_sub, E_transpose, E_transpose]

theorem Q_N_transpose (m : ℕ) (s : ℕ → ℝ) : (Q_N m s)ᵀ = Q_N m s := by
  unfold Q_N
  rw [Matrix.transpose_neg, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, PiMat_transpose]

private lemma condExpMat_row_sum {n : ℕ} (f : Fin n → ℕ) (u : Fin n) :
    ∑ v : Fin n, condExpMat f u v = 1 := by
  unfold condExpMat
  simp only [Matrix.of_apply]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => f u = f v)
    (fun v => if f u = f v then ((Finset.univ.filter (fun w => f w = f u)).card : ℝ)⁻¹ else 0)
  rw [← hpart]
  have hzero : ∑ v ∈ Finset.univ.filter (fun v => ¬ (f u = f v)),
      (if f u = f v then ((Finset.univ.filter (fun w => f w = f u)).card : ℝ)⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
  rw [hzero, add_zero]
  have hcongr : ∑ v ∈ Finset.univ.filter (fun v => f u = f v),
      (if f u = f v then ((Finset.univ.filter (fun w => f w = f u)).card : ℝ)⁻¹ else 0) =
      ∑ _v ∈ Finset.univ.filter (fun v => f u = f v),
        ((Finset.univ.filter (fun w => f w = f u)).card : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_filter.mp hv).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hsymm : (Finset.univ.filter (fun v => f u = f v)).card =
      (Finset.univ.filter (fun w => f w = f u)).card := by
    congr 1; ext w; simp [eq_comm]
  have hc_pos : (0 : ℝ) < (Finset.univ.filter (fun w => f w = f u)).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, by simp⟩)
  rw [hsymm, mul_inv_cancel₀ hc_pos.ne']

private lemma E_row_sum (m k : ℕ) (u : Fin (2 ^ m)) :
    ∑ v : Fin (2 ^ m), E m k u v = 1 :=
  condExpMat_row_sum (bfBlock m k) u

private lemma PiMat_row_sum (m j : ℕ) (hj : 1 ≤ j) (u : Fin (2 ^ m)) :
    ∑ v : Fin (2 ^ m), PiMat m j u v = 0 := by
  unfold PiMat
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ↓reduceIte, Matrix.sub_apply, Finset.sum_sub_distrib, E_row_sum, sub_self]

theorem Q_N_row_sum (m : ℕ) (s : ℕ → ℝ) (hs0 : s 0 = 0) (u : Fin (2 ^ m)) :
    ∑ v : Fin (2 ^ m), Q_N m s u v = 0 := by
  unfold Q_N
  simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  have hzero : ∀ j : Fin (2 ^ m), ∑ v : Fin (2 ^ m), s j.val * PiMat m j.val u v = 0 := by
    intro j
    rw [← Finset.mul_sum]
    by_cases hj0 : j.val = 0
    · rw [hj0, hs0, zero_mul]
    · rw [PiMat_row_sum m j.val (Nat.pos_of_ne_zero hj0) u, mul_zero]
  simp [hzero]

private lemma E_zero_apply (m : ℕ) (hm : 1 ≤ m) (u v : Fin (2 ^ m)) :
    E m 0 u v = ((2 : ℝ) ^ m)⁻¹ := by
  have hpow2 : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h0_lt : 0 < 2 ^ m - 1 := by omega
  have hblock0 : ∀ w : Fin (2 ^ m), bfBlock m 0 w = 0 := by
    intro w
    unfold bfBlock
    have hl : bfLevel 0 = 0 := by simp [bfLevel]
    have hr : bfRem 0 = 0 := by simp [bfRem, hl]
    simp only [h0_lt, ↓reduceIte, hl, hr, zero_mul, Nat.not_lt_zero, zero_add]
    exact Nat.div_eq_of_lt (by simp)
  unfold E condExpMat
  simp only [Matrix.of_apply, hblock0, ↓reduceIte, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem Q_N_offdiag_pos (m : ℕ) (hm : 1 ≤ m) (s : ℕ → ℝ) (hs0 : s 0 = 0) (hs_mono : Monotone s)
    {u v : Fin (2 ^ m)} (huv : u ≠ v) :
    s 1 / (2 : ℝ) ^ m ≤ Q_N m s u v := by
  have hsum_range : ∑ j : Fin (2 ^ m), s j.val • PiMat m j.val =
      ∑ j ∈ Finset.range (2 ^ m), s j • PiMat m j :=
    Fin.sum_univ_eq_sum_range (fun j => s j • PiMat m j) (2 ^ m)
  have hQ : Q_N m s = -(∑ j ∈ Finset.range (2 ^ m), s j • PiMat m j) := by
    unfold Q_N
    rw [hsum_range]
  rw [hQ]
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  have hsbp : ∀ N : ℕ,
      ∑ j ∈ Finset.range (N + 1), s j • PiMat m j =
        s N • E m N - ∑ j ∈ Finset.range N, (s (j + 1) - s j) • E m j := by
    intro N
    induction N with
    | zero => simp [PiMat]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      unfold PiMat
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [smul_sub, sub_smul]
      abel
  have hsum_all : ∑ j ∈ Finset.range (2 ^ m), s j • PiMat m j =
      s (2 ^ m - 1) • E m (2 ^ m - 1) -
        ∑ j ∈ Finset.range (2 ^ m - 1), (s (j + 1) - s j) • E m j := by
    have h := hsbp (2 ^ m - 1)
    rwa [Nat.sub_add_cancel hpos] at h
  rw [hsum_all, E_last_eq_one]
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne huv, mul_zero, zero_sub, neg_neg, Matrix.sum_apply]
  have hpow2 : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h0_mem : 0 ∈ Finset.range (2 ^ m - 1) := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum (f := fun j => (s (j + 1) - s j) * E m j u v)
    (fun j _ => mul_nonneg (sub_nonneg.mpr (hs_mono (Nat.le_succ j)))
      (condExpMat_nonneg (bfBlock m j) u v)) h0_mem
  rw [zero_add, hs0, sub_zero, E_zero_apply m hm u v, ← div_eq_mul_inv] at hsingle
  exact hsingle

theorem Q_N_mul_PiMat (m : ℕ) (s : ℕ → ℝ) (j : Fin (2 ^ m)) :
    Q_N m s * PiMat m j.val = (-s j.val) • PiMat m j.val := by
  unfold Q_N
  rw [neg_mul, Finset.sum_mul]
  have hterm : ∀ i : Fin (2 ^ m), (s i.val • PiMat m i.val) * PiMat m j.val =
      if i = j then s j.val • PiMat m j.val else 0 := by
    intro i
    rw [Matrix.smul_mul, PiMat_mul_PiMat]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]
  simp_rw [hterm]
  simp [neg_smul]

theorem P_N_add (m : ℕ) (s : ℕ → ℝ) (t₁ t₂ : ℝ) :
    P_N m s (t₁ + t₂) = P_N m s t₁ * P_N m s t₂ := by
  unfold P_N
  rw [Finset.sum_mul]
  have hterm : ∀ i : Fin (2 ^ m),
      (Real.exp (-s i.val * t₁) • PiMat m i.val) *
        (∑ j : Fin (2 ^ m), Real.exp (-s j.val * t₂) • PiMat m j.val) =
      Real.exp (-s i.val * (t₁ + t₂)) • PiMat m i.val := by
    intro i
    rw [Finset.mul_sum]
    have hinner : ∀ j : Fin (2 ^ m),
        (Real.exp (-s i.val * t₁) • PiMat m i.val) *
          (Real.exp (-s j.val * t₂) • PiMat m j.val) =
        if j = i then Real.exp (-s i.val * (t₁ + t₂)) • PiMat m i.val else 0 := by
      intro j
      rw [Matrix.smul_mul, Matrix.mul_smul, PiMat_mul_PiMat]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, smul_smul, ← Real.exp_add]
        congr 2
        ring
      · have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [hji, hne]
    simp_rw [hinner]
    simp
  simp_rw [hterm]

theorem hasDerivAt_P_N (m : ℕ) (s : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (P_N m s) (Q_N m s * P_N m s t) t := by
  have hderiv : HasDerivAt
      (fun τ : ℝ => ∑ j : Fin (2 ^ m), Real.exp (-s j.val * τ) • PiMat m j.val)
      (∑ j : Fin (2 ^ m), (-s j.val * Real.exp (-s j.val * t)) • PiMat m j.val) t := by
    refine HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (2 ^ m))))
      (A := fun (j : Fin (2 ^ m)) (τ : ℝ) => Real.exp (-s j.val * τ) • PiMat m j.val)
      fun j _ => ?_
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-s j.val * τ))
        (Real.exp (-s j.val * t) * (-s j.val)) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -s j.val * τ) (-s j.val) t := by
        simpa using (hasDerivAt_id t).const_mul (-s j.val)
      exact hlin.exp
    convert hexp.smul_const (PiMat m j.val) using 2
    ring
  have hmul : Q_N m s * P_N m s t =
      ∑ j : Fin (2 ^ m), (-s j.val * Real.exp (-s j.val * t)) • PiMat m j.val := by
    unfold P_N
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Q_N_mul_PiMat, smul_smul]
    ring_nf
  rw [hmul]
  exact hderiv

noncomputable def Z_renorm (lam : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 N, lam i

noncomputable def s_renorm (lam : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if i = 0 then 0 else -Real.log (lam i / Z_renorm lam N)

private lemma P_N_trace (m : ℕ) (s : ℕ → ℝ) (t : ℝ) :
    (P_N m s t).trace = ∑ k ∈ Finset.range (2 ^ m), Real.exp (-s k * t) := by
  unfold P_N
  have htr_sum : (∑ j : Fin (2 ^ m), Real.exp (-s j.val * t) • PiMat m j.val).trace =
      ∑ j : Fin (2 ^ m), (Real.exp (-s j.val * t) • PiMat m j.val).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [htr_sum, Fin.sum_univ_eq_sum_range (fun k => (Real.exp (-s k * t) • PiMat m k).trace) (2 ^ m)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.trace_smul, smul_eq_mul, PiMat_trace m k (Finset.mem_range.mp hk), mul_one]

private lemma Z_renorm_eq_sum_range (lam : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Z_renorm lam N = ∑ j ∈ Finset.range (N - 1), lam (j + 1) := by
  unfold Z_renorm
  have h1 : N = 1 + (N - 1) := (Nat.add_sub_of_le hN).symm
  nth_rw 1 [h1]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm 1 j]

private lemma Z_renorm_lt_one (lam : ℕ → ℝ) (hlam0 : lam 0 = 1)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : Summable lam) (hlam_tot : ∑' i, lam i = 2)
    (N : ℕ) : Z_renorm lam N < 1 := by
  by_cases hN : N ≤ 1
  · have hzero : Z_renorm lam N = 0 := by
      unfold Z_renorm
      rw [Finset.Ico_eq_empty_of_le hN, Finset.sum_empty]
    linarith
  · have hN1 : 1 ≤ N := by omega
    rw [Z_renorm_eq_sum_range lam hN1]
    have hsum_shift : Summable (fun j : ℕ => lam (j + 1)) :=
      (summable_nat_add_iff 1).mpr hlam_sum
    have htsum_shift : ∑' j : ℕ, lam (j + 1) = 1 := by
      have h0 := hlam_sum.tsum_eq_zero_add
      rw [hlam_tot, hlam0] at h0
      linarith
    have hle : ∑ j ∈ Finset.range (N - 1), lam (j + 1) + lam N ≤ ∑' j : ℕ, lam (j + 1) := by
      have heq : ∑ j ∈ Finset.range (N - 1), lam (j + 1) + lam N =
          ∑ j ∈ Finset.range N, lam (j + 1) := by
        conv_rhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
        rw [Nat.sub_add_cancel hN1]
      rw [heq]
      exact hsum_shift.sum_le_tsum (Finset.range N) (fun j _ => (hlam_pos (j + 1)).le)
    linarith [hlam_pos N]

private lemma tendsto_Z_renorm (lam : ℕ → ℝ) (hlam0 : lam 0 = 1)
    (hlam_sum : Summable lam) (hlam_tot : ∑' i, lam i = 2) :
    Tendsto (Z_renorm lam) atTop (𝓝 1) := by
  have hsum_shift : Summable (fun j : ℕ => lam (j + 1)) :=
    (summable_nat_add_iff 1).mpr hlam_sum
  have htsum_shift : ∑' j : ℕ, lam (j + 1) = 1 := by
    have h0 := hlam_sum.tsum_eq_zero_add
    rw [hlam_tot, hlam0] at h0
    linarith
  have htend : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N - 1), lam (j + 1)) atTop (𝓝 1) := by
    rw [← htsum_shift]
    exact hsum_shift.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (Z_renorm_eq_sum_range lam hN).symm

theorem finite_chain_aldous_divergence (lam : ℕ → ℝ) (hlam0 : lam 0 = 1)
    (hlam_pos : ∀ i, 0 < lam i) (hlam1 : lam 1 < 1) (_hlam_anti : Antitone lam)
    (hlam_sum : ∀ t : ℝ, 0 < t → Summable (fun i => (lam i) ^ t))
    (hlam_tot : ∑' i, lam i = 2)
    (hlam_div : ¬ Summable (fun i : ℕ => 1 / (1 + 2 * (-Real.log (lam (i + 1)))))) :
    Tendsto (fun m : ℕ =>
      2 * ∑ i ∈ Finset.Ico 1 (2 ^ m), 1 / (1 + 2 * s_renorm lam (2 ^ m) i)) atTop atTop := by
  have hsum1 : Summable lam := by simpa using hlam_sum 1 zero_lt_one
  have hZ_lim := tendsto_Z_renorm lam hlam0 hsum1 hlam_tot
  have hev_Z : ∀ᶠ N : ℕ in atTop, lam 1 < Z_renorm lam N :=
    hZ_lim.eventually (Ioi_mem_nhds hlam1)
  have hpow : Tendsto (fun m : ℕ => 2 ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev_m : ∀ᶠ m : ℕ in atTop, 2 ≤ 2 ^ m ∧ lam 1 < Z_renorm lam (2 ^ m) :=
    (hpow.eventually (eventually_ge_atTop 2)).and (hpow.eventually hev_Z)
  have hdiv_tend : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range N, 1 / (1 + 2 * (-Real.log (lam (j + 1))))) atTop atTop := by
    refine (not_summable_iff_tendsto_nat_atTop_of_nonneg ?_).mp hlam_div
    intro j
    have hle1 : lam (j + 1) ≤ 1 := by
      have := _hlam_anti (Nat.zero_le (j + 1))
      linarith [hlam0]
    have hlog_nonpos : Real.log (lam (j + 1)) ≤ 0 := Real.log_nonpos (hlam_pos _).le hle1
    have hneg_nonneg : 0 ≤ -Real.log (lam (j + 1)) := neg_nonneg.mpr hlog_nonpos
    positivity
  have hpow_sub : Tendsto (fun m : ℕ => 2 ^ m - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hpow
  have hlower_tend : Tendsto (fun m : ℕ =>
      2 * ∑ j ∈ Finset.range (2 ^ m - 1), 1 / (1 + 2 * (-Real.log (lam (j + 1))))) atTop atTop :=
    (hdiv_tend.comp hpow_sub).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlower_tend
  filter_upwards [hev_m] with m ⟨hm2, hmZ⟩
  have hZ_lt : Z_renorm lam (2 ^ m) < 1 := Z_renorm_lt_one lam hlam0 hlam_pos hsum1 hlam_tot (2 ^ m)
  have hZ_pos : 0 < Z_renorm lam (2 ^ m) := (hlam_pos 1).trans hmZ
  have hm1 : 1 ≤ 2 ^ m := by omega
  have hsum_eq : ∑ i ∈ Finset.Ico 1 (2 ^ m), 1 / (1 + 2 * (-Real.log (lam i))) =
      ∑ j ∈ Finset.range (2 ^ m - 1), 1 / (1 + 2 * (-Real.log (lam (j + 1)))) := by
    have h1 : 2 ^ m = 1 + (2 ^ m - 1) := (Nat.add_sub_of_le hm1).symm
    nth_rw 1 [h1]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm 1 j]
  rw [← hsum_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by norm_num)
  rw [Finset.mem_Ico] at hi
  have hi0 : i ≠ 0 := by omega
  have hs_pos : 0 < s_renorm lam (2 ^ m) i := by
    unfold s_renorm
    rw [ite_eq_right hi0, neg_pos]
    refine Real.log_neg (div_pos (hlam_pos i) hZ_pos) ?_
    rw [div_lt_one hZ_pos]
    exact (_hlam_anti hi.1).trans_lt hmZ
  have hs_le : s_renorm lam (2 ^ m) i ≤ -Real.log (lam i) := by
    unfold s_renorm
    rw [ite_eq_right hi0, Real.log_div (hlam_pos i).ne' hZ_pos.ne']
    have hlogZ : Real.log (Z_renorm lam (2 ^ m)) ≤ 0 := Real.log_nonpos hZ_pos.le hZ_lt.le
    linarith
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem theorem_3_6_finite_chain (lam : ℕ → ℝ) (hlam0 : lam 0 = 1)
    (hlam_pos : ∀ i, 0 < lam i) (hlam1 : lam 1 < 1) (hlam_anti : Antitone lam)
    (hlam_sum : ∀ t : ℝ, 0 < t → Summable (fun i => (lam i) ^ t))
    (hlam_tot : ∑' i, lam i = 2)
    (hlam_div : ¬ Summable (fun i : ℕ => 1 / (1 + 2 * (-Real.log (lam (i + 1)))))) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      (∀ m : ℕ, N₀ ≤ 2 ^ m →
        (lam 1 < Z_renorm lam (2 ^ m) ∧ Z_renorm lam (2 ^ m) < 1 ∧ 0 < s_renorm lam (2 ^ m) 1) ∧
        (Q_N m (s_renorm lam (2 ^ m)))ᵀ = Q_N m (s_renorm lam (2 ^ m)) ∧
        (∀ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m), Q_N m (s_renorm lam (2 ^ m)) u v = 0) ∧
        (∀ u v : Fin (2 ^ m), u ≠ v → 0 < Q_N m (s_renorm lam (2 ^ m)) u v) ∧
        (∀ t₁ t₂ : ℝ, P_N m (s_renorm lam (2 ^ m)) (t₁ + t₂) =
          P_N m (s_renorm lam (2 ^ m)) t₁ * P_N m (s_renorm lam (2 ^ m)) t₂) ∧
        (∀ t : ℝ, HasDerivAt (P_N m (s_renorm lam (2 ^ m)))
          (Q_N m (s_renorm lam (2 ^ m)) * P_N m (s_renorm lam (2 ^ m)) t) t) ∧
        (P_N m (s_renorm lam (2 ^ m)) 1).trace = 2 ∧
        (∀ t : ℝ, 0 < t → (P_N m (s_renorm lam (2 ^ m)) t).trace ≤
          1 + (Z_renorm lam N₀) ^ (-t) * ((∑' i : ℕ, (lam i) ^ t) - 1))) ∧
      Tendsto (fun m : ℕ =>
        2 * ∑ i ∈ Finset.Ico 1 (2 ^ m), 1 / (1 + 2 * s_renorm lam (2 ^ m) i)) atTop atTop := by
  have hsum1 : Summable lam := by simpa using hlam_sum 1 zero_lt_one
  have hZ_lim := tendsto_Z_renorm lam hlam0 hsum1 hlam_tot
  have hev_Z : ∀ᶠ N : ℕ in atTop, lam 1 < Z_renorm lam N :=
    hZ_lim.eventually (Ioi_mem_nhds hlam1)
  rw [eventually_atTop] at hev_Z
  rcases hev_Z with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 2, le_max_right N₁ 2, ?_,
    finite_chain_aldous_divergence lam hlam0 hlam_pos hlam1 hlam_anti hlam_sum hlam_tot hlam_div⟩
  intro m hm
  have hm_N1 : N₁ ≤ 2 ^ m := (le_max_left N₁ 2).trans hm
  have hm_2 : 2 ≤ 2 ^ m := (le_max_right N₁ 2).trans hm
  have hm_pos : 1 ≤ m := by
    by_contra hcon
    have : m = 0 := by omega
    subst this
    norm_num at hm_2
  have hZ_gt : lam 1 < Z_renorm lam (2 ^ m) := hN₁ (2 ^ m) hm_N1
  have hZ_lt : Z_renorm lam (2 ^ m) < 1 := Z_renorm_lt_one lam hlam0 hlam_pos hsum1 hlam_tot (2 ^ m)
  have hZ_pos : 0 < Z_renorm lam (2 ^ m) := (hlam_pos 1).trans hZ_gt
  have hs0 : s_renorm lam (2 ^ m) 0 = 0 := by simp [s_renorm]
  have hs1_pos : 0 < s_renorm lam (2 ^ m) 1 := by
    unfold s_renorm
    rw [ite_eq_right one_ne_zero, neg_pos]
    refine Real.log_neg (div_pos (hlam_pos 1) hZ_pos) ?_
    rwa [div_lt_one hZ_pos]
  have hs_mono : Monotone (s_renorm lam (2 ^ m)) := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0
      rw [hs0]
      by_cases hj0 : j = 0
      · subst hj0; exact le_rfl
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        unfold s_renorm
        rw [ite_eq_right hj0, neg_nonneg]
        refine Real.log_nonpos (div_pos (hlam_pos j) hZ_pos).le ?_
        rw [div_le_one hZ_pos]
        exact (hlam_anti hj1).trans hZ_gt.le
    · have hj0 : j ≠ 0 := by omega
      unfold s_renorm
      rw [ite_eq_right hi0, ite_eq_right hj0, neg_le_neg_iff]
      refine Real.log_le_log (div_pos (hlam_pos j) hZ_pos) ?_
      exact div_le_div_of_nonneg_right (hlam_anti hij) hZ_pos.le
  refine ⟨⟨hZ_gt, hZ_lt, hs1_pos⟩, Q_N_transpose m _, Q_N_row_sum m _ hs0, ?_, P_N_add m _,
    hasDerivAt_P_N m _, ?_, ?_⟩
  · intro u v huv
    have hlb := Q_N_offdiag_pos m hm_pos (s_renorm lam (2 ^ m)) hs0 hs_mono huv
    have hpos_lb : 0 < s_renorm lam (2 ^ m) 1 / (2 : ℝ) ^ m := by positivity
    exact hpos_lb.trans_le hlb
  · rw [P_N_trace]
    have hsplit : Finset.range (2 ^ m) = insert 0 (Finset.Ico 1 (2 ^ m)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : Real.exp (-s_renorm lam (2 ^ m) 0 * 1) = 1 := by simp [hs0]
    have hsum_Ico : ∑ k ∈ Finset.Ico 1 (2 ^ m), Real.exp (-s_renorm lam (2 ^ m) k * 1) =
        (∑ k ∈ Finset.Ico 1 (2 ^ m), lam k) / Z_renorm lam (2 ^ m) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Ico] at hk; omega
      unfold s_renorm
      rw [ite_eq_right hk0, mul_one, neg_neg, Real.exp_log (div_pos (hlam_pos k) hZ_pos)]
    rw [h0, hsum_Ico]
    change 1 + Z_renorm lam (2 ^ m) / Z_renorm lam (2 ^ m) = 2
    rw [div_self hZ_pos.ne']
    norm_num
  · intro t ht
    rw [P_N_trace]
    have hsplit : Finset.range (2 ^ m) = insert 0 (Finset.Ico 1 (2 ^ m)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : Real.exp (-s_renorm lam (2 ^ m) 0 * t) = 1 := by simp [hs0]
    have hsum_Ico : ∑ k ∈ Finset.Ico 1 (2 ^ m), Real.exp (-s_renorm lam (2 ^ m) k * t) =
        (Z_renorm lam (2 ^ m)) ^ (-t) * ∑ k ∈ Finset.Ico 1 (2 ^ m), (lam k) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Ico] at hk; omega
      unfold s_renorm
      rw [ite_eq_right hk0, neg_neg,
        ← Real.rpow_def_of_pos (div_pos (hlam_pos k) hZ_pos),
        Real.div_rpow (hlam_pos k).le hZ_pos.le,
        Real.rpow_neg hZ_pos.le, div_eq_inv_mul]
    rw [h0, hsum_Ico]
    have hZ0_pos : 0 < Z_renorm lam (max N₁ 2) := (hlam_pos 1).trans (hN₁ _ (le_max_left N₁ 2))
    have hZ0_le : Z_renorm lam (max N₁ 2) ≤ Z_renorm lam (2 ^ m) := by
      unfold Z_renorm
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hm)
        fun i _ _ => (hlam_pos i).le
    have hZ_pow_le : (Z_renorm lam (2 ^ m)) ^ (-t) ≤ (Z_renorm lam (max N₁ 2)) ^ (-t) := by
      rw [Real.rpow_neg hZ_pos.le, Real.rpow_neg hZ0_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hZ0_pos t) (Real.rpow_le_rpow hZ0_pos.le hZ0_le ht.le)
    have hsum_t := hlam_sum t ht
    have hsum_t_shift : Summable (fun i : ℕ => (lam (i + 1)) ^ t) :=
      (summable_nat_add_iff 1).mpr hsum_t
    have htsum_t_shift : ∑' i : ℕ, (lam (i + 1)) ^ t = (∑' i : ℕ, (lam i) ^ t) - 1 := by
      have h0' := hsum_t.tsum_eq_zero_add
      have hlam0_t : (lam 0) ^ t = 1 := by rw [hlam0, Real.one_rpow]
      rw [hlam0_t] at h0'
      linarith
    have hIco_le : ∑ k ∈ Finset.Ico 1 (2 ^ m), (lam k) ^ t ≤ (∑' i : ℕ, (lam i) ^ t) - 1 := by
      have h1 : 2 ^ m = 1 + (2 ^ m - 1) := (Nat.add_sub_of_le (by omega : 1 ≤ 2 ^ m)).symm
      nth_rw 1 [h1]
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hrew : ∑ j ∈ Finset.range (2 ^ m - 1), (lam (1 + j)) ^ t =
          ∑ j ∈ Finset.range (2 ^ m - 1), (lam (j + 1)) ^ t :=
        Finset.sum_congr rfl fun j _ => by rw [add_comm 1 j]
      rw [hrew, ← htsum_t_shift]
      exact hsum_t_shift.sum_le_tsum (Finset.range (2 ^ m - 1))
        fun j _ => (Real.rpow_pos_of_pos (hlam_pos _) t).le
    have hIco_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 (2 ^ m), (lam k) ^ t :=
      Finset.sum_nonneg fun k _ => (Real.rpow_pos_of_pos (hlam_pos k) t).le
    have hZ_pow_nonneg : 0 ≤ (Z_renorm lam (max N₁ 2)) ^ (-t) :=
      (Real.rpow_pos_of_pos hZ0_pos (-t)).le
    have hmul_le := mul_le_mul hZ_pow_le hIco_le hIco_nonneg hZ_pow_nonneg
    linarith

end CompactMC
