/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.ParametricLinear

/-!
# Truncated Dyson Perturbation Series and Propagator Replacement Bounds

Ordered simplex iterated Dyson perturbation integrals in a real Banach algebra and quantitative
remainder bounds for truncated Dyson perturbation expansions and approximate-propagator replacement.

## Main declarations

* `TauCeti.iteratedDysonIntegral`, `TauCeti.iteratedDysonIntegral_def`,
  `TauCeti.iteratedDysonIntegral_zero`, `TauCeti.iteratedDysonIntegral_succ`,
  `TauCeti.iteratedDysonIntegral_one`, `TauCeti.iteratedDysonIntegral_succ_same`.
* `TauCeti.continuousOn_iteratedDysonIntegral`, `TauCeti.norm_iteratedDysonIntegral_le`,
  `TauCeti.norm_iteratedDysonIntegral_sub_le`.
* `TauCeti.norm_truncated_dyson_perturbation_le`, `TauCeti.exists_truncated_dyson_perturbation`,
  `TauCeti.norm_truncated_dyson_replacement_keep_zero_le`,
  `TauCeti.norm_truncated_dyson_replacement_le`,
  `TauCeti.norm_truncated_dyson_replacement_keep_zero_linear_le`.
* `Matrix.iteratedDysonIntegral_one_const_shearFinTwo`,
  `Matrix.iteratedDysonIntegral_one_const_shearFinTwo_ne_zero`,
  `Matrix.norm_iteratedDysonIntegral_one_const_shearFinTwo_le`.
-/

public section

open Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator Nat Topology

namespace TauCeti

/-! ### Ordered Simplex Iterated Dyson Integrals -/

section IteratedDysonDefs

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The $n$-fold **iterated Dyson perturbation integral** $I_n(V, L^1; t, s)$ of $V : \mathbb{R} \to
\mathbb{R} \to A$ and $L^1 : \mathbb{R} \to A$ in a real normed algebra, defined recursively by
$I_0(V, L^1; t, s) = V(t, s)$ and
$I_{n+1}(V, L^1; t, s) = \int_s^t V(t, u) L^1(u) I_n(V, L^1; u, s)\,\mathrm{d}u$. -/
noncomputable def iteratedDysonIntegral (V : ℝ → ℝ → A) (L1 : ℝ → A) : ℕ → ℝ → ℝ → A
  | 0, t, s => V t s
  | n + 1, t, s => ∫ u in s..t, V t u * L1 u * iteratedDysonIntegral V L1 n u s

/-- Recursive definition of `TauCeti.iteratedDysonIntegral` at `0` and `n + 1`. -/
theorem iteratedDysonIntegral_def (V : ℝ → ℝ → A) (L1 : ℝ → A) :
    (∀ t s, iteratedDysonIntegral V L1 0 t s = V t s) ∧ ∀ n t s,
      iteratedDysonIntegral V L1 (n + 1) t s =
        ∫ u in s..t, V t u * L1 u * iteratedDysonIntegral V L1 n u s :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =]
theorem iteratedDysonIntegral_zero (V : ℝ → ℝ → A) (L1 : ℝ → A) (t s : ℝ) :
    iteratedDysonIntegral V L1 0 t s = V t s := by rfl

@[simp, grind =]
theorem iteratedDysonIntegral_succ (V : ℝ → ℝ → A) (L1 : ℝ → A) (n : ℕ) (t s : ℝ) :
    iteratedDysonIntegral V L1 (n + 1) t s =
      ∫ u in s..t, V t u * L1 u * iteratedDysonIntegral V L1 n u s := by rfl

/-- First-order iterated Dyson integral: `∫ u in s..t, V t u * L1 u * V u s`. -/
theorem iteratedDysonIntegral_one (V : ℝ → ℝ → A) (L1 : ℝ → A) (t s : ℝ) :
    iteratedDysonIntegral V L1 1 t s = ∫ u in s..t, V t u * L1 u * V u s := by rfl

/-- Diagonal evaluation `s = t` of a higher-order iterated Dyson integral vanishes. -/
theorem iteratedDysonIntegral_succ_same (V : ℝ → ℝ → A) (L1 : ℝ → A) (n : ℕ) (t : ℝ) :
    iteratedDysonIntegral V L1 (n + 1) t t = 0 := by simp

end IteratedDysonDefs

section Helpers

private theorem norm_mul_three_le {R : Type*} [NormedRing R] {x y z : R} {X Y Z : ℝ}
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (hz : ‖z‖ ≤ Z) : ‖x * y * z‖ ≤ X * Y * Z := by
  have hX : 0 ≤ X := (norm_nonneg x).trans hx
  exact (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans <| mul_le_mul (mul_le_mul hx hy (norm_nonneg _) hX) hz
    (norm_nonneg _) (mul_nonneg hX ((norm_nonneg y).trans hy))

private theorem norm_integral_pow_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s u C : ℝ} {f : ℝ → E} (n : ℕ) (hsu : s ≤ u) (hf : ∀ w ∈ Ioc s u, ‖f w‖ ≤ C * (w - s) ^ n) :
    ‖∫ w in s..u, f w‖ ≤ C * (u - s) ^ (n + 1) / (n + 1) :=
  (intervalIntegral.norm_integral_le_of_norm_le hsu (Filter.Eventually.of_forall hf)
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow n)).intervalIntegrable
      s u)).trans_eq <| by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ n) s, sub_self, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, mul_div_assoc]

private theorem add_one_le_two_pow : ∀ n : ℕ, (n : ℝ) + 1 ≤ 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    rw [pow_succ]; push_cast
    linarith [add_one_le_two_pow n, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]

private theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h; linarith

private theorem sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), f i = f 0 + ∑ n ∈ Finset.Icc 1 m, f n
  | 0 => by simp
  | k + 1 => by
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, sum_range_succ_eq_zero_add_Icc f k, hIcc,
      Finset.sum_insert (by simp)]; abel

private theorem sum_Icc_pow_div_factorial_le_exp_sub_one {α : ℝ} (hα : 0 ≤ α) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, α ^ n / (n ! : ℝ) ≤ Real.exp α - 1 := by
  have h0 := sum_range_succ_eq_zero_add_Icc (fun i : ℕ ↦ α ^ i / (i ! : ℝ)) N
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
  linarith [Real.sum_le_exp_of_nonneg hα (N + 1), h0]

private theorem intervalIntegrable_dysonSlice {R : Type*} [NormedRing R] {a b u s : ℝ}
    {V W : ℝ → ℝ → R} {L1 : ℝ → R} (hu : u ∈ Icc a b) (hs : s ∈ Icc a b)
    (hV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ Icc a b)) (hL1 : ContinuousOn L1 (Icc a b))
    (hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc a b)) :
    IntervalIntegrable (fun w ↦ V u w * L1 w * W w s) MeasureTheory.volume s u :=
  ((((hV.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ (hw : _ ∈ Icc a b) ↦ ⟨hu, hw⟩).mul hL1).mul
      (hW.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ (hw : _ ∈ Icc a b) ↦ ⟨hw, hs⟩)).mono (uIcc_subset_Icc hs hu)).intervalIntegrable

end Helpers

section IteratedDysonAnalysis

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem continuousOn_intervalIntegral_prod {a b : ℝ} (hab : a ≤ b) {F : (ℝ × ℝ) → ℝ → A}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ F p.1 p.2) ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ u in q.2..q.1, F q u) (Icc a b ×ˢ Icc a b) := by
  set K : ℝ × ℝ → ℝ → A := fun q u ↦
    F (Set.projIcc a b hab q.1, Set.projIcc a b hab q.2) (Set.projIcc a b hab u)
  have hproj : Continuous fun x : ℝ ↦ (Set.projIcc a b hab x : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hK : Continuous (Function.uncurry K) :=
    hF.comp_continuous ((((hproj.comp (continuous_fst.comp continuous_fst)).prodMk
      (hproj.comp (continuous_snd.comp continuous_fst))).prodMk (hproj.comp continuous_snd)))
      fun p ↦ ⟨⟨(Set.projIcc a b hab p.1.1).2, (Set.projIcc a b hab p.1.2).2⟩,
        (Set.projIcc a b hab p.2).2⟩
  refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := a) hK continuous_fst).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := a) hK continuous_snd)).continuousOn.congr fun q hq ↦
    (intervalIntegral.integral_congr fun u hu ↦ by
      simp only [K, Set.projIcc_of_mem hab hq.1, Set.projIcc_of_mem hab hq.2,
        Set.projIcc_of_mem hab ((uIcc_subset_Icc hq.2 hq.1) hu)]).symm.trans <|
      eq_sub_of_add_eq' <| intervalIntegral.integral_add_adjacent_intervals
        ((hK.uncurry_left q).intervalIntegrable (μ := MeasureTheory.volume) a q.2)
        ((hK.uncurry_left q).intervalIntegrable (μ := MeasureTheory.volume) q.2 q.1)

/-- **Joint continuity of `iteratedDysonIntegral` on `[a, b] × [a, b]`.** If `V : ℝ → ℝ → A` is
jointly continuous on `[a, b] × [a, b]` and `L1 : ℝ → A` is continuous on `[a, b]`, then for every
`n : ℕ`, `(t, s) ↦ iteratedDysonIntegral V L1 n t s` is jointly continuous on `[a, b] × [a, b]`. -/
theorem continuousOn_iteratedDysonIntegral {a b : ℝ} {V : ℝ → ℝ → A} {L1 : ℝ → A}
    (hV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ Icc a b))
    (hL1 : ContinuousOn L1 (Icc a b)) (n : ℕ) :
    ContinuousOn (Function.uncurry (iteratedDysonIntegral V L1 n)) (Icc a b ×ˢ Icc a b) := by
  by_cases hab : a ≤ b
  · induction n with
    | zero => exact hV
    | succ n ih =>
      refine continuousOn_intervalIntegral_prod (F := fun q u ↦
        V q.1 u * L1 u * iteratedDysonIntegral V L1 n u q.2) hab ?_
      exact ((hV.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun _ (hp : _ ∈ (Icc a b ×ˢ Icc a b) ×ˢ Icc a b) ↦ ⟨hp.1.1, hp.2⟩).mul
        (hL1.comp continuous_snd.continuousOn
          fun _ (hp : _ ∈ (Icc a b ×ˢ Icc a b) ×ˢ Icc a b) ↦ hp.2)).mul
        (ih.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
          fun _ (hp : _ ∈ (Icc a b ×ˢ Icc a b) ×ˢ Icc a b) ↦ ⟨hp.2, hp.1.2⟩)
  · rw [Icc_eq_empty hab, empty_prod]; exact continuousOn_empty _

/-- **Simplex factorial norm bound for `iteratedDysonIntegral`.** In a real normed algebra `A`, if
`a ≤ s ≤ t ≤ b`, `0 ≤ M`, `0 ≤ L₁`, `‖V u v‖ ≤ M` for all `s ≤ v ≤ u ≤ t`, and `‖L1 u‖ ≤ L₁` for
all `u ∈ [s, t]`, then `‖iteratedDysonIntegral V L1 n t s‖ ≤ M * (M * L₁ * (t - s)) ^ n / n!`. -/
theorem norm_iteratedDysonIntegral_le {a b s t M L₁ : ℝ} {V : ℝ → ℝ → A} {L1 : ℝ → A}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hM : 0 ≤ M) (hL₁ : 0 ≤ L₁)
    (hV : ∀ v u, s ≤ v → v ≤ u → u ≤ t → ‖V u v‖ ≤ M)
    (hL1 : ∀ u ∈ Icc s t, ‖L1 u‖ ≤ L₁) (n : ℕ) :
    ‖iteratedDysonIntegral V L1 n t s‖ ≤ M * (M * L₁ * (t - s)) ^ n / n ! := by
  suffices h : a ≤ b ∧ 0 ≤ M * L₁ ∧ ∀ u, s ≤ u → u ≤ t →
      ‖iteratedDysonIntegral V L1 n u s‖ ≤ M * (M * L₁ * (u - s)) ^ n / n ! from h.2.2 t hst le_rfl
  refine ⟨(has.trans hst).trans htb, mul_nonneg hM hL₁, ?_⟩
  induction n with
  | zero => intro u hsu hut; simpa using hV s u le_rfl hsu hut
  | succ n ih =>
    intro u hsu hut; rw [iteratedDysonIntegral_succ]
    set C : ℝ := M * (M * L₁) ^ (n + 1) / (n ! : ℝ)
    refine (norm_integral_pow_sub_le (C := C) n hsu fun w hw ↦ ?_).trans_eq ?_
    · exact (norm_mul_three_le (hV w u hw.1.le hw.2 hut) (hL1 w ⟨hw.1.le, hw.2.trans hut⟩)
        (ih w hw.1.le (hw.2.trans hut))).trans_eq (by simp only [C]; rw [mul_pow, pow_succ]; ring)
    · rw [Nat.factorial_succ, mul_pow (M * L₁) (u - s)]; simp only [C]; push_cast; field_simp

/-- **Stability of `iteratedDysonIntegral` under propagator replacement.** If `a ≤ s ≤ t ≤ b`,
`0 ≤ L₁`, `0 ≤ Δ`, `U0` and `V0` are jointly continuous on `[a, b] × [a, b]`, `L1` is continuous on
`[a, b]`, and `‖U0 u v‖ ≤ 1`, `‖U0 u v - V0 u v‖ ≤ Δ`, `‖L1 u‖ ≤ L₁` for `s ≤ v ≤ u ≤ t`, then
`‖I_n(U0, L1; t, s) - I_n(V0, L1; t, s)‖ ≤ Δ * (n + 1) * (1 + Δ) ^ n * (L₁ * (t - s)) ^ n / n!`. -/
theorem norm_iteratedDysonIntegral_sub_le {a b s t L₁ Δ : ℝ} {U0 V0 : ℝ → ℝ → A} {L1 : ℝ → A}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hL₁ : 0 ≤ L₁) (hΔ : 0 ≤ Δ)
    (hU0_cont : ContinuousOn (Function.uncurry U0) (Icc a b ×ˢ Icc a b))
    (hV0_cont : ContinuousOn (Function.uncurry V0) (Icc a b ×ˢ Icc a b))
    (hL1_cont : ContinuousOn L1 (Icc a b)) (hU0_norm : ∀ v u, s ≤ v → v ≤ u → u ≤ t → ‖U0 u v‖ ≤ 1)
    (hdiff : ∀ v u, s ≤ v → v ≤ u → u ≤ t → ‖U0 u v - V0 u v‖ ≤ Δ)
    (hL1_norm : ∀ u ∈ Icc s t, ‖L1 u‖ ≤ L₁) (n : ℕ) :
    ‖iteratedDysonIntegral U0 L1 n t s - iteratedDysonIntegral V0 L1 n t s‖ ≤
      Δ * ((n : ℝ) + 1) * (1 + Δ) ^ n * (L₁ * (t - s)) ^ n / (n ! : ℝ) := by
  have hs_mem : s ∈ Icc a b := ⟨has, hst.trans htb⟩
  have hV0_norm : ∀ v u, s ≤ v → v ≤ u → u ≤ t → ‖V0 u v‖ ≤ 1 + Δ := fun v u hsv hvu hut ↦ by
    have htri := norm_sub_le (U0 u v) (U0 u v - V0 u v)
    rw [sub_sub_cancel] at htri; linarith [hU0_norm v u hsv hvu hut, hdiff v u hsv hvu hut]
  suffices h : ∀ u, s ≤ u → u ≤ t →
      ‖iteratedDysonIntegral U0 L1 n u s - iteratedDysonIntegral V0 L1 n u s‖ ≤
        Δ * ((n : ℝ) + 1) * (1 + Δ) ^ n * (L₁ * (u - s)) ^ n / (n ! : ℝ) from h t hst le_rfl
  induction n with
  | zero => intro u hsu hut; simpa using hdiff s u le_rfl hsu hut
  | succ n ih =>
    intro u hsu hut
    have hu_mem : u ∈ Icc a b := ⟨has.trans hsu, hut.trans htb⟩
    rw [iteratedDysonIntegral_succ, iteratedDysonIntegral_succ, ← intervalIntegral.integral_sub
      (intervalIntegrable_dysonSlice hu_mem hs_mem hU0_cont hL1_cont
        (continuousOn_iteratedDysonIntegral hU0_cont hL1_cont n))
      (intervalIntegrable_dysonSlice hu_mem hs_mem hV0_cont hL1_cont
        (continuousOn_iteratedDysonIntegral hV0_cont hL1_cont n))]
    set C : ℝ := Δ * ((n : ℝ) + 2) * (1 + Δ) ^ (n + 1) * L₁ ^ (n + 1) / (n ! : ℝ)
    refine (norm_integral_pow_sub_le (C := C) n hsu fun w hw ↦ ?_).trans_eq ?_
    · have hw_le : w ≤ t := hw.2.trans hut
      rw [(by noncomm_ring : U0 u w * L1 w * iteratedDysonIntegral U0 L1 n w s -
          V0 u w * L1 w * iteratedDysonIntegral V0 L1 n w s =
          (U0 u w - V0 u w) * L1 w * iteratedDysonIntegral U0 L1 n w s +
          V0 u w * L1 w * (iteratedDysonIntegral U0 L1 n w s -
            iteratedDysonIntegral V0 L1 n w s))]
      have hIn_U0 : ‖iteratedDysonIntegral U0 L1 n w s‖ ≤ (L₁ * (w - s)) ^ n / (n ! : ℝ) := by
        simpa using norm_iteratedDysonIntegral_le has hw.1.le (hw_le.trans htb) zero_le_one hL₁
          (fun v' u' hsv' hvu' hu'w ↦ hU0_norm v' u' hsv' hvu' (hu'w.trans hw_le))
          (fun z hz ↦ hL1_norm z ⟨hz.1, hz.2.trans hw_le⟩) n
      have hw_nn : 0 ≤ (w - s) ^ n / (n ! : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.2 hw.1.le) n) (Nat.cast_nonneg _)
      have hstep : 1 + (1 + Δ) * (((n : ℝ) + 1) * (1 + Δ) ^ n) ≤
          ((n : ℝ) + 2) * (1 + Δ) ^ (n + 1) := by
        linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + Δ) (n := n + 1),
          (by rw [pow_succ]; ring : (1 + Δ) * (((n : ℝ) + 1) * (1 + Δ) ^ n) =
            ((n : ℝ) + 1) * (1 + Δ) ^ (n + 1))]
      refine (norm_add_le _ _).trans ((add_le_add
        (norm_mul_three_le (hdiff w u hw.1.le hw.2 hut) (hL1_norm w ⟨hw.1.le, hw_le⟩) hIn_U0)
        (norm_mul_three_le (hV0_norm w u hw.1.le hw.2 hut) (hL1_norm w ⟨hw.1.le, hw_le⟩)
          (ih w hw.1.le hw_le))).trans ?_)
      rw [mul_pow L₁ (w - s), (by rw [pow_succ]; ring :
        Δ * L₁ * (L₁ ^ n * (w - s) ^ n / (n ! : ℝ)) + (1 + Δ) * L₁ *
          (Δ * ((n : ℝ) + 1) * (1 + Δ) ^ n * (L₁ ^ n * (w - s) ^ n) / (n ! : ℝ)) =
          (1 + (1 + Δ) * (((n : ℝ) + 1) * (1 + Δ) ^ n)) *
            (Δ * L₁ ^ (n + 1) * ((w - s) ^ n / (n ! : ℝ))))]
      exact (mul_le_mul_of_nonneg_right hstep (by positivity)).trans_eq (by simp only [C]; ring)
    · rw [Nat.factorial_succ, mul_pow L₁ (u - s)]; simp only [C]; push_cast; field_simp; ring

private theorem norm_sum_iteratedDysonIntegral_sub_le {a b s t ε g L₁ Δ : ℝ}
    {U0 V0 : ℝ → ℝ → A} {L1 : ℝ → A} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hε : 0 < ε)
    (hg : 0 ≤ g) (hL₁ : 0 ≤ L₁) (hΔ : 0 ≤ Δ)
    (hU0_cont : ContinuousOn (Function.uncurry U0) (Icc a b ×ˢ Icc a b))
    (hV0_cont : ContinuousOn (Function.uncurry V0) (Icc a b ×ˢ Icc a b))
    (hL1_cont : ContinuousOn L1 (Icc a b)) (hU0_norm : ∀ v u, s ≤ v → v ≤ u → u ≤ t → ‖U0 u v‖ ≤ 1)
    (hdiff : ∀ v u, s ≤ v → v ≤ u → u ≤ t → ‖U0 u v - V0 u v‖ ≤ Δ)
    (hL1_norm : ∀ u ∈ Icc s t, ‖L1 u‖ ≤ L₁) (N : ℕ) :
    ‖(∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral U0 L1 n t s) -
      ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral V0 L1 n t s‖ ≤
      Δ * (Real.exp (2 * (t - s) * L₁ * (1 + Δ) * (g / ε)) - 1) := by
  set α : ℝ := 2 * (t - s) * L₁ * (1 + Δ) * (g / ε)
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  have hgε : 0 ≤ g / ε := div_nonneg hg hε.le
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun n ↦ Δ * (α ^ n / (n ! : ℝ)))
    fun n _ ↦ ?_).trans ?_)
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hgε n)]
    refine (mul_le_mul_of_nonneg_left (norm_iteratedDysonIntegral_sub_le has hst htb hL₁ hΔ
      hU0_cont hV0_cont hL1_cont hU0_norm hdiff hL1_norm n) (pow_nonneg hgε n)).trans ?_
    rw [(by ring : (g / ε) ^ n * (Δ * ((n : ℝ) + 1) * (1 + Δ) ^ n * (L₁ * (t - s)) ^ n /
      (n ! : ℝ)) = ((n : ℝ) + 1) *
        (Δ * ((g / ε) ^ n * (1 + Δ) ^ n * (L₁ * (t - s)) ^ n / (n ! : ℝ))))]
    exact (mul_le_mul_of_nonneg_right (add_one_le_two_pow n) (by positivity)).trans_eq
      (by simp only [α]; rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_Icc_pow_div_factorial_le_exp_sub_one (by positivity) N) hΔ

end IteratedDysonAnalysis

/-! ### Truncated Dyson Expansion and Approximate-Propagator Replacement -/

section TruncatedDysonPerturbation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {a b s t ε g L₁ Δ : ℝ} {L0 L1 : ℝ → A} {V0 : ℝ → ℝ → A}

/-- **Truncated Dyson perturbation expansion remainder bound.** In a complete real Banach algebra,
for `a ≤ s ≤ t ≤ b`, `0 < ε`, `0 ≤ g`, `0 ≤ L₁`, and continuous `L0, L1 : ℝ → A` on `[a, b]`, if
the clamped propagators `U0` and `U` are contractive and `‖L1 u‖ ≤ L₁` on `s ≤ v ≤ u ≤ t`, the
order-`N` Dyson remainder is at most `(L₁ * (t - s)) ^ (N + 1) / (N + 1)! * (g / ε) ^ (N + 1)`. -/
theorem norm_truncated_dyson_perturbation_le (hab : a ≤ b) (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) (hε : 0 < ε) (hg : 0 ≤ g) (hL₁ : 0 ≤ L₁) (hL0 : ContinuousOn L0 (Icc a b))
    (hL1 : ContinuousOn L1 (Icc a b))
    (hU0 : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) u v‖ ≤ 1)
    (hU : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u))) u v‖ ≤ 1)
    (hL1_le : ∀ u ∈ Icc s t, ‖L1 u‖ ≤ L₁) (N : ℕ) :
    let U0 := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u))
    let U := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u)))
    ‖U t s - U0 t s - ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral U0 L1 n t s‖ ≤
      (L₁ * (t - s)) ^ (N + 1) / ((N + 1) ! : ℝ) * (g / ε) ^ (N + 1) := by
  intro U0 U
  have hp0 : Continuous (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) :=
    continuous_extendIcc_of_continuousOn hab (hL0.const_smul ε⁻¹)
  have hp : Continuous (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u))) :=
    continuous_extendIcc_of_continuousOn hab ((hL0.add (hL1.const_smul g)).const_smul ε⁻¹)
  have hU0c : ContinuousOn (Function.uncurry U0) (Icc a b ×ˢ Icc a b) :=
    (continuous_linearPropagator hp0).continuousOn
  have hs_mem : s ∈ Icc a b := ⟨has, hst.trans htb⟩
  set R : ℕ → ℝ → A := fun m u ↦
    U u s - ∑ n ∈ Finset.range m, (g / ε) ^ n • iteratedDysonIntegral U0 L1 n u s
  have hR_cont : ∀ m, ContinuousOn (R m) (Icc a b) := fun m ↦ by
    refine ((continuous_linearPropagator hp).comp
      (continuous_id.prodMk continuous_const)).continuousOn.sub ?_
    induction m with
    | zero => simpa using continuousOn_const
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (((continuousOn_iteratedDysonIntegral hU0c hL1 k).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ (hu : _ ∈ Icc a b) ↦ ⟨hu, hs_mem⟩).const_smul _)
  have hR_step : ∀ m, ∀ u ∈ Icc a b, R (m + 1) u = (g / ε) • ∫ w in s..u, U0 u w * L1 w * R m w :=
    fun m ↦ by induction m with
    | zero =>
      intro u hu
      have hcongr : ∫ w in s..u, U0 u w *
            (extendIcc a b hab (fun z ↦ ε⁻¹ • (L0 z + g • L1 z)) w -
              extendIcc a b hab (fun z ↦ ε⁻¹ • L0 z) w) * U w s =
          (g / ε) • ∫ w in s..u, U0 u w * L1 w * U w s := by
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        simp only [extendIcc_of_mem hab _ (uIcc_subset_Icc hs_mem hu hw), smul_add,
          add_sub_cancel_left, smul_smul, div_eq_inv_mul, mul_comm, mul_smul_comm, smul_mul_assoc]
      simpa only [R, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
        iteratedDysonIntegral_zero, Finset.range_zero, Finset.sum_empty, sub_zero] using
        (linearPropagator_sub_linearPropagator hp0 hp u s).trans hcongr
    | succ m ih =>
      intro u hu
      have hcongr : (∫ w in s..u, U0 u w * L1 w * R m w) = ∫ w in s..u,
          ((g / ε) ^ m • (U0 u w * L1 w * iteratedDysonIntegral U0 L1 m w s) +
            U0 u w * L1 w * R (m + 1) w) := intervalIntegral.integral_congr fun w _ ↦ by
        rw [(by simp only [R, Finset.sum_range_succ]; abel :
          R m w = (g / ε) ^ m • iteratedDysonIntegral U0 L1 m w s + R (m + 1) w),
          mul_add, mul_smul_comm]
      rw [(by simp only [R, Finset.sum_range_succ (n := m + 1), sub_add_eq_sub_sub] :
        R (m + 2) u = R (m + 1) u - (g / ε) ^ (m + 1) • iteratedDysonIntegral U0 L1 (m + 1) u s),
        ih u hu, hcongr, intervalIntegral.integral_add
          (by exact (intervalIntegrable_dysonSlice hu hs_mem hU0c hL1
            (continuousOn_iteratedDysonIntegral hU0c hL1 m)).smul ((g / ε) ^ m))
          (intervalIntegrable_dysonSlice (W := fun w _ ↦ R (m + 1) w) hu hs_mem hU0c hL1
            ((hR_cont (m + 1)).comp continuous_fst.continuousOn
              fun _ (hp' : _ ∈ Icc a b ×ˢ Icc a b) ↦ hp'.1)),
        intervalIntegral.integral_smul, smul_add, smul_smul, ← pow_succ',
        iteratedDysonIntegral_succ, add_sub_cancel_left]
  have hR_norm : 0 ≤ L₁ ∧ ∀ m u, s ≤ u → u ≤ t →
      ‖R m u‖ ≤ (L₁ * (u - s)) ^ m / (m ! : ℝ) * (g / ε) ^ m := ⟨hL₁, fun m ↦ by
    induction m with
    | zero =>
      intro u hsu hut; simpa only [R, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using hU s u le_rfl hsu hut
    | succ m ih =>
      intro u hsu hut
      rw [hR_step m u ⟨has.trans hsu, hut.trans htb⟩, norm_smul,
        Real.norm_of_nonneg (div_nonneg hg hε.le)]
      set C : ℝ := L₁ ^ (m + 1) * (g / ε) ^ m / (m ! : ℝ)
      refine (mul_le_mul_of_nonneg_left (norm_integral_pow_sub_le (C := C) m hsu fun w hw ↦
        (norm_mul_three_le (hU0 w u hw.1.le hw.2 hut) (hL1_le w ⟨hw.1.le, hw.2.trans hut⟩)
          (ih w hw.1.le (hw.2.trans hut))).trans_eq
            (by simp only [C]; rw [mul_pow L₁, one_mul, pow_succ]; ring))
        (div_nonneg hg hε.le)).trans_eq ?_
      rw [Nat.factorial_succ, mul_pow L₁ (u - s), pow_succ (g / ε)]; simp only [C]
      push_cast; field_simp⟩
  have hsum_eq := sum_range_succ_eq_zero_add_Icc
    (fun n : ℕ ↦ (g / ε) ^ n • iteratedDysonIntegral U0 L1 n t s) N
  simp only [pow_zero, one_smul, iteratedDysonIntegral_zero] at hsum_eq
  simpa only [R, hsum_eq, sub_add_eq_sub_sub] using hR_norm.2 (N + 1) t hst le_rfl

/-- **Existential form of the truncated Dyson perturbation expansion.** Under the hypotheses of
`TauCeti.norm_truncated_dyson_perturbation_le`, for every `N : ℕ` there exists `R : A` with
`U t s = U0 t s + ∑ n ∈ Icc 1 N, (g / ε) ^ n • I_n(U0, L1; t, s) + R` and the same norm bound. -/
theorem exists_truncated_dyson_perturbation (hab : a ≤ b) (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) (hε : 0 < ε) (hg : 0 ≤ g) (hL₁ : 0 ≤ L₁) (hL0 : ContinuousOn L0 (Icc a b))
    (hL1 : ContinuousOn L1 (Icc a b))
    (hU0 : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) u v‖ ≤ 1)
    (hU : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u))) u v‖ ≤ 1)
    (hL1_le : ∀ u ∈ Icc s t, ‖L1 u‖ ≤ L₁) (N : ℕ) :
    let U0 := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u))
    let U := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u)))
    ∃ R : A,
      U t s = U0 t s + ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral U0 L1 n t s + R ∧
      ‖R‖ ≤ (L₁ * (t - s)) ^ (N + 1) / ((N + 1) ! : ℝ) * (g / ε) ^ (N + 1) :=
  ⟨_, by abel, norm_truncated_dyson_perturbation_le hab has hst htb hε hg hL₁ hL0 hL1 hU0 hU
    hL1_le N⟩

/-- **Propagator replacement estimate keeping `U0 t s` at order `0`.** Under the hypotheses of
`TauCeti.norm_truncated_dyson_perturbation_le`, if `V0` is jointly continuous on `[a, b] × [a, b]`
and `‖U0 u v - V0 u v‖ ≤ Δ` (`0 ≤ Δ`) on `s ≤ v ≤ u ≤ t`, replacing `U0` by `V0` inside orders
`1 ≤ n ≤ N` adds at most `Δ * (exp (2 * (t - s) * L₁ * (1 + Δ) * (g / ε)) - 1)`. -/
theorem norm_truncated_dyson_replacement_keep_zero_le (hab : a ≤ b) (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) (hε : 0 < ε) (hg : 0 ≤ g) (hL₁ : 0 ≤ L₁) (hΔ : 0 ≤ Δ)
    (hL0 : ContinuousOn L0 (Icc a b)) (hL1 : ContinuousOn L1 (Icc a b))
    (hV0 : ContinuousOn (Function.uncurry V0) (Icc a b ×ˢ Icc a b))
    (hU0 : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) u v‖ ≤ 1)
    (hU : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u))) u v‖ ≤ 1)
    (hdiff : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) u v - V0 u v‖ ≤ Δ)
    (hL1_le : ∀ u ∈ Icc s t, ‖L1 u‖ ≤ L₁) (N : ℕ) :
    let U0 := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u))
    let U := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u)))
    ‖U t s - U0 t s - ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral V0 L1 n t s‖ ≤
      Δ * (Real.exp (2 * (t - s) * L₁ * (1 + Δ) * (g / ε)) - 1) +
        (L₁ * (t - s)) ^ (N + 1) / ((N + 1) ! : ℝ) * (g / ε) ^ (N + 1) := by
  intro U0 U
  set S_U0 : A := ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral U0 L1 n t s
  set S_V0 : A := ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral V0 L1 n t s
  rw [(by abel : U t s - U0 t s - S_V0 = (S_U0 - S_V0) + (U t s - U0 t s - S_U0))]
  exact (norm_add_le _ _).trans <| add_le_add
    (norm_sum_iteratedDysonIntegral_sub_le has hst htb hε hg hL₁ hΔ
      (continuous_linearPropagator
        (continuous_extendIcc_of_continuousOn hab (hL0.const_smul ε⁻¹))).continuousOn
      hV0 hL1 hU0 hdiff hL1_le N)
    (norm_truncated_dyson_perturbation_le hab has hst htb hε hg hL₁ hL0 hL1 hU0 hU hL1_le N)

/-- **Full propagator replacement estimate replacing `U0 t s` by `V0 t s` at order `0`.** Under the
hypotheses of `TauCeti.norm_truncated_dyson_replacement_keep_zero_le`, replacing `U0` by `V0` at
order `0` as well yields remainder norm at most `Δ * exp (2 * (t - s) * L₁ * (1 + Δ) * (g / ε)) +
(L₁ * (t - s)) ^ (N + 1) / (N + 1)! * (g / ε) ^ (N + 1)`. -/
theorem norm_truncated_dyson_replacement_le (hab : a ≤ b) (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) (hε : 0 < ε) (hg : 0 ≤ g) (hL₁ : 0 ≤ L₁) (hΔ : 0 ≤ Δ)
    (hL0 : ContinuousOn L0 (Icc a b)) (hL1 : ContinuousOn L1 (Icc a b))
    (hV0 : ContinuousOn (Function.uncurry V0) (Icc a b ×ˢ Icc a b))
    (hU0 : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) u v‖ ≤ 1)
    (hU : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u))) u v‖ ≤ 1)
    (hdiff : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) u v - V0 u v‖ ≤ Δ)
    (hL1_le : ∀ u ∈ Icc s t, ‖L1 u‖ ≤ L₁) (N : ℕ) :
    let U := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u)))
    ‖U t s - V0 t s - ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral V0 L1 n t s‖ ≤
      Δ * Real.exp (2 * (t - s) * L₁ * (1 + Δ) * (g / ε)) +
        (L₁ * (t - s)) ^ (N + 1) / ((N + 1) ! : ℝ) * (g / ε) ^ (N + 1) := by
  intro U
  set U0 := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u))
  set S_V0 : A := ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral V0 L1 n t s
  rw [(by abel : U t s - V0 t s - S_V0 = (U0 t s - V0 t s) + (U t s - U0 t s - S_V0))]
  exact (norm_add_le _ _).trans <| (add_le_add (hdiff s t le_rfl hst le_rfl)
    (norm_truncated_dyson_replacement_keep_zero_le hab has hst htb hε hg hL₁ hΔ hL0 hL1 hV0
      hU0 hU hdiff hL1_le N)).trans_eq (by ring)

/-- **Linear-in-`(g / ε)` propagator replacement bound in the perturbative regime `g ≤ ε`.** Under
the hypotheses of `TauCeti.norm_truncated_dyson_replacement_keep_zero_le` together with `g ≤ ε`,
replacing `U0` by `V0` inside orders `1 ≤ n ≤ N` yields remainder norm at most `2 * (t - s) * L₁ *
(1 + Δ) * exp (2 * (t - s) * L₁ * (1 + Δ)) * Δ * (g / ε) + (L₁ * (t - s)) ^ (N + 1) / (N + 1)! *
(g / ε) ^ (N + 1)`. -/
theorem norm_truncated_dyson_replacement_keep_zero_linear_le (hab : a ≤ b) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (hε : 0 < ε) (hg : 0 ≤ g) (hgε : g ≤ ε) (hL₁ : 0 ≤ L₁)
    (hΔ : 0 ≤ Δ) (hL0 : ContinuousOn L0 (Icc a b)) (hL1 : ContinuousOn L1 (Icc a b))
    (hV0 : ContinuousOn (Function.uncurry V0) (Icc a b ×ˢ Icc a b))
    (hU0 : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) u v‖ ≤ 1)
    (hU : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u))) u v‖ ≤ 1)
    (hdiff : ∀ v u, s ≤ v → v ≤ u → u ≤ t →
      ‖linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u)) u v - V0 u v‖ ≤ Δ)
    (hL1_le : ∀ u ∈ Icc s t, ‖L1 u‖ ≤ L₁) (N : ℕ) :
    let U0 := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • L0 u))
    let U := linearPropagator (extendIcc a b hab (fun u ↦ ε⁻¹ • (L0 u + g • L1 u)))
    ‖U t s - U0 t s - ∑ n ∈ Finset.Icc 1 N, (g / ε) ^ n • iteratedDysonIntegral V0 L1 n t s‖ ≤
      2 * (t - s) * L₁ * (1 + Δ) * Real.exp (2 * (t - s) * L₁ * (1 + Δ)) * Δ * (g / ε) +
        (L₁ * (t - s)) ^ (N + 1) / ((N + 1) ! : ℝ) * (g / ε) ^ (N + 1) := by
  intro U0 U
  set β : ℝ := 2 * (t - s) * L₁ * (1 + Δ)
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  have hβ : 0 ≤ β := by positivity
  have hratio0 : 0 ≤ g / ε := div_nonneg hg hε.le
  have hexp_le : Real.exp (β * (g / ε)) - 1 ≤ β * Real.exp β * (g / ε) :=
    (exp_sub_one_le_mul_exp _).trans <| (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_of_le_one_right hβ ((div_le_one hε).2 hgε)))
      (by positivity)).trans_eq (by ring)
  linarith [norm_truncated_dyson_replacement_keep_zero_le hab has hst htb hε hg hL₁ hΔ
      hL0 hL1 hV0 hU0 hU hdiff hL1_le N,
    (mul_le_mul_of_nonneg_left hexp_le hΔ).trans_eq
      (by ring : Δ * (β * Real.exp β * (g / ε)) = β * Real.exp β * Δ * (g / ε))]

end TruncatedDysonPerturbation

end TauCeti

/-! ### Nontrivial `2 × 2` Matrix Witness for `iteratedDysonIntegral` -/

namespace Matrix

/-- Closed-form evaluation of `TauCeti.iteratedDysonIntegral` at `n = 1` on `Matrix (Fin 2) (Fin 2)
ℝ` for the identity propagator `V _ _ = 1` and constant shear perturbation `L1 _ = shearFinTwo`. -/
theorem iteratedDysonIntegral_one_const_shearFinTwo (t s : ℝ) :
    TauCeti.iteratedDysonIntegral (fun _ _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : ℝ ↦ shearFinTwo) 1 t s = (t - s) • shearFinTwo := by
  rw [TauCeti.iteratedDysonIntegral_one]; simp [intervalIntegral.integral_const]

/-- Nontriviality witness on `Matrix (Fin 2) (Fin 2) ℝ`: at `(t, s) = (1, 0)`, the first-order
iterated Dyson integral of `shearFinTwo` is nonzero. -/
theorem iteratedDysonIntegral_one_const_shearFinTwo_ne_zero :
    TauCeti.iteratedDysonIntegral (fun _ _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : ℝ ↦ shearFinTwo) 1 1 0 ≠ 0 := by
  rw [iteratedDysonIntegral_one_const_shearFinTwo, sub_zero, one_smul]; exact shearFinTwo_ne_zero

/-- Concrete verification of `TauCeti.norm_iteratedDysonIntegral_le` at `n = 1` on `Matrix (Fin 2)
(Fin 2) ℝ` (`[Nontrivial]`) with `M = 1` and `L₁ = ‖shearFinTwo‖`. -/
theorem norm_iteratedDysonIntegral_one_const_shearFinTwo_le {s t : ℝ} (hst : s ≤ t) :
    ‖TauCeti.iteratedDysonIntegral (fun _ _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : ℝ ↦ shearFinTwo) 1 t s‖ ≤
      1 * (1 * ‖shearFinTwo‖ * (t - s)) ^ 1 / (1 ! : ℝ) :=
  TauCeti.norm_iteratedDysonIntegral_le le_rfl hst le_rfl zero_le_one (norm_nonneg _)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ ↦ le_rfl) 1

end Matrix
