/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.RealKrawtchouk
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.InformationTheory.Coding.LinearProgrammingBound.FirstLP

/-!
# The Cullina–Dalai–Polyanskiy $C_5^n$ Confusable First Linear Programming Bound

This module develops the Delsarte–Lovász linear programming bound for confusable codes over the
$5$-cycle $C_5$ (`ZMod 5`), proving the Cullina–Dalai–Polyanskiy asymptotic rate bound
$R \le \frac{1}{2} + \frac{1}{2} R_{\mathrm{LP1}}(\sqrt{5}, \delta)$ via the Lovász cosine
kernel decomposition and real-parameter Krawtchouk positivity at $q = \sqrt{5}$, all under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Typewriter5.IsConfusable`, `PaperLib.Typewriter5.IsConfusableWord`: single-letter
  and product confusability relations on `ZMod 5`.
* `PaperLib.Typewriter5.lovaszKernel`, `PaperLib.Typewriter5.lovaszOrthoKernel`: Lovász optimal
  orthonormal-representation kernel on $C_5$ and its complementary kernel.
* `PaperLib.Typewriter5.shannonPentagonCode`: Shannon's length-`2` zero-error pentagon code
  `{00, 12, 24, 31, 43} ⊆ Fin 2 → ZMod 5`.

## Main results

* `PaperLib.Typewriter5.lovaszKernel_eq_cos`, `PaperLib.Typewriter5.lovaszOrthoKernel_eq_cos`:
  exact trigonometric Fourier expansions on `ZMod 5`.
* `PaperLib.Typewriter5.card_sq_div_sqrt5_le_sum_lovaszKernel`: positive-semidefinite lower
  bound `|C|^2 / (√5)^n ≤ ∑ x ∈ C, ∑ y ∈ C, ∏ i, lovaszKernel (x i) (y i)`.
* `PaperLib.Typewriter5.krawtchouk_sqrt5_positivity`: `q = √5` Delsarte–MacWilliams positivity
  `0 ≤ ∑ x ∈ C, ∑ y ∈ C, (if IsConfusableWord x y then ((√5 - 1)/2) ^ d(x,y) else 0) *
  K_j^{(√5, n)}(d(x, y))`.
* `PaperLib.Typewriter5.card_le_of_confusable_krawtchouk_lp`: finite-`n` confusable LP bound
  `|C| ≤ (√5)^n * (f 0 / c 0)`.
* `PaperLib.Typewriter5.cullina_dalai_polyanskiy_rate_bound`: asymptotic rate upper bound
  `logb 5 |C n| / n ≤ 1 / 2 + (1 / 2) * Real.lp1Bound (√5) δ + ε` for every
  `δ ∈ [0, (√5 - 1) / √5]`.

## References

* D. Cullina, M. Dalai, and Y. Polyanskiy, *Rate-distance tradeoff for codes above graph
  capacity*, 2016 IEEE International Symposium on Information Theory (ISIT),
  `doi:10.1109/ISIT.2016.7541515`.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory (1979),
  `doi:10.1109/TIT.1979.1055985`.
* A. Schrijver, *A comparison of the Delsarte and Lovász bounds*, IEEE Trans. Inform. Theory
  (1979), `doi:10.1109/TIT.1979.1056072`.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, `ISBN 978-0-521-19681-9`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `doi:10.1016/S0924-6509(08)X7030-8`.

## Tags

coding theory, linear programming bound, Lovász theta, pentagon graph, Krawtchouk polynomials
-/

public section

open Filter Finset Set

namespace PaperLib.Typewriter5

/-! ### 1. Confusability Relations and Lovász Kernels on $C_5$ -/

section Kernels

/-- Two input letters in `ZMod 5` are confusable in the pentagon typewriter channel $C_5$ when
they are equal or adjacent modulo `5`. -/
@[expose]
def IsConfusable (a b : ZMod 5) : Prop :=
  a = b ∨ a - b = 1 ∨ b - a = 1

/-- Characterization of `PaperLib.Typewriter5.IsConfusable`. -/
@[grind =]
theorem isConfusable_iff (a b : ZMod 5) :
    IsConfusable a b ↔ a = b ∨ a - b = 1 ∨ b - a = 1 :=
  Iff.rfl

/-- `IsConfusable` is reflexive. -/
@[simp]
theorem isConfusable_refl (a : ZMod 5) : IsConfusable a a :=
  Or.inl rfl

/-- `IsConfusable` is symmetric. -/
theorem isConfusable_comm (a b : ZMod 5) : IsConfusable a b ↔ IsConfusable b a := by
  simp only [isConfusable_iff]
  tauto

/-- Symmetry implication for `IsConfusable`. -/
theorem isConfusable_symm {a b : ZMod 5} (h : IsConfusable a b) : IsConfusable b a :=
  (isConfusable_comm a b).mp h

/-- Decidability of `PaperLib.Typewriter5.IsConfusable`. -/
instance instDecidableRelIsConfusable : DecidableRel IsConfusable := fun a b ↦
  inferInstanceAs (Decidable (a = b ∨ a - b = 1 ∨ b - a = 1))

/-- Two words `x, y : ι → ZMod 5` are confusable in $C_5^\iota$ when they are coordinatewise
confusable. -/
@[expose]
def IsConfusableWord {ι : Type*} (x y : ι → ZMod 5) : Prop :=
  ∀ i, IsConfusable (x i) (y i)

/-- Characterization of `PaperLib.Typewriter5.IsConfusableWord`. -/
@[grind =]
theorem isConfusableWord_iff {ι : Type*} (x y : ι → ZMod 5) :
    IsConfusableWord x y ↔ ∀ i, IsConfusable (x i) (y i) :=
  Iff.rfl

/-- Coordinatewise projection of `PaperLib.Typewriter5.IsConfusableWord`. -/
theorem isConfusableWord_apply {ι : Type*} {x y : ι → ZMod 5} (h : IsConfusableWord x y) (i : ι) :
    IsConfusable (x i) (y i) :=
  h i

/-- `IsConfusableWord` is reflexive. -/
@[simp]
theorem isConfusableWord_refl {ι : Type*} (x : ι → ZMod 5) : IsConfusableWord x x :=
  fun _ ↦ isConfusable_refl _

/-- `IsConfusableWord` is symmetric. -/
theorem isConfusableWord_comm {ι : Type*} (x y : ι → ZMod 5) :
    IsConfusableWord x y ↔ IsConfusableWord y x := by
  simp only [isConfusableWord_iff, isConfusable_comm]

/-- Symmetry implication for `IsConfusableWord`. -/
theorem isConfusableWord_symm {ι : Type*} {x y : ι → ZMod 5} (h : IsConfusableWord x y) :
    IsConfusableWord y x :=
  (isConfusableWord_comm x y).mp h

/-- Decidability of `PaperLib.Typewriter5.IsConfusableWord` on finite coordinate types. -/
instance instDecidableRelIsConfusableWord {ι : Type*} [Fintype ι] :
    DecidableRel (IsConfusableWord (ι := ι)) := fun _ _ ↦
  Fintype.decidableForallFintype

/-- Lovász optimal $C_5$ kernel: `1` on equal letters, `(√5 - 1) / 2` on adjacent letters, and
`0` on non-confusable pairs. -/
@[expose]
noncomputable def lovaszKernel (a b : ZMod 5) : ℝ :=
  if a = b then 1 else if a - b = 1 ∨ b - a = 1 then (Real.sqrt 5 - 1) / 2 else 0

/-- Definitional expansion of `PaperLib.Typewriter5.lovaszKernel`. -/
theorem lovaszKernel_def (a b : ZMod 5) :
    lovaszKernel a b =
      if a = b then 1 else if a - b = 1 ∨ b - a = 1 then (Real.sqrt 5 - 1) / 2 else 0 :=
  rfl

/-- On equal letters, `lovaszKernel a a = 1`. -/
@[simp, grind =]
theorem lovaszKernel_self (a : ZMod 5) : lovaszKernel a a = 1 := by
  simp [lovaszKernel_def]

/-- `lovaszKernel` evaluates to `(√5 - 1) / 2` on distinct adjacent letters in `ZMod 5`. -/
theorem lovaszKernel_eq_of_adj {a b : ZMod 5} (hne : a ≠ b) (hadj : a - b = 1 ∨ b - a = 1) :
    lovaszKernel a b = (Real.sqrt 5 - 1) / 2 := by
  rw [lovaszKernel_def, ite_eq_right hne, ite_eq_left hadj]

/-- `lovaszKernel` is symmetric. -/
theorem lovaszKernel_symm (a b : ZMod 5) : lovaszKernel a b = lovaszKernel b a := by
  rw [lovaszKernel_def, lovaszKernel_def]
  by_cases h : a = b
  · simp [h]
  · have h' : b ≠ a := Ne.symm h
    simp [h, h', or_comm]

private lemma one_le_sqrt_five : (1 : ℝ) ≤ Real.sqrt 5 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by norm_num)

private lemma sqrt_five_le_three : Real.sqrt 5 ≤ 3 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma zero_le_sqrt_five_sub_one : 0 ≤ Real.sqrt 5 - 1 :=
  sub_nonneg.mpr one_le_sqrt_five

/-- `lovaszKernel` is nonnegative. -/
theorem lovaszKernel_nonneg (a b : ZMod 5) : 0 ≤ lovaszKernel a b := by
  rw [lovaszKernel_def]
  split_ifs
  · exact zero_le_one
  · linarith [one_le_sqrt_five]
  · exact le_rfl

/-- `lovaszKernel` is bounded above by `1`. -/
theorem lovaszKernel_le_one (a b : ZMod 5) : lovaszKernel a b ≤ 1 := by
  rw [lovaszKernel_def]
  split_ifs
  · exact le_rfl
  · linarith [sqrt_five_le_three]
  · exact zero_le_one

/-- `lovaszKernel` vanishes on non-confusable pairs. -/
theorem lovaszKernel_eq_zero_of_not_isConfusable {a b : ZMod 5} (h : ¬ IsConfusable a b) :
    lovaszKernel a b = 0 := by
  rw [isConfusable_iff] at h
  push Not at h
  rw [lovaszKernel_def, ite_eq_right h.1, ite_eq_right (not_or.mpr h.2)]

/-- Product of `lovaszKernel` over coordinates equals `((√5 - 1) / 2) ^ hammingDist x y` on
confusable words and `0` otherwise. -/
theorem prod_lovaszKernel_eq {ι : Type*} [Fintype ι] (x y : ι → ZMod 5) :
    ∏ i : ι, lovaszKernel (x i) (y i) =
      if IsConfusableWord x y then ((Real.sqrt 5 - 1) / 2) ^ hammingDist x y else 0 := by
  classical
  split_ifs with hxy
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ x i ≠ y i)]
    have hp1 : ∏ i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ y i), lovaszKernel (x i) (y i) =
        ((Real.sqrt 5 - 1) / 2) ^ hammingDist x y := by
      calc
        ∏ i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ y i), lovaszKernel (x i) (y i)
            = ∏ _i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ y i), ((Real.sqrt 5 - 1) / 2) := by
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
              have hc := hxy i
              rw [isConfusable_iff] at hc
              exact lovaszKernel_eq_of_adj hne (hc.resolve_left hne)
        _ = ((Real.sqrt 5 - 1) / 2) ^ hammingDist x y := by
              rw [Finset.prod_const]; rfl
    have hp2 : ∏ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ x i ≠ y i), lovaszKernel (x i) (y i) =
        1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have heq : x i = y i := not_not.mp (Finset.mem_filter.mp hi).2
      rw [heq, lovaszKernel_self]
    rw [hp1, hp2, mul_one]
  · rw [isConfusableWord_iff] at hxy
    push Not at hxy
    obtain ⟨i, hi⟩ := hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (lovaszKernel_eq_zero_of_not_isConfusable hi)

/-- Complementary Lovász kernel `(if a = b then √5 else 0) - lovaszKernel a b` on `ZMod 5`. -/
@[expose]
noncomputable def lovaszOrthoKernel (a b : ZMod 5) : ℝ :=
  (if a = b then Real.sqrt 5 else 0) - lovaszKernel a b

/-- Definitional expansion of `PaperLib.Typewriter5.lovaszOrthoKernel`. -/
theorem lovaszOrthoKernel_def (a b : ZMod 5) :
    lovaszOrthoKernel a b = (if a = b then Real.sqrt 5 else 0) - lovaszKernel a b :=
  rfl

/-- Diagonal evaluation `lovaszOrthoKernel a a = √5 - 1`. -/
@[simp, grind =]
theorem lovaszOrthoKernel_self (a : ZMod 5) : lovaszOrthoKernel a a = Real.sqrt 5 - 1 := by
  simp [lovaszOrthoKernel_def]

/-- `lovaszOrthoKernel` is symmetric. -/
theorem lovaszOrthoKernel_symm (a b : ZMod 5) : lovaszOrthoKernel a b = lovaszOrthoKernel b a := by
  rw [lovaszOrthoKernel_def, lovaszOrthoKernel_def, lovaszKernel_symm]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- `lovaszOrthoKernel` vanishes on non-confusable pairs. -/
theorem lovaszOrthoKernel_eq_zero_of_not_isConfusable {a b : ZMod 5} (h : ¬ IsConfusable a b) :
    lovaszOrthoKernel a b = 0 := by
  have hne : a ≠ b := fun heq ↦ h (heq ▸ isConfusable_refl a)
  rw [lovaszOrthoKernel_def, ite_eq_right hne, lovaszKernel_eq_zero_of_not_isConfusable h,
    sub_zero]

/-- Single-coordinate Krawtchouk bridge:
`lovaszOrthoKernel a b = lovaszKernel a b * (if a = b then √5 - 1 else -1)`. -/
theorem lovaszOrthoKernel_eq_lovaszKernel_mul (a b : ZMod 5) :
    lovaszOrthoKernel a b = lovaszKernel a b * (if a = b then Real.sqrt 5 - 1 else -1) := by
  rw [lovaszOrthoKernel_def, lovaszKernel_def]
  split_ifs <;> ring

end Kernels

/-! ### 2. Exact Cosine Expansions and `q = √5` Krawtchouk Positivity -/

section CosineAndPositivity

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [h5]; ring

private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

private lemma cos_six_pi_div_five : Real.cos (6 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub,
    cos_four_pi_div_five]

private lemma cos_eight_pi_div_five : Real.cos (8 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub,
    cos_two_pi_div_five]

private lemma cos_twelve_pi_div_five : Real.cos (12 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 12 * Real.pi / 5 = 2 * Real.pi / 5 + 2 * Real.pi by ring, Real.cos_add_two_pi,
    cos_two_pi_div_five]

private lemma cos_sixteen_pi_div_five :
    Real.cos (16 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  rw [show 16 * Real.pi / 5 = 6 * Real.pi / 5 + 2 * Real.pi by ring, Real.cos_add_two_pi,
    cos_six_pi_div_five]

private lemma zmod5_sub_val_eq_add_five_mul (a b : ZMod 5) :
    ∃ m : ℤ, (a.val : ℝ) - (b.val : ℝ) = ((a - b).val : ℝ) + 5 * (m : ℝ) := by
  have hz : (((a.val : ℤ) - (b.val : ℤ) - ((a - b).val : ℤ) : ℤ) : ZMod 5) = 0 := by
    push_cast
    simp only [ZMod.natCast_zmod_val, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz
  refine ⟨m, ?_⟩
  have hm_r : (a.val : ℝ) - (b.val : ℝ) - ((a - b).val : ℝ) = 5 * (m : ℝ) := by
    exact_mod_cast hm
  linarith

private lemma cos_two_pi_sub_val (a b : ZMod 5) :
    Real.cos (2 * Real.pi * ((a.val : ℝ) - b.val) / 5) =
      Real.cos (2 * Real.pi * ((a - b).val : ℝ) / 5) := by
  obtain ⟨m, hm⟩ := zmod5_sub_val_eq_add_five_mul a b
  rw [hm, show 2 * Real.pi * (((a - b).val : ℝ) + 5 * (m : ℝ)) / 5 =
    2 * Real.pi * ((a - b).val : ℝ) / 5 + (m : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private lemma cos_four_pi_sub_val (a b : ZMod 5) :
    Real.cos (4 * Real.pi * ((a.val : ℝ) - b.val) / 5) =
      Real.cos (4 * Real.pi * ((a - b).val : ℝ) / 5) := by
  obtain ⟨m, hm⟩ := zmod5_sub_val_eq_add_five_mul a b
  rw [hm, show 4 * Real.pi * (((a - b).val : ℝ) + 5 * (m : ℝ)) / 5 =
    4 * Real.pi * ((a - b).val : ℝ) / 5 + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring,
    Real.cos_add_int_mul_two_pi]

private lemma zmod5_eq_iff_sub_val (a b : ZMod 5) : a = b ↔ (a - b).val = 0 := by
  rw [← sub_eq_zero, ZMod.val_eq_zero]

private lemma zmod5_adj_iff_sub_val (a b : ZMod 5) :
    a - b = 1 ∨ b - a = 1 ↔ (a - b).val = 1 ∨ (a - b).val = 4 := by
  have h1 : a - b = 1 ↔ (a - b).val = 1 := by
    constructor
    · intro h; rw [h]; decide
    · intro h
      have hz : a - b = (((a - b).val : ℕ) : ZMod 5) := (ZMod.natCast_zmod_val _).symm
      rw [hz, h]; decide
  have h4 : b - a = 1 ↔ (a - b).val = 4 := by
    have hneg : b - a = 1 ↔ a - b = 4 := by
      constructor <;> intro h
      · calc
          a - b = -(b - a) := by ring
          _ = -1 := by rw [h]
          _ = 4 := by decide
      · calc
          b - a = -(a - b) := by ring
          _ = -(4 : ZMod 5) := by rw [h]
          _ = 1 := by decide
    rw [hneg]
    constructor
    · intro h; rw [h]; decide
    · intro h
      have hz : a - b = (((a - b).val : ℕ) : ZMod 5) := (ZMod.natCast_zmod_val _).symm
      rw [hz, h]; decide
  rw [h1, h4]

/-- **Lovász cosine identity on `ZMod 5`**:
`lovaszKernel a b = 1 / √5 + ((√5 - 1) / √5) * cos (2π (a - b) / 5)`. -/
theorem lovaszKernel_eq_cos (a b : ZMod 5) :
    lovaszKernel a b =
      1 / Real.sqrt 5 +
        ((Real.sqrt 5 - 1) / Real.sqrt 5) *
          Real.cos (2 * Real.pi * ((a.val : ℝ) - b.val) / 5) := by
  rw [lovaszKernel_def, cos_two_pi_sub_val]
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d : Fin 5, (a - b).val = d.val := ⟨⟨(a - b).val, ZMod.val_lt _⟩, rfl⟩
  have h0 : a = b ↔ d.val = 0 := by rw [zmod5_eq_iff_sub_val, hd]
  have h1 : a - b = 1 ∨ b - a = 1 ↔ d.val = 1 ∨ d.val = 4 := by
    rw [zmod5_adj_iff_sub_val, hd]
  rw [hd]
  fin_cases d
  · simp [h0]; field_simp [hsqrt_ne]; ring
  · simp [h0, h1, cos_two_pi_div_five]; field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring
  · simp [h0, h1, show 2 * Real.pi * (2 : ℝ) / 5 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
    field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring
  · simp [h0, h1, show 2 * Real.pi * (3 : ℝ) / 5 = 6 * Real.pi / 5 by ring, cos_six_pi_div_five]
    field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring
  · simp [h0, h1, show 2 * Real.pi * (4 : ℝ) / 5 = 8 * Real.pi / 5 by ring, cos_eight_pi_div_five]
    field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring

/-- **Complementary Lovász cosine identity on `ZMod 5`**:
`lovaszOrthoKernel a b = ((3 - √5) / √5) * cos (2π (a - b) / 5) +
(2 / √5) * cos (4π (a - b) / 5)`. -/
theorem lovaszOrthoKernel_eq_cos (a b : ZMod 5) :
    lovaszOrthoKernel a b =
      ((3 - Real.sqrt 5) / Real.sqrt 5) *
          Real.cos (2 * Real.pi * ((a.val : ℝ) - b.val) / 5) +
        (2 / Real.sqrt 5) * Real.cos (4 * Real.pi * ((a.val : ℝ) - b.val) / 5) := by
  rw [lovaszOrthoKernel_def, lovaszKernel_def, cos_two_pi_sub_val, cos_four_pi_sub_val]
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d : Fin 5, (a - b).val = d.val := ⟨⟨(a - b).val, ZMod.val_lt _⟩, rfl⟩
  have h0 : a = b ↔ d.val = 0 := by rw [zmod5_eq_iff_sub_val, hd]
  have h1 : a - b = 1 ∨ b - a = 1 ↔ d.val = 1 ∨ d.val = 4 := by
    rw [zmod5_adj_iff_sub_val, hd]
  rw [hd]
  fin_cases d
  · simp [h0]; field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring
  · simp [h0, h1, cos_two_pi_div_five, cos_four_pi_div_five]
    field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring
  · simp [h0, h1, show 2 * Real.pi * (2 : ℝ) / 5 = 4 * Real.pi / 5 by ring,
      show 4 * Real.pi * (2 : ℝ) / 5 = 8 * Real.pi / 5 by ring,
      cos_four_pi_div_five, cos_eight_pi_div_five]
    field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring
  · simp [h0, h1, show 2 * Real.pi * (3 : ℝ) / 5 = 6 * Real.pi / 5 by ring,
      show 4 * Real.pi * (3 : ℝ) / 5 = 12 * Real.pi / 5 by ring,
      cos_six_pi_div_five, cos_twelve_pi_div_five]
    field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring
  · simp [h0, h1, show 2 * Real.pi * (4 : ℝ) / 5 = 8 * Real.pi / 5 by ring,
      show 4 * Real.pi * (4 : ℝ) / 5 = 16 * Real.pi / 5 by ring,
      cos_eight_pi_div_five, cos_sixteen_pi_div_five]
    field_simp [hsqrt_ne]; ring_nf; rw [h5]; ring

private noncomputable def coordWeight (b : Bool) (m : Fin 4) : ℝ :=
  if b then
    match m with
    | 0 => (3 - Real.sqrt 5) / Real.sqrt 5
    | 1 => (3 - Real.sqrt 5) / Real.sqrt 5
    | 2 => 2 / Real.sqrt 5
    | 3 => 2 / Real.sqrt 5
  else
    match m with
    | 0 => 1 / Real.sqrt 5
    | 1 => (Real.sqrt 5 - 1) / Real.sqrt 5
    | 2 => (Real.sqrt 5 - 1) / Real.sqrt 5
    | 3 => 0

private noncomputable def coordFeature (b : Bool) (m : Fin 4) (a : ZMod 5) : ℝ :=
  if b then
    match m with
    | 0 => Real.cos (2 * Real.pi * (a.val : ℝ) / 5)
    | 1 => Real.sin (2 * Real.pi * (a.val : ℝ) / 5)
    | 2 => Real.cos (4 * Real.pi * (a.val : ℝ) / 5)
    | 3 => Real.sin (4 * Real.pi * (a.val : ℝ) / 5)
  else
    match m with
    | 0 => 1
    | 1 => Real.cos (2 * Real.pi * (a.val : ℝ) / 5)
    | 2 => Real.sin (2 * Real.pi * (a.val : ℝ) / 5)
    | 3 => 0

private lemma coordWeight_nonneg (b : Bool) (m : Fin 4) : 0 ≤ coordWeight b m := by
  have : 0 ≤ Real.sqrt 5 - 1 := zero_le_sqrt_five_sub_one
  have : 0 ≤ 3 - Real.sqrt 5 := sub_nonneg.mpr sqrt_five_le_three
  cases b <;> fin_cases m <;> dsimp [coordWeight] <;> positivity

private lemma kernel_eq_sum_coordFeature (b : Bool) (x y : ZMod 5) :
    (if b then lovaszOrthoKernel x y else lovaszKernel x y) =
      ∑ m : Fin 4, coordWeight b m * coordFeature b m x * coordFeature b m y := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, lovaszKernel_eq_cos, Fin.sum_univ_four,
      coordWeight, coordFeature]
    have hsub : 2 * Real.pi * ((x.val : ℝ) - y.val) / 5 =
        2 * Real.pi * (x.val : ℝ) / 5 - 2 * Real.pi * (y.val : ℝ) / 5 := by ring
    rw [hsub, Real.cos_sub]
    ring
  · simp only [↓reduceIte, lovaszOrthoKernel_eq_cos, Fin.sum_univ_four,
      coordWeight, coordFeature]
    have hsub1 : 2 * Real.pi * ((x.val : ℝ) - y.val) / 5 =
        2 * Real.pi * (x.val : ℝ) / 5 - 2 * Real.pi * (y.val : ℝ) / 5 := by ring
    have hsub2 : 4 * Real.pi * ((x.val : ℝ) - y.val) / 5 =
        4 * Real.pi * (x.val : ℝ) / 5 - 4 * Real.pi * (y.val : ℝ) / 5 := by ring
    rw [hsub1, hsub2, Real.cos_sub, Real.cos_sub]
    ring

private lemma sum_sum_prod_kernel_eq_sum_sq {n : ℕ} (C : Finset (Fin n → ZMod 5))
    (b : Fin n → Bool) :
    ∑ x ∈ C, ∑ y ∈ C, ∏ i : Fin n, (if b i then lovaszOrthoKernel (x i) (y i)
        else lovaszKernel (x i) (y i)) =
      ∑ m : Fin n → Fin 4,
        (∏ i : Fin n, coordWeight (b i) (m i)) *
          (∑ x ∈ C, ∏ i : Fin n, coordFeature (b i) (m i) (x i)) ^ 2 := by
  have hprod : ∀ x y : Fin n → ZMod 5,
      ∏ i : Fin n, (if b i then lovaszOrthoKernel (x i) (y i) else lovaszKernel (x i) (y i)) =
        ∑ m : Fin n → Fin 4,
          (∏ i : Fin n, coordWeight (b i) (m i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (y i)) := fun x y ↦ by
    calc
      ∏ i : Fin n, (if b i then lovaszOrthoKernel (x i) (y i) else lovaszKernel (x i) (y i))
          = ∏ i : Fin n, ∑ m : Fin 4,
              coordWeight (b i) m * coordFeature (b i) m (x i) * coordFeature (b i) m (y i) :=
            Finset.prod_congr rfl fun i _ ↦ kernel_eq_sum_coordFeature (b i) (x i) (y i)
      _ = ∑ m : Fin n → Fin 4, ∏ i : Fin n,
            coordWeight (b i) (m i) * coordFeature (b i) (m i) (x i) *
              coordFeature (b i) (m i) (y i) := Fintype.prod_sum _
      _ = ∑ m : Fin n → Fin 4,
            (∏ i : Fin n, coordWeight (b i) (m i)) *
              (∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
              (∏ i : Fin n, coordFeature (b i) (m i) (y i)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp_rw [Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hswap :
      ∑ x ∈ C, ∑ y ∈ C, ∑ m : Fin n → Fin 4,
          (∏ i : Fin n, coordWeight (b i) (m i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (y i)) =
        ∑ m : Fin n → Fin 4, ∑ x ∈ C, ∑ y ∈ C,
          (∏ i : Fin n, coordWeight (b i) (m i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (y i)) := by
    calc
      ∑ x ∈ C, ∑ y ∈ C, ∑ m : Fin n → Fin 4,
          (∏ i : Fin n, coordWeight (b i) (m i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (y i))
          = ∑ x ∈ C, ∑ m : Fin n → Fin 4, ∑ y ∈ C,
              (∏ i : Fin n, coordWeight (b i) (m i)) *
                (∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
                (∏ i : Fin n, coordFeature (b i) (m i) (y i)) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ m : Fin n → Fin 4, ∑ x ∈ C, ∑ y ∈ C,
            (∏ i : Fin n, coordWeight (b i) (m i)) *
              (∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
              (∏ i : Fin n, coordFeature (b i) (m i) (y i)) := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    ∑ x ∈ C, ∑ y ∈ C,
        (∏ i : Fin n, coordWeight (b i) (m i)) *
          (∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
          (∏ i : Fin n, coordFeature (b i) (m i) (y i))
        = ∑ x ∈ C, ((∏ i : Fin n, coordWeight (b i) (m i)) *
            (∏ i : Fin n, coordFeature (b i) (m i) (x i))) *
            ∑ y ∈ C, ∏ i : Fin n, coordFeature (b i) (m i) (y i) :=
          Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∏ i : Fin n, coordWeight (b i) (m i)) *
          (∑ x ∈ C, ∏ i : Fin n, coordFeature (b i) (m i) (x i)) *
          ∑ y ∈ C, ∏ i : Fin n, coordFeature (b i) (m i) (y i) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∏ i : Fin n, coordWeight (b i) (m i)) *
          (∑ x ∈ C, ∏ i : Fin n, coordFeature (b i) (m i) (x i)) ^ 2 := by
          rw [sq, ← mul_assoc]

/-- **Lovász kernel quadratic-form lower bound**: for every code `C : Finset (Fin n → ZMod 5)`,
`(C.card : ℝ) ^ 2 / (√5) ^ n ≤ ∑ x ∈ C, ∑ y ∈ C, ∏ i, lovaszKernel (x i) (y i)`. -/
theorem card_sq_div_sqrt5_le_sum_lovaszKernel {n : ℕ} (C : Finset (Fin n → ZMod 5)) :
    (C.card : ℝ) ^ 2 / Real.sqrt 5 ^ n ≤
      ∑ x ∈ C, ∑ y ∈ C, ∏ i : Fin n, lovaszKernel (x i) (y i) := by
  have hsum := sum_sum_prod_kernel_eq_sum_sq C (fun _ ↦ false)
  simp only [Bool.false_eq_true, ↓reduceIte] at hsum
  rw [hsum]
  let m₀ : Fin n → Fin 4 := fun _ ↦ 0
  have hm₀ :
      (∏ i : Fin n, coordWeight false (m₀ i)) *
          (∑ x ∈ C, ∏ i : Fin n, coordFeature false (m₀ i) (x i)) ^ 2 =
        (C.card : ℝ) ^ 2 / Real.sqrt 5 ^ n := by
    have hprod : ∏ i : Fin n, coordWeight false (m₀ i) = (Real.sqrt 5 ^ n)⁻¹ := by
      simp [m₀, coordWeight, Finset.prod_const]
    have hfeat : ∑ x ∈ C, ∏ i : Fin n, coordFeature false (m₀ i) (x i) = (C.card : ℝ) := by
      simp [m₀, coordFeature]
    rw [hprod, hfeat]; ring
  rw [← hm₀]
  exact Finset.single_le_sum
    (f := fun m : Fin n → Fin 4 ↦ (∏ i : Fin n, coordWeight false (m i)) *
      (∑ x ∈ C, ∏ i : Fin n, coordFeature false (m i) (x i)) ^ 2)
    (fun m _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ coordWeight_nonneg false (m i))
      (sq_nonneg _))
    (Finset.mem_univ m₀)

/-- **`q = √5` Delsarte–MacWilliams Krawtchouk positivity on $C_5^n$**: for every finite code
`C : Finset (Fin n → ZMod 5)` and every degree `j : ℕ`,
`0 ≤ ∑ x ∈ C, ∑ y ∈ C, (if IsConfusableWord x y then ((√5 - 1)/2) ^ d(x,y) else 0) *
K_j^{(√5, n)}(d(x, y))`. -/
theorem krawtchouk_sqrt5_positivity {n : ℕ} (C : Finset (Fin n → ZMod 5)) (j : ℕ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C,
      (if IsConfusableWord x y then ((Real.sqrt 5 - 1) / 2) ^ hammingDist x y else 0) *
        Real.krawtchoukEval (Real.sqrt 5) n j (hammingDist x y) := by
  classical
  by_cases hj : n < j
  · refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    have hdist_le : hammingDist x y ≤ n := by
      simpa using hammingDist_le_card_fintype (x := x) (y := y)
    rw [Real.krawtchoukEval_eq_zero_of_lt _ hdist_le hj, mul_zero]
  · -- Step 1: Expand each pairwise Krawtchouk summand over `j`-subsets `S ⊆ Fin n`.
    have hterm : ∀ x y : Fin n → ZMod 5,
        (if IsConfusableWord x y then ((Real.sqrt 5 - 1) / 2) ^ hammingDist x y else 0) *
            Real.krawtchoukEval (Real.sqrt 5) n j (hammingDist x y) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
            ∏ i : Fin n, (if i ∈ S then lovaszOrthoKernel (x i) (y i)
              else lovaszKernel (x i) (y i)) := fun x y ↦ by
      let bx : Fin n → Bool := fun i ↦ decide (x i ≠ y i)
      have hbx : (Finset.univ.filter fun a : Fin n ↦ bx a = true).card = hammingDist x y := by
        simp [bx, hammingDist]
      rw [← prod_lovaszKernel_eq x y,
        Real.krawtchoukEval_eq_sum_powersetCard (Real.sqrt 5) j (hammingDist x y) bx hbx,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      conv_rhs => rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i ∈ S)]
      conv_lhs =>
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i ∈ S)
          (f := fun i ↦ lovaszKernel (x i) (y i))]
      have hp_S :
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ S), lovaszKernel (x i) (y i)) *
            (∏ i ∈ S, if bx i then (-1 : ℝ) else Real.sqrt 5 - 1) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ S), lovaszOrthoKernel (x i) (y i) := by
        have hS_eq : Finset.univ.filter (fun i : Fin n ↦ i ∈ S) = S := by ext i; simp
        rw [hS_eq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [lovaszOrthoKernel_eq_lovaszKernel_mul]
        dsimp [bx]
        by_cases hxy : x i = y i <;> simp [hxy]
      have hp_compl :
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ∈ S),
            (if i ∈ S then lovaszOrthoKernel (x i) (y i) else lovaszKernel (x i) (y i)) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ∈ S), lovaszKernel (x i) (y i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have hp_in :
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ S),
            (if i ∈ S then lovaszOrthoKernel (x i) (y i) else lovaszKernel (x i) (y i)) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ S), lovaszOrthoKernel (x i) (y i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hp_in, hp_compl, ← hp_S]
      ring
    -- Step 2: Swap summation order and apply the positive-semidefinite Fourier sum of squares.
    simp_rw [hterm]
    have hswap :
        ∑ x ∈ C, ∑ y ∈ C, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
            ∏ i : Fin n, (if i ∈ S then lovaszOrthoKernel (x i) (y i)
              else lovaszKernel (x i) (y i)) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
            ∑ x ∈ C, ∑ y ∈ C, ∏ i : Fin n, (if i ∈ S then lovaszOrthoKernel (x i) (y i)
              else lovaszKernel (x i) (y i)) := by
      rw [Finset.sum_comm]
      calc
        ∑ y ∈ C, ∑ x ∈ C, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
            ∏ i : Fin n, (if i ∈ S then lovaszOrthoKernel (x i) (y i)
              else lovaszKernel (x i) (y i))
            = ∑ y ∈ C, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ x ∈ C,
                ∏ i : Fin n, (if i ∈ S then lovaszOrthoKernel (x i) (y i)
                  else lovaszKernel (x i) (y i)) :=
              Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
        _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ y ∈ C, ∑ x ∈ C,
              ∏ i : Fin n, (if i ∈ S then lovaszOrthoKernel (x i) (y i)
                else lovaszKernel (x i) (y i)) := Finset.sum_comm
        _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ x ∈ C, ∑ y ∈ C,
              ∏ i : Fin n, (if i ∈ S then lovaszOrthoKernel (x i) (y i)
                else lovaszKernel (x i) (y i)) :=
              Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_nonneg fun S _ ↦ ?_
    have hpos := sum_sum_prod_kernel_eq_sum_sq C (fun i ↦ decide (i ∈ S))
    have hpos_nn : 0 ≤ ∑ m : Fin n → Fin 4,
        (∏ i : Fin n, coordWeight (decide (i ∈ S)) (m i)) *
          (∑ x ∈ C, ∏ i : Fin n, coordFeature (decide (i ∈ S)) (m i) (x i)) ^ 2 :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (Finset.prod_nonneg fun i _ ↦ coordWeight_nonneg _ _) (sq_nonneg _)
    rw [← hpos] at hpos_nn
    simpa using hpos_nn

end CosineAndPositivity

/-! ### 3. Finite-Length and Asymptotic Confusable LP1 Bounds -/

section ConfusableLPBound

/-- **Finite-length confusable LP bound on $C_5^n$**: if `c : Fin (n + 1) → ℝ` has `0 < c 0`,
`∀ j, 0 ≤ c j`, and `∑ j, c j * K_j^{(√5, n)}(w) ≤ 0` for all `d ≤ w ≤ n`, then every code
`C : Finset (Fin n → ZMod 5)` whose distinct confusable pairs have Hamming distance at least `d`
satisfies `(C.card : ℝ) ≤ (√5) ^ n * (f 0 / c 0)`. -/
theorem card_le_of_confusable_krawtchouk_lp {n : ℕ} (d : ℕ) (C : Finset (Fin n → ZMod 5))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → IsConfusableWord x y → d ≤ hammingDist x y)
    {c : Fin (n + 1) → ℝ} (hc0 : 0 < c 0) (hc_nn : ∀ j, 0 ≤ c j)
    (hc_le : ∀ w : ℕ, d ≤ w → w ≤ n →
      ∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Real.sqrt 5) n j.val w ≤ 0) :
    (C.card : ℝ) ≤
      Real.sqrt 5 ^ n *
        ((∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Real.sqrt 5) n j.val 0) / c 0) := by
  let f : ℕ → ℝ := fun w ↦ ∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Real.sqrt 5) n j.val w
  have hf0_nn : 0 ≤ f 0 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_nn j) <| by
      rw [Real.krawtchoukEval_zero_wt]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_sqrt_five_sub_one _)
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · rw [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (div_nonneg hf0_nn hc0.le)
  · let wgt : (Fin n → ZMod 5) → (Fin n → ZMod 5) → ℝ := fun x y ↦
      if IsConfusableWord x y then ((Real.sqrt 5 - 1) / 2) ^ hammingDist x y else 0
    have hwgt_nn : ∀ x y, 0 ≤ wgt x y := fun x y ↦ by
      dsimp [wgt]
      split_ifs
      · exact pow_nonneg (div_nonneg zero_le_sqrt_five_sub_one (by norm_num)) _
      · exact le_rfl
    -- Step 1: Lower-bound the weighted LP sum by `c 0 * (|C|^2 / (√5)^n)`.
    have hlower :
        c 0 * ((C.card : ℝ) ^ 2 / Real.sqrt 5 ^ n) ≤
          ∑ x ∈ C, ∑ y ∈ C, wgt x y * f (hammingDist x y) := by
      have hswap : ∑ x ∈ C, ∑ y ∈ C, wgt x y * f (hammingDist x y) =
          ∑ j : Fin (n + 1),
            c j * ∑ x ∈ C, ∑ y ∈ C,
              wgt x y * Real.krawtchoukEval (Real.sqrt 5) n j.val (hammingDist x y) := by
        dsimp [f]
        calc
          ∑ x ∈ C, ∑ y ∈ C, wgt x y *
              ∑ j : Fin (n + 1),
                c j * Real.krawtchoukEval (Real.sqrt 5) n j.val (hammingDist x y)
              = ∑ x ∈ C, ∑ y ∈ C, ∑ j : Fin (n + 1),
                  c j *
                    (wgt x y * Real.krawtchoukEval (Real.sqrt 5) n j.val (hammingDist x y)) := by
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ x ∈ C, ∑ j : Fin (n + 1), ∑ y ∈ C,
                c j * (wgt x y * Real.krawtchoukEval (Real.sqrt 5) n j.val (hammingDist x y)) :=
                Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          _ = ∑ j : Fin (n + 1), ∑ x ∈ C, ∑ y ∈ C,
                c j * (wgt x y * Real.krawtchoukEval (Real.sqrt 5) n j.val (hammingDist x y)) :=
                Finset.sum_comm
          _ = ∑ j : Fin (n + 1),
                c j * ∑ x ∈ C, ∑ y ∈ C,
                  wgt x y * Real.krawtchoukEval (Real.sqrt 5) n j.val (hammingDist x y) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have h0_le : c 0 * ((C.card : ℝ) ^ 2 / Real.sqrt 5 ^ n) ≤
          c 0 * ∑ x ∈ C, ∑ y ∈ C,
            wgt x y * Real.krawtchoukEval (Real.sqrt 5) n (0 : Fin (n + 1)).val
              (hammingDist x y) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0.le
        simp_rw [Fin.val_zero, Real.krawtchoukEval_zero_deg, mul_one, wgt, ← prod_lovaszKernel_eq]
        exact card_sq_div_sqrt5_le_sum_lovaszKernel C
      refine h0_le.trans (Finset.single_le_sum
        (f := fun j : Fin (n + 1) ↦ c j * ∑ x ∈ C, ∑ y ∈ C,
          wgt x y * Real.krawtchoukEval (Real.sqrt 5) n j.val (hammingDist x y))
        (fun j _ ↦ mul_nonneg (hc_nn j) (krawtchouk_sqrt5_positivity C j.val))
        (Finset.mem_univ 0))
    -- Step 2: Upper-bound the weighted LP sum by `|C| * f 0` and divide by `|C| * c 0 > 0`.
    have hupper : ∑ x ∈ C, ∑ y ∈ C, wgt x y * f (hammingDist x y) ≤ (C.card : ℝ) * f 0 := by
      have hrow : ∀ x ∈ C, ∑ y ∈ C, wgt x y * f (hammingDist x y) ≤ f 0 := fun x hx ↦ by
        rw [← Finset.add_sum_erase C _ hx, hammingDist_self]
        have hdiag : wgt x x * f 0 = f 0 := by simp [wgt]
        rw [hdiag]
        refine add_le_of_nonpos_right (Finset.sum_nonpos fun y hy ↦ ?_)
        have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        have hyC : y ∈ C := (Finset.mem_erase.mp hy).2
        by_cases hconf : IsConfusableWord x y
        · have hdist_le : hammingDist x y ≤ n := by
            simpa using hammingDist_le_card_fintype (x := x) (y := y)
          exact mul_nonpos_of_nonneg_of_nonpos (hwgt_nn x y)
            (hc_le (hammingDist x y) (hC x hx y hyC hne hconf) hdist_le)
        · dsimp [wgt]; rw [ite_eq_right hconf, zero_mul]
      calc
        ∑ x ∈ C, ∑ y ∈ C, wgt x y * f (hammingDist x y) ≤ ∑ _x ∈ C, f 0 := Finset.sum_le_sum hrow
        _ = (C.card : ℝ) * f 0 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_ne.card_pos
    have hsqrt_pos : 0 < Real.sqrt 5 ^ n := by positivity
    have h1 : (C.card : ℝ) ^ 2 / Real.sqrt 5 ^ n ≤ (C.card : ℝ) * (f 0 / c 0) := by
      rw [mul_div_assoc', le_div_iff₀ hc0]
      linarith [hlower.trans hupper]
    have h2 : (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) * (Real.sqrt 5 ^ n * (f 0 / c 0)) := by
      rw [div_le_iff₀ hsqrt_pos] at h1
      linarith
    nlinarith

private lemma logb_five_eq_half_logb_sqrt_five (x : ℝ) :
    Real.logb 5 x = (1 / 2 : ℝ) * Real.logb (Real.sqrt 5) x := by
  have h5_eq : (5 : ℝ) = Real.sqrt 5 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  rw [Real.logb, Real.logb]
  nth_rw 1 [h5_eq]
  rw [Real.log_pow]; push_cast; ring

private lemma logb_five_sqrt_five_pow (n : ℕ) :
    Real.logb 5 (Real.sqrt 5 ^ n) = (n : ℝ) / 2 := by
  have h1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [logb_five_eq_half_logb_sqrt_five, Real.logb_pow, Real.logb_self_eq_one h1]
  ring

private lemma cullina_dalai_polyanskiy_rate_bound_interior
    (C : ∀ n : ℕ, Finset (Fin n → ZMod 5)) {δ' : ℝ}
    (hδ'_pos : 0 < δ') (hδ'_lt : δ' < (Real.sqrt 5 - 1) / Real.sqrt 5)
    (hdist' : ∀ᶠ n in Filter.atTop, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → IsConfusableWord x y →
      δ' * (n : ℝ) ≤ (hammingDist x y : ℝ))
    {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ n in Filter.atTop,
      Real.logb 5 ((C n).card : ℝ) / (n : ℝ) ≤
        1 / 2 + (1 / 2) * Real.lp1Bound (Real.sqrt 5) δ' + ε' := by
  have hq2 : (2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hq1 : 1 < Real.sqrt 5 := by linarith
  have h5_gt1 : (1 : ℝ) < 5 := by norm_num
  filter_upwards [Filter.eventually_ge_atTop 1, hdist',
    Real.exists_krawtchouk_lp1_asymptotic hq2 hδ'_pos hδ'_lt (2 * ε') (by positivity)] with
    n hn hdn hpoly
  obtain ⟨c, hc0, hc_nn, hc_le, hrate⟩ := hpoly
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hC0 : (C n).card = 0
  · simp only [hC0, Nat.cast_zero, Real.logb_zero, zero_div]
    have hlp_nn := Real.lp1Bound_nonneg hq1 ⟨hδ'_pos.le, hδ'_lt.le⟩
    linarith
  · have hC_pos : 0 < (C n).card := Nat.pos_of_ne_zero hC0
    have hcard_le := card_le_of_confusable_krawtchouk_lp (Nat.ceil (δ' * (n : ℝ))) (C n)
      (fun x hx y hy hxy hconf ↦ Nat.ceil_le.mpr (hdn x hx y hy hxy hconf))
      hc0 hc_nn (fun w hdw hwn ↦ hc_le w ((Nat.le_ceil _).trans (by exact_mod_cast hdw)) hwn)
    have hlog := Real.logb_le_logb_of_le h5_gt1 (by exact_mod_cast hC_pos) hcard_le
    have hf0_pos : 0 <
        (∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Real.sqrt 5) n j.val 0) / c 0 := by
      have hf0_ge : 0 < ∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Real.sqrt 5) n j.val 0 := by
        calc
          (0 : ℝ) < c 0 * Real.krawtchoukEval (Real.sqrt 5) n (0 : Fin (n + 1)).val 0 := by
            simpa using hc0
          _ ≤ ∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Real.sqrt 5) n j.val 0 :=
            Finset.single_le_sum
              (f := fun j : Fin (n + 1) ↦ c j * Real.krawtchoukEval (Real.sqrt 5) n j.val 0)
              (fun j _ ↦ mul_nonneg (hc_nn j) (by rw [Real.krawtchoukEval_zero_wt]; positivity))
              (Finset.mem_univ 0)
      exact div_pos hf0_ge hc0
    rw [Real.logb_mul (by positivity) hf0_pos.ne', logb_five_sqrt_five_pow] at hlog
    nth_rw 2 [logb_five_eq_half_logb_sqrt_five] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hn0.le
    rw [add_div, show (n : ℝ) / 2 / (n : ℝ) = 1 / 2 by field_simp [hn0.ne'],
      show (1 / 2 : ℝ) * Real.logb (Real.sqrt 5)
          ((∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Real.sqrt 5) n j.val 0) / c 0) /
          (n : ℝ) =
        (1 / 2 : ℝ) * (Real.logb (Real.sqrt 5)
          ((∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Real.sqrt 5) n j.val 0) / c 0) /
          (n : ℝ)) by ring] at hdiv
    linarith

/-- **Cullina–Dalai–Polyanskiy rate bound for confusable codes on $C_5^n$**: for every
`δ ∈ [0, (√5 - 1) / √5]` and every family `C : ∀ n, Finset (Fin n → ZMod 5)` eventually having
`δ * n ≤ hammingDist x y` on all distinct confusable pairs `x, y ∈ C n`,
`logb 5 (C n).card / n ≤ 1 / 2 + (1 / 2) * Real.lp1Bound (√5) δ + ε` for every `ε > 0`. -/
theorem cullina_dalai_polyanskiy_rate_bound {δ : ℝ}
    (hδ : δ ∈ Set.Icc 0 ((Real.sqrt 5 - 1) / Real.sqrt 5))
    (C : ∀ n : ℕ, Finset (Fin n → ZMod 5))
    (hdist : ∀ᶠ n in Filter.atTop,
      ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → IsConfusableWord x y → δ * (n : ℝ) ≤ (hammingDist x y : ℝ)) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      Real.logb 5 ((C n).card : ℝ) / (n : ℝ) ≤
        1 / 2 + (1 / 2) * Real.lp1Bound (Real.sqrt 5) δ + ε := by
  have hq2 : (2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hq1 : 1 < Real.sqrt 5 := by linarith
  have h5_gt1 : (1 : ℝ) < 5 := by norm_num
  intro ε hε
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
  · -- Step 1: Endpoint `δ = 0`, where `lp1Bound (√5) 0 = 1` and `|C n| ≤ 5 ^ n`.
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.lp1Bound_zero hq1]
    by_cases hC0 : (C n).card = 0
    · simp only [hC0, Nat.cast_zero, Real.logb_zero, zero_div]; linarith
    · have hC_pos : 0 < (C n).card := Nat.pos_of_ne_zero hC0
      have hC_le : ((C n).card : ℝ) ≤ (5 : ℝ) ^ n := by
        exact_mod_cast (Finset.card_le_univ (C n)).trans_eq (by simp)
      have hlog := Real.logb_le_logb_of_le h5_gt1 (by exact_mod_cast hC_pos) hC_le
      rw [Real.logb_pow, Real.logb_self_eq_one h5_gt1, mul_one] at hlog
      have hrate : Real.logb 5 ((C n).card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hlog
      linarith
  · rcases eq_or_lt_of_le hδ.2 with hδ_eq | hδ_lt
    · -- Step 2: Plotkin endpoint `δ = (√5 - 1) / √5`, approximated from the interior by continuity.
      have hcont : ContinuousAt (Real.lp1Bound (Real.sqrt 5)) ((Real.sqrt 5 - 1) / Real.sqrt 5) :=
        (Real.lp1Bound_continuous (Real.sqrt 5)).continuousAt
      obtain ⟨η, hη_pos, hη_spec⟩ := Metric.continuousAt_iff.mp hcont ε hε
      set thresh : ℝ := (Real.sqrt 5 - 1) / Real.sqrt 5
      have hthresh_pos : 0 < thresh := div_pos (sub_pos.mpr hq1) (by positivity)
      set δ' : ℝ := max (thresh / 2) (thresh - η / 2)
      have hδ'_pos : 0 < δ' := lt_max_of_lt_left (half_pos hthresh_pos)
      have hδ'_lt : δ' < thresh := max_lt (half_lt_self hthresh_pos) (by linarith)
      have hdist_lp : dist δ' thresh < η := by
        rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
        have : thresh - η / 2 ≤ δ' := le_max_right _ _
        linarith
      have hlp_lt : Real.lp1Bound (Real.sqrt 5) δ' < ε := by
        have hd := hη_spec hdist_lp
        rw [Real.lp1Bound_plotkinThreshold hq1.le, Real.dist_eq, sub_zero, abs_lt] at hd
        exact hd.2
      have hdist' : ∀ᶠ n in Filter.atTop, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → IsConfusableWord x y →
          δ' * (n : ℝ) ≤ (hammingDist x y : ℝ) := by
        filter_upwards [hdist] with n hn x hx y hy hxy hconf
        have h1 := hn x hx y hy hxy hconf
        have hδ'_le : δ' ≤ δ := hδ'_lt.le.trans hδ_eq.symm.le
        exact (mul_le_mul_of_nonneg_right hδ'_le (Nat.cast_nonneg n)).trans h1
      filter_upwards [cullina_dalai_polyanskiy_rate_bound_interior C hδ'_pos hδ'_lt hdist'
        (by positivity : 0 < ε / 2)] with n hn
      rw [hδ_eq, Real.lp1Bound_plotkinThreshold hq1.le]
      linarith
    · -- Step 3: Open interior `0 < δ < (√5 - 1) / √5`.
      exact cullina_dalai_polyanskiy_rate_bound_interior C hδ_pos hδ_lt hdist hε

end ConfusableLPBound

/-! ### 4. Shannon $C_5$ Length-`2` Pentagon Code and Tightness Witnesses -/

section Witnesses

/-- Shannon's optimal length-`2` zero-error pentagon code `{00, 12, 24, 31, 43} ⊆ Fin 2 → ZMod 5`
of cardinality `5`. -/
@[expose]
def shannonPentagonCode : Finset (Fin 2 → ZMod 5) :=
  (Finset.univ : Finset (ZMod 5)).image fun k i ↦ if i = 0 then k else 2 * k

/-- Definitional expansion of `PaperLib.Typewriter5.shannonPentagonCode`. -/
theorem shannonPentagonCode_def :
    shannonPentagonCode =
      (Finset.univ : Finset (ZMod 5)).image fun k i ↦ if i = 0 then k else 2 * k :=
  rfl

/-- Membership characterization for `PaperLib.Typewriter5.shannonPentagonCode`. -/
theorem mem_shannonPentagonCode_iff {x : Fin 2 → ZMod 5} :
    x ∈ shannonPentagonCode ↔ ∃ k : ZMod 5, x = fun i ↦ if i = 0 then k else 2 * k := by
  simp [shannonPentagonCode_def, eq_comm]

/-- `shannonPentagonCode` has cardinality `5`. -/
@[simp, grind =]
theorem shannonPentagonCode_card : shannonPentagonCode.card = 5 := by
  rw [shannonPentagonCode_def, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    have h0 := congrFun h 0
    simpa using h0

/-- No two distinct codewords in `shannonPentagonCode` are confusable in $C_5^2$. -/
theorem not_isConfusableWord_shannonPentagonCode :
    ∀ x ∈ shannonPentagonCode, ∀ y ∈ shannonPentagonCode, x ≠ y → ¬ IsConfusableWord x y := by
  intro x hx y hy hxy hconf
  rw [mem_shannonPentagonCode_iff] at hx hy
  rcases hx with ⟨k₁, rfl⟩
  rcases hy with ⟨k₂, rfl⟩
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hxy (by subst h; rfl)
  have hc0 : IsConfusable k₁ k₂ := by simpa using hconf 0
  have hc1 : IsConfusable (2 * k₁) (2 * k₂) := by simpa using hconf 1
  revert k₁ k₂ hk_ne hc0 hc1
  decide

private theorem shannonPentagonCode_tight_witness :
    ((shannonPentagonCode.card : ℝ) ^ 2 / Real.sqrt 5 ^ 2 =
        ∑ x ∈ shannonPentagonCode, ∑ y ∈ shannonPentagonCode,
          ∏ i : Fin 2, lovaszKernel (x i) (y i)) ∧
      ((shannonPentagonCode.card : ℝ) =
        Real.sqrt 5 ^ 2 *
          ((∑ j : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) j *
            Real.krawtchoukEval (Real.sqrt 5) 2 j.val 0) / (![1, 0, 0] : Fin 3 → ℝ) 0)) ∧
      Real.logb 5 (shannonPentagonCode.card : ℝ) / 2 = 1 / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum :
      ∑ x ∈ shannonPentagonCode, ∑ y ∈ shannonPentagonCode,
          ∏ i : Fin 2, lovaszKernel (x i) (y i) = 5 := by
    have hdiag : ∀ x ∈ shannonPentagonCode,
        (∑ y ∈ shannonPentagonCode, ∏ i : Fin 2, lovaszKernel (x i) (y i)) = 1 := fun x hx ↦ by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y hy hyx
        rw [prod_lovaszKernel_eq,
          ite_eq_right (not_isConfusableWord_shannonPentagonCode x hx y hy hyx.symm)]
      · intro hnot; exact absurd hx hnot
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one,
      shannonPentagonCode_card]; norm_num
  have hlog : Real.logb 5 (shannonPentagonCode.card : ℝ) / 2 = 1 / 2 := by
    rw [shannonPentagonCode_card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  refine ⟨?_, ?_, hlog⟩
  · rw [shannonPentagonCode_card, h5, hsum]; norm_num
  · rw [shannonPentagonCode_card, h5]
    simp [Fin.sum_univ_three]

private theorem cullina_dalai_polyanskiy_shannon_witness :
    let shannonBlock : ∀ n : ℕ, Finset (Fin n → ZMod 5) := fun n ↦
      (Finset.univ : Finset (Fin (n / 2) → ZMod 5)).image fun a i ↦
        if h : i.val / 2 < n / 2 then
          if i.val % 2 = 0 then a ⟨i.val / 2, h⟩ else 2 * a ⟨i.val / 2, h⟩
        else 0
    (∀ n : ℕ, (shannonBlock n).card = 5 ^ (n / 2)) ∧
      (∀ n : ℕ, ∀ x ∈ shannonBlock n, ∀ y ∈ shannonBlock n, x ≠ y → ¬ IsConfusableWord x y) ∧
      (∀ ε > 0, ∀ᶠ n in Filter.atTop,
        Real.logb 5 ((shannonBlock n).card : ℝ) / (n : ℝ) ≤
          1 / 2 + (1 / 2) * Real.lp1Bound (Real.sqrt 5) ((Real.sqrt 5 - 1) / Real.sqrt 5) + ε) := by
  let encode : ∀ n : ℕ, (Fin (n / 2) → ZMod 5) → (Fin n → ZMod 5) := fun n a i ↦
    if h : i.val / 2 < n / 2 then
      if i.val % 2 = 0 then a ⟨i.val / 2, h⟩ else 2 * a ⟨i.val / 2, h⟩
    else 0
  have henc_inj : ∀ n : ℕ, Function.Injective (encode n) := fun n a b hab ↦ by
    ext q
    have hq := congrFun hab ⟨2 * q.val, by omega⟩
    simpa [encode, show (2 * q.val) / 2 = q.val by omega, q.isLt,
      show (2 * q.val) % 2 = 0 by omega] using hq
  let shannonBlock : ∀ n : ℕ, Finset (Fin n → ZMod 5) := fun n ↦
    (Finset.univ : Finset (Fin (n / 2) → ZMod 5)).image (encode n)
  have hcard : ∀ n : ℕ, (shannonBlock n).card = 5 ^ (n / 2) := fun n ↦ by
    rw [Finset.card_image_of_injective _ (henc_inj n), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hno_conf :
      ∀ n : ℕ, ∀ x ∈ shannonBlock n, ∀ y ∈ shannonBlock n, x ≠ y → ¬ IsConfusableWord x y := by
    intro n x hx y hy hxy hconf
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (congrArg (encode n) h)
    obtain ⟨q, hq⟩ : ∃ q : Fin (n / 2), a q ≠ b q := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    let i₀ : Fin n := ⟨2 * q.val, by omega⟩
    let i₁ : Fin n := ⟨2 * q.val + 1, by omega⟩
    let u : Fin 2 → ZMod 5 := fun j ↦ if j = 0 then a q else 2 * a q
    let v : Fin 2 → ZMod 5 := fun j ↦ if j = 0 then b q else 2 * b q
    refine not_isConfusableWord_shannonPentagonCode u
      (by rw [mem_shannonPentagonCode_iff]; exact ⟨a q, rfl⟩) v
      (by rw [mem_shannonPentagonCode_iff]; exact ⟨b q, rfl⟩)
      (fun h ↦ hq (by simpa [u, v] using congrFun h 0)) ((isConfusableWord_iff u v).mpr fun j ↦ ?_)
    fin_cases j
    · simpa [u, v, encode, show i₀.val / 2 = q.val by dsimp [i₀]; omega, q.isLt,
        show i₀.val % 2 = 0 by dsimp [i₀]; omega] using (isConfusableWord_iff _ _).mp hconf i₀
    · simpa [u, v, encode, show i₁.val / 2 = q.val by dsimp [i₁]; omega, q.isLt,
        show i₁.val % 2 = 1 by dsimp [i₁]; omega] using (isConfusableWord_iff _ _).mp hconf i₁
  refine ⟨hcard, hno_conf, cullina_dalai_polyanskiy_rate_bound ⟨?_, le_rfl⟩ shannonBlock ?_⟩
  · exact div_nonneg zero_le_sqrt_five_sub_one (Real.sqrt_nonneg 5)
  · exact Filter.Eventually.of_forall fun n x hx y hy hxy hconf ↦
      absurd hconf (hno_conf n x hx y hy hxy)

end Witnesses

end PaperLib.Typewriter5
