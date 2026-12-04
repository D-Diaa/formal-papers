/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Quasianalytic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Algebraic Closure and Cube-Preserving Maps in Generalized Quasianalytic Classes

Develops the basic algebraic, overconvergence, localization, and cube-preserving map API for any
generalized quasianalytic class `C : Real.FunctionFamily` satisfying `Real.IsQuasianalyticClass C`.

## Main declarations

* `Real.IsQuasianalyticClass.smooth`, `.overconverge`, `.const`, `.proj`, `.add`, `.mul`,
  `.partialDeriv`, `.comp`, `.inv`, `.ift`, `.quasianalytic`: direct field accessors.
* `Real.IsQuasianalyticClass.neg`, `.sub`, `.smul`, `.pow`, `.sum`, `.prod`, `.of_mvPolynomial`,
  `.comp_coord`, `.comp_scale`, `.translate_scale`: derived closure properties including
  overconvergence-based translation and scaling at arbitrary points of `Real.unitCube n`.
* `Real.IsQuasianalyticMap`: cube-preserving maps `φ : (Fin n → ℝ) → (Fin k → ℝ)` whose
  coordinate functions belong to `C n`, together with composition, smoothness, scaling,
  permutation, blow-up, and power-sign constructors.
-/

@[expose] public section

namespace Real

/-! ### 1. Accessors and Derived Algebraic Closure for `IsQuasianalyticClass` -/

namespace IsQuasianalyticClass

variable {C : Real.FunctionFamily}

/-- Smoothness on an open neighborhood of `Real.unitCube n`. -/
theorem smooth (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) :
    ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ ContDiffOn ℝ ⊤ f U :=
  (isQuasianalyticClass_iff.mp hC).1 n f hf

/-- Overconvergence / boundary dilation beyond `Real.unitCube n`. -/
theorem overconverge (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) :
    ∃ ρ > (1 : ℝ), (fun x ↦ f (fun i ↦ ρ * x i)) ∈ C n :=
  (isQuasianalyticClass_iff.mp hC).2.1 n f hf

/-- Constant functions belong to `C n`. -/
theorem const (hC : IsQuasianalyticClass C) (n : ℕ) (c : ℝ) :
    (fun _ : Fin n → ℝ ↦ c) ∈ C n :=
  (isQuasianalyticClass_iff.mp hC).2.2.1.1 n c

/-- Coordinate projections belong to `C n`. -/
theorem proj (hC : IsQuasianalyticClass C) {n : ℕ} (i : Fin n) :
    (fun x : Fin n → ℝ ↦ x i) ∈ C n :=
  (isQuasianalyticClass_iff.mp hC).2.2.1.2.1 n i

/-- Pointwise addition preserves `C n`. -/
theorem add (hC : IsQuasianalyticClass C) {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : f ∈ C n) (hg : g ∈ C n) : (fun x ↦ f x + g x) ∈ C n :=
  (isQuasianalyticClass_iff.mp hC).2.2.1.2.2.1 n f g hf hg

/-- Pointwise multiplication preserves `C n`. -/
theorem mul (hC : IsQuasianalyticClass C) {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : f ∈ C n) (hg : g ∈ C n) : (fun x ↦ f x * g x) ∈ C n :=
  (isQuasianalyticClass_iff.mp hC).2.2.1.2.2.2 n f g hf hg

/-- Coordinate partial derivatives preserve `C n`. -/
theorem partialDeriv (hC : IsQuasianalyticClass C) {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ C n) : Real.partialDeriv i f ∈ C n :=
  (isQuasianalyticClass_iff.mp hC).2.2.2.1 n i f hf

/-- Cube-preserving composition preserves `C`. -/
theorem comp (hC : IsQuasianalyticClass C) {n k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {g : Fin k → (Fin n → ℝ) → ℝ} (hf : f ∈ C k) (hg : ∀ j, g j ∈ C n)
    (hmaps : ∀ x ∈ Real.unitCube n, (fun j ↦ g j x) ∈ Real.unitCube k) :
    (fun x ↦ f (fun j ↦ g j x)) ∈ C n :=
  (isQuasianalyticClass_iff.mp hC).2.2.2.2.1 n k f g hf hg hmaps

/-- Reciprocals of functions nonvanishing on `Real.unitCube n` belong to `C n`. -/
theorem inv (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n)
    (hne : ∀ x ∈ Real.unitCube n, f x ≠ 0) : (fun x ↦ (f x)⁻¹) ∈ C n :=
  (isQuasianalyticClass_iff.mp hC).2.2.2.2.2.1.1 n f hf hne

/-- Implicit function theorem in `C`. -/
theorem ift (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : f ∈ C (n + 1))
    (hf0 : f 0 = 0) (hpd : Real.partialDeriv (Fin.last n) f 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ h ∈ C n, h 0 = 0 ∧ (∀ x ∈ Real.unitCube n, |h x| ≤ 1) ∧
      ∀ x ∈ Real.unitCube n, f (Fin.snoc (fun i ↦ r * x i) (h x)) = 0 :=
  (isQuasianalyticClass_iff.mp hC).2.2.2.2.2.1.2 n f hf hf0 hpd

/-- Quasianalytic uniqueness at every point of `Real.unitCube n`. -/
theorem quasianalytic (hC : IsQuasianalyticClass C) {n : ℕ} {a : Fin n → ℝ}
    (ha : a ∈ Real.unitCube n) {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n)
    (hT : Real.formalTaylorAt a f = 0) : ∀ x ∈ Real.unitCube n, f x = 0 :=
  (isQuasianalyticClass_iff.mp hC).2.2.2.2.2.2 n a ha f hf hT

/-- Scalar multiplication preserves `C n`. -/
theorem smul (hC : IsQuasianalyticClass C) {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) :
    (fun x ↦ c * f x) ∈ C n :=
  hC.mul (hC.const n c) hf

/-- Pointwise negation preserves `C n`. -/
theorem neg (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) :
    (fun x ↦ -f x) ∈ C n := by
  have h : (fun x ↦ -f x) = (fun x ↦ (-1 : ℝ) * f x) := by ext x; ring
  rw [h]; exact hC.smul (-1 : ℝ) hf

/-- Pointwise subtraction preserves `C n`. -/
theorem sub (hC : IsQuasianalyticClass C) {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : f ∈ C n) (hg : g ∈ C n) : (fun x ↦ f x - g x) ∈ C n := by
  have h : (fun x ↦ f x - g x) = (fun x ↦ f x + -g x) := by ext x; ring
  rw [h]; exact hC.add hf (hC.neg hg)

/-- Natural-number powers preserve `C n`. -/
theorem pow (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) (k : ℕ) :
    (fun x ↦ (f x) ^ k) ∈ C n := by
  induction k with
  | zero => simpa using hC.const n 1
  | succ k ih =>
    convert hC.mul ih hf using 1
    ext x; rw [pow_succ]

/-- Finite sums preserve `C n`. -/
theorem finset_sum (hC : IsQuasianalyticClass C) {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, f i ∈ C n) :
    (fun x ↦ ∑ i ∈ s, f i x) ∈ C n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC.const n 0
  | @insert a s has ih =>
    have ha : f a ∈ C n := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, f i ∈ C n := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert hC.add ha (ih hs) using 1
    ext x; rw [Finset.sum_insert has]

/-- Finite products preserve `C n`. -/
theorem finset_prod (hC : IsQuasianalyticClass C) {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, f i ∈ C n) :
    (fun x ↦ ∏ i ∈ s, f i x) ∈ C n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC.const n 1
  | @insert a s has ih =>
    have ha : f a ∈ C n := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, f i ∈ C n := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert hC.mul ha (ih hs) using 1
    ext x; rw [Finset.prod_insert has]

/-- Multivariate polynomial evaluations belong to `C n`. -/
theorem of_mvPolynomial (hC : IsQuasianalyticClass C) {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    (fun x ↦ MvPolynomial.eval x P) ∈ C n := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hC.const n c
  | add p q hp hq =>
    convert hC.add hp hq using 1
    ext x; simp
  | mul_X p i hp =>
    convert hC.mul hp (hC.proj i) using 1
    ext x; simp

/-- Monomials `x ↦ ∏ i, (x i) ^ (α i)` belong to `C n`. -/
theorem monomial (hC : IsQuasianalyticClass C) {n : ℕ} (α : Fin n → ℕ) :
    (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (x i) ^ (α i)) ∈ C n :=
  hC.finset_prod Finset.univ fun i _ ↦ hC.pow (hC.proj i) (α i)

/-- Precomposition with any coordinate map `σ : Fin k → Fin n` preserves `C`. -/
theorem comp_coord (hC : IsQuasianalyticClass C) {n k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : f ∈ C k) (σ : Fin k → Fin n) : (fun x : Fin n → ℝ ↦ f (x ∘ σ)) ∈ C n :=
  hC.comp hf (fun j ↦ hC.proj (σ j)) fun _ hx ↦
    Real.mem_unitCube_iff.mpr fun j ↦ Real.mem_unitCube_iff.mp hx (σ j)

/-- Shrinking by any `r ∈ [-1, 1]` preserves `C n`. -/
theorem comp_scale (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ C n) {r : ℝ} (hr : |r| ≤ 1) : (fun x : Fin n → ℝ ↦ f (fun i ↦ r * x i)) ∈ C n := by
  refine hC.comp hf (fun j ↦ hC.smul r (hC.proj j)) fun x hx ↦ ?_
  rw [Real.mem_unitCube_iff]
  intro j
  have hxj : |x j| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx j)
  exact abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg (x j)])

/-- Iterated partial derivatives preserve `C n`. -/
theorem iterate_partialDeriv (hC : IsQuasianalyticClass C) {n : ℕ} (i : Fin n) (k : ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) : (Real.partialDeriv i)^[k] f ∈ C n := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hC.partialDeriv i ih

/-- Multi-index iterated partial derivatives preserve `C n`. -/
theorem iteratedPartialDeriv (hC : IsQuasianalyticClass C) {n : ℕ} (m : Fin n →₀ ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) : Real.iteratedPartialDeriv m f ∈ C n := by
  rw [Real.iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin n)) (g : (Fin n → ℝ) → ℝ), g ∈ C n →
      l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) g ∈ C n := by
    intro l g hg
    induction l generalizing g with
    | nil => exact hg
    | cons a t ih =>
      simp only [List.foldl_cons]
      exact ih _ (hC.iterate_partialDeriv a (m a) hg)
  exact hfold (List.finRange n) f hf

/-- Localization at any point `a ∈ Real.unitCube n` via overconvergence: there exists `ε ∈ (0, 1]`
such that `x ↦ f (fun i ↦ a i + ε * x i)` belongs to `C n`. -/
theorem exists_translate_scale (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ C n) {a : Fin n → ℝ} (ha : a ∈ Real.unitCube n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ (fun x : Fin n → ℝ ↦ f (fun i ↦ a i + ε * x i)) ∈ C n := by
  obtain ⟨ρ, hρ, hfρ⟩ := hC.overconverge hf
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  let ε : ℝ := min 1 (ρ - 1)
  have hε_pos : 0 < ε := lt_min zero_lt_one (sub_pos.mpr hρ)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_leρ : ε ≤ ρ - 1 := min_le_right _ _
  refine ⟨ε, hε_pos, hε_le1, ?_⟩
  let g : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ ρ⁻¹ * (a j + ε * x j)
  have hg : ∀ j, g j ∈ C n := fun j ↦
    hC.smul ρ⁻¹ (hC.add (hC.const n (a j)) (hC.smul ε (hC.proj j)))
  have hmaps : ∀ x ∈ Real.unitCube n, (fun j ↦ g j x) ∈ Real.unitCube n := fun x hx ↦ by
    rw [Real.mem_unitCube_iff]
    intro j
    have haj : |a j| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp ha j)
    have hxj : |x j| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx j)
    have hnum : |a j + ε * x j| ≤ ρ := by
      calc |a j + ε * x j| ≤ |a j| + |ε * x j| := abs_add_le _ _
        _ = |a j| + ε * |x j| := by rw [abs_mul, abs_of_pos hε_pos]
        _ ≤ 1 + ε * 1 := by nlinarith [abs_nonneg (x j)]
        _ ≤ ρ := by linarith
    refine abs_le.mp ?_
    dsimp only [g]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos), inv_mul_le_iff₀ hρ_pos, mul_one]
    exact hnum
  have hcomp := hC.comp hfρ hg hmaps
  convert hcomp using 1
  ext x; congr 1; ext j; dsimp only [g]
  rw [mul_inv_cancel_left₀ hρ_pos.ne']

/-- Overconvergent composition with a map whose image lies in `[-ρ, ρ]^k` where `ρ > 1` is an
overconvergence radius of `f`: in particular, if `g` maps `unitCube n` into `[-ρ, ρ]^k` and
`f (ρ • ·) ∈ C k`, then `f ∘ g ∈ C n`. -/
theorem comp_of_overconverge (hC : IsQuasianalyticClass C) {n k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hfρ : (fun y ↦ f (fun j ↦ ρ * y j)) ∈ C k)
    {g : Fin k → (Fin n → ℝ) → ℝ} (hg : ∀ j, g j ∈ C n)
    (hbd : ∀ x ∈ Real.unitCube n, ∀ j, |g j x| ≤ ρ) :
    (fun x ↦ f (fun j ↦ g j x)) ∈ C n := by
  have hcomp := hC.comp hfρ (fun j ↦ hC.smul ρ⁻¹ (hg j)) fun x hx ↦ by
    rw [Real.mem_unitCube_iff]
    intro j
    refine abs_le.mp ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ, mul_one]
    exact hbd x hx j
  convert hcomp using 1
  ext x; congr 1; ext j
  rw [mul_inv_cancel_left₀ hρ.ne']

/-- Any finite family `f : Fin s → (Fin n → ℝ) → ℝ` in `C n` admits a common localization radius
`ε ∈ (0, 1]` at any `a ∈ Real.unitCube n` such that `x ↦ f r (a + ε • x) ∈ C n` for all `r`. -/
theorem exists_common_translate_scale (hC : IsQuasianalyticClass C) {n s : ℕ}
    {f : Fin s → (Fin n → ℝ) → ℝ} (hf : ∀ r, f r ∈ C n) {a : Fin n → ℝ}
    (ha : a ∈ Real.unitCube n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ r, (fun x : Fin n → ℝ ↦ f r (fun i ↦ a i + ε * x i)) ∈ C n := by
  choose ε₀ hε₀_pos hε₀_le hfε using fun r ↦ hC.exists_translate_scale (hf r) ha
  by_cases hs : s = 0
  · subst hs
    exact ⟨1, zero_lt_one, le_rfl, fun r ↦ r.elim0⟩
  · have hne : (Finset.univ : Finset (Fin s)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hs⟩, Finset.mem_univ _⟩
    let ε : ℝ := (Finset.univ : Finset (Fin s)).inf' hne ε₀
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun r _ ↦ hε₀_pos r
    have hε_le : ∀ r, ε ≤ ε₀ r := fun r ↦ Finset.inf'_le ε₀ (Finset.mem_univ r)
    have hε_le1 : ε ≤ 1 := (hε_le ⟨0, Nat.pos_of_ne_zero hs⟩).trans (hε₀_le _)
    refine ⟨ε, hε_pos, hε_le1, fun r ↦ ?_⟩
    have hratio_le : |ε / ε₀ r| ≤ 1 := by
      rw [abs_of_pos (div_pos hε_pos (hε₀_pos r)), div_le_one (hε₀_pos r)]
      exact hε_le r
    have hsc := hC.comp_scale (hfε r) hratio_le
    convert hsc using 1
    ext x; congr 1; ext i
    have hne0 : ε₀ r ≠ 0 := (hε₀_pos r).ne'
    field_simp [hne0]

/-- Every `f ∈ C n` is continuous on `Real.unitCube n` (and on an open neighborhood of it). -/
theorem continuousOn_unitCube (hC : IsQuasianalyticClass C) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ C n) : ContinuousOn f (Real.unitCube n) := by
  obtain ⟨U, _, hsub, hcd⟩ := hC.smooth hf
  exact hcd.continuousOn.mono hsub

/-- Zero-cube membership: `0 ∈ Real.unitCube n`. -/
theorem zero_mem_unitCube (n : ℕ) : (0 : Fin n → ℝ) ∈ Real.unitCube n :=
  Real.mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- If `f ∈ C n` vanishes on `Metric.ball a δ` for some `a ∈ Real.unitCube n` and `δ > 0`, then
`f` vanishes on all of `Real.unitCube n`. -/
theorem eqOn_zero_of_ball (hC : IsQuasianalyticClass C) {n : ℕ} {a : Fin n → ℝ}
    (ha : a ∈ Real.unitCube n) {δ : ℝ} (hδ : 0 < δ) {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n)
    (hzero : ∀ x ∈ Metric.ball a δ, f x = 0) : ∀ x ∈ Real.unitCube n, f x = 0 := by
  have hT : Real.formalTaylorAt a f = 0 := by
    rw [formalTaylorAt_eq_zero_iff]
    intro m
    have hfold : ∀ (l : List (Fin n)) (g : (Fin n → ℝ) → ℝ),
        (∀ x ∈ Metric.ball a δ, g x = 0) →
        ∀ x ∈ Metric.ball a δ, l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) g x = 0 := by
      intro l g hg
      induction l generalizing g with
      | nil => exact hg
      | cons i t ih =>
        simp only [List.foldl_cons]
        apply ih
        have hiter : ∀ k : ℕ, ∀ x ∈ Metric.ball a δ, (Real.partialDeriv i)^[k] g x = 0 := by
          intro k
          induction k with
          | zero => exact hg
          | succ k ihk =>
            intro x hx
            rw [Function.iterate_succ_apply', Real.partialDeriv_apply]
            have hcont : ContinuousAt (fun s : ℝ ↦ Function.update x i s) (x i) := by
              have hfun : (fun s : ℝ ↦ Function.update x i s) =
                  fun s : ℝ ↦ Function.update x i 0 + s • Pi.single i (1 : ℝ) := by
                ext s j
                by_cases hji : j = i
                · subst hji; simp
                · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
              rw [hfun]
              fun_prop
            have hmem : (fun s : ℝ ↦ Function.update x i s) (x i) ∈ Metric.ball a δ := by
              simpa [Function.update_eq_self] using hx
            have hev : (fun s : ℝ ↦ ((Real.partialDeriv i)^[k] g) (Function.update x i s))
                =ᶠ[nhds (x i)] (fun _ ↦ (0 : ℝ)) := by
              filter_upwards [hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem)] with s hs
              exact ihk _ hs
            rw [hev.deriv_eq, deriv_const]
        exact hiter (m i)
    rw [Real.iteratedPartialDeriv_def]
    exact hfold (List.finRange n) f hzero a (Metric.mem_ball_self hδ)
  exact hC.quasianalytic ha hf hT

/-- If `f, g ∈ C n` agree on `Real.unitCube n`, then they agree on an open neighborhood of
`Real.unitCube n`. -/
theorem exists_open_eqOn_of_eqOn_unitCube (hC : IsQuasianalyticClass C) {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) (hg : g ∈ C n)
    (heq : ∀ x ∈ Real.unitCube n, f x = g x) :
    ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ Set.EqOn f g U := by
  let h : (Fin n → ℝ) → ℝ := fun x ↦ f x - g x
  have hh : h ∈ C n := hC.sub hf hg
  obtain ⟨ρ, hρ, hhρ⟩ := hC.overconverge hh
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hball : ∀ x ∈ Metric.ball (0 : Fin n → ℝ) ρ⁻¹, h (fun i ↦ ρ * x i) = 0 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have hmem : (fun i ↦ ρ * x i) ∈ Real.unitCube n := by
      rw [Real.mem_unitCube_iff]
      intro i
      refine abs_le.mp ?_
      have hxi : |x i| < ρ⁻¹ := (norm_le_pi_norm x i).trans_lt hx
      rw [abs_mul, abs_of_pos hρ_pos]
      have hmul := mul_lt_mul_of_pos_left hxi hρ_pos
      rw [mul_inv_cancel₀ hρ_pos.ne'] at hmul
      exact hmul.le
    exact sub_eq_zero.mpr (heq _ hmem)
  have hzero := hC.eqOn_zero_of_ball (zero_mem_unitCube n) (inv_pos.mpr hρ_pos) hhρ hball
  let U : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-ρ) ρ
  refine ⟨U, isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo, fun x hx i _ ↦ ?_, fun x hx ↦ ?_⟩
  · have hxi := Real.mem_unitCube_iff.mp hx i
    exact ⟨by linarith, by linarith⟩
  · have hmem : (fun i ↦ ρ⁻¹ * x i) ∈ Real.unitCube n := by
      rw [Real.mem_unitCube_iff]
      intro i
      have hxi := hx i (Set.mem_univ i)
      refine abs_le.mp ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos), inv_mul_le_iff₀ hρ_pos, mul_one]
      exact (abs_lt.mpr hxi).le
    have h0 := hzero (fun i ↦ ρ⁻¹ * x i) hmem
    have hrx : (fun i ↦ ρ * (ρ⁻¹ * x i)) = x := funext fun i ↦ mul_inv_cancel_left₀ hρ_pos.ne' (x i)
    rw [hrx] at h0
    exact sub_eq_zero.mp h0

end IsQuasianalyticClass

/-! ### 2. Cube-Preserving Quasianalytic Maps -/

/-- A map `φ : (Fin n → ℝ) → (Fin k → ℝ)` is a *quasianalytic cube map* in `C` if each component
belongs to `C n` and `φ` maps `Real.unitCube n` into `Real.unitCube k`. -/
def IsQuasianalyticMap (C : Real.FunctionFamily) {n k : ℕ}
    (φ : (Fin n → ℝ) → (Fin k → ℝ)) : Prop :=
  (∀ j : Fin k, (fun x ↦ φ x j) ∈ C n) ∧ ∀ x ∈ Real.unitCube n, φ x ∈ Real.unitCube k

lemma isQuasianalyticMap_def (C : Real.FunctionFamily) {n k : ℕ}
    (φ : (Fin n → ℝ) → (Fin k → ℝ)) :
    IsQuasianalyticMap C φ =
      ((∀ j : Fin k, (fun x ↦ φ x j) ∈ C n) ∧ ∀ x ∈ Real.unitCube n, φ x ∈ Real.unitCube k) :=
  rfl

@[simp, grind =]
lemma isQuasianalyticMap_iff {C : Real.FunctionFamily} {n k : ℕ}
    {φ : (Fin n → ℝ) → (Fin k → ℝ)} :
    IsQuasianalyticMap C φ ↔
      (∀ j : Fin k, (fun x ↦ φ x j) ∈ C n) ∧ ∀ x ∈ Real.unitCube n, φ x ∈ Real.unitCube k :=
  Iff.rfl

namespace IsQuasianalyticMap

variable {C : Real.FunctionFamily}

/-- Identity map is a quasianalytic cube map. -/
theorem id (hC : IsQuasianalyticClass C) (n : ℕ) :
    IsQuasianalyticMap C (id : (Fin n → ℝ) → (Fin n → ℝ)) :=
  ⟨fun j ↦ hC.proj j, fun _ hx ↦ hx⟩

/-- Composition of quasianalytic cube maps is a quasianalytic cube map. -/
theorem comp (hC : IsQuasianalyticClass C) {n k m : ℕ}
    {ψ : (Fin k → ℝ) → (Fin m → ℝ)} {φ : (Fin n → ℝ) → (Fin k → ℝ)}
    (hψ : IsQuasianalyticMap C ψ) (hφ : IsQuasianalyticMap C φ) :
    IsQuasianalyticMap C (ψ ∘ φ) :=
  ⟨fun l ↦ hC.comp (hψ.1 l) hφ.1 hφ.2, fun x hx ↦ hψ.2 (φ x) (hφ.2 x hx)⟩

/-- Pulling back a function `f ∈ C k` along a quasianalytic cube map yields a function in `C n`. -/
theorem pullback (hC : IsQuasianalyticClass C) {n k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin k → ℝ)} (hf : f ∈ C k) (hφ : IsQuasianalyticMap C φ) :
    (fun x ↦ f (φ x)) ∈ C n :=
  hC.comp hf hφ.1 hφ.2

/-- Every quasianalytic cube map is `C^∞` on an open neighborhood of `Real.unitCube n`. -/
theorem smooth (hC : IsQuasianalyticClass C) {n k : ℕ} {φ : (Fin n → ℝ) → (Fin k → ℝ)}
    (hφ : IsQuasianalyticMap C φ) :
    ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ ContDiffOn ℝ ⊤ φ U := by
  choose U hU_open hU_sub hU_cd using fun j ↦ hC.smooth (hφ.1 j)
  refine ⟨⋂ j : Fin k, U j, isOpen_iInter_of_finite hU_open, Set.subset_iInter hU_sub, ?_⟩
  exact contDiffOn_pi.mpr fun j ↦ (hU_cd j).mono (Set.iInter_subset U j)

/-- Every quasianalytic cube map is continuous on `Real.unitCube n`. -/
theorem continuousOn (hC : IsQuasianalyticClass C) {n k : ℕ} {φ : (Fin n → ℝ) → (Fin k → ℝ)}
    (hφ : IsQuasianalyticMap C φ) : ContinuousOn φ (Real.unitCube n) := by
  obtain ⟨U, _, hsub, hcd⟩ := hφ.smooth hC
  exact hcd.continuousOn.mono hsub

/-- Uniform scaling `x ↦ r • x` with `|r| ≤ 1` is a quasianalytic cube map. -/
theorem scale (hC : IsQuasianalyticClass C) (n : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    IsQuasianalyticMap C (fun x : Fin n → ℝ ↦ fun i ↦ r * x i) := by
  refine ⟨fun j ↦ hC.smul r (hC.proj j), fun x hx ↦ ?_⟩
  rw [Real.mem_unitCube_iff]
  intro j
  have hxj : |x j| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx j)
  exact abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg (x j)])

/-- Coordinate map `x ↦ x ∘ σ` is a quasianalytic cube map. -/
theorem coord (hC : IsQuasianalyticClass C) {n k : ℕ} (σ : Fin k → Fin n) :
    IsQuasianalyticMap C (fun x : Fin n → ℝ ↦ x ∘ σ) :=
  ⟨fun j ↦ hC.proj (σ j), fun _ hx ↦
    Real.mem_unitCube_iff.mpr fun j ↦ Real.mem_unitCube_iff.mp hx (σ j)⟩

/-- Left blow-up map updating coordinate `j` to `x i * x j` is a quasianalytic cube map. -/
theorem blowup (hC : IsQuasianalyticClass C) {n : ℕ} (i j : Fin n) :
    IsQuasianalyticMap C (fun x : Fin n → ℝ ↦ Function.update x j (x i * x j)) := by
  refine ⟨fun l ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hlj : l = j
    · subst hlj
      simpa using hC.mul (hC.proj i) (hC.proj l)
    · simpa [Function.update_of_ne hlj] using hC.proj l
  · rw [Real.mem_unitCube_iff]
    intro l
    dsimp only
    by_cases hlj : l = j
    · subst hlj
      simp only [Function.update_self]
      have hxi : |x i| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx i)
      have hxl : |x l| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx l)
      exact abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg (x i), abs_nonneg (x l)])
    · rw [Function.update_of_ne hlj]
      exact Real.mem_unitCube_iff.mp hx l

/-- Power-sign substitution `x ↦ (fun i ↦ (if σ i then 1 else -1) * (x i) ^ d)` is a
quasianalytic cube map for every `d : ℕ` and `σ : Fin n → Bool`. -/
theorem powerSign (hC : IsQuasianalyticClass C) {n : ℕ} (d : ℕ) (σ : Fin n → Bool) :
    IsQuasianalyticMap C
      (fun x : Fin n → ℝ ↦ fun i ↦ (if σ i then (1 : ℝ) else -1) * (x i) ^ d) := by
  refine ⟨fun i ↦ hC.smul _ (hC.pow (hC.proj i) d), fun x hx ↦ ?_⟩
  rw [Real.mem_unitCube_iff]
  intro i
  have hxi : |x i| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx i)
  have hpow : |(x i) ^ d| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hxi
  have hsign : |(if σ i then (1 : ℝ) else -1)| = 1 := by cases σ i <;> norm_num
  exact abs_le.mp (by rw [abs_mul, hsign, one_mul]; exact hpow)

/-- Product of a quasianalytic cube map on `Fin n` with the identity on the last coordinate
`(x, t) ↦ Fin.snoc (φ x) t` is a quasianalytic cube map on `Fin (n + 1)`. -/
theorem snocId (hC : IsQuasianalyticClass C) {n : ℕ} {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsQuasianalyticMap C φ) :
    IsQuasianalyticMap C
      (fun z : Fin (n + 1) → ℝ ↦ Fin.snoc (φ (Fin.init z)) (z (Fin.last n))) := by
  refine ⟨fun k ↦ ?_, fun z hz ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa using hC.proj (Fin.last n)
    · convert hC.comp_coord (hφ.1 i) Fin.castSucc using 1
      ext x; dsimp only; rw [Fin.snoc_castSucc]; rfl
  · rw [Real.mem_unitCube_iff]
    have hinit : Fin.init z ∈ Real.unitCube n :=
      Real.mem_unitCube_iff.mpr fun i ↦ Real.mem_unitCube_iff.mp hz i.castSucc
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa using Real.mem_unitCube_iff.mp hz (Fin.last n)
    · simpa [Fin.snoc_castSucc] using Real.mem_unitCube_iff.mp (hφ.2 _ hinit) i

end IsQuasianalyticMap

end Real
