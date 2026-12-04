module

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous PSD and SOS Cones and Hurwitz–Reznick Arithmetic-Geometric Forms

This module develops homogeneous positive semidefinite (PSD) forms, homogeneous sum-of-squares
(SOS) forms over `ℝ`, and the constructive sum-of-squares decompositions of Hurwitz (1891,
*J. Reine Angew. Math.* 108:266--268) and Reznick (1987, *J. Reine Angew. Math.* 377:108--112,
Theorem 2.6) for arithmetic-geometric forms under standard Lean axioms:

1. **PSD forms (`IsPSDForm`, `psdFormCone`)**: conical/renaming closure and odd-degree vanishing.
2. **Homogeneous SOS forms (`IsSOSForm`, `sosFormCone`)**: conical/renaming/square-multiplier
   closure, bridges to `IsBoundedDegreeSOS`, `IsSumSq`, and `IsPSDForm`, and homogeneous reduction
   `isSOSForm_iff_isHomogeneous_and_isSumSq`.
3. **Hurwitz and Reznick arithmetic-geometric forms**: `hurwitzForm σ d` (`Fintype.card σ = 2 * d`)
   and `arithGeomForm d α` (`∑ i, α i = 2 * d`) satisfy `IsSOSForm d`.
4. **Binary quadratic witnesses**: `not_isPSDForm_X_zero_sq_sub_mul` and
   `isSOSForm_X_zero_sq_add_X_one_sq_sub_two_mul`.

## Main declarations

- `Optimization.SumOfSquares.IsPSDForm`, `Optimization.SumOfSquares.IsPSDForm.eq_zero_of_odd`,
  `Optimization.SumOfSquares.IsPSDForm.even_of_ne_zero`, `Optimization.SumOfSquares.psdFormCone`.
- `Optimization.SumOfSquares.IsSOSForm`, `Optimization.SumOfSquares.IsSOSForm.mul_sq`,
  `Optimization.SumOfSquares.isSOSForm_iff_isHomogeneous_and_isSumSq`,
  `Optimization.SumOfSquares.sosFormCone`, `Optimization.SumOfSquares.sosFormCone_le_psdFormCone`.
- `Optimization.SumOfSquares.hurwitzForm`, `Optimization.SumOfSquares.arithGeomForm`,
  `Optimization.SumOfSquares.isSOSForm_hurwitzForm`,
  `Optimization.SumOfSquares.isSOSForm_arithGeomForm`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_arithGeomForm`,
  `Optimization.SumOfSquares.isSumSq_arithGeomForm`,
  `Optimization.SumOfSquares.isPSDForm_arithGeomForm`.
- `Optimization.SumOfSquares.not_isPSDForm_X_zero_sq_sub_mul`,
  `Optimization.SumOfSquares.isSOSForm_X_zero_sq_add_X_one_sq_sub_two_mul`.
-/

public section

open MvPolynomial

namespace Optimization.SumOfSquares

/-! ### Positive semidefinite forms (`IsPSDForm` and `psdFormCone`) -/

section PSDForm

variable {σ : Type*}

/-- A real multivariate polynomial `f : MvPolynomial σ ℝ` is a *positive semidefinite (PSD) form*
of degree `d` if `f` is homogeneous of degree `d` and evaluates nonnegatively on `σ → ℝ`. -/
def IsPSDForm (d : ℕ) (f : MvPolynomial σ ℝ) : Prop :=
  f.IsHomogeneous d ∧ ∀ x : σ → ℝ, 0 ≤ eval x f

/-- Definitional formula for `Optimization.SumOfSquares.IsPSDForm`. -/
theorem isPSDForm_def (d : ℕ) (f : MvPolynomial σ ℝ) :
    IsPSDForm d f = (f.IsHomogeneous d ∧ ∀ x : σ → ℝ, 0 ≤ eval x f) := by rfl

@[simp, grind =] theorem isPSDForm_iff {d : ℕ} {f : MvPolynomial σ ℝ} :
    IsPSDForm d f ↔ f.IsHomogeneous d ∧ ∀ x : σ → ℝ, 0 ≤ eval x f := Iff.rfl

/-- Every positive semidefinite form of degree `d` is homogeneous of degree `d`. -/
theorem IsPSDForm.isHomogeneous {d : ℕ} {f : MvPolynomial σ ℝ} (hf : IsPSDForm d f) :
    f.IsHomogeneous d := hf.1

/-- Every positive semidefinite form evaluates nonnegatively at every real point. -/
theorem IsPSDForm.eval_nonneg {d : ℕ} {f : MvPolynomial σ ℝ} (hf : IsPSDForm d f)
    (x : σ → ℝ) : 0 ≤ eval x f := hf.2 x

/-- The zero polynomial is a positive semidefinite form of every degree `d`. -/
theorem isPSDForm_zero (d : ℕ) : IsPSDForm d (0 : MvPolynomial σ ℝ) :=
  ⟨isHomogeneous_zero σ ℝ d, fun _ ↦ by simp⟩

/-- Positive semidefinite forms of degree `d` are closed under addition. -/
theorem IsPSDForm.add {d : ℕ} {f g : MvPolynomial σ ℝ} (hf : IsPSDForm d f)
    (hg : IsPSDForm d g) : IsPSDForm d (f + g) :=
  ⟨hf.isHomogeneous.add hg.isHomogeneous, fun x ↦ by
    rw [map_add]; exact add_nonneg (hf.eval_nonneg x) (hg.eval_nonneg x)⟩

/-- Positive semidefinite forms of degree `d` are closed under nonnegative real scaling. -/
theorem IsPSDForm.smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : MvPolynomial σ ℝ}
    (hf : IsPSDForm d f) : IsPSDForm d (c • f) :=
  ⟨by rw [smul_eq_C_mul]; exact hf.isHomogeneous.C_mul c, fun x ↦ by
    rw [smul_eq_C_mul, map_mul, eval_C]; exact mul_nonneg hc (hf.eval_nonneg x)⟩

/-- Finite sums of positive semidefinite forms of degree `d` remain positive semidefinite forms of
degree `d`. -/
theorem IsPSDForm.sum {ι : Type*} {d : ℕ} {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, IsPSDForm d (f i)) : IsPSDForm d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isPSDForm_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Positive semidefinite forms of degree `d` are preserved by arbitrary variable renamings. -/
theorem IsPSDForm.rename {τ : Type*} (e : σ → τ) {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : IsPSDForm d f) : IsPSDForm d (MvPolynomial.rename e f) :=
  ⟨hf.isHomogeneous.rename_isHomogeneous, fun x ↦ by
    rw [eval_rename]; exact hf.eval_nonneg (x ∘ e)⟩

/-- Every positive semidefinite form of odd degree is identically zero. -/
theorem IsPSDForm.eq_zero_of_odd {d : ℕ} {f : MvPolynomial σ ℝ} (hf : IsPSDForm d f)
    (hd : Odd d) : f = 0 := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hpos : 0 ≤ eval x f := hf.eval_nonneg x
  have hneg : 0 ≤ eval ((-1 : ℝ) • x) f := hf.eval_nonneg ((-1 : ℝ) • x)
  rw [hf.isHomogeneous.eval_smul, hd.neg_one_pow] at hneg
  simp only [map_zero]; linarith

/-- Every nonzero positive semidefinite form has even degree. -/
theorem IsPSDForm.even_of_ne_zero {d : ℕ} {f : MvPolynomial σ ℝ} (hf : IsPSDForm d f)
    (hne : f ≠ 0) : Even d := by
  by_contra hodd
  exact hne (hf.eq_zero_of_odd (Nat.not_even_iff_odd.mp hodd))

/-- The pointed convex cone of positive semidefinite forms of degree `d` in `MvPolynomial σ ℝ`. -/
def psdFormCone (σ : Type*) (d : ℕ) : PointedCone ℝ (MvPolynomial σ ℝ) where
  carrier := {f | IsPSDForm d f}
  zero_mem' := isPSDForm_zero d
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c.2

@[simp] theorem mem_psdFormCone_iff {d : ℕ} {f : MvPolynomial σ ℝ} :
    f ∈ psdFormCone σ d ↔ IsPSDForm d f := Iff.rfl

end PSDForm

/-! ### Homogeneous sum-of-squares forms (`IsSOSForm` and `sosFormCone`) -/

section SOSForm

variable {σ : Type*}

/-- A real multivariate polynomial `f : MvPolynomial σ ℝ` is a *homogeneous sum-of-squares (SOS)
form* of half-degree `d` if it can be written as a finite sum `∑ j, h j ^ 2` of squares of
polynomials each homogeneous of degree `d`. -/
def IsSOSForm (d : ℕ) (f : MvPolynomial σ ℝ) : Prop :=
  ∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ), (∀ j, (h j).IsHomogeneous d) ∧ f = ∑ j, h j ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.IsSOSForm`. -/
theorem isSOSForm_def (d : ℕ) (f : MvPolynomial σ ℝ) :
    IsSOSForm d f =
      (∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
        (∀ j, (h j).IsHomogeneous d) ∧ f = ∑ j, h j ^ 2) := by rfl

@[simp, grind =] theorem isSOSForm_iff {d : ℕ} {f : MvPolynomial σ ℝ} :
    IsSOSForm d f ↔
      ∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
        (∀ j, (h j).IsHomogeneous d) ∧ f = ∑ j, h j ^ 2 := Iff.rfl

/-- The zero polynomial is a homogeneous sum-of-squares form of every half-degree `d`. -/
theorem isSOSForm_zero (d : ℕ) : IsSOSForm d (0 : MvPolynomial σ ℝ) :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- The square of any homogeneous polynomial of degree `d` satisfies `IsSOSForm d`. -/
theorem isSOSForm_sq {d : ℕ} {h : MvPolynomial σ ℝ} (hh : h.IsHomogeneous d) :
    IsSOSForm d (h ^ 2) :=
  ⟨1, fun _ ↦ h, fun _ ↦ hh, by simp⟩

/-- Homogeneous sum-of-squares forms of half-degree `d` are closed under addition. -/
theorem IsSOSForm.add {d : ℕ} {f g : MvPolynomial σ ℝ} (hf : IsSOSForm d f)
    (hg : IsSOSForm d g) : IsSOSForm d (f + g) := by
  obtain ⟨k₁, h₁, hd₁, rfl⟩ := hf
  obtain ⟨k₂, h₂, hd₂, rfl⟩ := hg
  refine ⟨k₁ + k₂, Fin.addCases h₁ h₂, fun j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [Fin.addCases_left] using hd₁ i
    · simpa only [Fin.addCases_right] using hd₂ i
  · rw [Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Homogeneous sum-of-squares forms of half-degree `d` are closed under nonnegative real
scaling. -/
theorem IsSOSForm.smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : MvPolynomial σ ℝ}
    (hf : IsSOSForm d f) : IsSOSForm d (c • f) := by
  obtain ⟨k, h, hd, rfl⟩ := hf
  refine ⟨k, fun j ↦ Real.sqrt c • h j, fun j ↦ ?_, ?_⟩
  · dsimp only; rw [smul_eq_C_mul]; exact (hd j).C_mul (Real.sqrt c)
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_pow, Real.sq_sqrt hc]

/-- Finite sums of homogeneous sum-of-squares forms of half-degree `d` remain homogeneous
sum-of-squares forms of half-degree `d`. -/
theorem IsSOSForm.sum {ι : Type*} {d : ℕ} {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, IsSOSForm d (f i)) : IsSOSForm d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSOSForm_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Homogeneous sum-of-squares forms of half-degree `d` are preserved by arbitrary variable
renamings. -/
theorem IsSOSForm.rename {τ : Type*} (e : σ → τ) {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : IsSOSForm d f) : IsSOSForm d (MvPolynomial.rename e f) := by
  obtain ⟨k, h, hd, rfl⟩ := hf
  exact ⟨k, fun j ↦ MvPolynomial.rename e (h j), fun j ↦ (hd j).rename_isHomogeneous,
    by simp only [map_sum, map_pow]⟩

/-- Multiplying a homogeneous sum-of-squares form of half-degree `d₁` by the square of a
homogeneous polynomial of degree `d₂` yields a homogeneous sum-of-squares form of half-degree
`d₁ + d₂`. -/
theorem IsSOSForm.mul_sq {d₁ d₂ : ℕ} {f g : MvPolynomial σ ℝ} (hf : IsSOSForm d₁ f)
    (hg : g.IsHomogeneous d₂) : IsSOSForm (d₁ + d₂) (f * g ^ 2) := by
  obtain ⟨k, h, hd, rfl⟩ := hf
  refine ⟨k, fun j ↦ h j * g, fun j ↦ (hd j).mul hg, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_pow (h j) g 2).symm

/-- Every homogeneous sum-of-squares form of half-degree `d` is homogeneous of degree `2 * d`. -/
theorem IsSOSForm.isHomogeneous {d : ℕ} {f : MvPolynomial σ ℝ} (hf : IsSOSForm d f) :
    f.IsHomogeneous (2 * d) := by
  obtain ⟨k, h, hd, rfl⟩ := hf
  refine MvPolynomial.IsHomogeneous.sum Finset.univ (fun j ↦ h j ^ 2) (2 * d) fun j _ ↦ ?_
  rw [mul_comm 2 d]; exact (hd j).pow 2

/-- Every homogeneous sum-of-squares form of half-degree `d` belongs to `IsBoundedDegreeSOS d`. -/
theorem IsSOSForm.isBoundedDegreeSOS {d : ℕ} {f : MvPolynomial σ ℝ} (hf : IsSOSForm d f) :
    IsBoundedDegreeSOS d f := by
  obtain ⟨k, h, hd, rfl⟩ := hf
  exact isBoundedDegreeSOS_iff.mpr ⟨k, h, fun j ↦ (hd j).totalDegree_le, rfl⟩

/-- Every homogeneous sum-of-squares form is a sum of squares (`IsSumSq`). -/
theorem IsSOSForm.isSumSq {d : ℕ} {f : MvPolynomial σ ℝ} (hf : IsSOSForm d f) :
    IsSumSq f := hf.isBoundedDegreeSOS.isSumSq

/-- Every homogeneous sum-of-squares form of half-degree `d` is a positive semidefinite form of
degree `2 * d`. -/
theorem IsSOSForm.isPSDForm {d : ℕ} {f : MvPolynomial σ ℝ} (hf : IsSOSForm d f) :
    IsPSDForm (2 * d) f := ⟨hf.isHomogeneous, hf.isBoundedDegreeSOS.eval_nonneg⟩

private lemma eq_zero_of_sum_sq_eq_zero {ι : Type*} {s : Finset ι}
    {h : ι → MvPolynomial σ ℝ} (hsum : ∑ j ∈ s, h j ^ 2 = 0) {j : ι} (hj : j ∈ s) :
    h j = 0 := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hev : ∑ i ∈ s, eval x (h i) ^ 2 = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg (eval x) hsum
  have hle : eval x (h j) ^ 2 ≤ ∑ i ∈ s, eval x (h i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (eval x (h i))) hj
  simpa only [map_zero, sq_eq_zero_iff] using le_antisymm (hle.trans_eq hev) (sq_nonneg _)

private lemma coeff_eq_zero_of_homogeneousComponent_eq_zero {i : ℕ} {p : MvPolynomial σ ℝ}
    (h0 : homogeneousComponent i p = 0) {u : σ →₀ ℕ} (hu : u.degree = i) :
    p.coeff u = 0 := by
  have hc : (homogeneousComponent i p).coeff u = 0 := by rw [h0]; rfl
  rwa [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd hu h] at hc

private lemma homogeneousComponent_sq_of_off_diag {m : ℕ} {p : MvPolynomial σ ℝ}
    (hoff : ∀ u v : σ →₀ ℕ, u.degree + v.degree = 2 * m →
      ¬ (u.degree = m ∧ v.degree = m) → p.coeff u * p.coeff v = 0) :
    homogeneousComponent (2 * m) (p ^ 2) = homogeneousComponent m p ^ 2 := by
  classical
  ext w
  rw [coeff_homogeneousComponent]
  split_ifs with hw
  · rw [sq, sq, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdeg : x.1.degree + x.2.degree = 2 * m := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hw]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2 h2'
    · rfl
    · omega
    · omega
    · rw [mul_zero]; exact hoff x.1 x.2 hdeg fun h ↦ h1 h.1
  · have hhom : (homogeneousComponent m p ^ 2).IsHomogeneous (2 * m) := by
      rw [mul_comm 2 m]; exact (homogeneousComponent_isHomogeneous m p).pow 2
    exact (hhom.coeff_eq_zero hw).symm

/-- **Homogeneous Sum-of-Squares Reduction**: a polynomial `f : MvPolynomial σ ℝ` belongs to
`IsSOSForm d` if and only if `f` is homogeneous of degree `2 * d` and `f` is a sum of squares in
`MvPolynomial σ ℝ`. -/
theorem isSOSForm_iff_isHomogeneous_and_isSumSq {d : ℕ} {f : MvPolynomial σ ℝ} :
    IsSOSForm d f ↔ f.IsHomogeneous (2 * d) ∧ IsSumSq f := by
  refine ⟨fun hf ↦ ⟨hf.isHomogeneous, hf.isSumSq⟩, fun ⟨hf_hom, hf_sos⟩ ↦ ?_⟩
  obtain ⟨D, hbd⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hf_sos
  obtain ⟨k, g, hg_deg, rfl⟩ := isBoundedDegreeSOS_iff.mp hbd
  have hvanish : ∀ m : ℕ, m ≠ d →
      (∀ i : Fin k, ∀ u v : σ →₀ ℕ, u.degree + v.degree = 2 * m →
        ¬ (u.degree = m ∧ v.degree = m) → (g i).coeff u * (g i).coeff v = 0) →
      ∀ j : Fin k, homogeneousComponent m (g j) = 0 := fun m hmd hoff j ↦ by
    have hcomp : homogeneousComponent (2 * m) (∑ i : Fin k, g i ^ 2) = 0 := by
      rw [homogeneousComponent_of_mem hf_hom, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [map_sum] at hcomp
    have hsum : ∑ i : Fin k, homogeneousComponent m (g i) ^ 2 = 0 := by
      rw [← hcomp]
      exact Finset.sum_congr rfl fun i _ ↦ (homogeneousComponent_sq_of_off_diag (hoff i)).symm
    exact eq_zero_of_sum_sq_eq_zero hsum (Finset.mem_univ j)
  have hlow : ∀ m < d, ∀ j : Fin k, homogeneousComponent m (g j) = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      exact fun hmd ↦ hvanish m (ne_of_lt hmd) fun i u v huv _ ↦ by
        by_cases hu : u.degree < m
        · rw [coeff_eq_zero_of_homogeneousComponent_eq_zero
            (ih u.degree hu (hu.trans hmd) i) rfl, zero_mul]
        · rw [coeff_eq_zero_of_homogeneousComponent_eq_zero
            (ih v.degree (by omega) ((by omega : v.degree < m).trans hmd) i) rfl, mul_zero]
  have hhigh_aux : ∀ t m : ℕ, D + 1 - m = t → d < m →
      ∀ j : Fin k, homogeneousComponent m (g j) = 0 := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro m ht hdm j
      by_cases hDm : D < m
      · exact homogeneousComponent_eq_zero _ _ ((hg_deg j).trans_lt hDm)
      · refine hvanish m (ne_of_gt hdm) (fun i u v huv _ ↦ ?_) j
        have hbig : ∀ r > m, homogeneousComponent r (g i) = 0 := fun r hr ↦
          if hDr : D < r then homogeneousComponent_eq_zero _ _ ((hg_deg i).trans_lt hDr)
          else ih (D + 1 - r) (by omega) r rfl (hdm.trans hr) i
        by_cases hu : m < u.degree
        · rw [coeff_eq_zero_of_homogeneousComponent_eq_zero (hbig u.degree hu) rfl, zero_mul]
        · rw [coeff_eq_zero_of_homogeneousComponent_eq_zero (hbig v.degree (by omega)) rfl,
            mul_zero]
  refine ⟨k, g, fun j ↦ ?_, rfl⟩
  have hgj_eq : g j = homogeneousComponent d (g j) := by
    conv_lhs => rw [← sum_homogeneousComponent (g j)]
    by_cases hd_lt : d < (g j).totalDegree + 1
    · refine Finset.sum_eq_single d (fun m _ hmd ↦ ?_)
        (fun hd_mem ↦ absurd (Finset.mem_range.mpr hd_lt) hd_mem)
      exact (lt_or_gt_of_ne hmd).elim (fun hlt ↦ hlow m hlt j)
        (fun hgt ↦ hhigh_aux (D + 1 - m) m rfl hgt j)
    · rw [Finset.sum_eq_zero fun m hm ↦ hlow m (by have := Finset.mem_range.mp hm; omega) j,
        homogeneousComponent_eq_zero _ _ (by omega)]
  exact hgj_eq ▸ homogeneousComponent_isHomogeneous d (g j)

/-- The pointed convex cone of homogeneous sum-of-squares forms of half-degree `d` in
`MvPolynomial σ ℝ`. -/
def sosFormCone (σ : Type*) (d : ℕ) : PointedCone ℝ (MvPolynomial σ ℝ) where
  carrier := {f | IsSOSForm d f}
  zero_mem' := isSOSForm_zero d
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c.2

@[simp] theorem mem_sosFormCone_iff {d : ℕ} {f : MvPolynomial σ ℝ} :
    f ∈ sosFormCone σ d ↔ IsSOSForm d f := Iff.rfl

/-- The homogeneous sum-of-squares cone of half-degree `d` is contained in the positive
semidefinite form cone of degree `2 * d`. -/
theorem sosFormCone_le_psdFormCone (σ : Type*) (d : ℕ) :
    (sosFormCone σ d : Set (MvPolynomial σ ℝ)) ⊆
      (psdFormCone σ (2 * d) : Set (MvPolynomial σ ℝ)) :=
  fun _ hf ↦ IsSOSForm.isPSDForm hf

end SOSForm

/-! ### Hurwitz and Reznick arithmetic-geometric forms -/

section ArithGeomForm

variable {σ : Type*}

/-- The *Hurwitz form* `∑ i : σ, X i ^ (2 * d) - C (2 * d) * ∏ i : σ, X i` associated to a finite
variable set `σ` and half-degree `d : ℕ`. -/
noncomputable def hurwitzForm (σ : Type*) [Fintype σ] (d : ℕ) : MvPolynomial σ ℝ :=
  ∑ i : σ, X i ^ (2 * d) - C (2 * d : ℝ) * ∏ i : σ, X i

/-- Definitional formula for `Optimization.SumOfSquares.hurwitzForm`. -/
theorem hurwitzForm_def (σ : Type*) [Fintype σ] (d : ℕ) :
    hurwitzForm σ d = ∑ i : σ, X i ^ (2 * d) - C (2 * d : ℝ) * ∏ i : σ, X i := by rfl

@[simp] theorem eval_hurwitzForm [Fintype σ] (d : ℕ) (x : σ → ℝ) :
    eval x (hurwitzForm σ d) = ∑ i : σ, x i ^ (2 * d) - (2 * d : ℝ) * ∏ i : σ, x i := by
  simp [hurwitzForm_def]

/-- When `Fintype.card σ = 2 * d`, `hurwitzForm σ d` is homogeneous of degree `2 * d`. -/
theorem isHomogeneous_hurwitzForm [Fintype σ] {d : ℕ} (hcard : Fintype.card σ = 2 * d) :
    (hurwitzForm σ d).IsHomogeneous (2 * d) := by
  rw [hurwitzForm_def]
  refine (MvPolynomial.IsHomogeneous.sum Finset.univ _ (2 * d)
    fun i _ ↦ isHomogeneous_X_pow i (2 * d)).sub (MvPolynomial.IsHomogeneous.C_mul ?_ (2 * d : ℝ))
  have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : σ ↦ (X i : MvPolynomial σ ℝ)) (fun _ ↦ 1) fun i _ ↦ isHomogeneous_X ℝ i
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] using hprod

/-- The *Reznick arithmetic-geometric form*
`∑ i : σ, C (α i : ℝ) * X i ^ (2 * d) - C (2 * d : ℝ) * ∏ i : σ, X i ^ α i` associated to a finite
variable set `σ`, half-degree `d : ℕ`, and exponent weight vector `α : σ → ℕ`. -/
noncomputable def arithGeomForm [Fintype σ] (d : ℕ) (α : σ → ℕ) : MvPolynomial σ ℝ :=
  ∑ i : σ, C (α i : ℝ) * X i ^ (2 * d) - C (2 * d : ℝ) * ∏ i : σ, X i ^ α i

/-- Definitional formula for `Optimization.SumOfSquares.arithGeomForm`. -/
theorem arithGeomForm_def [Fintype σ] (d : ℕ) (α : σ → ℕ) :
    arithGeomForm d α =
      ∑ i : σ, C (α i : ℝ) * X i ^ (2 * d) - C (2 * d : ℝ) * ∏ i : σ, X i ^ α i := by rfl

@[simp] theorem eval_arithGeomForm [Fintype σ] (d : ℕ) (α : σ → ℕ) (x : σ → ℝ) :
    eval x (arithGeomForm d α) =
      ∑ i : σ, (α i : ℝ) * x i ^ (2 * d) - (2 * d : ℝ) * ∏ i : σ, x i ^ α i := by
  simp [arithGeomForm_def]

/-- When `∑ i : σ, α i = 2 * d`, `arithGeomForm d α` is homogeneous of degree `2 * d`. -/
theorem isHomogeneous_arithGeomForm [Fintype σ] {d : ℕ} {α : σ → ℕ}
    (hα : ∑ i : σ, α i = 2 * d) : (arithGeomForm d α).IsHomogeneous (2 * d) := by
  rw [arithGeomForm_def]
  refine (MvPolynomial.IsHomogeneous.sum Finset.univ _ (2 * d)
    fun i _ ↦ isHomogeneous_C_mul_X_pow (α i : ℝ) i (2 * d)).sub
    (MvPolynomial.IsHomogeneous.C_mul ?_ (2 * d : ℝ))
  exact hα ▸ MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ X i ^ α i) α
    fun i _ ↦ isHomogeneous_X_pow i (α i)

private noncomputable def twoVarWeightedForm (p q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  C (p : ℝ) * X 0 ^ (2 * (p + q)) + C (q : ℝ) * X 1 ^ (2 * (p + q)) -
    C ((p + q : ℕ) : ℝ) * (X 0 ^ (2 * p) * X 1 ^ (2 * q))

private noncomputable def twoVarSummand (p q a b c : ℕ) : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ (a + c) * X 1 ^ ((q - 1 - b) + ((p - 1 - a) + b - c)) * (X 0 ^ 2 - X 1 ^ 2)

private lemma isHomogeneous_twoVarSummand {p q a b c : ℕ} (ha : a < p) (hb : b < q)
    (hc : c < (p - 1 - a) + b + 1) :
    (twoVarSummand p q a b c).IsHomogeneous (p + q) := by
  have hdeg : (a + c) + ((q - 1 - b) + ((p - 1 - a) + b - c)) + 2 = p + q := by omega
  rw [← hdeg]
  exact ((isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) (a + c)).mul
    (isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) _)).mul
    ((isHomogeneous_X_pow 0 2).sub (isHomogeneous_X_pow 1 2))

private lemma twoVarWeightedForm_eq_sum_sq (p q : ℕ) :
    twoVarWeightedForm p q =
      ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
        ∑ c ∈ Finset.range ((p - 1 - a) + b + 1), twoVarSummand p q a b c ^ 2 := by
  let u : MvPolynomial (Fin 2) ℝ := X 0 ^ 2
  let v : MvPolynomial (Fin 2) ℝ := X 1 ^ 2
  have hinner : ∀ a ∈ Finset.range p, ∀ b ∈ Finset.range q,
      ∑ c ∈ Finset.range ((p - 1 - a) + b + 1), twoVarSummand p q a b c ^ 2 =
        (u ^ (p + b) * v ^ (q - 1 - b) - u ^ a * v ^ ((p - 1 - a) + q)) * (u - v) := by
    intro a ha b hb
    have hap : a < p := Finset.mem_range.mp ha
    have hbq : b < q := Finset.mem_range.mp hb
    let N : ℕ := (p - 1 - a) + b + 1
    have hterm : ∀ c ∈ Finset.range N, twoVarSummand p q a b c ^ 2 =
        u ^ a * v ^ (q - 1 - b) * (u ^ c * v ^ (N - 1 - c)) * (u - v) ^ 2 := fun c _ ↦ by
      dsimp only [twoVarSummand, u, v, N]
      have hN1 : (p - 1 - a) + b + 1 - 1 - c = (p - 1 - a) + b - c := by omega
      rw [hN1, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (a + c) 2,
        mul_comm ((q - 1 - b) + ((p - 1 - a) + b - c)) 2, pow_mul, pow_mul, pow_add, pow_add]
      ring
    calc ∑ c ∈ Finset.range N, twoVarSummand p q a b c ^ 2
        = u ^ a * v ^ (q - 1 - b) *
            ((∑ c ∈ Finset.range N, u ^ c * v ^ (N - 1 - c)) * (u - v)) * (u - v) := by
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ = (u ^ (a + N) * v ^ (q - 1 - b) - u ^ a * v ^ ((q - 1 - b) + N)) * (u - v) := by
          rw [geom_sum₂_mul u v N, pow_add, pow_add]; ring
      _ = (u ^ (p + b) * v ^ (q - 1 - b) - u ^ a * v ^ ((p - 1 - a) + q)) * (u - v) := by
          rw [(show a + N = p + b by dsimp [N]; omega),
            (show (q - 1 - b) + N = (p - 1 - a) + q by dsimp [N]; omega)]
  have hb_eq : ∑ b ∈ Finset.range q, u ^ (p + b) * v ^ (q - 1 - b) * (u - v) =
      u ^ p * (u ^ q - v ^ q) := by
    rw [← geom_sum₂_mul u v q, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [pow_add]; ring
  have ha_eq : ∑ a ∈ Finset.range p, u ^ a * v ^ ((p - 1 - a) + q) * (u - v) =
      v ^ q * (u ^ p - v ^ p) := by
    rw [← geom_sum₂_mul u v p, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [pow_add]; ring
  have hsum_ab :
      (∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
        ∑ c ∈ Finset.range ((p - 1 - a) + b + 1), twoVarSummand p q a b c ^ 2) =
      (p : MvPolynomial (Fin 2) ℝ) * (u ^ p * (u ^ q - v ^ q)) -
        (q : MvPolynomial (Fin 2) ℝ) * (v ^ q * (u ^ p - v ^ p)) := by
    rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
      rw [hinner a ha b hb, sub_mul]]
    simp only [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hb_eq]
    · rw [Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ha_eq]
  rw [hsum_ab]
  dsimp only [twoVarWeightedForm, u, v]
  rw [map_natCast C p, map_natCast C q, map_natCast C (p + q), Nat.cast_add,
    pow_mul, pow_mul, pow_mul, pow_mul, pow_add u p q, pow_add v p q]
  ring

private lemma isSOSForm_twoVarWeightedForm (p q : ℕ) :
    IsSOSForm (p + q) (twoVarWeightedForm p q) := by
  rw [twoVarWeightedForm_eq_sum_sq p q]
  exact IsSOSForm.sum fun _ ha ↦ IsSOSForm.sum fun _ hb ↦ IsSOSForm.sum fun _ hc ↦
    isSOSForm_sq (isHomogeneous_twoVarSummand (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb) (Finset.mem_range.mp hc))

private lemma sum_univ_eq_add_erase₂ {M : Type*} [AddCommMonoid M] [Fintype σ] [DecidableEq σ]
    {i₁ i₂ : σ} (hne : i₁ ≠ i₂) (f : σ → M) :
    (∑ i : σ, f i) = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩), add_assoc]

private lemma prod_univ_eq_mul_erase₂ {M : Type*} [CommMonoid M] [Fintype σ] [DecidableEq σ]
    {i₁ i₂ : σ} (hne : i₁ ≠ i₂) (f : σ → M) :
    (∏ i : σ, f i) = f i₁ * f i₂ * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩), mul_assoc]

private lemma isSOSForm_arithGeomForm_two_mul [Fintype σ] {d : ℕ} :
    ∀ {β : σ → ℕ}, ∑ i : σ, β i = d → IsSOSForm d (arithGeomForm d (fun i ↦ 2 * β i)) := by
  classical
  suffices h : ∀ (n : ℕ) (β : σ → ℕ),
      (Finset.univ.filter fun i ↦ β i ≠ 0).card = n →
      ∑ i : σ, β i = d → IsSOSForm d (arithGeomForm d (fun i ↦ 2 * β i)) from
    fun {β} hβ ↦ h _ β rfl hβ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β hcard hsum
    by_cases hle : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
      · have hβ0 : ∀ i : σ, β i = 0 := fun i ↦ by
          by_contra hne
          exact Finset.card_eq_zero.mp hcard ▸ Finset.notMem_empty i <|
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hd0 : d = 0 := by rw [← hsum]; simp [hβ0]
        subst hd0
        simpa [arithGeomForm_def, hβ0] using isSOSForm_zero (σ := σ) 0
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
        have hβ_other : ∀ i : σ, i ≠ i₀ → β i = 0 := fun i hne ↦ by
          by_contra hbi
          have hmem : i ∈ Finset.univ.filter (fun j ↦ β j ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
          rw [hi₀, Finset.mem_singleton] at hmem
          exact hne hmem
        have hβ_i₀ : β i₀ = d := by
          rw [← hsum, Finset.sum_eq_single i₀ (fun i _ hi ↦ hβ_other i hi)
            (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        have hform0 : arithGeomForm d (fun i : σ ↦ 2 * β i) = 0 := by
          rw [arithGeomForm_def,
            Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hβ_other i hi])
              (fun h ↦ absurd (Finset.mem_univ i₀) h),
            Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [hβ_other i hi])
              (fun h ↦ absurd (Finset.mem_univ i₀) h),
            hβ_i₀, Nat.cast_mul, Nat.cast_ofNat, sub_self]
        rw [hform0]
        exact isSOSForm_zero d
    · have hgt1 : 1 < (Finset.univ.filter fun i ↦ β i ≠ 0).card := by omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt1
      let p : ℕ := β i₁
      let q : ℕ := β i₂
      have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi₁).2
      let R : Finset σ := (Finset.univ.erase i₁).erase i₂
      let merge (a b : σ) : σ → ℕ := fun i ↦ if i = a then p + q else if i = b then 0 else β i
      have hR_ne : ∀ i ∈ R, i ≠ i₁ ∧ i ≠ i₂ := fun i hi ↦
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩
      have hβ₁_R : ∀ i ∈ R, merge i₁ i₂ i = β i := fun i hi ↦ by
        obtain ⟨h1, h2⟩ := hR_ne i hi; simp [merge, h1, h2]
      have hβ₂_R : ∀ i ∈ R, merge i₂ i₁ i = β i := fun i hi ↦ by
        obtain ⟨h1, h2⟩ := hR_ne i hi; simp [merge, h1, h2]
      have hsum_R : p + q + ∑ i ∈ R, β i = d := by rw [← hsum, sum_univ_eq_add_erase₂ hne β]
      have hsum₁ : ∑ i : σ, merge i₁ i₂ i = d := by
        rw [sum_univ_eq_add_erase₂ hne, Finset.sum_congr rfl hβ₁_R]
        simp only [merge, ↓reduceIte, hne.symm, add_zero, hsum_R]
      have hsum₂ : ∑ i : σ, merge i₂ i₁ i = d := by
        rw [sum_univ_eq_add_erase₂ hne, Finset.sum_congr rfl hβ₂_R]
        simp only [merge, hne, ↓reduceIte, zero_add, hsum_R]
      have hcard_lt : ∀ {a b : σ}, a ≠ b → a ∈ Finset.univ.filter (fun i ↦ β i ≠ 0) →
          b ∈ Finset.univ.filter (fun i ↦ β i ≠ 0) →
          (Finset.univ.filter fun i ↦ merge a b i ≠ 0).card < n := fun {a b} hab ha hb ↦ by
        have hsub : (Finset.univ.filter fun i ↦ merge a b i ≠ 0) ⊆
            (Finset.univ.filter fun i ↦ β i ≠ 0).erase b := fun i hi ↦ by
          have hbi : merge a b i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hib : i ≠ b := by rintro rfl; simp [merge, hab.symm] at hbi
          refine Finset.mem_erase.mpr ⟨hib, ?_⟩
          by_cases hia : i = a
          · exact hia ▸ ha
          · simp only [merge, hia, hib, ↓reduceIte] at hbi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
        exact (Finset.card_le_card hsub).trans_lt (hcard ▸ Finset.card_erase_lt_of_mem hb)
      have hsos₁ := ih _ (hcard_lt hne hi₁ hi₂) _ rfl hsum₁
      have hsos₂ := ih _ (hcard_lt hne.symm hi₂ hi₁) _ rfl hsum₂
      let pairMap : Fin 2 → σ := ![i₁, i₂]
      let P : MvPolynomial σ ℝ := ∏ i ∈ R, X i ^ β i
      have hP_hom := MvPolynomial.IsHomogeneous.prod R (fun i ↦ (X i : MvPolynomial σ ℝ) ^ β i) β
        fun i _ ↦ isHomogeneous_X_pow i (β i)
      have hsos_rem :
          IsSOSForm d (MvPolynomial.rename pairMap (twoVarWeightedForm p q) * P ^ 2) :=
        hsum_R ▸ ((isSOSForm_twoVarWeightedForm p q).rename pairMap).mul_sq hP_hom
      have hP_sq : P ^ 2 = ∏ i ∈ R, (X i : MvPolynomial σ ℝ) ^ (2 * β i) := by
        dsimp only [P]; rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
      have hren_eq : MvPolynomial.rename pairMap (twoVarWeightedForm p q) =
          C (p : ℝ) * X i₁ ^ (2 * (p + q)) + C (q : ℝ) * X i₂ ^ (2 * (p + q)) -
            C ((p + q : ℕ) : ℝ) * (X i₁ ^ (2 * p) * X i₂ ^ (2 * q)) := by
        simp [twoVarWeightedForm, pairMap]
      let sReal : ℝ := (p : ℝ) + (q : ℝ)
      have hs_pos : 0 < sReal := by dsimp [sReal]; positivity
      have hsumR1 : (∑ i ∈ R, C ((2 * merge i₁ i₂ i : ℕ) : ℝ) * X i ^ (2 * d)) =
          ∑ i ∈ R, C ((2 * β i : ℕ) : ℝ) * X i ^ (2 * d) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hβ₁_R i hi]
      have hsumR2 : (∑ i ∈ R, C ((2 * merge i₂ i₁ i : ℕ) : ℝ) * X i ^ (2 * d)) =
          ∑ i ∈ R, C ((2 * β i : ℕ) : ℝ) * X i ^ (2 * d) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hβ₂_R i hi]
      have hprodR1 : (∏ i ∈ R, (X i : MvPolynomial σ ℝ) ^ (2 * merge i₁ i₂ i)) = P ^ 2 :=
        (Finset.prod_congr rfl fun i hi ↦ by rw [hβ₁_R i hi]).trans hP_sq.symm
      have hprodR2 : (∏ i ∈ R, (X i : MvPolynomial σ ℝ) ^ (2 * merge i₂ i₁ i)) = P ^ 2 :=
        (Finset.prod_congr rfl fun i hi ↦ by rw [hβ₂_R i hi]).trans hP_sq.symm
      have hscaled :
          sReal • arithGeomForm d (fun i ↦ 2 * β i) =
            (p : ℝ) • arithGeomForm d (fun i ↦ 2 * merge i₁ i₂ i) +
              (q : ℝ) • arithGeomForm d (fun i ↦ 2 * merge i₂ i₁ i) +
              (2 * d : ℝ) • (MvPolynomial.rename pairMap (twoVarWeightedForm p q) * P ^ 2) := by
        simp only [arithGeomForm_def, hren_eq]
        rw [sum_univ_eq_add_erase₂ hne, prod_univ_eq_mul_erase₂ hne,
          sum_univ_eq_add_erase₂ hne, prod_univ_eq_mul_erase₂ hne,
          sum_univ_eq_add_erase₂ hne, prod_univ_eq_mul_erase₂ hne,
          hsumR1, hsumR2, hprodR1, hprodR2, ← hP_sq]
        simp only [merge, hne, hne.symm, ↓reduceIte, mul_zero, pow_zero, mul_one, one_mul,
          Nat.cast_zero, map_zero, zero_mul, add_zero, zero_add]
        dsimp only [sReal, p, q]
        simp only [smul_eq_C_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, map_add, map_mul,
          map_ofNat]
        ring
      have hdecomp := congrArg (fun Q : MvPolynomial σ ℝ ↦ sReal⁻¹ • Q) hscaled
      simp only [inv_smul_smul₀ hs_pos.ne', smul_add, smul_smul, inv_mul_eq_div] at hdecomp
      rw [hdecomp]
      exact ((hsos₁.smul (div_nonneg (Nat.cast_nonneg p) hs_pos.le)).add
        (hsos₂.smul (div_nonneg (Nat.cast_nonneg q) hs_pos.le))).add
        (hsos_rem.smul (div_nonneg (by positivity) hs_pos.le))

private lemma card_fin_two_mul_filter_lt (d : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * d) ↦ j.1 < d).card = d := by
  let S₁ : Finset (Fin (2 * d)) := Finset.univ.filter fun j : Fin (2 * d) ↦ j.1 < d
  have hbij : S₁.card = (Finset.univ : Finset (Fin d)).card :=
    Finset.card_bij (fun (j : Fin (2 * d)) (hj : j ∈ S₁) ↦
        (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin d))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
  simpa only [Finset.card_fin] using hbij

private lemma card_fin_two_mul_filter_not_lt (d : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * d) ↦ ¬ j.1 < d).card = d := by
  have htot := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (2 * d))) (fun j : Fin (2 * d) ↦ j.1 < d) (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin,
    card_fin_two_mul_filter_lt d] at htot
  omega

private lemma arithGeomForm_two_indicator {d : ℕ} (P : Fin (2 * d) → Prop) [DecidablePred P] :
    arithGeomForm d (fun j : Fin (2 * d) ↦ 2 * if P j then 1 else 0) =
      C 2 * (∑ j ∈ Finset.univ.filter P, (X j : MvPolynomial (Fin (2 * d)) ℝ) ^ (2 * d)) -
        C (2 * d : ℝ) * (∏ j ∈ Finset.univ.filter P, (X j : MvPolynomial (Fin (2 * d)) ℝ)) ^ 2 := by
  rw [arithGeomForm_def, Finset.mul_sum]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,
      Finset.sum_congr rfl (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2] :
        ∀ j ∈ Finset.univ.filter P,
          C ((2 * if P j then 1 else 0 : ℕ) : ℝ) * (X j : MvPolynomial (Fin (2 * d)) ℝ) ^ (2 * d) =
            C 2 * X j ^ (2 * d)),
      Finset.sum_eq_zero (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2] :
        ∀ j ∈ Finset.univ.filter (fun j ↦ ¬ P j),
          C ((2 * if P j then 1 else 0 : ℕ) : ℝ) * (X j : MvPolynomial (Fin (2 * d)) ℝ) ^ (2 * d) =
            0), add_zero]
  · congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P, ← Finset.prod_pow,
      Finset.prod_congr rfl (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2] :
        ∀ j ∈ Finset.univ.filter P,
          (X j : MvPolynomial (Fin (2 * d)) ℝ) ^ (2 * if P j then 1 else 0) = X j ^ 2),
      Finset.prod_eq_one (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2] :
        ∀ j ∈ Finset.univ.filter (fun j ↦ ¬ P j),
          (X j : MvPolynomial (Fin (2 * d)) ℝ) ^ (2 * if P j then 1 else 0) = 1), mul_one]

private lemma isSOSForm_hurwitzForm_fin (d : ℕ) :
    IsSOSForm d (hurwitzForm (Fin (2 * d)) d) := by
  let S₁ : Finset (Fin (2 * d)) := Finset.univ.filter fun j : Fin (2 * d) ↦ j.1 < d
  let S₂ : Finset (Fin (2 * d)) := Finset.univ.filter fun j : Fin (2 * d) ↦ ¬ j.1 < d
  let β₁ : Fin (2 * d) → ℕ := fun j ↦ if j.1 < d then 1 else 0
  let β₂ : Fin (2 * d) → ℕ := fun j ↦ if ¬ j.1 < d then 1 else 0
  have hsum₁ : ∑ j : Fin (2 * d), β₁ j = d := by
    simp only [β₁, Finset.sum_boole, Nat.cast_id, card_fin_two_mul_filter_lt d]
  have hsum₂ : ∑ j : Fin (2 * d), β₂ j = d := by
    simp only [β₂, Finset.sum_boole, Nat.cast_id, card_fin_two_mul_filter_not_lt d]
  have hsos₁ := isSOSForm_arithGeomForm_two_mul hsum₁
  have hsos₂ := isSOSForm_arithGeomForm_two_mul hsum₂
  let P₁ : MvPolynomial (Fin (2 * d)) ℝ := ∏ j ∈ S₁, X j
  let P₂ : MvPolynomial (Fin (2 * d)) ℝ := ∏ j ∈ S₂, X j
  have hP₁_hom : P₁.IsHomogeneous d := by
    simpa only [S₁, Finset.sum_const, smul_eq_mul, mul_one, card_fin_two_mul_filter_lt d] using
      MvPolynomial.IsHomogeneous.prod S₁ (fun j ↦ (X j : MvPolynomial (Fin (2 * d)) ℝ))
        (fun _ ↦ 1) fun j _ ↦ isHomogeneous_X ℝ j
  have hP₂_hom : P₂.IsHomogeneous d := by
    simpa only [S₂, Finset.sum_const, smul_eq_mul, mul_one, card_fin_two_mul_filter_not_lt d] using
      MvPolynomial.IsHomogeneous.prod S₂ (fun j ↦ (X j : MvPolynomial (Fin (2 * d)) ℝ))
        (fun _ ↦ 1) fun j _ ↦ isHomogeneous_X ℝ j
  have hsos_diff : IsSOSForm d ((d : ℝ) • (P₁ - P₂) ^ 2) :=
    (isSOSForm_sq (hP₁_hom.sub hP₂_hom)).smul (Nat.cast_nonneg d)
  have htwo_smul :
      (2 : ℝ) • hurwitzForm (Fin (2 * d)) d =
        arithGeomForm d (fun j ↦ 2 * β₁ j) + arithGeomForm d (fun j ↦ 2 * β₂ j) +
          (2 : ℝ) • ((d : ℝ) • (P₁ - P₂) ^ 2) := by
    dsimp only [β₁, β₂, P₁, P₂, S₁, S₂]
    rw [hurwitzForm_def, arithGeomForm_two_indicator (fun j : Fin (2 * d) ↦ j.1 < d),
      arithGeomForm_two_indicator (fun j : Fin (2 * d) ↦ ¬ j.1 < d),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * d) ↦ j.1 < d)
        (fun j ↦ (X j : MvPolynomial (Fin (2 * d)) ℝ) ^ (2 * d)),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 * d) ↦ j.1 < d)
        (fun j ↦ (X j : MvPolynomial (Fin (2 * d)) ℝ))]
    simp only [smul_eq_C_mul, map_mul, map_ofNat]
    ring
  have hdecomp := congrArg (fun Q : MvPolynomial (Fin (2 * d)) ℝ ↦ (2 : ℝ)⁻¹ • Q) htwo_smul
  simp only [inv_smul_smul₀ (two_ne_zero' ℝ), smul_add] at hdecomp
  rw [hdecomp]
  exact ((hsos₁.smul (by norm_num)).add (hsos₂.smul (by norm_num))).add hsos_diff

/-- **Hurwitz's Sum-of-Squares Theorem**: for any finite index set `σ` of cardinality `2 * d`,
the Hurwitz form `hurwitzForm σ d` is a homogeneous sum of squares of half-degree `d`. -/
theorem isSOSForm_hurwitzForm [Fintype σ] {d : ℕ} (hcard : Fintype.card σ = 2 * d) :
    IsSOSForm d (hurwitzForm σ d) := by
  let e : Fin (2 * d) ≃ σ := (Fintype.equivFinOfCardEq hcard).symm
  have hren : MvPolynomial.rename e (hurwitzForm (Fin (2 * d)) d) = hurwitzForm σ d := by
    simp only [hurwitzForm_def, map_sub, map_sum, map_mul, map_prod, rename_C, rename_X, map_pow]
    rw [Equiv.sum_comp e (fun i ↦ (X i : MvPolynomial σ ℝ) ^ (2 * d)),
      Equiv.prod_comp e (fun i ↦ (X i : MvPolynomial σ ℝ))]
  rw [← hren]
  exact (isSOSForm_hurwitzForm_fin d).rename e

/-- **Reznick's Sum-of-Squares Theorem for Arithmetic-Geometric Forms**: for any finite index set
`σ`, any `d : ℕ`, and any exponent weight vector `α : σ → ℕ` satisfying `∑ i : σ, α i = 2 * d`,
the arithmetic-geometric form `arithGeomForm d α` is a homogeneous sum of squares of half-degree
`d`. -/
theorem isSOSForm_arithGeomForm [Fintype σ] {d : ℕ} {α : σ → ℕ}
    (hα : ∑ i : σ, α i = 2 * d) : IsSOSForm d (arithGeomForm d α) := by
  have hcard : Fintype.card (Σ i : σ, Fin (α i)) = 2 * d := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hα
  have hren :
      MvPolynomial.rename Sigma.fst (hurwitzForm (Σ i : σ, Fin (α i)) d) = arithGeomForm d α := by
    simp only [hurwitzForm_def, arithGeomForm_def, map_sub, map_sum, map_mul, map_prod, rename_C,
      rename_X, map_pow]
    congr 1
    · rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_natCast]
    · congr 1; rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hren]
  exact (isSOSForm_hurwitzForm hcard).rename Sigma.fst

/-- Every Reznick arithmetic-geometric form `arithGeomForm d α` with `∑ i : σ, α i = 2 * d` belongs
to `IsBoundedDegreeSOS d`. -/
theorem isBoundedDegreeSOS_arithGeomForm [Fintype σ] {d : ℕ} {α : σ → ℕ}
    (hα : ∑ i : σ, α i = 2 * d) : IsBoundedDegreeSOS d (arithGeomForm d α) :=
  (isSOSForm_arithGeomForm hα).isBoundedDegreeSOS

/-- Every Reznick arithmetic-geometric form `arithGeomForm d α` with `∑ i : σ, α i = 2 * d` is a
sum of squares (`IsSumSq`). -/
theorem isSumSq_arithGeomForm [Fintype σ] {d : ℕ} {α : σ → ℕ}
    (hα : ∑ i : σ, α i = 2 * d) : IsSumSq (arithGeomForm d α) :=
  (isSOSForm_arithGeomForm hα).isSumSq

/-- Every Reznick arithmetic-geometric form `arithGeomForm d α` with `∑ i : σ, α i = 2 * d` is a
positive semidefinite form of degree `2 * d`. -/
theorem isPSDForm_arithGeomForm [Fintype σ] {d : ℕ} {α : σ → ℕ}
    (hα : ∑ i : σ, α i = 2 * d) : IsPSDForm (2 * d) (arithGeomForm d α) :=
  (isSOSForm_arithGeomForm hα).isPSDForm

end ArithGeomForm

/-! ### Binary quadratic separation and Hurwitz witnesses -/

section Witnesses

/-- Negative separation witness on `Fin 2`: the homogeneous quadratic form `X 0 ^ 2 - X 0 * X 1`
is not positive semidefinite because it evaluates to `-1 < 0` at `![1, 2]`. -/
theorem not_isPSDForm_X_zero_sq_sub_mul :
    ¬ IsPSDForm 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - X 0 * X 1) := by
  intro h
  have hev := h.eval_nonneg ![1, 2]
  simp only [map_sub, map_pow, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hev
  norm_num at hev

/-- Positive Hurwitz witness on `Fin 2`: the binary quadratic form
`X 0 ^ 2 + X 1 ^ 2 - C 2 * (X 0 * X 1)` satisfies `IsSOSForm 1`. -/
theorem isSOSForm_X_zero_sq_add_X_one_sq_sub_two_mul :
    IsSOSForm 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2 - C 2 * (X 0 * X 1)) := by
  have heq : hurwitzForm (Fin 2) 1 =
      (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2 - C 2 * (X 0 * X 1) := by
    rw [hurwitzForm_def, Fin.sum_univ_two, Fin.prod_univ_two]; norm_num
  rw [← heq]
  exact isSOSForm_hurwitzForm (by simp)

end Witnesses

end Optimization.SumOfSquares
