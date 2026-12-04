module

public import PaperLib.LinearAlgebra.SesquilinearForm.OddUnitaryGroup.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Odd Hyperbolic Unitary Groups and Elementary Root Transvections

This module develops Petrov's hyperbolic spaces `ℍ^m ⊕ V₀`, odd hyperbolic unitary groups
`U_{2m}(R, L₀)`, $BC_m$ elementary root transvections, and the odd elementary hyperbolic unitary
group `EU_{2m}(R, L₀)`:

1. **Standard hyperbolic plane `ℍ` and `m`-fold sum `ℍ^m`**: `hypPlaneForm` and `hypPlaneParam`
   on `R × R` (proving minimality among odd form parameters containing `(1, 0)` and `(0, 1)`),
   `hypSumForm` and `hypSumParam` on `Fin m → R × R`, and the orthogonal sum
   `hypSpaceForm` / `hypSpaceParam` on `(Fin m → R × R) × V₀`.
2. **Hyperbolic basis, `ε`-signs, and `EU_{2m}(R, L₀)`**: `OddHyperbolicGroup m L₀`, `hypBasis`,
   `hypEps`, `longRootTransvection` (`T_{i,j}(r)`), `shortRootTransvection` (`T_i(u, r)`),
   `doubleRootTransvection` (`T_{2χ_i}(r)`), `elementaryHyperbolicGroup`, basis actions, root
   symmetry `T_{i,j}(r) = T_{-j,-i}(ε_{-j} σ r ε_i)`, and Chevalley commutators.

## Main declarations

* `PaperLib.OddUnitary.hypPlaneForm`, `PaperLib.OddUnitary.hypPlaneParam`,
  `PaperLib.OddUnitary.hypPlaneParam_le_of_mem`: standard hyperbolic plane `ℍ` and minimality of
  its odd form parameter.
* `PaperLib.OddUnitary.hypSumForm`, `PaperLib.OddUnitary.hypSumParam`,
  `PaperLib.OddUnitary.hypSpaceForm`, `PaperLib.OddUnitary.hypSpaceParam`,
  `PaperLib.OddUnitary.OddHyperbolicGroup`: `ℍ^m`, `ℍ^m ⊕ V₀`, and `U_{2m}(R, L₀)`.
* `PaperLib.OddUnitary.hypBasis`, `PaperLib.OddUnitary.hypEps`,
  `PaperLib.OddUnitary.longRootTransvection`, `PaperLib.OddUnitary.shortRootTransvection`,
  `PaperLib.OddUnitary.doubleRootTransvection`,
  `PaperLib.OddUnitary.elementaryHyperbolicGroup`: root transvections and `EU_{2m}(R, L₀)`.

## References

* V. A. Petrov, *Odd Unitary Groups*, Journal of Mathematical Sciences (2005),
  doi:10.1007/s10958-005-0372-z.
* A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Grundlehren der
  mathematischen Wissenschaften 291, Springer-Verlag (1989), doi:10.1007/978-3-662-13152-7.
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer-Verlag (2007), ISBN 978-3-540-35338-6.
-/

public section

open scoped commutatorElement

namespace PaperLib.OddUnitary

/-! ### Private Helpers -/

private lemma map_twist_conj_hp {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (s x t : R) :
    σ (σ s * σ.invOne * x * t) = σ t * σ.invOne * σ x * s := by
  calc σ (σ s * σ.invOne * x * t)
      = σ t * σ.invOne * σ (σ s * σ.invOne * x) := σ.map_mul _ t
    _ = σ t * σ.invOne * (σ x * σ.invOne * σ (σ s * σ.invOne)) := by rw [σ.map_mul _ x]
    _ = σ t * σ.invOne * (σ x * σ.invOne * (σ 1 * s)) := by rw [σ.map_mul_invOne, σ.involutive]
    _ = σ t * σ.invOne * (σ x * (σ.invOne * σ 1) * s) := by simp only [mul_assoc]
    _ = σ t * σ.invOne * σ x * s := by
        rw [σ.invOne_mul_map_one, mul_one]; simp only [mul_assoc]

private lemma map_twist_pair {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (a b : R) :
    σ (σ a * σ.invOne * b) = σ b * a := by
  have h := map_twist_conj_hp σ a b 1
  simpa [mul_one, σ.map_one_mul_invOne, one_mul] using h

private lemma right_smul_eq {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]
    (v : V) (r s : R) : MulOpposite.op s • (MulOpposite.op r • v) = MulOpposite.op (r * s) • v := by
  rw [← mul_smul, ← MulOpposite.op_mul]

private lemma swap_inj_iff {α : Type*} {i j : α ⊕ α} : i.swap = j.swap ↔ i = j := by
  cases i <;> cases j <;> simp

private lemma swap_eq_iff {α : Type*} {i j : α ⊕ α} : i.swap = j ↔ i = j.swap := by
  cases i <;> cases j <;> simp

/-! ### Section 1: Standard Hyperbolic Plane and Hyperbolic Spaces -/

section HyperbolicPlane

variable {R : Type*} [Ring R]

/-- The anti-Hermitian twisted sesquilinear form on the standard hyperbolic plane `R × R`,
given by `((x₁, x₋₁), (y₁, y₋₁)) ↦ σ x₁ * σ.invOne * y₋₁ - σ x₋₁ * y₁`. -/
def hypPlaneForm (σ : Ring.Pseudoinvolution R) : σ.SesqForm (R × R) where
  toFun x y := σ x.1 * σ.invOne * y.2 - σ x.2 * y.1
  map_add_left' x₁ x₂ y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]; abel
  map_add_right' x y₁ y₂ := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel
  map_smul_left' x y r := by
    simp only [Prod.smul_fst, Prod.smul_snd, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      σ.map_mul, mul_sub, mul_assoc]
  map_smul_right' x y s := by
    simp only [Prod.smul_fst, Prod.smul_snd, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      sub_mul, mul_assoc]

/-- Definitional unfolding of `PaperLib.OddUnitary.hypPlaneForm`. -/
theorem hypPlaneForm_def (σ : Ring.Pseudoinvolution R) (x y : R × R) :
    hypPlaneForm σ x y = σ x.1 * σ.invOne * y.2 - σ x.2 * y.1 := by rfl

/-- Evaluation formula for `PaperLib.OddUnitary.hypPlaneForm`. -/
@[simp, grind =]
theorem hypPlaneForm_apply (σ : Ring.Pseudoinvolution R) (x y : R × R) :
    hypPlaneForm σ x y = σ x.1 * σ.invOne * y.2 - σ x.2 * y.1 := by rfl

/-- `hypPlaneForm σ` is anti-Hermitian. -/
theorem hypPlaneForm_isAntiHermitian (σ : Ring.Pseudoinvolution R) :
    (hypPlaneForm σ).IsAntiHermitian := fun x y ↦ by
  rw [hypPlaneForm_apply, hypPlaneForm_apply, map_sub, map_twist_pair, σ.map_mul, σ.involutive]
  abel

/-- The minimal odd form parameter on the standard hyperbolic plane `R × R` containing
`⟨(1, 0), 0⟩` and `⟨(0, 1), 0⟩`, consisting of `(x, σ x.1 * σ.invOne * x.2 + (r + σ r))`. -/
def hypPlaneParam (σ : Ring.Pseudoinvolution R) :
    OddFormParameter (hypPlaneForm_isAntiHermitian σ) where
  toSubgroup :=
    { carrier := {ζ | ∃ r : R, ζ.scalar = σ ζ.vec.1 * σ.invOne * ζ.vec.2 + (r + σ r)}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro ζ η ⟨r, hr⟩ ⟨s, hs⟩
        refine ⟨r + s - σ η.vec.1 * σ.invOne * ζ.vec.2, ?_⟩
        simp only [Heisenberg.mul_scalar, Heisenberg.mul_vec, Prod.fst_add, Prod.snd_add, hr, hs,
          hypPlaneForm_apply, map_add, map_sub, map_twist_pair, add_mul, mul_add]
        abel
      inv_mem' := by
        rintro ζ ⟨r, hr⟩
        refine ⟨-r - σ ζ.vec.1 * σ.invOne * ζ.vec.2, ?_⟩
        simp only [Heisenberg.inv_scalar, Heisenberg.inv_vec, Prod.fst_neg, Prod.snd_neg, hr,
          hypPlaneForm_apply, map_neg, map_sub, map_twist_pair, neg_mul, mul_neg, neg_neg]
        abel }
  Lmin_le' := by
    rintro ζ hζ
    obtain ⟨r, rfl⟩ := (mem_Lmin_iff _).mp hζ
    exact ⟨r, by simp⟩
  le_max' := by
    rintro ζ ⟨r, hr⟩
    rw [mem_Lmax_iff, Heisenberg.trace_def, hr, hypPlaneForm_apply, map_add, map_add,
      σ.involutive, map_twist_pair]
    abel
  act_mem' := by
    rintro ζ ⟨r, hr⟩ s
    refine ⟨σ s * σ.invOne * r * s, ?_⟩
    have hact1 : σ (ζ.vec.1 * s) * σ.invOne * (ζ.vec.2 * s) =
        σ s * σ.invOne * (σ ζ.vec.1 * σ.invOne * ζ.vec.2) * s := by
      rw [σ.map_mul]; simp only [mul_assoc]
    simp only [Heisenberg.act_scalar, Heisenberg.act_vec, Prod.smul_fst, Prod.smul_snd,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hr]
    rw [hact1, map_twist_conj_hp]
    simp only [mul_add, add_mul, mul_assoc]

/-- Definitional unfolding of `PaperLib.OddUnitary.hypPlaneParam`. -/
theorem hypPlaneParam_def (σ : Ring.Pseudoinvolution R) :
    (hypPlaneParam σ : Set (Heisenberg (hypPlaneForm_isAntiHermitian σ))) =
      {ζ | ∃ r : R, ζ.scalar = σ ζ.vec.1 * σ.invOne * ζ.vec.2 + (r + σ r)} := by rfl

/-- Membership characterization for `PaperLib.OddUnitary.hypPlaneParam`. -/
@[grind =]
theorem mem_hypPlaneParam_iff (σ : Ring.Pseudoinvolution R)
    {ζ : Heisenberg (hypPlaneForm_isAntiHermitian σ)} :
    ζ ∈ hypPlaneParam σ ↔ ∃ r : R, ζ.scalar = σ ζ.vec.1 * σ.invOne * ζ.vec.2 + (r + σ r) := by
  rfl

/-- `((1, 0), (0, 1))` is a hyperbolic pair in `hypPlaneParam σ`. -/
theorem isHyperbolicPair_hypPlane_std (σ : Ring.Pseudoinvolution R) :
    IsHyperbolicPair (hypPlaneParam σ) ((1 : R), (0 : R)) ((0 : R), (1 : R)) := by
  refine ⟨by simp, ?_, ?_⟩ <;> exact (mem_hypPlaneParam_iff σ).mpr ⟨0, by simp⟩

/-- Minimality of `hypPlaneParam σ`: every odd form parameter containing `⟨(1, 0), 0⟩` and
`⟨(0, 1), 0⟩` contains `hypPlaneParam σ`. -/
theorem hypPlaneParam_le_of_mem (σ : Ring.Pseudoinvolution R)
    (L : OddFormParameter (hypPlaneForm_isAntiHermitian σ))
    (h1 : (⟨((1 : R), (0 : R)), 0⟩ : Heisenberg (hypPlaneForm_isAntiHermitian σ)) ∈ L)
    (h2 : (⟨((0 : R), (1 : R)), 0⟩ : Heisenberg (hypPlaneForm_isAntiHermitian σ)) ∈ L) :
    hypPlaneParam σ ≤ L := by
  rintro ⟨⟨x₁, x₂⟩, a⟩ hmem
  obtain ⟨r, hr⟩ := (mem_hypPlaneParam_iff σ).mp hmem
  have hr_eq : a = σ x₁ * σ.invOne * x₂ + (r + σ r) := hr
  have hprod : ((⟨((1 : R), (0 : R)), 0⟩ : Heisenberg (hypPlaneForm_isAntiHermitian σ)).act x₁) *
      ((⟨((0 : R), (1 : R)), 0⟩ : Heisenberg (hypPlaneForm_isAntiHermitian σ)).act x₂) *
      ⟨(0, 0), r + σ r⟩ = ⟨(x₁, x₂), a⟩ := by
    ext <;> simp [hr_eq, mul_assoc, add_comm]
  rw [← hprod]
  exact mul_mem (mul_mem (L.act_mem h1 x₁) (L.act_mem h2 x₂))
    (L.mem_of_mem_Lmin (mk_zero_add_conj_mem_Lmin _ r))

end HyperbolicPlane

section HyperbolicSpace

variable {R : Type*} [Ring R]

/-- The anti-Hermitian twisted sesquilinear form on `ℍ^m` (`Fin m → R × R`), obtained as the
`m`-fold orthogonal direct sum of `hypPlaneForm σ`. -/
def hypSumForm (σ : Ring.Pseudoinvolution R) (m : ℕ) : σ.SesqForm (Fin m → R × R) where
  toFun x y := ∑ i : Fin m, hypPlaneForm σ (x i) (y i)
  map_add_left' x₁ x₂ y := by
    simp only [Pi.add_apply, (hypPlaneForm σ).map_add_left, Finset.sum_add_distrib]
  map_add_right' x y₁ y₂ := by
    simp only [Pi.add_apply, (hypPlaneForm σ).map_add_right, Finset.sum_add_distrib]
  map_smul_left' x y r := by
    simp only [Pi.smul_apply, (hypPlaneForm σ).map_smul_left, ← Finset.mul_sum]
  map_smul_right' x y s := by
    simp only [Pi.smul_apply, (hypPlaneForm σ).map_smul_right, ← Finset.sum_mul]

/-- Definitional unfolding of `PaperLib.OddUnitary.hypSumForm`. -/
theorem hypSumForm_def (σ : Ring.Pseudoinvolution R) (m : ℕ) (x y : Fin m → R × R) :
    hypSumForm σ m x y = ∑ i : Fin m, hypPlaneForm σ (x i) (y i) := by rfl

/-- Evaluation formula for `PaperLib.OddUnitary.hypSumForm`. -/
@[simp, grind =]
theorem hypSumForm_apply (σ : Ring.Pseudoinvolution R) (m : ℕ) (x y : Fin m → R × R) :
    hypSumForm σ m x y = ∑ i : Fin m, hypPlaneForm σ (x i) (y i) := by rfl

/-- `hypSumForm σ m` is anti-Hermitian. -/
theorem hypSumForm_isAntiHermitian (σ : Ring.Pseudoinvolution R) (m : ℕ) :
    (hypSumForm σ m).IsAntiHermitian := fun x y ↦ by
  simp only [hypSumForm_apply, map_sum]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (hypPlaneForm_isAntiHermitian σ).eq (x i) (y i)

/-- The canonical odd form parameter on `ℍ^m` (`Fin m → R × R`). -/
def hypSumParam (σ : Ring.Pseudoinvolution R) (m : ℕ) :
    OddFormParameter (hypSumForm_isAntiHermitian σ m) where
  toSubgroup :=
    { carrier := {ζ | ∃ r : R, ζ.scalar =
        (∑ i : Fin m, σ (ζ.vec i).1 * σ.invOne * (ζ.vec i).2) + (r + σ r)}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro ζ η ⟨r, hr⟩ ⟨s, hs⟩
        refine ⟨r + s - ∑ i : Fin m, σ (η.vec i).1 * σ.invOne * (ζ.vec i).2, ?_⟩
        simp only [Heisenberg.mul_scalar, Heisenberg.mul_vec, Pi.add_apply, Prod.fst_add,
          Prod.snd_add, hr, hs, hypSumForm_apply, hypPlaneForm_apply, map_add, map_sub, map_sum,
          map_twist_pair, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        abel
      inv_mem' := by
        rintro ζ ⟨r, hr⟩
        refine ⟨-r - ∑ i : Fin m, σ (ζ.vec i).1 * σ.invOne * (ζ.vec i).2, ?_⟩
        simp only [Heisenberg.inv_scalar, Heisenberg.inv_vec, Pi.neg_apply, Prod.fst_neg,
          Prod.snd_neg, hr, hypSumForm_apply, hypPlaneForm_apply, map_neg, map_sub, map_sum,
          map_twist_pair, neg_mul, mul_neg, neg_neg, Finset.sum_sub_distrib]
        abel }
  Lmin_le' := by
    rintro ζ hζ
    obtain ⟨r, rfl⟩ := (mem_Lmin_iff _).mp hζ
    exact ⟨r, by simp⟩
  le_max' := by
    rintro ζ ⟨r, hr⟩
    rw [mem_Lmax_iff, Heisenberg.trace_def, hr, hypSumForm_apply, map_add, map_add, map_sum,
      σ.involutive]
    simp only [hypPlaneForm_apply, map_twist_pair, Finset.sum_sub_distrib]
    abel
  act_mem' := by
    rintro ζ ⟨r, hr⟩ s
    refine ⟨σ s * σ.invOne * r * s, ?_⟩
    have hsum : (∑ i : Fin m, σ ((ζ.vec i).1 * s) * σ.invOne * ((ζ.vec i).2 * s)) =
        σ s * σ.invOne * (∑ i : Fin m, σ (ζ.vec i).1 * σ.invOne * (ζ.vec i).2) * s := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [σ.map_mul]; simp only [mul_assoc]
    simp only [Heisenberg.act_scalar, Heisenberg.act_vec, Pi.smul_apply, Prod.smul_fst,
      Prod.smul_snd, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hr]
    rw [hsum, map_twist_conj_hp]
    simp only [mul_add, add_mul, mul_assoc]

/-- Definitional unfolding of `PaperLib.OddUnitary.hypSumParam`. -/
theorem hypSumParam_def (σ : Ring.Pseudoinvolution R) (m : ℕ) :
    (hypSumParam σ m : Set (Heisenberg (hypSumForm_isAntiHermitian σ m))) =
      {ζ | ∃ r : R, ζ.scalar =
        (∑ i : Fin m, σ (ζ.vec i).1 * σ.invOne * (ζ.vec i).2) + (r + σ r)} := by rfl

/-- Membership characterization for `PaperLib.OddUnitary.hypSumParam`. -/
@[grind =]
theorem mem_hypSumParam_iff (σ : Ring.Pseudoinvolution R) (m : ℕ)
    {ζ : Heisenberg (hypSumForm_isAntiHermitian σ m)} :
    ζ ∈ hypSumParam σ m ↔ ∃ r : R, ζ.scalar =
      (∑ i : Fin m, σ (ζ.vec i).1 * σ.invOne * (ζ.vec i).2) + (r + σ r) := by rfl

variable {σ : Ring.Pseudoinvolution R}
variable {V₀ : Type*} [AddCommGroup V₀] [Module Rᵐᵒᵖ V₀]

/-- The twisted sesquilinear form on the odd hyperbolic space `ℍ^m ⊕ V₀`, carried by
`(Fin m → R × R) × V₀`. -/
@[expose] def hypSpaceForm (σ : Ring.Pseudoinvolution R) (m : ℕ) (B₀ : σ.SesqForm V₀) :
    σ.SesqForm ((Fin m → R × R) × V₀) :=
  (hypSumForm σ m).prod B₀

/-- Definitional unfolding of `PaperLib.OddUnitary.hypSpaceForm`. -/
theorem hypSpaceForm_def (σ : Ring.Pseudoinvolution R) (m : ℕ) (B₀ : σ.SesqForm V₀) :
    hypSpaceForm σ m B₀ = (hypSumForm σ m).prod B₀ := rfl

/-- Evaluation formula for `PaperLib.OddUnitary.hypSpaceForm`. -/
@[simp, grind =]
theorem hypSpaceForm_apply (σ : Ring.Pseudoinvolution R) (m : ℕ) (B₀ : σ.SesqForm V₀)
    (x y : (Fin m → R × R) × V₀) :
    hypSpaceForm σ m B₀ x y = hypSumForm σ m x.1 y.1 + B₀ x.2 y.2 := by
  rw [hypSpaceForm_def, Ring.Pseudoinvolution.SesqForm.prod_apply]

/-- `hypSpaceForm σ m B₀` is anti-Hermitian whenever `B₀` is anti-Hermitian. -/
theorem hypSpaceForm_isAntiHermitian (σ : Ring.Pseudoinvolution R) (m : ℕ)
    {B₀ : σ.SesqForm V₀} (hB₀ : B₀.IsAntiHermitian) :
    (hypSpaceForm σ m B₀).IsAntiHermitian :=
  (hypSumForm_isAntiHermitian σ m).prod hB₀

/-- The odd form parameter `L_ℍ^m ⊥ L₀` on `ℍ^m ⊕ V₀`. -/
@[expose] def hypSpaceParam (m : ℕ) {B₀ : σ.SesqForm V₀} {hB₀ : B₀.IsAntiHermitian}
    (L₀ : OddFormParameter hB₀) :
    OddFormParameter (hypSpaceForm_isAntiHermitian σ m hB₀) :=
  (hypSumParam σ m).prod L₀

/-- Definitional unfolding of `PaperLib.OddUnitary.hypSpaceParam`. -/
theorem hypSpaceParam_def (m : ℕ) {B₀ : σ.SesqForm V₀} {hB₀ : B₀.IsAntiHermitian}
    (L₀ : OddFormParameter hB₀) :
    hypSpaceParam m L₀ = (hypSumParam σ m).prod L₀ := rfl

/-- Petrov's **odd hyperbolic unitary group** `U_{2m}(R, L₀)` of hyperbolic rank `m` over
`(V₀, B₀, L₀)`. -/
abbrev OddHyperbolicGroup (m : ℕ) {B₀ : σ.SesqForm V₀} {hB₀ : B₀.IsAntiHermitian}
    (L₀ : OddFormParameter hB₀) :
    Type _ :=
  Group (hypSpaceParam m L₀)

end HyperbolicSpace

/-! ### Section 2: Hyperbolic Basis, Root Transvections, and `EU_{2m}(R, L₀)` -/

section ElementaryHyperbolic

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V₀ : Type*} [AddCommGroup V₀] [Module Rᵐᵒᵖ V₀]
variable {B₀ : σ.SesqForm V₀} {hB₀ : B₀.IsAntiHermitian}

private lemma hypSumForm_single_single (σ : Ring.Pseudoinvolution R) (m : ℕ) (k l : Fin m)
    (a b : R × R) :
    hypSumForm σ m (Pi.single k a) (Pi.single l b) =
      if k = l then hypPlaneForm σ a b else 0 := by
  classical
  rw [hypSumForm_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hkl]
    · simp [hik]

/-- The standard hyperbolic basis vectors `e_i` of `ℍ^m ⊕ V₀` indexed by `Fin m ⊕ Fin m`,
where `Sum.inl k` denotes `e_{k+1}` and `Sum.inr k` denotes `e_{-(k+1)}`. -/
def hypBasis {m : ℕ} (i : Fin m ⊕ Fin m) : (Fin m → R × R) × V₀ :=
  match i with
  | Sum.inl k => (Pi.single k ((1 : R), (0 : R)), 0)
  | Sum.inr k => (Pi.single k ((0 : R), (1 : R)), 0)

omit [Module Rᵐᵒᵖ V₀] in
/-- Definitional unfolding of `PaperLib.OddUnitary.hypBasis` at `Sum.inl k`. -/
@[simp, grind =]
theorem hypBasis_inl {m : ℕ} (k : Fin m) :
    (hypBasis (Sum.inl k) : (Fin m → R × R) × V₀) = (Pi.single k ((1 : R), (0 : R)), 0) := by rfl

omit [Module Rᵐᵒᵖ V₀] in
/-- Definitional unfolding of `PaperLib.OddUnitary.hypBasis` at `Sum.inr k`. -/
@[simp, grind =]
theorem hypBasis_inr {m : ℕ} (k : Fin m) :
    (hypBasis (Sum.inr k) : (Fin m → R × R) × V₀) = (Pi.single k ((0 : R), (1 : R)), 0) := by rfl

/-- Every `hypBasis i` is orthogonal to `{0} × V₀`. -/
@[grind =]
theorem hypSpaceForm_hypBasis_inr {m : ℕ} (i : Fin m ⊕ Fin m) (v₀ : V₀) :
    hypSpaceForm σ m B₀ (hypBasis i) (0, v₀) = 0 := by
  cases i <;> simp

/-- Every vector in `{0} × V₀` is orthogonal to `hypBasis i`. -/
@[grind =]
theorem hypSpaceForm_inr_hypBasis {m : ℕ} (v₀ : V₀) (i : Fin m ⊕ Fin m) :
    hypSpaceForm σ m B₀ (0, v₀) (hypBasis i) = 0 := by
  cases i <;> simp

/-- Orthogonality of `hypBasis` on positive hyperbolic components. -/
theorem hypSpaceForm_hypBasis_inl_inl {m : ℕ} (k l : Fin m) :
    hypSpaceForm σ m B₀ (hypBasis (Sum.inl k)) (hypBasis (Sum.inl l)) = 0 := by
  rw [hypBasis_inl, hypBasis_inl, hypSpaceForm_apply, hypSumForm_single_single]; simp

/-- Orthogonality of `hypBasis` on negative hyperbolic components. -/
theorem hypSpaceForm_hypBasis_inr_inr {m : ℕ} (k l : Fin m) :
    hypSpaceForm σ m B₀ (hypBasis (Sum.inr k)) (hypBasis (Sum.inr l)) = 0 := by
  rw [hypBasis_inr, hypBasis_inr, hypSpaceForm_apply, hypSumForm_single_single]; simp

/-- Pairing between `e_{k+1}` and `e_{-(l+1)}`: equals `1` if `k = l` and `0` otherwise. -/
theorem hypSpaceForm_hypBasis_inl_inr {m : ℕ} (k l : Fin m) :
    hypSpaceForm σ m B₀ (hypBasis (Sum.inl k)) (hypBasis (Sum.inr l)) =
      if k = l then (1 : R) else 0 := by
  rw [hypBasis_inl, hypBasis_inr, hypSpaceForm_apply, hypSumForm_single_single]; simp

/-- Pairing between `e_{-(k+1)}` and `e_{l+1}`: equals `-σ 1` if `k = l` and `0` otherwise. -/
theorem hypSpaceForm_hypBasis_inr_inl {m : ℕ} (k l : Fin m) :
    hypSpaceForm σ m B₀ (hypBasis (Sum.inr k)) (hypBasis (Sum.inl l)) =
      if k = l then -σ 1 else 0 := by
  rw [hypBasis_inr, hypBasis_inl, hypSpaceForm_apply, hypSumForm_single_single]; simp

/-- Every `⟨hypBasis i, 0⟩` belongs to `hypSpaceParam m L₀`. -/
theorem hypBasis_mem_hypSpaceParam {m : ℕ} (L₀ : OddFormParameter hB₀) (i : Fin m ⊕ Fin m) :
    (⟨hypBasis i, 0⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀ := by
  classical
  have h2 : (hypBasis i : (Fin m → R × R) × V₀).2 = 0 := by cases i <;> rfl
  refine (OddFormParameter.mem_prod_iff (hypSumParam σ m) L₀
    (ζ := (⟨hypBasis i, 0⟩ : Heisenberg ((hypSumForm_isAntiHermitian σ m).prod hB₀)))).mpr
    ⟨0, 0, (add_zero 0).symm, ?_, ?_⟩
  · rw [mem_hypSumParam_iff]
    refine ⟨0, ?_⟩
    cases i with
    | inl k =>
      simp only [hypBasis_inl, add_zero, map_zero]
      exact (Finset.sum_eq_zero fun j _ ↦ by by_cases h : j = k <;> simp [h]).symm
    | inr k =>
      simp only [hypBasis_inr, add_zero, map_zero]
      exact (Finset.sum_eq_zero fun j _ ↦ by by_cases h : j = k <;> simp [h]).symm
  · rw [h2]; exact one_mem L₀

/-- The hyperbolic basis vectors form an orthogonal hyperbolic family in `hypSpaceParam m L₀`. -/
theorem hypBasis_isOrthogonalHyperbolicFamily {m : ℕ} (L₀ : OddFormParameter hB₀) :
    IsOrthogonalHyperbolicFamily (hypSpaceParam m L₀)
      (fun k : Fin m ↦ (hypBasis (Sum.inl k) : (Fin m → R × R) × V₀))
      (fun k : Fin m ↦ (hypBasis (Sum.inr k) : (Fin m → R × R) × V₀)) := by
  refine ⟨fun k ↦ ⟨?_, hypBasis_mem_hypSpaceParam L₀ _, hypBasis_mem_hypSpaceParam L₀ _⟩,
    hypSpaceForm_hypBasis_inl_inl, hypSpaceForm_hypBasis_inr_inr, fun k l hkl ↦ ?_⟩
  · simpa using hypSpaceForm_hypBasis_inl_inr (σ := σ) (B₀ := B₀) k k
  · simpa [hkl] using hypSpaceForm_hypBasis_inl_inr (σ := σ) (B₀ := B₀) k l

/-- Every `hypBasis i` is orthogonal to `hypBasis j` whenever `j ≠ i.swap`. -/
theorem hypSpaceForm_hypBasis_eq_zero_of_ne_swap {m : ℕ} {i j : Fin m ⊕ Fin m}
    (hij : j ≠ i.swap) :
    hypSpaceForm σ m B₀ (hypBasis i) (hypBasis j) = 0 := by
  rcases i with i | i <;> rcases j with j | j
  · exact hypSpaceForm_hypBasis_inl_inl i j
  · rw [hypSpaceForm_hypBasis_inl_inr]
    exact ite_eq_right_iff.mpr fun h ↦ (hij (by subst h; rfl)).elim
  · rw [hypSpaceForm_hypBasis_inr_inl]
    exact ite_eq_right_iff.mpr fun h ↦ (hij (by subst h; rfl)).elim
  · exact hypSpaceForm_hypBasis_inr_inr i j

/-- Petrov's sign scalar `ε_i`: `σ.invOne` for `i = Sum.inl _` and `-1` for `i = Sum.inr _`. -/
def hypEps (σ : Ring.Pseudoinvolution R) {m : ℕ} (i : Fin m ⊕ Fin m) : R :=
  match i with
  | Sum.inl _ => σ.invOne
  | Sum.inr _ => -1

/-- Evaluation of `hypEps σ` at `Sum.inl k`. -/
@[simp, grind =]
theorem hypEps_inl (σ : Ring.Pseudoinvolution R) {m : ℕ} (k : Fin m) :
    hypEps σ (Sum.inl k : Fin m ⊕ Fin m) = σ.invOne := by rfl

/-- Evaluation of `hypEps σ` at `Sum.inr k`. -/
@[simp, grind =]
theorem hypEps_inr (σ : Ring.Pseudoinvolution R) {m : ℕ} (k : Fin m) :
    hypEps σ (Sum.inr k : Fin m ⊕ Fin m) = -1 := by rfl

/-- `σ.invOne * ⟨e_i, e_{-i}⟩ = ε_i`. -/
theorem invOne_mul_hypForm_hypBasis {m : ℕ} (i : Fin m ⊕ Fin m) :
    σ.invOne * hypSpaceForm σ m B₀ (hypBasis i) (hypBasis i.swap) = hypEps σ i := by
  cases i with
  | inl k => rw [Sum.swap_inl, hypSpaceForm_hypBasis_inl_inr]; simp
  | inr k => rw [Sum.swap_inr, hypSpaceForm_hypBasis_inr_inl]; simp

/-- `ε_i * σ 1 * ε_{-i} = -1`. -/
theorem hypEps_mul_map_one_mul_hypEps_swap (σ : Ring.Pseudoinvolution R) {m : ℕ}
    (i : Fin m ⊕ Fin m) : hypEps σ i * σ 1 * hypEps σ i.swap = -1 := by
  cases i with
  | inl k => simp [σ.invOne_mul_map_one]
  | inr k => simp [σ.map_one_mul_invOne]

/-- `σ 1 * ε_i * ε_{-i} = -1`. -/
theorem map_one_mul_hypEps_mul_hypEps_swap (σ : Ring.Pseudoinvolution R) {m : ℕ}
    (i : Fin m ⊕ Fin m) : σ 1 * hypEps σ i * hypEps σ i.swap = -1 := by
  cases i with
  | inl k => simp [σ.map_one_mul_invOne]
  | inr k => simp

/-- `-σ.invOne * σ (ε_i) * σ.invOne = ε_{-i}`. -/
theorem neg_invOne_mul_map_hypEps (σ : Ring.Pseudoinvolution R) {m : ℕ}
    (i : Fin m ⊕ Fin m) : -σ.invOne * σ (hypEps σ i) * σ.invOne = hypEps σ i.swap := by
  cases i with
  | inl k =>
    simp only [hypEps_inl, Sum.swap_inl, hypEps_inr, σ.map_invOne, neg_mul]
    rw [← mul_assoc σ.invOne (σ 1), σ.invOne_mul_map_one, one_mul, σ.map_one_mul_invOne]
  | inr k =>
    simp only [hypEps_inr, Sum.swap_inr, hypEps_inl, map_neg, neg_mul, mul_neg, neg_neg,
      σ.invOne_mul_map_one, one_mul]

/-- `ε_i * σ (ε_i) * σ.invOne = 1`. -/
theorem hypEps_mul_map_hypEps_mul_invOne (σ : Ring.Pseudoinvolution R) {m : ℕ}
    (i : Fin m ⊕ Fin m) : hypEps σ i * σ (hypEps σ i) * σ.invOne = 1 := by
  cases i with
  | inl k =>
    simp only [hypEps_inl, σ.map_invOne, ← mul_assoc, σ.invOne_mul_map_one, one_mul,
      σ.map_one_mul_invOne]
  | inr k =>
    simp only [hypEps_inr, map_neg, neg_mul, mul_neg, neg_neg, one_mul, σ.map_one_mul_invOne]

/-- `σ.invOne * σ (ε_i) * ε_i = 1`. -/
theorem invOne_mul_map_hypEps_mul_hypEps (σ : Ring.Pseudoinvolution R) {m : ℕ}
    (i : Fin m ⊕ Fin m) : σ.invOne * σ (hypEps σ i) * hypEps σ i = 1 := by
  cases i with
  | inl k =>
    simp only [hypEps_inl, σ.map_invOne, ← mul_assoc, σ.invOne_mul_map_one, one_mul,
      σ.map_one_mul_invOne]
  | inr k =>
    simp only [hypEps_inr, map_neg, mul_neg, neg_neg, mul_one, σ.invOne_mul_map_one]

/-- The **long-root elementary transvection** `T_{i, j}(r) := T_{e_{-j}, -e_i r ε_j}(0)` in
`OddHyperbolicGroup m L₀` for `i ≠ ±j` and `r : R`. -/
def longRootTransvection {m : ℕ} (L₀ : OddFormParameter hB₀) {i j : Fin m ⊕ Fin m}
    (hij : i ≠ j) (_hij' : i ≠ j.swap) (r : R) : OddHyperbolicGroup m L₀ :=
  esdTransvection (hypSpaceParam m L₀) (u := hypBasis j.swap)
    (v := MulOpposite.op (-r * hypEps σ j) • hypBasis i) (r := 0)
    (hypBasis_mem_hypSpaceParam L₀ j.swap)
    (by
      simpa [Heisenberg.act_def] using
        (hypSpaceParam m L₀).act_mem (hypBasis_mem_hypSpaceParam L₀ i) (-r * hypEps σ j))
    (by
      rw [(hypSpaceForm σ m B₀).map_smul_right,
        hypSpaceForm_hypBasis_eq_zero_of_ne_swap (fun h ↦ hij (by simpa using h)), zero_mul])

/-- Definitional unfolding of `PaperLib.OddUnitary.longRootTransvection`. -/
theorem longRootTransvection_def {m : ℕ} (L₀ : OddFormParameter hB₀) {i j : Fin m ⊕ Fin m}
    (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) :
    ((longRootTransvection L₀ hij hij' r : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) =
      esdTransvectionEquiv (u := hypBasis j.swap)
        (v := MulOpposite.op (-r * hypEps σ j) • hypBasis i) (r := 0)
        (hypSpaceForm_isAntiHermitian σ m hB₀)
        (self_eq_zero_of_mem (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ j.swap))
        (by
          rw [(hypSpaceForm σ m B₀).map_smul_right,
            hypSpaceForm_hypBasis_eq_zero_of_ne_swap (fun h ↦ hij (by simpa using h)), zero_mul])
        (by
          have hmem : (⟨MulOpposite.op (-r * hypEps σ j) • hypBasis i, 0⟩ :
              Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀ := by
            simpa [Heisenberg.act_def] using
              (hypSpaceParam m L₀).act_mem (hypBasis_mem_hypSpaceParam L₀ i) (-r * hypEps σ j)
          exact (hypSpaceParam m L₀).trace_eq_zero_of_mem hmem) := by
  unfold longRootTransvection
  exact coe_esdTransvection _ _ _ _

/-- The **short-root elementary transvection** `T_i(u, r)` in `OddHyperbolicGroup m L₀` for
`(u, r) ∈ hypSpaceParam m L₀` with `⟨e_i, u⟩ = 0`, defined by
`T_{e_i, u ε_{-i}}(σ(ε_{-i}) σ.invOne r ε_{-i})`. -/
def shortRootTransvection {m : ℕ} (L₀ : OddFormParameter hB₀) (i : Fin m ⊕ Fin m)
    (u : (Fin m → R × R) × V₀) (r : R)
    (hiu : hypSpaceForm σ m B₀ (hypBasis i) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    OddHyperbolicGroup m L₀ :=
  esdTransvection (hypSpaceParam m L₀) (u := hypBasis i)
    (v := MulOpposite.op (hypEps σ i.swap) • u)
    (r := σ (hypEps σ i.swap) * σ.invOne * r * hypEps σ i.swap)
    (hypBasis_mem_hypSpaceParam L₀ i)
    (by simpa [Heisenberg.act_def] using (hypSpaceParam m L₀).act_mem hur (hypEps σ i.swap))
    (by rw [(hypSpaceForm σ m B₀).map_smul_right, hiu, zero_mul])

/-- Pointwise evaluation of `PaperLib.OddUnitary.shortRootTransvection`. -/
theorem shortRootTransvection_apply {m : ℕ} (L₀ : OddFormParameter hB₀) (i : Fin m ⊕ Fin m)
    (u : (Fin m → R × R) × V₀) (r : R)
    (hiu : hypSpaceForm σ m B₀ (hypBasis i) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀)
    (w : (Fin m → R × R) × V₀) :
    ((shortRootTransvection L₀ i u r hiu hur : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) w =
      esdTransvectionMap (hypSpaceForm σ m B₀) (hypBasis i)
        (MulOpposite.op (hypEps σ i.swap) • u)
        (σ (hypEps σ i.swap) * σ.invOne * r * hypEps σ i.swap) w := by
  unfold shortRootTransvection
  exact esdTransvection_apply _ _ _ _ w

/-- The **double-root elementary transvection** `T_{2χ_i}(r) := T_i(0, r)` in
`OddHyperbolicGroup m L₀` for `r ∈ (hypSpaceParam m L₀).evenScalars`. -/
def doubleRootTransvection {m : ℕ} (L₀ : OddFormParameter hB₀) (i : Fin m ⊕ Fin m) (r : R)
    (hr : r ∈ (hypSpaceParam m L₀).evenScalars) : OddHyperbolicGroup m L₀ :=
  shortRootTransvection L₀ i 0 r ((hypSpaceForm σ m B₀).map_zero_right _)
    ((OddFormParameter.mem_evenScalars_iff _).mp hr)

/-- Definitional unfolding of `PaperLib.OddUnitary.doubleRootTransvection`. -/
theorem doubleRootTransvection_def {m : ℕ} (L₀ : OddFormParameter hB₀) (i : Fin m ⊕ Fin m)
    (r : R) (hr : r ∈ (hypSpaceParam m L₀).evenScalars) :
    doubleRootTransvection L₀ i r hr =
      shortRootTransvection L₀ i 0 r ((hypSpaceForm σ m B₀).map_zero_right _)
        ((OddFormParameter.mem_evenScalars_iff _).mp hr) := by rfl

/-- Petrov's **odd elementary hyperbolic unitary group** `EU_{2m}(R, L₀) ≤ U_{2m}(R, L₀)`,
generated by all long-root, short-root, and double-root elementary transvections. -/
@[expose] def elementaryHyperbolicGroup (m : ℕ) (L₀ : OddFormParameter hB₀) :
    Subgroup (OddHyperbolicGroup m L₀) :=
  Subgroup.closure
    {g : OddHyperbolicGroup m L₀ |
      (∃ (i j : Fin m ⊕ Fin m) (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R),
        g = longRootTransvection L₀ hij hij' r) ∨
      (∃ (i : Fin m ⊕ Fin m) (u : (Fin m → R × R) × V₀) (r : R)
        (hiu : hypSpaceForm σ m B₀ (hypBasis i) u = 0)
        (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈
          hypSpaceParam m L₀),
        g = shortRootTransvection L₀ i u r hiu hur)}

/-- Every `longRootTransvection` belongs to `elementaryHyperbolicGroup m L₀`. -/
theorem longRootTransvection_mem_elementaryHyperbolicGroup {m : ℕ} (L₀ : OddFormParameter hB₀)
    {i j : Fin m ⊕ Fin m} (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) :
    longRootTransvection L₀ hij hij' r ∈ elementaryHyperbolicGroup m L₀ :=
  Subgroup.subset_closure (Or.inl ⟨i, j, hij, hij', r, rfl⟩)

/-- Every `shortRootTransvection` belongs to `elementaryHyperbolicGroup m L₀`. -/
theorem shortRootTransvection_mem_elementaryHyperbolicGroup {m : ℕ} (L₀ : OddFormParameter hB₀)
    (i : Fin m ⊕ Fin m) (u : (Fin m → R × R) × V₀) (r : R)
    (hiu : hypSpaceForm σ m B₀ (hypBasis i) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    shortRootTransvection L₀ i u r hiu hur ∈ elementaryHyperbolicGroup m L₀ :=
  Subgroup.subset_closure (Or.inr ⟨i, u, r, hiu, hur, rfl⟩)

/-- Every `doubleRootTransvection` belongs to `elementaryHyperbolicGroup m L₀`. -/
theorem doubleRootTransvection_mem_elementaryHyperbolicGroup {m : ℕ} (L₀ : OddFormParameter hB₀)
    (i : Fin m ⊕ Fin m) (r : R) (hr : r ∈ (hypSpaceParam m L₀).evenScalars) :
    doubleRootTransvection L₀ i r hr ∈ elementaryHyperbolicGroup m L₀ :=
  shortRootTransvection_mem_elementaryHyperbolicGroup L₀ i 0 r _ _

/-- Action of `longRootTransvection L₀ hij hij' r` on `hypBasis j`: sends `e_j ↦ e_j + e_i r`. -/
@[simp, grind =]
theorem longRootTransvection_apply_hypBasis_left {m : ℕ} (L₀ : OddFormParameter hB₀)
    {i j : Fin m ⊕ Fin m} (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) :
    ((longRootTransvection L₀ hij hij' r : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis j) =
      hypBasis j + MulOpposite.op r • hypBasis i := by
  have hiu : hypSpaceForm σ m B₀ (hypBasis i) (hypBasis j) = 0 :=
    hypSpaceForm_hypBasis_eq_zero_of_ne_swap (fun h ↦ hij' (by cases i <;> cases j <;> simp_all))
  have h1 : hypSpaceForm σ m B₀ (hypBasis j.swap) (hypBasis j) = σ 1 * hypEps σ j.swap := by
    cases j with
    | inl k => rw [Sum.swap_inl, hypSpaceForm_hypBasis_inr_inl]; simp
    | inr k => rw [Sum.swap_inr, hypSpaceForm_hypBasis_inl_inr]; simp [σ.map_one_mul_invOne]
  rw [longRootTransvection_def, esdTransvectionEquiv_apply, esdTransvectionMap_apply,
    (hypSpaceForm σ m B₀).map_smul_left, hiu, mul_zero, zero_mul, add_zero, mul_zero,
    MulOpposite.op_zero, zero_smul, add_zero, h1, right_smul_eq, neg_mul, neg_mul, mul_assoc r,
    ← mul_assoc (hypEps σ j), hypEps_mul_map_one_mul_hypEps_swap, mul_neg, mul_one, neg_neg]

/-- Action of `longRootTransvection L₀ hij hij' r` on `hypBasis i.swap`: sends
`e_{-i} ↦ e_{-i} + e_{-j} ε_{-j} σ(r) ε_i`. -/
@[simp, grind =]
theorem longRootTransvection_apply_hypBasis_swap {m : ℕ} (L₀ : OddFormParameter hB₀)
    {i j : Fin m ⊕ Fin m} (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) :
    ((longRootTransvection L₀ hij hij' r : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis i.swap) =
      hypBasis i.swap +
        MulOpposite.op (hypEps σ j.swap * σ r * hypEps σ i) • hypBasis j.swap := by
  have hji : hypSpaceForm σ m B₀ (hypBasis j.swap) (hypBasis i.swap) = 0 :=
    hypSpaceForm_hypBasis_eq_zero_of_ne_swap (fun h ↦ hij (by cases i <;> cases j <;> simp_all))
  have hii : hypSpaceForm σ m B₀ (hypBasis i) (hypBasis i.swap) = σ 1 * hypEps σ i := by
    have h := invOne_mul_hypForm_hypBasis (B₀ := B₀) i
    simpa only [← mul_assoc, σ.map_one_mul_invOne, one_mul] using congrArg (σ 1 * ·) h
  rw [longRootTransvection_def, esdTransvectionEquiv_apply, esdTransvectionMap_apply,
    (hypSpaceForm σ m B₀).map_smul_left, hji, zero_mul, add_zero, MulOpposite.op_zero, zero_smul,
    add_zero, hii]
  have heq : σ.invOne * (σ (-r * hypEps σ j) * σ.invOne * (σ 1 * hypEps σ i)) =
      hypEps σ j.swap * σ r * hypEps σ i := by
    rw [σ.map_mul, map_neg]
    calc σ.invOne * (σ (hypEps σ j) * σ.invOne * (-σ r) * σ.invOne * (σ 1 * hypEps σ i))
        = (-σ.invOne * σ (hypEps σ j) * σ.invOne) * σ r * (σ.invOne * σ 1) * hypEps σ i := by
          simp only [neg_mul, mul_neg, mul_assoc]
      _ = hypEps σ j.swap * σ r * hypEps σ i := by
          rw [neg_invOne_mul_map_hypEps, σ.invOne_mul_map_one, mul_one]
  rw [heq]

/-- Action of `longRootTransvection L₀ hij hij' r` on any `hypBasis k` with `k ≠ j` and
`k ≠ i.swap`. -/
theorem longRootTransvection_apply_hypBasis_of_ne {m : ℕ} (L₀ : OddFormParameter hB₀)
    {i j k : Fin m ⊕ Fin m} (hij : i ≠ j) (hij' : i ≠ j.swap)
    (hkj : k ≠ j) (hki : k ≠ i.swap) (r : R) :
    ((longRootTransvection L₀ hij hij' r : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis k) = hypBasis k := by
  have h1 : hypSpaceForm σ m B₀ (hypBasis j.swap) (hypBasis k) = 0 :=
    hypSpaceForm_hypBasis_eq_zero_of_ne_swap (by simpa [swap_eq_iff] using hkj)
  have h2 : hypSpaceForm σ m B₀ (hypBasis i) (hypBasis k) = 0 :=
    hypSpaceForm_hypBasis_eq_zero_of_ne_swap hki
  rw [longRootTransvection_def, esdTransvectionEquiv_apply, esdTransvectionMap_apply,
    (hypSpaceForm σ m B₀).map_smul_left, h1, h2]
  simp

/-- Action of `longRootTransvection L₀ hij hij' r` on `{0} × V₀` is the identity. -/
@[simp, grind =]
theorem longRootTransvection_apply_inr {m : ℕ} (L₀ : OddFormParameter hB₀)
    {i j : Fin m ⊕ Fin m} (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) (v₀ : V₀) :
    ((longRootTransvection L₀ hij hij' r : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (0, v₀) = (0, v₀) := by
  have h1 : hypSpaceForm σ m B₀ (hypBasis j.swap) (0, v₀) = 0 := hypSpaceForm_hypBasis_inr _ v₀
  have h2 : hypSpaceForm σ m B₀ (hypBasis i) (0, v₀) = 0 := hypSpaceForm_hypBasis_inr _ v₀
  rw [longRootTransvection_def, esdTransvectionEquiv_apply, esdTransvectionMap_apply,
    (hypSpaceForm σ m B₀).map_smul_left, h1, h2]
  simp

private lemma hypSpace_ext_basis {m : ℕ} (L₀ : OddFormParameter hB₀)
    {g₁ g₂ : OddHyperbolicGroup m L₀}
    (hv₀ : ∀ v₀ : V₀, ((g₁ : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (0, v₀) =
      ((g₂ : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (0, v₀))
    (hb : ∀ k : Fin m ⊕ Fin m, ((g₁ : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis k) =
      ((g₂ : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis k)) :
    g₁ = g₂ := by
  classical
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  have hdec : w = (0, w.2) + ∑ k : Fin m, (MulOpposite.op (w.1 k).1 • hypBasis (Sum.inl k) +
      MulOpposite.op (w.1 k).2 • hypBasis (Sum.inr k)) := by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · simp only [Prod.fst_add, Pi.add_apply, Pi.zero_apply, zero_add, Prod.fst_sum,
        Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · simp [Prod.snd_sum]
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec]
  simp only [map_add, map_sum, map_smul, hv₀, hb]

private lemma ne_swap_self {α : Type*} (i : α ⊕ α) : i ≠ i.swap := by
  cases i <;> simp

/-- Additivity of `longRootTransvection` in the scalar parameter `r`. -/
theorem longRootTransvection_add {m : ℕ} (L₀ : OddFormParameter hB₀) {i j : Fin m ⊕ Fin m}
    (hij : i ≠ j) (hij' : i ≠ j.swap) (r₁ r₂ : R) :
    longRootTransvection L₀ hij hij' (r₁ + r₂) =
      longRootTransvection L₀ hij hij' r₁ * longRootTransvection L₀ hij hij' r₂ := by
  apply hypSpace_ext_basis L₀
  · intro v₀; simp
  · intro k
    simp only [Subgroup.coe_mul, mul_apply_eq_comp]
    rcases eq_or_ne k j with hkj | hkj
    · subst k
      rw [longRootTransvection_apply_hypBasis_left, longRootTransvection_apply_hypBasis_left,
        LinearEquiv.map_add, LinearEquiv.map_smul, longRootTransvection_apply_hypBasis_left]
      rw [longRootTransvection_apply_hypBasis_of_ne L₀ hij hij' hij (ne_swap_self i) r₁]
      simp only [add_smul, MulOpposite.op_add]; abel
    · rcases eq_or_ne k i.swap with hki | hki
      · subst k
        rw [longRootTransvection_apply_hypBasis_swap, longRootTransvection_apply_hypBasis_swap,
          LinearEquiv.map_add, LinearEquiv.map_smul, longRootTransvection_apply_hypBasis_swap]
        rw [longRootTransvection_apply_hypBasis_of_ne L₀ hij hij'
          (ne_swap_self j).symm (fun h ↦ hij (swap_inj_iff.mp h).symm) r₁]
        simp only [map_add, add_smul, MulOpposite.op_add, mul_add, add_mul]; abel
      · rw [longRootTransvection_apply_hypBasis_of_ne L₀ hij hij' hkj hki,
          longRootTransvection_apply_hypBasis_of_ne L₀ hij hij' hkj hki,
          longRootTransvection_apply_hypBasis_of_ne L₀ hij hij' hkj hki]

/-- Inverse of `longRootTransvection L₀ hij hij' r` is `longRootTransvection L₀ hij hij' (-r)`. -/
theorem longRootTransvection_inv {m : ℕ} (L₀ : OddFormParameter hB₀) {i j : Fin m ⊕ Fin m}
    (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) :
    (longRootTransvection L₀ hij hij' r)⁻¹ = longRootTransvection L₀ hij hij' (-r) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← longRootTransvection_add, neg_add_cancel]
  apply hypSpace_ext_basis L₀ <;> simp [longRootTransvection_def]

/-- Root symmetry for long-root transvections:
`T_{i, j}(r) = T_{-j, -i}(ε_{-j} σ(r) ε_i)`. -/
theorem longRootTransvection_swap {m : ℕ} (L₀ : OddFormParameter hB₀) {i j : Fin m ⊕ Fin m}
    (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) :
    longRootTransvection L₀ hij hij' r =
      longRootTransvection (i := j.swap) (j := i.swap) L₀
        (fun h ↦ hij (by cases i <;> cases j <;> simp_all))
        (fun h ↦ hij' (by cases i <;> cases j <;> simp_all))
        (hypEps σ j.swap * σ r * hypEps σ i) := by
  let s : R := hypEps σ j.swap * σ r * hypEps σ i
  have hij_s : j.swap ≠ i.swap := fun h ↦ hij (by cases i <;> cases j <;> simp_all)
  have hij'_s : j.swap ≠ i.swap.swap := fun h ↦ hij' (by cases i <;> cases j <;> simp_all)
  have hσs : hypEps σ i * σ s * hypEps σ j.swap = r := by
    simp only [s, σ.map_mul, σ.involutive]
    have hL : hypEps σ i * σ (hypEps σ i) * σ.invOne = 1 :=
      hypEps_mul_map_hypEps_mul_invOne σ i
    have hR : σ.invOne * σ (hypEps σ j.swap) * hypEps σ j.swap = 1 :=
      invOne_mul_map_hypEps_mul_hypEps σ j.swap
    calc hypEps σ i * (σ (hypEps σ i) * σ.invOne * (r * σ.invOne * σ (hypEps σ j.swap))) *
            hypEps σ j.swap
        = (hypEps σ i * σ (hypEps σ i) * σ.invOne) * r *
            (σ.invOne * σ (hypEps σ j.swap) * hypEps σ j.swap) := by simp only [mul_assoc]
      _ = r := by rw [hL, one_mul, hR, mul_one]
  apply hypSpace_ext_basis L₀
  · intro v₀; simp
  · intro k
    rcases eq_or_ne k j with hkj | hkj
    · subst k
      rw [longRootTransvection_apply_hypBasis_left]
      have hsw := longRootTransvection_apply_hypBasis_swap L₀ hij_s hij'_s s
      simp only [Sum.swap_swap, hσs] at hsw
      exact hsw.symm
    · rcases eq_or_ne k i.swap with hki | hki
      · subst k
        rw [longRootTransvection_apply_hypBasis_swap]
        simp
      · rw [longRootTransvection_apply_hypBasis_of_ne L₀ hij hij' hkj hki,
          longRootTransvection_apply_hypBasis_of_ne L₀ hij_s hij'_s hki
            (by simpa [Sum.swap_swap] using hkj)]

/-- **Chevalley commutator relation** for long-root transvections:
when `m ≥ 1` (`[NeZero m]`) and `i, j ∉ {inl 0, inr 0}` with `i ≠ ±j`,
`⁅T_{i, 1}(r), T_{1, j}(1)⁆ = T_{i, j}(r)`. -/
theorem commutatorElement_longRootTransvection {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {i j : Fin m ⊕ Fin m}
    (hi1 : i ≠ Sum.inl 0) (hi1' : i ≠ Sum.inr 0)
    (h1j : Sum.inl 0 ≠ j) (h1j' : Sum.inl 0 ≠ j.swap)
    (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) :
    ⁅longRootTransvection L₀ hi1 hi1' r, longRootTransvection L₀ h1j h1j' 1⁆ =
      longRootTransvection L₀ hij hij' r := by
  have hi1_swap : i ≠ (Sum.inl 0).swap := hi1'
  change ⁅longRootTransvection L₀ hi1 hi1_swap r, longRootTransvection L₀ h1j h1j' 1⁆ =
    longRootTransvection L₀ hij hij' r
  rw [commutatorElement_def, longRootTransvection_inv (hij' := hi1_swap),
    longRootTransvection_inv (hij' := h1j')]
  apply hypSpace_ext_basis L₀
  · intro v₀
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, longRootTransvection_apply_inr]
  · intro k
    have hg_fix : ∀ z : Fin m ⊕ Fin m, z ≠ Sum.inl 0 → z ≠ i.swap →
        ((longRootTransvection L₀ hi1 hi1_swap r : OddHyperbolicGroup m L₀) :
            ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀))
          (hypBasis z) = hypBasis z :=
      fun z hz1 hz2 ↦ longRootTransvection_apply_hypBasis_of_ne L₀ hi1 hi1_swap hz1 hz2 r
    have hg_inv_fix : ∀ z : Fin m ⊕ Fin m, z ≠ Sum.inl 0 → z ≠ i.swap →
        ((longRootTransvection L₀ hi1 hi1_swap (-r) : OddHyperbolicGroup m L₀) :
            ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀))
          (hypBasis z) = hypBasis z :=
      fun z hz1 hz2 ↦ longRootTransvection_apply_hypBasis_of_ne L₀ hi1 hi1_swap hz1 hz2 (-r)
    have hh_fix : ∀ z : Fin m ⊕ Fin m, z ≠ j → z ≠ Sum.inr 0 →
        ((longRootTransvection L₀ h1j h1j' 1 : OddHyperbolicGroup m L₀) :
            ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀))
          (hypBasis z) = hypBasis z :=
      fun z hz1 hz2 ↦ longRootTransvection_apply_hypBasis_of_ne L₀ h1j h1j' hz1 hz2 1
    have hh_inv_fix : ∀ z : Fin m ⊕ Fin m, z ≠ j → z ≠ Sum.inr 0 →
        ((longRootTransvection L₀ h1j h1j' (-1) : OddHyperbolicGroup m L₀) :
            ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀))
          (hypBasis z) = hypBasis z :=
      fun z hz1 hz2 ↦ longRootTransvection_apply_hypBasis_of_ne L₀ h1j h1j' hz1 hz2 (-1)
    have hij_swap : i.swap ≠ j := fun h0 ↦ hij' (swap_eq_iff.mp h0)
    have hi_neg1 : i.swap ≠ Sum.inr 0 := fun h0 ↦ hi1 (swap_inj_iff.mp h0)
    have hjs1 : j.swap ≠ Sum.inl 0 := fun h0 ↦ h1j' h0.symm
    have hjs_neg1 : j.swap ≠ Sum.inr 0 := fun h0 ↦ h1j (swap_inj_iff.mp h0).symm
    have hjs_is : j.swap ≠ i.swap := fun h0 ↦ hij (swap_inj_iff.mp h0).symm
    simp only [Subgroup.coe_mul, mul_apply_eq_comp]
    rcases eq_or_ne k j with hkj_eq | hkj
    · subst k
      rw [longRootTransvection_apply_hypBasis_left L₀ h1j h1j' (-1)]
      simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
      rw [hg_inv_fix j h1j.symm hij_swap.symm,
        longRootTransvection_apply_hypBasis_left L₀ hi1 hi1_swap (-r)]
      simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
      rw [longRootTransvection_apply_hypBasis_left L₀ h1j h1j' 1,
        hh_fix (Sum.inl 0) h1j Sum.inl_ne_inr, hh_fix i hij hi1']
      simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
      rw [hg_fix j h1j.symm hij_swap.symm,
        longRootTransvection_apply_hypBasis_left L₀ hi1 hi1_swap r,
        hg_fix i hi1 (ne_swap_self i), longRootTransvection_apply_hypBasis_left L₀ hij hij' r]
      simp only [MulOpposite.op_neg, neg_smul, MulOpposite.op_one, one_smul]
      abel
    · rcases eq_or_ne k i.swap with hki_eq | hki
      · subst k
        rw [hh_inv_fix i.swap hij_swap hi_neg1,
          longRootTransvection_apply_hypBasis_swap L₀ hi1 hi1_swap (-r)]
        simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
        rw [hh_fix i.swap hij_swap hi_neg1,
          longRootTransvection_apply_hypBasis_swap L₀ h1j h1j' 1]
        simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
        rw [longRootTransvection_apply_hypBasis_swap L₀ hi1 hi1_swap r,
          hg_fix (Sum.inl 0).swap Sum.inr_ne_inl hi_neg1.symm, hg_fix j.swap hjs1 hjs_is,
          longRootTransvection_apply_hypBasis_swap L₀ hij hij' r]
        simp only [Sum.swap_inl, hypEps_inr, hypEps_inl, map_neg, neg_mul, mul_neg,
          neg_neg, one_mul, smul_add, right_smul_eq, MulOpposite.op_neg, neg_smul]
        have hsc1 : hypEps σ j.swap * σ 1 * σ.invOne * (σ r * hypEps σ i) =
            hypEps σ j.swap * σ r * hypEps σ i := by
          simp only [mul_assoc]
          rw [← mul_assoc (σ 1) σ.invOne, σ.map_one_mul_invOne, one_mul]
        rw [hsc1]
        abel
      · rcases eq_or_ne k (Sum.inl 0) with hk1_eq | hk1
        · subst k
          rw [hh_inv_fix (Sum.inl 0) h1j Sum.inl_ne_inr,
            longRootTransvection_apply_hypBasis_left L₀ hi1 hi1_swap (-r)]
          simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
          rw [hh_fix (Sum.inl 0) h1j Sum.inl_ne_inr, hh_fix i hij hi1',
            longRootTransvection_apply_hypBasis_left L₀ hi1 hi1_swap r,
            hg_fix i hi1 (ne_swap_self i),
            longRootTransvection_apply_hypBasis_of_ne L₀ hij hij' hkj hki]
          simp only [MulOpposite.op_neg, neg_smul]; abel
        · rcases eq_or_ne k (Sum.inr 0) with hk1'_eq | hk1'
          · subst k
            rw [longRootTransvection_apply_hypBasis_of_ne L₀ hij hij' hkj hki]
            conv_lhs =>
              rw [show (Sum.inr 0 : Fin m ⊕ Fin m) = (Sum.inl 0).swap from rfl,
                longRootTransvection_apply_hypBasis_swap L₀ h1j h1j' (-1)]
              simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
              rw [hg_inv_fix (Sum.inl 0).swap Sum.inr_ne_inl hi_neg1.symm,
                hg_inv_fix j.swap hjs1 hjs_is,
                longRootTransvection_apply_hypBasis_swap L₀ h1j h1j' 1,
                hh_fix j.swap (ne_swap_self j).symm hjs_neg1]
              simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
              rw [hg_fix (Sum.inl 0).swap Sum.inr_ne_inl hi_neg1.symm,
                hg_fix j.swap hjs1 hjs_is]
            simp only [map_neg, neg_mul, mul_neg, MulOpposite.op_neg, neg_smul]
            abel
          · rw [hh_inv_fix k hkj hk1', hg_inv_fix k hk1 hki, hh_fix k hkj hk1', hg_fix k hk1 hki,
              longRootTransvection_apply_hypBasis_of_ne L₀ hij hij' hkj hki]

end ElementaryHyperbolic

end PaperLib.OddUnitary
