/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Handle Chain Complexes, Handle Slides, Smale Cancellation, and Smith Normal Form

This module develops the algebraic chain-complex foundations of Morse handlebody calculus over an
arbitrary commutative ring `R`, together with Reidemeister torsion invariance over fields and
Smith normal form reduction over `ℤ`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.LowDimTopology.DehnWuHandle.HandleChainComplex`: a finitely supported `ℤ`-graded
  free chain complex presented by explicit incidence matrices `D_k : C_{k+1} → C_k` satisfying
  `D_k * D_{k+1} = 0`.
* `PaperLib.LowDimTopology.DehnWuHandle.HandleChainComplex.toChainComplex`: the associated object
  of `ChainComplex (ModuleCat R) ℤ`.
* `PaperLib.LowDimTopology.DehnWuHandle.HandleChainComplex.handleBasis`: the canonical ordered
  handle basis in each degree.
* `PaperLib.LowDimTopology.DehnWuHandle.HandleChainComplex.eulerCharacteristic`: the alternating
  sum of handle ranks.
* `PaperLib.LowDimTopology.DehnWuHandle.HandleChainComplex.basisChange`: graded invertible basis
  change by a family `P_k ∈ GL (Fin (C.rank k)) R`.
* `PaperLib.LowDimTopology.DehnWuHandle.HandleChainComplex.handleSlide`: elementary handle slide
  in degree `k` implemented by a transvection matrix `Matrix.transvection i j c`.
* `PaperLib.LowDimTopology.DehnWuHandle.schurComplementEntry` and
  `PaperLib.LowDimTopology.DehnWuHandle.HandleChainComplex.smaleCancellation`: algebraic Smale
  `(k, k+1)`-handle cancellation along a unit incidence entry `D_k(j₀, i₀) = u ∈ Rˣ`, updating the
  degree-`k` differential by the Schur complement.

## Main results

* `PaperLib.LowDimTopology.DehnWuHandle.handleSlide_elementaryAut_homologyIso`: elementary handle
  slides induce isomorphisms on all homology modules.
* `PaperLib.LowDimTopology.DehnWuHandle.handleSlide_reidemeisterTorsion_eq`: over any field `F`,
  elementary handle slides preserve Reidemeister torsion with respect to the canonical handle
  bases.
* `PaperLib.LowDimTopology.DehnWuHandle.smaleCancellation_unitIncidence_homologyIso`: algebraic
  Smale cancellation along a unit incidence entry is a strong deformation retraction and therefore
  induces isomorphisms on all homology modules while preserving Euler characteristic.
* `PaperLib.LowDimTopology.DehnWuHandle.smithNormalForm_handleReduction`: over `ℤ`, graded
  unimodular basis changes put any single degree-`k` incidence matrix into diagonal Smith normal
  form with nonzero elementary divisors; unit elementary divisors yield immediately cancellable
  Smale handle pairs.
* Concrete non-vacuity witnesses: sphere handle complexes, the real projective plane handle
  complex, and a cancellable three-handle complex exhibiting explicit slides and cancellation.
-/

public section

noncomputable section

open CategoryTheory Matrix Module

namespace PaperLib.LowDimTopology.DehnWuHandle

universe u

/-! ### 1. Finite Graded Handlebody Cellular Chain Complex -/

/-- A finitely supported `ℤ`-graded cellular/handle chain complex over a commutative ring `R`,
presented by its handle ranks `rank k` and algebraic incidence matrices
`incidence k : Matrix (Fin (rank k)) (Fin (rank (k + 1))) R` representing `∂_{k+1} : C_{k+1} → C_k`
with `(incidence k) j i = ⟨∂ h^{k+1}_i, h^k_j⟩`. -/
structure HandleChainComplex (R : Type u) [CommRing R] where
  /-- Number of `k`-handles in each integer degree `k`. -/
  rank : ℤ → ℕ
  /-- Only finitely many degrees carry handles. -/
  finite_support : {k : ℤ | rank k ≠ 0}.Finite
  /-- Algebraic incidence matrix `D_k : C_{k+1} → C_k`. -/
  incidence : ∀ k : ℤ, Matrix (Fin (rank k)) (Fin (rank (k + 1))) R
  /-- Chain complex relation `D_k * D_{k+1} = 0` for every degree `k`. -/
  incidence_comp : ∀ k : ℤ, incidence k * incidence (k + 1) = 0

namespace HandleChainComplex

variable {R : Type u} [CommRing R]

/-- The `ℤ`-graded chain complex of `R`-modules associated to a `HandleChainComplex R`. -/
@[expose] def toChainComplex (C : HandleChainComplex R) : ChainComplex (ModuleCat R) ℤ :=
  ChainComplex.of
    (fun k ↦ ModuleCat.of R (Fin (C.rank k) → R))
    (fun k ↦ ModuleCat.ofHom (Matrix.toLin' (C.incidence k)))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        ← Matrix.toLin'_mul, C.incidence_comp k, map_zero])

@[simp]
theorem toChainComplex_d (C : HandleChainComplex R) (k : ℤ) :
    C.toChainComplex.d (k + 1) k = ModuleCat.ofHom (Matrix.toLin' (C.incidence k)) := by
  simp [toChainComplex]

theorem toChainComplex_d_apply (C : HandleChainComplex R) (k : ℤ)
    (x : Fin (C.rank (k + 1)) → R) :
    (C.toChainComplex.d (k + 1) k).hom x = C.incidence k *ᵥ x := by
  simp only [toChainComplex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact Matrix.toLin'_apply (C.incidence k) x

/-- The canonical ordered handle basis of `C.toChainComplex.X k`. -/
def handleBasis (C : HandleChainComplex R) (k : ℤ) :
    Basis (Fin (C.rank k)) R (C.toChainComplex.X k) :=
  Pi.basisFun R (Fin (C.rank k))

@[simp]
theorem handleBasis_apply (C : HandleChainComplex R) (k : ℤ) (i : Fin (C.rank k)) :
    C.handleBasis k i = Pi.single i 1 := by
  unfold handleBasis
  exact Pi.basisFun_apply R (Fin (C.rank k)) i

@[simp]
theorem handleBasis_repr (C : HandleChainComplex R) (k : ℤ)
    (x : Fin (C.rank k) → R) (i : Fin (C.rank k)) :
    (C.handleBasis k).repr x i = x i := by
  unfold handleBasis
  exact Pi.basisFun_repr R (Fin (C.rank k)) x i

/-- The Euler characteristic `∑_k (-1)^k rank(C_k)` of a finite handle chain complex. -/
def eulerCharacteristic (C : HandleChainComplex R) : ℤ :=
  ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (C.rank k : ℤ)

theorem eulerCharacteristic_def (C : HandleChainComplex R) :
    C.eulerCharacteristic = ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (C.rank k : ℤ) := by
  unfold eulerCharacteristic
  rfl

private theorem eulerCharacteristic_support_subset (C : HandleChainComplex R) :
    Function.support (fun k : ℤ ↦ (k.negOnePow : ℤ) * (C.rank k : ℤ)) ⊆
      {k : ℤ | C.rank k ≠ 0} := by
  intro k hk
  simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hk ⊢
  intro h0
  exact hk (by simp [h0])

theorem eulerCharacteristic_eq_sum (C : HandleChainComplex R) :
    C.eulerCharacteristic =
      ∑ k ∈ C.finite_support.toFinset, (k.negOnePow : ℤ) * (C.rank k : ℤ) := by
  rw [eulerCharacteristic_def, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ C.finite_support.mem_toFinset.mpr (C.eulerCharacteristic_support_subset hk)

theorem eulerCharacteristic_eq_sum_of_subset (C : HandleChainComplex R) {s : Finset ℤ}
    (hs : {k : ℤ | C.rank k ≠ 0} ⊆ (s : Set ℤ)) :
    C.eulerCharacteristic = ∑ k ∈ s, (k.negOnePow : ℤ) * (C.rank k : ℤ) := by
  rw [eulerCharacteristic_def, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs (C.eulerCharacteristic_support_subset hk)

/-- Graded change of basis of a `HandleChainComplex R` by invertible matrices
`P k ∈ GL (Fin (C.rank k)) R`, conjugating `D_k` to `P_k * D_k * P_{k+1}⁻¹`. -/
@[expose] def basisChange (C : HandleChainComplex R)
    (P : ∀ k : ℤ, GL (Fin (C.rank k)) R) : HandleChainComplex R where
  rank := C.rank
  finite_support := C.finite_support
  incidence k := (P k).val * C.incidence k * (P (k + 1))⁻¹.val
  incidence_comp k := by
    have hmul : (P (k + 1))⁻¹.val * (P (k + 1)).val = 1 := (P (k + 1)).inv_val
    calc
      ((P k).val * C.incidence k * (P (k + 1))⁻¹.val) *
          ((P (k + 1)).val * C.incidence (k + 1) * (P (k + 1 + 1))⁻¹.val)
        = (P k).val * C.incidence k *
            (((P (k + 1))⁻¹.val * (P (k + 1)).val) * C.incidence (k + 1)) *
            (P (k + 1 + 1))⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = (P k).val * (C.incidence k * C.incidence (k + 1)) * (P (k + 1 + 1))⁻¹.val := by
          rw [hmul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [C.incidence_comp k, Matrix.mul_zero, Matrix.zero_mul]

@[simp]
theorem basisChange_rank (C : HandleChainComplex R)
    (P : ∀ k : ℤ, GL (Fin (C.rank k)) R) (k : ℤ) :
    (C.basisChange P).rank k = C.rank k :=
  rfl

@[simp]
theorem basisChange_incidence (C : HandleChainComplex R)
    (P : ∀ k : ℤ, GL (Fin (C.rank k)) R) (k : ℤ) :
    (C.basisChange P).incidence k = (P k).val * C.incidence k * (P (k + 1))⁻¹.val :=
  rfl

@[simp]
theorem basisChange_eulerCharacteristic (C : HandleChainComplex R)
    (P : ∀ k : ℤ, GL (Fin (C.rank k)) R) :
    (C.basisChange P).eulerCharacteristic = C.eulerCharacteristic := by
  simp [eulerCharacteristic_def]

@[simp]
theorem basisChange_one (C : HandleChainComplex R) :
    C.basisChange (fun _ ↦ 1) = C := by
  cases C
  simp [basisChange]

theorem basisChange_basisChange (C : HandleChainComplex R)
    (P Q : ∀ k : ℤ, GL (Fin (C.rank k)) R) :
    (C.basisChange P).basisChange Q = C.basisChange (fun k ↦ Q k * P k) := by
  cases C with
  | mk rank fin inc comp =>
    dsimp only [basisChange]
    congr 1
    funext k
    have h2 : (Q (k + 1) * P (k + 1))⁻¹.val = (P (k + 1))⁻¹.val * (Q (k + 1))⁻¹.val := by
      rw [_root_.mul_inv_rev]; rfl
    rw [Units.val_mul, h2]
    simp only [Matrix.mul_assoc]

/-- The explicit chain isomorphism `C.toChainComplex ≅ (C.basisChange P).toChainComplex` induced
by a graded basis change `P`. -/
def basisChangeIso (C : HandleChainComplex R)
    (P : ∀ k : ℤ, GL (Fin (C.rank k)) R) :
    C.toChainComplex ≅ (C.basisChange P).toChainComplex where
  hom := ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (Matrix.toLin' (P k).val))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      simp only [toChainComplex_d]
      change (Matrix.toLin' ((P k).val * C.incidence k * (P (k + 1))⁻¹.val)).comp
          (Matrix.toLin' (P (k + 1)).val) =
        (Matrix.toLin' (P k).val).comp (Matrix.toLin' (C.incidence k))
      have hmul : (P (k + 1))⁻¹.val * (P (k + 1)).val = 1 := (P (k + 1)).inv_val
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        hmul, Matrix.mul_one])
  inv := ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (Matrix.toLin' (P k)⁻¹.val))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      simp only [toChainComplex_d]
      change (Matrix.toLin' (C.incidence k)).comp (Matrix.toLin' (P (k + 1))⁻¹.val) =
        (Matrix.toLin' (P k)⁻¹.val).comp
          (Matrix.toLin' ((P k).val * C.incidence k * (P (k + 1))⁻¹.val))
      have hmul : (P k)⁻¹.val * (P k).val = 1 := (P k).inv_val
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hmul, Matrix.one_mul])
  hom_inv_id := by
    ext k : 2
    change (Matrix.toLin' (P k)⁻¹.val).comp (Matrix.toLin' (P k).val) = LinearMap.id
    have hmul : (P k)⁻¹.val * (P k).val = 1 := (P k).inv_val
    rw [← Matrix.toLin'_mul, hmul, Matrix.toLin'_one]
  inv_hom_id := by
    ext k : 2
    change (Matrix.toLin' (P k).val).comp (Matrix.toLin' (P k)⁻¹.val) = LinearMap.id
    have hmul : (P k).val * (P k)⁻¹.val = 1 := (P k).val_inv
    rw [← Matrix.toLin'_mul, hmul, Matrix.toLin'_one]

@[simp]
theorem basisChangeIso_hom_f (C : HandleChainComplex R)
    (P : ∀ k : ℤ, GL (Fin (C.rank k)) R) (k : ℤ) :
    (C.basisChangeIso P).hom.f k = ModuleCat.ofHom (Matrix.toLin' (P k).val) := by
  unfold basisChangeIso
  rfl

/-- Graded basis changes induce isomorphisms on all homology modules. -/
def basisChangeHomologyIso (C : HandleChainComplex R)
    (P : ∀ k : ℤ, GL (Fin (C.rank k)) R) (n : ℤ) :
    C.toChainComplex.homology n ≅ (C.basisChange P).toChainComplex.homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℤ) n).mapIso
    (C.basisChangeIso P)

/-! ### 2. Handle Slide Calculus and Invariance of Homology and Reidemeister Torsion -/

/-- A transvection matrix `Matrix.transvection i j c` packaged as an element of `GL n R`. -/
@[expose] def handleSlideTransvectionGL {n : Type*} [DecidableEq n] [Fintype n]
    {i j : n} (hij : i ≠ j) (c : R) : GL n R where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel, Matrix.transvection_zero]

/-- The graded `GL` family implementing a single handle slide in degree `k`. -/
@[expose] def handleSlideGL (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) (d : ℤ) : GL (Fin (C.rank d)) R :=
  if h : d = k then h ▸ handleSlideTransvectionGL hij c else 1

private theorem handleSlideGL_self (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) :
    C.handleSlideGL k hij c k = handleSlideTransvectionGL hij c := by
  simp [handleSlideGL]

private theorem handleSlideGL_ne (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) {d : ℤ} (hd : d ≠ k) :
    C.handleSlideGL k hij c d = 1 := by
  simp [handleSlideGL, hd]

/-- Elementary handle slide in degree `k`: sliding `k`-handle `j` over `k`-handle `i` with
multiplicity `c : R`, realized as `basisChange` by `Matrix.transvection i j c` in degree `k`. -/
@[expose] def handleSlide (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) : HandleChainComplex R :=
  C.basisChange (C.handleSlideGL k hij c)

@[simp]
theorem handleSlide_rank (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) (d : ℤ) :
    (C.handleSlide k hij c).rank d = C.rank d :=
  rfl

@[simp]
theorem handleSlide_incidence_eq (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) :
    (C.handleSlide k hij c).incidence k = Matrix.transvection i j c * C.incidence k := by
  have hk1 : k + 1 ≠ k := by omega
  simp [handleSlide, basisChange_incidence, handleSlideGL_self, handleSlideGL_ne, hk1,
    handleSlideTransvectionGL]

theorem handleSlide_incidence_pred (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) :
    (C.handleSlide k hij c).incidence (k - 1) =
      C.incidence (k - 1) *
        (Matrix.transvection (i.cast (by ring_nf)) (j.cast (by ring_nf)) (-c)) := by
  have hk1 : k - 1 ≠ k := by omega
  simp only [handleSlide, basisChange_incidence, handleSlideGL_ne C k hij c hk1,
    Units.val_one, Matrix.one_mul]
  congr 1
  have hsub : k - 1 + 1 = k := sub_add_cancel k 1
  generalize_proofs hp1
  revert hp1
  generalize k - 1 + 1 = d at hsub ⊢
  subst hsub
  intro _
  simp [handleSlideGL_self, handleSlideTransvectionGL]

theorem handleSlide_incidence_ne (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) {d : ℤ} (hdk : d ≠ k) (hdp : d ≠ k - 1) :
    (C.handleSlide k hij c).incidence d = C.incidence d := by
  have hd1 : d + 1 ≠ k := by omega
  simp [handleSlide, basisChange_incidence, handleSlideGL_ne C k hij c hdk,
    handleSlideGL_ne C k hij c hd1]

/-- Explicit chain isomorphism `C.toChainComplex ≅ (C.handleSlide k hij c).toChainComplex`. -/
def handleSlideIso (C : HandleChainComplex R) (k : ℤ)
    {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) :
    C.toChainComplex ≅ (C.handleSlide k hij c).toChainComplex :=
  C.basisChangeIso (C.handleSlideGL k hij c)

end HandleChainComplex

/-- Elementary handle slides preserve Euler characteristic. -/
@[simp]
theorem handleSlide_eulerCharacteristic {R : Type u} [CommRing R] (C : HandleChainComplex R)
    (k : ℤ) {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) :
    (C.handleSlide k hij c).eulerCharacteristic = C.eulerCharacteristic :=
  C.basisChange_eulerCharacteristic (C.handleSlideGL k hij c)

/-- Sliding with multiplicity `0` leaves the handle chain complex unchanged. -/
@[simp]
theorem handleSlide_zero {R : Type u} [CommRing R] (C : HandleChainComplex R)
    (k : ℤ) {i j : Fin (C.rank k)} (hij : i ≠ j) :
    C.handleSlide k hij 0 = C := by
  have hP : C.handleSlideGL k hij 0 = fun _ ↦ 1 := by
    funext d
    by_cases h : d = k
    · subst h
      ext a b
      simp [HandleChainComplex.handleSlideGL, HandleChainComplex.handleSlideTransvectionGL,
        Matrix.transvection_zero]
    · simp [HandleChainComplex.handleSlideGL, h]
  rw [HandleChainComplex.handleSlide, hP, HandleChainComplex.basisChange_one]

/-- Composing two handle slides along the same handle pair adds their multiplicities. -/
theorem handleSlide_add {R : Type u} [CommRing R] (C : HandleChainComplex R)
    (k : ℤ) {i j : Fin (C.rank k)} (hij : i ≠ j) (c₁ c₂ : R) :
    (C.handleSlide k hij c₁).handleSlide k hij c₂ = C.handleSlide k hij (c₁ + c₂) := by
  change (C.basisChange (C.handleSlideGL k hij c₁)).basisChange (C.handleSlideGL k hij c₂) =
    C.basisChange (C.handleSlideGL k hij (c₁ + c₂))
  rw [HandleChainComplex.basisChange_basisChange]
  congr 1
  funext d
  by_cases h : d = k
  · subst h
    ext a b
    have hmul :
        Matrix.transvection i j c₂ * Matrix.transvection i j c₁ =
          Matrix.transvection i j (c₁ + c₂) := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_comm]
    simpa [HandleChainComplex.handleSlideGL, HandleChainComplex.handleSlideTransvectionGL] using
      congr_fun (congr_fun hmul a) b
  · simp [HandleChainComplex.handleSlideGL, h]

/-- Undoing a handle slide with `-c` recovers the original handle chain complex. -/
@[simp]
theorem handleSlide_inv {R : Type u} [CommRing R] (C : HandleChainComplex R)
    (k : ℤ) {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) :
    (C.handleSlide k hij c).handleSlide k hij (-c) = C := by
  rw [handleSlide_add, add_neg_cancel, handleSlide_zero]

/-- Explicit homology isomorphism induced by an elementary handle slide. -/
def handleSlideHomologyIso {R : Type u} [CommRing R] (C : HandleChainComplex R)
    (k : ℤ) {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) (n : ℤ) :
    C.toChainComplex.homology n ≅ (C.handleSlide k hij c).toChainComplex.homology n :=
  C.basisChangeHomologyIso (C.handleSlideGL k hij c) n

/-- Elementary handle slides induce isomorphisms on all homology modules. -/
theorem handleSlide_elementaryAut_homologyIso {R : Type u} [CommRing R] (C : HandleChainComplex R)
    (k : ℤ) {i j : Fin (C.rank k)} (hij : i ≠ j) (c : R) (n : ℤ) :
    Nonempty (C.toChainComplex.homology n ≅ (C.handleSlide k hij c).toChainComplex.homology n) :=
  ⟨handleSlideHomologyIso C k hij c n⟩

/-- Over any field `F`, elementary handle slides preserve the Reidemeister torsion of the
handle chain complex with respect to the canonical handle bases. -/
theorem handleSlide_reidemeisterTorsion_eq {F : Type u} [Field F] (C : HandleChainComplex F)
    (k : ℤ) {i j : Fin (C.rank k)} (hij : i ≠ j) (c : F) :
    (C.handleSlide k hij c).toChainComplex.reidemeisterTorsion (C.handleSlide k hij c).handleBasis =
      C.toChainComplex.reidemeisterTorsion C.handleBasis := by
  let c' : ∀ d : ℤ, Basis (Fin (C.rank d)) F ((C.handleSlide k hij c).toChainComplex.X d) :=
    (C.handleSlide k hij c).handleBasis
  have htor := HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det_toMatrix
    (C := C.toChainComplex) (D := (C.handleSlide k hij c).toChainComplex)
    (c := C.handleBasis) (e := C.handleSlideIso k hij c) c'
  have hterm : ∀ d : ℤ,
      (LinearMap.toMatrix (C.handleBasis d) (c' d)
        ((C.handleSlideIso k hij c).hom.f d).hom).det = 1 := by
    intro d
    have hmat :
        LinearMap.toMatrix (C.handleBasis d) (c' d)
          ((C.handleSlideIso k hij c).hom.f d).hom = (C.handleSlideGL k hij c d).val := by
      change LinearMap.toMatrix (Pi.basisFun F _) (Pi.basisFun F _)
        (Matrix.toLin' (C.handleSlideGL k hij c d).val) = _
      exact LinearMap.toMatrix'_toLin' _
    rw [hmat]
    by_cases hd : d = k
    · subst hd
      simp [HandleChainComplex.handleSlideGL, HandleChainComplex.handleSlideTransvectionGL,
        Matrix.det_transvection_of_ne i j hij c]
    · simp [HandleChainComplex.handleSlideGL, hd]
  have hprod :
      ∏ᶠ d : ℤ,
        (LinearMap.toMatrix (C.handleBasis d) (c' d)
          ((C.handleSlideIso k hij c).hom.f d).hom).det ^ (d.negOnePow : ℤ) = 1 := by
    refine (finprod_congr fun d ↦ ?_).trans finprod_one
    rw [hterm d, one_zpow]
  change (C.handleSlide k hij c).toChainComplex.reidemeisterTorsion c' =
    C.toChainComplex.reidemeisterTorsion C.handleBasis
  rw [htor, hprod, mul_one]

/-! ### 3. Smale's Algebraic `(k, k+1)`-Handle Cancellation Theorem -/

/-- Order-preserving index embedding `Fin (n - 1) ↪ Fin n` skipping the distinguished index `p`. -/
def smaleCancellationSkipIdx {n : ℕ} (p : Fin n) : Fin (n - 1) ↪ Fin n where
  toFun r :=
    (Fin.succAbove (p.cast (Nat.sub_add_cancel (Nat.zero_lt_of_lt p.isLt)).symm) r).cast
      (Nat.sub_add_cancel (Nat.zero_lt_of_lt p.isLt))
  inj' r₁ r₂ h := by
    apply Fin.succAbove_right_injective (p := p.cast _)
    exact Fin.cast_injective _ h

theorem smaleCancellationSkipIdx_ne {n : ℕ} (p : Fin n) (r : Fin (n - 1)) :
    smaleCancellationSkipIdx p r ≠ p := by
  intro h
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.zero_lt_of_lt p.isLt)
  have h' : Fin.succAbove (p.cast hn.symm) r = p.cast hn.symm := by
    apply Fin.cast_injective hn
    exact h
  exact Fin.succAbove_ne _ r h'

private theorem sum_univ_skipIdx {n : ℕ} {M : Type*} [AddCommMonoid M]
    (p : Fin n) (f : Fin n → M) :
    ∑ x : Fin n, f x = f p + ∑ r : Fin (n - 1), f (smaleCancellationSkipIdx p r) := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.zero_lt_of_lt p.isLt)
  rw [← Equiv.sum_comp (finCongr hn), Fin.sum_univ_succAbove _ (p.cast hn.symm)]
  rfl

private theorem sum_skipIdx_eq_sub {n : ℕ} {M : Type*} [AddCommGroup M]
    (p : Fin n) (f : Fin n → M) :
    ∑ r : Fin (n - 1), f (smaleCancellationSkipIdx p r) = (∑ x : Fin n, f x) - f p :=
  eq_sub_of_add_eq' (sum_univ_skipIdx p f).symm

private theorem exists_skipIdx_eq {n : ℕ} (p : Fin n) {x : Fin n} (hx : x ≠ p) :
    ∃ r : Fin (n - 1), smaleCancellationSkipIdx p r = x := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.zero_lt_of_lt p.isLt)
  have hx' : x.cast hn.symm ≠ p.cast hn.symm := fun h ↦ hx (Fin.cast_injective hn.symm h)
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hx'
  refine ⟨r, ?_⟩
  change (Fin.succAbove (p.cast hn.symm) r).cast hn = x
  rw [hr, Fin.cast_cast, Fin.cast_eq_self]

private def predSkipIdx {n : ℕ} (p : Fin n) {x : Fin n} (hx : x ≠ p) : Fin (n - 1) :=
  Classical.choose (exists_skipIdx_eq p hx)

private theorem skipIdx_predSkipIdx {n : ℕ} (p : Fin n) {x : Fin n} (hx : x ≠ p) :
    smaleCancellationSkipIdx p (predSkipIdx p hx) = x :=
  Classical.choose_spec (exists_skipIdx_eq p hx)

private theorem predSkipIdx_skipIdx {n : ℕ} (p : Fin n) (r : Fin (n - 1)) :
    predSkipIdx p (smaleCancellationSkipIdx_ne p r) = r :=
  (smaleCancellationSkipIdx p).injective (skipIdx_predSkipIdx p (smaleCancellationSkipIdx_ne p r))

/-- Entry `(r, s)` of the Schur complement of a matrix `D` with respect to a unit pivot
`D j₀ i₀ = u`. -/
def schurComplementEntry {R : Type u} [CommRing R] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) R) (j₀ : Fin m) (i₀ : Fin n) (u : Rˣ)
    (r : Fin (m - 1)) (s : Fin (n - 1)) : R :=
  D (smaleCancellationSkipIdx j₀ r) (smaleCancellationSkipIdx i₀ s) -
    D (smaleCancellationSkipIdx j₀ r) i₀ * ((u⁻¹ : Rˣ) : R) *
      D j₀ (smaleCancellationSkipIdx i₀ s)

/-- The Schur complement matrix of `D` with respect to a unit pivot `D j₀ i₀ = u`. -/
def schurComplementMatrix {R : Type u} [CommRing R] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) R) (j₀ : Fin m) (i₀ : Fin n) (u : Rˣ) :
    Matrix (Fin (m - 1)) (Fin (n - 1)) R :=
  Matrix.of fun r s ↦ schurComplementEntry D j₀ i₀ u r s

@[simp]
theorem schurComplementMatrix_apply {R : Type u} [CommRing R] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) R) (j₀ : Fin m) (i₀ : Fin n) (u : Rˣ)
    (r : Fin (m - 1)) (s : Fin (n - 1)) :
    schurComplementMatrix D j₀ i₀ u r s = schurComplementEntry D j₀ i₀ u r s := by
  unfold schurComplementMatrix
  rfl

namespace HandleChainComplex

section SmaleCancellation

variable {R : Type u} [CommRing R] (C : HandleChainComplex R) (k : ℤ)

private def cancelRank (d : ℤ) : ℕ :=
  if d = k ∨ d = k + 1 then C.rank d - 1 else C.rank d

private theorem cancelRank_eq : cancelRank C k k = C.rank k - 1 := by simp [cancelRank]

private theorem cancelRank_succ :
    cancelRank C k (k + 1) = C.rank (k + 1) - 1 := by simp [cancelRank]

private theorem cancelRank_ne (d : ℤ) (h1 : d ≠ k) (h2 : d ≠ k + 1) :
    cancelRank C k d = C.rank d := by simp [cancelRank, h1, h2]

variable (j₀ : Fin (C.rank k)) (i₀ : Fin (C.rank (k + 1)))

/-- Unified index embedding from the cancelled complex into `C` in every degree `d`. -/
private def cancelEmbed (d : ℤ) : Fin (cancelRank C k d) → Fin (C.rank d) :=
  if h1 : d = k then
    fun r ↦ h1 ▸ smaleCancellationSkipIdx j₀ (r.cast (by rw [h1, cancelRank_eq]))
  else if h2 : d = k + 1 then
    fun r ↦ h2 ▸ smaleCancellationSkipIdx i₀ (r.cast (by rw [h2, cancelRank_succ]))
  else
    fun r ↦ r.cast (cancelRank_ne C k d h1 h2)

private theorem cancelEmbed_eq (r : Fin (cancelRank C k k)) :
    cancelEmbed C k j₀ i₀ k r = smaleCancellationSkipIdx j₀ (r.cast (cancelRank_eq C k)) := by
  simp [cancelEmbed]

private theorem cancelEmbed_succ (r : Fin (cancelRank C k (k + 1))) :
    cancelEmbed C k j₀ i₀ (k + 1) r =
      smaleCancellationSkipIdx i₀ (r.cast (cancelRank_succ C k)) := by
  have hne : k + 1 ≠ k := by omega
  simp [cancelEmbed, hne]

private theorem cancelEmbed_ne {d : ℤ} (h1 : d ≠ k) (h2 : d ≠ k + 1) (r : Fin (cancelRank C k d)) :
    cancelEmbed C k j₀ i₀ d r = r.cast (cancelRank_ne C k d h1 h2) := by
  simp [cancelEmbed, h1, h2]

private theorem sum_cancelEmbed_eq_sub (f : Fin (C.rank k) → R) :
    ∑ r : Fin (cancelRank C k k), f (cancelEmbed C k j₀ i₀ k r) =
      (∑ x : Fin (C.rank k), f x) - f j₀ := by
  rw [← Equiv.sum_comp (finCongr (cancelRank_eq C k)).symm, ← sum_skipIdx_eq_sub j₀]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [cancelEmbed_eq]; simp [finCongr]

private theorem sum_cancelEmbed_succ_sub (f : Fin (C.rank (k + 1)) → R) :
    ∑ r : Fin (cancelRank C k (k + 1)), f (cancelEmbed C k j₀ i₀ (k + 1) r) =
      (∑ y : Fin (C.rank (k + 1)), f y) - f i₀ := by
  rw [← Equiv.sum_comp (finCongr (cancelRank_succ C k)).symm, ← sum_skipIdx_eq_sub i₀]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [cancelEmbed_succ]; simp [finCongr]

private theorem sum_cancelEmbed_ne {d : ℤ} (h1 : d ≠ k) (h2 : d ≠ k + 1)
    (f : Fin (C.rank d) → R) :
    ∑ r : Fin (cancelRank C k d), f (cancelEmbed C k j₀ i₀ d r) = ∑ x : Fin (C.rank d), f x := by
  rw [← Equiv.sum_comp (finCongr (cancelRank_ne C k d h1 h2)).symm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [cancelEmbed_ne C k j₀ i₀ h1 h2]; simp [finCongr]

variable (u : Rˣ)

/-- Incidence matrix of the Smale-cancelled complex in degree `d`. -/
private def cancelIncidence (d : ℤ) :
    Matrix (Fin (cancelRank C k d)) (Fin (cancelRank C k (d + 1))) R :=
  if h : d = k then
    Matrix.of fun r s ↦
      schurComplementEntry (C.incidence k) j₀ i₀ u
        (r.cast (by rw [h, cancelRank_eq])) (s.cast (by rw [h, cancelRank_succ]))
  else
    Matrix.of fun r s ↦ C.incidence d (cancelEmbed C k j₀ i₀ d r) (cancelEmbed C k j₀ i₀ (d + 1) s)

private theorem cancelIncidence_eq (r : Fin (cancelRank C k k))
    (s : Fin (cancelRank C k (k + 1))) :
    cancelIncidence C k j₀ i₀ u k r s =
      C.incidence k (cancelEmbed C k j₀ i₀ k r) (cancelEmbed C k j₀ i₀ (k + 1) s) -
        C.incidence k (cancelEmbed C k j₀ i₀ k r) i₀ * ((u⁻¹ : Rˣ) : R) *
          C.incidence k j₀ (cancelEmbed C k j₀ i₀ (k + 1) s) := by
  simp [cancelIncidence, schurComplementEntry, cancelEmbed_eq, cancelEmbed_succ]

private theorem cancelIncidence_ne {d : ℤ} (hd : d ≠ k) (r : Fin (cancelRank C k d))
    (s : Fin (cancelRank C k (d + 1))) :
    cancelIncidence C k j₀ i₀ u d r s =
      C.incidence d (cancelEmbed C k j₀ i₀ d r) (cancelEmbed C k j₀ i₀ (d + 1) s) := by
  simp [cancelIncidence, hd]

private theorem incidence_comp_entry (d : ℤ) (a : Fin (C.rank d)) (b : Fin (C.rank (d + 1 + 1))) :
    ∑ t : Fin (C.rank (d + 1)), C.incidence d a t * C.incidence (d + 1) t b = 0 := by
  simpa [Matrix.mul_apply] using congr_fun (congr_fun (C.incidence_comp d) a) b

private theorem cancelIncidence_comp (hu : C.incidence k j₀ i₀ = (u : R)) (d : ℤ) :
    cancelIncidence C k j₀ i₀ u d * cancelIncidence C k j₀ i₀ u (d + 1) = 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hdk : d = k
  · subst hdk
    have hk1 : d + 1 ≠ d := by omega
    simp only [cancelIncidence_eq, cancelIncidence_ne C d j₀ i₀ u hk1, sub_mul,
      Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      sum_cancelEmbed_succ_sub C d j₀ i₀ (f := fun y ↦
        C.incidence d (cancelEmbed C d j₀ i₀ d r) y *
          C.incidence (d + 1) y (cancelEmbed C d j₀ i₀ (d + 1 + 1) s)),
      sum_cancelEmbed_succ_sub C d j₀ i₀ (f := fun y ↦
        C.incidence d j₀ y * C.incidence (d + 1) y (cancelEmbed C d j₀ i₀ (d + 1 + 1) s)),
      incidence_comp_entry C d, incidence_comp_entry C d, hu]
    have huinv : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := Units.inv_mul u
    linear_combination C.incidence d (cancelEmbed C d j₀ i₀ d r) i₀ *
      C.incidence (d + 1) i₀ (cancelEmbed C d j₀ i₀ (d + 1 + 1) s) * huinv
  · by_cases hdp : d + 1 = k
    · subst hdp
      simp only [cancelIncidence_ne C (d + 1) j₀ i₀ u hdk, cancelIncidence_eq, mul_sub,
        Finset.sum_sub_distrib]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [sum_cancelEmbed_eq_sub C (d + 1) j₀ i₀ (f := fun x ↦
          C.incidence d (cancelEmbed C (d + 1) j₀ i₀ d r) x *
            C.incidence (d + 1) x (cancelEmbed C (d + 1) j₀ i₀ (d + 1 + 1) s)),
        sum_cancelEmbed_eq_sub C (d + 1) j₀ i₀ (f := fun x ↦
          C.incidence d (cancelEmbed C (d + 1) j₀ i₀ d r) x * C.incidence (d + 1) x i₀),
        incidence_comp_entry C d, incidence_comp_entry C d, hu]
      have huinv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
      linear_combination C.incidence d (cancelEmbed C (d + 1) j₀ i₀ d r) j₀ *
        C.incidence (d + 1) j₀ (cancelEmbed C (d + 1) j₀ i₀ (d + 1 + 1) s) * huinv
    · simp only [cancelIncidence_ne C k j₀ i₀ u hdk, cancelIncidence_ne C k j₀ i₀ u hdp]
      have hne2 : d + 1 ≠ k + 1 := by omega
      rw [sum_cancelEmbed_ne C k j₀ i₀ hdp hne2 (f := fun x ↦
        C.incidence d (cancelEmbed C k j₀ i₀ d r) x *
          C.incidence (d + 1) x (cancelEmbed C k j₀ i₀ (d + 1 + 1) s))]
      exact incidence_comp_entry C d _ _

/-- Algebraic Smale `(k, k+1)`-handle cancellation along a unit incidence entry
`C.incidence k j₀ i₀ = u`, eliminating handles `j₀` (degree `k`) and `i₀` (degree `k + 1`) and
replacing the degree-`k` differential by its Schur complement. -/
def smaleCancellation (hu : C.incidence k j₀ i₀ = (u : R)) : HandleChainComplex R where
  rank := cancelRank C k
  finite_support := C.finite_support.subset fun d hd ↦ by
    simp only [Set.mem_ofPred_eq, cancelRank] at hd ⊢
    split_ifs at hd
    · exact fun h0 ↦ hd (by simp [h0])
    · exact hd
  incidence := cancelIncidence C k j₀ i₀ u
  incidence_comp := cancelIncidence_comp C k j₀ i₀ u hu

@[simp]
theorem smaleCancellation_rank_eq (hu : C.incidence k j₀ i₀ = (u : R)) :
    (C.smaleCancellation k j₀ i₀ u hu).rank k = C.rank k - 1 := by
  unfold smaleCancellation; exact cancelRank_eq C k

@[simp]
theorem smaleCancellation_rank_succ (hu : C.incidence k j₀ i₀ = (u : R)) :
    (C.smaleCancellation k j₀ i₀ u hu).rank (k + 1) = C.rank (k + 1) - 1 := by
  unfold smaleCancellation; exact cancelRank_succ C k

theorem smaleCancellation_rank_ne (hu : C.incidence k j₀ i₀ = (u : R))
    {d : ℤ} (h1 : d ≠ k) (h2 : d ≠ k + 1) :
    (C.smaleCancellation k j₀ i₀ u hu).rank d = C.rank d := by
  unfold smaleCancellation; exact cancelRank_ne C k d h1 h2

/-! #### Strong deformation retraction for Smale cancellation -/

/-- Degree-`d` projection `π_d : C_d → C'_d` of the Smale cancellation retraction. -/
private def cancelProjLin (d : ℤ) :
    (Fin (C.rank d) → R) →ₗ[R] (Fin (cancelRank C k d) → R) where
  toFun x r :=
    if h : d = k then
      x (cancelEmbed C k j₀ i₀ d r) -
        C.incidence k (cancelEmbed C k j₀ i₀ k (h ▸ r)) i₀ * ((u⁻¹ : Rˣ) : R) * (h ▸ x) j₀
    else
      x (cancelEmbed C k j₀ i₀ d r)
  map_add' x y := by
    ext r
    by_cases h : d = k
    · subst h; simp only [dite_true, Pi.add_apply]; ring
    · simp only [dite_eq_right_iff.mpr (fun he ↦ (h he).elim), Pi.add_apply]
  map_smul' a x := by
    ext r
    by_cases h : d = k
    · subst h; simp only [dite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [dite_eq_right_iff.mpr (fun he ↦ (h he).elim), Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]

private theorem cancelProjLin_eq (x : Fin (C.rank k) → R) (r : Fin (cancelRank C k k)) :
    cancelProjLin C k j₀ i₀ u k x r =
      x (cancelEmbed C k j₀ i₀ k r) -
        C.incidence k (cancelEmbed C k j₀ i₀ k r) i₀ * ((u⁻¹ : Rˣ) : R) * x j₀ := by
  simp [cancelProjLin]

private theorem cancelProjLin_ne {d : ℤ} (hd : d ≠ k) (x : Fin (C.rank d) → R)
    (r : Fin (cancelRank C k d)) :
    cancelProjLin C k j₀ i₀ u d x r = x (cancelEmbed C k j₀ i₀ d r) := by
  simp [cancelProjLin, hd]

/-- Degree-`d` inclusion `ι_d : C'_d → C_d` of the Smale cancellation retraction. -/
private def cancelInclLin (d : ℤ) :
    (Fin (cancelRank C k d) → R) →ₗ[R] (Fin (C.rank d) → R) where
  toFun z a :=
    if h1 : d = k then
      if ha : (h1 ▸ a) = j₀ then 0
      else z ((predSkipIdx j₀ ha).cast (by rw [h1, cancelRank_eq]))
    else if h2 : d = k + 1 then
      if ha : (h2 ▸ a) = i₀ then
        -(((u⁻¹ : Rˣ) : R) * ∑ s : Fin (cancelRank C k (k + 1)),
          C.incidence k j₀ (cancelEmbed C k j₀ i₀ (k + 1) s) * (h2 ▸ z) s)
      else
        z ((predSkipIdx i₀ ha).cast (by rw [h2, cancelRank_succ]))
    else
      z (a.cast (cancelRank_ne C k d h1 h2).symm)
  map_add' z w := by
    ext a
    by_cases h1 : d = k
    · subst h1; simp only [dite_true, Pi.add_apply]; by_cases ha : a = j₀ <;> simp [ha]
    · by_cases h2 : d = k + 1
      · subst h2
        simp only [dite_eq_right_iff.mpr (fun he ↦ (h1 he).elim), dite_true, Pi.add_apply]
        by_cases ha : a = i₀
        · simp only [ha, dite_true, mul_add, Finset.sum_add_distrib]; ring
        · simp [ha]
      · simp [h1, h2]
  map_smul' c z := by
    ext a
    by_cases h1 : d = k
    · subst h1
      simp only [dite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      by_cases ha : a = j₀ <;> simp [ha]
    · by_cases h2 : d = k + 1
      · subst h2
        simp only [dite_eq_right_iff.mpr (fun he ↦ (h1 he).elim), dite_true, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        by_cases ha : a = i₀
        · simp only [ha, dite_true]
          simp_rw [mul_left_comm _ c, ← Finset.mul_sum]; ring
        · simp [ha]
      · simp [h1, h2]

private theorem cancelInclLin_eq_pivot (z : Fin (cancelRank C k k) → R) :
    cancelInclLin C k j₀ i₀ u k z j₀ = 0 := by
  simp [cancelInclLin]

private theorem cancelInclLin_eq_embed (z : Fin (cancelRank C k k) → R)
    (r : Fin (cancelRank C k k)) :
    cancelInclLin C k j₀ i₀ u k z (cancelEmbed C k j₀ i₀ k r) = z r := by
  dsimp only [cancelInclLin, LinearMap.coe_mk, AddHom.coe_mk]
  simp [cancelEmbed_eq, smaleCancellationSkipIdx_ne, predSkipIdx_skipIdx]

private theorem cancelInclLin_succ_pivot (w : Fin (cancelRank C k (k + 1)) → R) :
    cancelInclLin C k j₀ i₀ u (k + 1) w i₀ =
      -(((u⁻¹ : Rˣ) : R) * ∑ s : Fin (cancelRank C k (k + 1)),
        C.incidence k j₀ (cancelEmbed C k j₀ i₀ (k + 1) s) * w s) := by
  have hne : k + 1 ≠ k := by omega
  simp [cancelInclLin, hne]

private theorem cancelInclLin_succ_embed (w : Fin (cancelRank C k (k + 1)) → R)
    (s : Fin (cancelRank C k (k + 1))) :
    cancelInclLin C k j₀ i₀ u (k + 1) w (cancelEmbed C k j₀ i₀ (k + 1) s) = w s := by
  have hne : k + 1 ≠ k := by omega
  dsimp only [cancelInclLin, LinearMap.coe_mk, AddHom.coe_mk]
  simp [hne, cancelEmbed_succ, smaleCancellationSkipIdx_ne, predSkipIdx_skipIdx]

private theorem cancelInclLin_ne {d : ℤ} (h1 : d ≠ k) (h2 : d ≠ k + 1)
    (z : Fin (cancelRank C k d) → R) (a : Fin (C.rank d)) :
    cancelInclLin C k j₀ i₀ u d z a = z (a.cast (cancelRank_ne C k d h1 h2).symm) := by
  simp [cancelInclLin, h1, h2]

/-- The projection chain map `π : C.toChainComplex ⟶ (C.smaleCancellation ...).toChainComplex`. -/
private def cancelProj (hu : C.incidence k j₀ i₀ = (u : R)) :
    C.toChainComplex ⟶ (C.smaleCancellation k j₀ i₀ u hu).toChainComplex :=
  ChainComplex.ofHom (fun d ↦ ModuleCat.ofHom (cancelProjLin C k j₀ i₀ u d)) fun d ↦ by
    apply ModuleCat.hom_ext
    simp only [toChainComplex_d]
    dsimp only [smaleCancellation, toChainComplex, ChainComplex.of_X]
    apply LinearMap.ext; intro x; funext r
    change (cancelIncidence C k j₀ i₀ u d *ᵥ cancelProjLin C k j₀ i₀ u (d + 1) x) r =
      cancelProjLin C k j₀ i₀ u d (C.incidence d *ᵥ x) r
    simp only [Matrix.mulVec, dotProduct]
    by_cases hdk : d = k
    · subst hdk
      have hk1 : d + 1 ≠ d := by omega
      rw [cancelProjLin_eq]
      simp only [cancelIncidence_eq, cancelProjLin_ne C d j₀ i₀ u hk1, sub_mul,
        Finset.sum_sub_distrib, mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        sum_cancelEmbed_succ_sub C d j₀ i₀ (f := fun y ↦
          C.incidence d (cancelEmbed C d j₀ i₀ d r) y * x y),
        sum_cancelEmbed_succ_sub C d j₀ i₀ (f := fun y ↦ C.incidence d j₀ y * x y), hu]
      simp only [Matrix.mulVec, dotProduct]
      have huinv : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := Units.inv_mul u
      linear_combination C.incidence d (cancelEmbed C d j₀ i₀ d r) i₀ * x i₀ * huinv
    · by_cases hdp : d + 1 = k
      · subst hdp
        rw [cancelProjLin_ne C (d + 1) j₀ i₀ u hdk]
        simp only [cancelIncidence_ne C (d + 1) j₀ i₀ u hdk, cancelProjLin_eq, mul_sub,
          Finset.sum_sub_distrib]
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rw [sum_cancelEmbed_eq_sub C (d + 1) j₀ i₀ (f := fun y ↦
            C.incidence d (cancelEmbed C (d + 1) j₀ i₀ d r) y * x y),
          sum_cancelEmbed_eq_sub C (d + 1) j₀ i₀ (f := fun y ↦
            C.incidence d (cancelEmbed C (d + 1) j₀ i₀ d r) y * C.incidence (d + 1) y i₀),
          incidence_comp_entry C d, hu]
        simp only [Matrix.mulVec, dotProduct]
        have huinv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
        linear_combination C.incidence d (cancelEmbed C (d + 1) j₀ i₀ d r) j₀ * x j₀ * huinv
      · rw [cancelProjLin_ne C k j₀ i₀ u hdk]
        simp only [cancelIncidence_ne C k j₀ i₀ u hdk, cancelProjLin_ne C k j₀ i₀ u hdp]
        have hne2 : d + 1 ≠ k + 1 := by omega
        exact sum_cancelEmbed_ne C k j₀ i₀ hdp hne2
          (f := fun y ↦ C.incidence d (cancelEmbed C k j₀ i₀ d r) y * x y)

/-- The inclusion chain map `ι : (C.smaleCancellation ...).toChainComplex ⟶ C.toChainComplex`. -/
private def cancelIncl (hu : C.incidence k j₀ i₀ = (u : R)) :
    (C.smaleCancellation k j₀ i₀ u hu).toChainComplex ⟶ C.toChainComplex :=
  ChainComplex.ofHom (fun d ↦ ModuleCat.ofHom (cancelInclLin C k j₀ i₀ u d)) fun d ↦ by
    apply ModuleCat.hom_ext
    simp only [toChainComplex_d]
    dsimp only [smaleCancellation, toChainComplex, ChainComplex.of_X]
    apply LinearMap.ext; intro z; funext a
    change (C.incidence d *ᵥ cancelInclLin C k j₀ i₀ u (d + 1) z) a =
      cancelInclLin C k j₀ i₀ u d (cancelIncidence C k j₀ i₀ u d *ᵥ z) a
    simp only [Matrix.mulVec, dotProduct]
    by_cases hdk : d = k
    · subst hdk
      have h1 := sum_cancelEmbed_succ_sub C d j₀ i₀ (f := fun y ↦
        C.incidence d a y * cancelInclLin C d j₀ i₀ u (d + 1) z y)
      simp_rw [cancelInclLin_succ_embed] at h1
      have hsum :
          ∑ y : Fin (C.rank (d + 1)), C.incidence d a y * cancelInclLin C d j₀ i₀ u (d + 1) z y =
            C.incidence d a i₀ * cancelInclLin C d j₀ i₀ u (d + 1) z i₀ +
              ∑ s : Fin (cancelRank C d (d + 1)),
                C.incidence d a (cancelEmbed C d j₀ i₀ (d + 1) s) * z s := by
        rw [h1]; abel
      rw [hsum, cancelInclLin_succ_pivot]
      by_cases ha : a = j₀
      · subst a
        rw [cancelInclLin_eq_pivot, hu]
        have huinv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
        linear_combination -(∑ s : Fin (cancelRank C d (d + 1)),
          C.incidence d j₀ (cancelEmbed C d j₀ i₀ (d + 1) s) * z s) * huinv
      · set r : Fin (cancelRank C d d) := (predSkipIdx j₀ ha).cast (cancelRank_eq C d).symm
        have ha_eq : a = cancelEmbed C d j₀ i₀ d r := by
          rw [cancelEmbed_eq]; simpa [r] using (skipIdx_predSkipIdx j₀ ha).symm
        rw [ha_eq, cancelInclLin_eq_embed]
        simp only [Matrix.mulVec, dotProduct, cancelIncidence_eq, sub_mul, Finset.sum_sub_distrib,
          mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    · by_cases hdp : d + 1 = k
      · subst hdp
        have h2 : d ≠ d + 1 + 1 := by omega
        rw [cancelInclLin_ne C (d + 1) j₀ i₀ u hdk h2]
        simp only [Matrix.mulVec, dotProduct, cancelIncidence_ne C (d + 1) j₀ i₀ u hdk]
        have hcast_a : cancelEmbed C (d + 1) j₀ i₀ d
            (a.cast (cancelRank_ne C (d + 1) d hdk h2).symm) = a := by
          rw [cancelEmbed_ne C (d + 1) j₀ i₀ hdk h2]; simp
        rw [hcast_a]
        have h1 := sum_cancelEmbed_eq_sub C (d + 1) j₀ i₀ (f := fun x ↦
          C.incidence d a x * cancelInclLin C (d + 1) j₀ i₀ u (d + 1) z x)
        simp_rw [cancelInclLin_eq_embed, cancelInclLin_eq_pivot, mul_zero, sub_zero] at h1
        exact h1.symm
      · by_cases hds : d = k + 1
        · subst hds
          have h1 : k + 1 + 1 ≠ k := by omega
          have h2 : k + 1 + 1 ≠ k + 1 := by omega
          have hsum_all : ∀ b : Fin (C.rank (k + 1)),
              ∑ t : Fin (C.rank (k + 1 + 1)),
                C.incidence (k + 1) b t * cancelInclLin C k j₀ i₀ u (k + 1 + 1) z t =
              ∑ t : Fin (cancelRank C k (k + 1 + 1)),
                C.incidence (k + 1) b (cancelEmbed C k j₀ i₀ (k + 1 + 1) t) * z t := by
            intro b
            rw [← sum_cancelEmbed_ne C k j₀ i₀ h1 h2]
            exact Finset.sum_congr rfl fun t _ ↦ by
              rw [cancelInclLin_ne C k j₀ i₀ u h1 h2, cancelEmbed_ne C k j₀ i₀ h1 h2]; simp
          by_cases ha : a = i₀
          · subst a
            rw [cancelInclLin_succ_pivot, hsum_all i₀]
            simp only [Matrix.mulVec, dotProduct, cancelIncidence_ne C k j₀ i₀ u hdk]
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp_rw [← Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
            rw [sum_cancelEmbed_succ_sub C k j₀ i₀ (f := fun y ↦
                C.incidence k j₀ y * C.incidence (k + 1) y (cancelEmbed C k j₀ i₀ (k + 1 + 1) t)),
              incidence_comp_entry C k j₀, hu]
            have huinv : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := Units.inv_mul u
            linear_combination
              -(C.incidence (k + 1) i₀ (cancelEmbed C k j₀ i₀ (k + 1 + 1) t) * z t) * huinv
          · set s : Fin (cancelRank C k (k + 1)) :=
              (predSkipIdx i₀ ha).cast (cancelRank_succ C k).symm
            have ha_eq : a = cancelEmbed C k j₀ i₀ (k + 1) s := by
              rw [cancelEmbed_succ]; simpa [s] using (skipIdx_predSkipIdx i₀ ha).symm
            rw [ha_eq, cancelInclLin_succ_embed, hsum_all]
            simp only [Matrix.mulVec, dotProduct, cancelIncidence_ne C k j₀ i₀ u hdk]
        · have hne2 : d + 1 ≠ k + 1 := by omega
          rw [cancelInclLin_ne C k j₀ i₀ u hdk hds]
          simp only [Matrix.mulVec, dotProduct, cancelIncidence_ne C k j₀ i₀ u hdk]
          have hcast_a : cancelEmbed C k j₀ i₀ d
              (a.cast (cancelRank_ne C k d hdk hds).symm) = a := by
            rw [cancelEmbed_ne C k j₀ i₀ hdk hds]; simp
          rw [hcast_a, ← sum_cancelEmbed_ne C k j₀ i₀ hdp hne2]
          exact Finset.sum_congr rfl fun t _ ↦ by
            rw [cancelInclLin_ne C k j₀ i₀ u hdp hne2, cancelEmbed_ne C k j₀ i₀ hdp hne2]; simp

private theorem cancelIncl_comp_cancelProj (hu : C.incidence k j₀ i₀ = (u : R)) :
    cancelIncl C k j₀ i₀ u hu ≫ cancelProj C k j₀ i₀ u hu =
      𝟙 (C.smaleCancellation k j₀ i₀ u hu).toChainComplex := by
  ext d : 2
  dsimp only [smaleCancellation, toChainComplex, ChainComplex.of_X]
  apply LinearMap.ext; intro z; funext r
  change cancelProjLin C k j₀ i₀ u d (cancelInclLin C k j₀ i₀ u d z) r = z r
  by_cases h1 : d = k
  · subst h1
    rw [cancelProjLin_eq, cancelInclLin_eq_embed, cancelInclLin_eq_pivot, mul_zero, sub_zero]
  · rw [cancelProjLin_ne C k j₀ i₀ u h1]
    by_cases h2 : d = k + 1
    · subst h2; exact cancelInclLin_succ_embed C k j₀ i₀ u z r
    · rw [cancelInclLin_ne C k j₀ i₀ u h1 h2, cancelEmbed_ne C k j₀ i₀ h1 h2]; simp

/-- The contracting homotopy map `h_k : C_k → C_{k+1}` supported solely at `(j₀, i₀)`. -/
private def cancelHomotopyLin :
    (Fin (C.rank k) → R) →ₗ[R] (Fin (C.rank (k + 1)) → R) where
  toFun x b := if b = i₀ then ((u⁻¹ : Rˣ) : R) * x j₀ else 0
  map_add' x y := by ext b; by_cases hb : b = i₀ <;> simp [hb, mul_add]
  map_smul' a x := by ext b; by_cases hb : b = i₀ <;> simp [hb, mul_left_comm]

/-- The degreewise family `hom i j : C.X i ⟶ C.X j` of the Smale cancellation homotopy. -/
private def cancelHomotopyFam (i j : ℤ) : C.toChainComplex.X i ⟶ C.toChainComplex.X j :=
  if hi : i = k then
    if hj : j = k + 1 then
      eqToHom (congrArg C.toChainComplex.X hi) ≫
        (ModuleCat.ofHom (cancelHomotopyLin C k j₀ i₀ u) :
          C.toChainComplex.X k ⟶ C.toChainComplex.X (k + 1)) ≫
        eqToHom (congrArg C.toChainComplex.X hj.symm)
    else 0
  else 0

private theorem cancelHomotopyFam_self :
    cancelHomotopyFam C k j₀ i₀ u k (k + 1) =
      (ModuleCat.ofHom (cancelHomotopyLin C k j₀ i₀ u) :
        C.toChainComplex.X k ⟶ C.toChainComplex.X (k + 1)) := by
  simp only [cancelHomotopyFam, ↓reduceDIte]
  change eqToHom rfl ≫ _ ≫ eqToHom rfl = _
  simp only [eqToHom_refl, Category.id_comp]
  exact Category.comp_id _

private theorem cancelHomotopyFam_ne_left {i j : ℤ} (hi : i ≠ k) :
    cancelHomotopyFam C k j₀ i₀ u i j = 0 := by
  simp [cancelHomotopyFam, hi]

/-- The explicit chain homotopy `𝟙 C ≃ π ≫ ι` for Smale cancellation. -/
private def cancelHomotopy (hu : C.incidence k j₀ i₀ = (u : R)) :
    Homotopy (𝟙 C.toChainComplex) (cancelProj C k j₀ i₀ u hu ≫ cancelIncl C k j₀ i₀ u hu) where
  hom := cancelHomotopyFam C k j₀ i₀ u
  zero i j hrel := by
    unfold cancelHomotopyFam
    split_ifs with hi hj
    · exfalso; apply hrel; change i + 1 = j; omega
    · rfl
    · rfl
  comm d := by
    rw [dNext_eq (cancelHomotopyFam C k j₀ i₀ u) (show (d - 1) + 1 = d by omega),
      prevD_eq (cancelHomotopyFam C k j₀ i₀ u) (show d + 1 = d + 1 from rfl)]
    by_cases h1 : d = k
    · subst h1
      have hne : d - 1 ≠ d := by omega
      rw [cancelHomotopyFam_ne_left C d j₀ i₀ u hne, cancelHomotopyFam_self,
        Limits.comp_zero, zero_add, toChainComplex_d]
      apply ModuleCat.hom_ext
      dsimp only [toChainComplex, ChainComplex.of_X]
      apply LinearMap.ext; intro x; funext a
      change x a =
        (C.incidence d *ᵥ cancelHomotopyLin C d j₀ i₀ u x) a +
          cancelInclLin C d j₀ i₀ u d (cancelProjLin C d j₀ i₀ u d x) a
      have hdh : (C.incidence d *ᵥ cancelHomotopyLin C d j₀ i₀ u x) a =
          C.incidence d a i₀ * (((u⁻¹ : Rˣ) : R) * x j₀) := by
        simp [Matrix.mulVec, dotProduct, cancelHomotopyLin]
      rw [hdh]
      by_cases ha : a = j₀
      · subst a
        rw [cancelInclLin_eq_pivot, add_zero, hu]
        have huinv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
        linear_combination -x j₀ * huinv
      · set r : Fin (cancelRank C d d) := (predSkipIdx j₀ ha).cast (cancelRank_eq C d).symm
        have ha_eq : a = cancelEmbed C d j₀ i₀ d r := by
          rw [cancelEmbed_eq]; simpa [r] using (skipIdx_predSkipIdx j₀ ha).symm
        rw [ha_eq, cancelInclLin_eq_embed, cancelProjLin_eq]; ring
    · by_cases h2 : d = k + 1
      · subst h2
        have hsub : k + 1 - 1 = k := add_sub_cancel_right k 1
        rw [cancelHomotopyFam_ne_left C k j₀ i₀ u h1, Limits.zero_comp, add_zero]
        have hterm :
            C.toChainComplex.d (k + 1) (k + 1 - 1) ≫
              cancelHomotopyFam C k j₀ i₀ u (k + 1 - 1) (k + 1) =
            C.toChainComplex.d (k + 1) k ≫
              (ModuleCat.ofHom (cancelHomotopyLin C k j₀ i₀ u) :
                C.toChainComplex.X k ⟶ C.toChainComplex.X (k + 1)) := by
          rw [← cancelHomotopyFam_self C k j₀ i₀ u]
          revert hsub; generalize k + 1 - 1 = m; rintro rfl; rfl
        rw [hterm, toChainComplex_d]
        apply ModuleCat.hom_ext
        dsimp only [toChainComplex, ChainComplex.of_X]
        apply LinearMap.ext; intro y; funext b
        change y b =
          cancelHomotopyLin C k j₀ i₀ u (C.incidence k *ᵥ y) b +
            cancelInclLin C k j₀ i₀ u (k + 1) (cancelProjLin C k j₀ i₀ u (k + 1) y) b
        by_cases hb : b = i₀
        · subst b
          rw [cancelInclLin_succ_pivot]
          simp only [cancelHomotopyLin, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
            cancelProjLin_ne C k j₀ i₀ u h1]
          have hsum := sum_cancelEmbed_succ_sub C k j₀ i₀ (f := fun z ↦ C.incidence k j₀ z * y z)
          have hmv : (C.incidence k *ᵥ y) j₀ =
              (u : R) * y i₀ + ∑ s : Fin (cancelRank C k (k + 1)),
                C.incidence k j₀ (cancelEmbed C k j₀ i₀ (k + 1) s) *
                  y (cancelEmbed C k j₀ i₀ (k + 1) s) := by
            rw [hsum, hu]; simp [Matrix.mulVec, dotProduct]
          rw [hmv]
          have huinv : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := Units.inv_mul u
          linear_combination -y i₀ * huinv
        · set s : Fin (cancelRank C k (k + 1)) :=
            (predSkipIdx i₀ hb).cast (cancelRank_succ C k).symm
          have hb_eq : b = cancelEmbed C k j₀ i₀ (k + 1) s := by
            rw [cancelEmbed_succ]; simpa [s] using (skipIdx_predSkipIdx i₀ hb).symm
          simp only [cancelHomotopyLin, LinearMap.coe_mk, AddHom.coe_mk,
            ite_eq_right_iff.mpr (fun h ↦ (hb h).elim), zero_add]
          rw [hb_eq, cancelInclLin_succ_embed, cancelProjLin_ne C k j₀ i₀ u h1]
      · have hne_pred : d - 1 ≠ k := by omega
        rw [cancelHomotopyFam_ne_left C k j₀ i₀ u hne_pred,
          cancelHomotopyFam_ne_left C k j₀ i₀ u h1, Limits.comp_zero, Limits.zero_comp,
          zero_add, zero_add]
        apply ModuleCat.hom_ext
        dsimp only [toChainComplex, ChainComplex.of_X]
        apply LinearMap.ext; intro x; funext a
        change x a = cancelInclLin C k j₀ i₀ u d (cancelProjLin C k j₀ i₀ u d x) a
        rw [cancelInclLin_ne C k j₀ i₀ u h1 h2, cancelProjLin_ne C k j₀ i₀ u h1,
          cancelEmbed_ne C k j₀ i₀ h1 h2]; simp

/-- The explicit homotopy equivalence witnessing algebraic Smale `(k, k+1)`-handle cancellation. -/
private def cancelHomotopyEquiv (hu : C.incidence k j₀ i₀ = (u : R)) :
    HomotopyEquiv C.toChainComplex (C.smaleCancellation k j₀ i₀ u hu).toChainComplex where
  hom := cancelProj C k j₀ i₀ u hu
  inv := cancelIncl C k j₀ i₀ u hu
  homotopyHomInvId := (cancelHomotopy C k j₀ i₀ u hu).symm
  homotopyInvHomId := Homotopy.ofEq (cancelIncl_comp_cancelProj C k j₀ i₀ u hu)

end SmaleCancellation

end HandleChainComplex

/-- Explicit homology isomorphism induced by algebraic Smale `(k, k+1)`-handle cancellation along a
unit incidence entry `C.incidence k j₀ i₀ = u ∈ Rˣ`. -/
def smaleCancellationHomologyIso {R : Type u} [CommRing R]
    (C : HandleChainComplex R) (k : ℤ)
    (j₀ : Fin (C.rank k)) (i₀ : Fin (C.rank (k + 1))) (u : Rˣ)
    (hu : C.incidence k j₀ i₀ = (u : R)) (n : ℤ) :
    C.toChainComplex.homology n ≅ (C.smaleCancellation k j₀ i₀ u hu).toChainComplex.homology n :=
  (HandleChainComplex.cancelHomotopyEquiv C k j₀ i₀ u hu).toHomologyIso n

/-- **Smale's Algebraic `(k, k+1)`-Handle Cancellation Theorem**: cancelling a `(k, k+1)` handle
pair along a unit incidence entry `C.incidence k j₀ i₀ = u ∈ Rˣ` induces isomorphisms on all
homology modules. -/
theorem smaleCancellation_unitIncidence_homologyIso {R : Type u} [CommRing R]
    (C : HandleChainComplex R) (k : ℤ)
    (j₀ : Fin (C.rank k)) (i₀ : Fin (C.rank (k + 1))) (u : Rˣ)
    (hu : C.incidence k j₀ i₀ = (u : R)) (n : ℤ) :
    Nonempty (C.toChainComplex.homology n ≅
      (C.smaleCancellation k j₀ i₀ u hu).toChainComplex.homology n) :=
  ⟨smaleCancellationHomologyIso C k j₀ i₀ u hu n⟩

/-- Algebraic Smale `(k, k+1)`-handle cancellation preserves Euler characteristic. -/
@[simp]
theorem smaleCancellation_eulerCharacteristic {R : Type u} [CommRing R]
    (C : HandleChainComplex R) (k : ℤ)
    (j₀ : Fin (C.rank k)) (i₀ : Fin (C.rank (k + 1))) (u : Rˣ)
    (hu : C.incidence k j₀ i₀ = (u : R)) :
    (C.smaleCancellation k j₀ i₀ u hu).eulerCharacteristic = C.eulerCharacteristic := by
  let S := C.finite_support.toFinset
  have hk_mem : k ∈ S := C.finite_support.mem_toFinset.mpr (Nat.zero_lt_of_lt j₀.isLt).ne'
  have hk1_mem : k + 1 ∈ S := C.finite_support.mem_toFinset.mpr (Nat.zero_lt_of_lt i₀.isLt).ne'
  have hsub : {d : ℤ | (C.smaleCancellation k j₀ i₀ u hu).rank d ≠ 0} ⊆ (S : Set ℤ) := fun d hd ↦ by
    rw [Finset.mem_coe, C.finite_support.mem_toFinset]
    by_cases h1 : d = k
    · subst h1; exact (Nat.zero_lt_of_lt j₀.isLt).ne'
    · by_cases h2 : d = k + 1
      · subst h2; exact (Nat.zero_lt_of_lt i₀.isLt).ne'
      · simp only [Set.mem_ofPred_eq] at hd ⊢
        rwa [HandleChainComplex.smaleCancellation_rank_ne C k j₀ i₀ u hu h1 h2] at hd
  rw [HandleChainComplex.eulerCharacteristic_eq_sum_of_subset _ hsub,
    HandleChainComplex.eulerCharacteristic_eq_sum C]
  have hterm : ∀ d ∈ S,
      (d.negOnePow : ℤ) * ((C.smaleCancellation k j₀ i₀ u hu).rank d : ℤ) -
        (d.negOnePow : ℤ) * (C.rank d : ℤ) =
      (if d = k then -(k.negOnePow : ℤ) else 0) +
        (if d = k + 1 then -((k + 1).negOnePow : ℤ) else 0) := fun d _ ↦ by
    by_cases h1 : d = k
    · subst h1
      have hk1 : d ≠ d + 1 := by omega
      have hpos : 1 ≤ C.rank d := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j₀.isLt)
      simp only [HandleChainComplex.smaleCancellation_rank_eq, ↓reduceIte,
        ite_eq_right_iff.mpr (fun h ↦ (hk1 h).elim), add_zero, Nat.cast_sub hpos, Nat.cast_one]
      ring
    · by_cases h2 : d = k + 1
      · subst h2
        have hpos : 1 ≤ C.rank (k + 1) := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i₀.isLt)
        simp only [HandleChainComplex.smaleCancellation_rank_succ,
          ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ↓reduceIte, zero_add,
          Nat.cast_sub hpos, Nat.cast_one]; ring
      · simp [HandleChainComplex.smaleCancellation_rank_ne C k j₀ i₀ u hu h1 h2, h1, h2]
  have hdiff : ∑ d ∈ S, (d.negOnePow : ℤ) * ((C.smaleCancellation k j₀ i₀ u hu).rank d : ℤ) -
      ∑ d ∈ S, (d.negOnePow : ℤ) * (C.rank d : ℤ) = 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ (h hk_mem).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hk1_mem).elim), Int.negOnePow_succ]; simp
  linarith

/-! ### 4. Integral Normal-Form Reduction to Smith Elementary-Divisor Handle Pairs -/

private def basisToGL {m : ℕ} (b : Basis (Fin m) ℤ (Fin m → ℤ)) : GL (Fin m) ℤ where
  val := b.toMatrix (Pi.basisFun ℤ (Fin m))
  inv := (Pi.basisFun ℤ (Fin m)).toMatrix b
  val_inv := b.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ (Fin m))
  inv_val := (Pi.basisFun ℤ (Fin m)).toMatrix_mul_toMatrix_flip b

/-- **Integral Smith Normal Form Handle Reduction**: for any integral handle chain complex
`C : HandleChainComplex ℤ` and any degree `k : ℤ`, there exists a graded unimodular basis change
`P : ∀ d, GL (Fin (C.rank d)) ℤ` (supported in degrees `k` and `k + 1`) putting the `k`-th
incidence matrix into diagonal Smith normal form with nonzero elementary divisors `a : Fin r → ℤ`,
while inducing isomorphisms on all homology modules. -/
theorem smithNormalForm_handleReduction (C : HandleChainComplex ℤ) (k : ℤ) :
    ∃ (P : ∀ d : ℤ, GL (Fin (C.rank d)) ℤ) (r : ℕ)
      (f : Fin r ↪ Fin (C.rank k)) (g : Fin r ↪ Fin (C.rank (k + 1))) (a : Fin r → ℤ),
      (∀ t : Fin r, a t ≠ 0) ∧
      (∀ n : ℤ, Nonempty (C.toChainComplex.homology n ≅
        (C.basisChange P).toChainComplex.homology n)) ∧
      (∀ t : Fin r, (C.basisChange P).incidence k (f t) (g t) = a t) ∧
      (∀ (i : Fin (C.rank k)) (j : Fin (C.rank (k + 1))),
        (¬ ∃ t : Fin r, i = f t ∧ j = g t) → (C.basisChange P).incidence k i j = 0) := by
  let m := C.rank k; let n := C.rank (k + 1)
  let stdM : Basis (Fin m) ℤ (Fin m → ℤ) := Pi.basisFun ℤ (Fin m)
  let stdN : Basis (Fin n) ℤ (Fin n → ℤ) := Pi.basisFun ℤ (Fin n)
  let φ : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ) := Matrix.toLin' (C.incidence k)
  obtain ⟨r, snf⟩ := Submodule.smithNormalForm stdM (LinearMap.range φ)
  let bM := snf.bM; let bN := snf.bN
  obtain ⟨q, bK⟩ := Submodule.basisOfPid stdN (LinearMap.ker φ)
  let s : LinearMap.range φ →ₗ[ℤ] (Fin n → ℤ) := bN.constr ℤ fun t ↦ Classical.choose (bN t).2
  have hs : ∀ y : LinearMap.range φ, φ (s y) = (y : Fin m → ℤ) := fun y ↦
    LinearMap.congr_fun (show φ.comp s = (LinearMap.range φ).subtype from bN.ext fun t ↦ by
      simp only [LinearMap.comp_apply, s, Basis.constr_basis, Submodule.coe_subtype]
      exact Classical.choose_spec (bN t).2) y
  let eSplit : (LinearMap.range φ × LinearMap.ker φ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun p ↦ s p.1 + (p.2 : Fin n → ℤ)
      invFun := fun x ↦ (⟨φ x, ⟨x, rfl⟩⟩, ⟨x - s ⟨φ x, ⟨x, rfl⟩⟩, by
        simp only [LinearMap.mem_ker, map_sub, hs, sub_self]⟩)
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul, RingHom.id_apply,
          smul_add]
      left_inv := fun ⟨y, z⟩ ↦ by
        have hy : (⟨φ (s y + (z : Fin n → ℤ)), ⟨s y + (z : Fin n → ℤ), rfl⟩⟩ :
            LinearMap.range φ) = y :=
          Subtype.ext (by dsimp only; rw [map_add, hs, LinearMap.mem_ker.mp z.2, add_zero])
        refine Prod.ext hy (Subtype.ext ?_)
        change s y + (z : Fin n → ℤ) - s ⟨φ (s y + (z : Fin n → ℤ)), _⟩ = (z : Fin n → ℤ)
        rw [hy]; abel
      right_inv := fun x ↦ by
        change s ⟨φ x, ⟨x, rfl⟩⟩ + (x - s ⟨φ x, ⟨x, rfl⟩⟩) = x; abel }
  let bSum : Basis (Fin r ⊕ Fin q) ℤ (Fin n → ℤ) := (bN.prod bK).map eSplit
  have hcard : r + q = n := by
    have h1 := Module.finrank_eq_card_basis bSum
    have h2 := Module.finrank_eq_card_basis stdN
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2; omega
  let eIdx : Fin r ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr hcard)
  let bDom : Basis (Fin n) ℤ (Fin n → ℤ) := bSum.reindex eIdx
  let g : Fin r ↪ Fin n := Function.Embedding.inl.trans eIdx.toEmbedding
  let P : ∀ d : ℤ, GL (Fin (C.rank d)) ℤ := fun d ↦
    if h1 : d = k then h1 ▸ basisToGL bM else if h2 : d = k + 1 then h2 ▸ basisToGL bDom else 1
  have hPk : P k = basisToGL bM := by simp [P]
  have hPk1 : P (k + 1) = basisToGL bDom := by
    have hne : k + 1 ≠ k := by omega
    simp [P, hne]
  have hmat : (C.basisChange P).incidence k = LinearMap.toMatrix bDom bM φ := by
    rw [HandleChainComplex.basisChange_incidence, hPk, hPk1]
    have hstd : C.incidence k = LinearMap.toMatrix stdN stdM φ :=
      (LinearMap.toMatrix'_toLin' (C.incidence k)).symm
    change bM.toMatrix stdM * C.incidence k * stdN.toMatrix bDom = LinearMap.toMatrix bDom bM φ
    rw [hstd, ← LinearMap.toMatrix_id_eq_basis_toMatrix, ← LinearMap.toMatrix_id_eq_basis_toMatrix,
      ← LinearMap.toMatrix_comp stdN stdM bM, ← LinearMap.toMatrix_comp bDom stdN bM]; simp
  have hφ_g : ∀ t : Fin r, φ (bDom (g t)) = snf.a t • bM (snf.f t) := fun t ↦ by
    have hb : bDom (g t) = s (bN t) := by simp [bDom, g, bSum, eSplit]
    rw [hb, hs, snf.snf t]
  have hφ_ker : ∀ j : Fin n, j ∉ Set.range g → φ (bDom j) = 0 := fun j hj ↦ by
    cases hpre : eIdx.symm j with
    | inl t =>
      exact (hj ⟨t, by change eIdx (Sum.inl t) = j; rw [← hpre, Equiv.apply_symm_apply]⟩).elim
    | inr l =>
      have hb : bDom j = (bK l : Fin n → ℤ) := by
        simp [bDom, Basis.reindex_apply, hpre, bSum, eSplit]
      rw [hb]; exact LinearMap.mem_ker.mp (bK l).2
  refine ⟨P, r, snf.f, g, snf.a,
    fun t h0 ↦ bN.ne_zero t (Subtype.ext (by rw [snf.snf t, h0, zero_smul]; rfl)),
    fun d ↦ ⟨C.basisChangeHomologyIso P d⟩, fun t ↦ ?_, fun i j hnot ↦ ?_⟩
  · rw [hmat, LinearMap.toMatrix_apply, hφ_g t, map_smul, Finsupp.smul_apply, Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [hmat, LinearMap.toMatrix_apply]
    by_cases hj : j ∈ Set.range g
    · obtain ⟨t, rfl⟩ := hj
      have hi : i ≠ snf.f t := fun h ↦ hnot ⟨t, h, rfl⟩
      rw [hφ_g t, map_smul, Finsupp.smul_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne hi, smul_eq_mul, mul_zero]
    · rw [hφ_ker j hj, map_zero, Finsupp.zero_apply]

/-- Corollary of `smithNormalForm_handleReduction`: if a Smith normal form elementary divisor `a t`
is a unit in `ℤ` (i.e. `a t = ±1`), then the basis-changed complex admits an immediate Smale
`(k, k+1)`-handle cancellation eliminating the pair `(f t, g t)` with isomorphic homology. -/
theorem smithNormalForm_unitDivisor_smaleCancellation (C : HandleChainComplex ℤ) (k : ℤ)
    (P : ∀ d : ℤ, GL (Fin (C.rank d)) ℤ) {r : ℕ}
    (f : Fin r ↪ Fin (C.rank k)) (g : Fin r ↪ Fin (C.rank (k + 1))) (a : Fin r → ℤ)
    (hdiag : ∀ t : Fin r, (C.basisChange P).incidence k (f t) (g t) = a t)
    (t : Fin r) (hu : IsUnit (a t)) :
    ∃ (C' : HandleChainComplex ℤ),
      C'.rank k = C.rank k - 1 ∧
      C'.rank (k + 1) = C.rank (k + 1) - 1 ∧
      C'.eulerCharacteristic = C.eulerCharacteristic ∧
      (∀ n : ℤ, Nonempty (C.toChainComplex.homology n ≅ C'.toChainComplex.homology n)) := by
  let u : ℤˣ := hu.unit
  have hval : (C.basisChange P).incidence k (f t) (g t) = (u : ℤ) := by
    rw [hdiag t]; exact hu.unit_spec.symm
  refine ⟨(C.basisChange P).smaleCancellation k (f t) (g t) u hval, ?_, ?_, ?_, ?_⟩
  · exact HandleChainComplex.smaleCancellation_rank_eq (C.basisChange P) k (f t) (g t) u hval
  · exact HandleChainComplex.smaleCancellation_rank_succ (C.basisChange P) k (f t) (g t) u hval
  · exact (smaleCancellation_eulerCharacteristic (C.basisChange P) k (f t) (g t) u hval).trans
      (HandleChainComplex.basisChange_eulerCharacteristic C P)
  · intro n
    exact ⟨(C.basisChangeHomologyIso P n).trans
      (smaleCancellationHomologyIso (C.basisChange P) k (f t) (g t) u hval n)⟩

/-! ### 5. Concrete Non-Vacuity Witnesses -/

namespace HandleChainComplex

/-- Handle chain complex of the `n`-sphere (`n ≥ 2`): one `0`-handle and one `n`-handle, with all
incidence matrices zero. -/
def sphere (R : Type u) [CommRing R] (n : ℕ) : HandleChainComplex R where
  rank d := if d = 0 ∨ d = (n : ℤ) then 1 else 0
  finite_support := ({0, (n : ℤ)} : Finset ℤ).finite_toSet.subset fun d hd ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hd
    rcases hd with rfl | rfl <;> simp
  incidence _ := 0
  incidence_comp _ := by simp

/-- The Euler characteristic of the `n`-sphere handle complex (`n ≥ 2`) is `1 + (-1)^n`. -/
theorem sphere_eulerCharacteristic (R : Type u) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    (sphere R n).eulerCharacteristic = 1 + (n : ℤ).negOnePow := by
  have hne : (0 : ℤ) ≠ (n : ℤ) := by omega
  have hsub : {d : ℤ | (sphere R n).rank d ≠ 0} ⊆ ({0, (n : ℤ)} : Finset ℤ) := fun d hd ↦ by
    simp only [sphere, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hd
    rcases hd with rfl | rfl <;> simp
  rw [eulerCharacteristic_eq_sum_of_subset _ hsub, Finset.sum_pair hne]
  simp [sphere]

/-- Handle chain complex of `ℝP²` over `ℤ`: ranks `(1, 1, 1)` in degrees `(0, 1, 2)`, `D_0 = 0`,
and `D_1 = !![2]`. -/
def rp2 : HandleChainComplex ℤ where
  rank d := if d = 0 ∨ d = 1 ∨ d = 2 then 1 else 0
  finite_support := ({0, 1, 2} : Finset ℤ).finite_toSet.subset fun d hd ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hd
    rcases hd with rfl | rfl | rfl <;> simp
  incidence d := if d = 1 then Matrix.of fun _ _ ↦ (2 : ℤ) else 0
  incidence_comp d := by by_cases h1 : d = 1 <;> simp [h1]

/-- The Euler characteristic of `ℝP²` is `1`. -/
theorem rp2_eulerCharacteristic : rp2.eulerCharacteristic = 1 := by
  have hsub : {d : ℤ | rp2.rank d ≠ 0} ⊆ ({0, 1, 2} : Finset ℤ) := fun d hd ↦ by
    simp only [rp2, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hd
    rcases hd with rfl | rfl | rfl <;> simp
  rw [eulerCharacteristic_eq_sum_of_subset _ hsub, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h2 : (2 : ℤ).negOnePow = 1 := by decide
  simp [rp2, h2]

/-- A concrete cancellable handle chain complex over `ℤ` with ranks `(1, 2, 1)` in degrees
`(0, 1, 2)`, `D_0 = 0`, and `D_1 = !![1; 2]`. -/
def cancellableThreeHandle : HandleChainComplex ℤ where
  rank d := if d = 0 then 1 else if d = 1 then 2 else if d = 2 then 1 else 0
  finite_support := ({0, 1, 2} : Finset ℤ).finite_toSet.subset fun d hd ↦ by
    simp only [Set.mem_ofPred_eq] at hd
    by_cases h0 : d = 0
    · simp [h0]
    · by_cases h1 : d = 1
      · simp [h1]
      · by_cases h2 : d = 2
        · simp [h2]
        · simp [h0, h1, h2] at hd
  incidence d := if d = 1 then Matrix.of fun r _ ↦ if r.val = 0 then (1 : ℤ) else (2 : ℤ) else 0
  incidence_comp d := by by_cases h1 : d = 1 <;> simp [h1]

/-- Sliding the second `1`-handle over the first `1`-handle with multiplicity `-2` in
`cancellableThreeHandle` clears the second entry of `D_1` from `2` to `0`. -/
theorem cancellableThreeHandle_handleSlide_incidence :
    let i0 : Fin (cancellableThreeHandle.rank 1) := ⟨0, by decide⟩
    let i1 : Fin (cancellableThreeHandle.rank 1) := ⟨1, by decide⟩
    let j0 : Fin (cancellableThreeHandle.rank 2) := ⟨0, by decide⟩
    (cancellableThreeHandle.handleSlide 1 (show i1 ≠ i0 by decide) (-2)).incidence 1 i1 j0 = 0 ∧
    (cancellableThreeHandle.handleSlide 1 (show i1 ≠ i0 by decide) (-2)).incidence 1 i0 j0 = 1 := by
  intro i0 i1 j0
  constructor
  · rw [handleSlide_incidence_eq, Matrix.transvection_mul_apply_same]
    simp [cancellableThreeHandle, i0, i1, j0]
  · rw [handleSlide_incidence_eq, Matrix.transvection_mul_apply_of_ne i1 i0 i0 j0 (by decide)]
    simp [cancellableThreeHandle, i0, j0]

/-- Cancelling the unit `(1, 2)`-handle pair in `cancellableThreeHandle` reduces ranks from
`(1, 2, 1)` to `(1, 1, 0)` while preserving Euler characteristic and all homology modules. -/
private theorem cancellableThreeHandle_smaleCancellation_witness :
    let j0 : Fin (cancellableThreeHandle.rank 1) := ⟨0, by decide⟩
    let i0 : Fin (cancellableThreeHandle.rank 2) := ⟨0, by decide⟩
    have hu : cancellableThreeHandle.incidence 1 j0 i0 = ((1 : ℤˣ) : ℤ) := by
      simp [cancellableThreeHandle, j0, i0]
    let C' := cancellableThreeHandle.smaleCancellation 1 j0 i0 1 hu
    C'.rank 0 = 1 ∧ C'.rank 1 = 1 ∧ C'.rank 2 = 0 ∧
      C'.eulerCharacteristic = cancellableThreeHandle.eulerCharacteristic ∧
      (∀ n : ℤ, Nonempty (cancellableThreeHandle.toChainComplex.homology n ≅
        C'.toChainComplex.homology n)) := by
  intro j0 i0 hu C'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact smaleCancellation_rank_ne cancellableThreeHandle 1 j0 i0 1 hu (by omega) (by omega)
  · exact smaleCancellation_rank_eq cancellableThreeHandle 1 j0 i0 1 hu
  · exact smaleCancellation_rank_succ cancellableThreeHandle 1 j0 i0 1 hu
  · exact smaleCancellation_eulerCharacteristic cancellableThreeHandle 1 j0 i0 1 hu
  · intro n
    exact smaleCancellation_unitIncidence_homologyIso cancellableThreeHandle 1 j0 i0 1 hu n

end HandleChainComplex

end PaperLib.LowDimTopology.DehnWuHandle
