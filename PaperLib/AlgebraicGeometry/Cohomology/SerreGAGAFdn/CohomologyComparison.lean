/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.Cohomology.SerreGAGAFdn.AnalytificationFlat
public import PaperLib.CategoryTheory.Functor.DeltaFunctor.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.DFinsupp.Module
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic
import PaperLib.Algebra.Homology.ExplicitQuotientBridge
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Coherent Sheaf Cohomology Comparison on Projective Space

This module develops four textbook-general tools for sheaf cohomology on projective space,
flat base change, and cohomological `δ`-functors over arbitrary commutative rings, proved under
standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`):

1. **Monomial fiber Čech cochain complexes on `ℙⁿ_R`**: For any commutative ring `R`, `n : ℕ`,
   and degree-`m` Laurent exponent `α : Fin (n + 1) → ℤ`, the standard affine Čech complex
   decomposes into monomial fibers `fiberComplex R n α : CochainComplex (ModuleCat R) ℕ` with
   differential `fiberDiff R n α` squaring to zero by ordered-pair cancellation (requiring no
   characteristic assumptions).
2. **Projective-space twisting sheaf cohomology**: The direct-sum Čech cohomology
   `twistingCohomology R n m q` vanishes for `q > n` and `0 < q < n`, identifies degree `0`
   with nonnegative degree-`m` monomials and degree `n` with strictly negative degree-`m` Laurent
   monomials for `n > 0`, satisfies Serre duality
   `Hⁿ(ℙⁿ_R, 𝒪(m)) ≃ₗ[R] H⁰(ℙⁿ_R, 𝒪(-n - 1 - m))`, is finitely generated over `R`, and for
   `n > 0` is canonically linearly equivalent to
   `TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 m) q`.
3. **Flat base change on `ShortComplex` homology and scheme cohomology**: Flat base change
   commutes with `ShortComplex.homology` in `ModuleCat`, and via
   `AnalytificationFlat.faithfullyFlat_of_quotientPow_bijective` commutes with scheme cohomology
   along any local homomorphism of Noetherian local rings with bijective `mᵏ`-quotients.
4. **Descending induction for `DeltaFunctor`s**: For any `DeltaFunctor`s between abelian
   categories vanishing above degree `N`, a morphism of `δ`-functors that is an isomorphism on a
   generating class admitting short exact resolutions is an isomorphism on all objects in all
   degrees; similarly for `Module.Finite R` over a Noetherian commutative ring `R`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Cohomology.LaurentExp`,
  `PaperLib.AlgebraicGeometry.Cohomology.RegularOutside`,
  `PaperLib.AlgebraicGeometry.Cohomology.fiberCochain`,
  `PaperLib.AlgebraicGeometry.Cohomology.fiberDiff`,
  `PaperLib.AlgebraicGeometry.Cohomology.fiberComplex`,
  `PaperLib.AlgebraicGeometry.Cohomology.fiberCohomology`.
- `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomology`,
  `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomologyZeroMap`,
  `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomologyTopMap`,
  `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomologySerreDuality`.
- `PaperLib.AlgebraicGeometry.Cohomology.baseChangeShortComplexHomology`.

## Main results

- `PaperLib.AlgebraicGeometry.Cohomology.fiberDiff_comp_fiberDiff`.
- `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomology_subsingleton_of_gt`,
  `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomology_subsingleton_intermediate`,
  `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomologyZeroMap_bijective`,
  `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomologyTopMap_bijective`,
  `PaperLib.AlgebraicGeometry.Cohomology.twistingCohomology_finite`,
  `PaperLib.AlgebraicGeometry.Cohomology.nonempty_linearEquiv_twistingCohomology_schemeCohomology`.
- `PaperLib.AlgebraicGeometry.Cohomology.flat_shortComplexHomology_baseChange_bijective`,
  `PaperLib.AlgebraicGeometry.Cohomology.shortComplexHomology_baseChange_of_quotientPow_bijective`,
  `PaperLib.AlgebraicGeometry.Cohomology.cohomologyBaseChange_bijective_of_quotientPow_bijective`.
- `PaperLib.AlgebraicGeometry.Cohomology.cohomologyComparison_isIso_of_generators`,
  `PaperLib.AlgebraicGeometry.Cohomology.cohomology_moduleFinite_of_generators`.

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. (2) **61** (1955), 197–278.
  DOI: `10.2307/1969915`.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier **6** (1956),
  1–42. DOI: `10.5802/aif.59`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977.
  DOI: `10.1007/978-1-4757-3849-0`.
-/

public section

namespace PaperLib.AlgebraicGeometry.Cohomology

open _root_.CategoryTheory
open scoped TensorProduct
open PaperLib.AlgebraicGeometry.Cohomology.SerreGAGAFdn.AnalytificationFlat

universe u u₁ v₁ u₂ v₂

/-! ### Section 1: Monomial Fiber Čech Complex on Projective Space -/

section FiberComplex

/-- Exponent vectors `α : Fin (n + 1) → ℤ` of total degree `m`, indexing the Laurent monomial
decomposition of the standard affine Čech complex of `𝒪_{ℙⁿ}(m)`. -/
abbrev LaurentExp (n : ℕ) (m : ℤ) : Type :=
  { α : Fin (n + 1) → ℤ // ∑ i, α i = m }

/-- An exponent vector `α` is regular outside a subset `I ⊆ {0, …, n}` if all coordinates
outside `I` are nonnegative. -/
abbrev RegularOutside {n : ℕ} {m : ℤ} (I : Finset (Fin (n + 1))) (α : LaurentExp n m) : Prop :=
  ∀ i, i ∉ I → 0 ≤ α.1 i

/-- The degree-`q` Čech cochain `R`-module of the `α`-monomial fiber on `ℙⁿ_R`. -/
abbrev fiberCochain (R : Type u) (n : ℕ) {m : ℤ} (α : LaurentExp n m) (q : ℕ) : Type u :=
  { I : Finset (Fin (n + 1)) // I.card = q + 1 ∧ RegularOutside I α } → R

/-- The alternating Čech differential on the `α`-monomial fiber in degree `q` over `R`. -/
@[expose]
noncomputable def fiberDiff (R : Type u) [CommRing R] (n : ℕ) {m : ℤ} (α : LaurentExp n m)
    (q : ℕ) : fiberCochain R n α q →ₗ[R] fiberCochain R n α (q + 1) where
  toFun f J :=
    ∑ x ∈ J.1.attach,
      (-1 : R) ^ (J.1.filter (· < x.1)).card *
        if h : RegularOutside (J.1.erase x.1) α then
          f ⟨J.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, J.2.1]; omega, h⟩
        else 0
  map_add' f g := by
    ext J
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  map_smul' c f := by
    ext J
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring

@[simp]
theorem fiberDiff_apply (R : Type u) [CommRing R] (n : ℕ) {m : ℤ} (α : LaurentExp n m) (q : ℕ)
    (f : fiberCochain R n α q)
    (J : { I : Finset (Fin (n + 1)) // I.card = q + 1 + 1 ∧ RegularOutside I α }) :
    fiberDiff R n α q f J =
      ∑ x ∈ J.1.attach,
        (-1 : R) ^ (J.1.filter (· < x.1)).card *
          if h : RegularOutside (J.1.erase x.1) α then
            f ⟨J.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, J.2.1]; omega, h⟩
          else 0 :=
  rfl

/-- The Čech differential squares to zero on every monomial fiber over an arbitrary commutative
ring `R` (proved by ordered-pair cancellation without dividing by `2`). -/
theorem fiberDiff_comp_fiberDiff (R : Type u) [CommRing R] (n : ℕ) {m : ℤ} (α : LaurentExp n m)
    (q : ℕ) :
    (fiberDiff R n α (q + 1)).comp (fiberDiff R n α q) = 0 := by
  classical
  apply LinearMap.ext
  intro f
  funext J
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, fiberDiff_apply]
  let g (x y : Fin (n + 1)) : R :=
    if x = y then 0 else
      (-1 : R) ^ ((J.1.filter (· < x)).card + ((J.1.erase x).filter (· < y)).card) *
        if h : ((J.1.erase x).erase y).card = q + 1 ∧
            RegularOutside ((J.1.erase x).erase y) α then
          f ⟨(J.1.erase x).erase y, h⟩
        else 0
  have hsum :
      (∑ x ∈ J.1.attach,
        (-1 : R) ^ (J.1.filter (· < x.1)).card *
          if hx : RegularOutside (J.1.erase x.1) α then
            ∑ y ∈ (J.1.erase x.1).attach,
              (-1 : R) ^ ((J.1.erase x.1).filter (· < y.1)).card *
                if hy : RegularOutside ((J.1.erase x.1).erase y.1) α then
                  f ⟨(J.1.erase x.1).erase y.1,
                    by
                      rw [Finset.card_erase_of_mem y.2, Finset.card_erase_of_mem x.2, J.2.1]
                      omega,
                    hy⟩
                else 0
          else 0) =
      ∑ x ∈ J.1, ∑ y ∈ J.1, g x y := by
    have h1 : ∀ x ∈ J.1.attach,
        (-1 : R) ^ (J.1.filter (· < x.1)).card *
          (if hx : RegularOutside (J.1.erase x.1) α then
            ∑ y ∈ (J.1.erase x.1).attach,
              (-1 : R) ^ ((J.1.erase x.1).filter (· < y.1)).card *
                if hy : RegularOutside ((J.1.erase x.1).erase y.1) α then
                  f ⟨(J.1.erase x.1).erase y.1,
                    by
                      rw [Finset.card_erase_of_mem y.2, Finset.card_erase_of_mem x.2, J.2.1]
                      omega,
                    hy⟩
                else 0
          else 0) =
        ∑ y ∈ J.1, g x.1 y := by
      intro x _
      have herase_sum : ∑ y ∈ J.1, g x.1 y = ∑ y ∈ J.1.erase x.1, g x.1 y := by
        rw [← Finset.add_sum_erase J.1 (g x.1) x.2]
        simp [g]
      rw [herase_sum]
      by_cases hx : RegularOutside (J.1.erase x.1) α
      · rw [dite_eq_left hx, Finset.mul_sum]
        rw [← Finset.sum_attach (J.1.erase x.1) (fun y => g x.1 y)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hne : x.1 ≠ y.1 := (Finset.mem_erase.mp y.2).1.symm
        have hcard : ((J.1.erase x.1).erase y.1).card = q + 1 := by
          rw [Finset.card_erase_of_mem y.2, Finset.card_erase_of_mem x.2, J.2.1]; omega
        simp only [g, ite_eq_right hne, hcard, true_and, ← mul_assoc, ← pow_add]
      · rw [dite_eq_right hx, mul_zero]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        have hnot : ¬ RegularOutside ((J.1.erase x.1).erase y) α := fun hy =>
          hx fun i hi => hy i fun hmem => hi (Finset.erase_subset y _ hmem)
        by_cases hxy : x.1 = y
        · simp [g, hxy]
        · simp [g, hxy, hnot]
    rw [Finset.sum_congr rfl h1, Finset.sum_attach J.1 (fun x => ∑ y ∈ J.1, g x y)]
  rw [hsum]
  have hanti : ∀ x ∈ J.1, ∀ y ∈ J.1, g x y + g y x = 0 := by
    intro x hx y hy
    by_cases hxy : x = y
    · simp [g, hxy]
    · have hyx : y ≠ x := Ne.symm hxy
      have herase : (J.1.erase x).erase y = (J.1.erase y).erase x := Finset.erase_right_comm
      have hsign :
          (-1 : R) ^ ((J.1.filter (· < x)).card + ((J.1.erase x).filter (· < y)).card) +
          (-1 : R) ^ ((J.1.filter (· < y)).card + ((J.1.erase y).filter (· < x)).card) = 0 := by
        have hlt_case : ∀ a b, a ∈ J.1 → b ∈ J.1 → a < b →
            ((J.1.filter (· < b)).card + ((J.1.erase b).filter (· < a)).card) =
            ((J.1.filter (· < a)).card + ((J.1.erase a).filter (· < b)).card) + 1 := by
          intro a b ha _ hab
          have h1 : (J.1.erase a).filter (· < b) = (J.1.filter (· < b)).erase a := by
            ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          have h2 : (J.1.erase b).filter (· < a) = J.1.filter (· < a) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hz⟩, hza⟩; exact ⟨hz, hza⟩
            · rintro ⟨hz, hza⟩; exact ⟨⟨ne_of_lt (lt_trans hza hab), hz⟩, hza⟩
          have hamem : a ∈ J.1.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
          rw [h1, h2, Finset.card_erase_of_mem hamem]
          have hpos : 0 < (J.1.filter (· < b)).card := Finset.card_pos.mpr ⟨a, hamem⟩
          omega
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rw [hlt_case x y hx hy hlt, pow_succ]; ring
        · rw [hlt_case y x hy hx hgt, pow_succ]; ring
      simp only [g, ite_eq_right hxy, ite_eq_right hyx]
      rw [← herase, ← add_mul, hsign, zero_mul]
  have hanti_diag : ∀ x ∈ J.1, g x x = 0 := fun x _ => by simp [g]
  have hsum_zero : ∀ S : Finset (Fin (n + 1)),
      (∀ x ∈ S, g x x = 0) → (∀ x ∈ S, ∀ y ∈ S, g x y + g y x = 0) →
      ∑ x ∈ S, ∑ y ∈ S, g x y = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a s ha ih =>
      intro hd ha'
      have hs : ∑ x ∈ s, ∑ y ∈ s, g x y = 0 :=
        ih (fun x hx => hd x (Finset.mem_insert_of_mem hx))
          (fun x hx y hy => ha' x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      have hpair : ∑ x ∈ s, (g a x + g x a) = 0 := Finset.sum_eq_zero fun x hx =>
        ha' a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
      simp only [Finset.sum_insert ha, hd a (Finset.mem_insert_self a s), zero_add]
      rw [Finset.sum_add_distrib, hs, add_zero, ← Finset.sum_add_distrib]
      exact hpair
  exact hsum_zero J.1 hanti_diag hanti

/-- The monomial fiber Čech cochain complex `fiberComplex R n α : CochainComplex (ModuleCat R) ℕ`
for an exponent vector `α` of total degree `m` on `ℙⁿ_R`. -/
@[expose]
noncomputable def fiberComplex (R : Type u) [CommRing R] (n : ℕ) {m : ℤ} (α : LaurentExp n m) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of
    (fun q => ModuleCat.of R (fiberCochain R n α q))
    (fun q => ModuleCat.ofHom (fiberDiff R n α q))
    (fun q => ModuleCat.hom_ext (fiberDiff_comp_fiberDiff R n α q))

@[simp]
theorem fiberComplex_X (R : Type u) [CommRing R] (n : ℕ) {m : ℤ} (α : LaurentExp n m) (q : ℕ) :
    (fiberComplex R n α).X q = ModuleCat.of R (fiberCochain R n α q) :=
  rfl

@[simp]
theorem fiberComplex_d_hom (R : Type u) [CommRing R] (n : ℕ) {m : ℤ} (α : LaurentExp n m)
    (q : ℕ) :
    ((fiberComplex R n α).d q (q + 1)).hom = fiberDiff R n α q := by
  simp [fiberComplex]
  rfl

/-- Degree-`q` Čech cohomology of the `α`-monomial fiber on `ℙⁿ_R`, defined as the canonical
homology `↥((fiberComplex R n α).homology q)` of the cochain complex `fiberComplex R n α`. -/
noncomputable abbrev fiberCohomology (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (q : ℕ) : Type u :=
  ↥((fiberComplex R n α).homology q)

private noncomputable def fiberHomotopy (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (j₀ : Fin (n + 1)) (q : ℕ) :
    fiberCochain R n α (q + 1) →ₗ[R] fiberCochain R n α q where
  toFun f I :=
    if h : j₀ ∈ I.1 then 0
    else
      (-1 : R) ^ ((insert j₀ I.1).filter (· < j₀)).card *
        f ⟨insert j₀ I.1, by rw [Finset.card_insert_of_notMem h, I.2.1],
          fun i hi => I.2.2 i (fun hi' => hi (Finset.mem_insert_of_mem hi'))⟩
  map_add' f g := by
    ext I
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    ext I
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma neg_one_pow_sq_mul {R : Type*} [Ring R] (k : ℕ) (x : R) :
    (-1 : R) ^ k * ((-1 : R) ^ k * x) = x := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

private lemma fiberHomotopy_spec (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (j₀ : Fin (n + 1)) (hj₀ : 0 ≤ α.1 j₀) (q : ℕ)
    (f : fiberCochain R n α (q + 1)) :
    fiberDiff R n α q (fiberHomotopy R n α j₀ q f) +
      fiberHomotopy R n α j₀ (q + 1) (fiberDiff R n α (q + 1) f) = f := by
  ext J
  simp only [Pi.add_apply]
  by_cases hj : j₀ ∈ J.1
  · have h2 : fiberHomotopy R n α j₀ (q + 1) (fiberDiff R n α (q + 1) f) J = 0 := by
      simp [fiberHomotopy, hj]
    rw [h2, add_zero, fiberDiff_apply, Finset.sum_eq_single ⟨j₀, hj⟩]
    · have hreg : RegularOutside (J.1.erase j₀) α := fun i hi => by
        by_cases hij : i = j₀
        · rwa [hij]
        · exact J.2.2 i (fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩))
      rw [dite_eq_left hreg]
      simp only [fiberHomotopy, LinearMap.coe_mk, AddHom.coe_mk, Finset.notMem_erase, ↓reduceDIte]
      have hJ : (⟨insert j₀ (J.1.erase j₀), by
          rw [Finset.card_insert_of_notMem (Finset.notMem_erase j₀ J.1),
            Finset.card_erase_of_mem hj, J.2.1]; omega,
          fun i hi => hreg i (fun hi' => hi (Finset.mem_insert_of_mem hi'))⟩ :
          { I : Finset (Fin (n + 1)) // I.card = q + 1 + 1 ∧ RegularOutside I α }) = J :=
        Subtype.ext (Finset.insert_erase hj)
      rw [hJ, Finset.insert_erase hj]
      exact neg_one_pow_sq_mul _ _
    · intro x _ hx
      have hne : x.1 ≠ j₀ := fun h => hx (Subtype.ext h)
      split_ifs with hreg
      · simp [fiberHomotopy, Finset.mem_erase, hne.symm, hj]
      · ring
    · exact fun h => absurd (Finset.mem_attach _ _) h
  · let K : { I : Finset (Fin (n + 1)) // I.card = q + 1 + 1 + 1 ∧ RegularOutside I α } :=
      ⟨insert j₀ J.1, by rw [Finset.card_insert_of_notMem hj, J.2.1],
        fun i hi => J.2.2 i (fun hi' => hi (Finset.mem_insert_of_mem hi'))⟩
    have h2 : fiberHomotopy R n α j₀ (q + 1) (fiberDiff R n α (q + 1) f) J =
        (-1 : R) ^ (K.1.filter (· < j₀)).card * fiberDiff R n α (q + 1) f K := by
      simp [fiberHomotopy, hj, K]
    rw [h2]
    simp only [fiberDiff_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach K.1 ⟨j₀, Finset.mem_insert_self j₀ J.1⟩),
      mul_add]
    have hdiag :
        (-1 : R) ^ (K.1.filter (· < j₀)).card *
          ((-1 : R) ^ (K.1.filter (· < j₀)).card *
            if h : RegularOutside (K.1.erase j₀) α then
              f ⟨K.1.erase j₀, by
                rw [Finset.card_erase_of_mem (Finset.mem_insert_self j₀ J.1), K.2.1]; omega, h⟩
            else 0) = f J := by
      have hKJ : K.1.erase j₀ = J.1 := Finset.erase_insert hj
      have hreg : RegularOutside (K.1.erase j₀) α := by rw [hKJ]; exact J.2.2
      rw [dite_eq_left hreg]
      have hsub : (⟨K.1.erase j₀, by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self j₀ J.1), K.2.1]; omega, hreg⟩ :
          { I : Finset (Fin (n + 1)) // I.card = q + 1 + 1 ∧ RegularOutside I α }) = J :=
        Subtype.ext hKJ
      rw [hsub]; exact neg_one_pow_sq_mul _ _
    rw [hdiag]
    suffices hcancel :
        (∑ x ∈ J.1.attach, (-1 : R) ^ (J.1.filter (· < x.1)).card *
          if h : RegularOutside (J.1.erase x.1) α then
            fiberHomotopy R n α j₀ q f
              ⟨J.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, J.2.1]; omega, h⟩
          else 0) +
        (-1 : R) ^ (K.1.filter (· < j₀)).card *
          (∑ x ∈ K.1.attach.erase ⟨j₀, Finset.mem_insert_self j₀ J.1⟩,
            (-1 : R) ^ (K.1.filter (· < x.1)).card *
              if h : RegularOutside (K.1.erase x.1) α then
                f ⟨K.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, K.2.1]; omega, h⟩
              else 0) = 0 by linear_combination hcancel
    rw [Finset.mul_sum]
    have hsum_eq :
        (∑ x ∈ K.1.attach.erase ⟨j₀, Finset.mem_insert_self j₀ J.1⟩,
          (-1 : R) ^ (K.1.filter (· < j₀)).card * ((-1 : R) ^ (K.1.filter (· < x.1)).card *
            if h : RegularOutside (K.1.erase x.1) α then
              f ⟨K.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, K.2.1]; omega, h⟩
            else 0)) =
        ∑ x ∈ J.1.attach,
          (-1 : R) ^ (K.1.filter (· < j₀)).card * ((-1 : R) ^ (K.1.filter (· < x.1)).card *
            if h : RegularOutside (K.1.erase x.1) α then
              f ⟨K.1.erase x.1, by
                rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem x.2), K.2.1]; omega, h⟩
            else 0) :=
      Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
          (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩)
        (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun x _ => ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩,
          Finset.mem_erase.mpr ⟨fun h => hj (Subtype.mk.inj h ▸ x.2), Finset.mem_attach _ _⟩,
          rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : x.1 ≠ j₀ := fun h => hj (h ▸ x.2)
    have herase_eq : K.1.erase x.1 = insert j₀ (J.1.erase x.1) := by
      ext i; simp only [K, Finset.mem_erase, Finset.mem_insert]
      by_cases hi : i = j₀ <;> [(subst hi; simp [hne.symm]); simp [hi]]
    have hreg_iff : RegularOutside (J.1.erase x.1) α ↔ RegularOutside (K.1.erase x.1) α := by
      rw [herase_eq]
      exact ⟨fun h i hi => h i (fun hi' => hi (Finset.mem_insert_of_mem hi')),
        fun h i hi => if hij : i = j₀ then hij ▸ hj₀
          else h i (fun hi' => hi ((Finset.mem_insert.mp hi').resolve_left hij))⟩
    by_cases hreg : RegularOutside (J.1.erase x.1) α
    · have hreg' : RegularOutside (K.1.erase x.1) α := hreg_iff.mp hreg
      rw [dite_eq_left hreg, dite_eq_left hreg']
      have hnotmem : j₀ ∉ J.1.erase x.1 := fun h => hj (Finset.mem_of_mem_erase h)
      simp only [fiberHomotopy, LinearMap.coe_mk, AddHom.coe_mk, hnotmem, ↓reduceDIte]
      have hsub : (⟨insert j₀ (J.1.erase x.1), by
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem x.2, J.2.1]; omega,
          fun i hi => hreg i (fun hi' => hi (Finset.mem_insert_of_mem hi'))⟩ :
          { I : Finset (Fin (n + 1)) // I.card = q + 1 + 1 ∧ RegularOutside I α }) =
          ⟨K.1.erase x.1, by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem x.2), K.2.1]; omega, hreg'⟩ :=
        Subtype.ext herase_eq.symm
      rw [hsub]
      have hcard :
          (J.1.filter (· < x.1)).card + ((insert j₀ (J.1.erase x.1)).filter (· < j₀)).card + 1 =
            (K.1.filter (· < j₀)).card + (K.1.filter (· < x.1)).card := by
        have hK1 : K.1.filter (· < j₀) = J.1.filter (· < j₀) := by
          simp only [K, Finset.filter_insert, lt_self_iff_false, ↓reduceIte]
        have hI1 :
            (insert j₀ (J.1.erase x.1)).filter (· < j₀) = (J.1.erase x.1).filter (· < j₀) := by
          simp only [Finset.filter_insert, lt_self_iff_false, ↓reduceIte]
        rw [hK1, hI1]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (J.1.erase x.1).filter (· < j₀) = (J.1.filter (· < j₀)).erase x.1 := by
            ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          have h2 : K.1.filter (· < x.1) = J.1.filter (· < x.1) := by
            simp only [K, Finset.filter_insert, not_lt.mpr (le_of_lt hlt), ↓reduceIte]
          have hxmem : x.1 ∈ J.1.filter (· < j₀) := Finset.mem_filter.mpr ⟨x.2, hlt⟩
          rw [h1, h2, Finset.card_erase_of_mem hxmem]
          have hpos : 0 < (J.1.filter (· < j₀)).card := Finset.card_pos.mpr ⟨x.1, hxmem⟩; omega
        · have h1 : (J.1.erase x.1).filter (· < j₀) = J.1.filter (· < j₀) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩,
              fun h => ⟨⟨fun hix => absurd (hix ▸ h.2) (not_lt.mpr hgt.le), h.1⟩, h.2⟩⟩
          have h2 : K.1.filter (· < x.1) = insert j₀ (J.1.filter (· < x.1)) := by
            simp only [K, Finset.filter_insert, hgt, ↓reduceIte]
          have hjnot : j₀ ∉ J.1.filter (· < x.1) := fun h => hj (Finset.mem_filter.mp h).1
          rw [h1, h2, Finset.card_insert_of_notMem hjnot]; omega
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← hcard, pow_succ]; ring
    · have hreg' : ¬ RegularOutside (K.1.erase x.1) α := mt hreg_iff.mpr hreg
      rw [dite_eq_right hreg, dite_eq_right hreg']; ring

private noncomputable def fiberCohomologyEquivQuot (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (q : ℕ) :
    fiberCohomology R n α q ≃ₗ[R]
      HomologicalComplex.CochainHomology (fiberDiff R n α) q :=
  let hd : (fun k => ((fiberComplex R n α).d k (k + 1)).hom) = fiberDiff R n α :=
    funext (fiberComplex_d_hom R n α)
  hd ▸ (HomologicalComplex.cochainComplexHomologyEquiv (fiberComplex R n α) q)

private lemma fiberCohomology_subsingleton_of_gt (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) {q : ℕ} (hq : n < q) : Subsingleton (fiberCohomology R n α q) := by
  have : IsEmpty { I : Finset (Fin (n + 1)) // I.card = q + 1 ∧ RegularOutside I α } :=
    ⟨fun ⟨I, hI, _⟩ => by
      have hle : I.card ≤ n + 1 := by simpa using Finset.card_le_univ I
      omega⟩
  have : Subsingleton (fiberCochain R n α q) := inferInstance
  have : Subsingleton (HomologicalComplex.cochainCocycles (fiberDiff R n α) q) := inferInstance
  exact (fiberCohomologyEquivQuot R n α q).toEquiv.subsingleton

private lemma fiberCohomology_subsingleton_of_pos_of_exists_nonneg (R : Type u) [CommRing R]
    (n : ℕ) {m : ℤ} (α : LaurentExp n m) (h : ∃ j₀, 0 ≤ α.1 j₀) {q : ℕ} (hq : 0 < q) :
    Subsingleton (fiberCohomology R n α q) := by
  rcases h with ⟨j₀, hj₀⟩
  cases q with
  | zero => omega
  | succ q =>
    refine (fiberCohomologyEquivQuot R n α (q + 1)).toEquiv.subsingleton_congr.mpr ?_
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ f =>
      rw [Submodule.Quotient.mk_eq_zero, HomologicalComplex.mem_cochainCoboundaries_succ]
      refine ⟨fiberHomotopy R n α j₀ q f.1, ?_⟩
      have hf : fiberDiff R n α (q + 1) f.1 = 0 := f.2
      have hspec := fiberHomotopy_spec R n α j₀ hj₀ q f.1
      rw [hf, map_zero, add_zero] at hspec
      exact hspec

private lemma fiberCohomology_zero_subsingleton_of_mixed (R : Type u) [CommRing R] (n : ℕ)
    {m : ℤ} (α : LaurentExp n m) (hneg : ∃ i, α.1 i < 0) (hnonneg : ∃ j, 0 ≤ α.1 j) :
    Subsingleton (fiberCohomology R n α 0) := by
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨j, hj⟩ := hnonneg
  have hij : i ≠ j := by rintro rfl; omega
  refine (fiberCohomologyEquivQuot R n α 0).toEquiv.subsingleton_congr.mpr ?_
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun f g => ?_
  have hzero : ∀ h : HomologicalComplex.cochainCocycles (fiberDiff R n α) 0, h = 0 := by
    intro h
    apply Subtype.ext
    funext I
    have hf : fiberDiff R n α 0 h.1 = 0 := h.2
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp I.2.1
    have hi_mem : i ∈ I.1 := by
      by_contra hni
      have := I.2.2 i hni
      omega
    have hI_eq : I.1 = {i} := by
      rw [hk] at hi_mem ⊢
      rw [Finset.mem_singleton.mp hi_mem]
    let J : Finset (Fin (n + 1)) := {i, j}
    have hJ_card : J.card = 1 + 1 := Finset.card_pair hij
    have hJ_reg : RegularOutside J α := by
      intro x hx
      apply I.2.2 x
      rw [hI_eq, Finset.mem_singleton]
      intro hxi
      exact hx (by simp [J, hxi])
    have hJ_erase_j : J.erase j = I.1 := by
      ext x
      simp only [J, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, hI_eq]
      constructor
      · rintro ⟨hxj, rfl | rfl⟩
        · rfl
        · exact absurd rfl hxj
      · rintro rfl
        exact ⟨hij, Or.inl rfl⟩
    have heval := congr_fun hf ⟨J, hJ_card, hJ_reg⟩
    simp only [fiberDiff_apply, Pi.zero_apply] at heval
    let jx : { x // x ∈ J } := ⟨j, by simp [J]⟩
    rw [Finset.sum_eq_single jx] at heval
    · have hreg_j : RegularOutside (J.erase j) α := by
        rw [hJ_erase_j]
        exact I.2.2
      rw [dite_eq_left hreg_j] at heval
      have hsub : (⟨J.erase j, by rw [Finset.card_erase_of_mem jx.2, hJ_card], hreg_j⟩ :
          { I : Finset (Fin (n + 1)) // I.card = 0 + 1 ∧ RegularOutside I α }) = I :=
        Subtype.ext hJ_erase_j
      rw [hsub] at heval
      have hmul := congrArg (fun z => (-1 : R) ^ (J.filter (· < j)).card * z) heval
      rw [neg_one_pow_sq_mul, mul_zero] at hmul
      exact hmul
    · intro x _ hne
      have hx_eq : x.1 = i := by
        have hxmem := x.2
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with hxi | hxj
        · exact hxi
        · exact absurd (Subtype.ext hxj) hne
      have hnot : ¬ RegularOutside (J.erase x.1) α := by
        intro hreg
        have := hreg i (by simp [hx_eq])
        omega
      rw [dite_eq_right hnot, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_attach J jx) hnot
  rw [hzero f, hzero g]

private lemma fiberCohomology_subsingleton_of_neg_of_ne (R : Type u) [CommRing R] (n : ℕ)
    {m : ℤ} (α : LaurentExp n m) (h : ∀ i, α.1 i < 0) {q : ℕ} (hq : q ≠ n) :
    Subsingleton (fiberCohomology R n α q) := by
  have hempty : ∀ I : Finset (Fin (n + 1)), I.card = q + 1 → RegularOutside I α → False := by
    intro I hcard hreg
    have huniv : I = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      exact absurd (hreg i hi) (not_le.mpr (h i))
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    exact hq (by omega)
  refine (fiberCohomologyEquivQuot R n α q).toEquiv.subsingleton_congr.mpr ?_
  refine ⟨fun x y => Quotient.inductionOn₂' x y fun a b => ?_⟩
  congr 1
  exact Subtype.ext (funext fun ⟨I, hcard, hreg⟩ => (hempty I hcard hreg).elim)

/-- Evaluation at the singleton `{0}` on degree-`0` cohomology of a nonnegative monomial fiber. -/
noncomputable def fiberCohomologyZeroEval (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (h : ∀ i, 0 ≤ α.1 i) : fiberCohomology R n α 0 →ₗ[R] R where
  toFun x :=
    (HomologicalComplex.cochainHomologyZeroEquiv (fiberDiff R n α)
      (fiberCohomologyEquivQuot R n α 0 x)).1 ⟨{0}, Finset.card_singleton 0, fun i _ => h i⟩
  map_add' x y := by simp
  map_smul' c x := by simp

@[simp]
private theorem fiberCohomologyZeroEval_apply (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (h : ∀ i, 0 ≤ α.1 i) (x : fiberCohomology R n α 0) :
    fiberCohomologyZeroEval R n α h x =
      (HomologicalComplex.cochainHomologyZeroEquiv (fiberDiff R n α)
        (fiberCohomologyEquivQuot R n α 0 x)).1 ⟨{0}, Finset.card_singleton 0, fun i _ => h i⟩ :=
  rfl

private lemma fiberCohomologyZeroEval_bijective (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (h : ∀ i, 0 ≤ α.1 i) :
    Function.Bijective (fiberCohomologyZeroEval R n α h) := by
  have hdiff_pair : ∀ (f : fiberCochain R n α 0) (a b : Fin (n + 1)) (hab : a < b),
      fiberDiff R n α 0 f ⟨{a, b}, Finset.card_pair hab.ne, fun i _ => h i⟩ =
        f ⟨{b}, Finset.card_singleton b, fun i _ => h i⟩ -
        f ⟨{a}, Finset.card_singleton a, fun i _ => h i⟩ := by
    intro f a b hab
    have hattach : ({a, b} : Finset (Fin (n + 1))).attach =
        {⟨a, Finset.mem_insert_self a {b}⟩,
          ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩} := by
      ext ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
    have ha_erase : ({a, b} : Finset (Fin (n + 1))).erase a = {b} :=
      Finset.erase_insert (by simp [hab.ne])
    have hb_erase : ({a, b} : Finset (Fin (n + 1))).erase b = {a} := by
      rw [Finset.pair_comm]
      exact Finset.erase_insert (by simp [hab.ne.symm])
    have ha_filt : (({a, b} : Finset (Fin (n + 1))).filter (· < a)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact lt_irrefl _
      · exact not_lt.mpr hab.le
    have hb_filt : (({a, b} : Finset (Fin (n + 1))).filter (· < b)).card = 1 := by
      have hset : ({a, b} : Finset (Fin (n + 1))).filter (· < b) = {a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact (lt_irrefl _ hx).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hab⟩
      rw [hset, Finset.card_singleton]
    change ∑ x ∈ ({a, b} : Finset (Fin (n + 1))).attach, _ = _
    rw [hattach, Finset.sum_pair (by simp [hab.ne])]
    simp only [ha_filt, hb_filt, pow_zero, pow_one, one_mul, neg_one_mul,
      dite_eq_left (fun i _ => h i)]
    rw [sub_eq_add_neg]
    congr 1
    · congr 1
      exact Subtype.ext ha_erase
    · congr 2
      exact Subtype.ext hb_erase
  let e := (fiberCohomologyEquivQuot R n α 0).trans
    (HomologicalComplex.cochainHomologyZeroEquiv (fiberDiff R n α))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply e.injective
    rw [map_zero]
    have hf0 : (e x).1 ⟨{0}, Finset.card_singleton 0, fun i _ => h i⟩ = 0 := hx
    refine Subtype.ext (funext fun I => ?_)
    rcases Finset.card_eq_one.mp I.2.1 with ⟨i, hi⟩
    have hI : I = ⟨{i}, Finset.card_singleton i, fun j _ => h j⟩ := Subtype.ext hi
    rw [hI]
    by_cases hi0 : i = 0
    · subst hi0
      exact hf0
    · have hpos : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hi0
      have hker :
          fiberDiff R n α 0 (e x).1 ⟨{0, i}, Finset.card_pair hpos.ne, fun j _ => h j⟩ = 0 :=
        congr_fun (LinearMap.mem_ker.mp (e x).2) _
      rw [hdiff_pair (e x).1 0 i hpos, hf0, sub_zero] at hker
      exact hker
  · intro c
    let f : fiberCochain R n α 0 := fun _ => c
    have hf : f ∈ LinearMap.ker (fiberDiff R n α 0) := by
      rw [LinearMap.mem_ker]
      funext J
      rcases Finset.card_eq_two.mp J.2.1 with ⟨a, b, hab, hJ⟩
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have hJ' : J = ⟨{a, b}, Finset.card_pair hlt.ne, fun i _ => h i⟩ := Subtype.ext hJ
        rw [hJ', hdiff_pair f a b hlt, sub_self]; rfl
      · have hJ' : J = ⟨{b, a}, Finset.card_pair hlt.ne, fun i _ => h i⟩ :=
          Subtype.ext (by rw [hJ, Finset.pair_comm])
        rw [hJ', hdiff_pair f b a hlt, sub_self]; rfl
    refine ⟨e.symm ⟨f, hf⟩, ?_⟩
    rw [fiberCohomologyZeroEval_apply]
    dsimp [e]
    simp
    rfl

/-- Evaluation at `Finset.univ` on top-degree cohomology of a strictly negative monomial fiber. -/
noncomputable def fiberCohomologyTopEval (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (h : ∀ i, α.1 i < 0) : fiberCohomology R n α n →ₗ[R] R :=
  let liftKer :
      HomologicalComplex.cochainCocycles (fiberDiff R n α) n →ₗ[R] R :=
    { toFun := fun f =>
        f.1 ⟨Finset.univ, by simp, fun i hi => absurd (Finset.mem_univ i) hi⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (Submodule.liftQ _ liftKer (fun f hf => by
    cases n with
    | zero =>
      simp only [HomologicalComplex.cochainCoboundaries_zero, Submodule.mem_bot] at hf
      simp [liftKer, hf]
    | succ k =>
      simp only [LinearMap.mem_ker, HomologicalComplex.mem_cochainCoboundaries_succ,
        LinearMap.mem_range] at hf ⊢
      rcases hf with ⟨u, hu⟩
      have hu0 : u = 0 := by
        ext ⟨I, hI, hreg⟩
        have hsub : Finset.univ ⊆ I := by
          intro i _
          by_contra hi
          exact (h i).not_ge (hreg i hi)
        have hcard : k + 1 < I.card := by simpa using Finset.card_le_card hsub
        omega
      have hf0 : f.1 = 0 := by simpa [hu0] using hu.symm
      simp [liftKer, hf0])).comp (fiberCohomologyEquivQuot R n α n).toLinearMap

@[simp]
private theorem fiberCohomologyTopEval_symm_mk (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (h : ∀ i, α.1 i < 0)
    (f : HomologicalComplex.cochainCocycles (fiberDiff R n α) n) :
    fiberCohomologyTopEval R n α h
        ((fiberCohomologyEquivQuot R n α n).symm (Submodule.Quotient.mk f)) =
      f.1 ⟨Finset.univ, by simp, fun i hi => absurd (Finset.mem_univ i) hi⟩ := by
  simp [fiberCohomologyTopEval]

private lemma fiberCohomologyTopEval_bijective (R : Type u) [CommRing R] (n : ℕ) {m : ℤ}
    (α : LaurentExp n m) (h : ∀ i, α.1 i < 0) :
    Function.Bijective (fiberCohomologyTopEval R n α h) := by
  let qEquiv := fiberCohomologyEquivQuot R n α n
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun c => ?_⟩
  · obtain ⟨f, hf_eq⟩ := Submodule.Quotient.mk_surjective _ (qEquiv x)
    have hx' : x = qEquiv.symm (Submodule.Quotient.mk f) := by
      rw [hf_eq, LinearEquiv.symm_apply_apply]
    rw [hx', fiberCohomologyTopEval_symm_mk] at hx
    have hf0 : f = 0 := Subtype.ext (funext fun ⟨I, hI, hreg⟩ => by
      have hIuniv : I = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by
        by_contra hi
        exact (h i).not_ge (hreg i hi)
      have hsub : (⟨I, hI, hreg⟩ :
          { I : Finset (Fin (n + 1)) // I.card = n + 1 ∧ RegularOutside I α }) =
          ⟨Finset.univ, by simp, fun i hi => absurd (Finset.mem_univ i) hi⟩ :=
        Subtype.ext hIuniv
      rw [hsub]
      exact hx)
    rw [hx', hf0, Submodule.Quotient.mk_zero, map_zero]
  · have hker : (fun _ => c : fiberCochain R n α n) ∈
        HomologicalComplex.cochainCocycles (fiberDiff R n α) n := by
      rw [HomologicalComplex.mem_cochainCocycles_iff]
      funext ⟨J, hJ, _⟩
      have hle : J.card ≤ n + 1 := by simpa using J.card_le_univ
      omega
    refine ⟨qEquiv.symm (Submodule.Quotient.mk ⟨fun _ => c, hker⟩), ?_⟩
    exact fiberCohomologyTopEval_symm_mk R n α h ⟨fun _ => c, hker⟩

end FiberComplex

/-! ### Section 2: Cohomology of Twisting Sheaves `𝒪_{ℙⁿ_R}(m)` -/

section TwistingCohomology

/-- The degree-`q` algebraic Čech cohomology `H^q(ℙⁿ_R, 𝒪(m))` of the twisting sheaf `𝒪(m)` on
`ℙⁿ_R`, realized as the direct sum of its Laurent monomial fibers. -/
noncomputable abbrev twistingCohomology (R : Type u) [CommRing R] (n : ℕ) (m : ℤ)
    (q : ℕ) : Type u :=
  Π₀ α : LaurentExp n m, fiberCohomology R n α q

/-- Vanishing of `H^q(ℙⁿ_R, 𝒪(m))` for `q > n`. -/
theorem twistingCohomology_subsingleton_of_gt (R : Type u) [CommRing R] (n : ℕ) (m : ℤ)
    {q : ℕ} (hq : n < q) :
    Subsingleton (twistingCohomology R n m q) := by
  refine ⟨fun x y => ?_⟩
  ext α
  have := fiberCohomology_subsingleton_of_gt R n α hq
  exact Subsingleton.elim _ _

/-- Vanishing of intermediate cohomology `H^q(ℙⁿ_R, 𝒪(m))` for `0 < q < n`. -/
theorem twistingCohomology_subsingleton_intermediate (R : Type u) [CommRing R] (n : ℕ) (m : ℤ)
    {q : ℕ} (hq0 : 0 < q) (hqn : q < n) :
    Subsingleton (twistingCohomology R n m q) := by
  refine ⟨fun x y => ?_⟩
  ext α
  by_cases h : ∃ j₀, 0 ≤ α.1 j₀
  · have := fiberCohomology_subsingleton_of_pos_of_exists_nonneg R n α h hq0
    exact Subsingleton.elim _ _
  · push Not at h
    have := fiberCohomology_subsingleton_of_neg_of_ne R n α h (ne_of_lt hqn)
    exact Subsingleton.elim _ _

/-- Canonical `R`-linear map from `H⁰(ℙⁿ_R, 𝒪(m))` to the free `R`-module of nonnegative
degree-`m` monomials in `n + 1` variables. -/
@[expose]
noncomputable def twistingCohomologyZeroMap (R : Type u) [CommRing R] (n : ℕ) (m : ℤ) :
    twistingCohomology R n m 0 →ₗ[R] ({ α : LaurentExp n m // ∀ i, 0 ≤ α.1 i } →₀ R) :=
  DFinsupp.lsum R fun α =>
    if h : ∀ i, 0 ≤ α.1 i then
      (Finsupp.lsingle (⟨α, h⟩ : { α : LaurentExp n m // ∀ i, 0 ≤ α.1 i })).comp
        (fiberCohomologyZeroEval R n α h)
    else 0

@[simp]
theorem twistingCohomologyZeroMap_single_of_nonneg (R : Type u) [CommRing R] (n : ℕ) (m : ℤ)
    (α : LaurentExp n m) (h : ∀ i, 0 ≤ α.1 i) (x : fiberCohomology R n α 0) :
    twistingCohomologyZeroMap R n m (DFinsupp.single α x) =
      Finsupp.single ⟨α, h⟩ (fiberCohomologyZeroEval R n α h x) := by
  simp [twistingCohomologyZeroMap, h]

/-- For `n > 0`, global sections `H⁰(ℙⁿ_R, 𝒪(m))` are canonically isomorphic to the free
`R`-module of nonnegative degree-`m` monomials in `n + 1` variables. -/
theorem twistingCohomologyZeroMap_bijective (R : Type u) [CommRing R] (n : ℕ) (m : ℤ)
    (hn : 0 < n) :
    Function.Bijective (twistingCohomologyZeroMap R n m) := by
  have hsingle : ∀ (α : LaurentExp n m) (x : fiberCohomology R n α 0)
      (β : { α : LaurentExp n m // ∀ i, 0 ≤ α.1 i }),
      twistingCohomologyZeroMap R n m (DFinsupp.single α x) β =
        fiberCohomologyZeroEval R n β.1 β.2
          ((DFinsupp.single α x : twistingCohomology R n m 0) β.1) := by
    intro α x β
    simp only [twistingCohomologyZeroMap, DFinsupp.lsum_single]
    by_cases hα : α = β.1
    · subst hα
      simp [β.2]
    · simp only [DFinsupp.single_apply, hα, ↓reduceDIte, map_zero]
      split_ifs with h
      · simp [Subtype.ext_iff, Ne.symm hα]
      · rfl
  have hval : ∀ (f : twistingCohomology R n m 0)
      (β : { α : LaurentExp n m // ∀ i, 0 ≤ α.1 i }),
      twistingCohomologyZeroMap R n m f β = fiberCohomologyZeroEval R n β.1 β.2 (f β.1) := by
    intro f β
    induction f using DFinsupp.induction with
    | h0 => simp
    | ha α x f' _ _ ih =>
      rw [map_add, Finsupp.add_apply, DFinsupp.add_apply, map_add, hsingle, ih]
  refine ⟨?_, ?_⟩
  · intro f g hfg
    ext α
    by_cases h : ∀ i, 0 ≤ α.1 i
    · apply (fiberCohomologyZeroEval_bijective R n α h).1
      have h' := congrArg (fun y => y ⟨α, h⟩) hfg
      simpa only [hval] using h'
    · push Not at h
      by_cases hnonneg : ∃ j, 0 ≤ α.1 j
      · have := fiberCohomology_zero_subsingleton_of_mixed R n α h hnonneg
        exact Subsingleton.elim _ _
      · push Not at hnonneg
        have := fiberCohomology_subsingleton_of_neg_of_ne R n α hnonneg (Nat.ne_of_lt hn)
        exact Subsingleton.elim _ _
  · intro y
    induction y using Finsupp.induction with
    | zero => exact ⟨0, map_zero _⟩
    | single_add β c y' _ _ ih =>
      rcases ih with ⟨f', hf'⟩
      rcases (fiberCohomologyZeroEval_bijective R n β.1 β.2).2 c with ⟨x, hx⟩
      refine ⟨DFinsupp.single β.1 x + f', ?_⟩
      rw [map_add, hf']
      congr 1
      simp [twistingCohomologyZeroMap, β.2, hx]

/-- Canonical `R`-linear map from `Hⁿ(ℙⁿ_R, 𝒪(m))` to the free `R`-module of strictly negative
degree-`m` Laurent monomials in `n + 1` variables. -/
@[expose]
noncomputable def twistingCohomologyTopMap (R : Type u) [CommRing R] (n : ℕ) (m : ℤ) :
    twistingCohomology R n m n →ₗ[R] ({ α : LaurentExp n m // ∀ i, α.1 i < 0 } →₀ R) :=
  DFinsupp.lsum R fun α =>
    if h : ∀ i, α.1 i < 0 then
      (Finsupp.lsingle (⟨α, h⟩ : { α : LaurentExp n m // ∀ i, α.1 i < 0 })).comp
        (fiberCohomologyTopEval R n α h)
    else 0

@[simp]
theorem twistingCohomologyTopMap_single_of_neg (R : Type u) [CommRing R] (n : ℕ) (m : ℤ)
    (α : LaurentExp n m) (h : ∀ i, α.1 i < 0) (x : fiberCohomology R n α n) :
    twistingCohomologyTopMap R n m (DFinsupp.single α x) =
      Finsupp.single ⟨α, h⟩ (fiberCohomologyTopEval R n α h x) := by
  simp [twistingCohomologyTopMap, h]

/-- For `n > 0`, top cohomology `Hⁿ(ℙⁿ_R, 𝒪(m))` is canonically isomorphic to the free
`R`-module of strictly negative degree-`m` Laurent monomials in `n + 1` variables. -/
theorem twistingCohomologyTopMap_bijective (R : Type u) [CommRing R] (n : ℕ) (m : ℤ)
    (hn : 0 < n) :
    Function.Bijective (twistingCohomologyTopMap R n m) := by
  let e : (α : { α : LaurentExp n m // ∀ i, α.1 i < 0 }) →
      fiberCohomology R n α.1 n ≃ₗ[R] R := fun α =>
    LinearEquiv.ofBijective (fiberCohomologyTopEval R n α.1 α.2)
      (fiberCohomologyTopEval_bijective R n α.1 α.2)
  let inv : ({ α : LaurentExp n m // ∀ i, α.1 i < 0 } →₀ R) →ₗ[R]
      twistingCohomology R n m n :=
    Finsupp.lsum R fun α => (DFinsupp.lsingle α.1).comp (e α).symm.toLinearMap
  have hleft : inv.comp (twistingCohomologyTopMap R n m) = LinearMap.id := by
    apply DFinsupp.lhom_ext'
    intro α
    refine LinearMap.ext fun x => ?_
    by_cases h : ∀ i, α.1 i < 0
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, DFinsupp.lsingle_apply,
        twistingCohomologyTopMap, DFinsupp.lsum_single, dite_eq_left h, Finsupp.lsingle_apply,
        inv, Finsupp.lsum_single, LinearEquiv.coe_toLinearMap]
      rw [show fiberCohomologyTopEval R n α h x = (e ⟨α, h⟩) x from rfl,
        (e ⟨α, h⟩).symm_apply_apply]
    · have hex : ∃ j₀, 0 ≤ α.1 j₀ := by
        push Not at h
        exact h
      have : Subsingleton (fiberCohomology R n α n) :=
        fiberCohomology_subsingleton_of_pos_of_exists_nonneg R n α hex hn
      rw [Subsingleton.elim x 0]
      simp
  have hright : (twistingCohomologyTopMap R n m).comp inv = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro α
    refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
      inv, Finsupp.lsum_single, LinearEquiv.coe_toLinearMap, DFinsupp.lsingle_apply,
      twistingCohomologyTopMap, DFinsupp.lsum_single, dite_eq_left α.2]
    rw [show fiberCohomologyTopEval R n α.1 α.2 ((e α).symm c) = (e α) ((e α).symm c) from rfl,
      (e α).apply_symm_apply]
  exact ⟨fun x y hxy => by
      have hx := LinearMap.congr_fun hleft x
      have hy := LinearMap.congr_fun hleft y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
      rw [← hx, ← hy, hxy],
    fun y => ⟨inv y, by
      have hy := LinearMap.congr_fun hright y
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hy⟩⟩

/-- Serre duality isomorphism `Hⁿ(ℙⁿ_R, 𝒪(m)) ≃ₗ[R] H⁰(ℙⁿ_R, 𝒪(-n - 1 - m))` for twisting
sheaves on projective space of positive dimension over an arbitrary commutative ring `R`. -/
@[expose]
noncomputable def twistingCohomologySerreDuality (R : Type u) [CommRing R] (n : ℕ) (m : ℤ)
    (hn : 0 < n) :
    twistingCohomology R n m n ≃ₗ[R] twistingCohomology R n (-(n + 1 : ℤ) - m) 0 :=
  let expEquiv :
      { α : LaurentExp n m // ∀ i, α.1 i < 0 } ≃
        { β : LaurentExp n (-(n + 1 : ℤ) - m) // ∀ i, 0 ≤ β.1 i } :=
    { toFun := fun ⟨α, hα⟩ =>
        ⟨⟨fun i => -1 - α.1 i, by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, α.2]
          ring⟩,
          fun i => by dsimp; have := hα i; omega⟩
      invFun := fun ⟨β, hβ⟩ =>
        ⟨⟨fun i => -1 - β.1 i, by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, β.2]
          ring⟩,
          fun i => by dsimp; have := hβ i; omega⟩
      left_inv := fun ⟨⟨α, _⟩, _⟩ => by ext i; dsimp; omega
      right_inv := fun ⟨⟨β, _⟩, _⟩ => by ext i; dsimp; omega }
  (LinearEquiv.ofBijective _ (twistingCohomologyTopMap_bijective R n m hn)).trans <|
    (Finsupp.domLCongr expEquiv).trans
      (LinearEquiv.ofBijective _
        (twistingCohomologyZeroMap_bijective R n (-(n + 1 : ℤ) - m) hn)).symm

/-- Every Čech cohomology group `H^q(ℙⁿ_R, 𝒪(m))` is a finitely generated `R`-module. -/
theorem twistingCohomology_finite (R : Type u) [CommRing R] (n : ℕ) (m : ℤ) (q : ℕ) :
    Module.Finite R (twistingCohomology R n m q) := by
  have hfin : ∀ (k : ℕ) (m' : ℤ), Finite { α : LaurentExp k m' // ∀ i, 0 ≤ α.1 i } := by
    intro k m'
    refine Finite.of_injective
      (fun (α : { α : LaurentExp k m' // ∀ i, 0 ≤ α.1 i }) (i : Fin (k + 1)) =>
        (⟨(α.1.1 i).toNat, by
          have hle_m : α.1.1 i ≤ m' :=
            (Finset.single_le_sum (fun j _ => α.2 j) (Finset.mem_univ i)).trans_eq α.1.2
          have hge : 0 ≤ α.1.1 i := α.2 i
          omega⟩ : Fin (m'.toNat + 1))) ?_
    intro α β h
    ext i
    have hi := congrFun h i
    simp only [Fin.mk.injEq] at hi
    have hα := α.2 i
    have hβ := β.2 i
    omega
  by_cases hgt : n < q
  · have := twistingCohomology_subsingleton_of_gt R n m hgt
    infer_instance
  · have hle : q ≤ n := Nat.le_of_not_lt hgt
    by_cases hq0 : q = 0
    · subst hq0
      by_cases hn : n = 0
      · subst hn
        let α₀ : LaurentExp 0 m := ⟨fun _ => m, by simp⟩
        have hsub : ∀ α : LaurentExp 0 m, α = α₀ := fun α => by
          ext i
          have hi : i = 0 := Fin.ext (by omega)
          subst hi
          simpa [α₀] using α.2
        have hdiff0 : fiberDiff R 0 α₀ 0 = 0 := by
          ext f ⟨I, hI, _⟩
          have hle : I.card ≤ 1 := by simpa using Finset.card_le_univ I
          omega
        have hker_top : HomologicalComplex.cochainCocycles (fiberDiff R 0 α₀) 0 = ⊤ := by
          rw [eq_top_iff]
          intro f _
          rw [HomologicalComplex.mem_cochainCocycles_iff, hdiff0, LinearMap.zero_apply]
        have hfin_fib : Module.Finite R (fiberCohomology R 0 α₀ 0) :=
          Module.Finite.equiv
            (((fiberCohomologyEquivQuot R 0 α₀ 0).trans
              (HomologicalComplex.cochainHomologyZeroEquiv (fiberDiff R 0 α₀))).trans
              ((LinearEquiv.ofEq _ _ hker_top).trans Submodule.topEquiv)).symm
        refine Module.Finite.of_surjective
          (DFinsupp.lsingle (R := R) (M := fun α : LaurentExp 0 m => fiberCohomology R 0 α 0) α₀)
          fun x => ⟨x α₀, ?_⟩
        ext α
        rw [hsub α]
        simp
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have := hfin n m
        exact Module.Finite.equiv
          ((LinearEquiv.ofBijective _ (twistingCohomologyZeroMap_bijective R n m hn_pos)).trans
            (Finsupp.linearEquivFunOnFinite R R _)).symm
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      by_cases hqn : q < n
      · have := twistingCohomology_subsingleton_intermediate R n m hq_pos hqn
        infer_instance
      · have hq_eq : q = n := by omega
        subst hq_eq
        have := hfin q (-(q + 1 : ℤ) - m)
        exact Module.Finite.equiv
          ((twistingCohomologySerreDuality R q m hq_pos).trans <|
            (LinearEquiv.ofBijective _
              (twistingCohomologyZeroMap_bijective R q (-(q + 1 : ℤ) - m) hq_pos)).trans
              (Finsupp.linearEquivFunOnFinite R R _)).symm

private noncomputable def linearEquivOfSubsingleton {R : Type*} {A B : Type*} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B] [Subsingleton A] [Subsingleton B] :
    A ≃ₗ[R] B where
  toFun := 0
  invFun := 0
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- **Comparison with canonical projective-space sheaf cohomology**: for any commutative ring `R`,
`n > 0`, `m : ℤ`, and `q : ℕ`, the monomial-fiber Čech cohomology `twistingCohomology R n m q` is
`R`-linearly isomorphic to the canonical scheme cohomology
`TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 m) q` of the twisting
sheaf `𝒪_{ℙⁿ_R}(m)` on `Proj (Sym_R R^{n+1})`. -/
theorem nonempty_linearEquiv_twistingCohomology_schemeCohomology
    (R : Type u) [CommRing R] (n : ℕ) (hn : 0 < n) (m : ℤ) (q : ℕ) :
    Nonempty (twistingCohomology R n m q ≃ₗ[R]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (AlgebraicGeometry.Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) m) q) := by
  classical
  let b := Pi.basisFun R (Fin (n + 1))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  by_cases hgt : n < q
  · have h1 : Subsingleton (twistingCohomology R n m q) :=
      twistingCohomology_subsingleton_of_gt R n m hgt
    have h2 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (AlgebraicGeometry.Proj.twistingSheaf 𝒜 m) q) :=
      b.subsingleton_cohomology_proj_of_card_le (AlgebraicGeometry.Proj.twistingSheaf 𝒜 m) q
        (by simp [Fintype.card_fin]; omega)
    exact ⟨linearEquivOfSubsingleton⟩
  · by_cases hq0 : q = 0
    · subst hq0
      by_cases hm : m < 0
      · have h1 : Subsingleton (twistingCohomology R n m 0) := by
          have : IsEmpty { α : LaurentExp n m // ∀ i, 0 ≤ α.1 i } :=
            ⟨fun α => hm.not_ge (α.1.2 ▸ Finset.sum_nonneg fun i _ => α.2 i)⟩
          exact (LinearEquiv.ofBijective _
            (twistingCohomologyZeroMap_bijective R n m hn)).toEquiv.subsingleton
        have h2 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (AlgebraicGeometry.Proj.twistingSheaf 𝒜 m) 0) :=
          TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hm b
        exact ⟨linearEquivOfSubsingleton⟩
      · lift m to ℕ using (not_lt.mp hm)
        have hsum_count : ∀ t : Multiset (Fin (n + 1)),
            ∑ i : Fin (n + 1), Multiset.count i t = t.card := by
          intro t
          induction t using Multiset.induction_on with
          | empty => simp
          | @cons a s ih =>
            simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih]
            rw [Finset.sum_eq_single a]
            · simp [add_comm]
            · intro c _ hc; simp [hc]
            · intro ha; exact absurd (Finset.mem_univ a) ha
        let eSym : { α : LaurentExp n (m : ℤ) // ∀ i, 0 ≤ α.1 i } ≃ Sym (Fin (n + 1)) m :=
          { toFun := fun α =>
              ⟨∑ i : Fin (n + 1), Multiset.replicate (α.1.1 i).toNat i, by
                rw [Multiset.card_sum]
                simp only [Multiset.card_replicate]
                refine Nat.cast_injective (R := ℤ) ?_
                rw [Nat.cast_sum]
                calc ∑ i : Fin (n + 1), ((α.1.1 i).toNat : ℤ)
                    = ∑ i : Fin (n + 1), α.1.1 i :=
                      Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (α.2 i)
                  _ = (m : ℤ) := α.1.2⟩
            invFun := fun s =>
              ⟨⟨fun i => (Multiset.count i (s : Multiset (Fin (n + 1))) : ℤ), by
                rw [← Nat.cast_sum, hsum_count, Sym.card_coe]⟩,
                fun _ => Int.natCast_nonneg _⟩
            left_inv := fun α => by
              ext i
              change ((∑ j : Fin (n + 1), Multiset.replicate (α.1.1 j).toNat j).count i : ℤ) =
                α.1.1 i
              rw [Multiset.count_sum']
              simp only [Multiset.count_replicate]
              rw [Finset.sum_eq_single i]
              · simp [Int.toNat_of_nonneg (α.2 i)]
              · intro j _ hji; simp [hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            right_inv := fun s => by
              refine Subtype.ext (Multiset.ext.mpr fun i => ?_)
              change (∑ j : Fin (n + 1),
                Multiset.replicate (Multiset.count j (s : Multiset (Fin (n + 1)))) j).count i =
                Multiset.count i (s : Multiset (Fin (n + 1)))
              rw [Multiset.count_sum']
              simp only [Multiset.count_replicate]
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi }
        let b₀ := TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafBasis m b
        exact ⟨((LinearEquiv.ofBijective _ (twistingCohomologyZeroMap_bijective R n m hn)).trans
          (Finsupp.domLCongr eSym)).trans b₀.repr.symm⟩
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      by_cases hqn : q < n
      · have h1 : Subsingleton (twistingCohomology R n m q) :=
          twistingCohomology_subsingleton_intermediate R n m hq_pos hqn
        have h2 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (AlgebraicGeometry.Proj.twistingSheaf 𝒜 m) q) :=
          b.subsingleton_cohomology_twistingSheaf_of_lt_card m hq_pos
            (by simp [Fintype.card_fin]; omega)
        exact ⟨linearEquivOfSubsingleton⟩
      · cases n with
        | zero => exact absurd hn (lt_irrefl 0)
        | succ k =>
          have hqn_eq : q = k + 1 := by omega
          subst hqn_eq
          have hcard : Fintype.card (Fin (k + 1 + 1)) = k + 2 := by simp
          obtain ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf m hcard
          let eNeg : { α : LaurentExp (k + 1) m // ∀ i, α.1 i < 0 } ≃
              TauCeti.SymmetricAlgebra.negativeExponents (Fin (k + 1 + 1)) m :=
            { toFun := fun α =>
                ⟨α.1.1, TauCeti.SymmetricAlgebra.mem_negativeExponents.mpr ⟨α.1.2, α.2⟩⟩
              invFun := fun e =>
                ⟨⟨e.1, (TauCeti.SymmetricAlgebra.mem_negativeExponents.mp e.2).1⟩,
                  (TauCeti.SymmetricAlgebra.mem_negativeExponents.mp e.2).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact ⟨((LinearEquiv.ofBijective _
            (twistingCohomologyTopMap_bijective R (k + 1) m (Nat.succ_pos k))).trans
            (Finsupp.domLCongr eNeg)).trans φ.symm⟩

end TwistingCohomology

/-! ### Section 3: Flat Base Change of `ShortComplex` Homology and Scheme Cohomology -/

section FlatBaseChange

/-- Base-change of a `ShortComplex (ModuleCat A)` along an `A`-algebra `B` via `.rTensor B`. -/
noncomputable abbrev baseChangeShortComplex {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (S : ShortComplex (ModuleCat.{u} A)) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (ModuleCat.ofHom (S.f.hom.rTensor B))
    (ModuleCat.ofHom (S.g.hom.rTensor B)) (by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        ← LinearMap.rTensor_comp]
      have h0 : S.g.hom.comp S.f.hom = 0 := by
        rw [← ModuleCat.hom_comp, S.zero, ModuleCat.hom_zero]
      rw [h0, LinearMap.rTensor_zero])

/-- Canonical `A`-linear isomorphism between `↥S.homology` and `ker(S.g) / im(S.f)` for a
`ShortComplex (ModuleCat A)`. -/
noncomputable def shortComplexHomologyEquiv {A : Type u} [CommRing A]
    (S : ShortComplex (ModuleCat.{u} A)) :
    ↥S.homology ≃ₗ[A]
      (LinearMap.ker S.g.hom ⧸
        (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype) :=
  S.moduleCatHomologyIso.toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (by
      ext ⟨x, hx⟩
      simp [ShortComplex.moduleCatToCycles, Subtype.ext_iff]))

/-- Canonical `A`-linear comparison map from base-changed homology `S.homology ⊗[A] B` of a
`ShortComplex (ModuleCat A)` to the homology of the base-changed short complex obtained via
`.rTensor B`. -/
noncomputable def baseChangeShortComplexHomology {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (S : ShortComplex (ModuleCat.{u} A)) :
    ↥S.homology ⊗[A] B →ₗ[A] ↥(baseChangeShortComplex (B := B) S).homology :=
  let SB := baseChangeShortComplex (B := B) S
  let eS := shortComplexHomologyEquiv S
  let eSB := shortComplexHomologyEquiv SB
  let kerMap (b : B) :
      LinearMap.ker S.g.hom →ₗ[A]
        (LinearMap.ker (S.g.hom.rTensor B) ⧸
          (LinearMap.range (S.f.hom.rTensor B)).comap
            (LinearMap.ker (S.g.hom.rTensor B)).subtype) :=
    { toFun := fun x => Submodule.Quotient.mk ⟨x.1 ⊗ₜ[A] b, by
        change (S.g.hom.rTensor B) (x.1 ⊗ₜ[A] b) = 0
        rw [LinearMap.rTensor_tmul, x.2, TensorProduct.zero_tmul]⟩
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]; congr 1; ext; exact TensorProduct.add_tmul x.1 y.1 b
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1 }
  let step (b : B) :=
    Submodule.liftQ
      ((LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype) (kerMap b) (fun x hx => by
        rw [LinearMap.mem_ker]; change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        rcases hx with ⟨y, hy⟩
        refine ⟨y ⊗ₜ[A] b, ?_⟩
        change (S.f.hom.rTensor B) (y ⊗ₜ[A] b) = x.1 ⊗ₜ[A] b
        rw [LinearMap.rTensor_tmul, hy]; rfl)
  let bil :
      (LinearMap.ker S.g.hom ⧸
          (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype) →ₗ[A]
        B →ₗ[A]
        (LinearMap.ker (S.g.hom.rTensor B) ⧸
          (LinearMap.range (S.f.hom.rTensor B)).comap
            (LinearMap.ker (S.g.hom.rTensor B)).subtype) :=
    { toFun := fun q =>
        { toFun := fun b => step b q
          map_add' := fun b₁ b₂ => by
            induction q using Submodule.Quotient.induction_on with
            | _ x =>
              change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
              rw [← Submodule.Quotient.mk_add]
              congr 1; apply Subtype.ext; exact TensorProduct.tmul_add x.1 b₁ b₂
          map_smul' := fun a b => by
            induction q using Submodule.Quotient.induction_on with
            | _ x =>
              change Submodule.Quotient.mk _ = a • Submodule.Quotient.mk _
              rw [← Submodule.Quotient.mk_smul]
              congr 1; apply Subtype.ext; exact TensorProduct.tmul_smul a x.1 b }
      map_add' := fun q₁ q₂ => LinearMap.ext fun b => map_add (step b) q₁ q₂
      map_smul' := fun a q => LinearMap.ext fun b => map_smul (step b) a q }
  eSB.symm.toLinearMap.comp ((TensorProduct.lift bil).comp (eS.toLinearMap.rTensor B))

theorem baseChangeShortComplexHomology_tmul {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (S : ShortComplex (ModuleCat.{u} A))
    (x : LinearMap.ker S.g.hom) (b : B) :
    (shortComplexHomologyEquiv (baseChangeShortComplex (B := B) S))
      (baseChangeShortComplexHomology (B := B) S
        ((shortComplexHomologyEquiv S).symm (Submodule.Quotient.mk x) ⊗ₜ[A] b)) =
      Submodule.Quotient.mk ⟨x.1 ⊗ₜ[A] b, by
        change (S.g.hom.rTensor B) (x.1 ⊗ₜ[A] b) = 0
        rw [LinearMap.rTensor_tmul, x.2, TensorProduct.zero_tmul]⟩ := by
  simp only [baseChangeShortComplexHomology, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply]

/-- Flat base change commutes with `ShortComplex.homology` in `ModuleCat`: if `B` is a flat
`A`-algebra, then `baseChangeShortComplexHomology (B := B) S` is bijective. -/
theorem flat_shortComplexHomology_baseChange_bijective {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] (S : ShortComplex (ModuleCat.{u} A)) :
    Function.Bijective (baseChangeShortComplexHomology (B := B) S) := by
  let i : LinearMap.ker S.g.hom →ₗ[A] S.X₂ := (LinearMap.ker S.g.hom).subtype
  let f' : S.X₁ →ₗ[A] LinearMap.ker S.g.hom :=
    S.f.hom.codRestrict (LinearMap.ker S.g.hom) fun x => by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, S.zero,
        ModuleCat.hom_zero, LinearMap.zero_apply]
  let π := Submodule.mkQ ((LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype)
  let π' := Submodule.mkQ
    ((LinearMap.range (S.f.hom.rTensor B)).comap (LinearMap.ker (S.g.hom.rTensor B)).subtype)
  have hi_inj : Function.Injective (i.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap i Subtype.val_injective
  have hig : Function.Exact i S.g.hom := fun y =>
    ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨⟨_, hx⟩, h⟩ => h ▸ hx⟩
  have hex : Function.Exact (i.rTensor B) (S.g.hom.rTensor B) := Module.Flat.rTensor_exact B hig
  let j : LinearMap.ker S.g.hom ⊗[A] B →ₗ[A] LinearMap.ker (S.g.hom.rTensor B) :=
    (i.rTensor B).codRestrict (LinearMap.ker (S.g.hom.rTensor B)) fun w =>
      (hex ((i.rTensor B) w)).mpr ⟨w, rfl⟩
  have hj_surj : Function.Surjective j := fun ⟨z, hz⟩ =>
    let ⟨w, hw⟩ := (hex z).mp hz; ⟨w, Subtype.ext hw⟩
  have hπ_surj : Function.Surjective (π.rTensor B) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul q b =>
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      exact ⟨x ⊗ₜ[A] b, by simp [π]⟩
    | add _ _ hu₁ hu₂ =>
      rcases hu₁ with ⟨w₁, rfl⟩; rcases hu₂ with ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, map_add _ _ _⟩
  have hif : (i.rTensor B).comp (f'.rTensor B) = S.f.hom.rTensor B := by
    rw [← LinearMap.rTensor_comp]; congr 1
  have hπf : (π.rTensor B).comp (f'.rTensor B) = 0 := TensorProduct.ext' fun x b => by
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.zero_apply]
    have hfx : π (f' x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩
    rw [hfx, TensorProduct.zero_tmul]
  let eS := shortComplexHomologyEquiv S
  let eSB := shortComplexHomologyEquiv (baseChangeShortComplex (B := B) S)
  let mid := eSB.toLinearMap.comp
    ((baseChangeShortComplexHomology (B := B) S).comp (eS.symm.toLinearMap.rTensor B))
  have hcomm : mid.comp (π.rTensor B) = π'.comp j := TensorProduct.ext' fun z b => by
    have hj_coe : (j (z ⊗ₜ[A] b)).1 = (i.rTensor B) (z ⊗ₜ[A] b) := rfl
    have hjz : j (z ⊗ₜ[A] b) = ⟨z.1 ⊗ₜ[A] b, by
        change (S.g.hom.rTensor B) (z.1 ⊗ₜ[A] b) = 0
        rw [LinearMap.rTensor_tmul, LinearMap.mem_ker.mp z.2, TensorProduct.zero_tmul]⟩ := by
      apply Subtype.ext; rw [hj_coe, LinearMap.rTensor_tmul]; rfl
    simp only [mid, π, π', eS, eSB, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      Submodule.mkQ_apply, LinearEquiv.coe_toLinearMap, hjz]
    exact baseChangeShortComplexHomology_tmul (B := B) S z b
  have hbij_mid : Function.Bijective mid := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun y => ?_⟩
    · rcases hπ_surj u with ⟨w, rfl⟩
      have h1 : π' (j w) = 0 := by rw [← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply, hu]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      rcases h1 with ⟨v, hv⟩
      have h3 : (f'.rTensor B) v = w := hi_inj (by rw [← LinearMap.comp_apply, hif]; exact hv)
      rw [← h3, ← LinearMap.comp_apply, hπf, LinearMap.zero_apply]
    · rcases Submodule.Quotient.mk_surjective _ y with ⟨z, rfl⟩
      rcases hj_surj z with ⟨w, rfl⟩; exact ⟨(π.rTensor B) w, LinearMap.congr_fun hcomm w⟩
  have hfac : ⇑(baseChangeShortComplexHomology (B := B) S) =
      fun u => eSB.symm (mid ((LinearEquiv.rTensor B eS) u)) := by
    funext u
    have hr : (eS.symm.toLinearMap.rTensor B) ((LinearEquiv.rTensor B eS) u) = u := by
      induction u using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ hx hy => simp [map_add, hx, hy]
    simp only [mid, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hr,
      LinearEquiv.symm_apply_apply]
  rw [hfac]; exact eSB.symm.bijective.comp (hbij_mid.comp (LinearEquiv.rTensor B eS).bijective)

/-- For a local homomorphism `A →+* B` of Noetherian local rings inducing bijections on all
`mᵏ`-quotients, base change along `A →+* B` commutes with `ShortComplex.homology` in `ModuleCat`. -/
theorem shortComplexHomology_baseChange_of_quotientPow_bijective {A B : Type u}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    (hbij : ∀ k : ℕ, Function.Bijective
      (quotientPowMap (algebraMap A B) (map_maximalIdeal_le (algebraMap A B)) k))
    (S : ShortComplex (ModuleCat.{u} A)) :
    Function.Bijective (baseChangeShortComplexHomology (B := B) S) := by
  have : Module.FaithfullyFlat A B :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := A) (S := B)).mp
      (faithfullyFlat_of_quotientPow_bijective (algebraMap A B) hbij)
  exact flat_shortComplexHomology_baseChange_bijective S

/-- For a local homomorphism `A →+* B` of Noetherian local rings inducing bijections on all
`mᵏ`-quotients (such as the inclusion of an algebraic local ring into its analytic local ring),
base change along `A →+* B` commutes with cohomology of every quasi-coherent module on a compact
quasi-separated scheme `X` over `Spec A`. -/
theorem cohomologyBaseChange_bijective_of_quotientPow_bijective {A B : Type u}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (hbij : ∀ k : ℕ, Function.Bijective
      (quotientPowMap (algebraMap A B) (map_maximalIdeal_le (algebraMap A B)) k))
    {X Y : AlgebraicGeometry.Scheme.{u}}
    [X.Over (AlgebraicGeometry.Spec (.of A))]
    [Y.Over (AlgebraicGeometry.Spec (.of B))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ AlgebraicGeometry.Spec (.of B))
      (X ↘ AlgebraicGeometry.Spec (.of A))
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    Function.Bijective (TauCeti.AlgebraicGeometry.cohomologyBaseChange H M q) := by
  have : Module.FaithfullyFlat A B :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := A) (S := B)).mp
      (faithfullyFlat_of_quotientPow_bijective (algebraMap A B) hbij)
  exact TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange H M q

end FlatBaseChange

/-! ### Section 4: Descending Induction for Cohomological `δ`-Functors -/

section DescendingInduction

private lemma exact_delta_seq_four {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
    (T : PaperLib.CategoryTheory.DeltaFunctor C D) {S : ShortComplex C} (hS : S.ShortExact)
    (q : ℕ) :
    (ComposableArrows.mk₃
      ((T.obj q).map S.g) (T.δ hS q) ((T.obj (q + 1)).map S.f)).Exact := by
  refine ⟨⟨fun i hi => ?_⟩, fun i hi => ?_⟩
  · rcases i with _ | _ | i <;> [exact T.map_g_comp_δ hS q; exact T.δ_comp_map_f hS q; omega]
  · rcases i with _ | _ | i <;> [exact T.exact_map_g_δ hS q; exact T.exact_δ_map_f hS q; omega]

private lemma exact_delta_seq_five {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
    (T : PaperLib.CategoryTheory.DeltaFunctor C D) {S : ShortComplex C} (hS : S.ShortExact)
    (q : ℕ) :
    (ComposableArrows.mk₄
      ((T.obj q).map S.f) ((T.obj q).map S.g) (T.δ hS q) ((T.obj (q + 1)).map S.f)).Exact := by
  refine ⟨⟨fun i hi => ?_⟩, fun i hi => ?_⟩
  · rcases i with _ | _ | _ | i <;>
      [exact T.map_f_comp_map_g hS q; exact T.map_g_comp_δ hS q; exact T.δ_comp_map_f hS q; omega]
  · rcases i with _ | _ | _ | i <;>
      [exact T.exact_map_f_map_g hS q; exact T.exact_map_g_δ hS q; exact T.exact_δ_map_f hS q;
        omega]

/-- **Serre's descending-induction comparison theorem for `DeltaFunctor`s**:
if every object `F : C` admits a short exact resolution `0 → R → L → F → 0` with `L` in a
generating class `Gen`, both `δ`-functors `T₁, T₂ : DeltaFunctor C D` vanish above degree `N`,
and a morphism `ε : T₁ ⟶ T₂` is an isomorphism on `Gen` in all degrees, then `(ε.app q).app F`
is an isomorphism for every object `F : C` in every degree `q : ℕ`. -/
theorem cohomologyComparison_isIso_of_generators
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
    {Gen : C → Prop} (T₁ T₂ : PaperLib.CategoryTheory.DeltaFunctor C D) (ε : T₁ ⟶ T₂)
    (N : ℕ)
    (hres : ∀ F : C, ∃ (R L : C) (f : R ⟶ L) (g : L ⟶ F) (w : f ≫ g = 0),
      Gen L ∧ (ShortComplex.mk f g w).ShortExact)
    (hvan₁ : ∀ (q : ℕ) (F : C), N < q → Limits.IsZero ((T₁.obj q).obj F))
    (hvan₂ : ∀ (q : ℕ) (F : C), N < q → Limits.IsZero ((T₂.obj q).obj F))
    (hgen : ∀ (q : ℕ) (L : C), Gen L → IsIso ((ε.app q).app L)) :
    ∀ (q : ℕ) (F : C), IsIso ((ε.app q).app F) := by
  have hbase : ∀ q, N < q → ∀ F, IsIso ((ε.app q).app F) := fun q hq F =>
    ⟨0, (hvan₁ q F hq).eq_of_src _ _, (hvan₂ q F hq).eq_of_src _ _⟩
  have hstep : ∀ q, (∀ G, IsIso ((ε.app (q + 1)).app G)) →
      ∀ F, IsIso ((ε.app q).app F) := by
    intro q hnext
    have hepi : ∀ F, Epi ((ε.app q).app F) := by
      intro F
      rcases hres F with ⟨R, L, f, g, w, hL, hS⟩
      have : IsIso ((ε.app q).app L) := hgen q L hL
      have : IsIso ((ε.app (q + 1)).app R) := hnext R
      have : IsIso ((ε.app (q + 1)).app L) := hgen (q + 1) L hL
      let φ : ComposableArrows.mk₃ ((T₁.obj q).map g) (T₁.δ hS q) ((T₁.obj (q + 1)).map f) ⟶
          ComposableArrows.mk₃ ((T₂.obj q).map g) (T₂.δ hS q) ((T₂.obj (q + 1)).map f) :=
        ComposableArrows.homMk₃
          ((ε.app q).app L) ((ε.app q).app F) ((ε.app (q + 1)).app R) ((ε.app (q + 1)).app L)
          ((ε.app q).naturality g) (ε.comm_δ hS q) ((ε.app (q + 1)).naturality f)
      exact Abelian.epi_of_epi_of_epi_of_mono φ
        (exact_delta_seq_four T₁ hS q) (exact_delta_seq_four T₂ hS q)
        (by dsimp [φ]; infer_instance) (by dsimp [φ]; infer_instance) (by dsimp [φ]; infer_instance)
    intro F; rcases hres F with ⟨R, L, f, g, w, hL, hS⟩
    have : Epi ((ε.app q).app R) := hepi R; have : IsIso ((ε.app q).app L) := hgen q L hL
    have : IsIso ((ε.app (q + 1)).app R) := hnext R
    have : IsIso ((ε.app (q + 1)).app L) := hgen (q + 1) L hL
    let φ : ComposableArrows.mk₄
        ((T₁.obj q).map f) ((T₁.obj q).map g) (T₁.δ hS q) ((T₁.obj (q + 1)).map f) ⟶
        ComposableArrows.mk₄
        ((T₂.obj q).map f) ((T₂.obj q).map g) (T₂.δ hS q) ((T₂.obj (q + 1)).map f) :=
      ComposableArrows.homMk₄
        ((ε.app q).app R) ((ε.app q).app L) ((ε.app q).app F)
        ((ε.app (q + 1)).app R) ((ε.app (q + 1)).app L)
        ((ε.app q).naturality f) ((ε.app q).naturality g)
        (ε.comm_δ hS q) ((ε.app (q + 1)).naturality f)
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
      (exact_delta_seq_five T₁ hS q) (exact_delta_seq_five T₂ hS q) φ
      (by dsimp [φ]; infer_instance) (by dsimp [φ]; infer_instance)
      (by dsimp [φ]; infer_instance) (by dsimp [φ]; infer_instance)
  have hind : ∀ k q, N + 1 - k ≤ q → ∀ F, IsIso ((ε.app q).app F) := by
    intro k; induction k with
    | zero => intro q hq F; exact hbase q (by omega) F
    | succ k ih =>
      intro q hq F
      by_cases hq' : N + 1 - k ≤ q
      · exact ih q hq' F
      · exact hstep q (fun G => ih (q + 1) (by omega) G) F
  exact fun q F => hind (N + 1) q (by omega) F

/-- **Descending induction for finite generation**: over a Noetherian commutative ring `R`, if a
`δ`-functor `T : DeltaFunctor C (ModuleCat R)` vanishes above degree `N` and takes finitely
generated values on a generating class `Gen` admitting short exact resolutions, then
`(T.obj q).obj F` is a finitely generated `R`-module for all `F : C` and `q : ℕ`. -/
theorem cohomology_moduleFinite_of_generators
    {C : Type u₁} {R : Type u₂} [Category.{v₁} C] [Abelian C]
    [CommRing R] [IsNoetherianRing R] {Gen : C → Prop}
    (T : PaperLib.CategoryTheory.DeltaFunctor C (ModuleCat.{u₂} R)) (N : ℕ)
    (hres : ∀ F : C, ∃ (R' L : C) (f : R' ⟶ L) (g : L ⟶ F) (w : f ≫ g = 0),
      Gen L ∧ (ShortComplex.mk f g w).ShortExact)
    (hvan : ∀ (q : ℕ) (F : C), N < q → Limits.IsZero ((T.obj q).obj F))
    (hgen : ∀ (q : ℕ) (L : C), Gen L → Module.Finite R ((T.obj q).obj L)) :
    ∀ (q : ℕ) (F : C), Module.Finite R ((T.obj q).obj F) := by
  have hmain : ∀ (k q : ℕ) (F : C), N + 1 ≤ q + k → Module.Finite R ((T.obj q).obj F) := by
    intro k
    induction k with
    | zero =>
      intro q F hq
      have : Subsingleton ((T.obj q).obj F) := ⟨fun x y => by
        have hid : (𝟙 ((T.obj q).obj F) : _) = 0 := (hvan q F (by omega)).eq_of_src _ _
        have hx := ConcreteCategory.congr_hom hid x; have hy := ConcreteCategory.congr_hom hid y
        simp at hx hy; exact hx.trans hy.symm⟩
      infer_instance
    | succ k ih =>
      intro q F hq; rcases hres F with ⟨R', L, f, g, w, hL, hS⟩
      have : Module.Finite R ((T.obj q).obj L) := hgen q L hL
      have : Module.Finite R ((T.obj (q + 1)).obj R') := ih (q + 1) R' (by omega)
      have hker : LinearMap.ker (T.δ hS q).hom = LinearMap.range ((T.obj q).map g).hom := by
        ext x
        refine ⟨fun hx => (ShortComplex.moduleCat_exact_iff _).mp (T.exact_map_g_δ hS q) x hx, ?_⟩
        rintro ⟨y, rfl⟩
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          T.map_g_comp_δ hS q, ModuleCat.hom_zero, LinearMap.zero_apply]
      have : Module.Finite R (LinearMap.ker (T.δ hS q).hom) := by rw [hker]; infer_instance
      have : Module.Finite R (LinearMap.range (T.δ hS q).hom) :=
        Module.Finite.of_injective (LinearMap.range (T.δ hS q).hom).subtype Subtype.val_injective
      have : Module.Finite R (((T.obj q).obj F) ⧸ LinearMap.ker (T.δ hS q).hom) :=
        Module.Finite.equiv (T.δ hS q).hom.quotKerEquivRange.symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker (T.δ hS q).hom)
  exact fun q F => hmain (N + 1) q F (by omega)

end DescendingInduction

end PaperLib.AlgebraicGeometry.Cohomology
