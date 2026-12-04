/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Superalgebra.SuperCDGA

import Mathlib.Analysis.Complex.Polynomial.Basic
import PaperLib.AlgebraicGeometry.Variety.Constructible

/-!
# Augmentation Existence for Finitely Filtered Semi-Free Super-CDGAs

This module establishes the augmentation existence criterion for finitely filtered `ZMod 2`-graded
semi-free supercommutative differential graded algebras over uncountable algebraically closed
fields of characteristic `≠ 2` (in particular `ℂ`), proved unconditionally under standard Lean
axioms.

Given an ascending exhausting filtration by finite generator subsets whose stage subalgebras are
preserved by the differential, combining the finite-dimensional Nullstellensatz criterion at each
stage with affine Chevalley constructibility and the countable inverse-system compatible-thread
theorem shows that a super-augmentation exists if and only if `1 ∉ LinearMap.range d`, equivalently
if and only if the super-cohomology is nontrivial.

## Main definitions

- `Superalgebra.finsuppComapLinear`: precomposition `(ι₁' →₀ R) →ₗ[R] (ι₁ →₀ R)` along an
  injective odd-generator map.
- `Superalgebra.semiFreeRetract`: canonical `R`-algebra retraction of `semiFreeMap f₀ f₁` for
  injective generator maps `f₀, f₁`.
- `Superalgebra.restrictSemiFreeDiff`: pullback of a linear endomorphism along injective generator
  maps `f₀, f₁`.

## Main results

- `Superalgebra.semiFreeRetract_comp_semiFreeMap`, `Superalgebra.semiFreeMap_injective`,
  `Superalgebra.semiFreeMap_mem_iff`: retraction, injectivity, and grading reflection of
  `semiFreeMap` for injective generator maps.
- `Superalgebra.mem_range_semiFreeMap_of_generators`,
  `Superalgebra.mem_range_semiFreeMap_of_shift_generators`: generator criteria for `d`-stability of
  the image of `semiFreeMap` and of ascending filtration stages.
- `Superalgebra.restrictSemiFreeDiff_spec`, `Superalgebra.isSuperDGAlgebra_restrictSemiFreeDiff`:
  intertwining and inheritance of `IsSuperDGAlgebra` for restricted stage differentials.
- `Superalgebra.exists_isSuperAugmentation_iff_one_notMem_range_of_stageDiff`,
  `Superalgebra.exists_isSuperAugmentation_iff_nontrivial_superCohomology_of_stageDiff`,
  `Superalgebra.exists_isSuperAugmentation_iff_nontrivial_superCohomology_filtered`,
  `Superalgebra.tfae_semiFree_augmentation_filtered`,
  `Superalgebra.exists_isSuperAugmentation_iff_nontrivial_superCohomology_of_shift_filtered`:
  augmentation existence criteria for finitely filtered semi-free super-CDGAs over uncountable
  algebraically closed fields with `Invertible (2 : K)`.
- `Superalgebra.exists_isSuperAugmentation_iff_nontrivial_superCohomology_complex`,
  `Superalgebra.exists_isSuperAugmentation_iff_nontrivial_superCohomology_complex_of_shift`:
  specializations to `K = ℂ`.

## References

- Y. Félix, S. Halperin, J.-C. Thomas, *Rational Homotopy Theory*, Springer, 2001.
  DOI: `10.1007/978-1-4613-0105-9`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994.
  DOI: `10.1017/cbo9781139644136`.
- D. Eisenbud, *Commutative Algebra*, Springer, 1995.
  DOI: `10.1007/978-1-4612-5350-1`.
-/

public section

open scoped TensorProduct

namespace Superalgebra

/-! ### Retractions, injectivity, and stagewise differential restriction -/

section StageRestriction

variable {R : Type*} [CommRing R] {ι₀ ι₁ ι₀' ι₁' : Type*}

/-- Canonical `R`-linear precomposition map `(ι₁' →₀ R) →ₗ[R] (ι₁ →₀ R)` along injective `f₁`. -/
@[expose] noncomputable def finsuppComapLinear {f₁ : ι₁ → ι₁'} (hf₁ : Function.Injective f₁) :
    (ι₁' →₀ R) →ₗ[R] (ι₁ →₀ R) where
  toFun v := Finsupp.comapDomain f₁ v hf₁.injOn
  map_add' := Finsupp.comapDomain_add_of_injective hf₁
  map_smul' r v := Finsupp.comapDomain_smul_of_injective hf₁ r v

/-- Canonical `R`-algebra retraction of `semiFreeMap f₀ f₁` for injective `f₀, f₁`. -/
@[expose] noncomputable def semiFreeRetract {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁) :
    SemiFreeAlgebra R ι₀' ι₁' →ₐ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  Algebra.TensorProduct.map (MvPolynomial.killCompl hf₀)
    (ExteriorAlgebra.map (finsuppComapLinear (R := R) hf₁))

/-- Definitional unfolding of `semiFreeRetract` as a tensor product of polynomial and exterior
retractions. -/
theorem semiFreeRetract_def {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁) :
    semiFreeRetract (R := R) hf₀ hf₁ = Algebra.TensorProduct.map (MvPolynomial.killCompl hf₀)
      (ExteriorAlgebra.map (finsuppComapLinear (R := R) hf₁)) := rfl

/-- `semiFreeRetract hf₀ hf₁` is a left inverse to `semiFreeMap f₀ f₁`. -/
@[simp, grind =] theorem semiFreeRetract_comp_semiFreeMap {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁) :
    (semiFreeRetract (R := R) hf₀ hf₁).comp (semiFreeMap f₀ f₁) =
      AlgHom.id R (SemiFreeAlgebra R ι₀ ι₁) :=
  semiFree_algHom_ext
    (fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, semiFreeMap_evenGen, evenGen_def, evenGen_def,
        semiFreeRetract_def, Algebra.TensorProduct.map_tmul, map_one, ← MvPolynomial.rename_X f₀ i,
        MvPolynomial.killCompl_rename_app])
    (fun j ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, semiFreeMap_oddGen, oddGen_def, oddGen_def,
        semiFreeRetract_def, Algebra.TensorProduct.map_tmul, map_one, ExteriorAlgebra.map_apply_ι]
      exact congrArg _ (congrArg _ (Finsupp.comapDomain_single f₁ j (1 : R) hf₁.injOn)))

/-- Pointwise left-inverse identity for `semiFreeRetract hf₀ hf₁` composed with
`semiFreeMap f₀ f₁`. -/
@[simp, grind =] theorem semiFreeRetract_semiFreeMap {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁) (x : SemiFreeAlgebra R ι₀ ι₁) :
    semiFreeRetract (R := R) hf₀ hf₁ (semiFreeMap f₀ f₁ x) = x :=
  AlgHom.congr_fun (semiFreeRetract_comp_semiFreeMap hf₀ hf₁) x

/-- Injective generator maps `f₀, f₁` induce an injective `R`-algebra map `semiFreeMap f₀ f₁`. -/
theorem semiFreeMap_injective {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁) :
    Function.Injective (semiFreeMap (R := R) f₀ f₁) :=
  Function.LeftInverse.injective (semiFreeRetract_semiFreeMap hf₀ hf₁)

/-- For injective `f₀, f₁`, `semiFreeMap f₀ f₁` reflects and preserves `semiFreeGrading`. -/
@[simp, grind =] theorem semiFreeMap_mem_iff {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁) {k : ZMod 2}
    {x : SemiFreeAlgebra R ι₀ ι₁} :
    semiFreeMap f₀ f₁ x ∈ semiFreeGrading R ι₀' ι₁' k ↔ x ∈ semiFreeGrading R ι₀ ι₁ k := by
  refine ⟨fun h ↦ ?_, semiFreeMap_mem f₀ f₁⟩
  have hproj : semiFreeMap f₀ f₁ (proj (semiFreeGrading R ι₀ ι₁) k x) = semiFreeMap f₀ f₁ x := by
    have h0 := semiFreeMap_mem f₀ f₁ (proj_mem (semiFreeGrading R ι₀ ι₁) 0 x)
    have h1 := semiFreeMap_mem f₀ f₁ (proj_mem (semiFreeGrading R ι₀ ι₁) 1 x)
    have hdecomp : semiFreeMap f₀ f₁ x = semiFreeMap f₀ f₁ (proj (semiFreeGrading R ι₀ ι₁) 0 x) +
        semiFreeMap f₀ f₁ (proj (semiFreeGrading R ι₀ ι₁) 1 x) := by
      conv_lhs => rw [← proj_zero_add_proj_one (semiFreeGrading R ι₀ ι₁) x]
      rw [map_add]
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
      (have hp := proj_of_mem_same (semiFreeGrading R ι₀' ι₁') h
       conv_lhs at hp => rw [hdecomp, map_add])
    · rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero] at hp
      exact hp
    · rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add] at hp
      exact hp
  rw [← semiFreeMap_injective hf₀ hf₁ hproj]
  exact proj_mem (semiFreeGrading R ι₀ ι₁) k x

/-- If an odd superderivation `d` maps the images of all generators of `SemiFreeAlgebra R ι₀ ι₁`
into `AlgHom.range (semiFreeMap f₀ f₁)`, then `AlgHom.range (semiFreeMap f₀ f₁)` is `d`-stable. -/
theorem mem_range_semiFreeMap_of_generators
    {d : SemiFreeAlgebra R ι₀' ι₁' →ₗ[R] SemiFreeAlgebra R ι₀' ι₁'}
    (hd : IsSuperderivation (semiFreeGrading R ι₀' ι₁') 1 d) (f₀ : ι₀ → ι₀') (f₁ : ι₁ → ι₁')
    (heven : ∀ i : ι₀, d (evenGen (f₀ i)) ∈ AlgHom.range (semiFreeMap (R := R) f₀ f₁))
    (hodd : ∀ j : ι₁, d (oddGen (f₁ j)) ∈ AlgHom.range (semiFreeMap (R := R) f₀ f₁))
    (x : SemiFreeAlgebra R ι₀ ι₁) :
    d (semiFreeMap f₀ f₁ x) ∈ AlgHom.range (semiFreeMap (R := R) f₀ f₁) := by
  let S := AlgHom.range (semiFreeMap (R := R) f₀ f₁)
  -- Step 1: stability on the even polynomial subalgebra `p ⊗ 1`.
  have hp : ∀ p : MvPolynomial ι₀ R, d (semiFreeMap f₀ f₁ (semiFreeEvenIncl R ι₀ ι₁ p)) ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [show semiFreeMap f₀ f₁ (semiFreeEvenIncl R ι₀ ι₁ (MvPolynomial.C r)) =
          algebraMap R _ r by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes],
        hd.map_algebraMap]
      exact S.zero_mem
    | add _ _ hp hq =>
      rw [map_add, map_add, map_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, semiFreeEvenIncl_X, map_mul, semiFreeMap_evenGen,
        hd.leibniz (semiFreeMap_mem f₀ f₁ (semiFreeEvenIncl_mem_zero R ι₀ ι₁ p)),
        koszulSign_zero_right, one_smul]
      exact S.add_mem (S.mul_mem hp ⟨evenGen i, semiFreeMap_evenGen f₀ f₁ i⟩)
        (S.mul_mem ⟨semiFreeEvenIncl R ι₀ ι₁ p, rfl⟩ (heven i))
  -- Step 2: stability on linear exterior generators `1 ⊗ ι(m)`.
  have hm : ∀ m : ι₁ →₀ R,
      d (semiFreeMap f₀ f₁ ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m)) ∈ S := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => simp [S.zero_mem]
    | add _ _ hm₁ hm₂ =>
      rw [map_add, TensorProduct.tmul_add, map_add, map_add]
      exact S.add_mem hm₁ hm₂
    | single j r =>
      rw [show Finsupp.single j r = r • Finsupp.single j (1 : R) by simp,
        map_smul, TensorProduct.tmul_smul, map_smul, map_smul, ← oddGen_def, semiFreeMap_oddGen]
      exact Subalgebra.smul_mem S (hodd j) r
  -- Step 3: stability on arbitrary exterior words `1 ⊗ w`.
  have hw : ∀ w : ExteriorAlgebra R (ι₁ →₀ R),
      d (semiFreeMap f₀ f₁ ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w)) ∈ S := by
    intro w
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [show semiFreeMap f₀ f₁ ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] algebraMap R _ r) =
          algebraMap R (SemiFreeAlgebra R ι₀' ι₁') r by
        rw [semiFreeMap_tmul, map_one, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one]; rfl, hd.map_algebraMap]
      exact S.zero_mem
    | add _ _ hw₁ hw₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add]
      exact S.add_mem hw₁ hw₂
    | ι_mul w m ih =>
      have hm_odd := semiFreeMap_mem f₀ f₁
        (tmul_mem_semiFreeGrading R ι₀ ι₁ 1 (CliffordAlgebra.ι_mem_evenOdd_one _ m))
      have hmul : ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] (ExteriorAlgebra.ι R m * w) :
          SemiFreeAlgebra R ι₀ ι₁) = ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m) *
          ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hmul, map_mul, hd.leibniz hm_odd, koszulSign_one_one, Units.neg_smul, one_smul]
      exact S.add_mem (S.mul_mem (hm m) ⟨1 ⊗ₜ[R] w, rfl⟩)
        (S.neg_mem (S.mul_mem ⟨1 ⊗ₜ[R] ExteriorAlgebra.ι R m, rfl⟩ ih))
  -- Step 4: combine on pure tensors `p ⊗ w = (p ⊗ 1) * (1 ⊗ w)` via the graded Leibniz rule.
  induction x using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ =>
    rw [map_add, map_add]
    exact S.add_mem hx₁ hx₂
  | tmul p w =>
    rw [show (p ⊗ₜ[R] w : SemiFreeAlgebra R ι₀ ι₁) =
          semiFreeEvenIncl R ι₀ ι₁ p * ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) by
        rw [semiFreeEvenIncl_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
      map_mul, hd.leibniz (semiFreeMap_mem f₀ f₁ (semiFreeEvenIncl_mem_zero R ι₀ ι₁ p)),
      koszulSign_zero_right, one_smul]
    exact S.add_mem (S.mul_mem (hp p) ⟨1 ⊗ₜ[R] w, rfl⟩)
      (S.mul_mem ⟨semiFreeEvenIncl R ι₀ ι₁ p, rfl⟩ (hw w))

/-- If an odd superderivation `d` maps stage-`(n + 1)` generators of an ascending filtration into
the stage-`n` subalgebra for all `n`, then every stage-`n` subalgebra is `d`-stable. -/
theorem mem_range_semiFreeMap_of_shift_generators
    {d : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hd : IsSuperderivation (semiFreeGrading R ι₀ ι₁) 1 d)
    {S₀ : ℕ → Finset ι₀} {S₁ : ℕ → Finset ι₁} (hS₀_mono : Monotone S₀) (hS₁_mono : Monotone S₁)
    (heven : ∀ n (i : S₀ (n + 1)), d (evenGen i.1) ∈
      AlgHom.range (semiFreeMap (R := R) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁)))
    (hodd : ∀ n (j : S₁ (n + 1)), d (oddGen j.1) ∈
      AlgHom.range (semiFreeMap (R := R) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁)))
    (n : ℕ) (x : SemiFreeAlgebra R (S₀ n) (S₁ n)) :
    d (semiFreeMap Subtype.val Subtype.val x) ∈
      AlgHom.range (semiFreeMap (R := R) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁)) :=
  mem_range_semiFreeMap_of_generators hd Subtype.val Subtype.val
    (fun i ↦ heven n ⟨i.1, hS₀_mono (Nat.le_succ n) i.2⟩)
    (fun j ↦ hodd n ⟨j.1, hS₁_mono (Nat.le_succ n) j.2⟩) x

/-- Canonical pullback of a linear endomorphism `d` to `SemiFreeAlgebra R ι₀ ι₁` along
injective generator maps `f₀, f₁`. -/
@[expose] noncomputable def restrictSemiFreeDiff {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (d : SemiFreeAlgebra R ι₀' ι₁' →ₗ[R] SemiFreeAlgebra R ι₀' ι₁') :
    SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  (semiFreeRetract (R := R) hf₀ hf₁).toLinearMap.comp (d.comp (semiFreeMap f₀ f₁).toLinearMap)

/-- Definitional unfolding of `restrictSemiFreeDiff` via `semiFreeRetract` and `semiFreeMap`. -/
theorem restrictSemiFreeDiff_def {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (d : SemiFreeAlgebra R ι₀' ι₁' →ₗ[R] SemiFreeAlgebra R ι₀' ι₁') :
    restrictSemiFreeDiff hf₀ hf₁ d = (semiFreeRetract (R := R) hf₀ hf₁).toLinearMap.comp
      (d.comp (semiFreeMap f₀ f₁).toLinearMap) := rfl

/-- Under subalgebra stability, `semiFreeMap f₀ f₁` intertwines `restrictSemiFreeDiff` with `d`. -/
theorem restrictSemiFreeDiff_spec {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    {d : SemiFreeAlgebra R ι₀' ι₁' →ₗ[R] SemiFreeAlgebra R ι₀' ι₁'}
    (hstab : ∀ x : SemiFreeAlgebra R ι₀ ι₁,
      d (semiFreeMap f₀ f₁ x) ∈ AlgHom.range (semiFreeMap (R := R) f₀ f₁))
    (x : SemiFreeAlgebra R ι₀ ι₁) :
    semiFreeMap f₀ f₁ (restrictSemiFreeDiff hf₀ hf₁ d x) = d (semiFreeMap f₀ f₁ x) := by
  obtain ⟨y, hy⟩ := hstab x
  change semiFreeMap f₀ f₁ (semiFreeRetract (R := R) hf₀ hf₁ (d (semiFreeMap f₀ f₁ x))) = _
  change semiFreeMap f₀ f₁ y = d (semiFreeMap f₀ f₁ x) at hy
  rw [← hy, semiFreeRetract_semiFreeMap]

/-- Under subalgebra stability, `restrictSemiFreeDiff hf₀ hf₁ d` inherits `IsSuperDGAlgebra`. -/
theorem isSuperDGAlgebra_restrictSemiFreeDiff {f₀ : ι₀ → ι₀'} {f₁ : ι₁ → ι₁'}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    {d : SemiFreeAlgebra R ι₀' ι₁' →ₗ[R] SemiFreeAlgebra R ι₀' ι₁'}
    (hd : IsSuperDGAlgebra (semiFreeGrading R ι₀' ι₁') d)
    (hstab : ∀ x : SemiFreeAlgebra R ι₀ ι₁,
      d (semiFreeMap f₀ f₁ x) ∈ AlgHom.range (semiFreeMap (R := R) f₀ f₁)) :
    IsSuperDGAlgebra (semiFreeGrading R ι₀ ι₁) (restrictSemiFreeDiff hf₀ hf₁ d) := by
  have hinj := semiFreeMap_injective (R := R) hf₀ hf₁
  have hspec := restrictSemiFreeDiff_spec hf₀ hf₁ hstab
  rw [isSuperDGAlgebra_iff]
  refine ⟨isSuperderivation_iff.mpr
    ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_, fun k x hx y ↦ hinj ?_⟩,
    fun x ↦ hinj ?_⟩
  · rw [← semiFreeMap_mem_iff hf₀ hf₁, hspec]
    exact hd.isSuperderivation.map_mem (semiFreeMap_mem f₀ f₁ hx)
  · rw [hspec, map_mul, hd.isSuperderivation.leibniz (semiFreeMap_mem f₀ f₁ hx), map_add, map_mul,
      hspec]
    congr 1
    rcases Int.units_eq_one_or (koszulSign 1 k) with h | h <;> simp [h, hspec]
  · rw [hspec, hspec, hd.sq_zero, map_zero]

end StageRestriction

/-! ### Augmentation existence for finitely filtered semi-free super-CDGAs -/

section FilteredAugmentation

private lemma compat_iter_finset {K ι₀ : Type*} {S₀ : ℕ → Finset ι₀} (hS₀_mono : Monotone S₀)
    {z : ∀ n, S₀ n → K} (hcompat : ∀ n, z (n + 1) ∘
      (fun i : S₀ n ↦ (⟨i.1, hS₀_mono (Nat.le_succ n) i.2⟩ : S₀ (n + 1))) = z n)
    {m n : ℕ} (hmn : m ≤ n) {i : ι₀} (hm : i ∈ S₀ m) :
    z n ⟨i, hS₀_mono hmn hm⟩ = z m ⟨i, hm⟩ := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    rfl
  | succ n ih =>
    by_cases hEq : m = n + 1
    · subst hEq
      rfl
    · have hmn' : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hmn hEq)
      exact (congrFun (hcompat n) ⟨i, hS₀_mono hmn' hm⟩).trans (ih hmn')

/-- **Filtered Augmentation Criterion (stage-differential, unit form)**: over an uncountable
algebraically closed field `K` with `Invertible (2 : K)`, a semi-free super-CDGA filtered by
ascending exhausting finite subsets `S₀, S₁` with intertwined stagewise super-DG differentials
`dₙ` admits a super-augmentation if and only if `1 ∉ LinearMap.range d`. -/
theorem exists_isSuperAugmentation_iff_one_notMem_range_of_stageDiff
    {K ι₀ ι₁ : Type*} [Field K] [IsAlgClosed K] [Uncountable K] [Invertible (2 : K)]
    {d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading K ι₀ ι₁) d)
    {S₀ : ℕ → Finset ι₀} (hS₀_mono : Monotone S₀) (hS₀_cover : ∀ i : ι₀, ∃ n, i ∈ S₀ n)
    {S₁ : ℕ → Finset ι₁} (hS₁_mono : Monotone S₁) (hS₁_cover : ∀ j : ι₁, ∃ n, j ∈ S₁ n)
    (dₙ : ∀ n, SemiFreeAlgebra K (S₀ n) (S₁ n) →ₗ[K] SemiFreeAlgebra K (S₀ n) (S₁ n))
    (hdₙ : ∀ n, IsSuperDGAlgebra (semiFreeGrading K (S₀ n) (S₁ n)) (dₙ n))
    (hintertwine : ∀ n (x : SemiFreeAlgebra K (S₀ n) (S₁ n)),
      semiFreeMap Subtype.val Subtype.val (dₙ n x) = d (semiFreeMap Subtype.val Subtype.val x)) :
    (∃ ε : SemiFreeAlgebra K ι₀ ι₁ →ₐ[K] K, IsSuperAugmentation (semiFreeGrading K ι₀ ι₁) d ε) ↔
      (1 : SemiFreeAlgebra K ι₀ ι₁) ∉ LinearMap.range d := by
  refine ⟨fun ⟨_, hε⟩ ↦ one_notMem_range_of_isSuperAugmentation hε, fun h1_notMem ↦ ?_⟩
  let f₀ : ∀ n, S₀ n → S₀ (n + 1) := fun n i ↦ ⟨i.1, hS₀_mono (Nat.le_succ n) i.2⟩
  let f₁ : ∀ n, S₁ n → S₁ (n + 1) := fun n j ↦ ⟨j.1, hS₁_mono (Nat.le_succ n) j.2⟩
  let Z : ∀ n, Set (S₀ n → K) := fun n ↦ augmentationLocus (dₙ n)
  -- Step 1: every finite-stage augmentation locus `Z n` is nonempty and Zariski-constructible.
  have hne : ∀ n, (Z n).Nonempty := fun n ↦ Set.nonempty_iff_ne_empty.mpr fun hempty ↦ by
    obtain ⟨y, hy⟩ := ((tfae_semiFree_augmentation_finite (hdₙ n)).out 2 4).mp hempty
    exact h1_notMem ⟨semiFreeMap Subtype.val Subtype.val y, by rw [← hintertwine n y, hy, map_one]⟩
  have hcons : ∀ n, @Topology.IsConstructible (S₀ n → K)
      (AlgebraicGeometry.affineZariskiTopology K (S₀ n)) (Z n) := fun n ↦
    AlgebraicGeometry.isConstructible_affineZariski_of_isClosed
      (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _)
  -- Step 2: coordinate restriction maps `Z (n + 1)` into `Z n`.
  have hcompat : ∀ n, (fun a : S₀ (n + 1) → K ↦ a ∘ f₀ n) '' Z (n + 1) ⊆ Z n := by
    rintro n _ ⟨a, ha, rfl⟩
    rw [mem_augmentationLocus_iff_isSuperAugmentation (hdₙ n)]
    have ha' := (mem_augmentationLocus_iff_isSuperAugmentation (hdₙ (n + 1))).mp ha
    have hinter_step : ∀ x : SemiFreeAlgebra K (S₀ n) (S₁ n),
        semiFreeMap (f₀ n) (f₁ n) (dₙ n x) = dₙ (n + 1) (semiFreeMap (f₀ n) (f₁ n) x) := by
      intro x
      apply semiFreeMap_injective (R := K) (Subtype.val_injective : Function.Injective
        (Subtype.val : S₀ (n + 1) → ι₀)) (Subtype.val_injective : Function.Injective
        (Subtype.val : S₁ (n + 1) → ι₁))
      have hcomp := AlgHom.congr_fun (semiFreeMap_comp (R := K)
        (Subtype.val : S₀ (n + 1) → ι₀) (Subtype.val : S₁ (n + 1) → ι₁) (f₀ n) (f₁ n))
      have hcomp_apply : ∀ y : SemiFreeAlgebra K (S₀ n) (S₁ n),
          semiFreeMap (Subtype.val : S₀ (n + 1) → ι₀) (Subtype.val : S₁ (n + 1) → ι₁)
            (semiFreeMap (f₀ n) (f₁ n) y) =
            semiFreeMap (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁) y := fun y ↦
        (AlgHom.comp_apply _ _ _).symm.trans (hcomp y)
      rw [hcomp_apply, hintertwine (n + 1), hcomp_apply]
      exact hintertwine n x
    refine ⟨fun _ ↦ semiFreeEval_eq_zero_of_mem_one _, fun x ↦ ?_⟩
    have heval := AlgHom.congr_fun (semiFreeEval_comp_semiFreeMap (f₀ n) (f₁ n) a) (dₙ n x)
    rw [AlgHom.comp_apply, hinter_step x] at heval
    rw [← heval]
    exact ha'.2 _
  -- Step 3: extract a compatible thread across all finite stages and glue to a global point `a`.
  obtain ⟨z, hz_mem, hz_compat⟩ :=
    AlgebraicGeometry.exists_compatible_seq_of_isConstructible_affineZariski K hne hcons hcompat
  let a : ι₀ → K := fun i ↦ z (hS₀_cover i).choose ⟨i, (hS₀_cover i).choose_spec⟩
  have ha_eq : ∀ n (i : S₀ n), a i.1 = z n i := fun n ⟨i, hi⟩ ↦ by
    dsimp only [a]
    rcases le_total (hS₀_cover i).choose n with hmn | hnm
    · exact (compat_iter_finset hS₀_mono hz_compat hmn (hS₀_cover i).choose_spec).symm
    · exact compat_iter_finset hS₀_mono hz_compat hnm hi
  -- Step 4: verify that `semiFreeEval a` vanishes on the global augmentation ideal.
  refine ⟨semiFreeEval a, (isSuperAugmentation_semiFreeEval_iff hd a).mpr fun p hp ↦ ?_⟩
  rw [augmentationIdeal_def] at hp
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hp
  rintro _ ⟨j, rfl⟩
  dsimp only
  obtain ⟨n, hj⟩ := hS₁_cover j
  have hodd_eq : (oddGen j : SemiFreeAlgebra K ι₀ ι₁) =
      semiFreeMap (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁) (oddGen ⟨j, hj⟩) :=
    (semiFreeMap_oddGen Subtype.val Subtype.val ⟨j, hj⟩).symm
  have hbody := AlgHom.congr_fun (semiFreeBodyProj_comp_semiFreeMap (R := K)
    (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁)) (dₙ n (oddGen ⟨j, hj⟩))
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hintertwine n, ← hodd_eq] at hbody
  rw [hbody, MvPolynomial.aeval_rename,
    show a ∘ (Subtype.val : S₀ n → ι₀) = z n from funext (ha_eq n)]
  exact hz_mem n _ (semiFreeBodyProj_map_oddGen_mem_augmentationIdeal (dₙ n) ⟨j, hj⟩)

/-- **Filtered Augmentation Criterion (stage-differential, cohomology form)**: over an uncountable
algebraically closed field `K` with `Invertible (2 : K)`, a semi-free super-CDGA filtered by
ascending exhausting finite subsets `S₀, S₁` with intertwined stagewise super-DG differentials
`dₙ` admits a super-augmentation if and only if its super-cohomology is nontrivial. -/
theorem exists_isSuperAugmentation_iff_nontrivial_superCohomology_of_stageDiff
    {K ι₀ ι₁ : Type*} [Field K] [IsAlgClosed K] [Uncountable K] [Invertible (2 : K)]
    {d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading K ι₀ ι₁) d)
    {S₀ : ℕ → Finset ι₀} (hS₀_mono : Monotone S₀) (hS₀_cover : ∀ i : ι₀, ∃ n, i ∈ S₀ n)
    {S₁ : ℕ → Finset ι₁} (hS₁_mono : Monotone S₁) (hS₁_cover : ∀ j : ι₁, ∃ n, j ∈ S₁ n)
    (dₙ : ∀ n, SemiFreeAlgebra K (S₀ n) (S₁ n) →ₗ[K] SemiFreeAlgebra K (S₀ n) (S₁ n))
    (hdₙ : ∀ n, IsSuperDGAlgebra (semiFreeGrading K (S₀ n) (S₁ n)) (dₙ n))
    (hintertwine : ∀ n (x : SemiFreeAlgebra K (S₀ n) (S₁ n)),
      semiFreeMap Subtype.val Subtype.val (dₙ n x) = d (semiFreeMap Subtype.val Subtype.val x)) :
    (∃ ε : SemiFreeAlgebra K ι₀ ι₁ →ₐ[K] K, IsSuperAugmentation (semiFreeGrading K ι₀ ι₁) d ε) ↔
      Nontrivial (SuperCohomology (semiFreeGrading K ι₀ ι₁) d) := by
  rw [exists_isSuperAugmentation_iff_one_notMem_range_of_stageDiff hd hS₀_mono hS₀_cover
    hS₁_mono hS₁_cover dₙ hdₙ hintertwine, ← not_subsingleton_iff_nontrivial,
    subsingleton_superCohomology_iff_one_mem_range hd]

/-- **Filtered Augmentation Existence Theorem (stagewise stability form)**: over an uncountable
algebraically closed field `K` with `Invertible (2 : K)`, a semi-free super-CDGA equipped with
an ascending exhausting finite filtration `(S₀, S₁)` whose stage subalgebras are `d`-stable
admits a super-augmentation if and only if its super-cohomology is nontrivial. -/
theorem exists_isSuperAugmentation_iff_nontrivial_superCohomology_filtered
    {K ι₀ ι₁ : Type*} [Field K] [IsAlgClosed K] [Uncountable K] [Invertible (2 : K)]
    {d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading K ι₀ ι₁) d)
    {S₀ : ℕ → Finset ι₀} (hS₀_mono : Monotone S₀) (hS₀_cover : ∀ i : ι₀, ∃ n, i ∈ S₀ n)
    {S₁ : ℕ → Finset ι₁} (hS₁_mono : Monotone S₁) (hS₁_cover : ∀ j : ι₁, ∃ n, j ∈ S₁ n)
    (hstab : ∀ n (x : SemiFreeAlgebra K (S₀ n) (S₁ n)), d (semiFreeMap Subtype.val Subtype.val x) ∈
      AlgHom.range (semiFreeMap (R := K) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁))) :
    (∃ ε : SemiFreeAlgebra K ι₀ ι₁ →ₐ[K] K, IsSuperAugmentation (semiFreeGrading K ι₀ ι₁) d ε) ↔
      Nontrivial (SuperCohomology (semiFreeGrading K ι₀ ι₁) d) :=
  exists_isSuperAugmentation_iff_nontrivial_superCohomology_of_stageDiff hd hS₀_mono hS₀_cover
    hS₁_mono hS₁_cover
    (fun n ↦ restrictSemiFreeDiff (Subtype.val_injective : Function.Injective
      (Subtype.val : S₀ n → ι₀)) (Subtype.val_injective : Function.Injective
      (Subtype.val : S₁ n → ι₁)) d)
    (fun n ↦ isSuperDGAlgebra_restrictSemiFreeDiff Subtype.val_injective Subtype.val_injective hd
      (hstab n))
    (fun n ↦ restrictSemiFreeDiff_spec Subtype.val_injective Subtype.val_injective (hstab n))

/-- **Filtered Semi-Free Augmentation Equivalence**: over an uncountable algebraically closed
field `K` with `Invertible (2 : K)`, for a semi-free super-CDGA equipped with an ascending
exhausting finite filtration `(S₀, S₁)` whose stage subalgebras are `d`-stable, the following
three conditions are equivalent:
(1) a super-augmentation `ε : SemiFreeAlgebra K ι₀ ι₁ →ₐ[K] K` exists,
(2) `(1 : SemiFreeAlgebra K ι₀ ι₁) ∉ LinearMap.range d`,
(3) `Nontrivial (SuperCohomology (semiFreeGrading K ι₀ ι₁) d)`. -/
theorem tfae_semiFree_augmentation_filtered
    {K ι₀ ι₁ : Type*} [Field K] [IsAlgClosed K] [Uncountable K] [Invertible (2 : K)]
    {d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading K ι₀ ι₁) d)
    {S₀ : ℕ → Finset ι₀} (hS₀_mono : Monotone S₀) (hS₀_cover : ∀ i : ι₀, ∃ n, i ∈ S₀ n)
    {S₁ : ℕ → Finset ι₁} (hS₁_mono : Monotone S₁) (hS₁_cover : ∀ j : ι₁, ∃ n, j ∈ S₁ n)
    (hstab : ∀ n (x : SemiFreeAlgebra K (S₀ n) (S₁ n)), d (semiFreeMap Subtype.val Subtype.val x) ∈
      AlgHom.range (semiFreeMap (R := K) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁))) :
    List.TFAE
      [ ∃ ε : SemiFreeAlgebra K ι₀ ι₁ →ₐ[K] K,
          IsSuperAugmentation (semiFreeGrading K ι₀ ι₁) d ε,
        (1 : SemiFreeAlgebra K ι₀ ι₁) ∉ LinearMap.range d,
        Nontrivial (SuperCohomology (semiFreeGrading K ι₀ ι₁) d) ] := by
  tfae_have 1 ↔ 3 :=
    exists_isSuperAugmentation_iff_nontrivial_superCohomology_filtered hd hS₀_mono hS₀_cover
      hS₁_mono hS₁_cover hstab
  tfae_have 2 ↔ 3 := by
    rw [← not_subsingleton_iff_nontrivial, subsingleton_superCohomology_iff_one_mem_range hd]
  tfae_finish

/-- **Filtered Augmentation Existence Theorem (strict generator-shift form)**: over an
uncountable algebraically closed field `K` with `Invertible (2 : K)`, if an ascending exhausting
finite filtration `(S₀, S₁)` sends every stage-`(n + 1)` generator into the stage-`n` subalgebra,
then a super-augmentation exists if and only if the super-cohomology is nontrivial. -/
theorem exists_isSuperAugmentation_iff_nontrivial_superCohomology_of_shift_filtered
    {K ι₀ ι₁ : Type*} [Field K] [IsAlgClosed K] [Uncountable K] [Invertible (2 : K)]
    {d : SemiFreeAlgebra K ι₀ ι₁ →ₗ[K] SemiFreeAlgebra K ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading K ι₀ ι₁) d)
    {S₀ : ℕ → Finset ι₀} (hS₀_mono : Monotone S₀) (hS₀_cover : ∀ i : ι₀, ∃ n, i ∈ S₀ n)
    {S₁ : ℕ → Finset ι₁} (hS₁_mono : Monotone S₁) (hS₁_cover : ∀ j : ι₁, ∃ n, j ∈ S₁ n)
    (heven : ∀ n (i : S₀ (n + 1)), d (evenGen i.1) ∈
      AlgHom.range (semiFreeMap (R := K) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁)))
    (hodd : ∀ n (j : S₁ (n + 1)), d (oddGen j.1) ∈
      AlgHom.range (semiFreeMap (R := K) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁))) :
    (∃ ε : SemiFreeAlgebra K ι₀ ι₁ →ₐ[K] K, IsSuperAugmentation (semiFreeGrading K ι₀ ι₁) d ε) ↔
      Nontrivial (SuperCohomology (semiFreeGrading K ι₀ ι₁) d) :=
  exists_isSuperAugmentation_iff_nontrivial_superCohomology_filtered hd hS₀_mono hS₀_cover
    hS₁_mono hS₁_cover
    (mem_range_semiFreeMap_of_shift_generators hd.isSuperderivation hS₀_mono hS₁_mono heven hodd)

/-- **Complex Filtered Augmentation Existence Theorem (stagewise stability form)**: specialization
of `exists_isSuperAugmentation_iff_nontrivial_superCohomology_filtered` to `K = ℂ`. -/
theorem exists_isSuperAugmentation_iff_nontrivial_superCohomology_complex
    {ι₀ ι₁ : Type*} {d : SemiFreeAlgebra ℂ ι₀ ι₁ →ₗ[ℂ] SemiFreeAlgebra ℂ ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading ℂ ι₀ ι₁) d)
    {S₀ : ℕ → Finset ι₀} (hS₀_mono : Monotone S₀) (hS₀_cover : ∀ i : ι₀, ∃ n, i ∈ S₀ n)
    {S₁ : ℕ → Finset ι₁} (hS₁_mono : Monotone S₁) (hS₁_cover : ∀ j : ι₁, ∃ n, j ∈ S₁ n)
    (hstab : ∀ n (x : SemiFreeAlgebra ℂ (S₀ n) (S₁ n)), d (semiFreeMap Subtype.val Subtype.val x) ∈
      AlgHom.range (semiFreeMap (R := ℂ) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁))) :
    (∃ ε : SemiFreeAlgebra ℂ ι₀ ι₁ →ₐ[ℂ] ℂ, IsSuperAugmentation (semiFreeGrading ℂ ι₀ ι₁) d ε) ↔
      Nontrivial (SuperCohomology (semiFreeGrading ℂ ι₀ ι₁) d) := by
  have : Uncountable ℂ := not_countable_iff.1 fun _ ↦
    not_countable (Function.Injective.countable Complex.ofReal_injective)
  have : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  exact exists_isSuperAugmentation_iff_nontrivial_superCohomology_filtered hd hS₀_mono hS₀_cover
    hS₁_mono hS₁_cover hstab

/-- **Complex Filtered Augmentation Existence Theorem (strict generator-shift form)**:
specialization of `exists_isSuperAugmentation_iff_nontrivial_superCohomology_of_shift_filtered`
to `K = ℂ`. -/
theorem exists_isSuperAugmentation_iff_nontrivial_superCohomology_complex_of_shift
    {ι₀ ι₁ : Type*} {d : SemiFreeAlgebra ℂ ι₀ ι₁ →ₗ[ℂ] SemiFreeAlgebra ℂ ι₀ ι₁}
    (hd : IsSuperDGAlgebra (semiFreeGrading ℂ ι₀ ι₁) d)
    {S₀ : ℕ → Finset ι₀} (hS₀_mono : Monotone S₀) (hS₀_cover : ∀ i : ι₀, ∃ n, i ∈ S₀ n)
    {S₁ : ℕ → Finset ι₁} (hS₁_mono : Monotone S₁) (hS₁_cover : ∀ j : ι₁, ∃ n, j ∈ S₁ n)
    (heven : ∀ n (i : S₀ (n + 1)), d (evenGen i.1) ∈
      AlgHom.range (semiFreeMap (R := ℂ) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁)))
    (hodd : ∀ n (j : S₁ (n + 1)), d (oddGen j.1) ∈
      AlgHom.range (semiFreeMap (R := ℂ) (Subtype.val : S₀ n → ι₀) (Subtype.val : S₁ n → ι₁))) :
    (∃ ε : SemiFreeAlgebra ℂ ι₀ ι₁ →ₐ[ℂ] ℂ, IsSuperAugmentation (semiFreeGrading ℂ ι₀ ι₁) d ε) ↔
      Nontrivial (SuperCohomology (semiFreeGrading ℂ ι₀ ι₁) d) :=
  exists_isSuperAugmentation_iff_nontrivial_superCohomology_complex hd hS₀_mono hS₀_cover
    hS₁_mono hS₁_cover
    (mem_range_semiFreeMap_of_shift_generators hd.isSuperderivation hS₀_mono hS₁_mono heven hodd)

end FilteredAugmentation

/-! ### Infinite-dimensional witnesses over `ℂ` -/

section Witnesses

private noncomputable def mulContractNat (c : MvPolynomial ℕ ℂ) :
    SemiFreeAlgebra ℂ ℕ ℕ →ₗ[ℂ] SemiFreeAlgebra ℂ ℕ ℕ :=
  TensorProduct.map (LinearMap.mulLeft ℂ c)
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ℕ →₀ ℂ)))
      (Finsupp.lapply (R := ℂ) (M := ℂ) 1))

private theorem isSuperDGAlgebra_mulContractNat (c : MvPolynomial ℕ ℂ) :
    IsSuperDGAlgebra (semiFreeGrading ℂ ℕ ℕ) (mulContractNat c) := by
  rw [isSuperDGAlgebra_iff]
  refine ⟨isSuperderivation_iff.mpr
    ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_, fun k x hx y ↦ ?_⟩, fun x ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
    clear hx
    induction t using TensorProduct.inductionOn with
    | tmul _ w =>
      rw [Submodule.coe_toBaseChange_tmul]
      exact tmul_mem_semiFreeGrading ℂ ℕ ℕ _
        ((isSuperderivation_contractLeft (Finsupp.lapply (R := ℂ) (M := ℂ) 1)).map_mem w.2)
    | add _ _ hu hv =>
      rw [map_add, Submodule.coe_add, map_add]
      exact add_mem hu hv
  · obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
    clear hx
    induction t using TensorProduct.inductionOn with
    | add _ _ hu₁ hu₂ =>
      rw [map_add, Submodule.coe_add, add_mul, map_add, hu₁, hu₂, map_add, add_mul, add_mul,
        smul_add]
      abel
    | tmul p₁ w₁ =>
      rw [Submodule.coe_toBaseChange_tmul]
      induction y using TensorProduct.inductionOn with
      | add _ _ hv₁ hv₂ =>
        rw [mul_add, map_add, hv₁, hv₂, map_add, mul_add, mul_add, smul_add]
        abel
      | tmul p₂ w₂ =>
        simp only [mulContractNat, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mulLeft_apply]
        rw [(isSuperderivation_contractLeft (Finsupp.lapply (R := ℂ) (M := ℂ) 1)).leibniz w₁.2 w₂,
          TensorProduct.tmul_add, show c * (p₁ * p₂) = (c * p₁) * p₂ by ring]
        congr 1
        rw [show (c * p₁) * p₂ = p₁ * (c * p₂) by ring]
        rcases Int.units_eq_one_or (koszulSign 1 k) with h | h <;> simp [h, TensorProduct.tmul_neg]
  · induction x using TensorProduct.inductionOn with
    | add _ _ hu hv =>
      rw [map_add, map_add, hu, hv, add_zero]
    | tmul _ _ =>
      simp only [mulContractNat, TensorProduct.map_tmul,
        CliffordAlgebra.contractLeft_contractLeft, TensorProduct.tmul_zero]

private theorem mulContractNat_evenGen (c : MvPolynomial ℕ ℂ) (k : ℕ) :
    mulContractNat c (evenGen k) = 0 := by
  simp only [mulContractNat, evenGen_def, TensorProduct.map_tmul]
  rw [(isSuperderivation_contractLeft (Finsupp.lapply (R := ℂ) (M := ℂ) 1)).map_one,
    TensorProduct.tmul_zero]

private theorem mulContractNat_oddGen_one (c : MvPolynomial ℕ ℂ) :
    mulContractNat c (oddGen 1) = semiFreeEvenIncl ℂ ℕ ℕ c := by
  simp only [mulContractNat, oddGen_def, TensorProduct.map_tmul, LinearMap.mulLeft_apply, mul_one,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (ℕ →₀ ℂ)), Finsupp.lapply_apply,
    Finsupp.single_eq_same, map_one, semiFreeEvenIncl_apply]

private theorem mulContractNat_oddGen_of_ne (c : MvPolynomial ℕ ℂ) {j : ℕ} (hj1 : j ≠ 1) :
    mulContractNat c (oddGen j) = 0 := by
  simp only [mulContractNat, oddGen_def, TensorProduct.map_tmul,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (ℕ →₀ ℂ)), Finsupp.lapply_apply,
    Finsupp.single_eq_of_ne (Ne.symm hj1), map_zero, TensorProduct.tmul_zero]

/-- Positive infinite-dimensional witness on `ι₀ = ℕ, ι₁ = ℕ` over `ℂ` (`d (oddGen 1) =
evenGen 0 - 1`) satisfying the strict generator-shift filtration condition, with nontrivial
super-cohomology and a super-augmentation. -/
theorem exists_infinite_filtered_semiFree_complex_augmentation_witness :
    ∃ d : SemiFreeAlgebra ℂ ℕ ℕ →ₗ[ℂ] SemiFreeAlgebra ℂ ℕ ℕ,
      d ≠ 0 ∧ IsSuperDGAlgebra (semiFreeGrading ℂ ℕ ℕ) d ∧
      (∀ n (i : Finset.range (n + 2)), d (evenGen i.1) ∈ AlgHom.range (semiFreeMap (R := ℂ)
        (Subtype.val : Finset.range (n + 1) → ℕ) (Subtype.val : Finset.range (n + 1) → ℕ))) ∧
      (∀ n (j : Finset.range (n + 2)), d (oddGen j.1) ∈ AlgHom.range (semiFreeMap (R := ℂ)
        (Subtype.val : Finset.range (n + 1) → ℕ) (Subtype.val : Finset.range (n + 1) → ℕ))) ∧
      (∃ ε : SemiFreeAlgebra ℂ ℕ ℕ →ₐ[ℂ] ℂ, IsSuperAugmentation (semiFreeGrading ℂ ℕ ℕ) d ε) ∧
      Nontrivial (SuperCohomology (semiFreeGrading ℂ ℕ ℕ) d) := by
  let d := mulContractNat (MvPolynomial.X 0 - 1)
  have hd := isSuperDGAlgebra_mulContractNat (MvPolynomial.X 0 - 1)
  have hd1 : d (oddGen 1) = evenGen 0 - 1 := by
    rw [mulContractNat_oddGen_one, map_sub, semiFreeEvenIncl_X, map_one]
  have haug : IsSuperAugmentation (semiFreeGrading ℂ ℕ ℕ) d (semiFreeEval fun _ ↦ 1) :=
    (isSuperAugmentation_semiFreeEval_iff hd _).mpr fun p hp ↦ Submodule.span_induction
      (fun _ ⟨j, hj⟩ ↦ by
        subst hj
        dsimp only
        by_cases hj1 : j = 1
        · subst hj1
          rw [hd1, map_sub, semiFreeBodyProj_evenGen, map_one]
          simp
        · rw [mulContractNat_oddGen_of_ne _ hj1]
          simp)
      (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hp
  refine ⟨d, fun h0 ↦ ?_, hd,
    fun _ _ ↦ by rw [mulContractNat_evenGen]; exact Subalgebra.zero_mem _,
    fun n j ↦ if hj1 : j.1 = 1 then by
      rw [hj1, hd1]
      exact ⟨evenGen ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩ - 1, by simp⟩
    else by
      rw [mulContractNat_oddGen_of_ne _ hj1]
      exact Subalgebra.zero_mem _,
    ⟨_, haug⟩, nontrivial_superCohomology_of_isSuperAugmentation hd ⟨_, haug⟩⟩
  have h := congrArg (semiFreeEval (fun _ : ℕ ↦ (0 : ℂ))) (LinearMap.congr_fun h0 (oddGen 1))
  rw [hd1, LinearMap.zero_apply] at h
  simp at h

/-- Negative infinite-dimensional witness on `ι₀ = ℕ, ι₁ = ℕ` over `ℂ` (`d (oddGen 1) = 1`)
satisfying the strict generator-shift filtration condition, with subsingleton super-cohomology
and no super-augmentation. -/
theorem exists_infinite_filtered_semiFree_complex_acyclic_witness :
    ∃ d : SemiFreeAlgebra ℂ ℕ ℕ →ₗ[ℂ] SemiFreeAlgebra ℂ ℕ ℕ,
      IsSuperDGAlgebra (semiFreeGrading ℂ ℕ ℕ) d ∧
      (∀ n (i : Finset.range (n + 2)), d (evenGen i.1) ∈ AlgHom.range (semiFreeMap (R := ℂ)
        (Subtype.val : Finset.range (n + 1) → ℕ) (Subtype.val : Finset.range (n + 1) → ℕ))) ∧
      (∀ n (j : Finset.range (n + 2)), d (oddGen j.1) ∈ AlgHom.range (semiFreeMap (R := ℂ)
        (Subtype.val : Finset.range (n + 1) → ℕ) (Subtype.val : Finset.range (n + 1) → ℕ))) ∧
      (¬ ∃ ε : SemiFreeAlgebra ℂ ℕ ℕ →ₐ[ℂ] ℂ, IsSuperAugmentation (semiFreeGrading ℂ ℕ ℕ) d ε) ∧
      Subsingleton (SuperCohomology (semiFreeGrading ℂ ℕ ℕ) d) := by
  let d := mulContractNat 1
  have hd := isSuperDGAlgebra_mulContractNat 1
  have hd1 : d (oddGen 1) = 1 := by
    rw [mulContractNat_oddGen_one, map_one]
  have hsub := (subsingleton_superCohomology_iff_one_mem_range hd).mpr ⟨oddGen 1, hd1⟩
  refine ⟨d, hd,
    fun _ _ ↦ by rw [mulContractNat_evenGen]; exact Subalgebra.zero_mem _,
    fun _ j ↦ if hj1 : j.1 = 1 then by
      rw [hj1, hd1]
      exact Subalgebra.one_mem _
    else by
      rw [mulContractNat_oddGen_of_ne _ hj1]
      exact Subalgebra.zero_mem _,
    fun haug ↦ ?_, hsub⟩
  have : Nontrivial (SuperCohomology (semiFreeGrading ℂ ℕ ℕ) d) :=
    nontrivial_superCohomology_of_isSuperAugmentation hd haug
  exact false_of_nontrivial_of_subsingleton (SuperCohomology (semiFreeGrading ℂ ℕ ℕ) d)

end Witnesses

end Superalgebra
