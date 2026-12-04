/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.AlgebraicGeometry.Cohomology.SerreGAGAFdn.CohomologyComparison

import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Homogeneous Polynomials, Twisting-Sheaf Direct Sums, and Generator Reductions

This module develops three foundational algebraic and categorical components toward Serre's
GAGA comparison theorems, proved under standard Lean axioms (`propext`, `Classical.choice`,
and `Quot.sound`):

1. **Integer-graded homogeneous polynomials and `H⁰(ℙⁿ_ℂ, 𝒪(d))`**: Extending Mathlib's
   `MvPolynomial.homogeneousSubmodule` to arbitrary integer degrees (`homogPolySubmodule`,
   trivial for `d < 0`), identifying degree-`d` homogeneous polynomials in `n + 1` variables
   over `ℂ` with `twistingCohomology ℂ n d 0` (`homogPolyEquivTwistingH0`) for `n > 0`, and
   proving finite-dimensionality for all `n : ℕ` (`homogPoly_finiteDimensional`).
2. **Twisting-sheaf direct sums and biproduct comparison**: Vanishing above degree `n`
   (`twistingSum_cohomology_subsingleton_of_gt`), finite generation
   (`twistingSum_cohomology_finite`), and biproduct comparison for `DeltaFunctor` morphisms
   (`twistingSum_cohomologyComparison_isIso`).
3. **Abstract generator-presentation reductions**: Categorical criteria showing that a
   cokernel-preserving functor with generator presentations is fully faithful
   (`gaga_hom_bijective_of_generators`, `gagaFullyFaithfulOfGenerators`), essentially surjective
   (`gaga_essSurj_of_generators`), and an equivalence (`gaga_isEquivalence_of_generators`,
   `gagaEquivalenceOfGenerators`).

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. (2) **61** (1955), 197–278.
  DOI: `10.2307/1969915`.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier **6** (1956),
  1–42. DOI: `10.5802/aif.59`.
-/

public section

namespace PaperLib.AlgebraicGeometry.Cohomology.SerreGAGAFdn.GAGACapstone

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open PaperLib.AlgebraicGeometry.Cohomology

universe u

section ProjectiveSpaceHomogeneousPolynomials

/-- The `R`-submodule of homogeneous polynomials of integer degree `d` in variables `σ`
over a commutative semiring `R`. For `d < 0`, this submodule is `⊥` (`0`). -/
@[expose]
noncomputable def homogPolySubmodule (σ R : Type*) [CommSemiring R] :
    ℤ → Submodule R (MvPolynomial σ R)
  | Int.ofNat k => MvPolynomial.homogeneousSubmodule σ R k
  | Int.negSucc _ => ⊥

/-- On nonnegative integers, `homogPolySubmodule` agrees with
`MvPolynomial.homogeneousSubmodule`. -/
@[simp]
lemma homogPolySubmodule_natCast (σ R : Type*) [CommSemiring R] (k : ℕ) :
    homogPolySubmodule σ R (k : ℤ) = MvPolynomial.homogeneousSubmodule σ R k :=
  rfl

/-- On negative integers `Int.negSucc k`, `homogPolySubmodule` is `⊥`. -/
@[simp]
lemma homogPolySubmodule_negSucc (σ R : Type*) [CommSemiring R] (k : ℕ) :
    homogPolySubmodule σ R (Int.negSucc k) = ⊥ :=
  rfl

/-- For any strictly negative degree `d < 0`, `homogPolySubmodule` is `⊥`. -/
@[simp]
lemma homogPolySubmodule_of_neg (σ R : Type*) [CommSemiring R] {d : ℤ} (hd : d < 0) :
    homogPolySubmodule σ R d = ⊥ := by
  cases d with
  | ofNat k =>
    exfalso
    exact absurd hd (not_lt.mpr (Int.natCast_nonneg k))
  | negSucc k => rfl

/-- Membership in `homogPolySubmodule σ R (k : ℤ)` is equivalent to `IsHomogeneous k`. -/
lemma mem_homogPolySubmodule_natCast {σ R : Type*} [CommSemiring R] {k : ℕ}
    {p : MvPolynomial σ R} :
    p ∈ homogPolySubmodule σ R (k : ℤ) ↔ p.IsHomogeneous k :=
  MvPolynomial.mem_homogeneousSubmodule k p

/-- Membership in `homogPolySubmodule σ R d` for `d < 0` holds iff `p = 0`. -/
lemma mem_homogPolySubmodule_of_neg {σ R : Type*} [CommSemiring R] {d : ℤ} (hd : d < 0)
    {p : MvPolynomial σ R} :
    p ∈ homogPolySubmodule σ R d ↔ p = 0 := by
  rw [homogPolySubmodule_of_neg σ R hd, Submodule.mem_bot]

/-- There are no nonzero homogeneous polynomials of strictly negative degree. -/
lemma homogPolySubmodule_subsingleton_of_neg (σ R : Type*) [CommSemiring R] {d : ℤ}
    (hd : d < 0) :
    Subsingleton (homogPolySubmodule σ R d) := by
  rw [homogPolySubmodule_of_neg σ R hd]
  infer_instance

/-- The product of homogeneous polynomials of integer degrees `d₁` and `d₂` is homogeneous
of degree `d₁ + d₂`. -/
lemma homogPolySubmodule_mul_mem {σ R : Type*} [CommSemiring R] {d₁ d₂ : ℤ}
    {p q : MvPolynomial σ R}
    (hp : p ∈ homogPolySubmodule σ R d₁) (hq : q ∈ homogPolySubmodule σ R d₂) :
    p * q ∈ homogPolySubmodule σ R (d₁ + d₂) := by
  cases d₁ with
  | negSucc k =>
    simp only [homogPolySubmodule_negSucc, Submodule.mem_bot] at hp
    simp [hp]
  | ofNat k₁ =>
    cases d₂ with
    | negSucc k =>
      simp only [homogPolySubmodule_negSucc, Submodule.mem_bot] at hq
      simp [hq]
    | ofNat k₂ =>
      change p ∈ homogPolySubmodule σ R (k₁ : ℤ) at hp
      change q ∈ homogPolySubmodule σ R (k₂ : ℤ) at hq
      rw [mem_homogPolySubmodule_natCast] at hp hq
      change p * q ∈ homogPolySubmodule σ R ((k₁ + k₂ : ℕ) : ℤ)
      rw [mem_homogPolySubmodule_natCast]
      exact hp.mul hq

/-- Convert a non-negative Laurent exponent of total degree `d` to a multivariate
polynomial monomial exponent `Fin (n + 1) →₀ ℕ`. -/
@[expose]
noncomputable def laurentToMonomial {n : ℕ} {d : ℤ}
    (α : { α : LaurentExp n d // ∀ i, 0 ≤ α.val i }) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α.val.val i).toNat)

/-- Coordinate evaluation of `laurentToMonomial`. -/
@[simp]
lemma laurentToMonomial_apply {n : ℕ} {d : ℤ}
    (α : { α : LaurentExp n d // ∀ i, 0 ≤ α.val i }) (i : Fin (n + 1)) :
    laurentToMonomial α i = (α.val.val i).toNat :=
  rfl

/-- The monomial associated to a non-negative Laurent exponent of total degree `d` belongs
to `homogPolySubmodule (Fin (n + 1)) ℂ d`. -/
lemma laurentToMonomial_mem_homogPoly {n : ℕ} {d : ℤ}
    (α : { α : LaurentExp n d // ∀ i, 0 ≤ α.val i }) :
    MvPolynomial.monomial (laurentToMonomial α) (1 : ℂ) ∈
      homogPolySubmodule (Fin (n + 1)) ℂ d := by
  have hd : 0 ≤ d := by
    rw [← α.val.prop]
    exact Finset.sum_nonneg fun i _ => α.prop i
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd
  rw [mem_homogPolySubmodule_natCast]
  refine MvPolynomial.isHomogeneous_monomial 1 ?_
  have hsum : (∑ i : Fin (n + 1), ((laurentToMonomial α i : ℕ) : ℤ)) = (k : ℤ) := by
    calc ∑ i : Fin (n + 1), ((laurentToMonomial α i : ℕ) : ℤ)
        = ∑ i : Fin (n + 1), α.val.val i :=
          Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (α.prop i)
      _ = (k : ℤ) := α.val.prop
  have hnat : ∑ i : Fin (n + 1), laurentToMonomial α i = k :=
    Int.ofNat.inj (by simpa using hsum)
  change ∑ i ∈ (laurentToMonomial α).support, laurentToMonomial α i = k
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
  exact hnat

/-- The canonical `ℂ`-linear map from non-negative Laurent exponents of total degree `d`
to homogeneous polynomials of degree `d` in `n + 1` variables. -/
@[expose]
noncomputable def laurentToHomogPoly (n : ℕ) (d : ℤ) :
    ({ α : LaurentExp n d // ∀ i, 0 ≤ α.val i } →₀ ℂ) →ₗ[ℂ]
      homogPolySubmodule (Fin (n + 1)) ℂ d :=
  Finsupp.linearCombination ℂ fun α =>
    ⟨MvPolynomial.monomial (laurentToMonomial α) 1, laurentToMonomial_mem_homogPoly α⟩

/-- Evaluation of `laurentToHomogPoly` on a single basis element. -/
@[simp]
lemma laurentToHomogPoly_single (n : ℕ) (d : ℤ)
    (α : { α : LaurentExp n d // ∀ i, 0 ≤ α.val i }) (c : ℂ) :
    ((laurentToHomogPoly n d (Finsupp.single α c) :
        homogPolySubmodule (Fin (n + 1)) ℂ d) :
        MvPolynomial (Fin (n + 1)) ℂ) =
      MvPolynomial.monomial (laurentToMonomial α) c := by
  simp [laurentToHomogPoly, Finsupp.linearCombination_single, MvPolynomial.smul_monomial]

/-- The canonical map from non-negative Laurent exponents of degree `d` to homogeneous
polynomials of degree `d` is bijective. -/
lemma laurentToHomogPoly_bijective (n : ℕ) (d : ℤ) :
    Function.Bijective (laurentToHomogPoly n d) := by
  have hinj : Function.Injective (laurentToMonomial (n := n) (d := d)) := by
    intro α β h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hi : (laurentToMonomial α) i = (laurentToMonomial β) i :=
      congr_arg (fun f => f i) h
    simp only [laurentToMonomial_apply] at hi
    have hα := Int.toNat_of_nonneg (α.prop i)
    have hβ := Int.toNat_of_nonneg (β.prop i)
    omega
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    ext β
    have hval : ((laurentToHomogPoly n d f : homogPolySubmodule (Fin (n + 1)) ℂ d) :
        MvPolynomial (Fin (n + 1)) ℂ) = 0 := congr_arg Subtype.val hf
    have hcoeff := congr_arg (fun p : MvPolynomial (Fin (n + 1)) ℂ =>
      p.coeff (laurentToMonomial β)) hval
    simp only [laurentToHomogPoly, Finsupp.linearCombination_apply, Finsupp.sum,
      Submodule.coe_sum, SetLike.val_smul, AddMonoidAlgebra.coeff_zero,
      MvPolynomial.coeff_sum, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single β] at hcoeff
    · simp only [↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hcoeff ⊢
      exact hcoeff
    · intro α _ hαβ
      simp [hinj.ne hαβ]
    · intro hβ
      simp [Finsupp.notMem_support_iff.mp hβ]
  · rintro ⟨p, hp⟩
    have hdeg : ∀ m ∈ p.support, (m.sum fun _ e => (e : ℤ)) = d := by
      intro m hm
      cases d with
      | negSucc k =>
        simp only [homogPolySubmodule_negSucc, Submodule.mem_bot] at hp
        simp [hp] at hm
      | ofNat k =>
        change p ∈ homogPolySubmodule (Fin (n + 1)) ℂ (k : ℤ) at hp
        rw [mem_homogPolySubmodule_natCast] at hp
        have hsum : m.sum (fun _ e => e) = k := by
          have := MvPolynomial.IsHomogeneous.coeff_eq_zero hp (d := m)
          by_contra hne
          exact MvPolynomial.mem_support_iff.mp hm (this hne)
        simp [Finsupp.sum, ← hsum]
    let mkα : (x : { m // m ∈ p.support }) → { α : LaurentExp n d // ∀ i, 0 ≤ α.val i } :=
      fun x =>
        ⟨⟨fun i => (x.val i : ℤ), by
            have h := hdeg x.val x.prop
            rwa [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h⟩,
          fun i => Int.natCast_nonneg (x.val i)⟩
    refine ⟨∑ x ∈ p.support.attach, Finsupp.single (mkα x) (p.coeff x.val), ?_⟩
    apply Subtype.ext
    rw [map_sum]
    simp only [Submodule.coe_sum, laurentToHomogPoly_single]
    have hmk : ∀ x : { m // m ∈ p.support }, laurentToMonomial (mkα x) = x.val := by
      intro x
      ext i
      simp [mkα]
    simp_rw [hmk]
    rw [Finset.sum_attach p.support (fun m => MvPolynomial.monomial m (p.coeff m))]
    exact p.as_sum.symm

/-- For `n > 0`, the space of homogeneous polynomials of degree `d` in `n + 1` variables
is canonically `ℂ`-linearly isomorphic to `H⁰(ℙⁿ_ℂ, 𝒪(d))`. -/
@[expose]
noncomputable def homogPolyEquivTwistingH0 (n : ℕ) (d : ℤ) (hn : 0 < n) :
    homogPolySubmodule (Fin (n + 1)) ℂ d ≃ₗ[ℂ] twistingCohomology ℂ n d 0 :=
  (LinearEquiv.ofBijective (laurentToHomogPoly n d) (laurentToHomogPoly_bijective n d)).symm.trans
    (LinearEquiv.ofBijective (twistingCohomologyZeroMap ℂ n d)
      (twistingCohomologyZeroMap_bijective ℂ n d hn)).symm

/-- For any `n : ℕ` and `d : ℤ`, the space of homogeneous polynomials of degree `d` in
`n + 1` variables is finite-dimensional over `ℂ`. -/
theorem homogPoly_finiteDimensional (n : ℕ) (d : ℤ) :
    FiniteDimensional ℂ (homogPolySubmodule (Fin (n + 1)) ℂ d) := by
  have : Finite { α : LaurentExp n d // ∀ i, 0 ≤ α.val i } := by
    by_cases hd : 0 ≤ d
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      refine Finite.of_injective (fun α i => (⟨(α.val.val i).toNat, ?_⟩ : Fin (k + 1))) ?_
      · have hle : α.val.val i ≤ ∑ j, α.val.val j :=
          Finset.single_le_sum (fun j _ => α.prop j) (Finset.mem_univ i)
        rw [α.val.prop] at hle
        omega
      · intro α β h
        apply Subtype.ext
        apply Subtype.ext
        funext i
        have hi := congr_arg Fin.val (congr_fun h i)
        dsimp at hi
        have hα := Int.toNat_of_nonneg (α.prop i)
        have hβ := Int.toNat_of_nonneg (β.prop i)
        omega
    · have : IsEmpty { α : LaurentExp n d // ∀ i, 0 ≤ α.val i } :=
        ⟨fun α => hd (α.val.prop ▸ Finset.sum_nonneg fun i _ => α.prop i)⟩
      infer_instance
  exact (LinearEquiv.ofBijective (laurentToHomogPoly n d)
    (laurentToHomogPoly_bijective n d)).finiteDimensional

local instance instHasFiniteBiproductsSchemeModules
    (S : _root_.AlgebraicGeometry.Scheme.{u}) :
    HasFiniteBiproducts S.Modules := .of_hasFiniteProducts

/-- Finite direct sum `⨁_i 𝒪_{ℙⁿ_R}(m_i)` of twisting sheaves on
`Proj (Sym_R (Fin (n + 1) → R))`. -/
@[expose]
noncomputable def twistingSumSheaf (R : Type u) [CommRing R] (n : ℕ) (ℓ : List ℤ) :
    (_root_.AlgebraicGeometry.Proj
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))).Modules :=
  ⨁ fun i : Fin ℓ.length =>
    _root_.AlgebraicGeometry.Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) (ℓ.get i)

/-- Cohomology of every finite direct sum of twisting sheaves `⨁_i 𝒪_{ℙⁿ_R}(m_i)` vanishes
in degrees strictly greater than `n`. -/
theorem twistingSum_cohomology_subsingleton_of_gt (R : Type u) [CommRing R] (n : ℕ) {q : ℕ}
    (hq : n < q) (ℓ : List ℤ) :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (twistingSumSheaf R n ℓ) q) := by
  let b := Pi.basisFun R (Fin (n + 1))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  let e := _root_.AlgebraicGeometry.Scheme.Modules.cohomologyBiproductLinearEquiv R
    (fun i : Fin ℓ.length => _root_.AlgebraicGeometry.Proj.twistingSheaf 𝒜 (ℓ.get i)) q
  have hfac : ∀ i : Fin ℓ.length,
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (_root_.AlgebraicGeometry.Proj.twistingSheaf 𝒜 (ℓ.get i)) q) := fun i =>
    b.subsingleton_cohomology_proj_of_card_le
      (_root_.AlgebraicGeometry.Proj.twistingSheaf 𝒜 (ℓ.get i)) q (by simp; omega)
  exact e.toEquiv.subsingleton

/-- For `n > 0`, cohomology of every finite direct sum of twisting sheaves `⨁_i 𝒪_{ℙⁿ_R}(m_i)`
is finitely generated over `R` in every degree `q`. -/
theorem twistingSum_cohomology_finite (R : Type u) [CommRing R] (n : ℕ) (hn : 0 < n)
    (q : ℕ) (ℓ : List ℤ) :
    Module.Finite R (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (twistingSumSheaf R n ℓ) q) := by
  let b := Pi.basisFun R (Fin (n + 1))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let e := _root_.AlgebraicGeometry.Scheme.Modules.cohomologyBiproductLinearEquiv R
    (fun i : Fin ℓ.length => _root_.AlgebraicGeometry.Proj.twistingSheaf 𝒜 (ℓ.get i)) q
  have hfac : ∀ i : Fin ℓ.length,
      Module.Finite R (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (_root_.AlgebraicGeometry.Proj.twistingSheaf 𝒜 (ℓ.get i)) q) := fun i =>
    b.finite_cohomology_twistingSheaf (ℓ.get i) q
  exact Module.Finite.equiv e.symm

/-- Any morphism `ε : T₁ ⟶ T₂` of `DeltaFunctor`s between abelian categories with finite
biproducts that is an isomorphism on each twisting sheaf `𝒪_{ℙⁿ_R}(m)` in degree `q` is an
isomorphism on every finite direct sum `twistingSumSheaf R n ℓ` in degree `q`. -/
theorem twistingSum_cohomologyComparison_isIso (R : Type u) [CommRing R] (n : ℕ)
    {D : Type*} [Category D] [Abelian D]
    (T₁ T₂ : PaperLib.CategoryTheory.DeltaFunctor
      (_root_.AlgebraicGeometry.Proj
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))).Modules D)
    (ε : T₁ ⟶ T₂) (q : ℕ)
    (hgen : ∀ m : ℤ, IsIso ((ε.app q).app
      (_root_.AlgebraicGeometry.Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) m)))
    (ℓ : List ℤ) :
    IsIso ((ε.app q).app (twistingSumSheaf R n ℓ)) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  let F : Fin ℓ.length → (_root_.AlgebraicGeometry.Proj 𝒜).Modules :=
    fun i => _root_.AlgebraicGeometry.Proj.twistingSheaf 𝒜 (ℓ.get i)
  have : ∀ i, IsIso ((ε.app q).app (F i)) := fun i => hgen (ℓ.get i)
  let e₁ := (T₁.obj q).mapBiproduct F
  let e₂ := (T₂.obj q).mapBiproduct F
  have hcomp :
      e₁.inv ≫ (ε.app q).app (⨁ F) ≫ e₂.hom = biproduct.map (fun i => (ε.app q).app (F i)) := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    have hι : biproduct.ι ((T₁.obj q).obj ∘ F) i ≫ e₁.inv =
        (T₁.obj q).map (biproduct.ι F i) := by
      dsimp only [e₁, biproduct.uniqueUpToIso]
      exact (biproduct.ι_desc _ i).trans (Functor.mapBicone_ι _ _ i)
    have hπ : e₂.hom ≫ biproduct.π ((T₂.obj q).obj ∘ F) j =
        (T₂.obj q).map (biproduct.π F j) := by
      dsimp only [e₂, biproduct.uniqueUpToIso]
      exact (biproduct.lift_π _ j).trans (Functor.mapBicone_π _ _ j)
    have hLHS :
        (biproduct.ι ((T₁.obj q).obj ∘ F) i ≫ e₁.inv ≫ (ε.app q).app (⨁ F) ≫ e₂.hom) ≫
            biproduct.π ((T₂.obj q).obj ∘ F) j =
          (ε.app q).app (F i) ≫ (T₂.obj q).map (biproduct.ι F i ≫ biproduct.π F j) := by
      calc (biproduct.ι ((T₁.obj q).obj ∘ F) i ≫ e₁.inv ≫ (ε.app q).app (⨁ F) ≫ e₂.hom) ≫
              biproduct.π ((T₂.obj q).obj ∘ F) j
          = (biproduct.ι ((T₁.obj q).obj ∘ F) i ≫ e₁.inv) ≫ (ε.app q).app (⨁ F) ≫
              (e₂.hom ≫ biproduct.π ((T₂.obj q).obj ∘ F) j) := by simp only [Category.assoc]
        _ = (T₁.obj q).map (biproduct.ι F i) ≫ (ε.app q).app (⨁ F) ≫
              (T₂.obj q).map (biproduct.π F j) := by rw [hι, hπ]
        _ = ((ε.app q).app (F i) ≫ (T₂.obj q).map (biproduct.ι F i)) ≫
              (T₂.obj q).map (biproduct.π F j) := by
            rw [← Category.assoc, (ε.app q).naturality (biproduct.ι F i), Category.assoc]
        _ = (ε.app q).app (F i) ≫ (T₂.obj q).map (biproduct.ι F i ≫ biproduct.π F j) := by
            rw [Category.assoc, (T₂.obj q).map_comp]
    rw [hLHS, biproduct.ι_π]
    dsimp only [Function.comp_def]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hfac :
      (ε.app q).app (⨁ F) =
        e₁.hom ≫ biproduct.map (fun i => (ε.app q).app (F i)) ≫ e₂.inv := by
    calc (ε.app q).app (⨁ F)
        = e₁.hom ≫ (e₁.inv ≫ (ε.app q).app (⨁ F) ≫ e₂.hom) ≫ e₂.inv := by
          simp only [← Category.assoc, e₁.hom_inv_id, Category.id_comp]
          rw [Category.assoc, e₂.hom_inv_id, Category.comp_id]
      _ = e₁.hom ≫ biproduct.map (fun i => (ε.app q).app (F i)) ≫ e₂.inv := by
        rw [hcomp]; rfl
  change IsIso ((ε.app q).app (⨁ F))
  rw [hfac]
  have hmap : IsIso (biproduct.map (fun i => (ε.app q).app (F i))) :=
    ⟨biproduct.map (fun i => inv ((ε.app q).app (F i))),
      by apply biproduct.hom_ext; intro j; simp,
      by apply biproduct.hom_ext; intro j; simp⟩
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hmap inferInstance)

end ProjectiveSpaceHomogeneousPolynomials

section GeneratorPresentationReductions

/-- **Faithfulness on `Hom` via generator presentations**:
If a functor `F : C ⥤ D` is injective on `Hom(L, Y)` for all generating objects `L`, and
every object `X : C` admits a cokernel presentation by generators, then `F` is faithful on
`Hom(X, Y)` for all `X, Y : C`. -/
theorem gaga_hom_injective_of_generators
    {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C]
    (F : C ⥤ D) (Gen : C → Prop)
    (hpres : ∀ X : C, ∃ (L₁ L₀ : C) (f : L₁ ⟶ L₀) (p : L₀ ⟶ X) (w : f ≫ p = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hinj : ∀ (L Y : C), Gen L → Function.Injective (F.map (X := L) (Y := Y)))
    (X Y : C) :
    Function.Injective (F.map (X := X) (Y := Y)) := by
  obtain ⟨L₁, L₀, f, p, w, _, hL₀, ⟨hp⟩⟩ := hpres X
  have hepi : Epi p := Cofork.IsColimit.epi hp
  intro u₁ u₂ hu
  rw [← cancel_epi p]
  apply hinj L₀ Y hL₀
  rw [F.map_comp, F.map_comp, hu]

/-- **Fullness on `Hom` via generator presentations**:
If a cokernel-preserving functor `F : C ⥤ D` is bijective on `Hom(L, Y)` for all generating
objects `L`, and every object `X : C` admits a cokernel presentation by generators, then
`F` is surjective on `Hom(X, Y)` for all `X, Y : C`. -/
theorem gaga_hom_surjective_of_generators
    {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape WalkingParallelPair F]
    (Gen : C → Prop)
    (hpres : ∀ X : C, ∃ (L₁ L₀ : C) (f : L₁ ⟶ L₀) (p : L₀ ⟶ X) (w : f ≫ p = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hbij : ∀ (L Y : C), Gen L → Function.Bijective (F.map (X := L) (Y := Y)))
    (X Y : C) :
    Function.Surjective (F.map (X := X) (Y := Y)) := by
  intro v
  obtain ⟨L₁, L₀, f, p, w, hL₁, hL₀, ⟨hp⟩⟩ := hpres X
  obtain ⟨h, hh⟩ := (hbij L₀ Y hL₀).2 (F.map p ≫ v)
  have hfh : f ≫ h = 0 := (hbij L₁ Y hL₁).1 <| by
    rw [F.map_comp, hh, ← Category.assoc, ← F.map_comp, w, F.map_zero, zero_comp, F.map_zero]
  obtain ⟨u, hu⟩ := CokernelCofork.IsColimit.desc' hp h hfh
  simp only [CokernelCofork.π_ofπ] at hu
  have hFp_colim :=
    isColimitCoforkMapOfIsColimit F (by rw [w, zero_comp] : f ≫ p = 0 ≫ p) hp
  have hepi : Epi (F.map p) := Cofork.IsColimit.epi hFp_colim
  refine ⟨u, ?_⟩
  rw [← cancel_epi (F.map p), ← F.map_comp, hu, hh]

/-- **Full faithfulness on `Hom` via generator presentations**:
Under cokernel preservation and generator presentations, bijectivity of `F.map` on
generators implies bijectivity of `F.map : Hom(X, Y) → Hom(F X, F Y)` for all objects. -/
theorem gaga_hom_bijective_of_generators
    {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape WalkingParallelPair F]
    (Gen : C → Prop)
    (hpres : ∀ X : C, ∃ (L₁ L₀ : C) (f : L₁ ⟶ L₀) (p : L₀ ⟶ X) (w : f ≫ p = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hbij : ∀ (L Y : C), Gen L → Function.Bijective (F.map (X := L) (Y := Y)))
    (X Y : C) :
    Function.Bijective (F.map (X := X) (Y := Y)) :=
  ⟨gaga_hom_injective_of_generators F Gen hpres (fun L Y hL => (hbij L Y hL).1) X Y,
   gaga_hom_surjective_of_generators F Gen hpres hbij X Y⟩

/-- The `Functor.FullyFaithful` witness constructed from `gaga_hom_bijective_of_generators`. -/
@[expose]
noncomputable def gagaFullyFaithfulOfGenerators
    {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape WalkingParallelPair F]
    (Gen : C → Prop)
    (hpres : ∀ X : C, ∃ (L₁ L₀ : C) (f : L₁ ⟶ L₀) (p : L₀ ⟶ X) (w : f ≫ p = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hbij : ∀ (L Y : C), Gen L → Function.Bijective (F.map (X := L) (Y := Y))) :
    F.FullyFaithful where
  preimage {X Y} g :=
    (Equiv.ofBijective (F.map (X := X) (Y := Y))
      (gaga_hom_bijective_of_generators F Gen hpres hbij X Y)).symm g
  map_preimage {X Y} g :=
    (Equiv.ofBijective (F.map (X := X) (Y := Y))
      (gaga_hom_bijective_of_generators F Gen hpres hbij X Y)).apply_symm_apply g
  preimage_map {X Y} f :=
    (Equiv.ofBijective (F.map (X := X) (Y := Y))
      (gaga_hom_bijective_of_generators F Gen hpres hbij X Y)).symm_apply_apply f

/-- **Essential surjectivity via generator presentations**:
If a cokernel-preserving functor `F : C ⥤ D` is surjective on morphisms between generating
objects, every morphism between generators in `C` admits a cokernel in `C`, and every object
of `D` admits a cokernel presentation by images of generators under `F`, then `F` is
essentially surjective. -/
theorem gaga_essSurj_of_generators
    {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape WalkingParallelPair F]
    (Gen : C → Prop)
    (hcoker : ∀ {L₁ L₀ : C}, Gen L₁ → Gen L₀ → ∀ f : L₁ ⟶ L₀,
      ∃ (X : C) (p : L₀ ⟶ X) (w : f ≫ p = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hsurj_gen : ∀ {L₁ L₀ : C}, Gen L₁ → Gen L₀ →
      Function.Surjective (F.map (X := L₁) (Y := L₀)))
    (hpres_D : ∀ Y : D, ∃ (L₁ L₀ : C) (g : F.obj L₁ ⟶ F.obj L₀)
      (q : F.obj L₀ ⟶ Y) (wq : g ≫ q = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ q wq))) :
    F.EssSurj := by
  refine ⟨fun Y => ?_⟩
  rcases hpres_D Y with ⟨L₁, L₀, g, q, wq, hL₁, hL₀, ⟨hq⟩⟩
  rcases hsurj_gen hL₁ hL₀ g with ⟨f, hf⟩
  rcases hcoker hL₁ hL₀ f with ⟨X, p, w, ⟨hp⟩⟩
  have hFp :
      IsColimit (CokernelCofork.ofπ (F.map p)
        (by rw [← hf, ← F.map_comp, w, F.map_zero] : g ≫ F.map p = 0)) := by
    have h0 := isColimitCoforkMapOfIsColimit F (by rw [w, zero_comp] : f ≫ p = 0 ≫ p) hp
    refine CokernelCofork.IsColimit.ofπ (F.map p) _
      (fun {W} g' hg' =>
        h0.desc (Cofork.ofπ g' (by rw [hf, hg', F.map_zero, zero_comp])))
      (fun {W} g' hg' => h0.fac (Cofork.ofπ g' _) WalkingParallelPair.one)
      (fun {W} g' hg' m hm =>
        Cofork.IsColimit.hom_ext h0
          (hm.trans (h0.fac (Cofork.ofπ g' _) WalkingParallelPair.one).symm))
  exact ⟨X, ⟨IsColimit.coconePointUniqueUpToIso hFp hq⟩⟩

/-- **Equivalence criterion via generator presentations**:
Combining full faithfulness and essential surjectivity from cokernel presentations on
generators, `F : C ⥤ D` is an equivalence of categories. -/
theorem gaga_isEquivalence_of_generators
    {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape WalkingParallelPair F]
    (Gen : C → Prop)
    (hpres_C : ∀ X : C, ∃ (L₁ L₀ : C) (f : L₁ ⟶ L₀) (p : L₀ ⟶ X) (w : f ≫ p = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hcoker : ∀ {L₁ L₀ : C}, Gen L₁ → Gen L₀ → ∀ f : L₁ ⟶ L₀,
      ∃ (X : C) (p : L₀ ⟶ X) (w : f ≫ p = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hbij : ∀ (L Y : C), Gen L → Function.Bijective (F.map (X := L) (Y := Y)))
    (hpres_D : ∀ Y : D, ∃ (L₁ L₀ : C) (g : F.obj L₁ ⟶ F.obj L₀)
      (q : F.obj L₀ ⟶ Y) (wq : g ≫ q = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ q wq))) :
    F.IsEquivalence := by
  have hff := gagaFullyFaithfulOfGenerators F Gen hpres_C hbij
  have : F.Full := hff.full
  have : F.Faithful := hff.faithful
  have : F.EssSurj :=
    gaga_essSurj_of_generators F Gen hcoker (fun hL₁ _ => (hbij _ _ hL₁).2) hpres_D
  exact {}

/-- The equivalence of categories `C ≌ D` induced by `gaga_isEquivalence_of_generators`. -/
@[expose]
noncomputable def gagaEquivalenceOfGenerators
    {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape WalkingParallelPair F]
    (Gen : C → Prop)
    (hpres_C : ∀ X : C, ∃ (L₁ L₀ : C) (f : L₁ ⟶ L₀) (p : L₀ ⟶ X) (w : f ≫ p = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hcoker : ∀ {L₁ L₀ : C}, Gen L₁ → Gen L₀ → ∀ f : L₁ ⟶ L₀,
      ∃ (X : C) (p : L₀ ⟶ X) (w : f ≫ p = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hbij : ∀ (L Y : C), Gen L → Function.Bijective (F.map (X := L) (Y := Y)))
    (hpres_D : ∀ Y : D, ∃ (L₁ L₀ : C) (g : F.obj L₁ ⟶ F.obj L₀)
      (q : F.obj L₀ ⟶ Y) (wq : g ≫ q = 0),
      Gen L₁ ∧ Gen L₀ ∧ Nonempty (IsColimit (CokernelCofork.ofπ q wq))) :
    C ≌ D :=
  have : F.IsEquivalence :=
    gaga_isEquivalence_of_generators F Gen hpres_C hcoker hbij hpres_D
  F.asEquivalence

end GeneratorPresentationReductions

end PaperLib.AlgebraicGeometry.Cohomology.SerreGAGAFdn.GAGACapstone
