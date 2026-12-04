module

public import PaperLib.AlgebraicGeometry.Picard.Cech
public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus

import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import PaperLib.AlgebraicGeometry.Picard.Affine
import PaperLib.AlgebraicGeometry.Picard.Basic
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular

/-!
# Smooth Toric Picard Group Isomorphism

For a finite fan `Φ` of toric cones in an integral lattice `i : N →+ V`, this module constructs the
genuine invertible sheaves `supportLineBundle Φ ψ` and `divisorLineBundle Φ hreg D` on the toric
scheme `Φ.algebraicRealization`, and proves the smooth toric Picard group isomorphism
`Cl(Φ) ≃+ Additive (LineBundleClass Φ.algebraicRealization)`.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.affineCoordinateRingBotUnitsEquiv`,
  `PaperLib.AlgebraicGeometry.Toric.existsUnique_single_of_isUnit_affineCoordinateRing_bot`,
  `PaperLib.AlgebraicGeometry.Toric.IsRegularCone.uniqueFactorizationMonoid_affineCoordinateRing`,
  `PaperLib.AlgebraicGeometry.Toric.IsRegularCone.subsingleton_lineBundleClass_affineToricScheme`,
  `PaperLib.AlgebraicGeometry.Toric.IsRegularCone.nonempty_iso_unit_of_invertibleSheaf`: unit
  characterization of the dense-torus coordinate ring `ℂ[M]` and factoriality / trivial Picard
  group of regular affine toric charts.
- `PaperLib.AlgebraicGeometry.Toric.chartOpen`,
  `PaperLib.AlgebraicGeometry.Toric.chartSectionsIso`,
  `PaperLib.AlgebraicGeometry.Toric.chartCharacterUnit`,
  `PaperLib.AlgebraicGeometry.Toric.supportLineBundle`,
  `PaperLib.AlgebraicGeometry.Toric.divisorLineBundle`,
  `PaperLib.AlgebraicGeometry.Toric.divisorLineBundle_zero`,
  `PaperLib.AlgebraicGeometry.Toric.divisorLineBundle_add`,
  `PaperLib.AlgebraicGeometry.Toric.divisorLineBundle_principal_iso`,
  `PaperLib.AlgebraicGeometry.Toric.nonempty_divisorLineBundle_iso_unit_iff`,
  `PaperLib.AlgebraicGeometry.Toric.exists_iso_divisorLineBundle`,
  `PaperLib.AlgebraicGeometry.Toric.toricClassGroupEquivPicard`: toric line bundles attached to
  support functions and invariant Weil divisors, multiplicativity, principal-divisor kernel,
  surjectivity on regular nonempty fans, and the canonical group isomorphism
  `Cl(Φ) ≃+ Additive (LineBundleClass X_Φ)`.

## References

- D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011.
- W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993.
- T. Oda, *Convex Bodies and Algebraic Geometry*, Ergebnisse der Mathematik und ihrer Grenzgebiete
  15, Springer, 1987.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Multiplicative Opposite
  TopologicalSpace

namespace PaperLib.AlgebraicGeometry.Toric

open TauCeti.AlgebraicGeometry TauCeti.Toric
open TauCeti.Toric.Fan (SupportFunction)

/-! ### 1. Units of `ℂ[M]` and Triviality of `Pic(U_σ)` on Regular Affine Charts -/

section AffineUnitsAndUFD

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma isTorsionFree_charGroup : Module.IsTorsionFree ℤ (N →+ ℤ) where
  isSMulRegular _ hr _ _ h := AddMonoidHom.ext fun n ↦
    hr.isSMulRegular (by simpa using DFunLike.congr_fun h n)

private lemma twoUniqueSums_dualSemigroup (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    TwoUniqueSums (dualSemigroup hi σ) :=
  let _ := isTorsionFree_charGroup (N := N)
  let _ : TwoUniqueSums (N →+ ℤ) := TauCeti.Module.IsTorsionFree.to_twoUniqueSums_int
  TwoUniqueSums.of_injective_addHom (dualSemigroup hi σ).subtype.toAddHom Subtype.val_injective
    inferInstance

private lemma isDomain_affineCoordinateRing (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsDomain (affineCoordinateRing hi σ) := by
  let _ : TwoUniqueSums (dualSemigroup hi σ) := twoUniqueSums_dualSemigroup hi σ
  let _ : TwoUniqueProds (Multiplicative (dualSemigroup hi σ)) := inferInstance
  exact NoZeroDivisors.to_isDomain _

/-- Multiplicative equivalence between the unit group of `affineCoordinateRing hi ⊥` (`ℂ[M]ˣ`) and
`ℂˣ × Multiplicative (N →+ ℤ)`. -/
noncomputable def affineCoordinateRingBotUnitsEquiv (hi : IsIntegralLattice i) :
    (affineCoordinateRing hi (⊥ : PointedCone ℝ V))ˣ ≃* ℂˣ × Multiplicative (N →+ ℤ) := by
  let _ := isTorsionFree_charGroup (N := N)
  let _ : TwoUniqueSums (N →+ ℤ) := TauCeti.Module.IsTorsionFree.to_twoUniqueSums_int
  let _ : TwoUniqueProds (Multiplicative (N →+ ℤ)) := inferInstance
  let e₁ : (affineCoordinateRing hi (⊥ : PointedCone ℝ V))ˣ ≃*
      (MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)))ˣ :=
    Units.mapEquiv (denseTorusCoordinateRingEquiv hi).toMulEquiv
  let e₂ : (MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)))ˣ ≃*
      ℂˣ × (Multiplicative (N →+ ℤ))ˣ :=
    MonoidAlgebra.unitsEquiv
  let e₃ : (Multiplicative (N →+ ℤ))ˣ ≃* Multiplicative (N →+ ℤ) :=
    { toFun := Units.val
      invFun := fun g ↦ ⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact e₁.trans (e₂.trans ((MulEquiv.refl ℂˣ).prodCongr e₃))

/-- Evaluating the inverse of `affineCoordinateRingBotUnitsEquiv hi` yields a single monomial unit
in `affineCoordinateRing hi ⊥`. -/
@[simp, grind =]
theorem coe_affineCoordinateRingBotUnitsEquiv_symm (hi : IsIntegralLattice i)
    (u : ℂˣ) (m : N →+ ℤ) :
    (((affineCoordinateRingBotUnitsEquiv hi).symm (u, ofAdd m) :
        (affineCoordinateRing hi (⊥ : PointedCone ℝ V))ˣ) :
        affineCoordinateRing hi (⊥ : PointedCone ℝ V)) =
      MonoidAlgebra.single (ofAdd ((denseTorusDualEquiv hi).symm m)) (u : ℂ) := by
  let _ := isTorsionFree_charGroup (N := N)
  let _ : TwoUniqueSums (N →+ ℤ) := TauCeti.Module.IsTorsionFree.to_twoUniqueSums_int
  let _ : TwoUniqueProds (Multiplicative (N →+ ℤ)) := inferInstance
  dsimp only [affineCoordinateRingBotUnitsEquiv]
  rw [MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply]
  have hpair :
      (((MulEquiv.refl ℂˣ).prodCongr
        ({ toFun := Units.val
           invFun := fun g ↦ ⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩
           left_inv := fun _ ↦ Units.ext rfl
           right_inv := fun _ ↦ rfl
           map_mul' := fun _ _ ↦ rfl } :
          (Multiplicative (N →+ ℤ))ˣ ≃* Multiplicative (N →+ ℤ))).symm (u, ofAdd m)) =
      (u, ⟨ofAdd m, (ofAdd m)⁻¹, mul_inv_cancel _, inv_mul_cancel _⟩) := rfl
  rw [hpair, MonoidAlgebra.unitsEquiv_symm_apply]
  change (denseTorusCoordinateRingEquiv hi).symm
      ((MonoidAlgebra.unitsSingle (R := ℂ) (M := Multiplicative (N →+ ℤ))
        (u, ⟨ofAdd m, (ofAdd m)⁻¹, mul_inv_cancel _, inv_mul_cancel _⟩) :
        (MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)))ˣ) :
        MonoidAlgebra ℂ (Multiplicative (N →+ ℤ))) = _
  rw [MonoidAlgebra.coe_unitsSingle]
  exact denseTorusCoordinateRingEquiv_symm_single hi m (u : ℂ)

/-- Every unit `f` of `affineCoordinateRing hi ⊥` is uniquely of the form
`MonoidAlgebra.single (ofAdd ((denseTorusDualEquiv hi).symm m)) u` for `m : N →+ ℤ` and `u : ℂˣ`. -/
theorem existsUnique_single_of_isUnit_affineCoordinateRing_bot (hi : IsIntegralLattice i)
    {f : affineCoordinateRing hi (⊥ : PointedCone ℝ V)} (hf : IsUnit f) :
    ∃! p : (N →+ ℤ) × ℂˣ,
      f = MonoidAlgebra.single (ofAdd ((denseTorusDualEquiv hi).symm p.1)) (p.2 : ℂ) := by
  obtain ⟨v, rfl⟩ := hf
  let p := affineCoordinateRingBotUnitsEquiv hi v
  refine ⟨(toAdd p.2, p.1), ?_, ?_⟩
  · dsimp only
    have hv := congrArg Units.val ((affineCoordinateRingBotUnitsEquiv hi).symm_apply_apply v)
    have hval := coe_affineCoordinateRingBotUnitsEquiv_symm hi p.1 (toAdd p.2)
    have hp : (p.1, ofAdd (toAdd p.2)) = p := Prod.ext rfl (ofAdd_toAdd p.2)
    rw [hp] at hval
    exact hv.symm.trans hval
  · rintro ⟨m, u⟩ hmu
    have hunit : v = (affineCoordinateRingBotUnitsEquiv hi).symm (u, ofAdd m) :=
      Units.ext (by rw [coe_affineCoordinateRingBotUnitsEquiv_symm]; exact hmu)
    have happ := congrArg (affineCoordinateRingBotUnitsEquiv hi) hunit
    rw [MulEquiv.apply_symm_apply] at happ
    have h1 : p.1 = u := congrArg Prod.fst happ
    have h2 : p.2 = ofAdd m := congrArg Prod.snd happ
    exact Prod.ext (by rw [h2, toAdd_ofAdd]) h1.symm

/-- Every unit of `affineCoordinateRing hi σ` is uniquely a nonzero scalar multiple of a monomial
whose character vanishes identically on `σ`. -/
theorem existsUnique_single_of_isUnit_affineCoordinateRing (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) {f : affineCoordinateRing hi σ} (hf : IsUnit f) :
    ∃! p : {m : N →+ ℤ // ∀ x ∈ σ, hi.realCharacter m x = 0} × ℂˣ,
      f = MonoidAlgebra.single
        (ofAdd (⟨p.1.1, (mem_dualSemigroup hi p.1.1).mpr fun x hx ↦ (p.1.2 x hx).ge⟩ :
          dualSemigroup hi σ))
        (p.2 : ℂ) := by
  let _ : TwoUniqueSums (dualSemigroup hi σ) := twoUniqueSums_dualSemigroup hi σ
  let _ : TwoUniqueProds (Multiplicative (dualSemigroup hi σ)) := inferInstance
  obtain ⟨a, r, ha, hr, rfl⟩ := (MonoidAlgebra.isUnit_iff_exists_single f).mp hf
  obtain ⟨m, rfl⟩ := ofAdd.surjective a
  obtain ⟨u, rfl⟩ := hr
  have hm_perp : ∀ x ∈ σ, hi.realCharacter (m : N →+ ℤ) x = 0 := by
    obtain ⟨v, hv⟩ := ha
    have hneg_mem : -(m : N →+ ℤ) ∈ dualSemigroup hi σ := by
      have hadd : (m : N →+ ℤ) + (toAdd v.inv : dualSemigroup hi σ).1 = 0 := by
        have h1 : ofAdd m * v.inv = 1 := hv.symm ▸ v.val_inv
        have h2 := congrArg toAdd h1
        rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h2
        exact congrArg Subtype.val h2
      have heq : -(m : N →+ ℤ) = (toAdd v.inv : dualSemigroup hi σ).1 :=
        (eq_neg_iff_add_eq_zero.mpr (by rw [add_comm, hadd])).symm
      exact heq ▸ (toAdd v.inv : dualSemigroup hi σ).2
    intro x hx
    have h₁ := (mem_dualSemigroup hi (m : N →+ ℤ)).mp m.2 hx
    have h₂ := (mem_dualSemigroup hi (-(m : N →+ ℤ))).mp hneg_mem hx
    rw [map_neg, LinearMap.neg_apply, neg_nonneg] at h₂
    exact le_antisymm h₂ h₁
  refine ⟨(⟨(m : N →+ ℤ), hm_perp⟩, u), rfl, ?_⟩
  rintro ⟨⟨m', hm'⟩, u'⟩ heq
  obtain ⟨hm_eq, hu_eq⟩ := (MonoidAlgebra.single_inj.mp heq).resolve_right (fun h ↦ u.ne_zero h.1)
  have hm_val : (m : N →+ ℤ) = m' := congrArg Subtype.val (ofAdd.injective hm_eq)
  exact Prod.ext (Subtype.ext hm_val.symm) (Units.ext hu_eq.symm)

private noncomputable def mixedFinsuppEmbed (α ι : Type*) :
    ((α ⊕ ι) →₀ ℕ) →+ (α →₀ ℕ) × (ι →₀ ℤ) :=
  ((AddMonoidHom.id (α →₀ ℕ)).prodMap
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))).comp
    Finsupp.sumFinsuppAddEquivProdFinsupp.toAddMonoidHom

private lemma mixedFinsuppEmbed_injective (α ι : Type*) :
    Function.Injective (mixedFinsuppEmbed α ι) := fun _ _ huv ↦
  Finsupp.sumFinsuppAddEquivProdFinsupp.injective <| Prod.ext
    (by simpa [mixedFinsuppEmbed] using congrArg Prod.fst huv)
    (Finsupp.ext fun j ↦ Nat.cast_injective (R := ℤ)
      (by simpa [mixedFinsuppEmbed] using Finsupp.ext_iff.mp (congrArg Prod.snd huv) j))

/-- Over any commutative UFD `R`, arbitrary index type `α`, and finite index type `ι`, the mixed
polynomial-Laurent algebra `MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))` is a UFD. -/
theorem uniqueFactorizationMonoid_monoidAlgebra_finsupp_prod (R α ι : Type*)
    [CommRing R] [UniqueFactorizationMonoid R] [Finite ι] :
    UniqueFactorizationMonoid (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))) := by
  classical
  cases nonempty_fintype ι
  let f : Multiplicative ((α ⊕ ι) →₀ ℕ) →* Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)) :=
    AddMonoidHom.toMultiplicative (mixedFinsuppEmbed α ι)
  let w₀ : (α ⊕ ι) →₀ ℕ :=
    Finsupp.sumFinsuppAddEquivProdFinsupp.symm (0, ∑ j : ι, Finsupp.single j 1)
  have hw₀ : f (ofAdd w₀) = ofAdd (0, ∑ j : ι, Finsupp.single j (1 : ℤ)) :=
    toAdd.injective (by simp [f, w₀, mixedFinsuppEmbed, map_sum])
  have hunit : IsUnit (f (ofAdd w₀)) :=
    hw₀ ▸ IsUnit.of_mul_eq_one (ofAdd (0, -∑ j : ι, Finsupp.single j (1 : ℤ)))
      (by rw [← ofAdd_add]; simp)
  have hsurj : ∀ y : Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)),
      ∃ n : ℕ, y * f (ofAdd w₀) ^ n ∈ Set.range f := by
    intro y; obtain ⟨⟨p, q⟩, rfl⟩ := ofAdd.surjective y
    let n : ℕ := ∑ j : ι, (q j).natAbs
    have hqn : ∀ j : ι, 0 ≤ q j + (n : ℤ) := fun j ↦ by
      have hj : (q j).natAbs ≤ n :=
        Finset.single_le_sum (f := fun k ↦ (q k).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
      have habs : -((q j).natAbs : ℤ) ≤ q j := neg_le_of_abs_le (Int.abs_eq_natAbs (q j)).le
      omega
    let x : (α ⊕ ι) →₀ ℕ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm
      (p, Finsupp.equivFunOnFinite.symm fun j ↦ (q j + n).toNat)
    refine ⟨n, ofAdd x, toAdd.injective ?_⟩
    rw [hw₀, ← ofAdd_nsmul, ← ofAdd_add, toAdd_ofAdd]
    change mixedFinsuppEmbed α ι x = (p, q) + n • (0, ∑ j : ι, Finsupp.single j (1 : ℤ))
    refine Prod.ext (by simp [x, mixedFinsuppEmbed]) (Finsupp.ext fun j ↦ ?_)
    have hsum1 : (∑ k : ι, Finsupp.single k (1 : ℤ)) j = 1 := by
      rw [← Finsupp.coeFnAddHom_apply, map_sum, Finset.sum_apply]; simp [Finsupp.single_apply]
    have hxj : (mixedFinsuppEmbed α ι x).2 j = ((q j + n).toNat : ℤ) := by
      simp [x, mixedFinsuppEmbed]
    rw [hxj, Int.toNat_of_nonneg (hqn j)]
    change q j + (n : ℤ) = (q + n • ∑ k : ι, Finsupp.single k (1 : ℤ)) j
    rw [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, hsum1, nsmul_one]
  let _ : Algebra (MonoidAlgebra R (Multiplicative ((α ⊕ ι) →₀ ℕ)))
      (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))) :=
    (MonoidAlgebra.mapDomainRingHom R f).toAlgebra
  have _ : IsLocalization.Away (MonoidAlgebra.single (ofAdd w₀) (1 : R))
      (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))) :=
    TauCeti.MonoidAlgebra.isLocalization_away_mapDomainRingHom R f
      (fun a b hab ↦ toAdd.injective (mixedFinsuppEmbed_injective α ι (by simpa [f] using hab)))
      (ofAdd w₀) hunit hsurj
  have hufd_poly : UniqueFactorizationMonoid
      (MonoidAlgebra R (Multiplicative ((α ⊕ ι) →₀ ℕ))) :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R ((α ⊕ ι) →₀ ℕ)).toMulEquiv
      |>.uniqueFactorizationMonoid
        (inferInstanceAs (UniqueFactorizationMonoid (MvPolynomial (α ⊕ ι) R)))
  exact UniqueFactorizationMonoid.of_isLocalization
    (Submonoid.powers (MonoidAlgebra.single (ofAdd w₀) (1 : R)))
    (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ))))

/-- **Factoriality of regular affine toric coordinate rings**: for any regular cone `σ`,
`affineCoordinateRing hi σ` is a unique factorization domain. -/
theorem IsRegularCone.uniqueFactorizationMonoid_affineCoordinateRing
    {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    UniqueFactorizationMonoid (affineCoordinateRing hi σ) := by
  obtain ⟨e⟩ := hσ.nonempty_dualSemigroup_addEquiv hi
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  have hufd := uniqueFactorizationMonoid_monoidAlgebra_finsupp_prod ℂ (ToricRay σ)
    (Fin (Module.finrank ℤ N - Nat.card (ToricRay σ)))
  exact (MonoidAlgebra.domCongr ℂ ℂ e.symm.toMultiplicative).toMulEquiv.uniqueFactorizationMonoid
    hufd

end AffineUnitsAndUFD

section AffinePicardTrivial

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **Picard triviality on regular affine toric charts**: for any regular cone `σ`,
`LineBundleClass (affineToricScheme hi σ)` is a subsingleton. -/
theorem IsRegularCone.subsingleton_lineBundleClass_affineToricScheme
    {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    Subsingleton (LineBundleClass (affineToricScheme hi σ)) := by
  let _ : IsDomain (affineCoordinateRing hi σ) := isDomain_affineCoordinateRing hi σ
  have _ : UniqueFactorizationMonoid (affineCoordinateRing hi σ) :=
    IsRegularCone.uniqueFactorizationMonoid_affineCoordinateRing hi hσ
  exact LineBundleClass.subsingleton_spec_of_isGCDMonoid (affineCoordinateRing hi σ)

/-- Every invertible sheaf on a regular affine toric chart is isomorphic to the structure sheaf. -/
theorem IsRegularCone.nonempty_iso_unit_of_invertibleSheaf
    {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (L : InvertibleSheaf (affineToricScheme hi σ)) :
    Nonempty (L.obj ≅ 𝟙_ (affineToricScheme hi σ).Modules) := by
  have _ := IsRegularCone.subsingleton_lineBundleClass_affineToricScheme hi hσ
  exact LineBundleClass.mk_eq_one_iff.mp (Subsingleton.elim _ _)

end AffinePicardTrivial

/-! ### 2. Toric Line Bundles and the Smooth Toric Picard Isomorphism -/

section SupportAndDivisorBundles

universe u v

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Small indexing type for the finite cone open cover of `Φ.algebraicRealization`. -/
noncomputable abbrev coneIndex (Φ : Fan i) : Type u :=
  ULift.{u} (Fin (Nat.card Φ.cones))

/-- Equivalence between `coneIndex Φ` and `Φ.cones`. -/
noncomputable def coneIndexEquiv (Φ : Fan i) : coneIndex Φ ≃ Φ.cones :=
  Equiv.ulift.trans (Finite.equivFin Φ.cones).symm

/-- The open subset `U_σ = range(affineToricChartι σ)` in `Φ.algebraicRealization`. -/
noncomputable abbrev chartOpen (Φ : Fan i) (σ : Φ.cones) : Φ.algebraicRealization.Opens :=
  (Φ.affineToricChartι σ).opensRange

/-- Definitional unfolding of `chartOpen Φ σ`. -/
theorem chartOpen_def (Φ : Fan i) (σ : Φ.cones) :
    chartOpen Φ σ = (Φ.affineToricChartι σ).opensRange := (rfl)

/-- Intersection of two chart opens is the chart open of the intersection cone. -/
@[simp, grind =]
theorem chartOpen_inf (Φ : Fan i) (σ τ : Φ.cones) :
    chartOpen Φ σ ⊓ chartOpen Φ τ = chartOpen Φ (σ ⊓ τ) := by
  ext x
  exact Set.ext_iff.mp (Φ.range_affineToricChartι_inter_range_affineToricChartι σ τ) x

/-- Containment of cones implies inclusion of their chart opens. -/
theorem chartOpen_mono (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) :
    chartOpen Φ τ ≤ chartOpen Φ σ := by
  rintro x ⟨y, rfl⟩
  exact ⟨faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 h) y, by
    rw [← Scheme.Hom.comp_apply, Fan.faceAffineToricSchemeMap_comp_affineToricChartι]⟩

/-- The indexed family of chart opens covering `Φ.algebraicRealization`. -/
noncomputable abbrev chartOpenFamily (Φ : Fan i) :
    coneIndex Φ → Φ.algebraicRealization.Opens :=
  fun k ↦ chartOpen Φ (coneIndexEquiv Φ k)

/-- The cone chart opens cover `Φ.algebraicRealization`. -/
theorem isOpenCover_chartOpenFamily (Φ : Fan i) :
    IsOpenCover (chartOpenFamily Φ) :=
  IsOpenCover.mk <| top_unique fun x _ ↦ by
    obtain ⟨σ, y, rfl⟩ := Φ.exists_affineToricChartι_apply_eq x
    exact Opens.mem_iSup.mpr ⟨(coneIndexEquiv Φ).symm σ, by
      change Φ.affineToricChartι σ y ∈ chartOpen Φ (coneIndexEquiv Φ ((coneIndexEquiv Φ).symm σ))
      rw [Equiv.apply_symm_apply]; exact ⟨y, rfl⟩⟩

/-- Ring isomorphism `affineCoordinateRing Φ.lattice σ.1 ≃+* Γ(X_Φ, chartOpen Φ σ)`. -/
@[expose]
noncomputable def chartSectionsIso (Φ : Fan i) (σ : Φ.cones) :
    CommRingCat.of (affineCoordinateRing Φ.lattice σ.1) ≅
      Γ(Φ.algebraicRealization, chartOpen Φ σ) :=
  (Scheme.ΓSpecIso (CommRingCat.of (affineCoordinateRing Φ.lattice σ.1))).symm ≪≫
    ((Φ.affineToricChartι σ).appIso ⊤).symm ≪≫
    Φ.algebraicRealization.presheaf.mapIso
      (eqToIso (Scheme.Hom.image_top_eq_opensRange (Φ.affineToricChartι σ)).symm).op

/-- Definitional unfolding of `chartSectionsIso`. -/
theorem chartSectionsIso_def (Φ : Fan i) (σ : Φ.cones) :
    chartSectionsIso Φ σ =
      (Scheme.ΓSpecIso (CommRingCat.of (affineCoordinateRing Φ.lattice σ.1))).symm ≪≫
        ((Φ.affineToricChartι σ).appIso ⊤).symm ≪≫
        Φ.algebraicRealization.presheaf.mapIso
          (eqToIso (Scheme.Hom.image_top_eq_opensRange (Φ.affineToricChartι σ)).symm).op := rfl

/-- Naturality of `chartSectionsIso` with respect to face inclusions `τ ≤ σ`. -/
theorem chartSectionsIso_naturality (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) :
    (chartSectionsIso Φ σ).hom ≫
        Φ.algebraicRealization.presheaf.map (homOfLE (chartOpen_mono Φ h)).op =
      CommRingCat.ofHom
          (faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 h)).toRingHom ≫
        (chartSectionsIso Φ τ).hom := by
  let f := faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 h)
  have hcomp : f ≫ Φ.affineToricChartι σ = Φ.affineToricChartι τ :=
    Fan.faceAffineToricSchemeMap_comp_affineToricChartι _
  have hspec : f = Spec.map (CommRingCat.ofHom
      (faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 h)).toRingHom) :=
    faceAffineToricSchemeMap_def _ _
  have h1 : (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv ≫ f.appTop =
      CommRingCat.ofHom
          (faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 h)).toRingHom ≫
        (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice τ.1))).inv := by
    rw [hspec, ← Scheme.ΓSpecIso_inv_naturality]
  let ιτ := Φ.affineToricChartι τ
  let ισ := Φ.affineToricChartι σ
  let eτ := Φ.algebraicRealization.presheaf.mapIso
    (eqToIso (Scheme.Hom.image_top_eq_opensRange ιτ).symm).op
  let eσ := Φ.algebraicRealization.presheaf.mapIso
    (eqToIso (Scheme.Hom.image_top_eq_opensRange ισ).symm).op
  have hpost : (chartSectionsIso Φ τ).hom ≫ eτ.inv ≫ (ιτ.appIso ⊤).hom =
      (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice τ.1))).inv := by
    change ((Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice τ.1))).inv ≫
        (ιτ.appIso ⊤).inv ≫ eτ.hom) ≫ eτ.inv ≫ (ιτ.appIso ⊤).hom = _
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (eτ.inv ≫ (ιτ.appIso ⊤).hom)).mp
  rw [Category.assoc, Category.assoc, hpost, ← h1]
  change ((Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv ≫
      (ισ.appIso ⊤).inv ≫ eσ.hom) ≫ _ = _
  simp only [Category.assoc]
  have hle : ιτ ''ᵁ ⊤ ≤ ισ ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.image_top_eq_opensRange]
    exact chartOpen_mono Φ h
  have hmap : eσ.hom ≫ Φ.algebraicRealization.presheaf.map (homOfLE (chartOpen_mono Φ h)).op ≫
      eτ.inv = Φ.algebraicRealization.presheaf.map (homOfLE hle).op := by
    dsimp [eσ, eτ]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  rw [← Category.assoc (Φ.algebraicRealization.presheaf.map (homOfLE (chartOpen_mono Φ h)).op),
    ← Category.assoc eσ.hom, hmap]
  suffices hmid : (ισ.appIso ⊤).inv ≫
      Φ.algebraicRealization.presheaf.map (homOfLE hle).op ≫ (ιτ.appIso ⊤).hom = f.appTop by
    rw [← Category.assoc (ισ.appIso ⊤).inv, Category.assoc (ισ.appIso ⊤).inv, hmid]
  apply (cancel_epi (ισ.appIso ⊤).hom).mp
  rw [Iso.hom_inv_id_assoc]
  have hLHS : Φ.algebraicRealization.presheaf.map (homOfLE hle).op ≫ (ιτ.appIso ⊤).hom =
      ιτ.appLE (ισ ''ᵁ ⊤) ⊤ (by
        intro x _
        have : ιτ x ∈ ιτ ''ᵁ ⊤ := ⟨x, trivial, rfl⟩
        exact hle this) := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  have hRHS : (ισ.appIso ⊤).hom ≫ f.appTop =
      (f ≫ ισ).appLE (ισ ''ᵁ ⊤) ⊤ (fun x _ ↦ ⟨f x, trivial, rfl⟩) := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE f ισ (ισ ''ᵁ ⊤) ⊤ (f ⁻¹ᵁ ⊤) _ le_rfl).trans
      (by congr 1)
  rw [hLHS, hRHS]
  congr 1
  exact hcomp.symm

/-- The unit `χ^m` on `chartOpen Φ σ` when `m` vanishes on `σ`. -/
@[expose]
noncomputable def chartCharacterUnit (Φ : Fan i) (σ : Φ.cones) {m : N →+ ℤ}
    (hm : ∀ x ∈ σ.1, Φ.lattice.realCharacter m x = 0) :
    Γ(Φ.algebraicRealization, chartOpen Φ σ)ˣ :=
  Units.map (chartSectionsIso Φ σ).hom.hom.toMonoidHom
    { val := MonoidAlgebra.single
        (ofAdd (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun x hx ↦ (hm x hx).ge⟩ :
          dualSemigroup Φ.lattice σ.1)) 1
      inv := MonoidAlgebra.single
        (ofAdd (⟨-m, (mem_dualSemigroup Φ.lattice (-m)).mpr fun x hx ↦ by
          rw [map_neg, LinearMap.neg_apply, hm x hx, neg_zero]⟩ :
          dualSemigroup Φ.lattice σ.1)) 1
      val_inv := by
        rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
        have h0 : (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun x hx ↦ (hm x hx).ge⟩ :
            dualSemigroup Φ.lattice σ.1) +
            ⟨-m, (mem_dualSemigroup Φ.lattice (-m)).mpr fun x hx ↦ by
              rw [map_neg, LinearMap.neg_apply, hm x hx, neg_zero]⟩ = 0 :=
          Subtype.ext (add_neg_cancel m)
        rw [h0, ofAdd_zero, ← MonoidAlgebra.one_def]
      inv_val := by
        rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
        have h0 : (⟨-m, (mem_dualSemigroup Φ.lattice (-m)).mpr fun x hx ↦ by
              rw [map_neg, LinearMap.neg_apply, hm x hx, neg_zero]⟩ :
            dualSemigroup Φ.lattice σ.1) +
            ⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun x hx ↦ (hm x hx).ge⟩ = 0 :=
          Subtype.ext (neg_add_cancel m)
        rw [h0, ofAdd_zero, ← MonoidAlgebra.one_def] }

/-- Underlying section of `chartCharacterUnit`. -/
@[simp]
theorem coe_chartCharacterUnit (Φ : Fan i) (σ : Φ.cones) {m : N →+ ℤ}
    (hm : ∀ x ∈ σ.1, Φ.lattice.realCharacter m x = 0) :
    (chartCharacterUnit Φ σ hm : Γ(Φ.algebraicRealization, chartOpen Φ σ)) =
      (chartSectionsIso Φ σ).hom
        (MonoidAlgebra.single
          (ofAdd (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun x hx ↦ (hm x hx).ge⟩ :
            dualSemigroup Φ.lattice σ.1)) (1 : ℂ)) := rfl

/-- `chartCharacterUnit` sends `0` to `1`. -/
@[simp]
theorem chartCharacterUnit_zero (Φ : Fan i) (σ : Φ.cones) :
    chartCharacterUnit Φ σ (m := 0) (fun _ _ ↦ by simp) = 1 := by
  apply Units.ext
  change (chartSectionsIso Φ σ).hom (MonoidAlgebra.single (ofAdd 0) (1 : ℂ)) = 1
  rw [ofAdd_zero, ← MonoidAlgebra.one_def, map_one]

/-- `chartCharacterUnit` sends addition of characters to multiplication of units. -/
@[simp]
theorem chartCharacterUnit_add (Φ : Fan i) (σ : Φ.cones) {m₁ m₂ : N →+ ℤ}
    (hm₁ : ∀ x ∈ σ.1, Φ.lattice.realCharacter m₁ x = 0)
    (hm₂ : ∀ x ∈ σ.1, Φ.lattice.realCharacter m₂ x = 0) :
    chartCharacterUnit Φ σ (m := m₁ + m₂)
        (fun x hx ↦ by rw [map_add, LinearMap.add_apply, hm₁ x hx, hm₂ x hx, add_zero]) =
      chartCharacterUnit Φ σ hm₁ * chartCharacterUnit Φ σ hm₂ := by
  apply Units.ext
  change (chartSectionsIso Φ σ).hom (MonoidAlgebra.single _ (1 : ℂ)) =
    (chartSectionsIso Φ σ).hom (MonoidAlgebra.single _ (1 : ℂ)) *
      (chartSectionsIso Φ σ).hom (MonoidAlgebra.single _ (1 : ℂ))
  rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]; rfl

/-- Restriction of `chartCharacterUnit` along a face inclusion `τ ≤ σ`. -/
theorem resUnits_chartCharacterUnit (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) {m : N →+ ℤ}
    (hm : ∀ x ∈ σ.1, Φ.lattice.realCharacter m x = 0) :
    Scheme.resUnits (chartOpen_mono Φ h) (chartCharacterUnit Φ σ hm) =
      chartCharacterUnit Φ τ (fun x hx ↦ hm x (h hx)) := by
  apply Units.ext
  rw [Scheme.resUnits_coe]
  have hnat := ConcreteCategory.congr_hom (chartSectionsIso_naturality Φ h)
    (MonoidAlgebra.single
      (ofAdd (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun x hx ↦ (hm x hx).ge⟩ :
        dualSemigroup Φ.lattice σ.1)) (1 : ℂ))
  simpa [chartCharacterUnit, faceAffineCoordinateRingMap_single] using hnat

/-- Choice of local character `m_σ` representing a support function `ψ` on a cone `σ`. -/
noncomputable def supportCharacter (Φ : Fan i) (ψ : SupportFunction Φ) (σ : Φ.cones) :
    N →+ ℤ :=
  (ψ.exists_character σ.1 σ.2).choose

theorem supportCharacter_spec (Φ : Fan i) (ψ : SupportFunction Φ) (σ : Φ.cones)
    {x : V} (hx : x ∈ σ.1) :
    ψ ⟨x, Φ.subset_support σ.2 hx⟩ = Φ.lattice.realCharacter (supportCharacter Φ ψ σ) x :=
  (ψ.exists_character σ.1 σ.2).choose_spec x hx

/-- On any overlap `σ ⊓ τ`, the difference `m_τ - m_σ` of local characters of `ψ` vanishes on
`σ ⊓ τ`. -/
theorem sub_supportCharacter_zero_on_inf (Φ : Fan i) (ψ : SupportFunction Φ)
    (σ τ : Φ.cones) (x : V) (hx : x ∈ (σ ⊓ τ).1) :
    Φ.lattice.realCharacter (supportCharacter Φ ψ τ - supportCharacter Φ ψ σ) x = 0 := by
  rw [map_sub, LinearMap.sub_apply, ← supportCharacter_spec Φ ψ τ hx.2,
    ← supportCharacter_spec Φ ψ σ hx.1, sub_self]

/-- Helper constructing a `UnitOneCocycle` from local characters agreeing on overlaps. -/
@[expose]
noncomputable def characterCocycle (Φ : Fan i) (m : Φ.cones → (N →+ ℤ))
    (hm : ∀ (σ τ : Φ.cones) (x : V), x ∈ (σ ⊓ τ).1 →
      Φ.lattice.realCharacter (m τ - m σ) x = 0) :
    UnitOneCocycle (chartOpenFamily Φ) :=
  ⟨fun k l ↦
    Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _))
      (chartCharacterUnit Φ (coneIndexEquiv Φ k ⊓ coneIndexEquiv Φ l)
        (hm (coneIndexEquiv Φ k) (coneIndexEquiv Φ l))),
    (mem_unitOneCocycleSubgroup_iff (chartOpenFamily Φ)).mpr fun a b c ↦ by
      let σ := coneIndexEquiv Φ a
      let τ := coneIndexEquiv Φ b
      let υ := coneIndexEquiv Φ c
      let ω : Φ.cones := (σ ⊓ τ) ⊓ υ
      have hω_ac : ω ≤ σ ⊓ υ := inf_le_inf_right υ inf_le_left
      have hω_ab : ω ≤ σ ⊓ τ := inf_le_left
      have hω_bc : ω ≤ τ ⊓ υ := inf_le_inf_right υ inf_le_right
      have hopen : (chartOpenFamily Φ a ⊓ chartOpenFamily Φ b) ⊓ chartOpenFamily Φ c =
          chartOpen Φ ω := by
        change (chartOpen Φ σ ⊓ chartOpen Φ τ) ⊓ chartOpen Φ υ = chartOpen Φ ((σ ⊓ τ) ⊓ υ)
        rw [chartOpen_inf, chartOpen_inf]
      have hres (κ : Φ.cones) (hωκ : ω ≤ κ) (hU : (chartOpenFamily Φ a ⊓ chartOpenFamily Φ b) ⊓
          chartOpenFamily Φ c ≤ chartOpen Φ κ) {n : N →+ ℤ}
          (hn : ∀ x ∈ κ.1, Φ.lattice.realCharacter n x = 0) :
          Scheme.resUnits hU (chartCharacterUnit Φ κ hn) =
            Scheme.resUnits (le_of_eq hopen)
              (chartCharacterUnit Φ ω (fun x hx ↦ hn x (hωκ hx))) := by
        rw [← resUnits_chartCharacterUnit Φ hωκ hn, Scheme.resUnits_resUnits]
      rw [Scheme.resUnits_resUnits, Scheme.resUnits_resUnits, Scheme.resUnits_resUnits,
        hres (σ ⊓ υ) hω_ac _ _, hres (σ ⊓ τ) hω_ab _ _, hres (τ ⊓ υ) hω_bc _ _, ← map_mul,
        ← chartCharacterUnit_add]
      congr 2
      abel⟩

/-- Evaluation of `characterCocycle` on an index pair `(k, l)`. -/
@[simp]
theorem characterCocycle_apply (Φ : Fan i) (m : Φ.cones → (N →+ ℤ))
    (hm : ∀ (σ τ : Φ.cones) (x : V), x ∈ (σ ⊓ τ).1 →
      Φ.lattice.realCharacter (m τ - m σ) x = 0) (k l : coneIndex Φ) :
    (characterCocycle Φ m hm).1 k l =
      Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _))
        (chartCharacterUnit Φ (coneIndexEquiv Φ k ⊓ coneIndexEquiv Φ l)
          (hm (coneIndexEquiv Φ k) (coneIndexEquiv Φ l))) := rfl

/-- The Čech `1`-cocycle on `chartOpenFamily Φ` attached to an integral support function `ψ`,
with transition `χ^{m_τ - m_σ}` on `U_σ ∩ U_τ = U_{σ ⊓ τ}`. -/
@[expose]
noncomputable def supportCocycle (Φ : Fan i) (ψ : SupportFunction Φ) :
    UnitOneCocycle (chartOpenFamily Φ) :=
  characterCocycle Φ (supportCharacter Φ ψ) (sub_supportCharacter_zero_on_inf Φ ψ)

/-- The invertible sheaf `𝒪_{X_Φ}(ψ)` on `Φ.algebraicRealization` associated with an integral
support function `ψ : SupportFunction Φ`, glued on the affine toric chart cover with transition
monomials `χ^{m_τ - m_σ}`. -/
@[expose]
noncomputable def supportLineBundle (Φ : Fan i) (ψ : SupportFunction Φ) :
    InvertibleSheaf Φ.algebraicRealization :=
  gluedInvertibleSheaf (chartOpenFamily Φ) (isOpenCover_chartOpenFamily Φ) (supportCocycle Φ ψ)

/-- Definitional unfolding of `supportLineBundle Φ ψ`. -/
theorem supportLineBundle_def (Φ : Fan i) (ψ : SupportFunction Φ) :
    supportLineBundle Φ ψ =
      gluedInvertibleSheaf (chartOpenFamily Φ) (isOpenCover_chartOpenFamily Φ)
        (supportCocycle Φ ψ) := rfl

/-- The invertible sheaf `𝒪_{X_Φ}(D)` on `Φ.algebraicRealization` associated with a torus-invariant
Weil divisor `D : Φ.Ray →₀ ℤ` on a regular fan `Φ`. -/
noncomputable def divisorLineBundle (Φ : Fan i) (hreg : Φ.IsRegular) (D : Φ.Ray →₀ ℤ) :
    InvertibleSheaf Φ.algebraicRealization :=
  supportLineBundle Φ ((Φ.supportFunctionEquivDivisor hreg).symm D)

/-- Definitional unfolding of `divisorLineBundle Φ hreg D`. -/
theorem divisorLineBundle_def (Φ : Fan i) (hreg : Φ.IsRegular) (D : Φ.Ray →₀ ℤ) :
    divisorLineBundle Φ hreg D =
      supportLineBundle Φ ((Φ.supportFunctionEquivDivisor hreg).symm D) := (rfl)

/-- For any choice of local characters `m : Φ.cones → (N →+ ℤ)` agreeing with `ψ` on every cone,
the cocycle `χ^{m_τ - m_σ}` is cohomologous to `supportCocycle Φ ψ`. -/
theorem isUnitCohomologous_supportCocycle_of_eq (Φ : Fan i) (ψ : SupportFunction Φ)
    (m : Φ.cones → (N →+ ℤ))
    (hm : ∀ (σ : Φ.cones) (x : V) (hx : x ∈ σ.1),
      ψ ⟨x, Φ.subset_support σ.2 hx⟩ = Φ.lattice.realCharacter (m σ) x)
    (g : UnitOneCocycle (chartOpenFamily Φ))
    (hg : ∀ a b, g.1 a b = Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _))
      (chartCharacterUnit Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)
        (m := m (coneIndexEquiv Φ b) - m (coneIndexEquiv Φ a))
        (fun x hx ↦ by
          rw [map_sub, LinearMap.sub_apply,
            ← hm (coneIndexEquiv Φ b) x hx.2, ← hm (coneIndexEquiv Φ a) x hx.1, sub_self]))) :
    IsUnitCohomologous (chartOpenFamily Φ) (supportCocycle Φ ψ) g := by
  have hdiff (σ : Φ.cones) (x : V) (hx : x ∈ σ.1) :
      Φ.lattice.realCharacter (m σ - supportCharacter Φ ψ σ) x = 0 := by
    rw [map_sub, LinearMap.sub_apply, ← supportCharacter_spec Φ ψ σ hx, ← hm σ x hx, sub_self]
  rw [isUnitCohomologous_iff]
  refine ⟨fun a ↦ chartCharacterUnit Φ (coneIndexEquiv Φ a) (hdiff (coneIndexEquiv Φ a)),
    fun a b ↦ ?_⟩
  let σ := coneIndexEquiv Φ a
  let τ := coneIndexEquiv Φ b
  rw [hg a b]
  change Scheme.resUnits _ (chartCharacterUnit Φ σ (hdiff σ)) * _ =
    _ * Scheme.resUnits _ (chartCharacterUnit Φ τ (hdiff τ))
  have hresL : Scheme.resUnits (inf_le_left : chartOpen Φ σ ⊓ chartOpen Φ τ ≤ chartOpen Φ σ)
      (chartCharacterUnit Φ σ (hdiff σ)) =
      Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))
        (chartCharacterUnit Φ (σ ⊓ τ)
          (fun x hx ↦ hdiff σ x hx.1)) := by
    rw [← resUnits_chartCharacterUnit Φ (inf_le_left : σ ⊓ τ ≤ σ) (hdiff σ),
      Scheme.resUnits_resUnits]
  have hresR : Scheme.resUnits (inf_le_right : chartOpen Φ σ ⊓ chartOpen Φ τ ≤ chartOpen Φ τ)
      (chartCharacterUnit Φ τ (hdiff τ)) =
      Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))
        (chartCharacterUnit Φ (σ ⊓ τ)
          (fun x hx ↦ hdiff τ x hx.2)) := by
    rw [← resUnits_chartCharacterUnit Φ (inf_le_right : σ ⊓ τ ≤ τ) (hdiff τ),
      Scheme.resUnits_resUnits]
  have hsup : (supportCocycle Φ ψ).1 a b =
      Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))
        (chartCharacterUnit Φ (σ ⊓ τ) (sub_supportCharacter_zero_on_inf Φ ψ σ τ)) := rfl
  rw [hresL, hresR, hsup, ← (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))).map_mul,
    ← (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))).map_mul]
  refine congrArg (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))) ?_
  rw [← chartCharacterUnit_add, ← chartCharacterUnit_add]
  apply Units.ext
  have hmeq : (m σ - supportCharacter Φ ψ σ) + (m τ - m σ) =
      (supportCharacter Φ ψ τ - supportCharacter Φ ψ σ) + (m τ - supportCharacter Φ ψ τ) := by
    abel
  exact congrArg (fun d ↦ (chartSectionsIso Φ (σ ⊓ τ)).hom
    (MonoidAlgebra.single (ofAdd d) (1 : ℂ))) (Subtype.ext hmeq)

/-- For the zero support function, `supportLineBundle Φ 0` is isomorphic to the structure sheaf. -/
theorem supportLineBundle_zero_iso (Φ : Fan i) :
    Nonempty ((supportLineBundle Φ 0).obj ≅ 𝟙_ Φ.algebraicRealization.Modules) := by
  have hcoh : IsUnitCohomologous (chartOpenFamily Φ) (supportCocycle Φ 0) 1 :=
    isUnitCohomologous_supportCocycle_of_eq Φ 0 (fun _ ↦ 0) (fun _ _ _ ↦ by simp) 1 fun a b ↦ by
      change (1 : Γ(Φ.algebraicRealization, chartOpenFamily Φ a ⊓ chartOpenFamily Φ b)ˣ) = _
      have h1 : chartCharacterUnit Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)
          (m := (0 : N →+ ℤ) - 0) (fun _ _ ↦ by simp) = 1 := by
        convert chartCharacterUnit_zero Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)
        exact sub_self 0
      rw [h1, map_one]
  obtain ⟨e⟩ := (nonempty_iso_gluedInvertibleSheaf_iff (chartOpenFamily Φ)
    (isOpenCover_chartOpenFamily Φ) (supportCocycle Φ 0) 1).mpr hcoh
  exact ⟨e ≪≫ gluedInvertibleSheafOneIso (chartOpenFamily Φ) (isOpenCover_chartOpenFamily Φ)⟩

/-- `supportLineBundle` is multiplicative: `𝒪(ψ₁ + ψ₂) ≅ 𝒪(ψ₁) ⊗ 𝒪(ψ₂)`. -/
theorem supportLineBundle_add_iso (Φ : Fan i) (ψ₁ ψ₂ : SupportFunction Φ) :
    Nonempty ((supportLineBundle Φ (ψ₁ + ψ₂)).obj ≅
      (InvertibleSheaf.tensorProduct (supportLineBundle Φ ψ₁) (supportLineBundle Φ ψ₂)).obj) := by
  have hcoh : IsUnitCohomologous (chartOpenFamily Φ) (supportCocycle Φ (ψ₁ + ψ₂))
      (supportCocycle Φ ψ₁ * supportCocycle Φ ψ₂) :=
    isUnitCohomologous_supportCocycle_of_eq Φ (ψ₁ + ψ₂)
      (fun σ ↦ supportCharacter Φ ψ₁ σ + supportCharacter Φ ψ₂ σ)
      (fun σ x hx ↦ by
        rw [SupportFunction.add_apply, map_add, LinearMap.add_apply,
          supportCharacter_spec Φ ψ₁ σ hx, supportCharacter_spec Φ ψ₂ σ hx])
      (supportCocycle Φ ψ₁ * supportCocycle Φ ψ₂)
      fun a b ↦ by
        change (supportCocycle Φ ψ₁).1 a b * (supportCocycle Φ ψ₂).1 a b = _
        change Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _)) (chartCharacterUnit Φ _ _) *
            Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _)) (chartCharacterUnit Φ _ _) = _
        rw [← (Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _))).map_mul]
        refine congrArg (Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _))) ?_
        rw [← chartCharacterUnit_add]
        apply Units.ext
        have hmeq :
            (supportCharacter Φ ψ₁ (coneIndexEquiv Φ b) -
              supportCharacter Φ ψ₁ (coneIndexEquiv Φ a)) +
            (supportCharacter Φ ψ₂ (coneIndexEquiv Φ b) -
              supportCharacter Φ ψ₂ (coneIndexEquiv Φ a)) =
            (supportCharacter Φ ψ₁ (coneIndexEquiv Φ b) +
              supportCharacter Φ ψ₂ (coneIndexEquiv Φ b)) -
            (supportCharacter Φ ψ₁ (coneIndexEquiv Φ a) +
              supportCharacter Φ ψ₂ (coneIndexEquiv Φ a)) := by abel
        exact congrArg (fun d ↦ (chartSectionsIso Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)).hom
          (MonoidAlgebra.single (ofAdd d) (1 : ℂ))) (Subtype.ext hmeq)
  obtain ⟨e⟩ := (nonempty_iso_gluedInvertibleSheaf_iff (chartOpenFamily Φ)
    (isOpenCover_chartOpenFamily Φ) (supportCocycle Φ (ψ₁ + ψ₂))
    (supportCocycle Φ ψ₁ * supportCocycle Φ ψ₂)).mpr hcoh
  exact ⟨e ≪≫ (gluedInvertibleSheafTensorIso (chartOpenFamily Φ) (isOpenCover_chartOpenFamily Φ)
    (supportCocycle Φ ψ₁) (supportCocycle Φ ψ₂)).symm⟩

/-- The line bundle of a global character support function `Φ.ofCharacter m` is trivial. -/
theorem supportLineBundle_ofCharacter_iso (Φ : Fan i) (m : N →+ ℤ) :
    Nonempty ((supportLineBundle Φ (Φ.ofCharacter m)).obj ≅
      𝟙_ Φ.algebraicRealization.Modules) := by
  have hcoh : IsUnitCohomologous (chartOpenFamily Φ) (supportCocycle Φ (Φ.ofCharacter m)) 1 :=
    isUnitCohomologous_supportCocycle_of_eq Φ (Φ.ofCharacter m) (fun _ ↦ -m)
      (fun _ _ _ ↦ by simp) 1 fun a b ↦ by
      change (1 : Γ(Φ.algebraicRealization, chartOpenFamily Φ a ⊓ chartOpenFamily Φ b)ˣ) = _
      have h1 : chartCharacterUnit Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)
          (m := -m - -m) (fun _ _ ↦ by simp) = 1 := by
        convert chartCharacterUnit_zero Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)
        exact sub_self (-m)
      rw [h1, map_one]
  obtain ⟨e⟩ := (nonempty_iso_gluedInvertibleSheaf_iff (chartOpenFamily Φ)
    (isOpenCover_chartOpenFamily Φ) (supportCocycle Φ (Φ.ofCharacter m)) 1).mpr hcoh
  exact ⟨e ≪≫ gluedInvertibleSheafOneIso (chartOpenFamily Φ) (isOpenCover_chartOpenFamily Φ)⟩

/-- On a regular fan, `divisorLineBundle Φ hreg 0` is isomorphic to `𝒪_{X_Φ}`. -/
theorem divisorLineBundle_zero (Φ : Fan i) (hreg : Φ.IsRegular) :
    Nonempty ((divisorLineBundle Φ hreg 0).obj ≅ 𝟙_ Φ.algebraicRealization.Modules) := by
  rw [divisorLineBundle_def, map_zero]
  exact supportLineBundle_zero_iso Φ

/-- On a regular fan, `divisorLineBundle Φ hreg (D₁ + D₂) ≅ 𝒪(D₁) ⊗ 𝒪(D₂)`. -/
theorem divisorLineBundle_add (Φ : Fan i) (hreg : Φ.IsRegular) (D₁ D₂ : Φ.Ray →₀ ℤ) :
    Nonempty ((divisorLineBundle Φ hreg (D₁ + D₂)).obj ≅
      (InvertibleSheaf.tensorProduct (divisorLineBundle Φ hreg D₁)
        (divisorLineBundle Φ hreg D₂)).obj) := by
  rw [divisorLineBundle_def, map_add]
  exact supportLineBundle_add_iso Φ _ _

/-- On a regular fan, the line bundle of every principal character divisor `div(χ^m)` is trivial. -/
theorem divisorLineBundle_principal_iso (Φ : Fan i) (hreg : Φ.IsRegular) (m : N →+ ℤ) :
    Nonempty ((divisorLineBundle Φ hreg (Φ.principalDivisorHom m)).obj ≅
      𝟙_ Φ.algebraicRealization.Modules) := by
  have heq : (Φ.supportFunctionEquivDivisor hreg).symm (Φ.principalDivisorHom m) =
      Φ.ofCharacter m := by
    apply (Φ.supportFunctionEquivDivisor hreg).injective
    rw [AddEquiv.apply_symm_apply, Fan.supportFunctionEquivDivisor_apply,
      Fan.divisorOfSupportFunction_ofCharacter]
  rw [divisorLineBundle_def, heq]
  exact supportLineBundle_ofCharacter_iso Φ m

/-- Extracting the unique exponent character of a unit on `chartOpen Φ σ`. -/
private theorem exists_character_of_chart_unit (Φ : Fan i) (σ : Φ.cones)
    (u : Γ(Φ.algebraicRealization, chartOpen Φ σ)ˣ) :
    ∃ (m : N →+ ℤ) (hm : ∀ x ∈ σ.1, Φ.lattice.realCharacter m x = 0) (c : ℂˣ),
      (u : Γ(Φ.algebraicRealization, chartOpen Φ σ)) =
        (chartSectionsIso Φ σ).hom
          (MonoidAlgebra.single
            (ofAdd (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun x hx ↦ (hm x hx).ge⟩ :
              dualSemigroup Φ.lattice σ.1)) (c : ℂ)) := by
  let f : affineCoordinateRing Φ.lattice σ.1 := (chartSectionsIso Φ σ).inv u
  have hf : IsUnit f := (u.isUnit).map (chartSectionsIso Φ σ).inv.hom
  obtain ⟨⟨⟨m, hm⟩, c⟩, hfc, -⟩ :=
    existsUnique_single_of_isUnit_affineCoordinateRing Φ.lattice σ.1 hf
  refine ⟨m, hm, c, ?_⟩
  have hinv := congrArg (chartSectionsIso Φ σ).hom hfc
  change (chartSectionsIso Φ σ).hom ((chartSectionsIso Φ σ).inv u) = _ at hinv
  rwa [Iso.inv_hom_id_apply] at hinv

/-- Helper: pulling back a monomial unit from `U_σ` to `U_{σ₀}` (where `σ₀ = ⊥ ≤ σ`) and reading
it in `affineCoordinateRing Φ.lattice ⊥` preserves the character and scalar. -/
private theorem chartSectionsIso_inv_resUnits_single (Φ : Fan i) {σ₀ σ : Φ.cones}
    (hσ₀ : σ₀.1 = ⊥) (hσ₀σ : σ₀ ≤ σ) (u : Γ(Φ.algebraicRealization, chartOpen Φ σ)ˣ)
    {m : N →+ ℤ} (hm : ∀ x ∈ σ.1, Φ.lattice.realCharacter m x = 0) (c : ℂˣ)
    (hu : (u : Γ(Φ.algebraicRealization, chartOpen Φ σ)) =
      (chartSectionsIso Φ σ).hom
        (MonoidAlgebra.single
          (ofAdd (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun x hx ↦ (hm x hx).ge⟩ :
            dualSemigroup Φ.lattice σ.1)) (c : ℂ))) :
    (chartSectionsIso Φ σ₀).inv
        ((Scheme.resUnits (chartOpen_mono Φ hσ₀σ) u :
          Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ) :
          Γ(Φ.algebraicRealization, chartOpen Φ σ₀)) =
      MonoidAlgebra.single
        (ofAdd (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun x hx ↦ (hm x (hσ₀σ hx)).ge⟩ :
          dualSemigroup Φ.lattice σ₀.1)) (c : ℂ) := by
  have _ := hσ₀
  rw [Scheme.resUnits_coe, hu]
  have hnat := ConcreteCategory.congr_hom (chartSectionsIso_naturality Φ hσ₀σ)
    (MonoidAlgebra.single
      (ofAdd (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun y hy ↦ (hm y hy).ge⟩ :
        dualSemigroup Φ.lattice σ.1)) (c : ℂ))
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
  change (chartSectionsIso Φ σ₀).inv
    ((Φ.algebraicRealization.presheaf.map (homOfLE (chartOpen_mono Φ hσ₀σ)).op)
      ((chartSectionsIso Φ σ).hom _)) = _
  rw [hnat, Iso.hom_inv_id_apply]
  change faceAffineCoordinateRingMap Φ.lattice _ _ = _
  rw [faceAffineCoordinateRingMap_single]

/-- Every invertible sheaf `supportLineBundle Φ ψ` on a nonempty fan is trivial if and only if
`ψ` comes from a global character. -/
theorem nonempty_supportLineBundle_iso_unit_iff (Φ : Fan i) (hne : Nonempty Φ.cones)
    (ψ : SupportFunction Φ) :
    Nonempty ((supportLineBundle Φ ψ).obj ≅ 𝟙_ Φ.algebraicRealization.Modules) ↔
      ψ ∈ Φ.ofCharacterHom.range := by
  constructor
  · rintro ⟨e⟩
    have htriv : Nonempty ((gluedInvertibleSheaf (chartOpenFamily Φ)
        (isOpenCover_chartOpenFamily Φ) (supportCocycle Φ ψ)).obj ≅
        (gluedInvertibleSheaf (chartOpenFamily Φ) (isOpenCover_chartOpenFamily Φ) 1).obj) :=
      ⟨e ≪≫ (gluedInvertibleSheafOneIso (chartOpenFamily Φ) (isOpenCover_chartOpenFamily Φ)).symm⟩
    obtain ⟨u, hu⟩ := (isUnitCohomologous_iff (chartOpenFamily Φ)).mp <|
      (nonempty_iso_gluedInvertibleSheaf_iff (chartOpenFamily Φ)
        (isOpenCover_chartOpenFamily Φ) (supportCocycle Φ ψ) 1).mp htriv
    let σ₀ : Φ.cones := ⟨⊥, Φ.bot_mem hne.some.2⟩
    let k₀ : coneIndex Φ := (coneIndexEquiv Φ).symm σ₀
    have hk₀ : coneIndexEquiv Φ k₀ = σ₀ := Equiv.apply_symm_apply _ _
    have hex (a : coneIndex Φ) := exists_character_of_chart_unit Φ (coneIndexEquiv Φ a) (u a)
    choose m_u hm_u c_u hu_eq using hex
    let m_glob : N →+ ℤ := -(supportCharacter Φ ψ σ₀ + m_u k₀)
    refine ⟨m_glob, SupportFunction.ext fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
    let a : coneIndex Φ := (coneIndexEquiv Φ).symm ⟨σ, hσ⟩
    have ha : coneIndexEquiv Φ a = ⟨σ, hσ⟩ := Equiv.apply_symm_apply _ _
    have hbot_le : σ₀ ≤ ⟨σ, hσ⟩ := Subtype.coe_le_coe.1 bot_le
    have hinf : σ₀ ⊓ ⟨σ, hσ⟩ = σ₀ := inf_eq_left.mpr hbot_le
    have hrel := hu k₀ a
    simp only [Subgroup.coe_one, Pi.one_apply, mul_one] at hrel
    have hopen_eq : chartOpenFamily Φ k₀ ⊓ chartOpenFamily Φ a = chartOpen Φ σ₀ := by
      rw [chartOpen_inf, hk₀, ha, hinf]
    have heq_bot :
        Scheme.resUnits (le_of_eq hopen_eq.symm)
          (Scheme.resUnits (inf_le_left : chartOpenFamily Φ k₀ ⊓ chartOpenFamily Φ a ≤
            chartOpenFamily Φ k₀) (u k₀)) =
        Scheme.resUnits (le_of_eq hopen_eq.symm) ((supportCocycle Φ ψ).1 k₀ a) *
          Scheme.resUnits (le_of_eq hopen_eq.symm)
            (Scheme.resUnits (inf_le_right : chartOpenFamily Φ k₀ ⊓ chartOpenFamily Φ a ≤
              chartOpenFamily Φ a) (u a)) := by
      rw [← map_mul, hrel]
    have hval := congrArg (fun w : Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ ↦
      (chartSectionsIso Φ σ₀).inv (w : Γ(Φ.algebraicRealization, chartOpen Φ σ₀))) heq_bot
    have hL : (chartSectionsIso Φ σ₀).inv
        ((Scheme.resUnits (le_of_eq hopen_eq.symm)
          (Scheme.resUnits inf_le_left (u k₀)) : Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ) :
          Γ(Φ.algebraicRealization, chartOpen Φ σ₀)) =
        MonoidAlgebra.single
          (ofAdd (⟨m_u k₀, (mem_dualSemigroup Φ.lattice (m_u k₀)).mpr
            fun y hy ↦ (hm_u k₀ y (hk₀ ▸ hy)).ge⟩ : dualSemigroup Φ.lattice σ₀.1))
          (c_u k₀ : ℂ) := by
      rw [Scheme.resUnits_resUnits]
      exact chartSectionsIso_inv_resUnits_single Φ rfl (hk₀ ▸ le_rfl) (u k₀) (hm_u k₀) (c_u k₀)
        (hu_eq k₀)
    have hR2 : (chartSectionsIso Φ σ₀).inv
        ((Scheme.resUnits (le_of_eq hopen_eq.symm)
          (Scheme.resUnits inf_le_right (u a)) : Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ) :
          Γ(Φ.algebraicRealization, chartOpen Φ σ₀)) =
        MonoidAlgebra.single
          (ofAdd (⟨m_u a, (mem_dualSemigroup Φ.lattice (m_u a)).mpr
            fun y hy ↦ (hm_u a y (ha ▸ hbot_le hy)).ge⟩ : dualSemigroup Φ.lattice σ₀.1))
          (c_u a : ℂ) := by
      rw [Scheme.resUnits_resUnits]
      exact chartSectionsIso_inv_resUnits_single Φ rfl (ha ▸ hbot_le) (u a) (hm_u a) (c_u a)
        (hu_eq a)
    have hR1 : (chartSectionsIso Φ σ₀).inv
        ((Scheme.resUnits (le_of_eq hopen_eq.symm) ((supportCocycle Φ ψ).1 k₀ a) :
          Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ) :
          Γ(Φ.algebraicRealization, chartOpen Φ σ₀)) =
        MonoidAlgebra.single
          (ofAdd (⟨supportCharacter Φ ψ ⟨σ, hσ⟩ - supportCharacter Φ ψ σ₀, by
            rw [mem_dualSemigroup]; intro y hy
            have hy0 : y = 0 := hy
            simp [hy0]⟩ : dualSemigroup Φ.lattice σ₀.1)) (1 : ℂ) := by
      have hsub : σ₀ ≤ coneIndexEquiv Φ k₀ ⊓ coneIndexEquiv Φ a := by
        rw [hk₀, ha, hinf]
      have hres : Scheme.resUnits (le_of_eq hopen_eq.symm) ((supportCocycle Φ ψ).1 k₀ a) =
          chartCharacterUnit Φ σ₀ (fun y hy ↦
            sub_supportCharacter_zero_on_inf Φ ψ (coneIndexEquiv Φ k₀) (coneIndexEquiv Φ a) y
              (hsub hy)) := by
        dsimp only [supportCocycle, characterCocycle]
        rw [Scheme.resUnits_resUnits, ← resUnits_chartCharacterUnit Φ hsub]
      rw [hres]
      change (chartSectionsIso Φ σ₀).inv ((chartSectionsIso Φ σ₀).hom _) = _
      rw [Iso.hom_inv_id_apply]
      have hchar_sub :
          supportCharacter Φ ψ (coneIndexEquiv Φ a) -
            supportCharacter Φ ψ (coneIndexEquiv Φ k₀) =
          supportCharacter Φ ψ ⟨σ, hσ⟩ - supportCharacter Φ ψ σ₀ := by rw [hk₀, ha]
      exact congrArg (fun d ↦ MonoidAlgebra.single (ofAdd d) (1 : ℂ)) (Subtype.ext hchar_sub)
    rw [Units.val_mul, map_mul, hL, hR1, hR2, MonoidAlgebra.single_mul_single, one_mul,
      ← ofAdd_add] at hval
    have hmon := (MonoidAlgebra.single_inj.mp hval).resolve_right (fun h ↦ (c_u k₀).ne_zero h.1)
    have hchar_eq : m_u k₀ =
        (supportCharacter Φ ψ ⟨σ, hσ⟩ - supportCharacter Φ ψ σ₀) + m_u a := by
      simpa only [AddSubmonoid.coe_add] using congrArg Subtype.val (ofAdd.injective hmon.1)
    have hmua_zero : Φ.lattice.realCharacter (m_u a) x = 0 :=
      hm_u a x (by rw [ha]; exact hxσ)
    have hchar_eval : Φ.lattice.realCharacter (supportCharacter Φ ψ ⟨σ, hσ⟩) x =
        -Φ.lattice.realCharacter m_glob x := by
      have hdiff : supportCharacter Φ ψ ⟨σ, hσ⟩ - (-m_glob) = -m_u a := by
        dsimp only [m_glob]; rw [hchar_eq]; abel
      have h0 : Φ.lattice.realCharacter (supportCharacter Φ ψ ⟨σ, hσ⟩ - (-m_glob)) x = 0 := by
        rw [hdiff, map_neg, LinearMap.neg_apply, hmua_zero, neg_zero]
      rw [map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply, sub_eq_zero] at h0
      exact h0
    rw [Fan.ofCharacterHom_apply, Fan.ofCharacter_apply, ← hchar_eval]
    exact (supportCharacter_spec Φ ψ ⟨σ, hσ⟩ hxσ).symm
  · rintro ⟨m, rfl⟩
    rw [Fan.ofCharacterHom_apply]
    exact supportLineBundle_ofCharacter_iso Φ m

/-- On a nonempty regular fan `Φ`, `divisorLineBundle Φ hreg D` is trivial if and only if `D` is a
principal character divisor (`D ∈ Set.range Φ.principalDivisorHom`). -/
theorem nonempty_divisorLineBundle_iso_unit_iff (Φ : Fan i) (hne : Nonempty Φ.cones)
    (hreg : Φ.IsRegular) (D : Φ.Ray →₀ ℤ) :
    Nonempty ((divisorLineBundle Φ hreg D).obj ≅ 𝟙_ Φ.algebraicRealization.Modules) ↔
      D ∈ Set.range Φ.principalDivisorHom := by
  rw [divisorLineBundle_def, nonempty_supportLineBundle_iso_unit_iff Φ hne]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have := congrArg Φ.divisorOfSupportFunction hm
    rwa [Fan.ofCharacterHom_apply, Fan.divisorOfSupportFunction_ofCharacter,
      Fan.divisorOfSupportFunction_supportFunctionEquivDivisor_symm] at this
  · rintro ⟨m, rfl⟩
    refine ⟨m, (Φ.supportFunctionEquivDivisor hreg).injective ?_⟩
    rw [Fan.ofCharacterHom_apply, Fan.supportFunctionEquivDivisor_apply,
      Fan.divisorOfSupportFunction_ofCharacter, Fan.supportFunctionEquivDivisor_apply,
      Fan.divisorOfSupportFunction_supportFunctionEquivDivisor_symm]

/-- Constant scalar unit on `chartOpen Φ σ` coming from `c : ℂˣ`. -/
private noncomputable def chartConstUnit (Φ : Fan i) (σ : Φ.cones) (c : ℂˣ) :
    Γ(Φ.algebraicRealization, chartOpen Φ σ)ˣ :=
  Units.map ((chartSectionsIso Φ σ).hom.hom.comp
    (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.1))).toMonoidHom c

private theorem resUnits_chartConstUnit (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) (c : ℂˣ) :
    Scheme.resUnits (chartOpen_mono Φ h) (chartConstUnit Φ σ c) = chartConstUnit Φ τ c := by
  apply Units.ext
  rw [Scheme.resUnits_coe]
  have hnat := ConcreteCategory.congr_hom (chartSectionsIso_naturality Φ h)
    (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.1) (c : ℂ))
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
  change (Φ.algebraicRealization.presheaf.map (homOfLE (chartOpen_mono Φ h)).op)
    ((chartSectionsIso Φ σ).hom (algebraMap ℂ _ (c : ℂ))) = _
  rw [hnat]
  change (chartSectionsIso Φ τ).hom
    (faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 h)
      (algebraMap ℂ _ (c : ℂ))) = _
  rw [AlgHom.commutes]
  rfl

/-- Cocycle decomposition of the character and scalar parts of a `UnitOneCocycle` on
`chartOpenFamily Φ` using the dense-torus chart `U_⊥`. -/
private theorem cocycle_char_scalar_eq (Φ : Fan i) (hne : Nonempty Φ.cones)
    (g : UnitOneCocycle (chartOpenFamily Φ)) (a b : coneIndex Φ)
    {m_a m_b m_ab : N →+ ℤ} {c_a c_b c_ab : ℂˣ}
    (hm_a : ∀ x ∈ (⟨⊥, Φ.bot_mem hne.some.2⟩ : Φ.cones).1, Φ.lattice.realCharacter m_a x = 0)
    (hm_b : ∀ x ∈ (⟨⊥, Φ.bot_mem hne.some.2⟩ : Φ.cones).1, Φ.lattice.realCharacter m_b x = 0)
    (hm_ab : ∀ x ∈ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b).1, Φ.lattice.realCharacter m_ab x = 0)
    (hopen_a : chartOpenFamily Φ ((coneIndexEquiv Φ).symm ⟨⊥, Φ.bot_mem hne.some.2⟩) ⊓
      chartOpenFamily Φ a = chartOpen Φ ⟨⊥, Φ.bot_mem hne.some.2⟩)
    (hopen_b : chartOpenFamily Φ ((coneIndexEquiv Φ).symm ⟨⊥, Φ.bot_mem hne.some.2⟩) ⊓
      chartOpenFamily Φ b = chartOpen Φ ⟨⊥, Φ.bot_mem hne.some.2⟩)
    (hg_a : (Scheme.resUnits (le_of_eq hopen_a.symm)
        (g.1 ((coneIndexEquiv Φ).symm ⟨⊥, Φ.bot_mem hne.some.2⟩) a) :
        Γ(Φ.algebraicRealization, chartOpen Φ ⟨⊥, Φ.bot_mem hne.some.2⟩)) =
      (chartSectionsIso Φ ⟨⊥, Φ.bot_mem hne.some.2⟩).hom
        (MonoidAlgebra.single (ofAdd (⟨m_a, (mem_dualSemigroup Φ.lattice m_a).mpr
          fun y hy ↦ (hm_a y hy).ge⟩ : dualSemigroup Φ.lattice ⊥)) (c_a : ℂ)))
    (hg_b : (Scheme.resUnits (le_of_eq hopen_b.symm)
        (g.1 ((coneIndexEquiv Φ).symm ⟨⊥, Φ.bot_mem hne.some.2⟩) b) :
        Γ(Φ.algebraicRealization, chartOpen Φ ⟨⊥, Φ.bot_mem hne.some.2⟩)) =
      (chartSectionsIso Φ ⟨⊥, Φ.bot_mem hne.some.2⟩).hom
        (MonoidAlgebra.single (ofAdd (⟨m_b, (mem_dualSemigroup Φ.lattice m_b).mpr
          fun y hy ↦ (hm_b y hy).ge⟩ : dualSemigroup Φ.lattice ⊥)) (c_b : ℂ)))
    (hg_ab : (Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _).symm) (g.1 a b) :
        Γ(Φ.algebraicRealization, chartOpen Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b))) =
      (chartSectionsIso Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)).hom
        (MonoidAlgebra.single (ofAdd (⟨m_ab, (mem_dualSemigroup Φ.lattice m_ab).mpr
          fun y hy ↦ (hm_ab y hy).ge⟩ :
          dualSemigroup Φ.lattice (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b).1)) (c_ab : ℂ))) :
    m_ab = m_b - m_a ∧ c_b = c_a * c_ab := by
  let σ₀ : Φ.cones := ⟨⊥, Φ.bot_mem hne.some.2⟩
  let k₀ : coneIndex Φ := (coneIndexEquiv Φ).symm σ₀
  have hbot_le (τ : Φ.cones) : σ₀ ≤ τ := Subtype.coe_le_coe.1 bot_le
  have hcoc := (mem_unitOneCocycleSubgroup_iff (chartOpenFamily Φ)).mp g.2 k₀ a b
  have hT : (chartOpenFamily Φ k₀ ⊓ chartOpenFamily Φ a) ⊓ chartOpenFamily Φ b =
      chartOpen Φ σ₀ := by
    rw [hopen_a, chartOpen_inf, inf_eq_left.mpr (hbot_le _)]
  have hres := congrArg (Scheme.resUnits (le_of_eq hT.symm)) hcoc
  simp only [map_mul, Scheme.resUnits_resUnits] at hres
  have hval := congrArg (fun w : Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ ↦
    (chartSectionsIso Φ σ₀).inv (w : Γ(Φ.algebraicRealization, chartOpen Φ σ₀))) hres
  have hL : (chartSectionsIso Φ σ₀).inv
      ((Scheme.resUnits
          ((le_of_eq hT.symm).trans (inf_le_inf_right (chartOpenFamily Φ b) inf_le_left))
          (g.1 k₀ b) : Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ) :
        Γ(Φ.algebraicRealization, chartOpen Φ σ₀)) =
      MonoidAlgebra.single
        (ofAdd (⟨m_b, (mem_dualSemigroup Φ.lattice m_b).mpr
          fun y hy ↦ (hm_b y hy).ge⟩ : dualSemigroup Φ.lattice σ₀.1)) (c_b : ℂ) := by
    have h1 := congrArg (chartSectionsIso Φ σ₀).inv hg_b
    rwa [Iso.hom_inv_id_apply] at h1
  have hR1 : (chartSectionsIso Φ σ₀).inv
      ((Scheme.resUnits ((le_of_eq hT.symm).trans inf_le_left)
          (g.1 k₀ a) : Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ) :
        Γ(Φ.algebraicRealization, chartOpen Φ σ₀)) =
      MonoidAlgebra.single
        (ofAdd (⟨m_a, (mem_dualSemigroup Φ.lattice m_a).mpr
          fun y hy ↦ (hm_a y hy).ge⟩ : dualSemigroup Φ.lattice σ₀.1)) (c_a : ℂ) := by
    have h1 := congrArg (chartSectionsIso Φ σ₀).inv hg_a
    rwa [Iso.hom_inv_id_apply] at h1
  have hsub : σ₀ ≤ coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b := hbot_le _
  have hR2 : (chartSectionsIso Φ σ₀).inv
      ((Scheme.resUnits
          ((le_of_eq hT.symm).trans (inf_le_inf_right (chartOpenFamily Φ b) inf_le_right))
          (g.1 a b) : Γ(Φ.algebraicRealization, chartOpen Φ σ₀)ˣ) :
        Γ(Φ.algebraicRealization, chartOpen Φ σ₀)) =
      MonoidAlgebra.single
        (ofAdd (⟨m_ab, (mem_dualSemigroup Φ.lattice m_ab).mpr
          fun y hy ↦ (hm_ab y (hsub hy)).ge⟩ : dualSemigroup Φ.lattice σ₀.1)) (c_ab : ℂ) := by
    have h1 : Scheme.resUnits
        ((le_of_eq hT.symm).trans (inf_le_inf_right (chartOpenFamily Φ b) inf_le_right))
        (g.1 a b) =
        Scheme.resUnits (chartOpen_mono Φ hsub)
          (Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _).symm) (g.1 a b)) := by
      rw [Scheme.resUnits_resUnits]
    rw [h1]
    exact chartSectionsIso_inv_resUnits_single Φ rfl hsub _ hm_ab c_ab hg_ab
  rw [Units.val_mul, map_mul, hL, hR1, hR2, MonoidAlgebra.single_mul_single, ← ofAdd_add] at hval
  have hmon := (MonoidAlgebra.single_inj.mp hval).resolve_right (fun h ↦ c_b.ne_zero h.1)
  have hadd : m_b = m_a + m_ab := by
    simpa only [AddSubmonoid.coe_add] using congrArg Subtype.val (ofAdd.injective hmon.1)
  exact ⟨eq_sub_of_add_eq' hadd.symm, Units.ext hmon.2⟩

/-- Splitting a chart monomial unit into scalar and character parts. -/
private theorem chart_unit_eq_const_mul_char (Φ : Fan i) (σ : Φ.cones)
    (u : Γ(Φ.algebraicRealization, chartOpen Φ σ)ˣ) {m m' : N →+ ℤ} (c : ℂˣ)
    (hm : ∀ x ∈ σ.1, Φ.lattice.realCharacter m x = 0)
    (hm' : ∀ x ∈ σ.1, Φ.lattice.realCharacter m' x = 0) (hmm' : m = m')
    (hu : (u : Γ(Φ.algebraicRealization, chartOpen Φ σ)) =
      (chartSectionsIso Φ σ).hom
        (MonoidAlgebra.single
          (ofAdd (⟨m, (mem_dualSemigroup Φ.lattice m).mpr fun y hy ↦ (hm y hy).ge⟩ :
            dualSemigroup Φ.lattice σ.1)) (c : ℂ))) :
    u = chartConstUnit Φ σ c * chartCharacterUnit Φ σ hm' := by
  apply Units.ext
  rw [hu, Units.val_mul]
  change (chartSectionsIso Φ σ).hom _ =
    (chartSectionsIso Φ σ).hom (algebraMap ℂ _ (c : ℂ)) *
      (chartSectionsIso Φ σ).hom (MonoidAlgebra.single _ (1 : ℂ))
  rw [← map_mul, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.single_mul_single,
    mul_one, one_mul]
  exact congrArg (fun d ↦ (chartSectionsIso Φ σ).hom (MonoidAlgebra.single (ofAdd d) (c : ℂ)))
    (Subtype.ext hmm')

/-- Scaling a monomial cocycle `g` by the constant coboundary `(c_a)⁻¹` produces the pure
character cocycle `χ^{m_b - m_a}`. -/
private theorem isUnitCohomologous_characterCocycle (Φ : Fan i)
    (g : UnitOneCocycle (chartOpenFamily Φ)) (m_a : coneIndex Φ → (N →+ ℤ))
    (c_a : coneIndex Φ → ℂˣ) (m_ab : coneIndex Φ → coneIndex Φ → (N →+ ℤ))
    (hm_ab : ∀ (a b : coneIndex Φ) (x : V), x ∈ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b).1 →
      Φ.lattice.realCharacter (m_ab a b) x = 0)
    (c_ab : coneIndex Φ → coneIndex Φ → ℂˣ)
    (hgab : ∀ a b, (Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _).symm) (g.1 a b) :
        Γ(Φ.algebraicRealization, chartOpen Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b))) =
      (chartSectionsIso Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)).hom
        (MonoidAlgebra.single
          (ofAdd (⟨m_ab a b, (mem_dualSemigroup Φ.lattice (m_ab a b)).mpr
            fun y hy ↦ (hm_ab a b y hy).ge⟩ :
            dualSemigroup Φ.lattice (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b).1)) (c_ab a b : ℂ)))
    (hm_ab_eq : ∀ a b, m_ab a b = m_a b - m_a a)
    (hc_ab_eq : ∀ a b, c_a b = c_a a * c_ab a b)
    (hchar_zero : ∀ (σ τ : Φ.cones) (x : V), x ∈ (σ ⊓ τ).1 →
      Φ.lattice.realCharacter
        (m_a ((coneIndexEquiv Φ).symm τ) - m_a ((coneIndexEquiv Φ).symm σ)) x = 0) :
    IsUnitCohomologous (chartOpenFamily Φ) g
      (characterCocycle Φ (fun σ ↦ m_a ((coneIndexEquiv Φ).symm σ)) hchar_zero) := by
  rw [isUnitCohomologous_iff]
  refine ⟨fun a ↦ chartConstUnit Φ (coneIndexEquiv Φ a) (c_a a)⁻¹, fun a b ↦ ?_⟩
  let σ := coneIndexEquiv Φ a
  let τ := coneIndexEquiv Φ b
  have hL : Scheme.resUnits (inf_le_left : chartOpen Φ σ ⊓ chartOpen Φ τ ≤ chartOpen Φ σ)
      (chartConstUnit Φ σ (c_a a)⁻¹) =
      Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))
        (chartConstUnit Φ (σ ⊓ τ) (c_a a)⁻¹) := by
    rw [← resUnits_chartConstUnit Φ (inf_le_left : σ ⊓ τ ≤ σ), Scheme.resUnits_resUnits]
  have hR : Scheme.resUnits (inf_le_right : chartOpen Φ σ ⊓ chartOpen Φ τ ≤ chartOpen Φ τ)
      (chartConstUnit Φ τ (c_a b)⁻¹) =
      Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))
        (chartConstUnit Φ (σ ⊓ τ) (c_a b)⁻¹) := by
    rw [← resUnits_chartConstUnit Φ (inf_le_right : σ ⊓ τ ≤ τ), Scheme.resUnits_resUnits]
  have hm_diff : ∀ x ∈ (σ ⊓ τ).1, Φ.lattice.realCharacter (m_a b - m_a a) x = 0 :=
    fun x hx ↦ by rw [← hm_ab_eq a b]; exact hm_ab a b x hx
  have hg_char_ab :
      (characterCocycle Φ (fun κ ↦ m_a ((coneIndexEquiv Φ).symm κ)) hchar_zero).1 a b =
      Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))
        (chartCharacterUnit Φ (σ ⊓ τ) hm_diff) := by
    dsimp only [characterCocycle]
    have hsub : m_a ((coneIndexEquiv Φ).symm τ) - m_a ((coneIndexEquiv Φ).symm σ) =
        m_a b - m_a a := by simp only [σ, τ, Equiv.symm_apply_apply]
    exact congrArg (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ)))
      (Units.ext (congrArg (fun d ↦ (chartSectionsIso Φ (σ ⊓ τ)).hom
        (MonoidAlgebra.single (ofAdd d) (1 : ℂ))) (Subtype.ext hsub)))
  have hgab' : g.1 a b =
      Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))
        (chartConstUnit Φ (σ ⊓ τ) (c_ab a b) * chartCharacterUnit Φ (σ ⊓ τ) hm_diff) := by
    have hinner := chart_unit_eq_const_mul_char Φ (σ ⊓ τ)
      (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ).symm) (g.1 a b)) (c_ab a b)
      (hm_ab a b) hm_diff (hm_ab_eq a b) (hgab a b)
    have hback := congrArg (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))) hinner
    rwa [Scheme.resUnits_resUnits, Scheme.resUnits_id, MonoidHom.id_apply] at hback
  rw [hL, hR, hg_char_ab, hgab', ← (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))).map_mul,
    ← (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))).map_mul]
  refine congrArg (Scheme.resUnits (le_of_eq (chartOpen_inf Φ σ τ))) ?_
  rw [mul_right_comm]
  refine congrArg (· * chartCharacterUnit Φ (σ ⊓ τ) hm_diff) ?_
  dsimp only [chartConstUnit]
  rw [← map_mul, hc_ab_eq a b, mul_inv, mul_comm (c_a a)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Every `UnitOneCocycle` on `chartOpenFamily Φ` on a nonempty fan is cohomologous to
`supportCocycle Φ ψ` for some integral support function `ψ : SupportFunction Φ`. -/
private theorem exists_supportFunction_isUnitCohomologous (Φ : Fan i) (hne : Nonempty Φ.cones)
    (g : UnitOneCocycle (chartOpenFamily Φ)) :
    ∃ ψ : SupportFunction Φ, IsUnitCohomologous (chartOpenFamily Φ) g (supportCocycle Φ ψ) := by
  let σ₀ : Φ.cones := ⟨⊥, Φ.bot_mem hne.some.2⟩
  let k₀ : coneIndex Φ := (coneIndexEquiv Φ).symm σ₀
  have hk₀ : coneIndexEquiv Φ k₀ = σ₀ := Equiv.apply_symm_apply _ _
  have hbot_le (τ : Φ.cones) : σ₀ ≤ τ := Subtype.coe_le_coe.1 bot_le
  have hopen₀ (a : coneIndex Φ) : chartOpenFamily Φ k₀ ⊓ chartOpenFamily Φ a = chartOpen Φ σ₀ := by
    rw [chartOpen_inf, hk₀, inf_eq_left.mpr (hbot_le _)]
  choose m_a hm_a c_a hg₀ using fun a ↦
    exists_character_of_chart_unit Φ σ₀ (Scheme.resUnits (le_of_eq (hopen₀ a).symm) (g.1 k₀ a))
  choose m_ab hm_ab c_ab hgab using fun a b ↦
    exists_character_of_chart_unit Φ (coneIndexEquiv Φ a ⊓ coneIndexEquiv Φ b)
      (Scheme.resUnits (le_of_eq (chartOpen_inf Φ _ _).symm) (g.1 a b))
  have hcoc_eq (a b : coneIndex Φ) : m_ab a b = m_a b - m_a a ∧ c_a b = c_a a * c_ab a b :=
    cocycle_char_scalar_eq Φ hne g a b (hm_a a) (hm_a b) (hm_ab a b) (hopen₀ a) (hopen₀ b)
      (hg₀ a) (hg₀ b) (hgab a b)
  have hm_ab_eq (a b : coneIndex Φ) : m_ab a b = m_a b - m_a a := (hcoc_eq a b).1
  have hagree (a b : coneIndex Φ) {x : V} (hxa : x ∈ (coneIndexEquiv Φ a).1)
      (hxb : x ∈ (coneIndexEquiv Φ b).1) :
      Φ.lattice.realCharacter (m_a a) x = Φ.lattice.realCharacter (m_a b) x := by
    have h0 := hm_ab a b x ⟨hxa, hxb⟩
    rw [hm_ab_eq a b, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0; exact h0.symm
  let ψ : SupportFunction Φ :=
    { toFun := fun y ↦
        let hmem := Φ.mem_support.1 y.2
        Φ.lattice.realCharacter
          (m_a ((coneIndexEquiv Φ).symm ⟨hmem.choose, hmem.choose_spec.1⟩)) y.1
      exists_character := fun σ hσ ↦
        ⟨m_a ((coneIndexEquiv Φ).symm ⟨σ, hσ⟩), fun x hx ↦ by
          let hmem := Φ.mem_support.1 (Φ.subset_support hσ hx)
          exact hagree ((coneIndexEquiv Φ).symm ⟨hmem.choose, hmem.choose_spec.1⟩)
            ((coneIndexEquiv Φ).symm ⟨σ, hσ⟩)
            (by rw [Equiv.apply_symm_apply]; exact hmem.choose_spec.2)
            (by rw [Equiv.apply_symm_apply]; exact hx)⟩ }
  have hchar_zero (σ τ : Φ.cones) (x : V) (hx : x ∈ (σ ⊓ τ).1) :
      Φ.lattice.realCharacter
        (m_a ((coneIndexEquiv Φ).symm τ) - m_a ((coneIndexEquiv Φ).symm σ)) x = 0 := by
    rw [map_sub, LinearMap.sub_apply,
      hagree ((coneIndexEquiv Φ).symm τ) ((coneIndexEquiv Φ).symm σ)
        (by rw [Equiv.apply_symm_apply]; exact hx.2)
        (by rw [Equiv.apply_symm_apply]; exact hx.1), sub_self]
  let g_char : UnitOneCocycle (chartOpenFamily Φ) :=
    characterCocycle Φ (fun σ ↦ m_a ((coneIndexEquiv Φ).symm σ)) hchar_zero
  have hcoh1 := isUnitCohomologous_characterCocycle Φ g m_a c_a m_ab hm_ab c_ab hgab hm_ab_eq
    (fun a b ↦ (hcoc_eq a b).2) hchar_zero
  have hcoh2 : IsUnitCohomologous (chartOpenFamily Φ) (supportCocycle Φ ψ) g_char :=
    isUnitCohomologous_supportCocycle_of_eq Φ ψ (fun σ ↦ m_a ((coneIndexEquiv Φ).symm σ))
      (fun σ x hx ↦ by
        let hmem := Φ.mem_support.1 (Φ.subset_support σ.2 hx)
        exact hagree ((coneIndexEquiv Φ).symm ⟨hmem.choose, hmem.choose_spec.1⟩)
          ((coneIndexEquiv Φ).symm σ)
          (by rw [Equiv.apply_symm_apply]; exact hmem.choose_spec.2)
          (by rw [Equiv.apply_symm_apply]; exact hx))
      g_char fun _ _ ↦ rfl
  exact ⟨ψ, isUnitCohomologous_trans (chartOpenFamily Φ) hcoh1
    (isUnitCohomologous_symm (chartOpenFamily Φ) hcoh2)⟩

/-- **Surjectivity of `divisorLineBundle` on nonempty regular fans**: every invertible sheaf on
`Φ.algebraicRealization` is isomorphic to `divisorLineBundle Φ hreg D` for some invariant Weil
divisor `D`. -/
theorem exists_iso_divisorLineBundle (Φ : Fan i) (hne : Nonempty Φ.cones)
    (hreg : Φ.IsRegular) (L : InvertibleSheaf Φ.algebraicRealization) :
    ∃ D : Φ.Ray →₀ ℤ, Nonempty (L.obj ≅ (divisorLineBundle Φ hreg D).obj) := by
  have htriv : ∀ k : coneIndex Φ,
      LineBundleClass.pullback (chartOpenFamily Φ k).ι (LineBundleClass.mk L) = 1 := fun k ↦ by
    let σ := coneIndexEquiv Φ k
    have _ := IsRegularCone.subsingleton_lineBundleClass_affineToricScheme Φ.lattice
      ((Φ.isRegular_iff.mp hreg) σ.1 σ.2)
    let eChart : Φ.affineToricChart σ ≅ (chartOpen Φ σ).toScheme :=
      IsOpenImmersion.isoOfRangeEq (Φ.affineToricChartι σ) (chartOpen Φ σ).ι
        (by rw [Scheme.Opens.range_ι]; rfl)
    have _ : Subsingleton (LineBundleClass (chartOpenFamily Φ k).toScheme) :=
      (LineBundleClass.pullbackMulEquiv eChart).toEquiv.subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := (mem_range_coverUnitCechH1ToPic_iff (chartOpenFamily Φ)
    (isOpenCover_chartOpenFamily Φ)).mpr htriv
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [coverUnitCechH1ToPic_mk, LineBundleClass.mk_eq_mk_iff] at hc
  obtain ⟨eL⟩ := hc
  obtain ⟨ψ, hcoh⟩ := exists_supportFunction_isUnitCohomologous Φ hne g
  obtain ⟨eg⟩ := (nonempty_iso_gluedInvertibleSheaf_iff (chartOpenFamily Φ)
    (isOpenCover_chartOpenFamily Φ) g (supportCocycle Φ ψ)).mpr hcoh
  refine ⟨Φ.divisorOfSupportFunction ψ, ?_⟩
  rw [divisorLineBundle_def]
  have hψ : (Φ.supportFunctionEquivDivisor hreg).symm (Φ.divisorOfSupportFunction ψ) = ψ := by
    rw [← Φ.supportFunctionEquivDivisor_apply hreg]
    exact (Φ.supportFunctionEquivDivisor hreg).symm_apply_apply ψ
  rw [hψ]
  exact ⟨eL.symm ≪≫ eg⟩

/-- **Smooth toric Picard group isomorphism**: for a nonempty regular finite fan `Φ`, sending an
invariant Weil divisor `D` to `[divisorLineBundle Φ hreg D]` induces a canonical group isomorphism
`Φ.ToricClassGroup ≃+ Additive (LineBundleClass Φ.algebraicRealization)`. -/
noncomputable def toricClassGroupEquivPicard (Φ : Fan i) (hne : Nonempty Φ.cones)
    (hreg : Φ.IsRegular) :
    Φ.ToricClassGroup ≃+ Additive (LineBundleClass Φ.algebraicRealization) := by
  let f : (Φ.Ray →₀ ℤ) →+ Additive (LineBundleClass Φ.algebraicRealization) :=
    { toFun := fun D ↦ Additive.ofMul (LineBundleClass.mk (divisorLineBundle Φ hreg D))
      map_zero' := congrArg Additive.ofMul (LineBundleClass.mk_eq_one_iff.mpr
        (divisorLineBundle_zero Φ hreg))
      map_add' := fun D₁ D₂ ↦ by
        change Additive.ofMul (LineBundleClass.mk (divisorLineBundle Φ hreg (D₁ + D₂))) =
          Additive.ofMul (LineBundleClass.mk (divisorLineBundle Φ hreg D₁) *
            LineBundleClass.mk (divisorLineBundle Φ hreg D₂))
        rw [← LineBundleClass.mk_tensorProduct]
        exact congrArg Additive.ofMul (LineBundleClass.mk_eq_mk_iff.mpr
          (divisorLineBundle_add Φ hreg D₁ D₂)) }
  let F := Φ.liftToricClassGroup f fun m ↦
    congrArg Additive.ofMul (LineBundleClass.mk_eq_one_iff.mpr
      (divisorLineBundle_principal_iso Φ hreg m))
  refine AddEquiv.ofBijective F ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro c hc
    obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective c
    rw [Fan.liftToricClassGroup_toToricClassGroup] at hc
    have h1 : LineBundleClass.mk (divisorLineBundle Φ hreg D) = 1 := Additive.ofMul.injective hc
    rw [LineBundleClass.mk_eq_one_iff, nonempty_divisorLineBundle_iso_unit_iff Φ hne hreg] at h1
    exact (Φ.toToricClassGroup_eq_zero_iff).mpr h1
  · intro a
    obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (Additive.toMul a)
    obtain ⟨D, ⟨e⟩⟩ := exists_iso_divisorLineBundle Φ hne hreg L
    refine ⟨Φ.toToricClassGroup D, ?_⟩
    rw [Fan.liftToricClassGroup_toToricClassGroup]
    apply Additive.toMul.injective
    change LineBundleClass.mk (divisorLineBundle Φ hreg D) = Additive.toMul a
    rw [← hL]; exact LineBundleClass.mk_eq_mk_iff.mpr ⟨e.symm⟩

/-- Evaluation of `toricClassGroupEquivPicard Φ hne hreg` on a divisor class. -/
@[simp, grind =]
theorem toricClassGroupEquivPicard_toToricClassGroup (Φ : Fan i) (hne : Nonempty Φ.cones)
    (hreg : Φ.IsRegular) (D : Φ.Ray →₀ ℤ) :
    toricClassGroupEquivPicard Φ hne hreg (Φ.toToricClassGroup D) =
      Additive.ofMul (LineBundleClass.mk (divisorLineBundle Φ hreg D)) := by
  dsimp only [toricClassGroupEquivPicard, AddEquiv.ofBijective_apply]
  exact Φ.liftToricClassGroup_toToricClassGroup _ _ D

end SupportAndDivisorBundles

end PaperLib.AlgebraicGeometry.Toric
