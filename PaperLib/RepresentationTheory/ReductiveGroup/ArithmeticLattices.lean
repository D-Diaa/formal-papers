module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticSubgroups
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.RepresentationTheory.Reductive.ReductionTheory
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Reductive.Basic

/-!
# Borel–Harish-Chandra, Godement's Criterion, and Arithmetic Lattice Witnesses

Building on `PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticSubgroups` and
`PaperLib.RepresentationTheory.Reductive.ReductionTheory`, this module develops the rational
character/cocharacter theory, derives the Borel–Harish-Chandra and Godement lattice criteria for
connected reductive linear algebraic `ℚ`-groups as `@[megatheorem_corollary]` consequences of the
Siegel fundamental-set theorem on `G(ℝ)^1`, proves the reductive `ℚ`-anisotropy to trivial-character
implication unconditionally under standard Lean axioms, and provides unconditional base/sharpness
witnesses:

1. **Rational characters, cocharacters, and `ℚ`-anisotropy**:
   the multiplicative equivalence `HopfAlgebra.characterGroupLikeMulEquiv` between convolution
   bialgebra morphisms `WithConv (R[T;T⁻¹] →ₐc[R] H)` and `GroupLike R H`, and the
   `ℚ`-anisotropy predicate `HopfAlgebra.IsRationalAnisotropic H` on `ℚ`-cocharacters
   `H →ₐc[ℚ] ℚ[T;T⁻¹]`.
2. **Borel–Harish-Chandra and Godement criteria and semisimple/`SL_n` corollaries**:
   `HopfAlgebra.borel_harish_chandra_isLattice_iff` (Borel–Harish-Chandra, *Ann. of Math.* 75
   (1962), Theorem 9.4) and `HopfAlgebra.godement_isUniformLattice_iff` (Theorem 11.8), proved as
   `@[megatheorem_corollary]` consequences of
   `PaperLib.ReductiveGroup.borel_harish_chandra_siegel_fundamental_set` and the unconditional
   necessity theorems in `ReductionTheory`, together with the unconditional theorem
   `HopfAlgebra.subsingleton_groupLike_of_isRationalAnisotropic_of_reductive` and corollaries for
   connected semisimple `ℚ`-groups and arithmetic subgroups of `SL_n(ℝ)`.
3. **Unmarked classical base cases and sharpness witnesses under standard Lean axioms**:
   - `SO₂(ℤ) ≤ SO₂(ℝ)` (and `SO_n(ℤ) ≤ SO_n(ℝ)`) is unconditionally a uniform lattice and a
     Haar lattice, matching `ℚ`-anisotropy of `SO_{2, ℚ}`;
   - `GL₁(ℤ) = {±1} ≤ GL₁(ℝ)` is neither a Haar lattice nor a uniform lattice, witnessing that
     `Subsingleton (GroupLike ℚ H)` cannot be omitted in `borel_harish_chandra_isLattice_iff`;
   - `SL₂(ℤ) ≤ SL₂(ℝ)` is neither cocompact nor a uniform lattice, witnessing that
     `IsRationalAnisotropic H` cannot be omitted in `godement_isUniformLattice_iff`.
-/

public section

open CategoryTheory Matrix MeasureTheory Topology WithConv
open scoped LaurentPolynomial Pointwise

private def matrixOfHomeomorph' (m n R : Type*) [TopologicalSpace R] :
    (m → n → R) ≃ₜ Matrix m n R where
  toEquiv := Matrix.of
  continuous_toFun := continuous_id.matrixOf
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j

private theorem borelSpace_generalLinear_real' (n : ℕ) :
    BorelSpace (Matrix.GeneralLinearGroup (Fin n) ℝ) := by
  refine ⟨?_⟩; change Units.instMeasurableSpace = borel (Matrix.GeneralLinearGroup (Fin n) ℝ)
  rw [Units.instMeasurableSpace, BorelSpace.measurable_eq (α := Matrix (Fin n) (Fin n) ℝ),
    ← borel_comap, ← (IsOpenUnits.isOpenEmbedding_unitsVal).isEmbedding.eq_induced]

private theorem locallyCompactSpace_generalLinear_real' (n : ℕ) :
    LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin n) ℝ) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    (matrixOfHomeomorph' (Fin n) (Fin n) ℝ).locallyCompactSpace_iff.mp inferInstance
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix (Fin n) (Fin n) ℝ)).locallyCompactSpace

private theorem secondCountableTopology_generalLinear_real' (n : ℕ) :
    SecondCountableTopology (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal
    (M := Matrix (Fin n) (Fin n) ℝ)).isEmbedding.secondCountableTopology

/-! ### 1. Rational characters, `GroupLike`, and `ℚ`-anisotropy -/

namespace HopfAlgebra

universe u v

/-- Canonical `R`-bialgebra homomorphism `R[T;T⁻¹] →ₐc[R] H` sending `T n ↦ g ^ n`. -/
noncomputable def groupLikeToLaurentBialgHom {R : Type u} {H : Type v}
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] (g : GroupLike R H) :
    LaurentPolynomial R →ₐc[R] H :=
  (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := H)).comp
    ((MonoidAlgebra.mapDomainBialgHom R
      { toFun := fun m : Multiplicative ℤ ↦ g ^ Multiplicative.toAdd m
        map_one' := zpow_zero g
        map_mul' := fun _ _ ↦ zpow_add g _ _ }).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom)

/-- `groupLikeToLaurentBialgHom g` evaluates at `T n` to `(g ^ n : H)`. -/
@[simp]
theorem groupLikeToLaurentBialgHom_T {R : Type u} {H : Type v}
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] (g : GroupLike R H) (n : ℤ) :
    groupLikeToLaurentBialgHom g (LaurentPolynomial.T n) = ((g ^ n : GroupLike R H) : H) := by
  rw [LaurentPolynomial.T]; simp [groupLikeToLaurentBialgHom, -LaurentPolynomial.single_eq_C_mul_T]

/-- **Character–`GroupLike` Multiplicative Equivalence.** -/
noncomputable def characterGroupLikeMulEquiv (R : Type u) (H : Type v)
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] :
    WithConv (LaurentPolynomial R →ₐc[R] H) ≃* GroupLike R H where
  toFun f := f.ofConv.mapGroupLike (TauCeti.MultiplicativeGroup.groupLikeT R)
  invFun g := toConv (groupLikeToLaurentBialgHom g)
  left_inv f := by
    apply WithConv.ext; apply BialgHom.coe_toAlgHom_injective
    have heq : (groupLikeToLaurentBialgHom
        (f.ofConv.mapGroupLike (TauCeti.MultiplicativeGroup.groupLikeT R))).toAlgHom =
        TauCeti.laurentEval (R := R)
          (GroupLike.toUnits R
            (f.ofConv.mapGroupLike (TauCeti.MultiplicativeGroup.groupLikeT R))) :=
      TauCeti.laurentEval_unique _ _ (by simp [BialgHom.val_mapGroupLike])
    rw [heq]; exact (TauCeti.laurentEval_unique _ f.ofConv.toAlgHom
      (by simp [BialgHom.val_mapGroupLike])).symm
  right_inv g := by ext; simp [BialgHom.val_mapGroupLike]
  map_mul' f₁ f₂ := by
    ext
    simp only [BialgHom.val_mapGroupLike, TauCeti.MultiplicativeGroup.groupLikeT_val,
      GroupLike.val_mul]
    have hmul : (f₁ * f₂).ofConv (LaurentPolynomial.T 1) =
        (toConv f₁.ofConv.toAlgHom * toConv f₂.ofConv.toAlgHom) (LaurentPolynomial.T 1) := by
      rw [← BialgHom.toAlgHom_convMul]; rfl
    rw [hmul, AlgHom.convMul_apply, LaurentPolynomial.comul_T]; simp

/-- Evaluating `characterGroupLikeMulEquiv R H f` gives `f.ofConv (T 1)`. -/
@[simp]
theorem characterGroupLikeMulEquiv_apply {R : Type u} {H : Type v}
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
    (f : WithConv (LaurentPolynomial R →ₐc[R] H)) :
    (characterGroupLikeMulEquiv R H f : H) = f.ofConv (LaurentPolynomial.T 1) := by
  simp [characterGroupLikeMulEquiv, BialgHom.val_mapGroupLike]

/-- Inverse of `characterGroupLikeMulEquiv` in terms of `groupLikeToLaurentBialgHom`. -/
@[simp]
theorem characterGroupLikeMulEquiv_symm_apply {R : Type u} {H : Type v}
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] (g : GroupLike R H) :
    ((characterGroupLikeMulEquiv R H).symm g).ofConv = groupLikeToLaurentBialgHom g := by rfl

/-- Underlying bijection `(R[T;T⁻¹] →ₐc[R] H) ≃ GroupLike R H`. -/
noncomputable def characterGroupLikeEquiv (R : Type u) (H : Type v)
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] :
    (LaurentPolynomial R →ₐc[R] H) ≃ GroupLike R H :=
  (WithConv.equiv _).symm.trans (characterGroupLikeMulEquiv R H).toEquiv

/-- `R[T;T⁻¹] →ₐc[R] H` is a subsingleton iff `GroupLike R H` is a subsingleton. -/
theorem subsingleton_laurentBialgHom_iff_groupLike (R : Type u) (H : Type v)
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] :
    Subsingleton (LaurentPolynomial R →ₐc[R] H) ↔ Subsingleton (GroupLike R H) :=
  (characterGroupLikeEquiv R H).subsingleton_congr

/-- **Rational anisotropy (`ℚ`-anisotropy) of a coordinate `ℚ`-bialgebra.** -/
def IsRationalAnisotropic (H : Type u) [Semiring H] [Bialgebra ℚ H] : Prop :=
  ∀ φ : H →ₐc[ℚ] LaurentPolynomial ℚ, ∀ h : H,
    φ h = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h)

/-- Unfolding of `IsRationalAnisotropic`. -/
theorem isRationalAnisotropic_def (H : Type u) [Semiring H] [Bialgebra ℚ H] :
    IsRationalAnisotropic H =
      (∀ φ : H →ₐc[ℚ] LaurentPolynomial ℚ, ∀ h : H,
        φ h = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h)) := by rfl

/-- Logical characterization of `IsRationalAnisotropic`. -/
@[simp, grind =]
theorem isRationalAnisotropic_iff {H : Type u} [Semiring H] [Bialgebra ℚ H] :
    IsRationalAnisotropic H ↔
      ∀ φ : H →ₐc[ℚ] LaurentPolynomial ℚ, ∀ h : H,
        φ h = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h) := Iff.rfl

/-- `IsRationalAnisotropic H` holds iff every `φ : H →ₐc[ℚ] ℚ[T;T⁻¹]` equals `η ∘ ε`. -/
theorem isRationalAnisotropic_iff_forall_eq_unit_comp_counit (H : Type u)
    [Semiring H] [Bialgebra ℚ H] :
    IsRationalAnisotropic H ↔
      ∀ φ : H →ₐc[ℚ] LaurentPolynomial ℚ,
        φ = (Bialgebra.unitBialgHom ℚ (LaurentPolynomial ℚ)).comp
          (Bialgebra.counitBialgHom ℚ H) := by
  rw [isRationalAnisotropic_iff]
  exact forall_congr' fun φ ↦ ⟨fun h ↦ BialgHom.ext h, fun h x ↦ DFunLike.congr_fun h x⟩

/-- `IsRationalAnisotropic H` holds iff `H →ₐc[ℚ] ℚ[T;T⁻¹]` is a subsingleton. -/
theorem isRationalAnisotropic_iff_subsingleton (H : Type u) [Semiring H] [Bialgebra ℚ H] :
    IsRationalAnisotropic H ↔ Subsingleton (H →ₐc[ℚ] LaurentPolynomial ℚ) := by
  rw [isRationalAnisotropic_iff_forall_eq_unit_comp_counit]
  exact (subsingleton_iff_forall_eq
    ((Bialgebra.unitBialgHom ℚ (LaurentPolynomial ℚ)).comp (Bialgebra.counitBialgHom ℚ H))).symm

/-- `ℚ`-anisotropy is invariant under `ℚ`-bialgebra isomorphism. -/
theorem isRationalAnisotropic_congr {H₁ : Type u} {H₂ : Type v}
    [Semiring H₁] [Bialgebra ℚ H₁] [Semiring H₂] [Bialgebra ℚ H₂] (e : H₁ ≃ₐc[ℚ] H₂) :
    IsRationalAnisotropic H₁ ↔ IsRationalAnisotropic H₂ := by
  rw [isRationalAnisotropic_iff_subsingleton, isRationalAnisotropic_iff_subsingleton]
  exact Equiv.subsingleton_congr
    { toFun := fun φ ↦ φ.comp e.symm.toBialgHom
      invFun := fun ψ ↦ ψ.comp e.toBialgHom
      left_inv := fun φ ↦ BialgHom.ext fun x ↦ by simp
      right_inv := fun ψ ↦ BialgHom.ext fun y ↦ by simp }

end HopfAlgebra

/-! #### Transport of `IsLattice` along topological group isomorphisms -/

namespace ContinuousMulEquiv

private lemma isLattice_map_of_isLattice {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    (e : G₁ ≃ₜ* G₂) {Γ : Subgroup G₁} {μ : Measure G₁} [μ.IsMulLeftInvariant]
    (h : Γ.IsLattice μ) :
    (Γ.map e.toMonoidHom).IsLattice (μ.map e) := by
  have hd₁ : DiscreteTopology Γ := h.discreteTopology
  have hc₁ : Countable Γ := Γ.countable_of_discreteTopology
  have hd₂ : DiscreteTopology (Γ.map e.toMonoidHom) :=
    (Subgroup.discreteTopology_map_continuousMulEquiv e Γ).mpr hd₁
  have hc₂ : Countable (Γ.map ((e : G₁ ≃* G₂) : G₁ →* G₂)) :=
    (Γ.map e.toMonoidHom).countable_of_discreteTopology
  let me : G₁ ≃ᵐ G₂ := e.toHomeomorph.toMeasurableEquiv
  have hml₂ : (μ.map e).IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map e.toMonoidHom.toMulHom me.measurable e.surjective
  obtain ⟨F, hF⟩ := h.hasFundamentalDomain.ExistsIsFundamentalDomain
  let ge : ↥(Γ.map ((e : G₁ ≃* G₂) : G₁ →* G₂)) ≃ ↥Γ :=
    (e.subgroupMapEquiv Γ).toMulEquiv.toEquiv.symm
  have hF' : IsFundamentalDomain (Γ.map ((e : G₁ ≃* G₂) : G₁ →* G₂)) (me '' F) (μ.map e) :=
    hF.image_of_equiv me.toEquiv (me.measurePreserving_symm μ).quasiMeasurePreserving ge
      fun γ' x ↦ by
        change e (((e.subgroupMapEquiv Γ).symm γ' : Γ) * x) = (γ' : G₂) * e x
        rw [map_mul, ContinuousMulEquiv.coe_subgroupMapEquiv_symm_apply, e.apply_symm_apply]
  refine ⟨hd₂, ⟨me '' F, hF'⟩, ?_⟩
  have hcov₂ : covolume (Γ.map e.toMonoidHom) G₂ (μ.map e) = (μ.map e) (me '' F) :=
    hF'.covolume_eq_volume (μ.map e)
  have hvol : (μ.map e) (me '' F) = μ F := by
    change (μ.map me) (me '' F) = μ F; rw [me.map_apply, me.preimage_image]
  rw [hcov₂, hvol, ← hF.covolume_eq_volume μ]; exact h.covolume_lt_top

/-- Transport of `Subgroup.IsLattice` along a topological group isomorphism. -/
theorem isLattice_map_iff {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    (e : G₁ ≃ₜ* G₂) (Γ : Subgroup G₁) (μ : Measure G₁) [μ.IsMulLeftInvariant] :
    (Γ.map e.toMonoidHom).IsLattice (μ.map e) ↔ Γ.IsLattice μ := by
  refine ⟨fun h ↦ ?_, isLattice_map_of_isLattice e⟩
  let me : G₁ ≃ᵐ G₂ := e.toHomeomorph.toMeasurableEquiv
  have : (μ.map e).IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map e.toMonoidHom.toMulHom me.measurable e.surjective
  have hback := isLattice_map_of_isLattice e.symm h
  have hΓ : (Γ.map e.toMonoidHom).map e.symm.toMonoidHom = Γ := by
    rw [Subgroup.map_map]; convert Subgroup.map_id Γ; ext x; exact e.symm_apply_apply x
  have hμ : (μ.map e).map e.symm = μ := by
    change (μ.map me).map me.symm = μ
    rw [Measure.map_map me.symm.measurable me.measurable, me.symm_comp_self, Measure.map_id]
  rwa [hΓ, hμ] at hback

end ContinuousMulEquiv

namespace HopfAlgebra

/-! ### 2. Borel–Harish-Chandra and Godement criteria and `@[megatheorem_corollary]` corollaries -/

/-- Every `ℚ`-anisotropic connected reductive `ℚ`-group has no nontrivial `ℚ`-characters. -/
theorem subsingleton_groupLike_of_isRationalAnisotropic_of_reductive {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I))
    (hAniso : IsRationalAnisotropic (generalLinearQuotient ℚ n I).obj) :
    Subsingleton (GroupLike ℚ (generalLinearQuotient ℚ n I).obj) := by
  refine Subsingleton.intro fun x y ↦ ?_
  suffices h1 : ∀ χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj, χ = 1 from
    (h1 x).trans (h1 y).symm
  intro χ; by_contra hχ
  obtain ⟨φ, m, hm, hφχ⟩ :=
    PaperLib.ReductiveGroup.exists_cocharacter_pairing_ne_zero_of_groupLike_ne_one
      (generalLinearQuotient ℚ n I) hRed χ hχ
  have htriv := hAniso φ (χ : _)
  rw [hφχ, χ.isGroupLikeElem_val.counit_eq_one, map_one, ← LaurentPolynomial.T_zero] at htriv
  rw [LaurentPolynomial.T, LaurentPolynomial.T] at htriv
  have hcoeff := congrArg (fun p : LaurentPolynomial ℚ ↦ p.coeff m) htriv
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hm] at hcoeff
  exact one_ne_zero hcoeff

/-- **Borel–Harish-Chandra Finite-Covolume Criterion** (A. Borel and Harish-Chandra,
*Arithmetic subgroups of algebraic groups*, Ann. of Math. (2) 75 (1962), 485–535, Theorem 9.4).

For a connected reductive linear algebraic `ℚ`-group `G = Spec(H)` cut out in `GL_{n, ℚ}` by `I`,
an arithmetic subgroup `Γ ≤ G(ℝ)` is a lattice for a Haar measure `μ` if and only if `G` admits no
nontrivial `ℚ`-rational character (`Subsingleton (GroupLike ℚ H)`). -/
@[megatheorem_corollary]
theorem borel_harish_chandra_isLattice_iff {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I))
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ)
    (μ : Measure ↥(realPointsSubgroup I)) [μ.IsHaarMeasure] :
    Γ.IsLattice μ ↔ Subsingleton (GroupLike ℚ (generalLinearQuotient ℚ n I).obj) := by
  refine ⟨fun hLat ↦ PaperLib.ReductiveGroup.subsingleton_groupLike_of_isLattice I hRed hΓ μ hLat,
    fun hsub ↦ ?_⟩
  let e := PaperLib.ReductiveGroup.unimodularRealPointsTopEquiv I hsub
  let μ₁ : Measure ↥(PaperLib.ReductiveGroup.unimodularRealPointsSubgroup I) := μ.map e.symm
  have hLat₁ : (PaperLib.ReductiveGroup.unimodularIntegralSubgroup I).IsLattice μ₁ :=
    PaperLib.ReductiveGroup.isLattice_unimodularIntegralSubgroup I hRed μ₁
  have hLat_map := (ContinuousMulEquiv.isLattice_map_iff e
    (PaperLib.ReductiveGroup.unimodularIntegralSubgroup I) μ₁).mpr hLat₁
  have hmap_meas : μ₁.map e = μ := by
    let me := e.toHomeomorph.toMeasurableEquiv
    change (μ.map me.symm).map me = μ
    rw [Measure.map_map me.measurable me.symm.measurable, me.self_comp_symm, Measure.map_id]
  rw [PaperLib.ReductiveGroup.map_unimodularIntegralSubgroup_topEquiv I hsub,
    hmap_meas] at hLat_map
  exact ((isArithmeticSubgroupOf_iff.mp hΓ).isLattice_iff μ).mpr hLat_map

/-- **Godement's Compactness Criterion** (A. Borel and Harish-Chandra, *Arithmetic subgroups of
algebraic groups*, Ann. of Math. (2) 75 (1962), 485–535, Theorem 11.8; R. Godement, *Domaines
fondamentaux des groupes arithmétiques*, Séminaire Bourbaki 15 (1962/63), Exp. 257).

For a connected reductive linear algebraic `ℚ`-group `G = Spec(H)` cut out in `GL_{n, ℚ}` by `I`,
an arithmetic subgroup `Γ ≤ G(ℝ)` is a uniform lattice if and only if `H` is `ℚ`-anisotropic. -/
@[megatheorem_corollary]
theorem godement_isUniformLattice_iff {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I))
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ) :
    Γ.IsUniformLattice ↔ IsRationalAnisotropic (generalLinearQuotient ℚ n I).obj := by
  refine ⟨fun hUnif φ h ↦
    PaperLib.ReductiveGroup.trivial_cocharacter_of_isUniformLattice I hΓ hUnif φ h, fun hAniso ↦ ?_⟩
  have hsub := subsingleton_groupLike_of_isRationalAnisotropic_of_reductive I hRed hAniso
  let e := PaperLib.ReductiveGroup.unimodularRealPointsTopEquiv I hsub
  obtain ⟨r, lam, hlam, t, K, ω, ht, hK, hω, hcov, -⟩ :=
    PaperLib.ReductiveGroup.borel_harish_chandra_siegel_fundamental_set I hRed Measure.haar
  rw [PaperLib.ReductiveGroup.unimodularCocharCone_eq_singleton_one_of_trivial I lam hlam ht
    (fun i ↦ hAniso (lam i))] at hcov
  have hKW : K * ({1} : Set ↥(PaperLib.ReductiveGroup.unimodularRealPointsSubgroup I)) * ω =
      K * ω := by simp
  rw [hKW] at hcov
  have hUnif₁ : (PaperLib.ReductiveGroup.unimodularIntegralSubgroup I).IsUniformLattice :=
    (Subgroup.isUniformLattice_iff_exists_isCompact_coe_mul_eq_univ _).mpr
      ⟨inferInstance, K * ω, hK.mul hω, hcov⟩
  have hUnif_int : (integralSubgroup I).IsUniformLattice := by
    have hmap := (Subgroup.isUniformLattice_map_continuousMulEquiv_iff e
      (PaperLib.ReductiveGroup.unimodularIntegralSubgroup I)).mpr hUnif₁
    rwa [PaperLib.ReductiveGroup.map_unimodularIntegralSubgroup_topEquiv I hsub] at hmap
  exact ((isArithmeticSubgroupOf_iff.mp hΓ).isUniformLattice_iff).mpr hUnif_int

/-- Every connected semisimple linear algebraic `ℚ`-group has trivial `ℚ`-character group. -/
theorem subsingleton_groupLike_of_semisimple {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hSS : TauCeti.semisimpleCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I)) :
    Subsingleton (GroupLike ℚ (generalLinearQuotient ℚ n I).obj) := by
  refine Subsingleton.intro fun x y ↦ ?_
  have hone : ∀ z : GroupLike ℚ (generalLinearQuotient ℚ n I).obj, z = 1 := fun z ↦ by
    apply GroupLike.ext; have hmem := GroupLike.sub_one_mem_derivedDefiningIdeal z
    rw [hSS.derivedDefiningIdeal_eq_bot] at hmem
    exact sub_eq_zero.mp (TauCeti.HopfIdeal.mem_bot.mp hmem)
  exact (hone x).trans (hone y).symm

/-- **Borel–Harish-Chandra for Connected Semisimple `ℚ`-Groups.** -/
@[megatheorem_corollary]
theorem isLattice_of_semisimple {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hSS : TauCeti.semisimpleCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I))
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ)
    (μ : Measure ↥(realPointsSubgroup I)) [μ.IsHaarMeasure] :
    Γ.IsLattice μ :=
  (borel_harish_chandra_isLattice_iff I hSS.reductive hΓ μ).mpr
    (subsingleton_groupLike_of_semisimple I hSS)

/-- Every arithmetic subgroup of `SL_{n, ℚ}` is a lattice for every Haar measure `μ`. -/
@[megatheorem_corollary]
theorem isLattice_specialLinear_of_isArithmeticSubgroupOf {n : ℕ}
    {Γ : Subgroup ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))}
    (hΓ : IsArithmeticSubgroupOf (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) Γ)
    (μ : Measure ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)))
    [μ.IsHaarMeasure] :
    Γ.IsLattice μ := by
  have heq : generalLinearQuotient ℚ n (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) =
      TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra ℚ n :=
    ObjectProperty.FullSubcategory.ext
      (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℚ n).symm
  have hRed : TauCeti.reductiveCommHopfAlgProperty ℚ
      (generalLinearQuotient ℚ n (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)) := by
    rw [heq]
    exact TauCeti.SpecialLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra ℚ n
  refine (borel_harish_chandra_isLattice_iff _ hRed hΓ μ).mpr ?_
  change Subsingleton (GroupLike ℚ (TauCeti.SpecialLinear.coordinateHopfAlgebra ℚ n))
  exact Subsingleton.intro fun x y ↦
    (TauCeti.SpecialLinear.groupLike_eq_one ℚ n x).trans
      (TauCeti.SpecialLinear.groupLike_eq_one ℚ n y).symm

/-- `integralSubgroup (SpecialLinear.definingHopfIdeal ℚ n)` is a lattice in `SL_n(ℝ)`. -/
@[megatheorem_corollary]
theorem isLattice_integralSubgroup_specialLinear (n : ℕ)
    (μ : Measure ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)))
    [μ.IsHaarMeasure] :
    (integralSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)).IsLattice μ :=
  isLattice_specialLinear_of_isArithmeticSubgroupOf (isArithmeticSubgroupOf_integralSubgroup _) μ

end HopfAlgebra

/-! #### `SL_n(ℤ) ≤ SL_n(ℝ)` -/

namespace Matrix.SpecialLinearGroup

private lemma mem_realPointsSubgroup_definingHopfIdeal_iff (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    g ∈ HopfAlgebra.realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) ↔
      (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  have h := TauCeti.SpecialLinear.mem_definingPointsSubgroup_iff_det_eq_one ℚ n
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g)
  rwa [MulEquiv.apply_symm_apply, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
    ← HopfAlgebra.mem_realPointsSubgroup_iff] at h

/-- Topological group isomorphism between `SL(Fin n, ℝ)` and `SL_{n,ℚ}(ℝ)`. -/
noncomputable def realPointsContinuousMulEquiv (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) ℝ ≃ₜ*
      ↥(HopfAlgebra.realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)) where
  toFun s := ⟨Matrix.SpecialLinearGroup.toGL s,
    (mem_realPointsSubgroup_definingHopfIdeal_iff n _).mpr s.2⟩
  invFun g := ⟨(g.1 : Matrix (Fin n) (Fin n) ℝ),
    (mem_realPointsSubgroup_definingHopfIdeal_iff n g.1).mp g.2⟩
  left_inv s := by ext i j; rfl
  right_inv g := by ext i j; rfl
  map_mul' a b := by ext i j; simp
  continuous_toFun := Matrix.SpecialLinearGroup.continuous_toGL.subtype_mk _
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

@[simp]
private lemma coe_realPointsContinuousMulEquiv_apply (n : ℕ)
    (s : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ((realPointsContinuousMulEquiv n s :
        ↥(HopfAlgebra.realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))) :
      Matrix.GeneralLinearGroup (Fin n) ℝ) = toGL s := by rfl

private lemma map_range_intCast_realPointsContinuousMulEquiv (n : ℕ) :
    (map (Int.castRingHom ℝ)).range.map (realPointsContinuousMulEquiv n).toMonoidHom =
      HopfAlgebra.integralSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨s₀, rfl⟩, rfl⟩
    rw [HopfAlgebra.mem_integralSubgroup_iff]
    refine ⟨toGL s₀, ?_⟩
    apply Units.ext; ext i j
    change (toGL (map (Int.castRingHom ℝ) s₀) : Matrix (Fin n) (Fin n) ℝ) i j =
      ((s₀ : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)) i j
    rw [map_apply]
    rfl
  · intro g hg
    rw [HopfAlgebra.mem_integralSubgroup_iff] at hg
    obtain ⟨g₀, hg₀⟩ := hg
    have hdet : (g₀ : Matrix (Fin n) (Fin n) ℤ).det = 1 := by
      apply Int.cast_injective (α := ℝ)
      have hd : (g.1 : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
        ((realPointsContinuousMulEquiv n).symm g).2
      have hgm : (g₀ : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ) =
          (g.1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        have hv := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) ℝ ↦
          (u : Matrix (Fin n) (Fin n) ℝ) i j) hg₀
        simpa [Matrix.GeneralLinearGroup.map_apply] using hv
      have hmd : ((g₀ : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)).det =
          ((g₀ : Matrix (Fin n) (Fin n) ℤ).det : ℝ) := by
        simpa [Int.coe_castRingHom] using
          (RingHom.map_det (Int.castRingHom ℝ) (g₀ : Matrix (Fin n) (Fin n) ℤ)).symm
      rw [hgm, hd] at hmd; exact_mod_cast hmd.symm
    refine ⟨map (Int.castRingHom ℝ) ⟨g₀, hdet⟩, ⟨⟨g₀, hdet⟩, rfl⟩, ?_⟩
    apply Subtype.ext; apply Units.ext; ext i j
    have hij := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) ℝ ↦
      (u : Matrix (Fin n) (Fin n) ℝ) i j) hg₀
    change ((toGL (map (Int.castRingHom ℝ) ⟨g₀, hdet⟩) :
        Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      ((g.1 : Matrix (Fin n) (Fin n) ℝ)) i j
    rw [← hij]
    change ((g₀ : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)) i j =
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g₀ :
        Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j
    simp [Matrix.GeneralLinearGroup.map_apply]

/-- **Borel–Harish-Chandra for `SL_n(ℝ)`.** -/
@[megatheorem_corollary]
theorem isLattice_of_isArithmeticSubgroup {n : ℕ}
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ)) [IsArithmeticSubgroup Γ]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] :
    Γ.IsLattice μ := by
  have : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := realPointsContinuousMulEquiv n
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have hΓ_arith : HopfAlgebra.IsArithmeticSubgroupOf
      (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) (Γ.map e.toMonoidHom) := by
    rw [HopfAlgebra.isArithmeticSubgroupOf_iff,
      ← map_range_intCast_realPointsContinuousMulEquiv n]
    exact (IsArithmeticSubgroup.is_commensurable (Γ := Γ)).map e.toMonoidHom
  exact (e.isLattice_map_iff Γ μ).mp
    (HopfAlgebra.isLattice_specialLinear_of_isArithmeticSubgroupOf hΓ_arith (μ.map e))

/-- `SL_n(ℤ)` is a lattice in `SL_n(ℝ)` for every Borel Haar measure `μ`. -/
@[megatheorem_corollary]
theorem isLattice_range_map_intCast (n : ℕ)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] :
    (map (Int.castRingHom ℝ) :
      Matrix.SpecialLinearGroup (Fin n) ℤ →*
        Matrix.SpecialLinearGroup (Fin n) ℝ).range.IsLattice μ :=
  isLattice_of_isArithmeticSubgroup _ μ

end Matrix.SpecialLinearGroup

/-! ### 3. Unmarked classical base cases and sharpness witnesses under standard Lean axioms -/

namespace Matrix.SpecialOrthogonalGroup

/-- `SO_n(ℤ)` carries the discrete subspace topology inside `SO_n(ℝ)`. -/
theorem discreteTopology_range_map_intCast (n : ℕ) :
    DiscreteTopology
      ↥(map (Int.castRingHom ℝ) :
        Matrix.specialOrthogonalGroup (Fin n) ℤ →*
          Matrix.specialOrthogonalGroup (Fin n) ℝ).range := by
  let Z := (map (Int.castRingHom ℝ) :
    Matrix.specialOrthogonalGroup (Fin n) ℤ →* Matrix.specialOrthogonalGroup (Fin n) ℝ).range
  refine discreteTopology_iff_isOpen_singleton.mpr fun γ₀ ↦ ?_
  let U : Set (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
    ⋂ i : Fin n, ⋂ j : Fin n,
      (fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        |(g : Matrix (Fin n) (Fin n) ℝ) i j - (γ₀.1 : Matrix (Fin n) (Fin n) ℝ) i j|) ⁻¹'
        Set.Iio (1 : ℝ)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_Iio.preimage ((continuous_subtype_val.matrix_elem i j).sub continuous_const).abs
  have hpre : ({γ₀} : Set ↥Z) = Subtype.val ⁻¹' U := by
    ext γ
    simp only [U, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_Iio]
    refine ⟨fun h ↦ by subst h; simp, fun h ↦ Subtype.ext (Subtype.ext ?_)⟩
    obtain ⟨m, hm⟩ := γ.2; obtain ⟨m₀, hm₀⟩ := γ₀.2; ext i j
    have hij := h i j; rw [← hm, ← hm₀] at hij ⊢
    simp only [map_apply, Int.coe_castRingHom] at hij ⊢
    have hint : |(m : Matrix (Fin n) (Fin n) ℤ) i j - (m₀ : Matrix (Fin n) (Fin n) ℤ) i j| < 1 :=
      by exact_mod_cast hij
    obtain ⟨_, _⟩ := abs_lt.mp hint
    have hzero : (m : Matrix (Fin n) (Fin n) ℤ) i j = (m₀ : Matrix (Fin n) (Fin n) ℤ) i j := by
      omega
    simp [hzero]
  rw [hpre]; exact hU.preimage continuous_subtype_val

/-- **Unconditional Compact Base Case (`SO_n(ℤ) ≤ SO_n(ℝ)`): Uniform Lattice.** -/
theorem isUniformLattice_range_map_intCast (n : ℕ) :
    (map (Int.castRingHom ℝ) :
      Matrix.specialOrthogonalGroup (Fin n) ℤ →*
        Matrix.specialOrthogonalGroup (Fin n) ℝ).range.IsUniformLattice :=
  (Subgroup.isUniformLattice_iff_isCocompact _).mpr
    ⟨discreteTopology_range_map_intCast n, inferInstance⟩

/-- **Unconditional Compact Base Case (`SO_n(ℤ) ≤ SO_n(ℝ)`): Haar Lattice.** -/
theorem isLattice_range_map_intCast (n : ℕ)
    [MeasurableSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.specialOrthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] :
    (map (Int.castRingHom ℝ) :
      Matrix.specialOrthogonalGroup (Fin n) ℤ →*
        Matrix.specialOrthogonalGroup (Fin n) ℝ).range.IsLattice μ := by
  have : SecondCountableTopology (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have := isUniformLattice_range_map_intCast n
  exact Subgroup.IsUniformLattice.isLattice _ μ

end Matrix.SpecialOrthogonalGroup

namespace HopfAlgebra

private lemma mem_realPointsSubgroup_specialOrthogonal_iff (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    g ∈ realPointsSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n) ↔
      (g : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have h := TauCeti.SpecialOrthogonal.mem_definingPointsSubgroup_iff (R := ℚ) (A := ℝ) (n := n)
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g)
  rwa [MulEquiv.apply_symm_apply, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
    ← mem_realPointsSubgroup_iff] at h

/-- `↥(realPointsSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n))` is compact. -/
theorem compactSpace_realPointsSubgroup_specialOrthogonal (n : ℕ) :
    CompactSpace ↥(realPointsSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)) := by
  let f : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      ↥(realPointsSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)) := fun s ↦
    ⟨⟨s.1, (s.1)ᵀ,
        (Matrix.mem_unitaryGroup_iff (A := s.1)).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp s.2).1,
        (Matrix.mem_unitaryGroup_iff' (A := s.1)).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp s.2).1⟩,
      (mem_realPointsSubgroup_specialOrthogonal_iff n _).mpr s.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (Units.continuous_iff.mpr
      ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩) _
  have hf_surj : Function.Surjective f := fun g ↦
    ⟨⟨(g.1 : Matrix (Fin n) (Fin n) ℝ),
      (mem_realPointsSubgroup_specialOrthogonal_iff n g.1).mp g.2⟩, by ext i j; rfl⟩
  exact Function.Surjective.compactSpace hf_cont hf_surj

/-- Under standard Lean axioms, `integralSubgroup (SpecialOrthogonal.definingHopfIdeal ℚ n)` is
both a uniform lattice and a Haar lattice in `SO_n(ℝ)`. -/
theorem isUniformLattice_and_isLattice_integralSubgroup_specialOrthogonal (n : ℕ)
    (μ : Measure ↥(realPointsSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)))
    [μ.IsHaarMeasure] :
    (integralSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)).IsUniformLattice ∧
      (integralSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)).IsLattice μ := by
  have := compactSpace_realPointsSubgroup_specialOrthogonal n
  have hU : (integralSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)).IsUniformLattice :=
    (Subgroup.isUniformLattice_iff_isCocompact _).mpr ⟨inferInstance, inferInstance⟩
  exact ⟨hU, Subgroup.IsUniformLattice.isLattice _ μ⟩

private lemma laurent_sq_add_sq_eq_one {a b : LaurentPolynomial ℚ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ p₀ q₀ : ℚ, a = LaurentPolynomial.C p₀ ∧ b = LaurentPolynomial.C q₀ := by
  classical
  have hmax_sq : ∀ (x : LaurentPolynomial ℚ) (M : ℤ), (∀ i ∈ x.coeff.support, i ≤ M) →
      (x ^ 2 : LaurentPolynomial ℚ).coeff (M + M) = (x.coeff M) ^ 2 := by
    intro x M hx; rw [sq, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    by_cases hM : M ∈ x.coeff.support
    · rw [Finset.sum_eq_single M, Finsupp.sum, Finset.sum_eq_single M]
      · simp [sq]
      · intro j hj hjM; have := hx j hj; have hne : M + j ≠ M + M := by omega
        simp [hne]
      · intro habs; exact (habs hM).elim
      · intro i hi hiM; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        have := hx i hi; have := hx j hj; have hne : i + j ≠ M + M := by omega
        simp [hne]
      · intro habs; exact (habs hM).elim
    · rw [Finsupp.notMem_support_iff.mp hM, zero_pow two_ne_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finsupp.sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have : i < M := lt_of_le_of_ne (hx i hi) fun he ↦ hM (he ▸ hi)
      have := hx j hj; have hne : i + j ≠ M + M := by omega
      simp [hne]
  have hsupp_le_zero : ∀ {u v : LaurentPolynomial ℚ}, u ^ 2 + v ^ 2 = 1 →
      ∀ k ∈ u.coeff.support ∪ v.coeff.support, k ≤ 0 := by
    intro u v huv k hk; by_contra! hpos
    let s := u.coeff.support ∪ v.coeff.support
    let M := s.max' ⟨k, hk⟩
    have hMpos : 0 < M := hpos.trans_le (s.le_max' k hk)
    have hc : (u ^ 2 + v ^ 2 : LaurentPolynomial ℚ).coeff (M + M) = 0 := by
      rw [huv, ← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply]
      simp [show M + M ≠ 0 by omega]
    have hadd : (u ^ 2 + v ^ 2 : LaurentPolynomial ℚ).coeff (M + M) =
        (u ^ 2 : LaurentPolynomial ℚ).coeff (M + M) +
          (v ^ 2 : LaurentPolynomial ℚ).coeff (M + M) := rfl
    rw [hadd,
      hmax_sq u M fun i hi ↦ s.le_max' i (Finset.mem_union_left _ hi),
      hmax_sq v M fun i hi ↦ s.le_max' i (Finset.mem_union_right _ hi)] at hc
    have hu0 : u.coeff M = 0 := by nlinarith [sq_nonneg (u.coeff M), sq_nonneg (v.coeff M)]
    have hv0 : v.coeff M = 0 := by nlinarith [sq_nonneg (u.coeff M), sq_nonneg (v.coeff M)]
    rcases Finset.mem_union.mp (s.max'_mem ⟨k, hk⟩) with huM | hvM
    · exact Finsupp.mem_support_iff.mp huM hu0
    · exact Finsupp.mem_support_iff.mp hvM hv0
  have hinv : (LaurentPolynomial.invert a) ^ 2 + (LaurentPolynomial.invert b) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  have hconst : ∀ x : LaurentPolynomial ℚ,
      (∀ k ∈ x.coeff.support, k ≤ 0) → (∀ k ∈ (LaurentPolynomial.invert x).coeff.support, k ≤ 0) →
        x = LaurentPolynomial.C (x.coeff 0) := fun x hle hinv_le ↦ by
    ext k; by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [LaurentPolynomial.C_apply, ite_eq_right_iff.mpr (fun hk ↦ (hk0 hk).elim)]
      by_contra hnz
      have hk_le : k ≤ 0 := hle k (Finsupp.mem_support_iff.mpr hnz)
      have hnk_le : -k ≤ 0 := hinv_le (-k) (Finsupp.mem_support_iff.mpr (by simpa using hnz))
      omega
  exact ⟨a.coeff 0, b.coeff 0,
    hconst a (fun k hk ↦ hsupp_le_zero h k (Finset.mem_union_left _ hk))
      (fun k hk ↦ hsupp_le_zero hinv k (Finset.mem_union_left _ hk)),
    hconst b (fun k hk ↦ hsupp_le_zero h k (Finset.mem_union_right _ hk))
      (fun k hk ↦ hsupp_le_zero hinv k (Finset.mem_union_right _ hk))⟩

private noncomputable def glShiftedGen' (n : ℕ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n
  | .inl ij =>
    TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
      (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X ij)) -
      algebraMap ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
        (if ij.1 = ij.2 then 1 else 0)
  | .inr ij =>
    HopfAlgebra.antipode ℚ (A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
        (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X ij))) -
      algebraMap ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
        (if ij.1 = ij.2 then 1 else 0)

private lemma point_apply_glShiftedGen' {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin n) A) (k : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := A) n).symm M).ofConv
      (glShiftedGen' n k) =
      match k with
      | .inl ij => (M : Matrix (Fin n) (Fin n) A) ij.1 ij.2 -
          (1 : Matrix (Fin n) (Fin n) A) ij.1 ij.2
      | .inr ij => (↑M⁻¹ : Matrix (Fin n) (Fin n) A) ij.1 ij.2 -
          (1 : Matrix (Fin n) (Fin n) A) ij.1 ij.2 := by
  have hone : ∀ ij : Fin n × Fin n,
      algebraMap ℚ A (if ij.1 = ij.2 then 1 else 0) = (1 : Matrix (Fin n) (Fin n) A) ij.1 ij.2 :=
    fun ij ↦ by by_cases h : ij.1 = ij.2 <;> simp [h, Matrix.one_apply]
  cases k with
  | inl ij =>
    rw [glShiftedGen', map_sub, AlgHom.commutes, hone ij]
    simp [TauCeti.GeneralLinear.pointsMulEquiv_symm_apply]
  | inr ij =>
    rw [glShiftedGen', map_sub, AlgHom.commutes, hone ij]; congr 1
    simpa using (TauCeti.GeneralLinear.coe_inv_pointsMulEquiv_apply (R := ℚ) (A := A) n
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := A) n).symm M) ij.1 ij.2).symm

private lemma aeval_glShiftedGen_surjective' (n : ℕ) :
    Function.Surjective (MvPolynomial.aeval (R := ℚ) (glShiftedGen' n)) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]; refine top_unique ?_
  rw [← TauCeti.GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X ℚ n,
    Algebra.adjoin_le_iff]
  rintro x (⟨ij, rfl⟩ | ⟨ij, rfl⟩)
  · have hmem : glShiftedGen' n (.inl ij) + algebraMap ℚ
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) (if ij.1 = ij.2 then (1 : ℚ) else 0) ∈
        Algebra.adjoin ℚ (Set.range (glShiftedGen' n)) :=
      add_mem (Algebra.subset_adjoin ⟨.inl ij, rfl⟩)
        (Subalgebra.algebraMap_mem _ (if ij.1 = ij.2 then (1 : ℚ) else 0))
    simpa [glShiftedGen', sub_add_cancel] using hmem
  · have hmem : glShiftedGen' n (.inr ij) + algebraMap ℚ
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) (if ij.1 = ij.2 then (1 : ℚ) else 0) ∈
        Algebra.adjoin ℚ (Set.range (glShiftedGen' n)) :=
      add_mem (Algebra.subset_adjoin ⟨.inr ij, rfl⟩)
        (Subalgebra.algebraMap_mem _ (if ij.1 = ij.2 then (1 : ℚ) else 0))
    simpa [glShiftedGen', sub_add_cancel] using hmem

/-- **`ℚ`-Anisotropy of `SO_{2, ℚ}`.** -/
theorem isRationalAnisotropic_specialOrthogonal_two :
    IsRationalAnisotropic
      (generalLinearQuotient ℚ 2 (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ 2)).obj := by
  intro φ h
  let I := TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ 2
  let pt : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] LaurentPolynomial ℚ) :=
    TauCeti.CommHopfAlgCat.quotientPointsHom
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 2) I
      (CommAlgCat.of ℚ (LaurentPolynomial ℚ)) (toConv φ.toAlgHom)
  have hpt_mem : pt ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 2) I
      (CommAlgCat.of ℚ (LaurentPolynomial ℚ)) := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; intro x hx
    rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply]
    change φ (Ideal.Quotient.mkₐ ℚ I.toIdeal x) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mpr hx), map_zero]
  let g := TauCeti.GeneralLinear.pointsMulEquiv 2 pt
  have hgSO : (g : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) ∈
      Matrix.specialOrthogonalGroup (Fin 2) (LaurentPolynomial ℚ) :=
    (TauCeti.SpecialOrthogonal.mem_definingPointsSubgroup_iff (R := ℚ)
      (A := LaurentPolynomial ℚ) (n := 2) pt).mp hpt_mem
  obtain ⟨hd, hskew, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hgSO
  obtain ⟨p₀, q₀, hp₀, hq₀⟩ := laurent_sq_add_sq_eq_one hsq
  have hentry : ∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) i j ∈
      (Algebra.ofId ℚ (LaurentPolynomial ℚ)).range := by
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨p₀, hp₀.symm⟩
    · exact ⟨q₀, hq₀.symm⟩
    · refine ⟨-q₀, ?_⟩
      have : (g : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) 1 0 = -LaurentPolynomial.C q₀ := by
        rw [← hq₀, hskew, neg_neg]
      simpa using this.symm
    · exact ⟨p₀, (hd.symm.trans hp₀).symm⟩
  have hinv_eq : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) =
      (g : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ))ᵀ := by
    have h10 : (g : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) 1 0 =
        -(g : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) 0 1 := by
      rw [hskew, neg_neg]
    have horth : (g : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ))ᵀ *
        (g : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) = 1 := by
      apply Matrix.ext
      rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
          Matrix.one_apply]
      · simp only [↓reduceIte]
        rw [h10, mul_neg, neg_mul, neg_neg, ← sq, ← sq]; exact hsq
      · simp only [Fin.zero_ne_one, ↓reduceIte]
        rw [← hd, h10]; ring
      · simp only [Fin.zero_ne_one.symm, ↓reduceIte]
        rw [← hd, h10]; ring
      · simp only [↓reduceIte]
        rw [← hd, ← sq, ← sq, add_comm]; exact hsq
    exact (left_inv_eq_right_inv horth g.val_inv).symm
  have hgen_mem : ∀ k, pt.ofConv (glShiftedGen' 2 k) ∈
      (Algebra.ofId ℚ (LaurentPolynomial ℚ)).range := by
    intro k
    have hev := point_apply_glShiftedGen' (A := LaurentPolynomial ℚ) 2 g k
    rw [MulEquiv.symm_apply_apply] at hev; rw [hev]
    have h1 : ∀ ij : Fin 2 × Fin 2, (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) ij.1 ij.2 ∈
        (Algebra.ofId ℚ (LaurentPolynomial ℚ)).range := fun ij ↦ by
      by_cases hij : ij.1 = ij.2 <;> simp [hij, Matrix.one_apply]
    cases k with
    | inl ij => exact sub_mem (hentry ij.1 ij.2) (h1 ij)
    | inr ij =>
      change (↑g⁻¹ : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) ij.1 ij.2 -
        (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)) ij.1 ij.2 ∈
          (Algebra.ofId ℚ (LaurentPolynomial ℚ)).range
      rw [hinv_eq, Matrix.transpose_apply]
      exact sub_mem (hentry ij.2 ij.1) (h1 ij)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ I.toIdeal h
  obtain ⟨P, rfl⟩ := aeval_glShiftedGen_surjective' 2 x
  have hsub : (pt.ofConv.comp (MvPolynomial.aeval (R := ℚ) (glShiftedGen' 2))).range ≤
      (Algebra.ofId ℚ (LaurentPolynomial ℚ)).range := by
    rw [← Algebra.map_top, ← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X]
    exact hgen_mem k
  have hφx : φ (Ideal.Quotient.mkₐ ℚ I.toIdeal (MvPolynomial.aeval (R := ℚ) (glShiftedGen' 2) P)) =
      pt.ofConv (MvPolynomial.aeval (R := ℚ) (glShiftedGen' 2) P) :=
    (TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 2) I
      (CommAlgCat.of ℚ (LaurentPolynomial ℚ)) (toConv φ.toAlgHom) _).symm
  obtain ⟨r, hr⟩ := hsub ⟨P, rfl⟩
  change algebraMap ℚ (LaurentPolynomial ℚ) r =
    pt.ofConv (MvPolynomial.aeval (R := ℚ) (glShiftedGen' 2) P) at hr
  have hc := congrArg (Coalgebra.counit (R := ℚ)) (hφx.trans hr.symm)
  rw [CoalgHomClass.counit_comp_apply, Bialgebra.counit_algebraMap] at hc
  rw [hφx, ← hr, hc]

/-! #### Diagonal `ℚ`-torus cocharacter helper and sharpness witnesses for `GL₁` and `SL₂` -/

private def diagTorusHom {n : ℕ} (w : Fin n → ℤ) (A : Type*) [CommRing A] :
    Aˣ →* Matrix.GeneralLinearGroup (Fin n) A where
  toFun u :=
    { val := Matrix.diagonal fun i ↦ ((u ^ w i : Aˣ) : A)
      inv := Matrix.diagonal fun i ↦ (((u ^ w i)⁻¹ : Aˣ) : A)
      val_inv := by simp [Matrix.diagonal_mul_diagonal]
      inv_val := by simp [Matrix.diagonal_mul_diagonal] }
  map_one' := by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' u v := by
    ext i j; by_cases h : i = j
    · subst h; simp [mul_zpow]
    · simp [Matrix.diagonal_apply, Matrix.mul_apply, h]

private lemma diagTorusHom_map_apply {n : ℕ} (w : Fin n → ℤ) {A B : Type*}
    [CommRing A] [CommRing B] (φ : A →+* B) (u : Aˣ) :
    diagTorusHom w B (Units.map φ.toMonoidHom u) =
      Matrix.GeneralLinearGroup.map φ (diagTorusHom w A u) := by
  apply Units.ext; ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  change (Matrix.diagonal fun k ↦ (((Units.map φ.toMonoidHom u) ^ w k : Bˣ) : B)) i j =
    φ ((Matrix.diagonal fun k ↦ ((u ^ w k : Aˣ) : A)) i j)
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, ← map_zpow]
    rfl
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma not_isRationalAnisotropic_of_diagTorus {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (w : Fin n → ℤ) (i₀ : Fin n) (hi₀ : w i₀ = 1)
    (hmem : ∀ (A : CommAlgCat.{0} ℚ) (u : Aˣ),
      diagTorusHom w A u ∈ TauCeti.GeneralLinear.hopfIdealPointsSubgroup n I A) :
    ¬ IsRationalAnisotropic (generalLinearQuotient ℚ n I).obj := by
  intro hAniso
  let Gm : CommHopfAlgCat.{0} ℚ := CommHopfAlgCat.of ℚ (LaurentPolynomial ℚ)
  let K : CommHopfAlgCat.{0} ℚ := (generalLinearQuotient ℚ n I).obj
  let β : ∀ A : CommAlgCat.{0} ℚ, WithConv (Gm →ₐ[ℚ] A) →* WithConv (K →ₐ[ℚ] A) := fun A ↦
    ((TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I A).symm.toMonoidHom.comp
      ((diagTorusHom w A).codRestrict _ (hmem A))).comp
      (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := A)).toMonoidHom
  let α : TauCeti.HopfAlgebra.pointsFunctor (R := ℚ) (H := Gm) ⟶
      TauCeti.HopfAlgebra.pointsFunctor (R := ℚ) (H := K) :=
    { app := fun A ↦ GrpCat.ofHom (β A)
      naturality := fun {A B} f ↦ by
        apply GrpCat.hom_ext; ext (p : WithConv (Gm →ₐ[ℚ] A)) : 1
        change β B (AlgHom.mapValue (H := Gm) f.hom p) = AlgHom.mapValue (H := K) f.hom (β A p)
        apply (TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I B).injective
        apply Subtype.ext
        have hrhs := TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv_mapPoints n I f (β A p)
        change TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I B
          (AlgHom.mapValue (H := K) f.hom (β A p)) = _ at hrhs
        rw [hrhs, TauCeti.GeneralLinear.coe_mapHopfIdealPointsSubgroup]
        dsimp only [β, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.codRestrict_apply]
        have hself : (TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I A)
            ((TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I A).symm
              ((diagTorusHom w A).codRestrict _ (hmem A)
                (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := A) p))) =
            (diagTorusHom w A).codRestrict _ (hmem A)
              (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := A) p) :=
          (TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I A).apply_symm_apply _
        rw [MulEquiv.apply_symm_apply, hself, TauCeti.MultiplicativeGroup.pointsMulEquiv_mapValue]
        exact diagTorusHom_map_apply w f.hom.toRingHom _ }
  let ψ : K ⟶ Gm := TauCeti.CommHopfAlgCat.homOfPointsMap α
  let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let p₂ : WithConv (Gm →ₐ[ℚ] ℚ) :=
    (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℚ)).symm u₂
  have hp_one : β (CommAlgCat.of ℚ ℚ) p₂ = (1 : WithConv (K →ₐ[ℚ] ℚ)) := by
    change (α.app (CommAlgCat.of ℚ ℚ)).hom p₂ = (1 : WithConv (K →ₐ[ℚ] ℚ))
    rw [← TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap α]
    apply WithConv.ext; ext k
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply, hAniso ψ.hom k, AlgHom.commutes,
      AlgHom.convOne_apply]
  have hmat := congrArg (fun q ↦
    ((TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of ℚ ℚ) q).1 :
      Matrix (Fin n) (Fin n) ℚ) i₀ i₀) hp_one
  have hlhs : ((TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of ℚ ℚ)
      (β (CommAlgCat.of ℚ ℚ) p₂)).1 : Matrix (Fin n) (Fin n) ℚ) i₀ i₀ = 2 := by
    dsimp only [β, p₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.codRestrict_apply]
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    simp [diagTorusHom, hi₀, u₂]
  have hrhs : ((TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of ℚ ℚ) 1).1 :
      Matrix (Fin n) (Fin n) ℚ) i₀ i₀ = 1 := by simp
  linarith [hmat, hlhs, hrhs]

/-- `GroupLike ℚ O(GL_{1, ℚ})` is nontrivial (witnessed by the determinant character). -/
theorem nontrivial_groupLike_generalLinear_one :
    Nontrivial (GroupLike ℚ
      (generalLinearQuotient ℚ 1
        (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))).obj) := by
  let q := CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1) ⊥
  let d : GroupLike ℚ (generalLinearQuotient ℚ 1 ⊥).obj :=
    q.hom.mapGroupLike (TauCeti.GeneralLinear.determinantGroupLike ℚ 1)
  refine ⟨⟨d, 1, fun hd1 ↦ ?_⟩⟩
  let g₂ : Matrix.GeneralLinearGroup (Fin 1) ℚ := diagTorusHom (fun _ ↦ 1) ℚ
    (Units.mk0 (2 : ℚ) (by norm_num))
  have hmem : g₂ ∈ TauCeti.GeneralLinear.hopfIdealPointsSubgroup 1
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1)) ℚ := by
    rw [TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff]
    intro x hx; rw [TauCeti.HopfIdeal.mem_bot.mp hx, map_zero]
  let pt := (TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv 1 ⊥
    (CommAlgCat.of ℚ ℚ)).symm ⟨g₂, hmem⟩
  have hpt_mk : ∀ x, pt.ofConv (q.hom x) =
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 1).symm g₂).ofConv x := fun x ↦ by
    have happ := congrArg (fun r : WithConv (_ →ₐ[ℚ] ℚ) ↦ r.ofConv x)
      (TauCeti.GeneralLinear.quotientPointsHom_hopfIdealPointsSubgroupMulEquiv_symm
        1 ⊥ (CommAlgCat.of ℚ ℚ) ⟨g₂, hmem⟩)
    rwa [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply,
      ← CommHopfAlgCat.mkQuotient_apply] at happ
  have hev := congrArg (fun z : GroupLike ℚ _ ↦ pt.ofConv z.1) hd1
  simp only [GroupLike.val_one, map_one, d, BialgHom.val_mapGroupLike] at hev
  rw [hpt_mk, TauCeti.GeneralLinear.point_apply_determinantGroupLike (R := ℚ) (A := ℚ),
    ← TauCeti.GeneralLinear.pointsMulEquiv_apply, MulEquiv.apply_symm_apply] at hev
  norm_num [g₂, diagTorusHom] at hev

/-- `GL_{1, ℚ}` is not `ℚ`-anisotropic (`𝔾_{m, ℚ} ≅ GL_{1, ℚ}`). -/
theorem not_isRationalAnisotropic_generalLinear_one :
    ¬ IsRationalAnisotropic
      (generalLinearQuotient ℚ 1
        (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))).obj := by
  refine not_isRationalAnisotropic_of_diagTorus ⊥ (fun _ ↦ 1) 0 rfl fun A u ↦ ?_
  rw [TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff]
  intro x hx; rw [TauCeti.HopfIdeal.mem_bot.mp hx, map_zero]

end HopfAlgebra

namespace Matrix.GeneralLinearGroup

/-- `GL₁(ℤ)` has finite image `{±1}` inside `GL₁(ℝ)`. -/
theorem finite_range_map_intCast_fin_one :
    Finite ↥(map (Int.castRingHom ℝ) :
      Matrix.GeneralLinearGroup (Fin 1) ℤ →*
        Matrix.GeneralLinearGroup (Fin 1) ℝ).range := by
  have : Finite (Matrix.GeneralLinearGroup (Fin 1) ℤ) := by
    let toIntUnits : Matrix.GeneralLinearGroup (Fin 1) ℤ → ℤˣ := fun u ↦
      ⟨(u : Matrix (Fin 1) (Fin 1) ℤ) 0 0, (↑u⁻¹ : Matrix (Fin 1) (Fin 1) ℤ) 0 0, by
        simpa [Matrix.mul_apply] using
          congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ ↦ M 0 0) u.val_inv, by
        simpa [Matrix.mul_apply] using
          congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ ↦ M 0 0) u.inv_val⟩
    refine Finite.of_injective toIntUnits fun u v huv ↦ Units.ext ?_
    ext i j; fin_cases i; fin_cases j; exact congrArg Units.val huv
  exact Set.finite_range _

/-- `GL₁(ℝ) ≅ ℝˣ` is not compact. -/
theorem not_compactSpace_fin_one_real :
    ¬ CompactSpace (Matrix.GeneralLinearGroup (Fin 1) ℝ) := by
  intro hcomp
  let f : Matrix.GeneralLinearGroup (Fin 1) ℝ → ℝ := fun g ↦ (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  obtain ⟨B, hB⟩ := (isCompact_univ.image (Units.continuous_val.matrix_elem 0 0 :
    Continuous f)).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0 + 1)
  have hm0 : (m : ℝ) ≠ 0 := by have := le_max_right B 0; linarith
  let g : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
    ⟨Matrix.of fun _ _ ↦ (m : ℝ), Matrix.of fun _ _ ↦ (m : ℝ)⁻¹, by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hm0], by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, inv_mul_cancel₀ hm0]⟩
  have hg_le : (m : ℝ) ≤ B := by simpa [f, g] using hB ⟨g, Set.mem_univ g, rfl⟩
  have := le_max_left B 0; linarith

private lemma commensurable_bot_range_map_intCast_fin_one :
    (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℝ)).Commensurable
      (map (Int.castRingHom ℝ)).range :=
  Subgroup.Commensurable.bot_left_iff.mpr finite_range_map_intCast_fin_one

/-- `GL₁(ℤ)` is not cocompact in `GL₁(ℝ)`. -/
theorem not_isCocompact_range_map_intCast_fin_one :
    ¬ (map (Int.castRingHom ℝ) :
      Matrix.GeneralLinearGroup (Fin 1) ℤ →*
        Matrix.GeneralLinearGroup (Fin 1) ℝ).range.IsCocompact := by
  have := locallyCompactSpace_generalLinear_real' 1
  rw [← commensurable_bot_range_map_intCast_fin_one.isCocompact_iff, Subgroup.isCocompact_bot_iff]
  exact not_compactSpace_fin_one_real

/-- **Sharpness Witness 1 (Uniform Lattice):** `GL₁(ℤ)` is not a uniform lattice in `GL₁(ℝ)`. -/
theorem not_isUniformLattice_range_map_intCast_fin_one :
    ¬ (map (Int.castRingHom ℝ) :
      Matrix.GeneralLinearGroup (Fin 1) ℤ →*
        Matrix.GeneralLinearGroup (Fin 1) ℝ).range.IsUniformLattice := fun h ↦
  not_isCocompact_range_map_intCast_fin_one h.toIsCocompact

/-- **Sharpness Witness 1 (Haar Lattice):** `GL₁(ℤ) = {±1}` is not a Haar lattice in `GL₁(ℝ)`. -/
theorem not_isLattice_range_map_intCast_fin_one
    (μ : Measure (Matrix.GeneralLinearGroup (Fin 1) ℝ)) [μ.IsHaarMeasure] :
    ¬ (map (Int.castRingHom ℝ) :
      Matrix.GeneralLinearGroup (Fin 1) ℤ →*
        Matrix.GeneralLinearGroup (Fin 1) ℝ).range.IsLattice μ := by
  have := locallyCompactSpace_generalLinear_real' 1
  have := secondCountableTopology_generalLinear_real' 1
  have := borelSpace_generalLinear_real' 1
  have : NoncompactSpace (Matrix.GeneralLinearGroup (Fin 1) ℝ) :=
    not_compactSpace_iff.mp not_compactSpace_fin_one_real
  rw [← commensurable_bot_range_map_intCast_fin_one.isLattice_iff μ]
  exact Subgroup.not_isLattice_bot_of_measure_univ_eq_top
    (MeasureTheory.measure_univ_of_isMulLeftInvariant μ)

end Matrix.GeneralLinearGroup

namespace HopfAlgebra

private noncomputable def botRealPointsContinuousMulEquiv (n : ℕ) :
    ↥(realPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))) ≃ₜ*
      Matrix.GeneralLinearGroup (Fin n) ℝ where
  toFun g := g.1
  invFun g := ⟨g, by simp [realPointsSubgroup_bot]⟩
  left_inv g := by ext i j; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private lemma botRealPointsContinuousMulEquiv_toMonoidHom (n : ℕ) :
    (botRealPointsContinuousMulEquiv n).toMonoidHom = (realPointsSubgroup ⊥).subtype := by
  ext g; rfl

/-- `integralSubgroup ⊥` for `n = 1` is not a uniform lattice. -/
theorem not_isUniformLattice_integralSubgroup_bot_one :
    ¬ (integralSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))).IsUniformLattice := by
  rw [← Subgroup.isUniformLattice_map_continuousMulEquiv_iff (botRealPointsContinuousMulEquiv 1),
    botRealPointsContinuousMulEquiv_toMonoidHom, map_subtype_integralSubgroup,
    realPointsSubgroup_bot, top_inf_eq]
  exact Matrix.GeneralLinearGroup.not_isUniformLattice_range_map_intCast_fin_one

/-- `integralSubgroup ⊥` for `n = 1` is not a Haar lattice for any Haar measure `μ`. -/
theorem not_isLattice_integralSubgroup_bot_one
    (μ : Measure ↥(realPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))))
    [μ.IsHaarMeasure] :
    ¬ (integralSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))).IsLattice μ := by
  have := secondCountableTopology_generalLinear_real' 1
  have := borelSpace_generalLinear_real' 1
  let e := botRealPointsContinuousMulEquiv 1
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have hmap : (integralSubgroup ⊥).map e.toMonoidHom =
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range := by
    rw [botRealPointsContinuousMulEquiv_toMonoidHom, map_subtype_integralSubgroup,
      realPointsSubgroup_bot, top_inf_eq]
  rw [← e.isLattice_map_iff _ μ, hmap]
  exact Matrix.GeneralLinearGroup.not_isLattice_range_map_intCast_fin_one (μ.map e)

/-- `SL_{2, ℚ}` is not `ℚ`-anisotropic, witnessed by `t ↦ diag(t, t⁻¹)`. -/
theorem not_isRationalAnisotropic_specialLinear_two :
    ¬ IsRationalAnisotropic
      (generalLinearQuotient ℚ 2 (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2)).obj := by
  refine not_isRationalAnisotropic_of_diagTorus (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2)
    ![1, -1] 0 rfl fun A u ↦ ?_
  have h := TauCeti.SpecialLinear.mem_definingPointsSubgroup_iff_det_eq_one ℚ 2
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := A) 2).symm (diagTorusHom ![1, -1] A u))
  rw [MulEquiv.apply_symm_apply, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
    ← TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff] at h
  exact h.mpr (by simp [diagTorusHom])

/-- `integralSubgroup (SpecialLinear.definingHopfIdeal ℚ 2)` is not cocompact in `SL₂(ℝ)`. -/
theorem not_isCocompact_integralSubgroup_specialLinear_two :
    ¬ (integralSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2)).IsCocompact := by
  intro hco
  let I := TauCeti.SpecialLinear.definingHopfIdeal ℚ 2
  obtain ⟨K, hK, hK_univ⟩ := Subgroup.IsCocompact.exists_isCompact_mul_eq_univ (integralSubgroup I)
  let f : ↥(realPointsSubgroup I) → ℝ := fun c ↦
    |(↑c.1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1| + |(↑c.1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 1|
  have hinv_c : Continuous
      (fun c : ↥(realPointsSubgroup I) ↦ (↑c.1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)
  have hf : Continuous f := ((hinv_c.matrix_elem 0 1).abs).add ((hinv_c.matrix_elem 1 1).abs)
  obtain ⟨B, hB⟩ := (hK.image hf).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0 + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by have := le_max_right B 0; linarith
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  let s_m : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨!![(m : ℝ), 0; 0, (m : ℝ)⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ hm0]⟩
  let a_m : ↥(realPointsSubgroup I) := Matrix.SpecialLinearGroup.realPointsContinuousMulEquiv 2 s_m
  obtain ⟨c, hcK, γ, hγ, hca⟩ := Set.mem_mul.mp
    (show a_m ∈ K * (integralSubgroup I : Set ↥(realPointsSubgroup I)) from
      hK_univ.symm ▸ Set.mem_univ a_m)
  rw [← Matrix.SpecialLinearGroup.map_range_intCast_realPointsContinuousMulEquiv 2] at hγ
  obtain ⟨_, ⟨γ₀, rfl⟩, rfl⟩ := hγ
  have hγ_eq : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀ :
      Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (↑c.1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * s_m.1 :=
    congrArg (fun x : ↥(realPointsSubgroup I) ↦ (x.1 : Matrix (Fin 2) (Fin 2) ℝ))
      (eq_inv_mul_of_mul_eq hca)
  have hcol0 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀ :
      Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      (↑c.1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (m : ℝ)⁻¹ := by
    rw [hγ_eq]; simp [s_m, Matrix.mul_apply, Fin.sum_univ_two]
  have hcol1 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀ :
      Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (↑c.1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (m : ℝ)⁻¹ := by
    rw [hγ_eq]; simp [s_m, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have hd := γ₀.2; rwa [Matrix.det_fin_two] at hd
  have hcol_nz : (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ≠ 0 ∨
      (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := by
    by_contra! hboth; rw [hboth.1, hboth.2] at hdet; norm_num at hdet
  have hone_int : (1 : ℤ) ≤ |(γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1| +
      |(γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1| := by
    rcases hcol_nz with h01 | h11
    · have := Int.one_le_abs h01; have := abs_nonneg ((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1); omega
    · have := Int.one_le_abs h11; have := abs_nonneg ((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1); omega
  have hone_real : (1 : ℝ) ≤
      |((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀ :
          Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1| +
        |((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀ :
          Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1| := by
    change (1 : ℝ) ≤ |((γ₀ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 1| +
      |((γ₀ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1 1|
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    exact_mod_cast hone_int
  rw [hcol0, hcol1, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le),
    ← add_mul] at hone_real
  have hfc : f c ≤ B := hB ⟨c, hcK, rfl⟩
  have hmul_le : (m : ℝ) ≤ f c := by
    have := mul_le_mul_of_nonneg_right hone_real hm_pos.le
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ hm0, mul_one] at this
  have := le_max_left B 0; linarith

/-- `integralSubgroup (SpecialLinear.definingHopfIdeal ℚ 2)` is not uniform in `SL₂(ℝ)`. -/
theorem not_isUniformLattice_integralSubgroup_specialLinear_two :
    ¬ (integralSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2)).IsUniformLattice :=
  fun h ↦ not_isCocompact_integralSubgroup_specialLinear_two h.toIsCocompact

end HopfAlgebra

namespace Matrix.SpecialLinearGroup

/-- **Sharpness Witness 2 (Non-Cocompactness of `SL₂(ℤ) ≤ SL₂(ℝ)`).** -/
theorem not_isCocompact_range_map_intCast_fin_two :
    ¬ (map (Int.castRingHom ℝ) :
      Matrix.SpecialLinearGroup (Fin 2) ℤ →*
        Matrix.SpecialLinearGroup (Fin 2) ℝ).range.IsCocompact := by
  rw [← Subgroup.isCocompact_map_continuousMulEquiv_iff (realPointsContinuousMulEquiv 2),
    map_range_intCast_realPointsContinuousMulEquiv 2]
  exact HopfAlgebra.not_isCocompact_integralSubgroup_specialLinear_two

/-- **Sharpness Witness 2 (Uniform Lattice):** `SL₂(ℤ)` is not a uniform lattice in `SL₂(ℝ)`. -/
theorem not_isUniformLattice_range_map_intCast_fin_two :
    ¬ (map (Int.castRingHom ℝ) :
      Matrix.SpecialLinearGroup (Fin 2) ℤ →*
        Matrix.SpecialLinearGroup (Fin 2) ℝ).range.IsUniformLattice := fun h ↦
  not_isCocompact_range_map_intCast_fin_two h.toIsCocompact

/-- No arithmetic subgroup `Γ ≤ SL₂(ℝ)` is a uniform lattice. -/
theorem not_isUniformLattice_of_isArithmeticSubgroup_fin_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) [IsArithmeticSubgroup Γ] :
    ¬ Γ.IsUniformLattice := by
  let e := realPointsContinuousMulEquiv 2
  rw [← Subgroup.isUniformLattice_map_continuousMulEquiv_iff e]
  have hcomm : (Γ.map e.toMonoidHom).Commensurable
      (HopfAlgebra.integralSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2)) := by
    rw [← map_range_intCast_realPointsContinuousMulEquiv 2]
    exact (IsArithmeticSubgroup.is_commensurable (Γ := Γ)).map e.toMonoidHom
  rw [hcomm.isUniformLattice_iff]
  exact HopfAlgebra.not_isUniformLattice_integralSubgroup_specialLinear_two

end Matrix.SpecialLinearGroup
