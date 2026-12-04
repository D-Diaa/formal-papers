module

public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.Ample
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation

import PaperLib.AlgebraicGeometry.CartierDivisor.OrderSupport
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Existence of Ample Line Bundles from the Theorem of the Cube

Over an algebraically closed field `K`, any abelian variety `A` whose line bundles satisfy the
universal cube identity admits an ample (and hence also symmetric ample) line-bundle class:

1. Because `A` is smooth over `Spec K`, every stalk `𝒪_{A,x}` is a regular local ring and hence
   a UFD by Auslander–Buchsbaum (`IsRegularLocalRing.uniqueFactorizationMonoid`), making `A`
   locally factorial and normal.
2. Given any nonempty affine open `U ⊆ A`, the complement `A \ U` contains only finitely many
   codimension-one points; summing their Weil divisors and transporting across the locally
   factorial Weil–Cartier isomorphism produces an effective Cartier divisor `D` whose canonical
   section `s_D ∈ Γ(𝒪_A(D), ⊤)` has exact nonvanishing locus `U` (by algebraic Hartogs' principle
   and separatedness of `A`).
3. Pulling back `cubeDefect A [L] = 1` along `a ↦ (a, x, -x)` yields the theorem of the square
   `t_x^* [L] * t_{-x}^* [L] = [L]^2` for every `K`-rational point `x` of `A`. Covering every point
   of `A` by translates `t_x⁻¹(U) ∩ t_{-x}⁻¹(U)` proves that `[L]` is ample.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.pullback_rightTranslation_mul_inv`: the theorem of the
  square `t_x^* L * t_{-x}^* L = L ^ 2` for any cube-satisfying line-bundle class `L` and
  `K`-rational point `x` of `A`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_isAmple_of_forall_satisfiesCubeIdentity`:
  existence of an ample line-bundle class on `A` over an algebraically closed field `K` assuming
  the universal cube identity on `A`.
* `TauCeti.AlgebraicGeometry.AbelianVariety`:
  `exists_symmetric_isAmple_of_forall_satisfiesCubeIdentity` — existence of a symmetric,
  cube-satisfying, ample line-bundle class on `A` over an algebraically closed field `K`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TopologicalSpace Opposite Order GrpObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

section AmpleFromCube

/-- Every abelian variety over a field `K` is separated over `Spec ℤ`, so its absolute diagonal is
affine and intersections of affine opens are affine. -/
private lemma isAffineHom_diagonal_terminal_from (A : AbelianVariety K) :
    IsAffineHom (pullback.diagonal (terminal.from A.toScheme)) := by
  have _ : IsSeparated (terminal.from (Spec (.of K))) :=
    IsSeparated.of_isAffineHom (terminal.from (Spec (.of K)))
  have _ : IsSeparated (terminal.from A.toScheme) := by
    rw [← terminal.comp_from A.toOver.hom]
    exact inferInstance
  have _ : IsClosedImmersion (pullback.diagonal (terminal.from A.toScheme)) := inferInstance
  infer_instance

/-- Every stalk of an abelian variety `A` over a field `K` is a UFD (via smoothness and the
general Auslander–Buchsbaum theorem). -/
private lemma uniqueFactorizationMonoid_stalk (A : AbelianVariety K) (x : A.toScheme) :
    UniqueFactorizationMonoid (A.toScheme.presheaf.stalk x) := by
  have _ : IsRegularLocalRing (A.toScheme.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth A.toOver.hom x
  exact IsRegularLocalRing.uniqueFactorizationMonoid (A.toScheme.presheaf.stalk x)

/-- If `W ≤ V` are affine opens of a scheme `X` and the restriction map `Γ(X, V) ⟶ Γ(X, W)` is
an isomorphism, then `W = V`. -/
private lemma eq_of_isAffineOpen_of_isIso_res {X : Scheme.{u}} {W V : X.Opens}
    (hW : IsAffineOpen W) (hV : IsAffineOpen V) (hWV : W ≤ V)
    (hiso : IsIso (X.presheaf.map (homOfLE hWV).op)) : W = V := by
  have heq : Spec.map (X.presheaf.map (homOfLE hWV).op) ≫ hV.fromSpec = hW.fromSpec :=
    hV.map_fromSpec hW (homOfLE hWV).op
  have _ : IsIso (Spec.map (X.presheaf.map (homOfLE hWV).op)) :=
    Scheme.Spec.map_isIso (X.presheaf.map (homOfLE hWV).op).op
  apply Opens.ext
  rw [← hW.range_fromSpec, ← hV.range_fromSpec, ← heq, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, Set.range_eq_univ.mpr
      (Scheme.Hom.surjective (Spec.map (X.presheaf.map (homOfLE hWV).op))),
    Set.image_univ]

/-- Every nonempty affine open `U` of an abelian variety `A` is the exact nonvanishing locus of a
global section of an invertible sheaf on `A`. -/
private lemma exists_lineBundle_nonvanishingLocus_eq_affineOpen (A : AbelianVariety K)
    {U : A.toScheme.Opens} (hU : IsAffineOpen U) (hUne : (U : Set A.toScheme).Nonempty) :
    ∃ (L : InvertibleSheaf A.toScheme) (s : Γ(L.obj, ⊤)), L.obj.nonvanishingLocus s = U := by
  classical
  have _ : IsAffineHom (pullback.diagonal (terminal.from A.toScheme)) :=
    isAffineHom_diagonal_terminal_from A
  have _ : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have _ : IsLocallyNoetherian A.toScheme := LocallyOfFiniteType.isLocallyNoetherian A.toOver.hom
  have _ : AlgebraicGeometry.IsNoetherian A.toScheme := ⟨⟩
  have _ : ∀ x : A.toScheme, UniqueFactorizationMonoid (A.toScheme.presheaf.stalk x) :=
    uniqueFactorizationMonoid_stalk A
  have _ : IsNormalScheme A.toScheme := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  -- Only finitely many codimension-one points lie outside `U`.
  let Z : Set A.toScheme := (U : Set A.toScheme)ᶜ
  have hZ_closed : IsClosed Z := U.isOpen.isClosed_compl
  have hZ_cl_ne : closure Z ≠ Set.univ := by
    rw [hZ_closed.closure_eq]
    intro htop
    obtain ⟨u, hu⟩ := hUne
    have : u ∈ Z := htop.symm ▸ Set.mem_univ u
    exact this hu
  have _ : QuasiSober Z := ⟨fun {T} hT_irr hT_cl ↦ by
    have hcl : IsClosed (Subtype.val '' T) :=
      hZ_closed.isClosedEmbedding_subtypeVal.isClosedMap T hT_cl
    have hirr : IsIrreducible (Subtype.val '' T) :=
      hT_irr.image Subtype.val continuous_subtype_val.continuousOn
    obtain ⟨y, hy⟩ := QuasiSober.sober hirr hcl
    have hyT : y ∈ Subtype.val '' T := hcl.closure_eq ▸ hy.mem
    obtain ⟨z, hzT, rfl⟩ := hyT
    refine ⟨z, ?_⟩
    rw [IsGenericPoint]
    have himg : Subtype.val '' closure ({z} : Set Z) = Subtype.val '' T := by
      rw [← hZ_closed.isClosedEmbedding_subtypeVal.closure_image_eq, Set.image_singleton]
      exact hy
    exact Set.image_injective.mpr Subtype.val_injective himg⟩
  have hfin_pts : {x ∈ Z | coheight x = 1}.Finite :=
    TopologicalSpace.NoetherianSpace.finite_coheight_one_of_closure_ne_univ hZ_cl_ne
  have hfin : {η : CodimensionOnePoint A.toScheme | η.1 ∉ U}.Finite :=
    (hfin_pts.preimage Subtype.val_injective.injOn).subset fun y hy ↦ ⟨hy, y.2⟩
  let S : Finset (CodimensionOnePoint A.toScheme) := hfin.toFinset
  have hmemS (η : CodimensionOnePoint A.toScheme) : η ∈ S ↔ η.1 ∉ U := by
    simp [S]
  let DW : SchemeWeilDivisor A.toScheme := ∑ η ∈ S, WeilDivisor.ofPoint η
  have hDW_coeff (η : CodimensionOnePoint A.toScheme) :
      WeilDivisor.coeff DW η = if η ∈ S then 1 else 0 := by
    dsimp only [DW]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, WeilDivisor.coeff_add, ih]
      by_cases hηa : η = a
      · subst hηa
        simp [WeilDivisor.coeff_ofPoint_self, ha]
      · rw [WeilDivisor.coeff_ofPoint_of_ne hηa, zero_add]
        simp [hηa]
  have hDW_nonneg : 0 ≤ DW := by
    rw [WeilDivisor.nonneg_iff]
    intro η
    rw [hDW_coeff η]
    split_ifs <;> omega
  let D : Scheme.CartierDivisor A.toScheme :=
    (Scheme.CartierDivisor.equivWeilDivisorOfLocallyFactorial A.toScheme).symm DW
  have hD_weil : D.toWeilDivisor = DW :=
    (Scheme.CartierDivisor.equivWeilDivisorOfLocallyFactorial A.toScheme).apply_symm_apply DW
  have hD_eff : D.IsEffective := by
    rw [← Scheme.CartierDivisor.isEffective_iff_equivWeilOfLocallyFactorial,
      Scheme.CartierDivisor.equivWeilDivisorOfLocallyFactorial_apply, hD_weil]
    exact hDW_nonneg
  let I := hD_eff.idealSheaf
  let hI := hD_eff.isEffectiveCartier_idealSheaf
  let L := hI.divisorLineBundle
  let s := hI.canonicalSection
  refine ⟨L, s, ?_⟩
  have hnv : L.obj.nonvanishingLocus s = D.trivialOpen := by
    apply SetLike.ext
    intro x
    dsimp only [L, s]
    rw [hI.nonvanishingLocus_canonicalSection]
    change x ∉ (I.support : Set A.toScheme) ↔ x ∈ D.trivialOpen
    rw [← hD_eff.support_eq_idealSheaf_support, Scheme.CartierDivisor.support_def]
    simp
  rw [hnv]
  apply le_antisymm
  · -- `D.trivialOpen ≤ U`: if `x ∈ D.trivialOpen`, take an affine open `V ∋ x` inside
    -- `D.trivialOpen`; then `V` and `V ⊓ U` have the same codimension-one points, so Hartogs
    -- makes `Γ(A, V) ⟶ Γ(A, V ⊓ U)` bijective, forcing `V ⊓ U = V`.
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ :=
      A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hx D.trivialOpen.isOpen
    have hDV : D |_ V = 0 := Scheme.CartierDivisor.le_trivialOpen_iff.mp hVle
    have hcodim : ∀ η : CodimensionOnePoint A.toScheme, (η : A.toScheme) ∈ V →
        (η : A.toScheme) ∈ V ⊓ U := fun η hηV ↦ by
      refine ⟨hηV, ?_⟩
      by_contra hηU
      have _ : Nonempty V := ⟨⟨η.1, hηV⟩⟩
      have hord : WeilDivisor.coeff D.toWeilDivisor η = 0 := by
        have h1 : Scheme.rationalUnitClass A.toScheme V (Additive.ofMul 1) = D |_ V := by
          simp [hDV]
        rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord D η hηV 1 h1]
        simp
      rw [hD_weil, hDW_coeff η] at hord
      simp [(hmemS η).mpr hηU] at hord
    have hVU_ne_set : ((V ⊓ U : A.toScheme.Opens) : Set A.toScheme).Nonempty :=
      nonempty_preirreducible_inter V.isOpen U.isOpen ⟨x, hxV⟩ hUne
    have _ : Nonempty (V ⊓ U : A.toScheme.Opens) := ⟨⟨hVU_ne_set.choose, hVU_ne_set.choose_spec⟩⟩
    have _ : Nonempty V := ⟨⟨x, hxV⟩⟩
    have hgenVU : genericPoint A.toScheme ∈ V ⊓ U :=
      (genericPoint_specializes hVU_ne_set.choose).mem_open (V ⊓ U).isOpen hVU_ne_set.choose_spec
    have hVU_aff : IsAffineOpen (V ⊓ U) := hV.inf hU
    let ρ := A.toScheme.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
    have hρ_inj : Function.Injective ρ.hom := by
      intro a b hab
      apply A.toScheme.germToFunctionField_injective V
      have hfa := A.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_left : V ⊓ U ≤ V))
        (genericPoint A.toScheme) hgenVU a
      have hfb := A.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_left : V ⊓ U ≤ V))
        (genericPoint A.toScheme) hgenVU b
      exact hfa.symm.trans ((congrArg (A.toScheme.germToFunctionField (V ⊓ U)) hab).trans hfb)
    have hρ_surj : Function.Surjective ρ.hom := fun a ↦ by
      let q := A.toScheme.germToFunctionField (V ⊓ U) a
      have hord : ∀ η : CodimensionOnePoint A.toScheme, (η : A.toScheme) ∈ V →
          0 ≤ A.toScheme.ord q η := fun η hηV ↦
        Scheme.ord_germToFunctionField_nonneg a (hcodim η hηV)
      obtain ⟨b, hb⟩ :=
        Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs (U := V) hord
      refine ⟨b, A.toScheme.germToFunctionField_injective (V ⊓ U) ?_⟩
      exact (A.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_left : V ⊓ U ≤ V))
        (genericPoint A.toScheme) hgenVU b).trans hb
    have _ : IsIso ρ := (ConcreteCategory.isIso_iff_bijective ρ).mpr ⟨hρ_inj, hρ_surj⟩
    have hVU_eq : V ⊓ U = V := eq_of_isAffineOpen_of_isIso_res hVU_aff hV inf_le_left inferInstance
    exact (hVU_eq.symm ▸ hxV).2
  · -- `U ≤ D.trivialOpen`: on any local equation neighborhood `W ≤ U`, `D` has order 0 at all
    -- codimension-one points, so Hartogs makes the local equation a regular unit.
    intro x hxU
    obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
    obtain ⟨V, hxV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hf
    have _ : Nonempty V := ⟨⟨x, hxV⟩⟩
    let W : A.toScheme.Opens := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    have _ : Nonempty W := ⟨⟨x, hxW⟩⟩
    have hDW_eq : D |_ W = Scheme.rationalUnitClass A.toScheme W (Additive.ofMul f) :=
      (Scheme.CartierDivisor.rationalUnitClass_eq_of_le inf_le_right hV).symm
    have hord0 : ∀ η : CodimensionOnePoint A.toScheme, (η : A.toScheme) ∈ W →
        A.toScheme.ord (f : A.toScheme.functionField) η = 0 := fun η hηW ↦ by
      have h1 := Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord D η hηW f hDW_eq.symm
      have hnotS : η ∉ S := fun h ↦ (hmemS η).mp h hηW.1
      rw [← h1, hD_weil, hDW_coeff η]
      simp [hnotS]
    obtain ⟨u, hu⟩ := Scheme.exists_unit_germToFunctionField_of_isNormalScheme (U := W) hord0
    have huf : Units.map (A.toScheme.germToFunctionField W).hom u = f := Units.ext hu
    have hDW0 : D |_ W = 0 := by
      rw [hDW_eq, ← huf, Scheme.rationalUnitClass_germToFunctionField_eq_zero]
    exact Scheme.CartierDivisor.le_trivialOpen_iff.mpr hDW0 hxW

open scoped MonObj GrpObj

/-- **Theorem of the square (symmetric form)** deduced from the cube identity: if `L ∈ Pic(A)`
satisfies `SatisfiesCubeIdentity A L` and `x` is a `K`-rational point of `A`, then
`t_x^* L * t_{-x}^* L = L ^ 2`. -/
public theorem pullback_rightTranslation_mul_inv (A : AbelianVariety K)
    {L : LineBundleClass A.toScheme} (hL : SatisfiesCubeIdentity A L)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    LineBundleClass.pullback (TauCeti.rightTranslation x).hom.left L *
      LineBundleClass.pullback (TauCeti.rightTranslation x⁻¹).hom.left L = L ^ 2 := by
  let cx : A.toOver ⟶ A.toOver := toUnit A.toOver ≫ x
  let cx' : A.toOver ⟶ A.toOver := toUnit A.toOver ≫ x⁻¹
  let φ₁₂ : A.toOver ⟶ (prod A A).toOver :=
    CartesianMonoidalCategory.lift (𝟙 A.toOver) cx ≫ eqToHom (prod_toOver A A).symm
  let φ : A.toOver ⟶ (prod (prod A A) A).toOver :=
    CartesianMonoidalCategory.lift φ₁₂ cx' ≫ eqToHom (prod_toOver (prod A A) A).symm
  have hq₁ : φ ≫ Hom.toOverHom (cubeProj₁ A) = 𝟙 A.toOver := by
    rw [cubeProj₁_def, Hom.toOverHom_comp]
    dsimp only [φ, φ₁₂, prod.fst]
    simp
  have hq₂ : φ ≫ Hom.toOverHom (cubeProj₂ A) = cx := by
    rw [cubeProj₂_def, Hom.toOverHom_comp]
    dsimp only [φ, φ₁₂, prod.fst, prod.snd]
    simp
  have hq₃ : φ ≫ Hom.toOverHom (cubeProj₃ A) = cx' := by
    rw [cubeProj₃_def]
    dsimp only [φ, prod.snd]
    simp
  have hq₁₂ : φ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A) =
      (TauCeti.rightTranslation x).hom := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hq₁, hq₂, TauCeti.rightTranslation_hom]
  have hq₁₃ : φ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₃ A) =
      (TauCeti.rightTranslation x⁻¹).hom := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hq₁, hq₃, TauCeti.rightTranslation_hom]
  have hq₂₃ : φ ≫ Hom.toOverHom (cubeProj₂ A * cubeProj₃ A) =
      toUnit A.toOver ≫ (MonObj.one : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hq₂, hq₃]
    dsimp only [cx, cx']
    rw [← MonObj.comp_mul, mul_inv_cancel]
    rfl
  have hq₁₂₃ : φ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) = 𝟙 A.toOver := by
    rw [Hom.toOverHom_mul, Hom.toOverHom_mul, MonObj.comp_mul, MonObj.comp_mul, hq₁, hq₂, hq₃]
    dsimp only [cx, cx']
    rw [mul_assoc, ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one, mul_one]
  have hconst (y : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
      LineBundleClass.pullback (toUnit A.toOver ≫ y).left L = 1 := by
    rw [Over.comp_left, ← LineBundleClass.pullback_comp]
    have htriv : LineBundleClass.pullback y.left L = 1 :=
      (LineBundleClass.subsingleton_spec_of_isLocalRing K).elim
        (a := LineBundleClass.pullback y.left L) (b := 1)
    rw [htriv, LineBundleClass.pullback_one]
  have hpb := congrArg (LineBundleClass.pullback φ.left) (satisfiesCubeIdentity_iff.mp hL)
  rw [cubeDefect_def, LineBundleClass.pullback_one] at hpb
  simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_comp, ← Over.comp_left] at hpb
  change LineBundleClass.pullback
        (φ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A)).left L *
      (LineBundleClass.pullback (φ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A)).left L)⁻¹ *
      (LineBundleClass.pullback (φ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₃ A)).left L)⁻¹ *
      (LineBundleClass.pullback (φ ≫ Hom.toOverHom (cubeProj₂ A * cubeProj₃ A)).left L)⁻¹ *
      LineBundleClass.pullback (φ ≫ Hom.toOverHom (cubeProj₁ A)).left L *
      LineBundleClass.pullback (φ ≫ Hom.toOverHom (cubeProj₂ A)).left L *
      LineBundleClass.pullback (φ ≫ Hom.toOverHom (cubeProj₃ A)).left L = 1 at hpb
  rw [hq₁₂₃, hq₁₂, hq₁₃, hq₂₃, hq₁, hq₂, hq₃] at hpb
  have hid : Over.Hom.left (𝟙 A.toOver) = 𝟙 A.toScheme := rfl
  rw [hid, LineBundleClass.pullback_id,
    hconst (MonObj.one : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver), hconst x, hconst x⁻¹,
    inv_one, mul_one, mul_one, mul_one] at hpb
  have hpb' : (LineBundleClass.pullback (TauCeti.rightTranslation x).hom.left L *
      LineBundleClass.pullback (TauCeti.rightTranslation x⁻¹).hom.left L)⁻¹ * L ^ 2 = 1 := by
    rw [sq, _root_.mul_inv_rev, ← hpb]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  exact eq_of_inv_mul_eq_one hpb'

/-- Over an algebraically closed field `K`, if every line-bundle class on an abelian variety `A`
satisfies the universal cube identity, then `A` admits an ample line-bundle class. -/
public theorem exists_isAmple_of_forall_satisfiesCubeIdentity [IsAlgClosed K]
    (A : AbelianVariety K)
    (hcube : ∀ L : LineBundleClass A.toScheme, SatisfiesCubeIdentity A L) :
    ∃ L : LineBundleClass A.toScheme, L.IsAmple := by
  have _ : IsAffineHom (pullback.diagonal (terminal.from A.toScheme)) :=
    isAffineHom_diagonal_terminal_from A
  have _ : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  obtain ⟨_, ⟨U, hU, rfl⟩, h0U, -⟩ :=
    A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_top A.zeroPoint)
      (⊤ : A.toScheme.Opens).isOpen
  obtain ⟨L, s, hLs⟩ :=
    exists_lineBundle_nonvanishingLocus_eq_affineOpen A hU ⟨A.zeroPoint, h0U⟩
  refine ⟨LineBundleClass.mk L, inferInstance, fun y ↦ ?_⟩
  -- Find a `K`-rational point `p` in `closure {y}`.
  obtain ⟨p_sch, hp_w, hp_cl⟩ :=
    (isClosed_closure (s := ({y} : Set A.toScheme))).isLocallyClosed.exists_rationalPoint_mem
      A.toOver.hom ⟨y, subset_closure rfl⟩
  let p : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver :=
    Over.homMk p_sch (by simpa only [Over.tensorUnit_hom] using hp_w)
  -- Pick a `K`-rational point `x` such that both `p * x ∈ U` and `p * x⁻¹ ∈ U`.
  let τp : A.toScheme ⟶ A.toScheme := (TauCeti.leftTranslation p).hom.left
  let σp : A.toScheme ⟶ A.toScheme := (ι[A.toOver] ≫ (TauCeti.leftTranslation p).hom).left
  have _ : IsIso τp := ((Over.forget (Spec (.of K))).mapIso (TauCeti.leftTranslation p)).isIso_hom
  have _ : IsIso σp := by
    have hinv_id : ι[A.toOver] ≫ ι[A.toOver] = 𝟙 A.toOver := by
      rw [← Hom.inv_def, GrpObj.inv_eq_inv, _root_.inv_inv]
    have _ : IsIso (ι[A.toOver] : A.toOver ⟶ A.toOver) := ⟨⟨ι[A.toOver], hinv_id, hinv_id⟩⟩
    have _ : IsIso (ι[A.toOver] ≫ (TauCeti.leftTranslation p).hom) := inferInstance
    exact (Over.forget (Spec (.of K))).map_isIso (ι[A.toOver] ≫ (TauCeti.leftTranslation p).hom)
  let W₁ : A.toScheme.Opens := τp ⁻¹ᵁ U
  let W₂ : A.toScheme.Opens := σp ⁻¹ᵁ U
  have hW₁_ne : (W₁ : Set A.toScheme).Nonempty := by
    obtain ⟨w, hw⟩ := (Scheme.Hom.surjective τp) A.zeroPoint
    exact ⟨w, show τp w ∈ U from hw.symm ▸ h0U⟩
  have hW₂_ne : (W₂ : Set A.toScheme).Nonempty := by
    obtain ⟨w, hw⟩ := (Scheme.Hom.surjective σp) A.zeroPoint
    exact ⟨w, show σp w ∈ U from hw.symm ▸ h0U⟩
  have hW₁₂_ne : ((W₁ ⊓ W₂ : A.toScheme.Opens) : Set A.toScheme).Nonempty :=
    nonempty_preirreducible_inter W₁.isOpen W₂.isOpen hW₁_ne hW₂_ne
  obtain ⟨x_sch, hx_w, hx_mem⟩ :=
    (W₁ ⊓ W₂).isOpen.isLocallyClosed.exists_rationalPoint_mem A.toOver.hom hW₁₂_ne
  let x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver :=
    Over.homMk x_sch (by simpa only [Over.tensorUnit_hom] using hx_w)
  -- Form `t_x^* s ⊗ t_{-x}^* s` of `t_x^* L ⊗ t_{-x}^* L`, whose class is `[L]^2`.
  let tx : A.toScheme ⟶ A.toScheme := (TauCeti.rightTranslation x).hom.left
  let tx' : A.toScheme ⟶ A.toScheme := (TauCeti.rightTranslation x⁻¹).hom.left
  have _ : IsIso tx := ((Over.forget (Spec (.of K))).mapIso (TauCeti.rightTranslation x)).isIso_hom
  have _ : IsIso tx' :=
    ((Over.forget (Spec (.of K))).mapIso (TauCeti.rightTranslation x⁻¹)).isIso_hom
  let E₁ : InvertibleSheaf A.toScheme := (InvertibleSheaf.pullback tx).obj L
  let E₂ : InvertibleSheaf A.toScheme := (InvertibleSheaf.pullback tx').obj L
  let E : InvertibleSheaf A.toScheme := InvertibleSheaf.tensorProduct E₁ E₂
  let s₁ : Γ(E₁.obj, ⊤) := tx.pullbackSectionsLE L.obj ⊤ ⊤ tx.preimage_top.ge s
  let s₂ : Γ(E₂.obj, ⊤) := tx'.pullbackSectionsLE L.obj ⊤ ⊤ tx'.preimage_top.ge s
  let u : Γ(E.obj, ⊤) := InvertibleSheaf.tmulSection E₁ E₂ ⊤ s₁ s₂
  have hE_cls : LineBundleClass.mk E = LineBundleClass.mk L ^ 2 := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk]
    exact pullback_rightTranslation_mul_inv A (hcube (LineBundleClass.mk L)) x
  have hs₁_nv : E₁.obj.nonvanishingLocus s₁ = tx ⁻¹ᵁ U := by
    change ((Scheme.Modules.pullback tx).obj L.obj).nonvanishingLocus
      (tx.pullbackSectionsLE L.obj ⊤ ⊤ tx.preimage_top.ge s) = _
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq, hLs]
  have hs₂_nv : E₂.obj.nonvanishingLocus s₂ = tx' ⁻¹ᵁ U := by
    change ((Scheme.Modules.pullback tx').obj L.obj).nonvanishingLocus
      (tx'.pullbackSectionsLE L.obj ⊤ ⊤ tx'.preimage_top.ge s) = _
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq, hLs]
  have hu_nv : E.obj.nonvanishingLocus u = tx ⁻¹ᵁ U ⊓ tx' ⁻¹ᵁ U := by
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection, hs₁_nv, hs₂_nv]
  have hu_aff : IsAffineOpen (E.obj.nonvanishingLocus u) := by
    rw [hu_nv]
    exact (hU.preimage tx).inf (hU.preimage tx')
  have hp_in : p_sch (IsLocalRing.closedPoint K) ∈ tx ⁻¹ᵁ U ⊓ tx' ⁻¹ᵁ U := by
    have hpx_eq : p ≫ (TauCeti.rightTranslation x).hom = x ≫ (TauCeti.leftTranslation p).hom := by
      rw [TauCeti.comp_rightTranslation_hom, TauCeti.comp_leftTranslation_hom,
        toUnit_unique (toUnit _) (𝟙 _), Category.id_comp, Category.id_comp]
    have hpx'_eq : p ≫ (TauCeti.rightTranslation x⁻¹).hom =
        x ≫ ι[A.toOver] ≫ (TauCeti.leftTranslation p).hom := by
      rw [TauCeti.comp_rightTranslation_hom, ← Category.assoc, TauCeti.comp_leftTranslation_hom,
        ← Hom.inv_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp, Category.id_comp]
    let pt : Spec (.of K) := IsLocalRing.closedPoint K
    have h1 : (p_sch ≫ tx) pt = (x_sch ≫ τp) pt :=
      congrArg (fun g : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver ↦ g.left pt) hpx_eq
    have h2 : (p_sch ≫ tx') pt = (x_sch ≫ σp) pt :=
      congrArg (fun g : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver ↦ g.left pt) hpx'_eq
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1 h2
    exact ⟨show tx (p_sch pt) ∈ U from h1.symm ▸ hx_mem.1,
      show tx' (p_sch pt) ∈ U from h2.symm ▸ hx_mem.2⟩
  have hy_in : y ∈ E.obj.nonvanishingLocus u := by
    rw [hu_nv]
    obtain ⟨w, hw_mem, hw_sing⟩ :=
      mem_closure_iff.mp hp_cl (tx ⁻¹ᵁ U ⊓ tx' ⁻¹ᵁ U : Set A.toScheme)
        (tx ⁻¹ᵁ U ⊓ tx' ⁻¹ᵁ U).isOpen hp_in
    exact (Set.mem_singleton_iff.mp hw_sing) ▸ hw_mem
  exact ⟨2, by omega, E, hE_cls, u, hy_in, hu_aff⟩

/-- Over an algebraically closed field `K`, if every line-bundle class on an abelian variety `A`
satisfies the universal cube identity, then `A` admits a symmetric, cube-satisfying, ample
line-bundle class `M`. -/
public theorem exists_symmetric_isAmple_of_forall_satisfiesCubeIdentity [IsAlgClosed K]
    (A : AbelianVariety K)
    (hcube : ∀ L : LineBundleClass A.toScheme, SatisfiesCubeIdentity A L) :
    ∃ M : LineBundleClass A.toScheme,
      M.IsAmple ∧ IsSymmetricLineBundle A M ∧ SatisfiesCubeIdentity A M := by
  obtain ⟨L, hL⟩ := exists_isAmple_of_forall_satisfiesCubeIdentity A hcube
  let M := L * LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L
  exact ⟨M, hL.mul (isAmple_pullback_mulBy_neg_one hL),
    isSymmetricLineBundle_mul_pullback_neg_one A L, hcube M⟩

end AmpleFromCube

end

end AbelianVariety

end TauCeti.AlgebraicGeometry
