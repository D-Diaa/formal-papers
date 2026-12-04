module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace

import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyDegree
import PaperLib.AlgebraicGeometry.Scheme.Group.FrobeniusKernel
import TauCeti.AlgebraicGeometry.Frobenius.Twist
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
import TauCeti.AlgebraicGeometry.RationalPoint.FixedField

/-!
# Finite-Field-Extension Point Trace on Abelian Varieties

For an abelian variety `B` over an algebraically closed field `Ω` and a finite extension of
`Ω`-algebra fields `E → F`, this module constructs the canonical group homomorphism
`pointTraceHom E F B` sending `Spec F`-valued `Ω`-points of `B` to `Spec E`-valued `Ω`-points of
`B`, together with its positive integer multiplier `pointTraceMult Ω E F B`, such that base-changed
`E`-valued points are multiplied by `pointTraceMult Ω E F B` and `pointTraceHom` commutes with
compatible pairs of `Ω`-algebra automorphisms of `E` and `F`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.pointTraceMult`: the positive integer multiplier of
  the finite-field-extension point trace across `E → F`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.pointTraceMult_pos`: positivity of `pointTraceMult`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.pointTraceHom`: the finite-field-extension point trace
  homomorphism `(SF ⟶ B.toOver) →* (SE ⟶ B.toOver)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.pointTraceHom_res`: on `E`-valued points pulled back to
  `Spec F`, `pointTraceHom` acts as `mulBy B (pointTraceMult Ω E F B)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.pointTraceHom_equivariant`: equivariance of
  `pointTraceHom` under compatible `Ω`-algebra automorphisms of `E` and `F`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_pointTrace_hom`: bundled existential packaging
  of `pointTraceHom`, `pointTraceMult_pos`, `pointTraceHom_res`, and `pointTraceHom_equivariant`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open IntermediateField TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

section Helpers

private noncomputable abbrev specOver (Ω L : Type u) [Field Ω] [Field L] [Algebra Ω L] :
    Over (Spec (.of Ω)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω L)))

private noncomputable def specOverMap {Ω L M : Type u} [Field Ω] [Field L] [Field M]
    [Algebra Ω L] [Algebra Ω M] (φ : L →ₐ[Ω] M) :
    specOver Ω M ⟶ specOver Ω L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : L →+* M)))
    (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap])

private lemma specOverMap_id (Ω L : Type u) [Field Ω] [Field L] [Algebra Ω L] :
    specOverMap (AlgHom.id Ω L) = 𝟙 (specOver Ω L) := by
  ext
  exact Spec.map_id (.of L)

private lemma specOverMap_comp {Ω L M N : Type u} [Field Ω] [Field L] [Field M] [Field N]
    [Algebra Ω L] [Algebra Ω M] [Algebra Ω N] (φ : L →ₐ[Ω] M) (ψ : M →ₐ[Ω] N) :
    specOverMap (ψ.comp φ) = specOverMap ψ ≫ specOverMap φ := by
  ext
  exact Spec.map_comp (CommRingCat.ofHom (φ : L →+* M)) (CommRingCat.ofHom (ψ : M →+* N))

private noncomputable def specOverPrecompHom {Ω L M : Type u} [Field Ω] [Field L] [Field M]
    [Algebra Ω L] [Algebra Ω M] (φ : L →ₐ[Ω] M) (G : Over (Spec (.of Ω))) [GrpObj G] :
    (specOver Ω L ⟶ G) →* (specOver Ω M ⟶ G) where
  toFun x := specOverMap φ ≫ x
  map_one' := MonObj.comp_one (specOverMap φ)
  map_mul' x y := MonObj.comp_mul (specOverMap φ) x y

private lemma specOverPrecompHom_apply {Ω L M : Type u} [Field Ω] [Field L] [Field M]
    [Algebra Ω L] [Algebra Ω M] (φ : L →ₐ[Ω] M) (G : Over (Spec (.of Ω))) [GrpObj G]
    (x : specOver Ω L ⟶ G) :
    specOverPrecompHom φ G x = specOverMap φ ≫ x :=
  rfl

private lemma toOverHom_pow {K : Type u} [Field K] {A B : AbelianVariety K}
    (f : A ⟶ B) (m : ℕ) :
    Hom.toOverHom (f ^ m) = (Hom.toOverHom f) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Hom.toOverHom_one]
  | succ m ih => rw [pow_succ, pow_succ, Hom.toOverHom_mul, ih]

private lemma comp_toOverHom_mulBy_nat {K : Type u} [Field K] {B : AbelianVariety K}
    {Z : Over (Spec (.of K))} (y : Z ⟶ B.toOver) (m : ℕ) :
    y ≫ Hom.toOverHom (mulBy B m) = y ^ m := by
  rw [mulBy_eq_zpow, zpow_natCast, toOverHom_pow, Hom.toOverHom_id, MonObj.comp_pow,
    Category.comp_id]

/-! ### Minimal purely inseparable Frobenius exponent -/

private lemma exists_forall_pow_expChar_mem_separableClosure (E F : Type u) [Field E] [Field F]
    [Algebra E F] [FiniteDimensional E F] :
    ∃ r : ℕ, ∀ z : F, z ^ (ringExpChar E) ^ r ∈ separableClosure E F := by
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.of_finite E F
  have : IsPurelyInseparable (separableClosure E F) F := separableClosure.isPurelyInseparable E F
  have : ExpChar (separableClosure E F) (ringExpChar E) :=
    expChar_of_injective_algebraMap (algebraMap E (separableClosure E F)).injective (ringExpChar E)
  have : ExpChar F (ringExpChar E) :=
    expChar_of_injective_algebraMap (algebraMap E F).injective (ringExpChar E)
  let b := Module.finBasis (separableClosure E F) F
  choose n hn using fun i ↦ IsPurelyInseparable.pow_mem (separableClosure E F) (ringExpChar E) (b i)
  classical
  let R : ℕ := Finset.univ.sup n
  refine ⟨R, fun z ↦ ?_⟩
  rw [← b.sum_repr z]
  simp_rw [Algebra.smul_def]
  rw [sum_pow_char_pow]
  refine (separableClosure E F).toSubfield.sum_mem fun i _ ↦ ?_
  rw [mul_pow]
  refine (separableClosure E F).toSubfield.mul_mem
    ((separableClosure E F).toSubfield.pow_mem (b.repr z i).2 _) ?_
  obtain ⟨y, hy⟩ := hn i
  have hle : n i ≤ R := Finset.le_sup (f := n) (Finset.mem_univ i)
  have hsplit : R = n i + (R - n i) := (Nat.add_sub_cancel' hle).symm
  rw [hsplit, pow_add, pow_mul, ← hy]
  exact (separableClosure E F).toSubfield.pow_mem y.2 _

/-- The minimal exponent `r : ℕ` such that `z ^ (ringExpChar E) ^ r ∈ separableClosure E F` for
every `z : F`. -/
noncomputable def pointTraceInsepExp (E F : Type u) [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F] : ℕ := by
  classical
  exact Nat.find (exists_forall_pow_expChar_mem_separableClosure E F)

private lemma pow_insepExp_mem_separableClosure (E F : Type u) [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F] (z : F) :
    z ^ (ringExpChar E) ^ pointTraceInsepExp E F ∈ separableClosure E F := by
  classical
  exact Nat.find_spec (exists_forall_pow_expChar_mem_separableClosure E F) z

private lemma insepExp_eq_zero_of_expChar_eq_one (E F : Type u) [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F] (hq : ringExpChar E = 1) :
    pointTraceInsepExp E F = 0 := by
  classical
  have : ExpChar E 1 := hq ▸ ringExpChar.expChar E
  have : CharZero E := charZero_of_expChar_one' E
  have h0 : ∀ z : F, z ^ (ringExpChar E) ^ 0 ∈ separableClosure E F := fun z ↦ by
    rw [pow_zero, pow_one, mem_separableClosure_iff]
    exact Algebra.IsSeparable.isSeparable E z
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ h0)

private lemma mem_separableClosure_iff_of_equiv {E F : Type u} [Field E] [Field F] [Algebra E F]
    (eE : E ≃+* E) (eF : F ≃+* F)
    (he : ∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x)) (z : F) :
    eF z ∈ separableClosure E F ↔ z ∈ separableClosure E F := by
  have hcomp : RingHom.comp (algebraMap E F) eE.toRingHom =
      RingHom.comp eF.toRingHom (algebraMap E F) :=
    RingHom.ext fun x ↦ (he x).symm
  have hcomp' : RingHom.comp (algebraMap E F) eE.symm.toRingHom =
      RingHom.comp eF.symm.toRingHom (algebraMap E F) := by
    ext x
    apply eF.injective
    simpa using he (eE.symm x)
  rw [mem_separableClosure_iff, mem_separableClosure_iff]
  refine ⟨fun h ↦ ?_, IsSeparable.of_equiv_equiv eE eF hcomp⟩
  have h' := IsSeparable.of_equiv_equiv eE.symm eF.symm hcomp' h
  rwa [RingEquiv.symm_apply_apply] at h'

private lemma coe_algebraMap_separableClosure {Ω E F : Type u} [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] (c : Ω) :
    (algebraMap Ω (separableClosure E F) c : F) = algebraMap Ω F c := by
  rw [IsScalarTower.algebraMap_apply Ω E (separableClosure E F) c]
  exact (IsScalarTower.algebraMap_apply Ω E F c).symm

private noncomputable def separableClosureValAlgHom (Ω E F : Type u) [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] :
    separableClosure E F →ₐ[Ω] F where
  toRingHom := (separableClosure E F).val.toRingHom
  commutes' c := coe_algebraMap_separableClosure (E := E) c

private noncomputable def separableClosureEquivOfEquiv {Ω E F : Type u} [Field Ω]
    [Field E] [Field F] [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F]
    (eE : E ≃ₐ[Ω] E) (eF : F ≃ₐ[Ω] F)
    (he : ∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x)) :
    separableClosure E F ≃ₐ[Ω] separableClosure E F where
  toFun x := ⟨eF x.1, (mem_separableClosure_iff_of_equiv eE.toRingEquiv eF.toRingEquiv he x.1).mpr
    x.2⟩
  invFun x := ⟨eF.symm x.1,
    (mem_separableClosure_iff_of_equiv eE.toRingEquiv eF.toRingEquiv he (eF.symm x.1)).mp
      ((eF.apply_symm_apply x.1).symm ▸ x.2)⟩
  left_inv x := Subtype.ext (eF.symm_apply_apply x.1)
  right_inv x := Subtype.ext (eF.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul eF x.1 y.1)
  map_add' x y := Subtype.ext (map_add eF x.1 y.1)
  commutes' c := Subtype.ext <| by
    change eF (algebraMap Ω (separableClosure E F) c : F) =
      (algebraMap Ω (separableClosure E F) c : F)
    rw [coe_algebraMap_separableClosure, eF.commutes c]

/-! ### Purely inseparable Frobenius-Verschiebung trace step -/

section PurelyInseparableStep

private noncomputable def insepFrobRingHom (E F : Type u) [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F] (p : ℕ) (hp : ringExpChar E = p) :
    F →+* separableClosure E F :=
  have : ExpChar E p := hp ▸ ringExpChar.expChar E
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap E F).injective p
  (_root_.iterateFrobenius F p (pointTraceInsepExp E F)).codRestrict
    (separableClosure E F).toSubring fun z ↦ by
      change z ^ p ^ pointTraceInsepExp E F ∈ separableClosure E F
      rw [← hp]
      exact pow_insepExp_mem_separableClosure E F z

private lemma coe_insepFrobRingHom_apply (E F : Type u) [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F] (p : ℕ) (hp : ringExpChar E = p) (z : F) :
    (insepFrobRingHom E F p hp z : F) = z ^ p ^ pointTraceInsepExp E F :=
  rfl

private lemma isogenyOfDegree_iterateRelativeFrobeniusCommGrpHom
    {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (r d : ℕ)
    (A : CommGrp (Over S)) [SmoothOfRelativeDimension d A.X.hom] :
    GroupScheme.IsogenyOfDegree
      (Scheme.iterateRelativeFrobeniusCommGrpHom S p hS r A).hom (p ^ (r * d)) := by
  have heq : (Scheme.iterateRelativeFrobeniusCommGrpHom S p hS r A).hom =
      Scheme.iterateRelativeFrobeniusGrpHom S p hS r A.toGrp := by
    apply Grp.hom_ext
    ext1
    exact (Scheme.iterateRelativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS r A).trans
      (Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left S p hS r A.toGrp).symm
  rw [heq]
  exact PaperLib.GroupScheme.isogenyOfDegree_iterateRelativeFrobeniusGrpHom S p hS r d A.toGrp

private lemma locallyOfFinitePresentation_iterateRelativeFrobeniusCommGrpHom
    {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (r : ℕ)
    (A : CommGrp (Over S)) [Smooth A.X.hom] :
    LocallyOfFinitePresentation
      (Scheme.iterateRelativeFrobeniusCommGrpHom S p hS r A).hom.hom.hom.left := by
  rw [Scheme.iterateRelativeFrobeniusCommGrpHom_hom_hom_hom_left,
    ← Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left S p hS r A.toGrp]
  exact PaperLib.GroupScheme.locallyOfFinitePresentation_iterateRelativeFrobeniusGrpHom
    S p hS r A.toGrp

private lemma specOver_frob_hom_eq {Ω E F : Type u} [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (hpE : ringExpChar E = p) :
    ((Over.map ((Spec (.of Ω)).iterateFrobenius p (Scheme.natCast_spec_eq_zero (.of Ω))
        (pointTraceInsepExp E F))).obj (specOver Ω (separableClosure E F))).hom =
      Spec.map (CommRingCat.ofHom (insepFrobRingHom E F p hpE)) ≫ (specOver Ω F).hom := by
  change Spec.map (CommRingCat.ofHom (algebraMap Ω (separableClosure E F))) ≫
      (Spec (.of Ω)).iterateFrobenius p (Scheme.natCast_spec_eq_zero (.of Ω))
        (pointTraceInsepExp E F) =
    Spec.map (CommRingCat.ofHom (insepFrobRingHom E F p hpE)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Ω F))
  rw [← Scheme.Spec_map_iterateFrobenius Ω (pointTraceInsepExp E F) (p := p), ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro c
  apply Subtype.ext
  change (algebraMap Ω (separableClosure E F)
      (_root_.iterateFrobenius Ω p (pointTraceInsepExp E F) c) : F) =
    (insepFrobRingHom E F p hpE (algebraMap Ω F c) : F)
  rw [coe_insepFrobRingHom_apply, coe_algebraMap_separableClosure]
  exact map_pow (algebraMap Ω F) c (p ^ pointTraceInsepExp E F)

private noncomputable def preFrobOverHom {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (G : Over (Spec (.of Ω))) [GrpObj G] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hpE : ringExpChar E = p) :
    (specOver Ω F ⟶ G) →*
      ((Over.map ((Spec (.of Ω)).iterateFrobenius p (Scheme.natCast_spec_eq_zero (.of Ω))
        (pointTraceInsepExp E F))).obj (specOver Ω (separableClosure E F)) ⟶ G) where
  toFun ξ := Over.homMk (Spec.map (CommRingCat.ofHom (insepFrobRingHom E F p hpE)) ≫ ξ.left)
    (by rw [Category.assoc, Over.w ξ, ← specOver_frob_hom_eq p hpE])
  map_one' := by
    ext
    simp only [Over.homMk_left, CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left]
    rw [← Category.assoc, specOver_frob_hom_eq p hpE, Category.assoc]
  map_mul' ξ₁ ξ₂ := by
    ext
    simp only [Over.homMk_left, CategoryTheory.Hom.mul_def, Over.comp_left, Over.lift_left]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp

private noncomputable def insepTraceCharP {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (p : ℕ) [Fact p.Prime] (hp : ringExpChar Ω = p) :
    (specOver Ω F ⟶ B.toOver) →* (specOver Ω (separableClosure E F) ⟶ B.toOver) :=
  let S₀ : Scheme.{u} := Spec (.of Ω)
  have hExpΩ : ExpChar Ω p := hp ▸ ringExpChar.expChar Ω
  have : CharP Ω p := (expChar_prime_iff (R := Ω) (Fact.out : p.Prime)).mp hExpΩ
  have hS₀ : (p : Γ(S₀, ⊤)) = 0 := Scheme.natCast_spec_eq_zero (.of Ω)
  let r : ℕ := pointTraceInsepExp E F
  let g : ℕ := Module.finrank Ω B.TangentSpace
  have hpE : ringExpChar E = p :=
    let _ : ExpChar E p := expChar_of_injective_algebraMap (algebraMap Ω E).injective p
    ringExpChar.eq E p
  let fBase : S₀ ⟶ S₀ := S₀.iterateFrobenius p hS₀ r
  let BGrp : CommGrp (Over S₀) := CommGrp.mk B.toOver
  let frobB : BGrp ⟶ (Over.pullback fBase).mapCommGrp.obj BGrp :=
    Scheme.iterateRelativeFrobeniusCommGrpHom S₀ p hS₀ r BGrp
  have hfrobDeg : GroupScheme.IsogenyOfDegree frobB.hom (p ^ (r * g)) :=
    isogenyOfDegree_iterateRelativeFrobeniusCommGrpHom p hS₀ r g BGrp
  have : LocallyOfFinitePresentation frobB.hom.hom.hom.left :=
    locallyOfFinitePresentation_iterateRelativeFrobeniusCommGrpHom p hS₀ r BGrp
  let V : (Over.pullback fBase).mapCommGrp.obj BGrp ⟶ BGrp :=
    GroupScheme.factorisationDual frobB hfrobDeg
  (IsMonHom.monoidHom V.hom.hom.hom (specOver Ω (separableClosure E F))).comp
    ((GroupScheme.baseChangePointMulEquiv fBase BGrp.toGrp
        (specOver Ω (separableClosure E F))).symm.toMonoidHom.comp
      (preFrobOverHom E F B.toOver p hpE))

private lemma insepTraceCharP_res {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (p : ℕ) [Fact p.Prime] (hp : ringExpChar Ω = p)
    (y : specOver Ω (separableClosure E F) ⟶ B.toOver) :
    insepTraceCharP E F B p hp (specOverMap (separableClosureValAlgHom Ω E F) ≫ y) =
      y ^ p ^ (pointTraceInsepExp E F * Module.finrank Ω B.TangentSpace) := by
  let S₀ : Scheme.{u} := Spec (.of Ω)
  have hExpΩ : ExpChar Ω p := hp ▸ ringExpChar.expChar Ω
  have : CharP Ω p := (expChar_prime_iff (R := Ω) (Fact.out : p.Prime)).mp hExpΩ
  have hS₀ : (p : Γ(S₀, ⊤)) = 0 := Scheme.natCast_spec_eq_zero (.of Ω)
  let r : ℕ := pointTraceInsepExp E F
  let g : ℕ := Module.finrank Ω B.TangentSpace
  have hpE : ringExpChar E = p := by
    have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap Ω E).injective p
    exact ringExpChar.eq E p
  have hExpEsep : ExpChar (separableClosure E F) p :=
    expChar_of_injective_algebraMap (algebraMap Ω (separableClosure E F)).injective p
  have : CharP (separableClosure E F) p :=
    (expChar_prime_iff (R := separableClosure E F) (Fact.out : p.Prime)).mp hExpEsep
  let fBase : S₀ ⟶ S₀ := S₀.iterateFrobenius p hS₀ r
  let BGrp : CommGrp (Over S₀) := CommGrp.mk B.toOver
  let frobB : BGrp ⟶ (Over.pullback fBase).mapCommGrp.obj BGrp :=
    Scheme.iterateRelativeFrobeniusCommGrpHom S₀ p hS₀ r BGrp
  have hfrobDeg : GroupScheme.IsogenyOfDegree frobB.hom (p ^ (r * g)) :=
    isogenyOfDegree_iterateRelativeFrobeniusCommGrpHom p hS₀ r g BGrp
  have : LocallyOfFinitePresentation frobB.hom.hom.hom.left :=
    locallyOfFinitePresentation_iterateRelativeFrobeniusCommGrpHom p hS₀ r BGrp
  let V : (Over.pullback fBase).mapCommGrp.obj BGrp ⟶ BGrp :=
    GroupScheme.factorisationDual frobB hfrobDeg
  change ((GroupScheme.baseChangePointMulEquiv fBase BGrp.toGrp
      (specOver Ω (separableClosure E F))).symm
        (preFrobOverHom E F B.toOver p hpE (specOverMap (separableClosureValAlgHom Ω E F) ≫ y))) ≫
      V.hom.hom.hom = y ^ p ^ (r * g)
  have hsymm :
      (GroupScheme.baseChangePointMulEquiv fBase BGrp.toGrp
        (specOver Ω (separableClosure E F))).symm
          (preFrobOverHom E F B.toOver p hpE (specOverMap (separableClosureValAlgHom Ω E F) ≫ y)) =
        (y : specOver Ω (separableClosure E F) ⟶ BGrp.toGrp.X) ≫ frobB.hom.hom.hom := by
    apply (GroupScheme.baseChangePointMulEquiv fBase BGrp.toGrp
      (specOver Ω (separableClosure E F))).injective
    rw [MulEquiv.apply_symm_apply]
    ext
    refine Eq.trans ?_ (GroupScheme.baseChangePointMulEquiv_apply_left fBase BGrp.toGrp
      (specOver Ω (separableClosure E F)) (y ≫ frobB.hom.hom.hom)).symm
    simp only [preFrobOverHom, MonoidHom.coe_mk, OneHom.coe_mk, Over.homMk_left, Over.comp_left,
      specOverMap]
    have hτ : RingHom.comp (insepFrobRingHom E F p hpE)
        (separableClosureValAlgHom Ω E F : separableClosure E F →+* F) =
        _root_.iterateFrobenius (separableClosure E F) p r := by
      apply RingHom.ext
      intro z
      apply Subtype.ext
      exact coe_insepFrobRingHom_apply E F p hpE z.1
    have hSpecFrob : Spec.map (CommRingCat.ofHom (insepFrobRingHom E F p hpE)) ≫
        Spec.map (CommRingCat.ofHom
          (separableClosureValAlgHom Ω E F : separableClosure E F →+* F)) =
        (specOver Ω (separableClosure E F)).left.iterateFrobenius p
          (Scheme.natCast_spec_eq_zero _) r := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hτ,
        Scheme.Spec_map_iterateFrobenius (separableClosure E F) r (p := p)]
      rfl
    have hfrob_fst : frobB.hom.hom.hom.left ≫ pullback.fst BGrp.toGrp.X.hom fBase =
        B.toOver.left.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom B.toOver.hom hS₀) r := by
      rw [Scheme.iterateRelativeFrobeniusCommGrpHom_hom_hom_hom_left]
      exact Scheme.Hom.iterateRelativeFrobenius_fst B.toOver.hom p hS₀ r
    rw [← Category.assoc, hSpecFrob,
      Scheme.iterateFrobenius_naturality _
        (Scheme.natCast_eq_zero_of_hom B.toOver.hom hS₀) y.left r, ← hfrob_fst]
    exact (Category.assoc y.left _ _).symm
  rw [hsymm]
  have hfV : frobB.hom.hom.hom ≫ V.hom.hom.hom =
      (((p ^ (r * g) : ℕ) : CategoryTheory.End BGrp).asHom).hom.hom.hom :=
    congrArg (fun k : BGrp ⟶ BGrp ↦ k.hom.hom.hom)
      (GroupScheme.comp_factorisationDual frobB hfrobDeg)
  calc
    ((y : specOver Ω (separableClosure E F) ⟶ BGrp.toGrp.X) ≫ frobB.hom.hom.hom) ≫ V.hom.hom.hom
      = y ≫ (frobB.hom.hom.hom ≫ V.hom.hom.hom) := Category.assoc _ _ _
    _ = y ≫ (((p ^ (r * g) : ℕ) : CategoryTheory.End BGrp).asHom).hom.hom.hom := by rw [hfV]
    _ = y ^ p ^ (r * g) := by
      rw [CommGrp.natCast_hom_hom_hom, MonObj.comp_pow, Category.comp_id]

private lemma insepTraceCharP_equivariant {Ω : Type u} [Field Ω] {E F : Type u} [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (p : ℕ) [Fact p.Prime] (hp : ringExpChar Ω = p)
    (eE : E ≃ₐ[Ω] E) (eF : F ≃ₐ[Ω] F)
    (he : ∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x))
    (ξ : specOver Ω F ⟶ B.toOver) :
    specOverMap (separableClosureEquivOfEquiv eE eF he).toAlgHom ≫ insepTraceCharP E F B p hp ξ =
      insepTraceCharP E F B p hp (specOverMap eF.toAlgHom ≫ ξ) := by
  let S₀ : Scheme.{u} := Spec (.of Ω)
  have hExpΩ : ExpChar Ω p := hp ▸ ringExpChar.expChar Ω
  have : CharP Ω p := (expChar_prime_iff (R := Ω) (Fact.out : p.Prime)).mp hExpΩ
  have hS₀ : (p : Γ(S₀, ⊤)) = 0 := Scheme.natCast_spec_eq_zero (.of Ω)
  let r : ℕ := pointTraceInsepExp E F
  let g : ℕ := Module.finrank Ω B.TangentSpace
  have hpE : ringExpChar E = p := by
    have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap Ω E).injective p
    exact ringExpChar.eq E p
  let fBase : S₀ ⟶ S₀ := S₀.iterateFrobenius p hS₀ r
  let BGrp : CommGrp (Over S₀) := CommGrp.mk B.toOver
  let frobB : BGrp ⟶ (Over.pullback fBase).mapCommGrp.obj BGrp :=
    Scheme.iterateRelativeFrobeniusCommGrpHom S₀ p hS₀ r BGrp
  have hfrobDeg : GroupScheme.IsogenyOfDegree frobB.hom (p ^ (r * g)) :=
    isogenyOfDegree_iterateRelativeFrobeniusCommGrpHom p hS₀ r g BGrp
  have : LocallyOfFinitePresentation frobB.hom.hom.hom.left :=
    locallyOfFinitePresentation_iterateRelativeFrobeniusCommGrpHom p hS₀ r BGrp
  let V : (Over.pullback fBase).mapCommGrp.obj BGrp ⟶ BGrp :=
    GroupScheme.factorisationDual frobB hfrobDeg
  let eSep := separableClosureEquivOfEquiv eE eF he
  have harg :
      specOverMap eSep.toAlgHom ≫
        (GroupScheme.baseChangePointMulEquiv fBase BGrp.toGrp
          (specOver Ω (separableClosure E F))).symm (preFrobOverHom E F B.toOver p hpE ξ) =
      (GroupScheme.baseChangePointMulEquiv fBase BGrp.toGrp
        (specOver Ω (separableClosure E F))).symm
          (preFrobOverHom E F B.toOver p hpE (specOverMap eF.toAlgHom ≫ ξ)) := by
    apply (GroupScheme.baseChangePointMulEquiv fBase BGrp.toGrp
      (specOver Ω (separableClosure E F))).injective
    rw [GroupScheme.baseChangePointMulEquiv_naturality_left, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    ext
    simp only [Over.comp_left, Over.map_map_left, preFrobOverHom, MonoidHom.coe_mk, OneHom.coe_mk,
      Over.homMk_left, specOverMap]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro z
    apply Subtype.ext
    change eF (insepFrobRingHom E F p hpE z) = (insepFrobRingHom E F p hpE (eF z) : F)
    rw [coe_insepFrobRingHom_apply, coe_insepFrobRingHom_apply, map_pow]
  exact (Category.assoc (specOverMap eSep.toAlgHom) _ V.hom.hom.hom).symm.trans
    (congrArg (· ≫ V.hom.hom.hom) harg)

private noncomputable def insepEquivAlgHomOfExpCharOne {Ω : Type u} [Field Ω] (E F : Type u)
    [Field E] [Field F] [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F]
    [FiniteDimensional E F] (h1 : ringExpChar Ω = 1) :
    F →ₐ[Ω] separableClosure E F where
  toFun z := ⟨z, by
    have : ExpChar Ω 1 := h1 ▸ ringExpChar.expChar Ω
    have : ExpChar E 1 := expChar_of_injective_algebraMap (algebraMap Ω E).injective 1
    have hE1 : ringExpChar E = 1 := ringExpChar.eq E 1
    have hmem := pow_insepExp_mem_separableClosure E F z
    rwa [insepExp_eq_zero_of_expChar_eq_one E F hE1, pow_zero, pow_one] at hmem⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := Subtype.ext (coe_algebraMap_separableClosure (E := E) c).symm

private noncomputable def insepTrace {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) :
    (specOver Ω F ⟶ B.toOver) →* (specOver Ω (separableClosure E F) ⟶ B.toOver) := by
  classical
  exact
    if hp : (ringExpChar Ω).Prime then
      have : Fact (ringExpChar Ω).Prime := ⟨hp⟩
      insepTraceCharP E F B (ringExpChar Ω) rfl
    else
      have h1 : ringExpChar Ω = 1 :=
        (expChar_is_prime_or_one Ω (ringExpChar Ω)).resolve_left hp
      specOverPrecompHom (insepEquivAlgHomOfExpCharOne E F h1) B.toOver

private lemma insepTrace_res {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (y : specOver Ω (separableClosure E F) ⟶ B.toOver) :
    insepTrace E F B (specOverMap (separableClosureValAlgHom Ω E F) ≫ y) =
      y ^ (ringExpChar Ω) ^ (pointTraceInsepExp E F * Module.finrank Ω B.TangentSpace) := by
  classical
  unfold insepTrace
  split_ifs with hp
  · have : Fact (ringExpChar Ω).Prime := ⟨hp⟩
    exact insepTraceCharP_res E F B (ringExpChar Ω) rfl y
  · have h1 : ringExpChar Ω = 1 := (expChar_is_prime_or_one Ω (ringExpChar Ω)).resolve_left hp
    change specOverMap (insepEquivAlgHomOfExpCharOne E F h1) ≫
        (specOverMap (separableClosureValAlgHom Ω E F) ≫ y) =
      y ^ (ringExpChar Ω) ^ (pointTraceInsepExp E F * Module.finrank Ω B.TangentSpace)
    rw [h1, one_pow, pow_one, ← Category.assoc, ← specOverMap_comp]
    have hid : (insepEquivAlgHomOfExpCharOne E F h1).comp (separableClosureValAlgHom Ω E F) =
        AlgHom.id Ω (separableClosure E F) := by
      ext z
      rfl
    rw [hid, specOverMap_id, Category.id_comp]

private lemma insepTrace_equivariant {Ω : Type u} [Field Ω] {E F : Type u} [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (eE : E ≃ₐ[Ω] E) (eF : F ≃ₐ[Ω] F)
    (he : ∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x))
    (ξ : specOver Ω F ⟶ B.toOver) :
    specOverMap (separableClosureEquivOfEquiv eE eF he).toAlgHom ≫ insepTrace E F B ξ =
      insepTrace E F B (specOverMap eF.toAlgHom ≫ ξ) := by
  classical
  unfold insepTrace
  split_ifs with hp
  · have : Fact (ringExpChar Ω).Prime := ⟨hp⟩
    exact insepTraceCharP_equivariant B (ringExpChar Ω) rfl eE eF he ξ
  · have h1 : ringExpChar Ω = 1 := (expChar_is_prime_or_one Ω (ringExpChar Ω)).resolve_left hp
    change specOverMap (separableClosureEquivOfEquiv eE eF he).toAlgHom ≫
        (specOverMap (insepEquivAlgHomOfExpCharOne E F h1) ≫ ξ) =
      specOverMap (insepEquivAlgHomOfExpCharOne E F h1) ≫ (specOverMap eF.toAlgHom ≫ ξ)
    rw [← Category.assoc, ← Category.assoc, ← specOverMap_comp, ← specOverMap_comp]
    congr 2

end PurelyInseparableStep

/-! ### Separable Galois-sum descent step -/

section SeparableStep

private noncomputable abbrev sepNormField (E F : Type u) [Field E] [Field F] [Algebra E F] :
    IntermediateField E (AlgebraicClosure E) :=
  normalClosure E (separableClosure E F) (AlgebraicClosure E)

private lemma coe_algebraMap_sepNormField {Ω E F : Type u} [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra E F] (c : Ω) :
    (algebraMap Ω (sepNormField E F) c : AlgebraicClosure E) =
      algebraMap Ω (AlgebraicClosure E) c := by
  rw [IsScalarTower.algebraMap_apply Ω E (sepNormField E F) c]
  exact (IsScalarTower.algebraMap_apply Ω E (AlgebraicClosure E) c).symm

private noncomputable def sepEmbToOmegaAlgHom {Ω E F : Type u} [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F]
    (σ : separableClosure E F →ₐ[E] sepNormField E F) :
    separableClosure E F →ₐ[Ω] sepNormField E F where
  toRingHom := σ.toRingHom
  commutes' c := by
    change σ (algebraMap Ω (separableClosure E F) c) = algebraMap Ω (sepNormField E F) c
    rw [IsScalarTower.algebraMap_apply Ω E (separableClosure E F) c, σ.commutes,
      ← IsScalarTower.algebraMap_apply Ω E (sepNormField E F) c]

private noncomputable def sepGalToOmegaAlgHom {Ω E F : Type u} [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra E F] (γ : sepNormField E F ≃ₐ[E] sepNormField E F) :
    sepNormField E F →ₐ[Ω] sepNormField E F where
  toRingHom := γ.toRingHom
  commutes' c := by
    change γ (algebraMap Ω (sepNormField E F) c) = algebraMap Ω (sepNormField E F) c
    rw [IsScalarTower.algebraMap_apply Ω E (sepNormField E F) c, γ.commutes]

private lemma card_sepEmb_eq_finSepDegree (E F : Type u) [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F] :
    Nat.card (separableClosure E F →ₐ[E] sepNormField E F) = Field.finSepDegree E F := by
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.of_finite E F
  have : Algebra.IsAlgebraic E (separableClosure E F) := Algebra.IsAlgebraic.of_finite E _
  have : IsPurelyInseparable (separableClosure E F) F := separableClosure.isPurelyInseparable E F
  rw [Nat.card_congr (normalClosure.algHomEquiv E (separableClosure E F) (AlgebraicClosure E)),
    ← Field.finSepDegree_eq_of_isAlgClosed E (separableClosure E F) (AlgebraicClosure E)]
  have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic E (separableClosure E F) F
  rwa [IsPurelyInseparable.finSepDegree_eq_one (separableClosure E F) F, Nat.mul_one] at hmul

private noncomputable def sepGaloisSumHom {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) :
    (specOver Ω (separableClosure E F) ⟶ B.toOver) →*
      (specOver Ω (sepNormField E F) ⟶ B.toOver) := by
  classical
  have : FiniteDimensional E (separableClosure E F) := inferInstance
  let _ : Fintype (separableClosure E F →ₐ[E] sepNormField E F) :=
    minpoly.AlgHom.fintype E (separableClosure E F) (sepNormField E F)
  exact
    { toFun := fun ξ ↦ ∏ σ : separableClosure E F →ₐ[E] sepNormField E F,
        specOverMap (sepEmbToOmegaAlgHom σ) ≫ ξ
      map_one' := by
        simp only [MonObj.comp_one, Finset.prod_const_one]
      map_mul' := fun ξ₁ ξ₂ ↦ by
        simp only [MonObj.comp_mul, Finset.prod_mul_distrib] }

private lemma sepGaloisSumHom_galois_fixed {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (ξ : specOver Ω (separableClosure E F) ⟶ B.toOver)
    (γ : sepNormField E F ≃ₐ[E] sepNormField E F) :
    Spec.map (CommRingCat.ofHom (γ : sepNormField E F →+* sepNormField E F)) ≫
        (sepGaloisSumHom E F B ξ).left =
      (sepGaloisSumHom E F B ξ).left := by
  classical
  let _ : Fintype (separableClosure E F →ₐ[E] sepNormField E F) :=
    minpoly.AlgHom.fintype E (separableClosure E F) (sepNormField E F)
  suffices hOver : specOverMap (sepGalToOmegaAlgHom γ) ≫ sepGaloisSumHom E F B ξ =
      sepGaloisSumHom E F B ξ from
    congrArg Over.Hom.left hOver
  let perm : (separableClosure E F →ₐ[E] sepNormField E F) ≃
      (separableClosure E F →ₐ[E] sepNormField E F) :=
    { toFun := fun σ ↦ γ.toAlgHom.comp σ
      invFun := fun σ ↦ γ.symm.toAlgHom.comp σ
      left_inv := fun σ ↦ AlgHom.ext fun x ↦ γ.symm_apply_apply (σ x)
      right_inv := fun σ ↦ AlgHom.ext fun x ↦ γ.apply_symm_apply (σ x) }
  have hsum : sepGaloisSumHom E F B ξ =
      ∏ σ : separableClosure E F →ₐ[E] sepNormField E F,
        specOverMap (sepEmbToOmegaAlgHom σ) ≫ ξ := rfl
  rw [← specOverPrecompHom_apply, hsum, map_prod]
  have hterm : ∀ σ : separableClosure E F →ₐ[E] sepNormField E F,
      specOverPrecompHom (sepGalToOmegaAlgHom γ) B.toOver
        (specOverMap (sepEmbToOmegaAlgHom σ) ≫ ξ) =
      specOverMap (sepEmbToOmegaAlgHom (perm σ)) ≫ ξ := fun σ ↦ by
    rw [specOverPrecompHom_apply, ← Category.assoc, ← specOverMap_comp]
    congr 2
  simp_rw [hterm]
  exact Equiv.prod_comp perm (fun σ ↦ specOverMap (sepEmbToOmegaAlgHom σ) ≫ ξ)

private lemma range_toAlgHom_sepNormField (Ω E F : Type u) [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra E F] [FiniteDimensional E F] :
    Set.range (IsScalarTower.toAlgHom Ω E (sepNormField E F)) =
      {a : sepNormField E F |
        ∀ τ ∈ Set.range (fun γ : sepNormField E F ≃ₐ[E] sepNormField E F ↦
          (γ : sepNormField E F →+* sepNormField E F)), τ a = a} := by
  have : Algebra.IsSeparable E (separableClosure E F) := separableClosure.isSeparable E F
  have : Normal E (AlgebraicClosure E) := IsAlgClosure.normal E (AlgebraicClosure E)
  have : IsGalois E (sepNormField E F) :=
    IsGalois.normalClosure_of_isSeparable E (separableClosure E F) (AlgebraicClosure E)
  have : FiniteDimensional E (sepNormField E F) :=
    normalClosure.is_finiteDimensional E (separableClosure E F) (AlgebraicClosure E)
  ext a
  change a ∈ Set.range (algebraMap E (sepNormField E F)) ↔ _
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · rintro h _ ⟨γ, rfl⟩
    exact h γ
  · intro h γ
    exact h (γ : sepNormField E F →+* sepNormField E F) ⟨γ, rfl⟩

private noncomputable def sepTraceFun {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (ξ : specOver Ω (separableClosure E F) ⟶ B.toOver) :
    specOver Ω E ⟶ B.toOver :=
  let g := (AlgHom.fromSpecOverEquivOfRangeEq
      (IsScalarTower.toAlgHom Ω E (sepNormField E F))
      (Set.range fun γ : sepNormField E F ≃ₐ[E] sepNormField E F ↦
        (γ : sepNormField E F →+* sepNormField E F))
      (range_toAlgHom_sepNormField Ω E F) B.toOver.hom).symm
    ⟨(sepGaloisSumHom E F B ξ).left, Over.w (sepGaloisSumHom E F B ξ), by
      rintro _ ⟨γ, rfl⟩
      exact sepGaloisSumHom_galois_fixed E F B ξ γ⟩
  Over.homMk g.1 g.2

private lemma specOverMap_comp_sepTraceFun {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (ξ : specOver Ω (separableClosure E F) ⟶ B.toOver) :
    specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)) ≫ sepTraceFun E F B ξ =
      sepGaloisSumHom E F B ξ := by
  ext
  exact AlgHom.SpecMap_comp_fromSpecOverEquivOfRangeEq_symm_apply
    (IsScalarTower.toAlgHom Ω E (sepNormField E F))
    (Set.range fun γ : sepNormField E F ≃ₐ[E] sepNormField E F ↦
      (γ : sepNormField E F →+* sepNormField E F))
    (range_toAlgHom_sepNormField Ω E F) B.toOver.hom _

private lemma epi_specOverMap {Ω L M : Type u} [Field Ω] [Field L] [Field M]
    [Algebra Ω L] [Algebra Ω M] (φ : L →ₐ[Ω] M) :
    Epi (specOverMap φ) := by
  have : Epi (specOverMap φ).left := inferInstance
  exact Over.epi_of_epi_left (specOverMap φ)

private noncomputable def sepTrace {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) :
    (specOver Ω (separableClosure E F) ⟶ B.toOver) →* (specOver Ω E ⟶ B.toOver) where
  toFun := sepTraceFun E F B
  map_one' := by
    have := epi_specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F))
    apply (cancel_epi (specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)))).mp
    rw [specOverMap_comp_sepTraceFun, map_one, MonObj.comp_one]
  map_mul' ξ₁ ξ₂ := by
    have := epi_specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F))
    apply (cancel_epi (specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)))).mp
    rw [specOverMap_comp_sepTraceFun, map_mul, MonObj.comp_mul,
      specOverMap_comp_sepTraceFun, specOverMap_comp_sepTraceFun]

private lemma sepTrace_res {Ω : Type u} [Field Ω] (E F : Type u) [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (y : specOver Ω E ⟶ B.toOver) :
    sepTrace E F B (specOverMap (IsScalarTower.toAlgHom Ω E (separableClosure E F)) ≫ y) =
      y ^ Field.finSepDegree E F := by
  classical
  have := epi_specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F))
  apply (cancel_epi (specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)))).mp
  change specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)) ≫ sepTraceFun E F B _ = _
  rw [specOverMap_comp_sepTraceFun, MonObj.comp_pow]
  let _ : Fintype (separableClosure E F →ₐ[E] sepNormField E F) :=
    minpoly.AlgHom.fintype E (separableClosure E F) (sepNormField E F)
  change (∏ σ : separableClosure E F →ₐ[E] sepNormField E F,
      specOverMap (sepEmbToOmegaAlgHom σ) ≫
        (specOverMap (IsScalarTower.toAlgHom Ω E (separableClosure E F)) ≫ y)) = _
  have hterm : ∀ σ : separableClosure E F →ₐ[E] sepNormField E F,
      specOverMap (sepEmbToOmegaAlgHom σ) ≫
        (specOverMap (IsScalarTower.toAlgHom Ω E (separableClosure E F)) ≫ y) =
      specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)) ≫ y := fun σ ↦ by
    rw [← Category.assoc, ← specOverMap_comp]
    congr 2
    apply AlgHom.ext
    intro x
    exact σ.commutes x
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_sepEmb_eq_finSepDegree]

private lemma mem_sepNormField_of_algClosureEquiv {E F : Type u} [Field E] [Field F] [Algebra E F]
    (eE : E ≃+* E) (eSep : separableClosure E F ≃+* separableClosure E F)
    (heSep : ∀ x : E,
      eSep (algebraMap E (separableClosure E F) x) = algebraMap E (separableClosure E F) (eE x))
    (ebar : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (hebar : ∀ x : E,
      ebar (algebraMap E (AlgebraicClosure E) x) = algebraMap E (AlgebraicClosure E) (eE x)) :
    ∀ a ∈ sepNormField E F, ebar a ∈ sepNormField E F := by
  let S : Subfield (AlgebraicClosure E) :=
    (sepNormField E F).toSubfield.comap ebar.toRingHom
  have hmemE : ∀ x : E, algebraMap E (AlgebraicClosure E) x ∈ S := fun x ↦ by
    change ebar (algebraMap E (AlgebraicClosure E) x) ∈ sepNormField E F
    rw [hebar x]
    exact (sepNormField E F).algebraMap_mem (eE x)
  let K' : IntermediateField E (AlgebraicClosure E) := S.toIntermediateField hmemE
  suffices hle : sepNormField E F ≤ K' from fun a ha ↦ hle ha
  rw [sepNormField, normalClosure_le_iff]
  intro f b hb
  obtain ⟨u, rfl⟩ := f.mem_fieldRange.mp hb
  change ebar (f u) ∈ sepNormField E F
  let f' : separableClosure E F →ₐ[E] AlgebraicClosure E :=
    { toRingHom := ebar.toRingHom.comp (f.toRingHom.comp eSep.symm.toRingHom)
      commutes' := fun x ↦ by
        have hsymm : eSep.symm (algebraMap E (separableClosure E F) x) =
            algebraMap E (separableClosure E F) (eE.symm x) := by
          apply eSep.injective
          rw [RingEquiv.apply_symm_apply, heSep, RingEquiv.apply_symm_apply]
        change ebar (f (eSep.symm (algebraMap E (separableClosure E F) x))) = _
        rw [hsymm, f.commutes, hebar, RingEquiv.apply_symm_apply] }
  have hfu : ebar (f u) = f' (eSep u) := by
    change ebar (f u) = ebar (f (eSep.symm (eSep u)))
    rw [RingEquiv.symm_apply_apply]
  rw [hfu]
  exact f'.fieldRange_le_normalClosure (f'.mem_fieldRange.mpr ⟨eSep u, rfl⟩)

private noncomputable def sepNormFieldEquivOfEquiv {Ω E F : Type u} [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F]
    (eE : E ≃ₐ[Ω] E) (eF : F ≃ₐ[Ω] F)
    (he : ∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x)) :
    sepNormField E F ≃ₐ[Ω] sepNormField E F :=
  let eSep := separableClosureEquivOfEquiv eE eF he
  have heSep : ∀ x : E,
      eSep (algebraMap E (separableClosure E F) x) = algebraMap E (separableClosure E F) (eE x) :=
    fun x ↦ Subtype.ext (he x)
  have heSepSymm : ∀ x : E,
      eSep.symm (algebraMap E (separableClosure E F) x) =
        algebraMap E (separableClosure E F) (eE.symm x) := fun x ↦ by
    apply eSep.injective
    rw [AlgEquiv.apply_symm_apply, heSep, AlgEquiv.apply_symm_apply]
  let ebar : AlgebraicClosure E ≃+* AlgebraicClosure E :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure E) (AlgebraicClosure E) eE.toRingEquiv
  have hfwd := mem_sepNormField_of_algClosureEquiv eE.toRingEquiv eSep.toRingEquiv heSep ebar
    (IsAlgClosure.equivOfEquiv_algebraMap _ _ eE.toRingEquiv)
  have hbwd := mem_sepNormField_of_algClosureEquiv eE.symm.toRingEquiv eSep.symm.toRingEquiv
    heSepSymm ebar.symm (IsAlgClosure.equivOfEquiv_symm_algebraMap _ _ eE.toRingEquiv)
  { toFun := fun a ↦ ⟨ebar a.1, hfwd a.1 a.2⟩
    invFun := fun a ↦ ⟨ebar.symm a.1, hbwd a.1 a.2⟩
    left_inv := fun a ↦ Subtype.ext (ebar.symm_apply_apply a.1)
    right_inv := fun a ↦ Subtype.ext (ebar.apply_symm_apply a.1)
    map_mul' := fun a b ↦ Subtype.ext (map_mul ebar a.1 b.1)
    map_add' := fun a b ↦ Subtype.ext (map_add ebar a.1 b.1)
    commutes' := fun c ↦ Subtype.ext <| by
      change ebar (algebraMap Ω (sepNormField E F) c : AlgebraicClosure E) =
        (algebraMap Ω (sepNormField E F) c : AlgebraicClosure E)
      rw [coe_algebraMap_sepNormField, IsScalarTower.algebraMap_apply Ω E (AlgebraicClosure E) c,
        IsAlgClosure.equivOfEquiv_algebraMap]
      change algebraMap E (AlgebraicClosure E) (eE (algebraMap Ω E c)) =
        algebraMap E (AlgebraicClosure E) (algebraMap Ω E c)
      rw [eE.commutes c] }

private lemma sepNormFieldEquivOfEquiv_algebraMap {Ω E F : Type u} [Field Ω] [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F]
    (eE : E ≃ₐ[Ω] E) (eF : F ≃ₐ[Ω] F)
    (he : ∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x)) (x : E) :
    sepNormFieldEquivOfEquiv eE eF he (algebraMap E (sepNormField E F) x) =
      algebraMap E (sepNormField E F) (eE x) := by
  apply Subtype.ext
  exact IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure E) (AlgebraicClosure E)
    eE.toRingEquiv x

private lemma sepTrace_equivariant {Ω : Type u} [Field Ω] {E F : Type u} [Field E] [Field F]
    [Algebra Ω E] [Algebra Ω F] [Algebra E F] [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) (eE : E ≃ₐ[Ω] E) (eF : F ≃ₐ[Ω] F)
    (he : ∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x))
    (ξ : specOver Ω (separableClosure E F) ⟶ B.toOver) :
    specOverMap eE.toAlgHom ≫ sepTrace E F B ξ =
      sepTrace E F B (specOverMap (separableClosureEquivOfEquiv eE eF he).toAlgHom ≫ ξ) := by
  classical
  let eSep := separableClosureEquivOfEquiv eE eF he
  let eN := sepNormFieldEquivOfEquiv eE eF he
  have heSep : ∀ x : E,
      eSep (algebraMap E (separableClosure E F) x) = algebraMap E (separableClosure E F) (eE x) :=
    fun x ↦ Subtype.ext (he x)
  have heSepSymm : ∀ x : E,
      eSep.symm (algebraMap E (separableClosure E F) x) =
        algebraMap E (separableClosure E F) (eE.symm x) := fun x ↦ by
    apply eSep.injective
    rw [AlgEquiv.apply_symm_apply, heSep, AlgEquiv.apply_symm_apply]
  have heNSymm : ∀ x : E,
      eN.symm (algebraMap E (sepNormField E F) x) =
        algebraMap E (sepNormField E F) (eE.symm x) := fun x ↦ by
    apply eN.injective
    rw [AlgEquiv.apply_symm_apply, sepNormFieldEquivOfEquiv_algebraMap, AlgEquiv.apply_symm_apply]
  have := epi_specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F))
  apply (cancel_epi (specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)))).mp
  have hsq : (IsScalarTower.toAlgHom Ω E (sepNormField E F)).comp eE.toAlgHom =
      eN.toAlgHom.comp (IsScalarTower.toAlgHom Ω E (sepNormField E F)) := by
    apply AlgHom.ext
    intro x
    exact (sepNormFieldEquivOfEquiv_algebraMap eE eF he x).symm
  change specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)) ≫
      (specOverMap eE.toAlgHom ≫ sepTraceFun E F B ξ) =
    specOverMap (IsScalarTower.toAlgHom Ω E (sepNormField E F)) ≫
      sepTraceFun E F B (specOverMap eSep.toAlgHom ≫ ξ)
  rw [← Category.assoc, ← specOverMap_comp, hsq, specOverMap_comp, Category.assoc,
    specOverMap_comp_sepTraceFun, specOverMap_comp_sepTraceFun]
  let _ : Fintype (separableClosure E F →ₐ[E] sepNormField E F) :=
    minpoly.AlgHom.fintype E (separableClosure E F) (sepNormField E F)
  change specOverPrecompHom eN.toAlgHom B.toOver
      (∏ σ : separableClosure E F →ₐ[E] sepNormField E F,
        specOverMap (sepEmbToOmegaAlgHom σ) ≫ ξ) =
    ∏ σ : separableClosure E F →ₐ[E] sepNormField E F,
      specOverMap (sepEmbToOmegaAlgHom σ) ≫ (specOverMap eSep.toAlgHom ≫ ξ)
  rw [map_prod]
  let conj : (separableClosure E F →ₐ[E] sepNormField E F) ≃
      (separableClosure E F →ₐ[E] sepNormField E F) :=
    { toFun := fun σ ↦
        { toRingHom := eN.toRingHom.comp (σ.toRingHom.comp eSep.symm.toRingHom)
          commutes' := fun x ↦ by
            change eN (σ (eSep.symm (algebraMap E (separableClosure E F) x))) = _
            rw [heSepSymm, σ.commutes, sepNormFieldEquivOfEquiv_algebraMap,
              AlgEquiv.apply_symm_apply] }
      invFun := fun σ ↦
        { toRingHom := eN.symm.toRingHom.comp (σ.toRingHom.comp eSep.toRingHom)
          commutes' := fun x ↦ by
            change eN.symm (σ (eSep (algebraMap E (separableClosure E F) x))) = _
            rw [heSep, σ.commutes, heNSymm, AlgEquiv.symm_apply_apply] }
      left_inv := fun σ ↦ AlgHom.ext fun u ↦ by
        change eN.symm (eN (σ (eSep.symm (eSep u)))) = σ u
        rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
      right_inv := fun σ ↦ AlgHom.ext fun u ↦ by
        change eN (eN.symm (σ (eSep (eSep.symm u)))) = σ u
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }
  have hterm : ∀ σ : separableClosure E F →ₐ[E] sepNormField E F,
      specOverPrecompHom eN.toAlgHom B.toOver (specOverMap (sepEmbToOmegaAlgHom σ) ≫ ξ) =
        specOverMap (sepEmbToOmegaAlgHom (conj σ)) ≫ (specOverMap eSep.toAlgHom ≫ ξ) :=
    fun σ ↦ by
      change specOverMap eN.toAlgHom ≫ (specOverMap (sepEmbToOmegaAlgHom σ) ≫ ξ) = _
      rw [← Category.assoc, ← Category.assoc, ← specOverMap_comp, ← specOverMap_comp]
      congr 2
      apply AlgHom.ext
      intro u
      change eN (σ u) = eN (σ (eSep.symm (eSep u)))
      rw [AlgEquiv.symm_apply_apply]
  simp_rw [hterm]
  exact Equiv.prod_comp conj
    (fun σ ↦ specOverMap (sepEmbToOmegaAlgHom σ) ≫ (specOverMap eSep.toAlgHom ≫ ξ))

end SeparableStep

end Helpers

/-! ### Public Point-Trace API -/

/-- The positive integer multiplier associated with the finite-field-extension point trace across
`E → F` for an abelian variety `B` over `Ω`: the product of the separable degree `[F : E]_s` with
`(ringExpChar Ω) ^ (r * dim_Ω T₀B)`, where `r = pointTraceInsepExp E F` is the minimal purely
inseparable Frobenius exponent sending `F` into `separableClosure E F`. -/
noncomputable def pointTraceMult (Ω E F : Type u) [Field Ω] [Field E] [Field F]
    [Algebra E F] [FiniteDimensional E F] (B : AbelianVariety Ω) : ℕ :=
  Field.finSepDegree E F *
    (ringExpChar Ω) ^ (pointTraceInsepExp E F * Module.finrank Ω B.TangentSpace)

/-- Definitional unfolding of `pointTraceMult`. -/
theorem pointTraceMult_def (Ω E F : Type u) [Field Ω] [Field E] [Field F]
    [Algebra E F] [FiniteDimensional E F] (B : AbelianVariety Ω) :
    pointTraceMult Ω E F B =
      Field.finSepDegree E F *
        (ringExpChar Ω) ^ (pointTraceInsepExp E F * Module.finrank Ω B.TangentSpace) := by
  rfl

/-- The finite-field-extension point-trace multiplier `pointTraceMult Ω E F B` is strictly
positive. -/
theorem pointTraceMult_pos (Ω E F : Type u) [Field Ω] [Field E] [Field F]
    [Algebra E F] [FiniteDimensional E F] (B : AbelianVariety Ω) :
    0 < pointTraceMult Ω E F B :=
  Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne (Field.finSepDegree E F)))
    (Nat.pow_pos (expChar_pos Ω (ringExpChar Ω)))

/-- Canonical group homomorphism tracing `Spec F`-valued `Ω`-points of an abelian variety `B` down
to `Spec E`-valued `Ω`-points across any finite extension of `Ω`-algebra fields `E → F`, obtained
by composing purely inseparable Frobenius-Verschiebung descent from `F` to `separableClosure E F`
with Galois-embedding summation from `separableClosure E F` to `E`. -/
noncomputable def pointTraceHom {Ω : Type u} [Field Ω] (E F : Type u)
    [Field E] [Field F] [Algebra Ω E] [Algebra Ω F] [Algebra E F]
    [IsScalarTower Ω E F] [FiniteDimensional E F] (B : AbelianVariety Ω) :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω F))) ⟶ B.toOver) →*
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω E))) ⟶ B.toOver) :=
  (sepTrace E F B).comp (insepTrace E F B)

/-- On any `Spec E`-valued `Ω`-point `y` pulled back to `Spec F`, `pointTraceHom E F B` acts as
multiplication by `pointTraceMult Ω E F B` (`mulBy B (pointTraceMult Ω E F B)`). -/
@[simp]
theorem pointTraceHom_res {Ω : Type u} [Field Ω] (E F : Type u)
    [Field E] [Field F] [Algebra Ω E] [Algebra Ω F] [Algebra E F]
    [IsScalarTower Ω E F] [FiniteDimensional E F] (B : AbelianVariety Ω)
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω E))) ⟶ B.toOver) :
    let resEF : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω F))) ⟶
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω E))) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap E F)))
        (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])
    pointTraceHom E F B (resEF ≫ y) =
      y ≫ Hom.toOverHom (mulBy B (pointTraceMult Ω E F B)) := by
  intro resEF
  have hres : resEF =
      specOverMap (separableClosureValAlgHom Ω E F) ≫
        specOverMap (IsScalarTower.toAlgHom Ω E (separableClosure E F)) := by
    ext
    change Spec.map (CommRingCat.ofHom (algebraMap E F)) = _
    rw [← specOverMap_comp]
    simp only [specOverMap, Over.homMk_left]
    rfl
  change sepTrace E F B (insepTrace E F B (resEF ≫ y)) = _
  rw [hres, Category.assoc, insepTrace_res, map_pow, sepTrace_res, ← pow_mul,
    comp_toOverHom_mulBy_nat, pointTraceMult_def, Nat.mul_comm (Field.finSepDegree E F)]

/-- `pointTraceHom E F B` is canonically equivariant with respect to any pair of `Ω`-algebra
automorphisms `eE : E ≃ₐ[Ω] E` and `eF : F ≃ₐ[Ω] F` commuting with `algebraMap E F`. -/
theorem pointTraceHom_equivariant {Ω E F : Type u} [Field Ω]
    [Field E] [Field F] [Algebra Ω E] [Algebra Ω F] [Algebra E F]
    [IsScalarTower Ω E F] [FiniteDimensional E F] (B : AbelianVariety Ω)
    (eE : E ≃ₐ[Ω] E) (eF : F ≃ₐ[Ω] F)
    (he : ∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x))
    (ξ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω F))) ⟶ B.toOver) :
    let autE : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω E))) ⟶
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω E))) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (eE.toAlgHom : E →+* E)))
        (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eE.toAlgHom.comp_algebraMap])
    let autF : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω F))) ⟶
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω F))) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (eF.toAlgHom : F →+* F)))
        (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eF.toAlgHom.comp_algebraMap])
    autE ≫ pointTraceHom E F B ξ = pointTraceHom E F B (autF ≫ ξ) := by
  change specOverMap eE.toAlgHom ≫ sepTrace E F B (insepTrace E F B ξ) =
    sepTrace E F B (insepTrace E F B (specOverMap eF.toAlgHom ≫ ξ))
  rw [sepTrace_equivariant B eE eF he, insepTrace_equivariant B eE eF he]

/-- Bundled existence of the finite-field-extension point-trace homomorphism `tr` and positive
integer multiplier `m > 0` across `E → F`, acting on base-changed `E`-valued points as `mulBy B m`
and commuting with every compatible pair of `Ω`-algebra automorphisms of `E` and `F`. -/
theorem exists_pointTrace_hom {Ω E F : Type u} [Field Ω]
    [Field E] [Field F] [Algebra Ω E] [Algebra Ω F] [Algebra E F]
    [IsScalarTower Ω E F] [FiniteDimensional E F]
    (B : AbelianVariety Ω) :
    let SE : Over (Spec (.of Ω)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω E)))
    let SF : Over (Spec (.of Ω)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω F)))
    let resEF : SF ⟶ SE :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap E F)))
        (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])
    ∃ (tr : (SF ⟶ B.toOver) →* (SE ⟶ B.toOver)) (m : ℕ),
      0 < m ∧
      (∀ y : SE ⟶ B.toOver, tr (resEF ≫ y) = y ≫ Hom.toOverHom (mulBy B m)) ∧
      (∀ (eE : E ≃ₐ[Ω] E) (eF : F ≃ₐ[Ω] F),
        (∀ x : E, eF (algebraMap E F x) = algebraMap E F (eE x)) →
        ∀ ξ : SF ⟶ B.toOver,
          (Over.homMk (Spec.map (CommRingCat.ofHom (eE.toAlgHom : E →+* E)))
              (by
                change Spec.map _ ≫ Spec.map _ = Spec.map _
                rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
                  eE.toAlgHom.comp_algebraMap]) : SE ⟶ SE) ≫
            tr ξ =
          tr ((Over.homMk (Spec.map (CommRingCat.ofHom (eF.toAlgHom : F →+* F)))
              (by
                change Spec.map _ ≫ Spec.map _ = Spec.map _
                rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
                  eF.toAlgHom.comp_algebraMap]) : SF ⟶ SF) ≫
            ξ)) :=
  ⟨pointTraceHom E F B, pointTraceMult Ω E F B, pointTraceMult_pos Ω E F B,
    pointTraceHom_res E F B, fun eE eF he ξ ↦ pointTraceHom_equivariant B eE eF he ξ⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
