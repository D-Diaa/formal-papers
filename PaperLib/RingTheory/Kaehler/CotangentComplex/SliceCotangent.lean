module

public import PaperLib.RingTheory.Kaehler.CotangentComplex.SimplicialResolution
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.RingTheory.Kaehler.MapSemilinear

/-!
# Slice Cotangent Functor, Canonical Cotangent Complex, and Varying-Base Maps

Relative cotangent `B`-modules on `Over B` for commutative `R`-algebras, simplicial homotopy
invariance of slice cotangent complexes `L(Q_• / B)`, the canonical cotangent chain complex
`L_{B/R}` obtained from the standard augmented simplicial polynomial resolution `P_•(B/R) → B`,
free `B`-bases of its degree-`n` terms, and varying-base functoriality along commutative squares of
ring homomorphisms.

## Main declarations

- `PaperLib.ModuleCat.extendScalarsBasis`: base-changed `B`-basis under
  `ModuleCat.extendScalars f`.
- `PaperLib.CommAlgCat.overCotangentObj`, `PaperLib.CommAlgCat.overCotangentTmul`,
  `PaperLib.CommAlgCat.overCotangentLift`, `PaperLib.CommAlgCat.overCotangentFunctor`,
  `PaperLib.CommAlgCat.overCotangentSimplicialFunctor`,
  `PaperLib.CommAlgCat.overCotangentComplexFunctor`,
  `PaperLib.CommAlgCat.overCotangentChainHomotopy`,
  `PaperLib.CommAlgCat.overCotangentHomotopyEquiv`: slice cotangent functor and homotopy
  invariance.
- `PaperLib.Algebra.cotangentComplex`, `PaperLib.Algebra.cotangentHomology`,
  `PaperLib.Algebra.cotangentComplexTmul`, `PaperLib.Algebra.cotangentComplexGen`,
  `PaperLib.Algebra.cotangentComplexBasis`, `PaperLib.Algebra.cotangentComplexLift`: `L_{B/R}`,
  `H_n(L_{B/R})`, canonical free `B`-bases, and derivation lifting.
- `PaperLib.Algebra.polynomialResolutionStageMap`,
  `PaperLib.Algebra.cotangentComplexBaseChange`, `PaperLib.Algebra.cotangentComplexBaseChange_id`,
  `PaperLib.Algebra.cotangentComplexBaseChange_comp`, `PaperLib.Algebra.cotangentComplexAlgMap`:
  varying-base chain maps and functoriality laws.

## References

- Luc Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Mathematics 239,
  Springer, 1971.
- Michel André, *Homologie des algèbres commutatives*, Grundlehren der mathematischen
  Wissenschaften 206, Springer, 1974.
- Daniel G. Quillen, *Homotopical Algebra*, Lecture Notes in Mathematics 43, Springer, 1967.
- The Stacks Project Authors, *The Stacks Project*, Tag 08PL.
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits Opposite
  MonoidalCategory AlgebraicTopology
open scoped Simplicial TensorProduct ChangeOfRings

namespace PaperLib.ModuleCat
section Helpers
universe w
variable {A B ι M : Type w} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]

/-- Base-changed `B`-basis of `(ModuleCat.extendScalars f).obj (ModuleCat.of A M)` along `f`. -/
noncomputable def extendScalarsBasis (b : Module.Basis ι A M) (f : A →+* B) :
    Module.Basis ι B ((_root_.ModuleCat.extendScalars f).obj (_root_.ModuleCat.of A M)) :=
  let _ : Algebra A B := f.toAlgebra
  (b.baseChange B).map
    (@_root_.ModuleCat.extendScalarsAlgebraMapIso A B _ _ f.toAlgebra
      (_root_.ModuleCat.of A M)).toLinearEquiv.symm

/-- Evaluation of `extendScalarsBasis b f` on `i : ι` is the pure tensor `1 ⊗ₜ b i`. -/
@[simp, grind =]
lemma extendScalarsBasis_apply (b : Module.Basis ι A M) (f : A →+* B) (i : ι) :
    extendScalarsBasis b f i = (1 : B) ⊗ₜ[A, f] (b i : _root_.ModuleCat.of A M) := by
  let _ : Algebra A B := f.toAlgebra
  change ((_root_.ModuleCat.extendScalarsAlgebraMapIso (_root_.ModuleCat.of A M)).inv)
    (b.baseChange B i) = _
  rw [Module.Basis.baseChange_apply, _root_.ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]

/-- Coordinates of a pure tensor `c ⊗ₜ m` in the base-changed basis `extendScalarsBasis b f`. -/
lemma extendScalarsBasis_repr_tmul (b : Module.Basis ι A M) (f : A →+* B) (c : B) (m : M)
    (i : ι) :
    (extendScalarsBasis b f).repr (c ⊗ₜ[A, f] (m : _root_.ModuleCat.of A M)) i =
      c * f (b.repr m i) := by
  let _ : Algebra A B := f.toAlgebra
  have h1 := @_root_.ModuleCat.extendScalarsAlgebraMapIso_hom_tmul A B _ _ f.toAlgebra
    (_root_.ModuleCat.of A M) c m
  exact (congrArg (fun z ↦ (b.baseChange B).repr z i) h1).trans
    ((Module.Basis.baseChange_repr_tmul B b c m i).trans (mul_comm _ _))

/-- Commutation criterion for `extendScalars` morphisms via their `restrictScalars` mates. -/
lemma extendScalars_comm_of_semilinear {A₀ A₁ : Type w} [CommRing A₀] [CommRing A₁]
    (φ : A₀ →+* A₁) {X₁ X₀ : _root_.ModuleCat.{w} A₀} {Y₁ Y₀ : _root_.ModuleCat.{w} A₁}
    (dX : X₁ ⟶ X₀) (dY : Y₁ ⟶ Y₀)
    (s₁ : X₁ ⟶ (_root_.ModuleCat.restrictScalars φ).obj Y₁)
    (s₀ : X₀ ⟶ (_root_.ModuleCat.restrictScalars φ).obj Y₀)
    (hcomm : ∀ x : X₁, (s₀ (dX x) : Y₀) = dY (s₁ x)) :
    ((_root_.ModuleCat.extendRestrictScalarsAdj φ).homEquiv X₁ Y₁).symm s₁ ≫ dY =
      (_root_.ModuleCat.extendScalars φ).map dX ≫
        ((_root_.ModuleCat.extendRestrictScalarsAdj φ).homEquiv X₀ Y₀).symm s₀ := by
  let adj := _root_.ModuleCat.extendRestrictScalarsAdj.{w} φ
  apply (adj.homEquiv X₁ Y₀).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    (adj.homEquiv X₁ Y₁).apply_symm_apply, (adj.homEquiv X₀ Y₀).apply_symm_apply]
  ext x
  exact (hcomm x).symm

end Helpers
end PaperLib.ModuleCat

namespace PaperLib.CommAlgCat
section OverCotangent
universe u w
variable (R : Type u) [CommRing R] (B : _root_.CommAlgCat.{w} R)

/-- Relative cotangent `B`-module `Ω_{P/R ↓ B} = B ⊗_P Ω[P⁄R]` of `(P → B)` in `Over B`. -/
@[expose] noncomputable def overCotangentObj (P : Over B) : _root_.ModuleCat.{w} B :=
  (_root_.ModuleCat.extendScalars P.hom.hom.toRingHom).obj (_root_.ModuleCat.of P.left Ω[P.left⁄R])

/-- Definitional unfolding of `overCotangentObj R B P` as `B ⊗_{P.left} Ω[P.left⁄R]`. -/
lemma overCotangentObj_def (P : Over B) : overCotangentObj R B P =
    (_root_.ModuleCat.extendScalars P.hom.hom.toRingHom).obj
      (_root_.ModuleCat.of P.left Ω[P.left⁄R]) := rfl

/-- Pure tensor `b ⊗ ω` inside `overCotangentObj R B P = B ⊗_{P.left} Ω[P.left⁄R]`. -/
@[expose] noncomputable def overCotangentTmul (P : Over B) (b : B) (ω : Ω[P.left⁄R]) :
    overCotangentObj R B P :=
  b ⊗ₜ[P.left, P.hom.hom.toRingHom] (ω : _root_.ModuleCat.of P.left Ω[P.left⁄R])

/-- Definitional unfolding of `overCotangentTmul R B P b ω` as a pure tensor in `B ⊗_P Ω[P⁄R]`. -/
lemma overCotangentTmul_def (P : Over B) (b : B) (ω : Ω[P.left⁄R]) :
    overCotangentTmul R B P b ω =
      b ⊗ₜ[P.left, P.hom.hom.toRingHom] (ω : _root_.ModuleCat.of P.left Ω[P.left⁄R]) := rfl

/-- A pure tensor `b ⊗ 0` in `overCotangentObj R B P` vanishes. -/
@[simp, grind =]
lemma overCotangentTmul_zero (P : Over B) (b : B) :
    overCotangentTmul R B P b 0 = 0 := TensorProduct.tmul_zero _ _

/-- A pure tensor `0 ⊗ ω` in `overCotangentObj R B P` vanishes. -/
@[simp, grind =]
lemma zero_overCotangentTmul (P : Over B) (ω : Ω[P.left⁄R]) :
    overCotangentTmul R B P 0 ω = 0 := TensorProduct.zero_tmul _ _

/-- Right additivity of `overCotangentTmul` in the Kähler differential argument. -/
@[simp, grind =]
lemma overCotangentTmul_add (P : Over B) (b : B) (ω₁ ω₂ : Ω[P.left⁄R]) :
    overCotangentTmul R B P b (ω₁ + ω₂) =
      overCotangentTmul R B P b ω₁ + overCotangentTmul R B P b ω₂ := TensorProduct.tmul_add _ _ _

/-- Left additivity of `overCotangentTmul` in the `B`-scalar argument. -/
@[simp, grind =]
lemma add_overCotangentTmul (P : Over B) (b₁ b₂ : B) (ω : Ω[P.left⁄R]) :
    overCotangentTmul R B P (b₁ + b₂) ω =
      overCotangentTmul R B P b₁ ω + overCotangentTmul R B P b₂ ω := TensorProduct.add_tmul _ _ _

/-- Left `B`-scalar multiplication on `overCotangentTmul` multiplies the `B`-factor. -/
@[simp, grind =]
lemma smul_overCotangentTmul (P : Over B) (b₁ b₂ : B) (ω : Ω[P.left⁄R]) :
    b₁ • overCotangentTmul R B P b₂ ω = overCotangentTmul R B P (b₁ * b₂) ω :=
  _root_.ModuleCat.ExtendScalars.smul_tmul P.hom.hom.toRingHom
    (M := _root_.ModuleCat.of P.left Ω[P.left⁄R]) b₁ b₂ ω

/-- Moving a `P.left`-scalar across the tensor product in `overCotangentTmul` via `P.hom`. -/
@[simp, grind =]
lemma overCotangentTmul_smul (P : Over B) (b : B) (p : P.left) (ω : Ω[P.left⁄R]) :
    overCotangentTmul R B P b (p • ω) = overCotangentTmul R B P (P.hom p * b) ω := by
  let _ : Algebra P.left B := P.hom.hom.toRingHom.toAlgebra
  have heq : ∀ (c : B) (η : Ω[P.left⁄R]), overCotangentTmul R B P c η =
      (@_root_.ModuleCat.extendScalarsAlgebraMapIso P.left B _ _ P.hom.hom.toRingHom.toAlgebra
        (_root_.ModuleCat.of P.left Ω[P.left⁄R])).inv
          (c ⊗ₜ[P.left] (η : _root_.ModuleCat.of P.left Ω[P.left⁄R])) :=
    fun c η ↦ (@_root_.ModuleCat.extendScalarsAlgebraMapIso_inv_tmul P.left B _ _
      P.hom.hom.toRingHom.toAlgebra (_root_.ModuleCat.of P.left Ω[P.left⁄R]) c η).symm
  rw [heq, heq]; congr 1
  exact (TensorProduct.smul_tmul p b (ω : _root_.ModuleCat.of P.left Ω[P.left⁄R])).symm

private noncomputable def overCotangentLiftAux (P : Over B) {N : Type w} [AddCommGroup N]
    [Module R N] [Module B N] [IsScalarTower R B N] (f : P.left →ₗ[R] N)
    (hf : ∀ p q : P.left, f (p * q) = P.hom p • f q + P.hom q • f p) :
    _root_.ModuleCat.of P.left Ω[P.left⁄R] ⟶
      (_root_.ModuleCat.restrictScalars P.hom.hom.toRingHom).obj (_root_.ModuleCat.of B N) :=
  let _ : Algebra P.left B := P.hom.hom.toRingHom.toAlgebra
  let _ : Module P.left N := Module.compHom N P.hom.hom.toRingHom
  have _ : IsScalarTower R P.left B :=
    IsScalarTower.of_algebraMap_eq' P.hom.hom.comp_algebraMap.symm
  have _ : IsScalarTower P.left B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower R P.left N := IsScalarTower.to₁₂₄ R P.left B N
  let D : Derivation R P.left N :=
    { toLinearMap := f, leibniz' := hf, map_one_eq_zero' := by
        have h1 := hf 1 1; have hone : P.hom 1 = 1 := P.hom.hom.map_one
        rw [one_mul, hone, one_smul] at h1; exact add_eq_left.mp h1.symm }
  _root_.ModuleCat.semilinearMapAddEquiv P.hom.hom.toRingHom
    (_root_.ModuleCat.of P.left Ω[P.left⁄R]) (_root_.ModuleCat.of B N)
    { toFun := D.liftKaehlerDifferential
      map_add' := map_add _
      map_smul' := fun p ω ↦ D.liftKaehlerDifferential.map_smul p ω }

/-- Universal `B`-linear lift `B ⊗_P Ω[P⁄R] ⟶ N` induced by an `R`-linear map `f : P →ₗ[R] N`
satisfying `f (p * q) = P.hom p • f q + P.hom q • f p`. -/
noncomputable def overCotangentLift (P : Over B) {N : Type w} [AddCommGroup N] [Module R N]
    [Module B N] [IsScalarTower R B N] (f : P.left →ₗ[R] N)
    (hf : ∀ p q : P.left, f (p * q) = P.hom p • f q + P.hom q • f p) :
    overCotangentObj R B P ⟶ _root_.ModuleCat.of B N :=
  ((_root_.ModuleCat.extendRestrictScalarsAdj P.hom.hom.toRingHom).homEquiv _ _).symm
    (overCotangentLiftAux R B P f hf)

/-- Evaluation of `overCotangentLift` on a pure tensor `b ⊗ d(p)` equals `b • f p`. -/
@[simp, grind =]
lemma overCotangentLift_tmul_D (P : Over B) {N : Type w} [AddCommGroup N]
    [Module R N] [Module B N] [IsScalarTower R B N] (f : P.left →ₗ[R] N)
    (hf : ∀ p q : P.left, f (p * q) = P.hom p • f q + P.hom q • f p) (b : B) (p : P.left) :
    overCotangentLift R B P f hf (overCotangentTmul R B P b (KaehlerDifferential.D R P.left p)) =
      b • f p := by
  let _ : Algebra P.left B := P.hom.hom.toRingHom.toAlgebra
  let _ : Module P.left N := Module.compHom N P.hom.hom.toRingHom
  have _ : IsScalarTower R P.left B :=
    IsScalarTower.of_algebraMap_eq' P.hom.hom.comp_algebraMap.symm
  have _ : IsScalarTower P.left B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower R P.left N := IsScalarTower.to₁₂₄ R P.left B N
  have hb : overCotangentTmul R B P b (KaehlerDifferential.D R P.left p) =
      b • overCotangentTmul R B P 1 (KaehlerDifferential.D R P.left p) := by
    rw [smul_overCotangentTmul, mul_one]
  rw [hb, map_smul]; congr 1
  let D : Derivation R P.left N :=
    { toLinearMap := f, leibniz' := hf, map_one_eq_zero' := by
        have h1 := hf 1 1; have hone : P.hom 1 = 1 := P.hom.hom.map_one
        rw [one_mul, hone, one_smul] at h1; exact add_eq_left.mp h1.symm }
  exact (congrArg (fun ξ : _root_.ModuleCat.of P.left Ω[P.left⁄R] ⟶
      (_root_.ModuleCat.restrictScalars P.hom.hom.toRingHom).obj (_root_.ModuleCat.of B N) ↦
      (ξ (KaehlerDifferential.D R P.left p) : N))
    (((_root_.ModuleCat.extendRestrictScalarsAdj P.hom.hom.toRingHom).homEquiv _ _).apply_symm_apply
      (overCotangentLiftAux R B P f hf))).trans (Derivation.liftKaehlerDifferential_comp_D D p)

private noncomputable def overCotangentMapAux {P Q : Over B} (φ : P ⟶ Q) :
    _root_.ModuleCat.of P.left Ω[P.left⁄R] ⟶
      (_root_.ModuleCat.restrictScalars P.hom.hom.toRingHom).obj (overCotangentObj R B Q) :=
  _root_.ModuleCat.semilinearMapAddEquiv P.hom.hom.toRingHom
    (_root_.ModuleCat.of P.left Ω[P.left⁄R]) (overCotangentObj R B Q)
    { toFun := fun ω ↦ overCotangentTmul R B Q 1 (KaehlerDifferential.mapSemilinear φ.left.hom ω)
      map_add' := fun x y ↦ by rw [map_add, overCotangentTmul_add]
      map_smul' := fun p ω ↦ by
        have hw : Q.hom (φ.left p) = P.hom p := congrArg (fun f : P.left ⟶ B ↦ f p) (Over.w φ)
        change overCotangentTmul R B Q 1 (KaehlerDifferential.mapSemilinear φ.left.hom (p • ω)) =
          P.hom p • overCotangentTmul R B Q 1 (KaehlerDifferential.mapSemilinear φ.left.hom ω)
        rw [KaehlerDifferential.mapSemilinear_smul, overCotangentTmul_smul, hw,
          smul_overCotangentTmul] }

/-- Induced `B`-linear morphism `B ⊗_P Ω[P⁄R] ⟶ B ⊗_Q Ω[Q⁄R]` for `φ : P ⟶ Q` in `Over B`. -/
noncomputable def overCotangentMap {P Q : Over B} (φ : P ⟶ Q) :
    overCotangentObj R B P ⟶ overCotangentObj R B Q :=
  ((_root_.ModuleCat.extendRestrictScalarsAdj P.hom.hom.toRingHom).homEquiv _ _).symm
    (overCotangentMapAux R B φ)

/-- Evaluation of `overCotangentMap` on a pure tensor `b ⊗ ω`. -/
@[simp, grind =]
lemma overCotangentMap_tmul {P Q : Over B} (φ : P ⟶ Q) (b : B) (ω : Ω[P.left⁄R]) :
    overCotangentMap R B φ (overCotangentTmul R B P b ω) =
      overCotangentTmul R B Q b (KaehlerDifferential.mapSemilinear φ.left.hom ω) := by
  have hb : overCotangentTmul R B P b ω = b • overCotangentTmul R B P 1 ω := by
    rw [smul_overCotangentTmul, mul_one]
  rw [hb, map_smul]
  have h1 : overCotangentMap R B φ (overCotangentTmul R B P 1 ω) =
      overCotangentTmul R B Q 1 (KaehlerDifferential.mapSemilinear φ.left.hom ω) :=
    congrArg (fun g : _root_.ModuleCat.of P.left Ω[P.left⁄R] ⟶
        (_root_.ModuleCat.restrictScalars P.hom.hom.toRingHom).obj (overCotangentObj R B Q) ↦
        (g ω : overCotangentObj R B Q))
      (((_root_.ModuleCat.extendRestrictScalarsAdj P.hom.hom.toRingHom).homEquiv
          _ _).apply_symm_apply
        (overCotangentMapAux R B φ))
  rw [h1, smul_overCotangentTmul, mul_one]

/-- Relative cotangent functor `Over B ⥤ ModuleCat B` sending `(P → B)` to `B ⊗_P Ω[P⁄R]`
and `φ : P ⟶ Q` to `b ⊗ d_{P/R}(p) ↦ b ⊗ d_{Q/R}(φ(p))`. -/
@[expose] noncomputable def overCotangentFunctor : Over B ⥤ _root_.ModuleCat.{w} B where
  obj P := overCotangentObj R B P
  map φ := overCotangentMap R B φ
  map_id P := by
    apply _root_.ModuleCat.ExtendScalars.hom_ext; intro (ω : Ω[P.left⁄R])
    have h1 := overCotangentMap_tmul R B (𝟙 P) 1 ω
    have hid : (Over.Hom.left (𝟙 P)).hom = AlgHom.id R P.left := rfl
    rw [hid, KaehlerDifferential.mapSemilinear_id_apply] at h1; exact h1
  map_comp {P Q T} φ ψ := by
    apply _root_.ModuleCat.ExtendScalars.hom_ext; intro (ω : Ω[P.left⁄R])
    have h1 := overCotangentMap_tmul R B (φ ≫ ψ) 1 ω
    have h2 := overCotangentMap_tmul R B φ 1 ω
    have h3 := overCotangentMap_tmul R B ψ 1 (KaehlerDifferential.mapSemilinear φ.left.hom ω)
    have hcomp : (Over.Hom.left (φ ≫ ψ)).hom = ψ.left.hom.comp φ.left.hom := rfl
    rw [hcomp, KaehlerDifferential.mapSemilinear_comp_apply] at h1
    exact h1.trans (h3.symm.trans (congrArg (overCotangentMap R B ψ) h2.symm))

/-- Definitional unfolding of `overCotangentFunctor R B`. -/
lemma overCotangentFunctor_def : overCotangentFunctor R B =
    { obj := overCotangentObj R B, map := fun φ ↦ overCotangentMap R B φ,
      map_id := (overCotangentFunctor R B).map_id,
      map_comp := (overCotangentFunctor R B).map_comp } := rfl

/-- Action of `overCotangentFunctor R B` on objects of `Over B`. -/
@[simp, grind =]
lemma overCotangentFunctor_obj (P : Over B) :
    (overCotangentFunctor R B).obj P = overCotangentObj R B P := rfl

/-- Action of `overCotangentFunctor R B` on morphisms of `Over B`. -/
@[simp, grind =]
lemma overCotangentFunctor_map {P Q : Over B} (φ : P ⟶ Q) :
    (overCotangentFunctor R B).map φ = overCotangentMap R B φ := rfl

/-- Action of `overCotangentMap R B φ` on a generator `b ⊗ d(p)` sends `p` to `φ.left p`. -/
@[grind =]
lemma overCotangentMap_overCotangentTmul_D {P Q : Over B} (φ : P ⟶ Q) (b : B)
    (p : P.left) :
    overCotangentMap R B φ (overCotangentTmul R B P b (KaehlerDifferential.D R P.left p)) =
      overCotangentTmul R B Q b (KaehlerDifferential.D R Q.left (φ.left p)) := by
  rw [overCotangentMap_tmul, KaehlerDifferential.mapSemilinear_D]

/-- Canonical isomorphism `B ⊗_B Ω[B⁄R] ≅ Ω[B⁄R]` on `Over.mk (𝟙 B)`. -/
@[expose] noncomputable def overCotangentIdIso :
    overCotangentObj R B (Over.mk (𝟙 B)) ≅ _root_.ModuleCat.of B Ω[B⁄R] :=
  (_root_.ModuleCat.extendScalarsId B).app (_root_.ModuleCat.of B Ω[B⁄R])

/-- The inverse of `overCotangentIdIso R B` sends `ω` to `1 ⊗ ω`. -/
@[simp, grind =]
lemma overCotangentIdIso_inv_apply (ω : Ω[B⁄R]) :
    (overCotangentIdIso R B).inv ω = overCotangentTmul R B (Over.mk (𝟙 B)) 1 ω :=
  _root_.ModuleCat.extendScalarsId_inv_app_apply (R := B) (_root_.ModuleCat.of B Ω[B⁄R]) ω

/-- The forward map of `overCotangentIdIso R B` sends `b ⊗ ω` to `b • ω`. -/
@[simp, grind =]
lemma overCotangentIdIso_hom_tmul (b : B) (ω : Ω[B⁄R]) :
    (overCotangentIdIso R B).hom (overCotangentTmul R B (Over.mk (𝟙 B)) b ω) = b • ω := by
  have h1 : (overCotangentIdIso R B).hom (overCotangentTmul R B (Over.mk (𝟙 B)) 1 ω) = ω :=
    _root_.ModuleCat.extendScalarsId_hom_app_one_tmul (R := B) (_root_.ModuleCat.of B Ω[B⁄R]) ω
  have hb : overCotangentTmul R B (Over.mk (𝟙 B)) b ω =
      b • overCotangentTmul R B (Over.mk (𝟙 B)) 1 ω := by rw [smul_overCotangentTmul, mul_one]
  exact (congrArg (overCotangentIdIso R B).hom hb).trans
    (((overCotangentIdIso R B).hom.hom.map_smul b _).trans (congrArg (b • ·) h1))

/-- Simplicial `B`-module functor `SimplicialObject (Over B) ⥤ SimplicialObject (ModuleCat B)`. -/
@[expose] noncomputable def overCotangentSimplicialFunctor :
    SimplicialObject (Over B) ⥤ SimplicialObject (_root_.ModuleCat.{w} B) :=
  (SimplicialObject.whiskering (Over B) (_root_.ModuleCat.{w} B)).obj (overCotangentFunctor R B)

/-- Definitional unfolding of `overCotangentSimplicialFunctor R B` via whiskering. -/
lemma overCotangentSimplicialFunctor_def : overCotangentSimplicialFunctor R B =
    (SimplicialObject.whiskering (Over B) (_root_.ModuleCat.{w} B)).obj
      (overCotangentFunctor R B) := rfl

/-- Simplicial degree-`n` object of `(overCotangentSimplicialFunctor R B).obj Q`. -/
@[simp, grind =]
lemma overCotangentSimplicialFunctor_obj_obj (Q : SimplicialObject (Over B))
    (n : SimplexCategoryᵒᵖ) :
    ((overCotangentSimplicialFunctor R B).obj Q).obj n = overCotangentObj R B (Q.obj n) := rfl

/-- Simplicial face maps of `(overCotangentSimplicialFunctor R B).obj Q`. -/
@[simp, grind =]
lemma overCotangentSimplicialFunctor_obj_δ (Q : SimplicialObject (Over B))
    {n : ℕ} (i : Fin (n + 2)) :
    ((overCotangentSimplicialFunctor R B).obj Q).δ i = overCotangentMap R B (Q.δ i) := rfl

/-- Degree-`n` component of `(overCotangentSimplicialFunctor R B).map f`. -/
@[simp, grind =]
lemma overCotangentSimplicialFunctor_map_app {Q Q' : SimplicialObject (Over B)}
    (f : Q ⟶ Q') (n : SimplexCategoryᵒᵖ) :
    ((overCotangentSimplicialFunctor R B).map f).app n = overCotangentMap R B (f.app n) := rfl

/-- Alternating face map cotangent complex functor
`SimplicialObject (Over B) ⥤ ChainComplex (ModuleCat B) ℕ`. -/
@[expose] noncomputable def overCotangentComplexFunctor :
    SimplicialObject (Over B) ⥤ ChainComplex (_root_.ModuleCat.{w} B) ℕ :=
  overCotangentSimplicialFunctor R B ⋙ alternatingFaceMapComplex (_root_.ModuleCat.{w} B)

/-- Definitional unfolding of `overCotangentComplexFunctor R B`. -/
lemma overCotangentComplexFunctor_def : overCotangentComplexFunctor R B =
    overCotangentSimplicialFunctor R B ⋙ alternatingFaceMapComplex (_root_.ModuleCat.{w} B) := rfl

/-- Degree-`n` term of the slice cotangent complex `(overCotangentComplexFunctor R B).obj Q`. -/
@[simp, grind =]
lemma overCotangentComplexFunctor_obj_X (Q : SimplicialObject (Over B)) (n : ℕ) :
    ((overCotangentComplexFunctor R B).obj Q).X n = overCotangentObj R B (Q.obj (op ⦋n⦌)) := rfl

/-- Alternating face map differential of `(overCotangentComplexFunctor R B).obj Q`. -/
lemma overCotangentComplexFunctor_obj_d (Q : SimplicialObject (Over B)) (n : ℕ) :
    ((overCotangentComplexFunctor R B).obj Q).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • overCotangentMap R B (Q.δ i) :=
  AlternatingFaceMapComplex.obj_d_eq ((overCotangentSimplicialFunctor R B).obj Q) n

/-- Degree-`n` component of the chain map `(overCotangentComplexFunctor R B).map f`. -/
@[simp, grind =]
lemma overCotangentComplexFunctor_map_f {Q Q' : SimplicialObject (Over B)}
    (f : Q ⟶ Q') (n : ℕ) :
    (((overCotangentComplexFunctor R B).map f).f n) = overCotangentMap R B (f.app (op ⦋n⦌)) := rfl

section SimplicialHomotopyInvariance
variable {R B} {Q Q' : SimplicialObject (Over B)}

/-- Every combinatorial simplicial homotopy `h` between `f, g : Q ⟶ Q'` in
`SimplicialObject (Over B)` induces a `B`-linear chain homotopy between `L(f)` and `L(g)`. -/
@[expose] noncomputable def overCotangentChainHomotopy {f g : Q ⟶ Q'}
    (H : SimplicialObject.Homotopy f g) :
    Homotopy ((overCotangentComplexFunctor R B).map f) ((overCotangentComplexFunctor R B).map g) :=
  (H.whiskerRight (overCotangentFunctor R B)).toChainHomotopy

/-- Definitional unfolding of `overCotangentChainHomotopy`. -/
lemma overCotangentChainHomotopy_def {f g : Q ⟶ Q'} (H : SimplicialObject.Homotopy f g) :
    overCotangentChainHomotopy H =
      (H.whiskerRight (overCotangentFunctor R B)).toChainHomotopy := rfl

/-- Explicit alternating-sum formula for `overCotangentChainHomotopy` in degree `n`. -/
@[simp, grind =]
lemma overCotangentChainHomotopy_hom_succ {f g : Q ⟶ Q'}
    (H : SimplicialObject.Homotopy f g) (n : ℕ) :
    (overCotangentChainHomotopy H).hom n (n + 1) =
      -∑ k : Fin (n + 1), ((-1 : ℤ) ^ (k : ℕ)) • overCotangentMap R B (H.h k) :=
  SimplicialObject.Homotopy.ToChainHomotopy.hom_eq (H.whiskerRight (overCotangentFunctor R B)) n

/-- Homotopic slice simplicial morphisms induce equal maps on homology of `L(- / B)`. -/
theorem overCotangentComplex_homologyMap_eq_of_homotopy {f g : Q ⟶ Q'}
    (H : SimplicialObject.Homotopy f g) (n : ℕ) :
    HomologicalComplex.homologyMap ((overCotangentComplexFunctor R B).map f) n =
      HomologicalComplex.homologyMap ((overCotangentComplexFunctor R B).map g) n :=
  (overCotangentChainHomotopy H).homologyMap_eq n

/-- Simplicially homotopy equivalent slice algebras in `SimplicialObject (Over B)` have chain
homotopy equivalent cotangent complexes `L(Q/B) ≃ L(Q'/B)`. -/
@[expose] noncomputable def overCotangentHomotopyEquiv (f : Q ⟶ Q') (g : Q' ⟶ Q)
    (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) :
    HomotopyEquiv ((overCotangentComplexFunctor R B).obj Q)
      ((overCotangentComplexFunctor R B).obj Q') where
  hom := (overCotangentComplexFunctor R B).map f
  inv := (overCotangentComplexFunctor R B).map g
  homotopyHomInvId := (Homotopy.ofEq ((overCotangentComplexFunctor R B).map_comp f g).symm).trans <|
    (overCotangentChainHomotopy hfg).trans
      (Homotopy.ofEq ((overCotangentComplexFunctor R B).map_id Q))
  homotopyInvHomId := (Homotopy.ofEq ((overCotangentComplexFunctor R B).map_comp g f).symm).trans <|
    (overCotangentChainHomotopy hgf).trans
      (Homotopy.ofEq ((overCotangentComplexFunctor R B).map_id Q'))

/-- Forward chain map of `overCotangentHomotopyEquiv f g hfg hgf`. -/
@[simp, grind =]
lemma overCotangentHomotopyEquiv_hom (f : Q ⟶ Q') (g : Q' ⟶ Q)
    (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) :
    (overCotangentHomotopyEquiv f g hfg hgf).hom = (overCotangentComplexFunctor R B).map f := rfl

/-- Inverse chain map of `overCotangentHomotopyEquiv f g hfg hgf`. -/
@[simp, grind =]
lemma overCotangentHomotopyEquiv_inv (f : Q ⟶ Q') (g : Q' ⟶ Q)
    (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) :
    (overCotangentHomotopyEquiv f g hfg hgf).inv = (overCotangentComplexFunctor R B).map g := rfl

/-- Canonical `B`-linear isomorphism `H_n(L(Q/B)) ≅ H_n(L(Q'/B))` from a homotopy equivalence. -/
@[expose] noncomputable def overCotangentHomologyIsoOfHomotopyEquiv (f : Q ⟶ Q') (g : Q' ⟶ Q)
    (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) (n : ℕ) :
    (((overCotangentComplexFunctor R B).obj Q).homology n) ≅
      (((overCotangentComplexFunctor R B).obj Q').homology n) :=
  (overCotangentHomotopyEquiv f g hfg hgf).toHomologyIso n

/-- Definitional unfolding of `overCotangentHomologyIsoOfHomotopyEquiv`. -/
lemma overCotangentHomologyIsoOfHomotopyEquiv_def (f : Q ⟶ Q') (g : Q' ⟶ Q)
    (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) (n : ℕ) :
    overCotangentHomologyIsoOfHomotopyEquiv f g hfg hgf n =
      (overCotangentHomotopyEquiv f g hfg hgf).toHomologyIso n := rfl

/-- Canonical `B`-linear isomorphism `H_n(L(Q/B) ⊗_B M) ≅ H_n(L(Q'/B) ⊗_B M)`. -/
@[expose] noncomputable def overCotangentTensorHomologyIsoOfHomotopyEquiv (f : Q ⟶ Q')
    (g : Q' ⟶ Q) (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) (M : _root_.ModuleCat.{w} B) (n : ℕ) :
    ((((tensorRight M).mapHomologicalComplex _).obj
      ((overCotangentComplexFunctor R B).obj Q)).homology n) ≅
    ((((tensorRight M).mapHomologicalComplex _).obj
      ((overCotangentComplexFunctor R B).obj Q')).homology n) :=
  ((tensorRight M).mapHomotopyEquiv (overCotangentHomotopyEquiv f g hfg hgf)).toHomologyIso n

/-- Definitional unfolding of `overCotangentTensorHomologyIsoOfHomotopyEquiv`. -/
lemma overCotangentTensorHomologyIsoOfHomotopyEquiv_def (f : Q ⟶ Q') (g : Q' ⟶ Q)
    (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) (M : _root_.ModuleCat.{w} B) (n : ℕ) :
    overCotangentTensorHomologyIsoOfHomotopyEquiv f g hfg hgf M n =
      ((tensorRight M).mapHomotopyEquiv
        (overCotangentHomotopyEquiv f g hfg hgf)).toHomologyIso n := rfl

/-- Canonical `B`-linear isomorphism `H^n(Hom_B(L(Q'/B), M)) ≅ H^n(Hom_B(L(Q/B), M))`. -/
@[expose] noncomputable def overCotangentCohomologyIsoOfHomotopyEquiv (f : Q ⟶ Q') (g : Q' ⟶ Q)
    (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) (M : _root_.ModuleCat.{w} B) (n : ℕ) :
    ((((overCotangentComplexFunctor R B).obj Q').linearYonedaObj B M).homology n) ≅
      ((((overCotangentComplexFunctor R B).obj Q).linearYonedaObj B M).homology n) :=
  ((overCotangentHomotopyEquiv f g hfg hgf).linearYonedaFunctorMap B M).toHomologyIso n

/-- Definitional unfolding of `overCotangentCohomologyIsoOfHomotopyEquiv`. -/
lemma overCotangentCohomologyIsoOfHomotopyEquiv_def (f : Q ⟶ Q') (g : Q' ⟶ Q)
    (hfg : SimplicialObject.Homotopy (f ≫ g) (𝟙 Q))
    (hgf : SimplicialObject.Homotopy (g ≫ f) (𝟙 Q')) (M : _root_.ModuleCat.{w} B) (n : ℕ) :
    overCotangentCohomologyIsoOfHomotopyEquiv f g hfg hgf M n =
      ((overCotangentHomotopyEquiv f g hfg hgf).linearYonedaFunctorMap B M).toHomologyIso n := rfl
end SimplicialHomotopyInvariance
end OverCotangent
end PaperLib.CommAlgCat

namespace PaperLib.Algebra

section DefinitionsAndBases
universe u v
variable (R : Type u) [CommRing R] (B : Type (max u v)) [CommRing B] [_root_.Algebra R B]

/-- The `n`-th iterated polynomial generator stage `Y_n = P_R^{\circ n}(B)` of `B` over `R`. -/
noncomputable abbrev polynomialResolutionIndex (n : ℕ) : Type (max u v) :=
  ((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionStage n).obj (_root_.CommAlgCat.of R B)

/-- Explicit slice presentation `Over.mk (ε_n : P_n(B/R) → B)` in `Over (CommAlgCat.of R B)`. -/
noncomputable abbrev polynomialOverStage (n : ℕ) : Over (_root_.CommAlgCat.of R B) :=
  Over.mk (Y := _root_.CommAlgCat.of R (MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R))
    (((_root_.CommAlgCat.polynomialAugmentedResolution.{u, v} R).obj
      (_root_.CommAlgCat.of R B)).hom.app (op ⦋n⦌))

/-- Canonical cotangent complex `L_{B/R} := L(P_•(B/R) / B)` in `ChainComplex (ModuleCat B) ℕ`
(Stacks Tag 08PL). -/
@[expose] noncomputable def cotangentComplex : ChainComplex (_root_.ModuleCat.{max u v} B) ℕ :=
  (PaperLib.CommAlgCat.overCotangentComplexFunctor R (_root_.CommAlgCat.of R B)).obj
    (PaperLib.CommAlgCat.polynomialSliceResolution.{u, v} R (_root_.CommAlgCat.of R B))

/-- Definitional unfolding of `cotangentComplex R B` via `polynomialSliceResolution`. -/
lemma cotangentComplex_def : cotangentComplex.{u, v} R B =
    (PaperLib.CommAlgCat.overCotangentComplexFunctor R (_root_.CommAlgCat.of R B)).obj
      (PaperLib.CommAlgCat.polynomialSliceResolution.{u, v} R (_root_.CommAlgCat.of R B)) := rfl

/-- Degree-`n` term of `cotangentComplex R B` as `overCotangentObj` at `polynomialOverStage`. -/
lemma cotangentComplex_X_eq (n : ℕ) : (cotangentComplex.{u, v} R B).X n =
    PaperLib.CommAlgCat.overCotangentObj R (_root_.CommAlgCat.of R B)
      (polynomialOverStage.{u, v} R B n) := rfl

/-- The `n`-th homology `B`-module `H_n(L_{B/R})` of `L_{B/R}`. -/
@[expose] noncomputable def cotangentHomology (n : ℕ) : _root_.ModuleCat.{max u v} B :=
  (cotangentComplex.{u, v} R B).homology n

/-- Definitional unfolding of `cotangentHomology R B n` as `(cotangentComplex R B).homology n`. -/
lemma cotangentHomology_def (n : ℕ) :
    cotangentHomology.{u, v} R B n = (cotangentComplex.{u, v} R B).homology n := rfl

/-- Pure tensor `b ⊗ ω` in degree `n` of `cotangentComplex R B`. -/
@[expose] noncomputable def cotangentComplexTmul (n : ℕ) (b : B)
    (ω : Ω[MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R⁄R]) :
    (cotangentComplex.{u, v} R B).X n :=
  PaperLib.CommAlgCat.overCotangentTmul R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) b ω

/-- Definitional unfolding of `cotangentComplexTmul R B n b ω`. -/
lemma cotangentComplexTmul_def (n : ℕ) (b : B)
    (ω : Ω[MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R⁄R]) :
    cotangentComplexTmul.{u, v} R B n b ω =
      PaperLib.CommAlgCat.overCotangentTmul R (_root_.CommAlgCat.of R B)
        (polynomialOverStage.{u, v} R B n) b ω :=
  rfl

/-- A pure tensor `b ⊗ 0` in degree `n` of `cotangentComplex R B` vanishes. -/
@[simp, grind =]
lemma cotangentComplexTmul_zero (n : ℕ) (b : B) :
    cotangentComplexTmul.{u, v} R B n b 0 = 0 :=
  PaperLib.CommAlgCat.overCotangentTmul_zero R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) b

/-- A pure tensor `0 ⊗ ω` in degree `n` of `cotangentComplex R B` vanishes. -/
@[simp, grind =]
lemma zero_cotangentComplexTmul (n : ℕ)
    (ω : Ω[MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R⁄R]) :
    cotangentComplexTmul.{u, v} R B n 0 ω = 0 :=
  PaperLib.CommAlgCat.zero_overCotangentTmul R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) ω

/-- Right additivity of `cotangentComplexTmul` in the Kähler differential argument. -/
@[simp, grind =]
lemma cotangentComplexTmul_add (n : ℕ) (b : B)
    (ω₁ ω₂ : Ω[MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R⁄R]) :
    cotangentComplexTmul.{u, v} R B n b (ω₁ + ω₂) =
      cotangentComplexTmul.{u, v} R B n b ω₁ + cotangentComplexTmul.{u, v} R B n b ω₂ :=
  PaperLib.CommAlgCat.overCotangentTmul_add R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) b ω₁ ω₂

/-- Left additivity of `cotangentComplexTmul` in the `B`-scalar argument. -/
@[simp, grind =]
lemma add_cotangentComplexTmul (n : ℕ) (b₁ b₂ : B)
    (ω : Ω[MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R⁄R]) :
    cotangentComplexTmul.{u, v} R B n (b₁ + b₂) ω =
      cotangentComplexTmul.{u, v} R B n b₁ ω + cotangentComplexTmul.{u, v} R B n b₂ ω :=
  PaperLib.CommAlgCat.add_overCotangentTmul R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) b₁ b₂ ω

/-- Left `B`-scalar multiplication on `cotangentComplexTmul` multiplies the `B`-factor. -/
@[simp, grind =]
lemma smul_cotangentComplexTmul (n : ℕ) (b₁ b₂ : B)
    (ω : Ω[MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R⁄R]) :
    b₁ • cotangentComplexTmul.{u, v} R B n b₂ ω =
      cotangentComplexTmul.{u, v} R B n (b₁ * b₂) ω :=
  PaperLib.CommAlgCat.smul_overCotangentTmul R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) b₁ b₂ ω

/-- Moving a polynomial scalar across the tensor product in `cotangentComplexTmul`. -/
@[simp, grind =]
lemma cotangentComplexTmul_smul (n : ℕ) (b : B)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R)
    (ω : Ω[MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R⁄R]) :
    cotangentComplexTmul.{u, v} R B n b (p • ω) =
      cotangentComplexTmul.{u, v} R B n ((polynomialOverStage.{u, v} R B n).hom p * b) ω :=
  PaperLib.CommAlgCat.overCotangentTmul_smul R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) b p ω

/-- Generator `1_B ⊗ d(p)` in degree `n` of `cotangentComplex R B`. -/
@[expose] noncomputable def cotangentComplexGen (n : ℕ)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    (cotangentComplex.{u, v} R B).X n :=
  cotangentComplexTmul.{u, v} R B n 1
    (KaehlerDifferential.D R (MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) p)

/-- Definitional unfolding of `cotangentComplexGen R B n p` as `1_B ⊗ d(p)`. -/
lemma cotangentComplexGen_def (n : ℕ)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexGen.{u, v} R B n p = cotangentComplexTmul.{u, v} R B n 1
      (KaehlerDifferential.D R (MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) p) := rfl

/-- The generator `1_B ⊗ d(0)` vanishes in degree `n` of `cotangentComplex R B`. -/
@[simp, grind =]
lemma cotangentComplexGen_zero (n : ℕ) : cotangentComplexGen.{u, v} R B n 0 = 0 :=
  by rw [cotangentComplexGen_def, map_zero, cotangentComplexTmul_zero]

/-- The generator `1_B ⊗ d(1)` vanishes in degree `n` of `cotangentComplex R B`. -/
@[simp, grind =]
lemma cotangentComplexGen_one (n : ℕ) : cotangentComplexGen.{u, v} R B n 1 = 0 :=
  by rw [cotangentComplexGen_def, Derivation.map_one_eq_zero, cotangentComplexTmul_zero]

/-- The generator `1_B ⊗ d(C r)` vanishes on constant polynomials `r ∈ R`. -/
@[simp, grind =]
lemma cotangentComplexGen_C (n : ℕ) (r : R) :
    cotangentComplexGen.{u, v} R B n (MvPolynomial.C r) = 0 := by
  rw [cotangentComplexGen_def, MvPolynomial.derivation_C, cotangentComplexTmul_zero]

/-- Additivity of `cotangentComplexGen` in the polynomial argument. -/
@[simp, grind =]
lemma cotangentComplexGen_add (n : ℕ)
    (p q : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexGen.{u, v} R B n (p + q) =
      cotangentComplexGen.{u, v} R B n p + cotangentComplexGen.{u, v} R B n q := by
  rw [cotangentComplexGen_def, map_add, cotangentComplexTmul_add]; rfl

/-- Compatibility of `cotangentComplexGen` with negation. -/
@[simp, grind =]
lemma cotangentComplexGen_neg (n : ℕ)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexGen.{u, v} R B n (-p) = -cotangentComplexGen.{u, v} R B n p :=
  eq_neg_of_add_eq_zero_left (by
    rw [← cotangentComplexGen_add, neg_add_cancel, cotangentComplexGen_zero])

/-- Compatibility of `cotangentComplexGen` with subtraction. -/
@[simp, grind =]
lemma cotangentComplexGen_sub (n : ℕ)
    (p q : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexGen.{u, v} R B n (p - q) =
      cotangentComplexGen.{u, v} R B n p - cotangentComplexGen.{u, v} R B n q := by
  rw [sub_eq_add_neg, cotangentComplexGen_add, cotangentComplexGen_neg, sub_eq_add_neg]

/-- Leibniz rule for `cotangentComplexGen` on products of polynomials. -/
lemma cotangentComplexGen_mul (n : ℕ)
    (p q : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexGen.{u, v} R B n (p * q) =
      ((polynomialOverStage.{u, v} R B n).hom p) • cotangentComplexGen.{u, v} R B n q +
      ((polynomialOverStage.{u, v} R B n).hom q) • cotangentComplexGen.{u, v} R B n p := by
  rw [cotangentComplexGen_def, Derivation.leibniz, cotangentComplexTmul_add,
    cotangentComplexTmul_smul, cotangentComplexTmul_smul, mul_one, mul_one,
    cotangentComplexGen_def, cotangentComplexGen_def, smul_cotangentComplexTmul,
    smul_cotangentComplexTmul, mul_one, mul_one]

/-- Canonical `B`-basis `{1_B ⊗ d(X_y) | y ∈ Y_n}` of `(cotangentComplex R B).X n`. -/
@[expose] noncomputable def cotangentComplexBasis (n : ℕ) :
    Module.Basis (polynomialResolutionIndex.{u, v} R B n) B ((cotangentComplex.{u, v} R B).X n) :=
  PaperLib.ModuleCat.extendScalarsBasis
    (KaehlerDifferential.mvPolynomialBasis R (polynomialResolutionIndex.{u, v} R B n))
    ((polynomialOverStage.{u, v} R B n).hom.hom.toRingHom)

/-- Definitional unfolding of `cotangentComplexBasis R B n`. -/
lemma cotangentComplexBasis_def (n : ℕ) : cotangentComplexBasis.{u, v} R B n =
    PaperLib.ModuleCat.extendScalarsBasis
      (KaehlerDifferential.mvPolynomialBasis R (polynomialResolutionIndex.{u, v} R B n))
      ((polynomialOverStage.{u, v} R B n).hom.hom.toRingHom) := rfl

/-- Evaluation of `cotangentComplexBasis R B n` on `y` yields `1_B ⊗ d(X_y)`. -/
@[simp, grind =]
lemma cotangentComplexBasis_apply (n : ℕ)
    (y : polynomialResolutionIndex.{u, v} R B n) :
    cotangentComplexBasis.{u, v} R B n y = cotangentComplexGen.{u, v} R B n (MvPolynomial.X y) :=
  (PaperLib.ModuleCat.extendScalarsBasis_apply
    (KaehlerDifferential.mvPolynomialBasis R (polynomialResolutionIndex.{u, v} R B n))
    ((polynomialOverStage.{u, v} R B n).hom.hom.toRingHom) y).trans
    (congrArg (cotangentComplexTmul.{u, v} R B n 1)
      (KaehlerDifferential.mvPolynomialBasis_apply R (polynomialResolutionIndex.{u, v} R B n) y))

/-- Coordinates of `b ⊗ d(p)` in `cotangentComplexBasis R B n` via partial derivatives. -/
@[simp, grind =]
lemma cotangentComplexBasis_repr_tmul_D (n : ℕ) (b : B)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R)
    (y : polynomialResolutionIndex.{u, v} R B n) :
    (cotangentComplexBasis.{u, v} R B n).repr (cotangentComplexTmul.{u, v} R B n b
      (KaehlerDifferential.D R (MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) p)) y =
      b * (polynomialOverStage.{u, v} R B n).hom (MvPolynomial.pderiv y p) :=
  (PaperLib.ModuleCat.extendScalarsBasis_repr_tmul
    (KaehlerDifferential.mvPolynomialBasis R (polynomialResolutionIndex.{u, v} R B n))
    ((polynomialOverStage.{u, v} R B n).hom.hom.toRingHom) b
    (KaehlerDifferential.D R (MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) p) y).trans
    (congrArg (fun x : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R ↦
      b * (polynomialOverStage.{u, v} R B n).hom x)
      (KaehlerDifferential.mvPolynomialBasis_repr_apply R
        (polynomialResolutionIndex.{u, v} R B n) p y))

/-- Coordinates of `1_B ⊗ d(p)` in `cotangentComplexBasis R B n` via partial derivatives. -/
@[simp, grind =]
lemma cotangentComplexBasis_repr_gen (n : ℕ)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R)
    (y : polynomialResolutionIndex.{u, v} R B n) :
    (cotangentComplexBasis.{u, v} R B n).repr (cotangentComplexGen.{u, v} R B n p) y =
      (polynomialOverStage.{u, v} R B n).hom (MvPolynomial.pderiv y p) := by
  rw [cotangentComplexGen_def, cotangentComplexBasis_repr_tmul_D, one_mul]

/-- Universal `B`-linear lift `L_n(B/R) ⟶ N` induced by a slice-Leibniz `R`-linear map on `P_n`. -/
@[expose] noncomputable def cotangentComplexLift (n : ℕ) {N : Type (max u v)} [AddCommGroup N]
    [Module R N] [Module B N] [IsScalarTower R B N]
    (f : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R →ₗ[R] N)
    (hf : ∀ p q, f (p * q) = ((polynomialOverStage.{u, v} R B n).hom p) • f q +
      ((polynomialOverStage.{u, v} R B n).hom q) • f p) :
    (cotangentComplex.{u, v} R B).X n ⟶ _root_.ModuleCat.of B N :=
  PaperLib.CommAlgCat.overCotangentLift R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) f hf

/-- Definitional unfolding of `cotangentComplexLift`. -/
lemma cotangentComplexLift_def (n : ℕ) {N : Type (max u v)} [AddCommGroup N] [Module R N]
    [Module B N] [IsScalarTower R B N]
    (f : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R →ₗ[R] N)
    (hf : ∀ p q, f (p * q) = ((polynomialOverStage.{u, v} R B n).hom p) • f q +
      ((polynomialOverStage.{u, v} R B n).hom q) • f p) :
    cotangentComplexLift.{u, v} R B n f hf =
      PaperLib.CommAlgCat.overCotangentLift R (_root_.CommAlgCat.of R B)
        (polynomialOverStage.{u, v} R B n) f hf := rfl

/-- Evaluation of `cotangentComplexLift` on a pure tensor `b ⊗ d(p)` equals `b • f p`. -/
@[simp, grind =]
lemma cotangentComplexLift_tmul_D (n : ℕ) {N : Type (max u v)} [AddCommGroup N]
    [Module R N] [Module B N] [IsScalarTower R B N]
    (f : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R →ₗ[R] N)
    (hf : ∀ p q, f (p * q) = ((polynomialOverStage.{u, v} R B n).hom p) • f q +
      ((polynomialOverStage.{u, v} R B n).hom q) • f p)
    (b : B) (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexLift.{u, v} R B n f hf (cotangentComplexTmul.{u, v} R B n b
      (KaehlerDifferential.D R (MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) p)) =
      b • f p :=
  PaperLib.CommAlgCat.overCotangentLift_tmul_D R (_root_.CommAlgCat.of R B)
    (polynomialOverStage.{u, v} R B n) f hf b p

/-- Evaluation of `cotangentComplexLift` on a generator `1_B ⊗ d(p)` equals `f p`. -/
@[simp, grind =]
lemma cotangentComplexLift_gen (n : ℕ) {N : Type (max u v)} [AddCommGroup N]
    [Module R N] [Module B N] [IsScalarTower R B N]
    (f : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R →ₗ[R] N)
    (hf : ∀ p q, f (p * q) = ((polynomialOverStage.{u, v} R B n).hom p) • f q +
      ((polynomialOverStage.{u, v} R B n).hom q) • f p)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexLift.{u, v} R B n f hf (cotangentComplexGen.{u, v} R B n p) = f p := by
  rw [cotangentComplexGen_def, cotangentComplexLift_tmul_D, one_smul]

/-- Evaluation of `cotangentComplexLift` on a basis element `e_y` equals `f (X_y)`. -/
@[grind =]
lemma cotangentComplexLift_basis (n : ℕ) {N : Type (max u v)} [AddCommGroup N]
    [Module R N] [Module B N] [IsScalarTower R B N]
    (f : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R →ₗ[R] N)
    (hf : ∀ p q, f (p * q) = ((polynomialOverStage.{u, v} R B n).hom p) • f q +
      ((polynomialOverStage.{u, v} R B n).hom q) • f p)
    (y : polynomialResolutionIndex.{u, v} R B n) :
    cotangentComplexLift.{u, v} R B n f hf (cotangentComplexBasis.{u, v} R B n y) =
      f (MvPolynomial.X y) := by
  rw [cotangentComplexBasis_apply.{u, v} R B n y, cotangentComplexLift_gen]

/-- Every term `L_n(B/R)` of the cotangent complex is a free `B`-module. -/
instance instFreeCotangentComplexX (n : ℕ) : Module.Free B ((cotangentComplex.{u, v} R B).X n) :=
  Module.Free.of_basis (cotangentComplexBasis.{u, v} R B n)

/-- Every term `L_n(B/R)` of the cotangent complex is a projective `B`-module. -/
instance instModuleProjectiveCotangentComplexX (n : ℕ) :
    Module.Projective B ((cotangentComplex.{u, v} R B).X n) :=
  Module.Projective.of_basis (cotangentComplexBasis.{u, v} R B n)

/-- Every term `L_n(B/R)` of the cotangent complex is projective in `ModuleCat B`. -/
instance instProjectiveCotangentComplexX (n : ℕ) :
    _root_.CategoryTheory.Projective ((cotangentComplex.{u, v} R B).X n) := inferInstance

/-- Every term `L_n(B/R)` of the cotangent complex is a flat `B`-module. -/
instance instFlatCotangentComplexX (n : ℕ) : Module.Flat B ((cotangentComplex.{u, v} R B).X n) :=
  inferInstance

private lemma polynomialOverStage_zero_hom_apply (p : MvPolynomial B R) :
    (((_root_.CommAlgCat.polynomialAugmentedResolution.{u, v} R).obj
      (_root_.CommAlgCat.of R B)).hom.app (op ⦋0⦌)) p = MvPolynomial.aeval (_root_.id : B → B) p :=
  congrArg (fun φ : MvPolynomial B R →ₐ[R] B ↦ φ p)
    (_root_.CommAlgCat.polynomialAugmentedResolution_hom_app_zero_hom.{u, v} R
      (_root_.CommAlgCat.of R B))

/-- General differential formula on generators `1_B ⊗ d(p)` of `L_{n+1}(B/R)`. -/
lemma cotangentComplex_d_succ_gen (n : ℕ)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B (n + 1)) R) :
    ((cotangentComplex.{u, v} R B).d (n + 1) n) (cotangentComplexGen.{u, v} R B (n + 1) p) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cotangentComplexGen.{u, v} R B n
        ((((_root_.CommAlgCat.polynomialSimplicialResolution.{u, v} R).obj
          (_root_.CommAlgCat.of R B)).δ i) p) := by
  let Q := PaperLib.CommAlgCat.polynomialSliceResolution.{u, v} R (_root_.CommAlgCat.of R B)
  let x : PaperLib.CommAlgCat.overCotangentObj R (_root_.CommAlgCat.of R B) (Q.obj (op ⦋n + 1⦌)) :=
    cotangentComplexGen.{u, v} R B (n + 1) p
  refine (congrArg (fun f : PaperLib.CommAlgCat.overCotangentObj R (_root_.CommAlgCat.of R B)
      (Q.obj (op ⦋n + 1⦌)) ⟶ PaperLib.CommAlgCat.overCotangentObj R (_root_.CommAlgCat.of R B)
      (Q.obj (op ⦋n⦌)) ↦ f.hom x)
    (PaperLib.CommAlgCat.overCotangentComplexFunctor_obj_d R (_root_.CommAlgCat.of R B) Q n)).trans
    ?_
  rw [_root_.ModuleCat.hom_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.ModuleCat.hom_zsmul, LinearMap.smul_apply]
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (PaperLib.CommAlgCat.overCotangentMap_overCotangentTmul_D R
      (_root_.CommAlgCat.of R B) (Q.δ i) 1 p)

/-- Explicit formula for `d_1 : L_1(B/R) → L_0(B/R)` on generators `1_B ⊗ d(q)`. -/
lemma cotangentComplex_d_one_zero_gen (q : MvPolynomial (MvPolynomial B R) R) :
    ((cotangentComplex.{u, v} R B).d 1 0) (cotangentComplexGen.{u, v} R B 1 q) =
      cotangentComplexGen.{u, v} R B 0
        (MvPolynomial.aeval (_root_.id : MvPolynomial B R → MvPolynomial B R) q) -
      cotangentComplexGen.{u, v} R B 0
        (MvPolynomial.rename (R := R) (MvPolynomial.aeval (_root_.id : B → B)) q) := by
  rw [cotangentComplex_d_succ_gen.{u, v} R B 0 q, Fin.sum_univ_two, Fin.val_zero, pow_zero,
    one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
  have h0 : (((_root_.CommAlgCat.polynomialSimplicialResolution.{u, v} R).obj
      (_root_.CommAlgCat.of R B)).δ (0 : Fin 2)) q =
      MvPolynomial.aeval (_root_.id : MvPolynomial B R → MvPolynomial B R) q :=
    congrArg (· q)
      (_root_.CommAlgCat.polynomialSimplicialResolution_δ_zero_hom.{u, v} R
        (_root_.CommAlgCat.of R B))
  have h1 : (((_root_.CommAlgCat.polynomialSimplicialResolution.{u, v} R).obj
      (_root_.CommAlgCat.of R B)).δ (1 : Fin 2)) q =
      MvPolynomial.rename (R := R) (MvPolynomial.aeval (_root_.id : B → B)) q :=
    congrArg (· q)
      (_root_.CommAlgCat.polynomialSimplicialResolution_δ_one_hom.{u, v} R
        (_root_.CommAlgCat.of R B))
  rw [h0, h1]

/-- On basis elements `e_p = 1_B ⊗ d(X_p)` of `L_1(B/R)`, `d_1(e_p) = 1_B ⊗ d(p) - e_{ε_B(p)}`. -/
@[grind =]
lemma cotangentComplex_d_one_zero_basis (p : MvPolynomial B R) :
    ((cotangentComplex.{u, v} R B).d 1 0) (cotangentComplexBasis.{u, v} R B 1 p) =
      cotangentComplexGen.{u, v} R B 0 p -
        cotangentComplexBasis.{u, v} R B 0 (MvPolynomial.aeval (_root_.id : B → B) p) := by
  refine (congrArg ((cotangentComplex.{u, v} R B).d 1 0)
    (cotangentComplexBasis_apply.{u, v} R B 1 p)).trans
    ((cotangentComplex_d_one_zero_gen.{u, v} R B (MvPolynomial.X (R := R) p)).trans ?_)
  have h0 : MvPolynomial.aeval (_root_.id : MvPolynomial B R → MvPolynomial B R)
      (MvPolynomial.X (R := R) p) = p := MvPolynomial.aeval_X _root_.id p
  have h1 : MvPolynomial.rename (R := R) (MvPolynomial.aeval (_root_.id : B → B))
      (MvPolynomial.X (R := R) p) =
      MvPolynomial.X (R := R) (MvPolynomial.aeval (_root_.id : B → B) p) :=
    MvPolynomial.rename_X _ p
  rw [h0, h1]; exact congrArg (cotangentComplexGen.{u, v} R B 0 p - ·)
    (cotangentComplexBasis_apply.{u, v} R B 0 (MvPolynomial.aeval (_root_.id : B → B) p)).symm

/-- On basis elements `1_B ⊗ d(X_q)` of `L_2(B/R)`,
`d_2(1_B ⊗ d(X_q)) = 1_B ⊗ d(q) - e_{∂_0(q)} + e_{∂_1(q)}`. -/
@[grind =]
lemma cotangentComplex_d_two_one_basis (q : MvPolynomial (MvPolynomial B R) R) :
    ((cotangentComplex.{u, v} R B).d 2 1) (cotangentComplexBasis.{u, v} R B 2 q) =
      cotangentComplexGen.{u, v} R B 1 q -
        cotangentComplexBasis.{u, v} R B 1
          (MvPolynomial.aeval (_root_.id : MvPolynomial B R → MvPolynomial B R) q) +
        cotangentComplexBasis.{u, v} R B 1
          (MvPolynomial.rename (R := R) (MvPolynomial.aeval (_root_.id : B → B)) q) := by
  let q' : polynomialResolutionIndex.{u, v} R B 2 := q
  let Xq : MvPolynomial (polynomialResolutionIndex.{u, v} R B 2) R := MvPolynomial.X q'
  refine (congrArg ((cotangentComplex.{u, v} R B).d 2 1)
    (cotangentComplexBasis_apply.{u, v} R B 2 q')).trans
    ((cotangentComplex_d_succ_gen.{u, v} R B 1 Xq).trans ?_)
  rw [Fin.sum_univ_three]
  have f0 : (((_root_.CommAlgCat.polynomialSimplicialResolution.{u, v} R).obj
      (_root_.CommAlgCat.of R B)).δ (0 : Fin 3)) Xq = q := by
    have h := _root_.CommAlgCat.polynomialSimplicialResolution_δ.{u, v} R
      (_root_.CommAlgCat.of R B) (0 : Fin 3)
    rw [_root_.CategoryTheory.Comonad.resolutionFace_zero_app] at h
    exact (congrArg (· Xq) ((congrArg _root_.CommAlgCat.Hom.hom h).trans
      (_root_.CommAlgCat.polynomialComonad_ε_app_hom R _))).trans
      (MvPolynomial.aeval_X _root_.id q')
  have f1 : (((_root_.CommAlgCat.polynomialSimplicialResolution.{u, v} R).obj
      (_root_.CommAlgCat.of R B)).δ (1 : Fin 3)) Xq = MvPolynomial.X (R := R)
        (MvPolynomial.aeval (_root_.id : MvPolynomial B R → MvPolynomial B R) q) := by
    have h := _root_.CommAlgCat.polynomialSimplicialResolution_δ.{u, v} R
      (_root_.CommAlgCat.of R B) (1 : Fin 3)
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [h1, _root_.CategoryTheory.Comonad.resolutionFace_succ_app,
      _root_.CategoryTheory.Comonad.resolutionFace_zero_app] at h
    exact (congrArg (· Xq) (h.trans (_root_.CommAlgCat.polynomialComonad_map_ε_app.{u, v} R
      ((_root_.CommAlgCat.polynomialComonad.{u, v} R).obj (_root_.CommAlgCat.of R B))))).trans
      (MvPolynomial.rename_X (R := R) _ q')
  have f2 : (((_root_.CommAlgCat.polynomialSimplicialResolution.{u, v} R).obj
      (_root_.CommAlgCat.of R B)).δ (2 : Fin 3)) Xq = MvPolynomial.X (R := R)
        (MvPolynomial.rename (R := R) (MvPolynomial.aeval (_root_.id : B → B)) q) := by
    have h := _root_.CommAlgCat.polynomialSimplicialResolution_δ.{u, v} R
      (_root_.CommAlgCat.of R B) (2 : Fin 3)
    have h2 : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
    rw [h2, _root_.CategoryTheory.Comonad.resolutionFace_succ_app,
      _root_.CategoryTheory.Comonad.resolutionFace_succ_app,
      _root_.CategoryTheory.Comonad.resolutionFace_zero_app] at h
    have hm := congrArg (_root_.CommAlgCat.polynomialComonad.{u, v} R).map
      (_root_.CommAlgCat.polynomialComonad_map_ε_app.{u, v} R (_root_.CommAlgCat.of R B))
    exact (congrArg (· Xq) ((congrArg _root_.CommAlgCat.Hom.hom (h.trans hm)).trans
      (_root_.CommAlgCat.polynomialComonad_map_hom.{u, v} R
        (_root_.CommAlgCat.ofHom (MvPolynomial.rename (R := R)
          (MvPolynomial.aeval (_root_.id : B → B))))))).trans
      (MvPolynomial.rename_X (R := R) _ q')
  rw [f0, f1, f2, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, sq, neg_mul_neg, one_mul, one_zsmul, ← sub_eq_add_neg]
  refine congrArg₂ (· + ·) (congrArg (cotangentComplexGen.{u, v} R B 1 q - ·) ?_) ?_
  · exact (cotangentComplexBasis_apply.{u, v} R B 1
      (MvPolynomial.aeval (_root_.id : MvPolynomial B R → MvPolynomial B R) q)).symm
  · exact (cotangentComplexBasis_apply.{u, v} R B 1
      (MvPolynomial.rename (R := R) (MvPolynomial.aeval (_root_.id : B → B)) q)).symm
end DefinitionsAndBases

section VaryingBase
universe u v
variable {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
  {B B' B'' : Type (max u v)} [CommRing B] [CommRing B'] [CommRing B'']
  [_root_.Algebra R B] [_root_.Algebra R' B'] [_root_.Algebra R'' B'']

/-- Stage ring homomorphisms `P_n(B/R) →+* P_n(B'/R')` induced by `(f : R →+* R', g : B →+* B')`. -/
@[expose] noncomputable def polynomialResolutionStageMap (f : R →+* R') (g : B →+* B') :
    ∀ n : ℕ, polynomialResolutionIndex.{u, v} R B n →+* polynomialResolutionIndex.{u, v} R' B' n
  | 0 => g
  | n + 1 => (MvPolynomial.map f).comp
      (MvPolynomial.rename (R := R) (polynomialResolutionStageMap f g n)).toRingHom

/-- Stage `0` of `polynomialResolutionStageMap f g` is the algebra ring homomorphism `g`. -/
@[simp, grind =]
lemma polynomialResolutionStageMap_zero (f : R →+* R') (g : B →+* B') :
    polynomialResolutionStageMap.{u, v} f g 0 = g := rfl

/-- Action of `polynomialResolutionStageMap f g (n + 1)` on constant polynomials `C r`. -/
@[simp, grind =]
lemma polynomialResolutionStageMap_succ_C (f : R →+* R') (g : B →+* B') (n : ℕ)
    (r : R) :
    polynomialResolutionStageMap.{u, v} f g (n + 1) (MvPolynomial.C r) = MvPolynomial.C (f r) := by
  change (MvPolynomial.map f) ((MvPolynomial.rename _) (MvPolynomial.C r)) = _
  rw [MvPolynomial.rename_C, MvPolynomial.map_C]

/-- Action of `polynomialResolutionStageMap f g (n + 1)` on indeterminates `X x`. -/
@[simp, grind =]
lemma polynomialResolutionStageMap_succ_X (f : R →+* R') (g : B →+* B') (n : ℕ)
    (x : polynomialResolutionIndex.{u, v} R B n) :
    polynomialResolutionStageMap.{u, v} f g (n + 1) (MvPolynomial.X x) =
      MvPolynomial.X (polynomialResolutionStageMap.{u, v} f g n x) := by
  change (MvPolynomial.map f) ((MvPolynomial.rename _) (MvPolynomial.X x)) = _
  rw [MvPolynomial.rename_X, MvPolynomial.map_X]

/-- Functoriality on identities for `polynomialResolutionStageMap`. -/
@[simp, grind =]
lemma polynomialResolutionStageMap_id (n : ℕ) :
    polynomialResolutionStageMap.{u, v} (RingHom.id R) (RingHom.id B) n = RingHom.id _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine MvPolynomial.ringHom_ext (polynomialResolutionStageMap_succ_C _ _ n) fun x ↦ ?_
    refine (polynomialResolutionStageMap_succ_X _ _ n x).trans ?_; rw [ih]; rfl

/-- Functoriality on compositions for `polynomialResolutionStageMap`. -/
@[simp, grind =]
lemma polynomialResolutionStageMap_comp (f : R →+* R') (g : B →+* B')
    (f' : R' →+* R'') (g' : B' →+* B'') (n : ℕ) :
    polynomialResolutionStageMap.{u, v} (f'.comp f) (g'.comp g) n =
      (polynomialResolutionStageMap.{u, v} f' g' n).comp
        (polynomialResolutionStageMap.{u, v} f g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply MvPolynomial.ringHom_ext <;> intro x
    · change polynomialResolutionStageMap.{u, v} (f'.comp f) (g'.comp g) (n + 1)
          (MvPolynomial.C x) = polynomialResolutionStageMap.{u, v} f' g' (n + 1)
          (polynomialResolutionStageMap.{u, v} f g (n + 1) (MvPolynomial.C x))
      rw [polynomialResolutionStageMap_succ_C, polynomialResolutionStageMap_succ_C,
        polynomialResolutionStageMap_succ_C]; rfl
    · change polynomialResolutionStageMap.{u, v} (f'.comp f) (g'.comp g) (n + 1)
          (MvPolynomial.X x) = polynomialResolutionStageMap.{u, v} f' g' (n + 1)
          (polynomialResolutionStageMap.{u, v} f g (n + 1) (MvPolynomial.X x))
      rw [polynomialResolutionStageMap_succ_X, polynomialResolutionStageMap_succ_X,
        polynomialResolutionStageMap_succ_X, ih]; rfl

private lemma polynomialResolutionStageMap_algebraMap (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) :
    ∀ n : ℕ, (polynomialResolutionStageMap.{u, v} f g n).comp
        (algebraMap R (polynomialResolutionIndex.{u, v} R B n)) =
      (algebraMap R' (polynomialResolutionIndex.{u, v} R' B' n)).comp f
  | 0 => h
  | n + 1 => RingHom.ext (polynomialResolutionStageMap_succ_C f g n)

private lemma polynomialResolutionStageMap_resolutionFace (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ) (i : Fin (n + 1)) :
    (polynomialResolutionStageMap.{u, v} f g n).comp
        (((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace n i).app
          (_root_.CommAlgCat.of R B)).hom.toRingHom =
      (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace n i).app
        (_root_.CommAlgCat.of R' B')).hom.toRingHom.comp
          (polynomialResolutionStageMap.{u, v} f g (n + 1)) := by
  have hzero : ∀ k : ℕ, (polynomialResolutionStageMap.{u, v} f g k).comp
      (((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace k 0).app
        (_root_.CommAlgCat.of R B)).hom.toRingHom =
      (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace k 0).app
        (_root_.CommAlgCat.of R' B')).hom.toRingHom.comp
        (polynomialResolutionStageMap.{u, v} f g (k + 1)) := fun k ↦ by
    have hR : (((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace k 0).app
        (_root_.CommAlgCat.of R B)).hom = MvPolynomial.aeval
          (_root_.id : polynomialResolutionIndex.{u, v} R B k → _) := by
      rw [_root_.CategoryTheory.Comonad.resolutionFace_zero_app]
      exact _root_.CommAlgCat.polynomialComonad_ε_app_hom R _
    have hR' : (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace k 0).app
        (_root_.CommAlgCat.of R' B')).hom = MvPolynomial.aeval
          (_root_.id : polynomialResolutionIndex.{u, v} R' B' k → _) := by
      rw [_root_.CategoryTheory.Comonad.resolutionFace_zero_app]
      exact _root_.CommAlgCat.polynomialComonad_ε_app_hom R' _
    rw [hR, hR']; apply MvPolynomial.ringHom_ext <;> intro x
    · change polynomialResolutionStageMap.{u, v} f g k
          (MvPolynomial.aeval _root_.id (MvPolynomial.C x)) =
        MvPolynomial.aeval _root_.id
          (polynomialResolutionStageMap.{u, v} f g (k + 1) (MvPolynomial.C x))
      rw [polynomialResolutionStageMap_succ_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      exact DFunLike.congr_fun (polynomialResolutionStageMap_algebraMap f g h k) x
    · change polynomialResolutionStageMap.{u, v} f g k
          (MvPolynomial.aeval _root_.id (MvPolynomial.X x)) =
        MvPolynomial.aeval _root_.id
          (polynomialResolutionStageMap.{u, v} f g (k + 1) (MvPolynomial.X x))
      rw [polynomialResolutionStageMap_succ_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
  induction n with
  | zero => have hi : i = 0 := Fin.eq_zero i; subst hi; exact hzero 0
  | succ n ih =>
    refine Fin.cases (hzero (n + 1)) (fun j ↦ ?_) i
    have hR : (((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace (n + 1) j.succ).app
        (_root_.CommAlgCat.of R B)).hom = MvPolynomial.rename
          ((((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace n j).app
            (_root_.CommAlgCat.of R B)).hom) := by
      rw [_root_.CategoryTheory.Comonad.resolutionFace_succ_app]
      exact _root_.CommAlgCat.polynomialComonad_map_hom R _
    have hR' : (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace
        (n + 1) j.succ).app (_root_.CommAlgCat.of R' B')).hom = MvPolynomial.rename
          ((((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace n j).app
            (_root_.CommAlgCat.of R' B')).hom) := by
      rw [_root_.CategoryTheory.Comonad.resolutionFace_succ_app]
      exact _root_.CommAlgCat.polynomialComonad_map_hom R' _
    rw [hR, hR']; apply MvPolynomial.ringHom_ext <;> intro x
    · change polynomialResolutionStageMap.{u, v} f g (n + 1)
          (MvPolynomial.rename _ (MvPolynomial.C x)) =
        MvPolynomial.rename _ (polynomialResolutionStageMap.{u, v} f g (n + 2) (MvPolynomial.C x))
      rw [MvPolynomial.rename_C, polynomialResolutionStageMap_succ_C,
        polynomialResolutionStageMap_succ_C, MvPolynomial.rename_C]
    · change polynomialResolutionStageMap.{u, v} f g (n + 1)
          (MvPolynomial.rename _ (MvPolynomial.X x)) =
        MvPolynomial.rename _ (polynomialResolutionStageMap.{u, v} f g (n + 2) (MvPolynomial.X x))
      rw [MvPolynomial.rename_X, polynomialResolutionStageMap_succ_X,
        polynomialResolutionStageMap_succ_X, MvPolynomial.rename_X]
      exact congrArg (MvPolynomial.X (R := R')) (DFunLike.congr_fun (ih j) x)

private lemma polynomialResolutionStageMap_overHom_apply (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) :
    ∀ (n : ℕ) (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R),
      g ((polynomialOverStage.{u, v} R B n).hom p) =
        (polynomialOverStage.{u, v} R' B' n).hom
          (polynomialResolutionStageMap.{u, v} f g (n + 1) p)
  | 0, p => by
    have h0' : (polynomialResolutionStageMap.{u, v} f g 0)
        ((((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace 0 0).app
          (_root_.CommAlgCat.of R B)).hom p) =
        (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace 0 0).app
          (_root_.CommAlgCat.of R' B')).hom (polynomialResolutionStageMap.{u, v} f g 1 p) :=
      DFunLike.congr_fun (polynomialResolutionStageMap_resolutionFace f g h 0 0) p
    have hR : (((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace 0 0).app
        (_root_.CommAlgCat.of R B)).hom = MvPolynomial.aeval (_root_.id : B → B) := by
      rw [_root_.CategoryTheory.Comonad.resolutionFace_zero_app]
      exact _root_.CommAlgCat.polynomialComonad_ε_app_hom R _
    have hR' : (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace 0 0).app
        (_root_.CommAlgCat.of R' B')).hom = MvPolynomial.aeval (_root_.id : B' → B') := by
      rw [_root_.CategoryTheory.Comonad.resolutionFace_zero_app]
      exact _root_.CommAlgCat.polynomialComonad_ε_app_hom R' _
    rw [hR, hR'] at h0'
    exact (congrArg g (polynomialOverStage_zero_hom_apply.{u, v} R B p)).trans
      (h0'.trans (polynomialOverStage_zero_hom_apply.{u, v} R' B' _).symm)
  | n + 1, p => by
    let OB := PaperLib.CommAlgCat.polynomialSliceResolution.{u, v} R (_root_.CommAlgCat.of R B)
    let OB' := PaperLib.CommAlgCat.polynomialSliceResolution.{u, v} R' (_root_.CommAlgCat.of R' B')
    let mp : MvPolynomial (polynomialResolutionIndex.{u, v} R' B' (n + 1)) R' :=
      polynomialResolutionStageMap.{u, v} f g (n + 2) p
    have hwB := congrArg (fun φ : (OB.obj (op ⦋n + 1⦌)).left ⟶ _root_.CommAlgCat.of R B ↦ φ p)
      (Over.w (OB.δ (0 : Fin (n + 2)))).symm
    have hwB' := congrArg
      (fun φ : (OB'.obj (op ⦋n + 1⦌)).left ⟶ _root_.CommAlgCat.of R' B' ↦ φ mp)
      (Over.w (OB'.δ (0 : Fin (n + 2)))).symm
    have hdB := congrArg (· p)
      (PaperLib.CategoryTheory.Comonad.overSimplicialResolution_δ_left
        (_root_.CommAlgCat.polynomialComonad.{u, v} R) (_root_.CommAlgCat.of R B) (0 : Fin (n + 2)))
    have hdB' := congrArg (· mp)
      (PaperLib.CategoryTheory.Comonad.overSimplicialResolution_δ_left
        (_root_.CommAlgCat.polynomialComonad.{u, v} R') (_root_.CommAlgCat.of R' B')
        (0 : Fin (n + 2)))
    have hface : polynomialResolutionStageMap.{u, v} f g (n + 1)
        ((((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace (n + 1) 0).app
          (_root_.CommAlgCat.of R B)) p) =
        (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace (n + 1) 0).app
          (_root_.CommAlgCat.of R' B')) mp :=
      DFunLike.congr_fun (polynomialResolutionStageMap_resolutionFace f g h (n + 1) 0) p
    exact (congrArg g (hwB.trans (congrArg (polynomialOverStage.{u, v} R B n).hom hdB))).trans
      ((polynomialResolutionStageMap_overHom_apply f g h n _).trans
        ((congrArg (polynomialOverStage.{u, v} R' B' n).hom hface).trans
          (hwB'.trans (congrArg (polynomialOverStage.{u, v} R' B' n).hom hdB')).symm))

private noncomputable def cotangentComplexSemilinearStageAux (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ) :
    _root_.ModuleCat.of (polynomialOverStage.{u, v} R B n).left
      Ω[(polynomialOverStage.{u, v} R B n).left⁄R] ⟶
      (_root_.ModuleCat.restrictScalars (polynomialOverStage.{u, v} R B n).hom.hom.toRingHom).obj
        ((_root_.ModuleCat.restrictScalars g).obj ((cotangentComplex.{u, v} R' B').X n)) :=
  let Pn := MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R
  let Pn' := MvPolynomial (polynomialResolutionIndex.{u, v} R' B' n) R'
  let P := polynomialOverStage.{u, v} R B n
  let ψ : Pn →+* Pn' := polynomialResolutionStageMap.{u, v} f g (n + 1)
  let _ : _root_.Algebra R R' := f.toAlgebra
  let _ : _root_.Algebra Pn Pn' := ψ.toAlgebra
  let _ : _root_.Algebra R Pn' := (ψ.comp (algebraMap R Pn)).toAlgebra
  have _ : IsScalarTower R Pn Pn' := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R R' Pn' :=
    IsScalarTower.of_algebraMap_eq' (polynomialResolutionStageMap_algebraMap f g h (n + 1))
  let kmap : Ω[Pn⁄R] →ₗ[Pn] Ω[Pn'⁄R'] := KaehlerDifferential.map R R' Pn Pn'
  _root_.ModuleCat.semilinearMapAddEquiv P.hom.hom.toRingHom
    (_root_.ModuleCat.of P.left Ω[P.left⁄R])
    ((_root_.ModuleCat.restrictScalars g).obj ((cotangentComplex.{u, v} R' B').X n))
    { toFun := fun (ω : Ω[Pn⁄R]) ↦ cotangentComplexTmul.{u, v} R' B' n 1 (kmap ω)
      map_add' := fun (x : Ω[Pn⁄R]) (y : Ω[Pn⁄R]) ↦ by
        change cotangentComplexTmul.{u, v} R' B' n 1 (kmap (x + y)) =
          cotangentComplexTmul.{u, v} R' B' n 1 (kmap x) +
          cotangentComplexTmul.{u, v} R' B' n 1 (kmap y)
        rw [map_add, cotangentComplexTmul_add]
      map_smul' := fun (p : Pn) (ω : Ω[Pn⁄R]) ↦ by
        change cotangentComplexTmul.{u, v} R' B' n 1 (kmap (p • ω)) =
          (g (P.hom p) • cotangentComplexTmul.{u, v} R' B' n 1 (kmap ω) :
            (cotangentComplex.{u, v} R' B').X n)
        have hkm : kmap (p • ω) = ψ p • kmap ω :=
          (LinearMap.map_smul kmap p ω).trans
            (IsScalarTower.algebraMap_smul Pn' p (kmap ω)).symm
        rw [hkm, cotangentComplexTmul_smul, smul_cotangentComplexTmul, mul_one, mul_one]
        exact congrArg (fun b' ↦ cotangentComplexTmul.{u, v} R' B' n b' (kmap ω))
          (polynomialResolutionStageMap_overHom_apply f g h n p).symm }

private noncomputable def cotangentComplexSemilinearStage (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ) :
    (cotangentComplex.{u, v} R B).X n ⟶
      (_root_.ModuleCat.restrictScalars g).obj ((cotangentComplex.{u, v} R' B').X n) :=
  ((_root_.ModuleCat.extendRestrictScalarsAdj
    (polynomialOverStage.{u, v} R B n).hom.hom.toRingHom).homEquiv _ _).symm
    (cotangentComplexSemilinearStageAux f g h n)

private lemma cotangentComplexSemilinearStage_gen (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ)
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexSemilinearStage f g h n (cotangentComplexGen.{u, v} R B n p) =
      cotangentComplexGen.{u, v} R' B' n (polynomialResolutionStageMap.{u, v} f g (n + 1) p) := by
  let Pn := MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R
  let Pn' := MvPolynomial (polynomialResolutionIndex.{u, v} R' B' n) R'
  let P := polynomialOverStage.{u, v} R B n
  let ψ : Pn →+* Pn' := polynomialResolutionStageMap.{u, v} f g (n + 1)
  let _ : _root_.Algebra R R' := f.toAlgebra
  let _ : _root_.Algebra Pn Pn' := ψ.toAlgebra
  let _ : _root_.Algebra R Pn' := (ψ.comp (algebraMap R Pn)).toAlgebra
  have _ : IsScalarTower R Pn Pn' := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R R' Pn' :=
    IsScalarTower.of_algebraMap_eq' (polynomialResolutionStageMap_algebraMap f g h (n + 1))
  have h1 := congrArg (fun ξ : _root_.ModuleCat.of P.left Ω[P.left⁄R] ⟶
      (_root_.ModuleCat.restrictScalars P.hom.hom.toRingHom).obj
        ((_root_.ModuleCat.restrictScalars g).obj ((cotangentComplex.{u, v} R' B').X n)) ↦
      (ξ (KaehlerDifferential.D R Pn p) : (cotangentComplex.{u, v} R' B').X n))
    (((_root_.ModuleCat.extendRestrictScalarsAdj P.hom.hom.toRingHom).homEquiv _ _).apply_symm_apply
      (cotangentComplexSemilinearStageAux f g h n))
  exact h1.trans (congrArg (cotangentComplexTmul.{u, v} R' B' n 1)
    (KaehlerDifferential.map_D R R' Pn Pn' p))

/-- Degree-`n` `B'`-linear base-change map `B' ⊗_B L_n(B/R) ⟶ L_n(B'/R')` induced by a commutative
ring square `(f : R →+* R', g : B →+* B')`. -/
noncomputable def cotangentComplexBaseChangeHom (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ) :
    ((_root_.ModuleCat.extendScalars g).obj ((cotangentComplex.{u, v} R B).X n)) ⟶
      (cotangentComplex.{u, v} R' B').X n :=
  ((_root_.ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm
    (cotangentComplexSemilinearStage f g h n)

/-- Evaluation of `cotangentComplexBaseChangeHom` on `b' ⊗ (1_B ⊗ d(p))`. -/
@[simp, grind =]
lemma cotangentComplexBaseChangeHom_tmul_gen (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ) (b' : B')
    (p : MvPolynomial (polynomialResolutionIndex.{u, v} R B n) R) :
    cotangentComplexBaseChangeHom f g h n (b' ⊗ₜ[B, g] cotangentComplexGen.{u, v} R B n p) =
      b' • cotangentComplexGen.{u, v} R' B' n
        (polynomialResolutionStageMap.{u, v} f g (n + 1) p) := by
  let tmulb' : (_root_.ModuleCat.extendScalars g).obj ((cotangentComplex.{u, v} R B).X n) :=
    b' ⊗ₜ[B, g] cotangentComplexGen.{u, v} R B n p
  let tmul1 : (_root_.ModuleCat.extendScalars g).obj ((cotangentComplex.{u, v} R B).X n) :=
    (1 : B') ⊗ₜ[B, g] cotangentComplexGen.{u, v} R B n p
  have hsmul : b' • tmul1 = tmulb' := by
    refine (_root_.ModuleCat.ExtendScalars.smul_tmul g b' 1
      (cotangentComplexGen.{u, v} R B n p)).trans ?_
    change (b' * 1) ⊗ₜ[B, g] _ = b' ⊗ₜ[B, g] _; rw [mul_one]
  change cotangentComplexBaseChangeHom f g h n tmulb' = _; rw [← hsmul, map_smul]; congr 1
  exact (congrArg (fun ξ : (cotangentComplex.{u, v} R B).X n ⟶
      (_root_.ModuleCat.restrictScalars g).obj ((cotangentComplex.{u, v} R' B').X n) ↦
      ξ (cotangentComplexGen.{u, v} R B n p))
    (((_root_.ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).apply_symm_apply
      (cotangentComplexSemilinearStage f g h n))).trans
    (cotangentComplexSemilinearStage_gen f g h n p)

/-- Evaluation of `cotangentComplexBaseChangeHom` on `b' ⊗ e_y` for a basis element `e_y`. -/
@[grind =]
lemma cotangentComplexBaseChangeHom_tmul_basis (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ) (b' : B')
    (y : polynomialResolutionIndex.{u, v} R B n) :
    cotangentComplexBaseChangeHom f g h n (b' ⊗ₜ[B, g] cotangentComplexBasis.{u, v} R B n y) =
      b' • cotangentComplexBasis.{u, v} R' B' n (polynomialResolutionStageMap.{u, v} f g n y) := by
  rw [cotangentComplexBasis_apply.{u, v} R B n y, cotangentComplexBaseChangeHom_tmul_gen,
    polynomialResolutionStageMap_succ_X, cotangentComplexBasis_apply.{u, v} R' B' n]

private lemma cotangentComplexSemilinearStage_basis (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ)
    (y : polynomialResolutionIndex.{u, v} R B n) :
    cotangentComplexSemilinearStage f g h n (cotangentComplexBasis.{u, v} R B n y) =
      cotangentComplexBasis.{u, v} R' B' n (polynomialResolutionStageMap.{u, v} f g n y) := by
  rw [cotangentComplexBasis_apply.{u, v} R B n y, cotangentComplexSemilinearStage_gen,
    polynomialResolutionStageMap_succ_X, cotangentComplexBasis_apply.{u, v} R' B' n]

private lemma cotangentComplexBaseChangeHom_comm_succ (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (j : ℕ) :
    cotangentComplexBaseChangeHom f g h (j + 1) ≫
        (cotangentComplex.{u, v} R' B').d (j + 1) j =
      (_root_.ModuleCat.extendScalars g).map ((cotangentComplex.{u, v} R B).d (j + 1) j) ≫
        cotangentComplexBaseChangeHom f g h j := by
  refine PaperLib.ModuleCat.extendScalars_comm_of_semilinear g
    ((cotangentComplex.{u, v} R B).d (j + 1) j)
    ((cotangentComplex.{u, v} R' B').d (j + 1) j)
    (cotangentComplexSemilinearStage f g h (j + 1))
    (cotangentComplexSemilinearStage f g h j) ?_
  have hlin : (cotangentComplexSemilinearStage f g h j).hom.comp
        ((cotangentComplex.{u, v} R B).d (j + 1) j).hom =
      (((_root_.ModuleCat.restrictScalars g).map
        ((cotangentComplex.{u, v} R' B').d (j + 1) j)).hom).comp
        (cotangentComplexSemilinearStage f g h (j + 1)).hom := by
    refine (cotangentComplexBasis.{u, v} R B (j + 1)).ext fun y ↦ ?_
    simp only [LinearMap.comp_apply]
    change (cotangentComplexSemilinearStage f g h j).hom
        (((cotangentComplex.{u, v} R B).d (j + 1) j) (cotangentComplexBasis.{u, v} R B (j + 1) y)) =
      ((cotangentComplex.{u, v} R' B').d (j + 1) j)
        ((cotangentComplexSemilinearStage f g h (j + 1)).hom
          (cotangentComplexBasis.{u, v} R B (j + 1) y))
    rw [cotangentComplexSemilinearStage_basis, cotangentComplexBasis_apply.{u, v} R B (j + 1) y,
      cotangentComplexBasis_apply.{u, v} R' B' (j + 1),
      cotangentComplex_d_succ_gen, cotangentComplex_d_succ_gen, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_zsmul]; congr 1
    refine (cotangentComplexSemilinearStage_gen f g h j _).trans ?_; congr 1
    have hδB :
        ((((_root_.CommAlgCat.polynomialSimplicialResolution.{u, v} R).obj
          (_root_.CommAlgCat.of R B)).δ k) (MvPolynomial.X y) :
          MvPolynomial (polynomialResolutionIndex.{u, v} R B j) R) =
        (((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace (j + 1) k).app
          (_root_.CommAlgCat.of R B)).hom.toRingHom (MvPolynomial.X y) :=
      congrArg (fun φ ↦ (φ.hom.toRingHom (MvPolynomial.X y)))
        (_root_.CommAlgCat.polynomialSimplicialResolution_δ.{u, v} R (_root_.CommAlgCat.of R B) k)
    let y' : polynomialResolutionIndex.{u, v} R' B' (j + 1) :=
      polynomialResolutionStageMap.{u, v} f g (j + 1) y
    have hδB' :
        ((((_root_.CommAlgCat.polynomialSimplicialResolution.{u, v} R').obj
          (_root_.CommAlgCat.of R' B')).δ k) (MvPolynomial.X y') :
          MvPolynomial (polynomialResolutionIndex.{u, v} R' B' j) R') =
        (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace (j + 1) k).app
          (_root_.CommAlgCat.of R' B')).hom.toRingHom (MvPolynomial.X y') :=
      congrArg (fun φ ↦ (φ.hom.toRingHom (MvPolynomial.X y')))
        (_root_.CommAlgCat.polynomialSimplicialResolution_δ.{u, v} R'
          (_root_.CommAlgCat.of R' B') k)
    have hface :
        polynomialResolutionStageMap.{u, v} f g (j + 1)
          ((((_root_.CommAlgCat.polynomialComonad.{u, v} R).resolutionFace (j + 1) k).app
            (_root_.CommAlgCat.of R B)).hom.toRingHom (MvPolynomial.X y)) =
        (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace (j + 1) k).app
          (_root_.CommAlgCat.of R' B')).hom.toRingHom
            (polynomialResolutionStageMap.{u, v} f g (j + 2) (MvPolynomial.X y)) :=
      DFunLike.congr_fun
        (polynomialResolutionStageMap_resolutionFace.{u, v} f g h (j + 1) k) (MvPolynomial.X y)
    have hX :
        polynomialResolutionStageMap.{u, v} f g (j + 2) (MvPolynomial.X y) =
          (MvPolynomial.X y' :
            MvPolynomial (polynomialResolutionIndex.{u, v} R' B' (j + 1)) R') :=
      polynomialResolutionStageMap_succ_X f g (j + 1) y
    exact (congrArg (polynomialResolutionStageMap.{u, v} f g (j + 1)) hδB).trans
      (hface.trans ((congrArg (((_root_.CommAlgCat.polynomialComonad.{u, v} R').resolutionFace
        (j + 1) k).app (_root_.CommAlgCat.of R' B')).hom.toRingHom hX).trans hδB'.symm))
  intro x
  exact LinearMap.congr_fun hlin x

/-- Canonical varying-base chain map `B' ⊗_B L_{B/R} ⟶ L_{B'/R'}` in `ChainComplex (ModuleCat B') ℕ`
induced by a commutative square of ring homomorphisms `(f : R →+* R', g : B →+* B')`. -/
noncomputable def cotangentComplexBaseChange (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) :
    (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (cotangentComplex.{u, v} R B)) ⟶ cotangentComplex.{u, v} R' B' where
  f n := cotangentComplexBaseChangeHom f g h n
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    cases hij'
    exact cotangentComplexBaseChangeHom_comm_succ f g h j

/-- Degree-`n` component of the base-change chain map `cotangentComplexBaseChange f g h`. -/
@[simp, grind =]
lemma cotangentComplexBaseChange_f (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ) :
    (cotangentComplexBaseChange.{u, v} f g h).f n =
      cotangentComplexBaseChangeHom.{u, v} f g h n := by
  rfl

/-- Action of `(cotangentComplexBaseChange f g h).f n` on `b' ⊗ e_y`. -/
@[grind =]
lemma cotangentComplexBaseChange_f_tmul_basis (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (n : ℕ) (b' : B')
    (y : polynomialResolutionIndex.{u, v} R B n) :
    ((cotangentComplexBaseChange.{u, v} f g h).f n)
        (b' ⊗ₜ[B, g] cotangentComplexBasis.{u, v} R B n y) =
      b' • cotangentComplexBasis.{u, v} R' B' n (polynomialResolutionStageMap.{u, v} f g n y) := by
  rw [cotangentComplexBaseChange_f]
  exact cotangentComplexBaseChangeHom_tmul_basis f g h n b' y

variable (R B) in
/-- Identity law for `cotangentComplexBaseChange`: on `(id_R, id_B)`, the base-change chain map
coincides with the canonical isomorphism `B ⊗_B L_{B/R} ≅ L_{B/R}`. -/
theorem cotangentComplexBaseChange_id :
    cotangentComplexBaseChange.{u, v} (RingHom.id R) (RingHom.id B) rfl =
      ((NatIso.mapHomologicalComplex (_root_.ModuleCat.extendScalarsId B)
        (ComplexShape.down ℕ)).app (cotangentComplex.{u, v} R B)).hom := by
  apply HomologicalComplex.Hom.ext; ext n : 1
  rw [cotangentComplexBaseChange_f]
  apply _root_.ModuleCat.ExtendScalars.hom_ext; intro m
  have hrhs := _root_.ModuleCat.extendScalarsId_hom_app_one_tmul (R := B)
    ((cotangentComplex.{u, v} R B).X n) m
  have hlin : cotangentComplexBaseChangeHom.{u, v} (RingHom.id R) (RingHom.id B) rfl n
      ((1 : B) ⊗ₜ[B, RingHom.id B] m) =
      (cotangentComplexSemilinearStage.{u, v} (RingHom.id R) (RingHom.id B) rfl n).hom m :=
    congrArg (fun ξ : (cotangentComplex.{u, v} R B).X n ⟶
        (_root_.ModuleCat.restrictScalars (RingHom.id B)).obj ((cotangentComplex.{u, v} R B).X n) ↦
        ξ m)
      (((_root_.ModuleCat.extendRestrictScalarsAdj (RingHom.id B)).homEquiv _ _).apply_symm_apply _)
  have hidMap :
      (cotangentComplexSemilinearStage.{u, v} (RingHom.id R) (RingHom.id B) rfl n).hom =
      ((_root_.ModuleCat.restrictScalarsId B).inv.app ((cotangentComplex.{u, v} R B).X n)).hom :=
    (cotangentComplexBasis.{u, v} R B n).ext fun y ↦
      (cotangentComplexSemilinearStage_basis (RingHom.id R) (RingHom.id B) rfl n y).trans
        (congrArg (cotangentComplexBasis.{u, v} R B n)
          (DFunLike.congr_fun (polynomialResolutionStageMap_id n) y))
  exact hlin.trans ((LinearMap.congr_fun hidMap m).trans hrhs.symm)

/-- Composition law for `cotangentComplexBaseChange` along composable ring squares. -/
theorem cotangentComplexBaseChange_comp (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f) (f' : R' →+* R'') (g' : B' →+* B'')
    (h' : g'.comp (algebraMap R' B') = (algebraMap R'' B'').comp f') :
    cotangentComplexBaseChange.{u, v} (f'.comp f) (g'.comp g)
        (by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, h', RingHom.comp_assoc]) =
      ((NatIso.mapHomologicalComplex (_root_.ModuleCat.extendScalarsComp g g')
        (ComplexShape.down ℕ)).app (cotangentComplex.{u, v} R B)).hom ≫
      ((_root_.ModuleCat.extendScalars g').mapHomologicalComplex (ComplexShape.down ℕ)).map
        (cotangentComplexBaseChange.{u, v} f g h) ≫
      cotangentComplexBaseChange.{u, v} f' g' h' := by
  let h'' : (g'.comp g).comp (algebraMap R B) = (algebraMap R'' B'').comp (f'.comp f) := by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, h', RingHom.comp_assoc]
  apply HomologicalComplex.Hom.ext; ext n : 1
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    cotangentComplexBaseChange_f]
  let lhs := cotangentComplexBaseChangeHom.{u, v} (f'.comp f) (g'.comp g) h'' n
  let rhs := (_root_.ModuleCat.extendScalarsComp g g').hom.app
      ((cotangentComplex.{u, v} R B).X n) ≫
    (_root_.ModuleCat.extendScalars g').map (cotangentComplexBaseChangeHom.{u, v} f g h n) ≫
    cotangentComplexBaseChangeHom.{u, v} f' g' h' n
  change lhs = rhs; apply _root_.ModuleCat.ExtendScalars.hom_ext; intro m
  let lhs' := (_root_.ModuleCat.extendRestrictScalarsAdj (g'.comp g)).homEquiv _ _ lhs
  let rhs' := (_root_.ModuleCat.extendRestrictScalarsAdj (g'.comp g)).homEquiv _ _ rhs
  have hmap : lhs'.hom = rhs'.hom := (cotangentComplexBasis.{u, v} R B n).ext fun y ↦ by
    have hl : lhs ((1 : B'') ⊗ₜ[B, g'.comp g] cotangentComplexBasis.{u, v} R B n y) =
        cotangentComplexBasis.{u, v} R'' B'' n
          (polynomialResolutionStageMap.{u, v} f' g' n
            (polynomialResolutionStageMap.{u, v} f g n y)) := by
      change cotangentComplexBaseChangeHom.{u, v} (f'.comp f) (g'.comp g) h'' n
          ((1 : B'') ⊗ₜ[B, g'.comp g] cotangentComplexBasis.{u, v} R B n y) = _
      rw [cotangentComplexBaseChangeHom_tmul_basis, polynomialResolutionStageMap_comp,
        RingHom.comp_apply, one_smul]
    have hc := _root_.ModuleCat.extendScalarsComp_hom_app_one_tmul g g'
      ((cotangentComplex.{u, v} R B).X n) (cotangentComplexBasis.{u, v} R B n y)
    have hm := _root_.ModuleCat.ExtendScalars.map_tmul g'
      (cotangentComplexBaseChangeHom.{u, v} f g h n) 1
      ((1 : B') ⊗ₜ[B, g] cotangentComplexBasis.{u, v} R B n y)
    have hb1 : cotangentComplexBaseChangeHom.{u, v} f g h n
        ((1 : B') ⊗ₜ[B, g] cotangentComplexBasis.{u, v} R B n y) =
        cotangentComplexBasis.{u, v} R' B' n (polynomialResolutionStageMap.{u, v} f g n y) := by
      rw [cotangentComplexBaseChangeHom_tmul_basis, one_smul]
    have hb2 : cotangentComplexBaseChangeHom.{u, v} f' g' h' n
        ((1 : B'') ⊗ₜ[B', g'] cotangentComplexBasis.{u, v} R' B' n
          (polynomialResolutionStageMap.{u, v} f g n y)) =
        cotangentComplexBasis.{u, v} R'' B'' n
          (polynomialResolutionStageMap.{u, v} f' g' n
            (polynomialResolutionStageMap.{u, v} f g n y)) := by
      rw [cotangentComplexBaseChangeHom_tmul_basis, one_smul]
    exact hl.trans ((congrArg ((_root_.ModuleCat.extendScalars g').map
        (cotangentComplexBaseChangeHom.{u, v} f g h n) ≫
        cotangentComplexBaseChangeHom.{u, v} f' g' h' n) hc).trans
      ((congrArg (cotangentComplexBaseChangeHom.{u, v} f' g' h' n)
        (hm.trans (congrArg ((1 : B'') ⊗ₜ[B', g'] ·) hb1))).trans hb2)).symm
  exact LinearMap.congr_fun hmap m

/-- Specialization of `cotangentComplexBaseChange` to an `R`-algebra morphism `φ : B →ₐ[R] C`. -/
@[expose] noncomputable def cotangentComplexAlgMap {C : Type (max u v)} [CommRing C]
    [_root_.Algebra R C] (φ : B →ₐ[R] C) :
    (((_root_.ModuleCat.extendScalars φ.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (cotangentComplex.{u, v} R B)) ⟶ cotangentComplex.{u, v} R C :=
  cotangentComplexBaseChange.{u, v} (RingHom.id R) φ.toRingHom (RingHom.ext φ.commutes)

/-- Degree-`n` component of the `R`-algebra base-change chain map `cotangentComplexAlgMap φ`. -/
@[simp, grind =]
lemma cotangentComplexAlgMap_f {C : Type (max u v)} [CommRing C]
    [_root_.Algebra R C] (φ : B →ₐ[R] C) (n : ℕ) :
    (cotangentComplexAlgMap.{u, v} φ).f n =
      cotangentComplexBaseChangeHom.{u, v} (RingHom.id R) φ.toRingHom
        (RingHom.ext φ.commutes) n :=
  cotangentComplexBaseChange_f _ _ _ n

/-- Action of `(cotangentComplexAlgMap φ).f n` on `c ⊗ e_y`. -/
@[grind =]
lemma cotangentComplexAlgMap_f_tmul_basis {C : Type (max u v)} [CommRing C]
    [_root_.Algebra R C] (φ : B →ₐ[R] C) (n : ℕ) (c : C) (y : polynomialResolutionIndex.{u,
      v} R B n) :
    ((cotangentComplexAlgMap.{u, v} φ).f n)
        (c ⊗ₜ[B, φ.toRingHom] cotangentComplexBasis.{u, v} R B n y) =
      c • cotangentComplexBasis.{u, v} R C n
        (polynomialResolutionStageMap.{u, v} (RingHom.id R) φ.toRingHom n y) := by
  rw [cotangentComplexAlgMap_f]
  exact cotangentComplexBaseChangeHom_tmul_basis _ _ _ n c y
end VaryingBase

end PaperLib.Algebra
