module

public import PaperLib.Algebra.Lie.KupershmidtOperator.SemidirectProduct
public import PaperLib.Algebra.Lie.KupershmidtOperator.TensorCYBE
public import PaperLib.Algebra.Lie.Bialgebra

/-!
# Lie Bialgebras, Coboundary $r$-Matrices, the Sharp Map, and Finite-Dimensional Duality

This module extends the canonical `LieBialgebra` class (`PaperLib.Algebra.Lie.Bialgebra`) with
additional foundational theory over commutative rings and fields:

1. **Lie bialgebra constructions, morphisms, and equivalences**:
   - Adjoint tensor expansion `PaperLib.LieBialgebra.lie_tensor_eq_rTensor_add_lTensor` and
     `PaperLib.LieBialgebra.cobracket_lie_eq_rTensor_lTensor`, canonical constructors
     `PaperLib.LieBialgebra.ofIsLieAbelian`, `PaperLib.LieBialgebra.ofZero`, and
     `PaperLib.LieBialgebra.ofLieEquiv`, and bundled morphisms `PaperLib.LieBialgHom` and
     equivalences `PaperLib.LieBialgEquiv`.
2. **Drinfeld–Majid coboundary and quasitriangular Lie bialgebras**:
   - `PaperLib.LieAlgebra.IsCoboundaryLieCoalgebra`, `PaperLib.LieAlgebra.coboundaryLieCoalgebra`,
     `PaperLib.LieAlgebra.coboundaryLieBialgebra`,
     `PaperLib.LieAlgebra.quasitriangularLieCoalgebra`, and
     `PaperLib.LieAlgebra.quasitriangularLieBialgebra`.
   - Characteristic-free co-Jacobi identity
     `PaperLib.LieAlgebra.cyclicSumRight_lTensor_rMatrixCobracket` and equivalence
     `PaperLib.LieAlgebra.isCoboundaryLieCoalgebra_iff_modifiedCYBE` over any commutative ring `R`.
3. **Sharp map and Kupershmidt $\mathcal{O}$-operator characterization of CYBE**:
   - `PaperLib.LieAlgebra.rMatrixSharp`: the musical contraction `α ↦ (α ⊗ id)(r)` from
     `Module.Dual R L` to `L`, its intertwining criterion
     `PaperLib.LieAlgebra.forall_rMatrixSharp_intertwine_iff_map_sub_eq_zero`, the curvature
     identity `PaperLib.LieAlgebra.tripleDualEval_cybeTensor_eq_oOperatorCurvature_rMatrixSharp`,
     and the dimension-free field equivalence
     `PaperLib.LieAlgebra.satisfiesCYBE_iff_isKupershmidtOOperator_rMatrixSharp`.
4. **Finite-dimensional dual Lie coalgebra and dual Lie bialgebra**:
   - `PaperLib.LieAlgebra.dualCobracket`, `PaperLib.LieAlgebra.dualLieCoalgebra`,
     `PaperLib.LieAlgebra.dualLieCoalgebra_isAlternating`, and
     `PaperLib.LieAlgebra.dualLieBialgebra` on `Module.Dual K L` for finite-dimensional Lie
     (bi)algebras over any field `K`.
5. **Domain-authentic `[Nontrivial R]` positive and negative witnesses**:
   - Nontrivial quasitriangular Lie bialgebra on `TauCeti.LieAlgebra.AffineLine R` and a genuine
     non-abelian Lie coalgebra witness refuting the `1`-cocycle compatibility law.

## Main declarations

* `PaperLib.LieBialgebra.lie_tensor_eq_rTensor_add_lTensor`,
  `PaperLib.LieBialgebra.cobracket_lie_eq_rTensor_lTensor`,
  `PaperLib.LieBialgebra.ofIsLieAbelian`, `PaperLib.LieBialgebra.ofZero`,
  `PaperLib.LieBialgebra.ofLieEquiv`, `PaperLib.LieBialgHom`, `PaperLib.LieBialgEquiv`.
* `PaperLib.LieAlgebra.IsCoboundaryLieCoalgebra`, `PaperLib.LieAlgebra.coboundaryLieCoalgebra`,
  `PaperLib.LieAlgebra.coboundaryLieBialgebra`, `PaperLib.LieAlgebra.comm_rMatrixCobracket_add`,
  `PaperLib.LieAlgebra.coskew_rMatrixCobracket_iff`,
  `PaperLib.LieAlgebra.cyclicSumRight_lTensor_rMatrixCobracket`,
  `PaperLib.LieAlgebra.isCoboundaryLieCoalgebra_iff_modifiedCYBE`,
  `PaperLib.LieAlgebra.isCoboundaryLieCoalgebra_of_skewSymm_satisfiesCYBE`,
  `PaperLib.LieAlgebra.quasitriangularLieBialgebra`.
* `PaperLib.LieAlgebra.rMatrixSharp`, `PaperLib.LieAlgebra.apply_rMatrixSharp`,
  `PaperLib.LieAlgebra.IsSkewSymmRMatrix.apply_rMatrixSharp_swap`,
  `PaperLib.LieAlgebra.forall_rMatrixSharp_intertwine_iff_map_sub_eq_zero`,
  `PaperLib.LieAlgebra.tripleDualEval_cybeTensor_eq_oOperatorCurvature_rMatrixSharp`,
  `PaperLib.LieAlgebra.satisfiesCYBE_iff_isKupershmidtOOperator_rMatrixSharp`.
* `PaperLib.LieAlgebra.dualCobracket`, `PaperLib.LieAlgebra.pairDualEval_eval_dualCobracket`,
  `PaperLib.LieAlgebra.dualLieCoalgebra`, `PaperLib.LieAlgebra.dualLieCoalgebra_isAlternating`,
  `PaperLib.LieAlgebra.dualLieBialgebra`.
* `PaperLib.LieBialgebra.affineLineLieBialgebra`,
  `PaperLib.LieBialgebra.exists_nontrivial_quasitriangular_affineLine`,
  `PaperLib.LieBialgebra.exists_lieCoalgebra_not_cobracket_lie`.
-/

public section

namespace PaperLib

universe u v w w₁

open scoped TensorProduct LieCoalgebra

/-! ### 1. Lie Bialgebras, Basic Constructors, Homomorphisms, and Equivalences -/

namespace LieBialgebra

section BasicLaws

/-- Pointwise `1`-cocycle evaluation `δ ⁅x, y⁆ = ⁅x, δ y⁆ - ⁅y, δ x⁆`. -/
@[simp, grind =] theorem cobracket_lie_apply (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieCoalgebra R L] [_root_.LieBialgebra R L] (x y : L) :
    LieCoalgebra.cobracket (R := R) ⁅x, y⁆ =
      ⁅x, LieCoalgebra.cobracket (R := R) y⁆ - ⁅y, LieCoalgebra.cobracket (R := R) x⁆ :=
  _root_.LieBialgebra.cobracket_lie x y

/-- The diagonal adjoint action of `x : L` on `t : L ⊗[R] L` decomposes as
`(ad x ⊗ id)(t) + (id ⊗ ad x)(t)`. -/
theorem lie_tensor_eq_rTensor_add_lTensor {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] (x : L) (t : L ⊗[R] L) :
    ⁅x, t⁆ = (LieAlgebra.ad R L x).rTensor L t + (LieAlgebra.ad R L x).lTensor L t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add t₁ t₂ ht₁ ht₂ => simp only [lie_add, map_add, ht₁, ht₂]; abel

/-- Explicit `(ad x ⊗ id + id ⊗ ad x)` tensor expansion of the Lie bialgebra `1`-cocycle law. -/
theorem cobracket_lie_eq_rTensor_lTensor (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieCoalgebra R L] [_root_.LieBialgebra R L] (x y : L) :
    LieCoalgebra.cobracket (R := R) ⁅x, y⁆ =
      (LieAlgebra.ad R L x).rTensor L (LieCoalgebra.cobracket y) +
        (LieAlgebra.ad R L x).lTensor L (LieCoalgebra.cobracket y) -
      (LieAlgebra.ad R L y).rTensor L (LieCoalgebra.cobracket x) -
        (LieAlgebra.ad R L y).lTensor L (LieCoalgebra.cobracket x) := by
  rw [cobracket_lie_apply, lie_tensor_eq_rTensor_add_lTensor, lie_tensor_eq_rTensor_add_lTensor,
    sub_add_eq_sub_sub]

/-- Any Lie algebra homomorphism `f : L →ₗ⁅R⁆ M` intertwines the diagonal adjoint action on
`2`-tensors via `TensorProduct.map f.toLinearMap f.toLinearMap`. -/
theorem map_lie_tensor {R : Type u} {L : Type v} {M : Type w} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    (f : L →ₗ⁅R⁆ M) (x : L) (t : L ⊗[R] L) :
    TensorProduct.map f.toLinearMap f.toLinearMap ⁅x, t⁆ =
      ⁅f x, TensorProduct.map f.toLinearMap f.toLinearMap t⁆ := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add t₁ t₂ ht₁ ht₂ => simp [lie_add, map_add, ht₁, ht₂]

/-- Every `LieCoalgebra` structure on an abelian Lie algebra `[IsLieAbelian L]` automatically
forms a `LieBialgebra`. -/
theorem ofIsLieAbelian (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [IsLieAbelian L] [LieCoalgebra R L] : _root_.LieBialgebra R L where
  cobracket_lie x y := by
    have had : ∀ z : L, LieAlgebra.ad R L z = 0 := fun z ↦
      LinearMap.ext fun w ↦ trivial_lie_zero L L z w
    rw [trivial_lie_zero L L x y, map_zero, lie_tensor_eq_rTensor_add_lTensor,
      lie_tensor_eq_rTensor_add_lTensor, had x, had y]; simp

/-- Transport a `LieBialgebra R L` structure across a Lie algebra isomorphism `e : L ≃ₗ⁅R⁆ M`. -/
theorem ofLieEquiv (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] [LieCoalgebra R L] [_root_.LieBialgebra R L] (e : L ≃ₗ⁅R⁆ M) :
    @_root_.LieBialgebra R M _ _ _ (LieCoalgebra.ofLinearEquiv e.toLinearEquiv) := by
  let _ : LieCoalgebra R M := LieCoalgebra.ofLinearEquiv e.toLinearEquiv
  refine ⟨fun u v ↦ ?_⟩
  change TensorProduct.map e.toLinearMap e.toLinearMap (LieCoalgebra.cobracket (e.symm ⁅u, v⁆)) =
    ⁅u, TensorProduct.map e.toLinearMap e.toLinearMap (LieCoalgebra.cobracket (e.symm v))⁆ -
      ⁅v, TensorProduct.map e.toLinearMap e.toLinearMap (LieCoalgebra.cobracket (e.symm u))⁆
  rw [e.symm.map_lie, cobracket_lie_apply, map_sub,
    map_lie_tensor (e : L →ₗ⁅R⁆ M), map_lie_tensor (e : L →ₗ⁅R⁆ M)]; simp

/-- Formula for the cobracket of `LieCoalgebra.ofLinearEquiv e.toLinearEquiv`. -/
theorem cobracket_ofLieEquiv (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] [LieCoalgebra R L] (e : L ≃ₗ⁅R⁆ M) (y : M) :
    (LieCoalgebra.ofLinearEquiv e.toLinearEquiv).cobracket y =
      TensorProduct.map e.toLinearMap e.toLinearMap (LieCoalgebra.cobracket (e.symm y)) := by rfl

end BasicLaws

/-- Trivial `LieBialgebra` structure with zero cobracket on any Lie algebra `L` over `R`. -/
theorem ofZero (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    @_root_.LieBialgebra R L _ _ _ (LieCoalgebra.ofZero R L) :=
  @_root_.LieBialgebra.ofZero_lieBialgebra R L _ _ _

/-- The cobracket of `LieCoalgebra.ofZero R L` is zero. -/
theorem cobracket_ofZero {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] : (LieCoalgebra.ofZero R L).cobracket = 0 := by rfl

end LieBialgebra

/-- Bundled homomorphism of `R`-Lie bialgebras: an `R`-linear map `L → M` preserving both the
Lie bracket and the Lie cobracket. -/
structure LieBialgHom (R : Type u) (L : Type v) (M : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    [LieCoalgebraStruct R L] [LieCoalgebraStruct R M]
    extends L →ₗ⁅R⁆ M, L →ₗ⁅R⁆ᶜ M

/-- The underlying Lie algebra homomorphism of a `LieBialgHom`. -/
add_decl_doc LieBialgHom.toLieHom
/-- The underlying Lie coalgebra homomorphism of a `LieBialgHom`. -/
add_decl_doc LieBialgHom.toLieCoalgHom

namespace LieBialgHom

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M] [LieRing N] [LieAlgebra R N]
  [LieCoalgebraStruct R L] [LieCoalgebraStruct R M] [LieCoalgebraStruct R N]

/-- `FunLike` instance viewing a `LieBialgHom` as a function `L → M`. -/
instance instFunLike : FunLike (LieBialgHom R L M) L M where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩; rcases g with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩; congr

/-- `LieCoalgHomClass` (and `LinearMapClass`) instance on `LieBialgHom R L M`. -/
instance instLieCoalgHomClass : LieCoalgHomClass (LieBialgHom R L M) R L M where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'
  map_cobracket f := f.map_cobracket'

attribute [coe] LieBialgHom.toLieHom LieBialgHom.toLieCoalgHom

/-- Coercion from `LieBialgHom R L M` to `L →ₗ⁅R⁆ M`. -/
instance instCoeToLieHom : CoeOut (LieBialgHom R L M) (L →ₗ⁅R⁆ M) := ⟨toLieHom⟩

/-- Coercion from `LieBialgHom R L M` to `L →ₗ⁅R⁆ᶜ M`. -/
instance instCoeToLieCoalgHom : CoeOut (LieBialgHom R L M) (L →ₗ⁅R⁆ᶜ M) := ⟨toLieCoalgHom⟩

@[simp, norm_cast] theorem coe_toLieHom (f : LieBialgHom R L M) : ⇑(f : L →ₗ⁅R⁆ M) = f := by rfl

/-- Coercing a `LieBialgHom` to `L →ₗ⁅R⁆ᶜ M` preserves the underlying function. -/
@[norm_cast] theorem coe_toLieCoalgHom (f : LieBialgHom R L M) : ⇑(f : L →ₗ⁅R⁆ᶜ M) = f := by
  rfl

/-- Coercing the underlying linear map of a `LieBialgHom` agrees with direct evaluation. -/
theorem coe_toLinearMap (f : LieBialgHom R L M) : ⇑f.toLinearMap = f := by rfl

@[simp] theorem toLieCoalgHom_toLinearMap (f : LieBialgHom R L M) :
    (f : L →ₗ⁅R⁆ᶜ M).toLinearMap = f.toLinearMap := by rfl

@[ext] theorem ext {f g : LieBialgHom R L M} (h : ∀ x : L, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_lie (f : LieBialgHom R L M) (x y : L) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie'

@[simp, grind =] theorem map_cobracket (f : LieBialgHom R L M) (x : L) :
    LieCoalgebra.cobracket (f x) =
      TensorProduct.map f.toLinearMap f.toLinearMap (LieCoalgebra.cobracket x) :=
  f.map_cobracket' x

variable (R L) in
/-- Identity homomorphism of an `R`-Lie bialgebra `L`. -/
protected def id : LieBialgHom R L L where
  toLieHom := LieHom.id
  map_cobracket' x := by
    change LieCoalgebra.cobracket x =
      TensorProduct.map LinearMap.id LinearMap.id (LieCoalgebra.cobracket x)
    simp

/-- Underlying linear map of `LieBialgHom.id`. -/
theorem id_def : (LieBialgHom.id R L).toLinearMap = LinearMap.id := by rfl

@[simp, grind =] theorem id_apply (x : L) : LieBialgHom.id R L x = x := by rfl

@[simp] theorem toLieHom_id : (LieBialgHom.id R L : L →ₗ⁅R⁆ L) = LieHom.id := by rfl

@[simp] theorem toLieCoalgHom_id : (LieBialgHom.id R L : L →ₗ⁅R⁆ᶜ L) = LieCoalgHom.id R L :=
  LieCoalgHom.ext fun _ ↦ by simp

/-- Zero homomorphism between `R`-Lie bialgebras. -/
instance instZero : Zero (LieBialgHom R L M) :=
  ⟨{ toLieHom := 0
     map_cobracket' := fun x ↦ by
       change LieCoalgebra.cobracket (0 : M) =
         TensorProduct.map (0 : L →ₗ[R] M) (0 : L →ₗ[R] M) (LieCoalgebra.cobracket x)
       simp }⟩

/-- Default `0` inhabitant of `LieBialgHom R L M`. -/
instance instInhabited : Inhabited (LieBialgHom R L M) := ⟨0⟩

@[simp, grind =] theorem zero_apply (x : L) : (0 : LieBialgHom R L M) x = 0 := by rfl

/-- Composition of `R`-Lie bialgebra homomorphisms. -/
def comp (g : LieBialgHom R M N) (f : LieBialgHom R L M) : LieBialgHom R L N where
  toLieHom := (g : M →ₗ⁅R⁆ N).comp (f : L →ₗ⁅R⁆ M)
  map_cobracket' x := by simp [map_cobracket, TensorProduct.map_map]

/-- Underlying linear map of `LieBialgHom.comp`. -/
theorem comp_def (g : LieBialgHom R M N) (f : LieBialgHom R L M) :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := by rfl

@[simp, grind =] theorem comp_apply (g : LieBialgHom R M N) (f : LieBialgHom R L M) (x : L) :
    g.comp f x = g (f x) := by rfl

@[simp] theorem toLieHom_comp (g : LieBialgHom R M N) (f : LieBialgHom R L M) :
    (g.comp f : L →ₗ⁅R⁆ N) = (g : M →ₗ⁅R⁆ N).comp (f : L →ₗ⁅R⁆ M) := by rfl

@[simp] theorem toLieCoalgHom_comp (g : LieBialgHom R M N) (f : LieBialgHom R L M) :
    (g.comp f : L →ₗ⁅R⁆ᶜ N) = (g : M →ₗ⁅R⁆ᶜ N).comp (f : L →ₗ⁅R⁆ᶜ M) :=
  LieCoalgHom.ext fun _ ↦ by simp

@[simp] theorem comp_id (f : LieBialgHom R L M) : f.comp (LieBialgHom.id R L) = f := ext fun _ ↦ rfl

@[simp] theorem id_comp (f : LieBialgHom R L M) : (LieBialgHom.id R M).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition of `LieBialgHom`s. -/
theorem comp_assoc {P : Type*} [LieRing P] [LieAlgebra R P] [LieCoalgebraStruct R P]
    (h : LieBialgHom R N P) (g : LieBialgHom R M N) (f : LieBialgHom R L M) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

end LieBialgHom

/-- Bundled isomorphism (equivalence) of `R`-Lie bialgebras: a linear equivalence preserving both
the Lie bracket and the Lie cobracket. -/
structure LieBialgEquiv (R : Type u) (L : Type v) (M : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    [LieCoalgebraStruct R L] [LieCoalgebraStruct R M]
    extends LieBialgHom R L M, L ≃ₗ⁅R⁆ᶜ M

/-- The underlying Lie bialgebra homomorphism of a `LieBialgEquiv`. -/
add_decl_doc LieBialgEquiv.toLieBialgHom
/-- The underlying Lie coalgebra equivalence of a `LieBialgEquiv`. -/
add_decl_doc LieBialgEquiv.toLieCoalgEquiv

namespace LieBialgEquiv

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M] [LieRing N] [LieAlgebra R N]
  [LieCoalgebraStruct R L] [LieCoalgebraStruct R M] [LieCoalgebraStruct R N]

/-- `EquivLike` instance on `LieBialgEquiv R L M`. -/
instance instEquivLike : EquivLike (LieBialgEquiv R L M) L M where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ _ _ := by
    rcases e₁ with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _, _, _⟩
    rcases e₂ with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _, _, _⟩; congr

/-- `LieCoalgHomClass` instance on `LieBialgEquiv R L M`. -/
instance instLieCoalgHomClass : LieCoalgHomClass (LieBialgEquiv R L M) R L M where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'
  map_cobracket e := e.map_cobracket'

/-- `LinearEquivClass` instance on `LieBialgEquiv R L M`. -/
instance instLinearEquivClass : LinearEquivClass (LieBialgEquiv R L M) R L M where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- Underlying `R`-Lie algebra equivalence `L ≃ₗ⁅R⁆ M` of a `LieBialgEquiv`. -/
@[expose] def toLieEquiv (e : LieBialgEquiv R L M) : L ≃ₗ⁅R⁆ M :=
  { e.toLieHom with invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv }

attribute [coe] LieBialgEquiv.toLieBialgHom LieBialgEquiv.toLieEquiv LieBialgEquiv.toLieCoalgEquiv

/-- Coercion from `LieBialgEquiv R L M` to `LieBialgHom R L M`. -/
instance instCoeToLieBialgHom : Coe (LieBialgEquiv R L M) (LieBialgHom R L M) := ⟨toLieBialgHom⟩

/-- Coercion from `LieBialgEquiv R L M` to `L ≃ₗ⁅R⁆ M`. -/
instance instCoeToLieEquiv : CoeOut (LieBialgEquiv R L M) (L ≃ₗ⁅R⁆ M) := ⟨toLieEquiv⟩

/-- Coercion from `LieBialgEquiv R L M` to `L ≃ₗ⁅R⁆ᶜ M`. -/
instance instCoeToLieCoalgEquiv : CoeOut (LieBialgEquiv R L M) (L ≃ₗ⁅R⁆ᶜ M) := ⟨toLieCoalgEquiv⟩

@[simp, norm_cast] theorem coe_toLieBialgHom (e : LieBialgEquiv R L M) :
    ⇑(e : LieBialgHom R L M) = e := by rfl

@[simp, norm_cast] theorem coe_toLieEquiv (e : LieBialgEquiv R L M) : ⇑(e : L ≃ₗ⁅R⁆ M) = e := by rfl

@[simp, norm_cast] theorem coe_toLieCoalgEquiv (e : LieBialgEquiv R L M) :
    ⇑(e : L ≃ₗ⁅R⁆ᶜ M) = e := by rfl

@[ext] theorem ext {e₁ e₂ : LieBialgEquiv R L M} (h : ∀ x : L, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_lie (e : LieBialgEquiv R L M) (x y : L) : e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.map_lie'

@[simp, grind =] theorem map_cobracket (e : LieBialgEquiv R L M) (x : L) :
    LieCoalgebra.cobracket (e x) =
      TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
        (LieCoalgebra.cobracket x) := e.map_cobracket' x

/-- Construct a `LieBialgEquiv` from a `LieEquiv` preserving `LieCoalgebra.cobracket`. -/
def ofLieEquiv (e : L ≃ₗ⁅R⁆ M)
    (he : ∀ x : L, LieCoalgebra.cobracket (e x) =
      TensorProduct.map e.toLinearMap e.toLinearMap (LieCoalgebra.cobracket x)) :
    LieBialgEquiv R L M where
  toLieHom := (e : L →ₗ⁅R⁆ M)
  map_cobracket' := he
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Underlying `LieEquiv` of `LieBialgEquiv.ofLieEquiv`. -/
theorem ofLieEquiv_def (e : L ≃ₗ⁅R⁆ M) (he) : (ofLieEquiv e he).toLieEquiv = e := by rfl

@[simp, grind =] theorem ofLieEquiv_apply (e : L ≃ₗ⁅R⁆ M) (he) (x : L) :
    ofLieEquiv e he x = e x := by rfl

/-- Construct a `LieBialgEquiv` from mutually inverse `LieBialgHom`s. -/
def ofLieBialgHom (f : LieBialgHom R L M) (g : LieBialgHom R M L)
    (hfg : f.comp g = LieBialgHom.id R M) (hgf : g.comp f = LieBialgHom.id R L) :
    LieBialgEquiv R L M where
  toLieBialgHom := f
  invFun := g
  left_inv x := DFunLike.congr_fun hgf x
  right_inv y := DFunLike.congr_fun hfg y

@[simp, grind =] theorem ofLieBialgHom_apply (f : LieBialgHom R L M) (g : LieBialgHom R M L)
    (hfg hgf) (x : L) : ofLieBialgHom f g hfg hgf x = f x := by rfl

variable (R L) in
/-- Reflexive `R`-Lie bialgebra equivalence on `L`. -/
@[refl] def refl : LieBialgEquiv R L L where
  toLieBialgHom := LieBialgHom.id R L
  invFun := _root_.id
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem refl_apply (x : L) : refl R L x = x := by rfl

@[simp] theorem refl_toLieBialgHom : (refl R L : LieBialgHom R L L) = LieBialgHom.id R L := by rfl

/-- Inverse of an `R`-Lie bialgebra equivalence `e`. -/
@[symm] def symm (e : LieBialgEquiv R L M) : LieBialgEquiv R M L :=
  ofLieEquiv e.toLieEquiv.symm fun y ↦ by
    set eL : L ≃ₗ[R] M := e.toLinearEquiv
    apply (TensorProduct.congr eL eL).injective
    have hy : LieCoalgebra.cobracket (e (eL.symm y)) =
        TensorProduct.map eL.toLinearMap eL.toLinearMap
          (LieCoalgebra.cobracket (eL.symm y)) := e.map_cobracket (eL.symm y)
    have heval : e (eL.symm y) = y := eL.apply_symm_apply y
    rw [heval] at hy
    change TensorProduct.map eL.toLinearMap eL.toLinearMap
        (LieCoalgebra.cobracket (eL.symm y)) =
      TensorProduct.map eL.toLinearMap eL.toLinearMap
        (TensorProduct.map eL.symm.toLinearMap eL.symm.toLinearMap (LieCoalgebra.cobracket y))
    rw [← hy, TensorProduct.map_map, eL.comp_symm, TensorProduct.map_id, LinearMap.id_apply]

@[simp, grind =] theorem symm_apply_apply (e : LieBialgEquiv R L M) (x : L) : e.symm (e x) = x :=
  e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : LieBialgEquiv R L M) (y : M) : e (e.symm y) = y :=
  e.right_inv y

@[simp] theorem symm_symm (e : LieBialgEquiv R L M) : e.symm.symm = e := ext fun _ ↦ rfl

@[simp, grind =] theorem ofLieEquiv_symm_apply (e : L ≃ₗ⁅R⁆ M) (he) (y : M) :
    (ofLieEquiv e he).symm y = e.symm y := by rfl

/-- Transitive composition of `R`-Lie bialgebra equivalences. -/
@[trans] def trans (e₁ : LieBialgEquiv R L M) (e₂ : LieBialgEquiv R M N) : LieBialgEquiv R L N where
  toLieBialgHom := (e₂ : LieBialgHom R M N).comp (e₁ : LieBialgHom R L M)
  invFun y := e₁.symm (e₂.symm y)
  left_inv x := by simp
  right_inv y := by simp

@[simp, grind =] theorem trans_apply (e₁ : LieBialgEquiv R L M) (e₂ : LieBialgEquiv R M N) (x : L) :
    e₁.trans e₂ x = e₂ (e₁ x) := by rfl

@[simp] theorem self_trans_symm (e : LieBialgEquiv R L M) : e.trans e.symm = refl R L :=
  ext fun x ↦ e.symm_apply_apply x

@[simp] theorem symm_trans_self (e : LieBialgEquiv R L M) : e.symm.trans e = refl R M :=
  ext fun y ↦ e.apply_symm_apply y

end LieBialgEquiv

/-- When `M` is equipped with `LieCoalgebra.ofLinearEquiv e.toLinearEquiv`, `e` upgrades canonically
to a `LieBialgEquiv R L M`. -/
def LieBialgebra.equivOfLieEquiv (R L : Type*) {M : Type w} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    [LieCoalgebra R L] (e : L ≃ₗ⁅R⁆ M) :
    @LieBialgEquiv R L M _ _ _ _ _ _
      (LieCoalgebra.ofLinearEquiv e.toLinearEquiv).toLieCoalgebraStruct :=
  @LieBialgEquiv.ofLieEquiv R L M _ _ _ _ _ _
    (LieCoalgebra.ofLinearEquiv e.toLinearEquiv).toLieCoalgebraStruct e fun x ↦ by
    change TensorProduct.map e.toLinearMap e.toLinearMap (LieCoalgebra.cobracket (e.symm (e x))) =
      TensorProduct.map e.toLinearMap e.toLinearMap (LieCoalgebra.cobracket x)
    rw [e.symm_apply_apply]

@[simp, grind =] theorem LieBialgebra.equivOfLieEquiv_apply (R L : Type*) {M : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    [LieCoalgebra R L] (e : L ≃ₗ⁅R⁆ M) (x : L) :
    LieBialgebra.equivOfLieEquiv R L e x = e x := by rfl

theorem LieBialgebra.equivOfLieEquiv_symm_apply (R L : Type*) {M : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    [LieCoalgebra R L] (e : L ≃ₗ⁅R⁆ M) (y : M) :
    let _ := (LieCoalgebra.ofLinearEquiv e.toLinearEquiv).toLieCoalgebraStruct
    (LieBialgebra.equivOfLieEquiv R L e).symm y = e.symm y := by rfl

theorem LieBialgebra.equivOfLieEquiv_toLieEquiv (R L : Type*) {M : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    [LieCoalgebra R L] (e : L ≃ₗ⁅R⁆ M) :
    let _ := (LieCoalgebra.ofLinearEquiv e.toLinearEquiv).toLieCoalgebraStruct
    (LieBialgebra.equivOfLieEquiv R L e).toLieEquiv = e := by rfl

/-! ### 2. Drinfeld–Majid Coboundary and Quasitriangular Lie Bialgebras -/

namespace LieAlgebra

open _root_.LieAlgebra

section Coboundary

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A `2`-tensor `r : L ⊗[R] L` defines a *coboundary Lie coalgebra* on `L` if its `1`-coboundary
map `δ_r(x) = ⁅x, r⁆` (`PaperLib.LieAlgebra.rMatrixCobracket r`) is coskew and satisfies the
co-Jacobi identity. -/
def IsCoboundaryLieCoalgebra (r : L ⊗[R] L) : Prop :=
  (∀ x : L, TensorProduct.comm R L L (rMatrixCobracket r x) = -rMatrixCobracket r x) ∧
  (∀ x : L, TensorProduct.cyclicSum R L ((rMatrixCobracket r).rTensor L (rMatrixCobracket r x)) = 0)

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsCoboundaryLieCoalgebra`. -/
theorem isCoboundaryLieCoalgebra_def (r : L ⊗[R] L) :
    IsCoboundaryLieCoalgebra r =
      ((∀ x : L, TensorProduct.comm R L L (rMatrixCobracket r x) = -rMatrixCobracket r x) ∧
       (∀ x : L,
         TensorProduct.cyclicSum R L ((rMatrixCobracket r).rTensor L (rMatrixCobracket r x)) =
           0)) := by rfl

@[grind =] theorem isCoboundaryLieCoalgebra_iff {r : L ⊗[R] L} :
    IsCoboundaryLieCoalgebra r ↔
      (∀ x : L, TensorProduct.comm R L L (rMatrixCobracket r x) = -rMatrixCobracket r x) ∧
      (∀ x : L,
        TensorProduct.cyclicSum R L ((rMatrixCobracket r).rTensor L (rMatrixCobracket r x)) = 0) :=
  by rfl

/-- Coskewness projection from `IsCoboundaryLieCoalgebra r`. -/
theorem IsCoboundaryLieCoalgebra.coskew {r : L ⊗[R] L} (h : IsCoboundaryLieCoalgebra r) (x : L) :
    TensorProduct.comm R L L (rMatrixCobracket r x) = -rMatrixCobracket r x := h.1 x

/-- Co-Jacobi projection from `IsCoboundaryLieCoalgebra r`. -/
theorem IsCoboundaryLieCoalgebra.cojacobi {r : L ⊗[R] L} (h : IsCoboundaryLieCoalgebra r) (x : L) :
    TensorProduct.cyclicSum R L ((rMatrixCobracket r).rTensor L (rMatrixCobracket r x)) = 0 :=
  h.2 x

/-- Introduction rule for `IsCoboundaryLieCoalgebra r`. -/
theorem isCoboundaryLieCoalgebra_mk {r : L ⊗[R] L}
    (hcoskew : ∀ x : L, TensorProduct.comm R L L (rMatrixCobracket r x) = -rMatrixCobracket r x)
    (hcojacobi :
      ∀ x : L,
        TensorProduct.cyclicSum R L ((rMatrixCobracket r).rTensor L (rMatrixCobracket r x)) = 0) :
    IsCoboundaryLieCoalgebra r :=
  ⟨hcoskew, hcojacobi⟩

/-- Coboundary `LieCoalgebra R L` determined by `r : L ⊗[R] L` satisfying
`IsCoboundaryLieCoalgebra r`. -/
@[expose, instance_reducible]
def coboundaryLieCoalgebra {r : L ⊗[R] L} (h : IsCoboundaryLieCoalgebra r) : LieCoalgebra R L where
  cobracket := rMatrixCobracket r
  coskew := h.coskew
  cojacobi := h.cojacobi

/-- Coboundary `LieBialgebra R L` witness for `coboundaryLieCoalgebra h`. -/
theorem coboundaryLieBialgebra {r : L ⊗[R] L} (h : IsCoboundaryLieCoalgebra r) :
    @_root_.LieBialgebra R L _ _ _ (coboundaryLieCoalgebra h) :=
  @_root_.LieBialgebra.mk R L _ _ _ (coboundaryLieCoalgebra h) (rMatrixCobracket_lie r)

@[simp] theorem cobracket_coboundaryLieCoalgebra {r : L ⊗[R] L} (h : IsCoboundaryLieCoalgebra r) :
    (coboundaryLieCoalgebra h).cobracket = rMatrixCobracket r := by rfl

private lemma rTensorSwap_lie (x : L) (t : L ⊗[R] L) :
    rTensorSwap R L ⁅x, t⁆ = ⁅x, rTensorSwap R L t⁆ := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [add_comm]
  | add t₁ t₂ ht₁ ht₂ => simp [lie_add, map_add, ht₁, ht₂]

/-- For every `r : L ⊗[R] L` and `x : L`, the symmetrized cobracket
`σ(δ_r(x)) + δ_r(x)` equals `⁅x, r + r^{21}⁆`. -/
theorem comm_rMatrixCobracket_add (r : L ⊗[R] L) (x : L) :
    TensorProduct.comm R L L (rMatrixCobracket r x) + rMatrixCobracket r x =
      ⁅x, r + rTensorSwap R L r⁆ := by
  have hcomm : TensorProduct.comm R L L (rMatrixCobracket r x) =
      rTensorSwap R L (rMatrixCobracket r x) := by rw [rTensorSwap_def, LinearEquiv.coe_toLinearMap]
  rw [hcomm, rMatrixCobracket_apply, rTensorSwap_lie, add_comm, ← lie_add]

/-- Coskewness of `rMatrixCobracket r` is equivalent to `ad`-invariance of the symmetric part
`r + r^{21}`. -/
theorem coskew_rMatrixCobracket_iff (r : L ⊗[R] L) :
    (∀ x : L, TensorProduct.comm R L L (rMatrixCobracket r x) = -rMatrixCobracket r x) ↔
      ∀ x : L, ⁅x, r + rTensorSwap R L r⁆ = 0 := by
  refine forall_congr' fun x ↦ ?_; rw [eq_neg_iff_add_eq_zero, comm_rMatrixCobracket_add]

private lemma lTensor_rMatrixCobracket_eq_add_legs (u r : L ⊗[R] L) :
    (rMatrixCobracket r).lTensor L u = cybeBracket1223 u r + cybeBracket1323 u r := by
  induction u using TensorProduct.inductionOn with
  | tmul p q =>
    induction r using TensorProduct.inductionOn with
    | tmul c d =>
      rw [LinearMap.lTensor_tmul, rMatrixCobracket_tmul, TensorProduct.tmul_add,
        cybeBracket1223_tmul, cybeBracket1323_tmul]
    | add r₁ r₂ hr₁ hr₂ =>
      have hadd : rMatrixCobracket (r₁ + r₂) q = rMatrixCobracket r₁ q + rMatrixCobracket r₂ q := by
        simp [lie_add]
      rw [LinearMap.lTensor_tmul, hadd, TensorProduct.tmul_add, ← LinearMap.lTensor_tmul,
        ← LinearMap.lTensor_tmul, hr₁, hr₂, map_add, map_add]; abel
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]; abel

private lemma cyclicSumRight_legs_eq (u r : L ⊗[R] L) :
    TensorProduct.cyclicSumRight R L (cybeBracket1223 u r + cybeBracket1323 u r) =
      cybeBracket1223 u r + cybeBracket1323 u r -
        cybeBracket1323 (rTensorSwap R L r) u +
        cybeBracket1213 (rTensorSwap R L u) (rTensorSwap R L r) -
        cybeBracket1213 r (rTensorSwap R L u) -
        cybeBracket1223 r (rTensorSwap R L u) := by
  induction u using TensorProduct.inductionOn with
  | tmul p q =>
    induction r using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [map_add, TensorProduct.cyclicSumRight_apply, cybeBracket1223_tmul,
        cybeBracket1323_tmul, cybeBracket1213_tmul, rTensorSwap_tmul,
        TensorProduct.cyclicPermRight_tmul]
      rw [← lie_skew q c, ← lie_skew q d]
      simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg]; abel
    | add r₁ r₂ hr₁ hr₂ =>
      have hsplit :
          cybeBracket1223 (p ⊗ₜ[R] q) (r₁ + r₂) + cybeBracket1323 (p ⊗ₜ[R] q) (r₁ + r₂) =
            (cybeBracket1223 (p ⊗ₜ[R] q) r₁ + cybeBracket1323 (p ⊗ₜ[R] q) r₁) +
              (cybeBracket1223 (p ⊗ₜ[R] q) r₂ + cybeBracket1323 (p ⊗ₜ[R] q) r₂) := by
        simp only [map_add]; abel
      rw [hsplit, map_add, hr₁, hr₂]; simp only [map_add, LinearMap.add_apply]; abel
  | add u₁ u₂ hu₁ hu₂ =>
    have hsplit :
        cybeBracket1223 (u₁ + u₂) r + cybeBracket1323 (u₁ + u₂) r =
          (cybeBracket1223 u₁ r + cybeBracket1323 u₁ r) +
            (cybeBracket1223 u₂ r + cybeBracket1323 u₂ r) := by
      simp only [map_add, LinearMap.add_apply]; abel
    rw [hsplit, map_add, hu₁, hu₂]; simp only [map_add, LinearMap.add_apply]; abel

private lemma lie_bilin_tensor (B : (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] (L ⊗[R] (L ⊗[R] L)))
    (x : L)
    (htmul : ∀ a b c d : L,
      ⁅x, B (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)⁆ =
        B ⁅x, a ⊗ₜ[R] b⁆ (c ⊗ₜ[R] d) + B (a ⊗ₜ[R] b) ⁅x, c ⊗ₜ[R] d⁆)
    (u v : L ⊗[R] L) :
    ⁅x, B u v⁆ = B ⁅x, u⁆ v + B u ⁅x, v⁆ := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | tmul c d => exact htmul a b c d
    | add v₁ v₂ hv₁ hv₂ => simp only [map_add, lie_add, hv₁, hv₂]; abel
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, lie_add, hu₁, hu₂]; abel

private lemma lie_cybeBracket1213 (x : L) (u v : L ⊗[R] L) :
    ⁅x, cybeBracket1213 u v⁆ = cybeBracket1213 ⁅x, u⁆ v + cybeBracket1213 u ⁅x, v⁆ :=
  lie_bilin_tensor cybeBracket1213 x (fun a b c d ↦ by
    rw [cybeBracket1213_tmul, lie_triple_tmul, leibniz_lie x a c]
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply,
      cybeBracket1213_tmul, TensorProduct.add_tmul]; abel) u v

private lemma lie_cybeBracket1223 (x : L) (u v : L ⊗[R] L) :
    ⁅x, cybeBracket1223 u v⁆ = cybeBracket1223 ⁅x, u⁆ v + cybeBracket1223 u ⁅x, v⁆ :=
  lie_bilin_tensor cybeBracket1223 x (fun a b c d ↦ by
    rw [cybeBracket1223_tmul, lie_triple_tmul, leibniz_lie x b c]
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply,
      cybeBracket1223_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel) u v

private lemma lie_cybeBracket1323 (x : L) (u v : L ⊗[R] L) :
    ⁅x, cybeBracket1323 u v⁆ = cybeBracket1323 ⁅x, u⁆ v + cybeBracket1323 u ⁅x, v⁆ :=
  lie_bilin_tensor cybeBracket1323 x (fun a b c d ↦ by
    rw [cybeBracket1323_tmul, lie_triple_tmul, leibniz_lie x b d]
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply,
      cybeBracket1323_tmul, TensorProduct.tmul_add]; abel) u v

private lemma cybeBracket1323_invariant_left {t : L ⊗[R] L} (ht : ∀ y : L, ⁅y, t⁆ = 0)
    (u : L ⊗[R] L) :
    cybeBracket1323 t u = cybeBracket1213 (rTensorSwap R L u) t := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    let insMid : (L ⊗[R] L) →ₗ[R] (L ⊗[R] (L ⊗[R] L)) :=
      TensorProduct.lift <| LinearMap.mk₂ R (fun v w ↦ v ⊗ₜ[R] (a ⊗ₜ[R] w))
        (fun _ _ _ ↦ by rw [TensorProduct.add_tmul])
        (fun _ _ _ ↦ by rw [TensorProduct.smul_tmul'])
        (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
        (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul])
    have hdiff : ∀ z : L ⊗[R] L,
        cybeBracket1213 (b ⊗ₜ[R] a) z - cybeBracket1323 z (a ⊗ₜ[R] b) = insMid ⁅b, z⁆ := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul p q =>
        simp only [cybeBracket1213_tmul, cybeBracket1323_tmul,
          TensorProduct.LieModule.lie_tmul_right, map_add, insMid, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply]
        rw [← lie_skew b q, TensorProduct.tmul_neg, TensorProduct.tmul_neg]; abel
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add, LinearMap.add_apply, lie_add, ← hz₁, ← hz₂]; abel
    have h0 := hdiff t
    rw [ht b, map_zero, sub_eq_zero] at h0
    rw [rTensorSwap_tmul]; exact h0.symm
  | add u₁ u₂ hu₁ hu₂ => simp [map_add, LinearMap.add_apply, hu₁, hu₂]

/-- **Drinfeld's Coboundary Co-Jacobi Identity** (characteristic-free over any `CommRing R`):
whenever `r + r^{21}` is `ad`-invariant, the right-iterated co-Jacobi cyclic sum of `δ_r(x)`
equals `⁅x, cybeTensor r⁆`. -/
theorem cyclicSumRight_lTensor_rMatrixCobracket {r : L ⊗[R] L}
    (hs : ∀ x : L, ⁅x, r + rTensorSwap R L r⁆ = 0) (x : L) :
    TensorProduct.cyclicSumRight R L ((rMatrixCobracket r).lTensor L (rMatrixCobracket r x)) =
      ⁅x, cybeTensor r⁆ := by
  set s : L ⊗[R] L := ⁅x, r⁆
  set t : L ⊗[R] L := r + rTensorSwap R L r
  have hs_swap : rTensorSwap R L s = -s := by
    have hx := hs x; rw [lie_add, ← rTensorSwap_lie] at hx; exact eq_neg_of_add_eq_zero_right hx
  have hr_swap : rTensorSwap R L r = t - r := eq_sub_of_add_eq' rfl
  have hcancel : cybeBracket1323 t s + cybeBracket1213 s t = 0 := by
    rw [cybeBracket1323_invariant_left hs s, hs_swap, map_neg, LinearMap.neg_apply, neg_add_cancel]
  rw [rMatrixCobracket_apply, lTensor_rMatrixCobracket_eq_add_legs s r,
    cyclicSumRight_legs_eq s r, hs_swap, hr_swap]
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]
  rw [cybeTensor_def, lie_add, lie_add, lie_cybeBracket1213, lie_cybeBracket1223,
    lie_cybeBracket1323]
  have hrearr :
      cybeBracket1223 s r + cybeBracket1323 s r -
          (cybeBracket1323 t s - cybeBracket1323 r s) +
          (-(cybeBracket1213 s t) - -(cybeBracket1213 s r)) -
          -(cybeBracket1213 r s) - -(cybeBracket1223 r s) =
        cybeBracket1213 s r + cybeBracket1213 r s +
          (cybeBracket1223 s r + cybeBracket1223 r s) +
          (cybeBracket1323 s r + cybeBracket1323 r s) -
          (cybeBracket1323 t s + cybeBracket1213 s t) := by abel
  rw [hrearr, hcancel, sub_zero]

/-- **Drinfeld–Majid Modified CYBE Theorem**: over any commutative ring `R`, `r : L ⊗[R] L`
defines a coboundary Lie coalgebra (and hence a Lie bialgebra) on `L` if and only if both
`r + r^{21}` and `cybeTensor r` are `ad`-invariant. -/
theorem isCoboundaryLieCoalgebra_iff_modifiedCYBE (r : L ⊗[R] L) :
    IsCoboundaryLieCoalgebra r ↔
      (∀ x : L, ⁅x, r + rTensorSwap R L r⁆ = 0) ∧ SatisfiesModifiedCYBE r := by
  rw [isCoboundaryLieCoalgebra_iff, satisfiesModifiedCYBE_iff]
  refine ⟨fun ⟨hcoskew, hcojac⟩ ↦ ?_, fun ⟨hs, hmcybe⟩ ↦ ?_⟩
  · have hs : ∀ x : L, ⁅x, r + rTensorSwap R L r⁆ = 0 :=
      (coskew_rMatrixCobracket_iff r).mp hcoskew
    refine ⟨hs, fun x ↦ ?_⟩
    rw [← cyclicSumRight_lTensor_rMatrixCobracket hs x]
    exact (TensorProduct.cyclicSum_rTensor_eq_zero_iff_cyclicSumRight_lTensor_eq_zero
      hcoskew x).mp (hcojac x)
  · have hcoskew : ∀ x : L, TensorProduct.comm R L L (rMatrixCobracket r x) =
        -rMatrixCobracket r x := (coskew_rMatrixCobracket_iff r).mpr hs
    refine ⟨hcoskew, fun x ↦ ?_⟩
    rw [TensorProduct.cyclicSum_rTensor_eq_zero_iff_cyclicSumRight_lTensor_eq_zero hcoskew x,
      cyclicSumRight_lTensor_rMatrixCobracket hs x]
    exact hmcybe x

/-- Every skew-symmetric solution `r : L ⊗[R] L` of the classical Yang–Baxter equation defines a
coboundary Lie coalgebra on `L`. -/
theorem isCoboundaryLieCoalgebra_of_skewSymm_satisfiesCYBE {r : L ⊗[R] L}
    (hskew : IsSkewSymmRMatrix r) (hcybe : SatisfiesCYBE r) :
    IsCoboundaryLieCoalgebra r := by
  rw [isCoboundaryLieCoalgebra_iff_modifiedCYBE]
  refine ⟨fun x ↦ ?_, hcybe.satisfiesModifiedCYBE⟩
  rw [isSkewSymmRMatrix_iff_add_swap_eq_zero.mp hskew, lie_zero]

/-- **Quasitriangular Lie coalgebra** attached to a skew-symmetric solution `r : L ⊗[R] L` of the
classical Yang–Baxter equation. -/
@[expose, instance_reducible]
def quasitriangularLieCoalgebra {r : L ⊗[R] L}
    (hskew : IsSkewSymmRMatrix r) (hcybe : SatisfiesCYBE r) : LieCoalgebra R L :=
  coboundaryLieCoalgebra (isCoboundaryLieCoalgebra_of_skewSymm_satisfiesCYBE hskew hcybe)

/-- **Quasitriangular Lie bialgebra** witness for `quasitriangularLieCoalgebra hskew hcybe`. -/
theorem quasitriangularLieBialgebra {r : L ⊗[R] L}
    (hskew : IsSkewSymmRMatrix r) (hcybe : SatisfiesCYBE r) :
    @_root_.LieBialgebra R L _ _ _ (quasitriangularLieCoalgebra hskew hcybe) :=
  coboundaryLieBialgebra (isCoboundaryLieCoalgebra_of_skewSymm_satisfiesCYBE hskew hcybe)

/-- The cobracket of `quasitriangularLieCoalgebra hskew hcybe` is `rMatrixCobracket r`. -/
theorem cobracket_quasitriangularLieCoalgebra {r : L ⊗[R] L}
    (hskew : IsSkewSymmRMatrix r) (hcybe : SatisfiesCYBE r) :
    (quasitriangularLieCoalgebra hskew hcybe).cobracket = rMatrixCobracket r := by rfl

end Coboundary

/-! ### 3. Sharp Map `rMatrixSharp` and Kupershmidt $\mathcal{O}$-Operator CYBE Theorem -/

section SharpModule

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The musical sharp contraction `r^\sharp : Module.Dual R L →ₗ[R] L` associated to a `2`-tensor
`r : L ⊗[R] L`, sending `α` to `TensorProduct.lid R L (TensorProduct.map α LinearMap.id r)`
(so `(a ⊗ₜ b)^\sharp(α) = α(a) • b`). -/
def rMatrixSharp (r : L ⊗[R] L) : Module.Dual R L →ₗ[R] L where
  toFun α := TensorProduct.lid R L (TensorProduct.map α LinearMap.id r)
  map_add' α β := by rw [TensorProduct.map_add_left, LinearMap.add_apply, map_add]
  map_smul' c α := by
    rw [TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Definitional unfolding of `PaperLib.LieAlgebra.rMatrixSharp`. -/
theorem rMatrixSharp_def (r : L ⊗[R] L) (α : Module.Dual R L) :
    rMatrixSharp r α = TensorProduct.lid R L (TensorProduct.map α LinearMap.id r) := by rfl

@[simp, grind =] theorem rMatrixSharp_tmul (a b : L) (α : Module.Dual R L) :
    rMatrixSharp (a ⊗ₜ[R] b) α = α a • b := by simp [rMatrixSharp_def]

@[simp, grind =] theorem rMatrixSharp_zero : rMatrixSharp (0 : L ⊗[R] L) = 0 := by
  ext α; simp [rMatrixSharp_def]

@[simp, grind =] theorem rMatrixSharp_add (r s : L ⊗[R] L) :
    rMatrixSharp (r + s) = rMatrixSharp r + rMatrixSharp s := by ext α; simp [rMatrixSharp_def]

@[simp, grind =] theorem rMatrixSharp_smul (c : R) (r : L ⊗[R] L) :
    rMatrixSharp (c • r) = c • rMatrixSharp r := by ext α; simp [rMatrixSharp_def]

@[simp, grind =] theorem rMatrixSharp_neg (r : L ⊗[R] L) :
    rMatrixSharp (-r) = -rMatrixSharp r := by ext α; simp [rMatrixSharp_def]

@[simp] theorem rMatrixSharp_sub (r s : L ⊗[R] L) :
    rMatrixSharp (r - s) = rMatrixSharp r - rMatrixSharp s := by simp [sub_eq_add_neg]

/-- Pairing `rMatrixSharp r α` with `β : Module.Dual R L` recovers `pairDualEval α β r`. -/
@[simp, grind =] theorem apply_rMatrixSharp (r : L ⊗[R] L) (α β : Module.Dual R L) :
    β (rMatrixSharp r α) = pairDualEval α β r := by
  induction r using TensorProduct.inductionOn with
  | tmul a b => simp
  | add r₁ r₂ hr₁ hr₂ => simp [hr₁, hr₂]

/-- Skew-adjointness `β(r^\sharp(α)) = -α(r^\sharp(β))` of `rMatrixSharp r` for a skew-symmetric
`2`-tensor `r`. -/
theorem IsSkewSymmRMatrix.apply_rMatrixSharp_swap {r : L ⊗[R] L}
    (hr : IsSkewSymmRMatrix r) (α β : Module.Dual R L) :
    β (rMatrixSharp r α) = -α (rMatrixSharp r β) := by
  rw [apply_rMatrixSharp, apply_rMatrixSharp, hr.pairDualEval_swap]

/-- Naturality of `rMatrixSharp` under `TensorProduct.map P Q` for `P, Q : Module.End R L`. -/
theorem rMatrixSharp_map (P Q : Module.End R L) (r : L ⊗[R] L) (α : Module.Dual R L) :
    rMatrixSharp (TensorProduct.map P Q r) α = Q (rMatrixSharp r (Module.Dual.transpose P α)) := by
  induction r using TensorProduct.inductionOn with
  | tmul a b => simp [Module.Dual.transpose_apply]
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

private lemma transpose_id_apply (α : Module.Dual R L) :
    Module.Dual.transpose (LinearMap.id : Module.End R L) α = α := by ext _; rfl

/-- Sufficient tensor criterion over any commutative ring `R` for `rMatrixSharp r` to intertwine
`Module.Dual.transpose P` with `N`. -/
theorem forall_rMatrixSharp_intertwine_of_map_sub_eq_zero {P N : Module.End R L} {r : L ⊗[R] L}
    (h : (TensorProduct.map P (LinearMap.id : Module.End R L) -
      TensorProduct.map (LinearMap.id : Module.End R L) N) r = 0)
    (α : Module.Dual R L) :
    N (rMatrixSharp r α) = rMatrixSharp r (Module.Dual.transpose P α) := by
  have hα := congrArg (fun t ↦ rMatrixSharp t α) h
  simp only [LinearMap.sub_apply, rMatrixSharp_sub, rMatrixSharp_zero, LinearMap.zero_apply,
    rMatrixSharp_map, LinearMap.id_apply, transpose_id_apply] at hα
  exact (sub_eq_zero.mp hα).symm

private lemma mul_map_eq_pairDualEval (φ ψ : Module.Dual R L) (t : L ⊗[R] L) :
    LinearMap.mul' R R (TensorProduct.map φ ψ t) = pairDualEval φ ψ t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]

private lemma tripleDualEval_cyclicPermRight (φ ψ χ : Module.Dual R L) (Ω : L ⊗[R] (L ⊗[R] L)) :
    tripleDualEval φ ψ χ (TensorProduct.cyclicPermRight R L Ω) = tripleDualEval ψ χ φ Ω := by
  have hEq : tripleDualEval φ ψ χ ∘ₗ (TensorProduct.cyclicPermRight R L).toLinearMap =
      tripleDualEval ψ χ φ := TensorProduct.ext_threefold' fun a b c ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.cyclicPermRight_tmul, tripleDualEval_tmul]; ring
  exact congr($hEq Ω)

private lemma tripleDualEval_tmul_left (φ ψ χ : Module.Dual R L) (a : L) (t : L ⊗[R] L) :
    tripleDualEval φ ψ χ (a ⊗ₜ[R] t) = φ a * pairDualEval ψ χ t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp
  | add t₁ t₂ ht₁ ht₂ => rw [TensorProduct.tmul_add, map_add, map_add, ht₁, ht₂, mul_add]

end SharpModule

section FieldTensorSeparation

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private lemma eq_zero_of_forall_dual_apply_eq_zero {v : V}
    (h : ∀ α : Module.Dual K V, α v = 0) : v = 0 := by
  let b := Module.Free.chooseBasis K V
  exact b.repr.injective (by rw [map_zero]; ext i; exact h (b.coord i))

private lemma eq_zero_of_forall_pairDualEval_eq_zero {t : V ⊗[K] V}
    (h : ∀ α β : Module.Dual K V, pairDualEval α β t = 0) : t = 0 := by
  let b := Module.Free.chooseBasis K V
  let b₂ := b.tensorProduct b
  apply b₂.repr.injective; rw [map_zero]; ext ⟨i, j⟩
  have hcoord : b₂.coord (i, j) = pairDualEval (b.coord i) (b.coord j) :=
    TensorProduct.ext' fun _ _ ↦ by simp [b₂, mul_comm]
  exact (DFunLike.congr_fun hcoord t).trans (h (b.coord i) (b.coord j))

private lemma eq_zero_of_forall_tripleDualEval_eq_zero {Ω : V ⊗[K] (V ⊗[K] V)}
    (h : ∀ α β γ : Module.Dual K V, tripleDualEval α β γ Ω = 0) : Ω = 0 := by
  let b := Module.Free.chooseBasis K V
  let b₃ := b.tensorProduct (b.tensorProduct b)
  apply b₃.repr.injective; rw [map_zero]; ext ⟨i, j, k⟩
  have hcoord : b₃.coord (i, j, k) = tripleDualEval (b.coord i) (b.coord j) (b.coord k) :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [b₃]; ring
  exact (DFunLike.congr_fun hcoord Ω).trans (h (b.coord i) (b.coord j) (b.coord k))

/-- Over any field `K` (with no finite-dimensionality assumption), `rMatrixSharp r` intertwines
`Module.Dual.transpose P` with `N` if and only if `(P ⊗ id - id ⊗ N)(r) = 0`. -/
theorem forall_rMatrixSharp_intertwine_iff_map_sub_eq_zero
    (P N : Module.End K V) (r : V ⊗[K] V) :
    (∀ α : Module.Dual K V, N (rMatrixSharp r α) = rMatrixSharp r (Module.Dual.transpose P α)) ↔
      (TensorProduct.map P (LinearMap.id : Module.End K V) -
        TensorProduct.map (LinearMap.id : Module.End K V) N) r = 0 := by
  refine ⟨fun h ↦ eq_zero_of_forall_pairDualEval_eq_zero fun α β ↦ ?_,
    fun h ↦ forall_rMatrixSharp_intertwine_of_map_sub_eq_zero h⟩
  rw [← apply_rMatrixSharp]
  simp only [LinearMap.sub_apply, rMatrixSharp_sub, rMatrixSharp_map, LinearMap.id_apply,
    transpose_id_apply, h α, sub_self, map_zero]

end FieldTensorSeparation

section SharpCYBE

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma tripleDualEval_cybeBracket1323 (r s : L ⊗[R] L) (α β γ : Module.Dual R L) :
    tripleDualEval α β γ (cybeBracket1323 r s) = γ ⁅rMatrixSharp r α, rMatrixSharp s β⁆ := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    induction s using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [cybeBracket1323_tmul, tripleDualEval_tmul, rMatrixSharp_tmul, smul_lie, lie_smul,
        map_smul, smul_eq_mul]; ring
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, rMatrixSharp_add, LinearMap.add_apply, lie_add, *]
  | add r₁ r₂ hr₁ hr₂ => simp only [map_add, rMatrixSharp_add, LinearMap.add_apply, add_lie, *]

private lemma tripleDualEval_cybeBracket1223 (r s : L ⊗[R] L) (α β γ : Module.Dual R L) :
    tripleDualEval α β γ (cybeBracket1223 r s) = -γ (rMatrixSharp s ⁅rMatrixSharp r α, β⁆) := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    induction s using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [cybeBracket1223_tmul, tripleDualEval_tmul, rMatrixSharp_tmul,
        Module.Dual.lie_apply, smul_lie, map_smul, smul_eq_mul, neg_smul, map_neg]; ring
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, rMatrixSharp_add, LinearMap.add_apply, neg_add, *]
  | add r₁ r₂ hr₁ hr₂ => simp only [map_add, LinearMap.add_apply, rMatrixSharp_add, add_lie,
      neg_add, *]

private lemma tripleDualEval_cybeBracket1213 (r s : L ⊗[R] L) (α β γ : Module.Dual R L) :
    tripleDualEval α β γ (cybeBracket1213 r s) =
      -γ (rMatrixSharp s ⁅rMatrixSharp (rTensorSwap R L r) β, α⁆) := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    induction s using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [cybeBracket1213_tmul, tripleDualEval_tmul, rTensorSwap_tmul, rMatrixSharp_tmul,
        Module.Dual.lie_apply, smul_lie, map_smul, smul_eq_mul, neg_smul, map_neg]; ring
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, rMatrixSharp_add, LinearMap.add_apply, neg_add, *]
  | add r₁ r₂ hr₁ hr₂ => simp only [map_add, LinearMap.add_apply, rMatrixSharp_add, add_lie,
      neg_add, *]

/-- **Sharp Curvature Identity**: for any skew-symmetric `r : L ⊗[R] L` over a commutative ring `R`,
pairing `cybeTensor r` with `α, β, γ : Module.Dual R L` equals evaluating `γ` on Kupershmidt's
$\mathcal{O}$-operator curvature `LieModule.oOperatorCurvature (rMatrixSharp r) α β`. -/
theorem tripleDualEval_cybeTensor_eq_oOperatorCurvature_rMatrixSharp
    {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r) (α β γ : Module.Dual R L) :
    tripleDualEval α β γ (cybeTensor r) =
      γ (LieModule.oOperatorCurvature (rMatrixSharp r) α β) := by
  rw [tripleDualEval_cybeTensor, tripleDualEval_cybeBracket1213, tripleDualEval_cybeBracket1223,
    tripleDualEval_cybeBracket1323, isSkewSymmRMatrix_iff.mp hr, rMatrixSharp_neg,
    LinearMap.neg_apply, neg_lie, map_neg, map_neg, neg_neg, LieModule.oOperatorCurvature_apply]
  simp only [map_sub]; abel

private lemma pairDualEval_lie_tensor_right (f g : Module.Dual R L) (x : L) (t : L ⊗[R] L) :
    pairDualEval f g ⁅x, t⁆ =
      pairDualEval (f ∘ₗ _root_.LieAlgebra.lieBracket R L x) g t +
        pairDualEval f (g ∘ₗ _root_.LieAlgebra.lieBracket R L x) t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add t₁ t₂ ht₁ ht₂ => simp only [lie_add, map_add, ht₁, ht₂]; abel

end SharpCYBE

/-- **Kupershmidt's $\mathcal{O}$-Operator CYBE Theorem** (dimension-free over any field `K`):
a skew-symmetric `2`-tensor `r : L ⊗[K] L` satisfies the classical Yang–Baxter equation if and
only if `rMatrixSharp r : Module.Dual K L →ₗ[K] L` is a Kupershmidt $\mathcal{O}$-operator for
the coadjoint representation. -/
theorem satisfiesCYBE_iff_isKupershmidtOOperator_rMatrixSharp
    {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] {r : L ⊗[K] L}
    (hr : IsSkewSymmRMatrix r) :
    SatisfiesCYBE r ↔ LieModule.IsKupershmidtOOperator (rMatrixSharp r) := by
  rw [satisfiesCYBE_iff, LieModule.isKupershmidtOOperator_iff_oOperatorCurvature_eq_zero]
  refine ⟨fun hcybe ↦ LinearMap.ext_iff₂.mpr fun α β ↦
      eq_zero_of_forall_dual_apply_eq_zero (K := K) fun γ ↦ ?_,
    fun hcurv ↦ eq_zero_of_forall_tripleDualEval_eq_zero (K := K) (V := L) fun α β γ ↦ ?_⟩
  · rw [← tripleDualEval_cybeTensor_eq_oOperatorCurvature_rMatrixSharp hr α β γ, hcybe, map_zero]
  · rw [tripleDualEval_cybeTensor_eq_oOperatorCurvature_rMatrixSharp hr α β γ, hcurv]; simp

/-! ### 4. Finite-Dimensional Dual Lie Coalgebra and Dual Lie Bialgebra -/

section FiniteDimensionalDual

variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- The dual Lie cobracket `δ_{L^*} : Module.Dual K L →ₗ[K] Module.Dual K L ⊗[K] Module.Dual K L`
of a finite-dimensional Lie algebra `L` over a field `K`, adjoint to the Lie bracket
`x ⊗ₜ y ↦ ⁅x, y⁆` across `TensorProduct.dualDistribEquiv`. -/
noncomputable def dualCobracket :
    Module.Dual K L →ₗ[K] Module.Dual K L ⊗[K] Module.Dual K L :=
  (TensorProduct.dualDistribEquiv K L L).symm.toLinearMap ∘ₗ
    Module.Dual.transpose (TensorProduct.lift (_root_.LieAlgebra.lieBracket K L))

variable {K L}

/-- Definitional unfolding of `PaperLib.LieAlgebra.dualCobracket`. -/
theorem dualCobracket_def :
    dualCobracket K L =
      (TensorProduct.dualDistribEquiv K L L).symm.toLinearMap ∘ₗ
        Module.Dual.transpose (TensorProduct.lift (_root_.LieAlgebra.lieBracket K L)) := by rfl

private lemma pairDualEval_eval_eq_dualDistribEquiv (x y : L)
    (w : Module.Dual K L ⊗[K] Module.Dual K L) :
    pairDualEval (Module.Dual.eval K L x) (Module.Dual.eval K L y) w =
      TensorProduct.dualDistribEquiv K L L w (x ⊗ₜ[K] y) := by
  induction w using TensorProduct.inductionOn with
  | tmul α β => simp [mul_comm]
  | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]

/-- Pairing `dualCobracket K L f` with `Module.Dual.eval K L x` and `Module.Dual.eval K L y`
yields `f ⁅x, y⁆`. -/
@[simp, grind =] theorem pairDualEval_eval_dualCobracket (f : Module.Dual K L) (x y : L) :
    pairDualEval (Module.Dual.eval K L x) (Module.Dual.eval K L y) (dualCobracket K L f) =
      f ⁅x, y⁆ := by
  rw [pairDualEval_eval_eq_dualDistribEquiv, dualCobracket_def]; simp [Module.Dual.transpose_apply]

/-- Pairing `dualCobracket K L f` with `Module.evalEquiv K L x` and `Module.evalEquiv K L y`
via `pairDualEval` yields `f ⁅x, y⁆`. -/
theorem pairDualEval_evalEquiv_dualCobracket (f : Module.Dual K L) (x y : L) :
    pairDualEval (Module.evalEquiv K L x) (Module.evalEquiv K L y) (dualCobracket K L f) =
      f ⁅x, y⁆ := by simp

/-- Evaluating `LinearMap.mul' K K` after mapping `Module.Dual.eval K L x` and
`Module.Dual.eval K L y` on `dualCobracket K L f` yields `f ⁅x, y⁆`. -/
@[simp, grind =] theorem mul_map_eval_dualCobracket (f : Module.Dual K L) (x y : L) :
    LinearMap.mul' K K
        (TensorProduct.map (Module.Dual.eval K L x) (Module.Dual.eval K L y)
          (dualCobracket K L f)) = f ⁅x, y⁆ := by
  rw [mul_map_eq_pairDualEval, pairDualEval_eval_dualCobracket]

/-- Evaluating `LinearMap.mul' K K` after mapping `Module.evalEquiv K L x` and
`Module.evalEquiv K L y` on `dualCobracket K L f` yields `f ⁅x, y⁆`. -/
theorem mul_map_evalEquiv_dualCobracket (f : Module.Dual K L) (x y : L) :
    LinearMap.mul' K K
        (TensorProduct.map (Module.evalEquiv K L x) (Module.evalEquiv K L y)
          (dualCobracket K L f)) = f ⁅x, y⁆ := by simp

/-- Unique characterization of `dualCobracket K L f` by evaluation on all `(x, y) : L × L`. -/
theorem eq_dualCobracket_iff (f : Module.Dual K L) (w : Module.Dual K L ⊗[K] Module.Dual K L) :
    w = dualCobracket K L f ↔
      ∀ x y : L,
        pairDualEval (Module.Dual.eval K L x) (Module.Dual.eval K L y) w = f ⁅x, y⁆ := by
  refine ⟨fun hw x y ↦ by rw [hw, pairDualEval_eval_dualCobracket], fun hw ↦ ?_⟩
  apply (TensorProduct.dualDistribEquiv K L L).injective
  refine TensorProduct.ext' fun x y ↦ ?_
  rw [← pairDualEval_eval_eq_dualDistribEquiv, ← pairDualEval_eval_eq_dualDistribEquiv,
    hw x y, pairDualEval_eval_dualCobracket]

private lemma tripleDualEval_eval_lTensor_dualCobracket (x y z : L)
    (w : Module.Dual K L ⊗[K] Module.Dual K L) :
    tripleDualEval (Module.Dual.eval K L x) (Module.Dual.eval K L y) (Module.Dual.eval K L z)
        ((dualCobracket K L).lTensor (Module.Dual K L) w) =
      pairDualEval (Module.Dual.eval K L x) (Module.Dual.eval K L ⁅y, z⁆) w := by
  induction w using TensorProduct.inductionOn with
  | tmul α β =>
    rw [LinearMap.lTensor_tmul, tripleDualEval_tmul_left, pairDualEval_eval_dualCobracket,
      pairDualEval_tmul, Module.Dual.eval_apply, Module.Dual.eval_apply]
  | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]

/-- Coskewness of `dualCobracket K L f`. -/
theorem coskew_dualCobracket (f : Module.Dual K L) :
    TensorProduct.comm K (Module.Dual K L) (Module.Dual K L) (dualCobracket K L f) =
      -dualCobracket K L f := by
  apply eq_of_sub_eq_zero
  apply eq_zero_of_forall_pairDualEval_eq_zero (K := K) (V := Module.Dual K L)
  intro φ ψ
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K L).surjective φ
  obtain ⟨y, rfl⟩ := (Module.evalEquiv K L).surjective ψ
  have hcomm : TensorProduct.comm K (Module.Dual K L) (Module.Dual K L) (dualCobracket K L f) =
      rTensorSwap K (Module.Dual K L) (dualCobracket K L f) := by
    rw [rTensorSwap_def, LinearEquiv.coe_toLinearMap]
  rw [map_sub, hcomm, pairDualEval_rTensorSwap]
  simp only [Module.evalEquiv_apply, map_neg, pairDualEval_eval_dualCobracket]
  rw [← lie_skew y x, map_neg]; abel

/-- Co-Jacobi identity for `dualCobracket K L f`. -/
theorem cojacobi_dualCobracket (f : Module.Dual K L) :
    TensorProduct.cyclicSum K (Module.Dual K L)
        ((dualCobracket K L).rTensor (Module.Dual K L) (dualCobracket K L f)) = 0 := by
  refine (@TensorProduct.cyclicSum_rTensor_eq_zero_iff_cyclicSumRight_lTensor_eq_zero
    K (Module.Dual K L) _ _ _ (dualCobracket K L) coskew_dualCobracket f).mpr ?_
  apply eq_zero_of_forall_tripleDualEval_eq_zero (K := K) (V := Module.Dual K L)
  intro φ ψ χ
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K L).surjective φ
  obtain ⟨y, rfl⟩ := (Module.evalEquiv K L).surjective ψ
  obtain ⟨z, rfl⟩ := (Module.evalEquiv K L).surjective χ
  simp only [Module.evalEquiv_apply, TensorProduct.cyclicSumRight_apply, map_add,
    tripleDualEval_cyclicPermRight, tripleDualEval_eval_lTensor_dualCobracket,
    pairDualEval_eval_dualCobracket]
  rw [← map_add, ← map_add, lie_jacobi, map_zero]

variable (K L) in
/-- Dual `LieCoalgebra` structure on `Module.Dual K L` for a finite-dimensional Lie algebra `L`
over a field `K` (defined as a `def` rather than a global `instance` to avoid `Module.Dual`
typeclass loops). -/
@[expose, instance_reducible]
noncomputable def dualLieCoalgebra : LieCoalgebra K (Module.Dual K L) where
  cobracket := dualCobracket K L
  coskew := coskew_dualCobracket
  cojacobi := cojacobi_dualCobracket

@[simp] theorem cobracket_dualLieCoalgebra :
    (dualLieCoalgebra K L).cobracket = dualCobracket K L := by rfl

variable (K L) in
/-- Over every field `K` (including characteristic `2`), `dualLieCoalgebra K L` satisfies the
alternating law `LieCoalgebra.IsAlternating` because `⁅x, x⁆ = 0` in `L`. -/
theorem dualLieCoalgebra_isAlternating :
    @LieCoalgebra.IsAlternating K (Module.Dual K L) _ _ _
      (dualLieCoalgebra K L).toLieCoalgebraStruct := by
  refine @LieCoalgebra.IsAlternating.mk K (Module.Dual K L) _ _ _
    (dualLieCoalgebra K L).toLieCoalgebraStruct fun φ f ↦ ?_
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K L).surjective φ
  change LinearMap.mul' K K
    (TensorProduct.map (Module.evalEquiv K L x) (Module.evalEquiv K L x)
      (dualCobracket K L f)) = 0
  rw [mul_map_evalEquiv_dualCobracket, lie_self, map_zero]

private lemma pairDualEval_eval_lie_dualCobracket [LieCoalgebra K L]
    [LieCoalgebra.IsAlternating K L] (f g : Module.Dual K L) (x y : L) :
    pairDualEval (Module.Dual.eval K L x) (Module.Dual.eval K L y) ⁅f, dualCobracket K L g⁆ =
      pairDualEval f (g ∘ₗ _root_.LieAlgebra.lieBracket K L x) (LieCoalgebra.cobracket y) -
        pairDualEval f (g ∘ₗ _root_.LieAlgebra.lieBracket K L y) (LieCoalgebra.cobracket x) := by
  have hgen : ∀ w : Module.Dual K L ⊗[K] Module.Dual K L,
      pairDualEval (Module.Dual.eval K L x) (Module.Dual.eval K L y) ⁅f, w⁆ =
        pairDualEval f
          (TensorProduct.dualDistribEquiv K L L w ∘ₗ (TensorProduct.mk K L L).flip y)
          (LieCoalgebra.cobracket x) +
        pairDualEval f
          (TensorProduct.dualDistribEquiv K L L w ∘ₗ TensorProduct.mk K L L x)
          (LieCoalgebra.cobracket y) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul α β =>
      have h1 : TensorProduct.dualDistribEquiv K L L (α ⊗ₜ[K] β) ∘ₗ
          (TensorProduct.mk K L L).flip y = β y • α := by ext _; simp [mul_comm]
      have h2 : TensorProduct.dualDistribEquiv K L L (α ⊗ₜ[K] β) ∘ₗ
          TensorProduct.mk K L L x = α x • β := by ext _; simp [mul_comm]
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, pairDualEval_tmul, pairDualEval_tmul,
        Module.Dual.eval_apply, Module.Dual.eval_apply, Module.Dual.eval_apply,
        Module.Dual.eval_apply, Module.Dual.lie_cobracket_apply, Module.Dual.lie_cobracket_apply,
        mul_map_eq_pairDualEval, mul_map_eq_pairDualEval, h1, h2]
      simp only [← apply_rMatrixSharp, LinearMap.smul_apply, smul_eq_mul]; ring
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [lie_add, map_add, hw₁, hw₂, LinearMap.add_comp, ← apply_rMatrixSharp,
        LinearMap.add_apply]; abel
  rw [hgen (dualCobracket K L g)]
  have heq1 : TensorProduct.dualDistribEquiv K L L (dualCobracket K L g) ∘ₗ
      (TensorProduct.mk K L L).flip y = -(g ∘ₗ _root_.LieAlgebra.lieBracket K L y) := by
    ext z
    rw [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      ← pairDualEval_eval_eq_dualDistribEquiv, pairDualEval_eval_dualCobracket,
      LinearMap.neg_apply, LinearMap.comp_apply, _root_.LieAlgebra.lieBracket_apply,
      ← lie_skew z y, map_neg]
  have heq2 : TensorProduct.dualDistribEquiv K L L (dualCobracket K L g) ∘ₗ
      TensorProduct.mk K L L x = g ∘ₗ _root_.LieAlgebra.lieBracket K L x := by
    ext z
    rw [LinearMap.comp_apply, TensorProduct.mk_apply,
      ← pairDualEval_eval_eq_dualDistribEquiv, pairDualEval_eval_dualCobracket,
      LinearMap.comp_apply, _root_.LieAlgebra.lieBracket_apply]
  rw [heq1, heq2]; simp only [← apply_rMatrixSharp, LinearMap.neg_apply]; abel

variable (K L) in
/-- **Dual Lie Bialgebra**: for any finite-dimensional alternating Lie bialgebra `L` over a field
`K`, `Module.Dual K L` (carrying the dual Lie bracket from `LieCoalgebra.cobracket` on `L` and the
dual Lie cobracket `dualCobracket K L` from the Lie bracket on `L`) is a `LieBialgebra`
(equipped with `dualLieCoalgebra K L`). -/
theorem dualLieBialgebra [LieCoalgebra K L] [_root_.LieBialgebra K L]
    [LieCoalgebra.IsAlternating K L] :
    @_root_.LieBialgebra K (Module.Dual K L) _ _ _ (dualLieCoalgebra K L) := by
  let _ : LieCoalgebra K (Module.Dual K L) := dualLieCoalgebra K L
  refine ⟨fun f g ↦ ?_⟩
  change dualCobracket K L ⁅f, g⁆ = ⁅f, dualCobracket K L g⁆ - ⁅g, dualCobracket K L f⁆
  apply eq_of_sub_eq_zero
  apply eq_zero_of_forall_pairDualEval_eq_zero (K := K) (V := Module.Dual K L)
  intro φ ψ
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K L).surjective φ
  obtain ⟨y, rfl⟩ := (Module.evalEquiv K L).surjective ψ
  have hswap : ∀ (ξ η : Module.Dual K L) (z : L),
      pairDualEval ξ η (LieCoalgebra.cobracket z) =
        -pairDualEval η ξ (LieCoalgebra.cobracket z) := fun ξ η z ↦ by
    have hc : LieCoalgebra.cobracket (R := K) z =
        -rTensorSwap K L (LieCoalgebra.cobracket z) := by
      rw [rTensorSwap_def, LinearEquiv.coe_toLinearMap, LieCoalgebra.comm_cobracket, neg_neg]
    conv_lhs => rw [hc]; rw [map_neg, pairDualEval_rTensorSwap]
  rw [Module.evalEquiv_apply, Module.evalEquiv_apply, map_sub, map_sub,
    pairDualEval_eval_dualCobracket, Module.Dual.lie_cobracket_apply, mul_map_eq_pairDualEval,
    PaperLib.LieBialgebra.cobracket_lie_apply, map_sub, pairDualEval_lie_tensor_right,
    pairDualEval_lie_tensor_right, pairDualEval_eval_lie_dualCobracket,
    pairDualEval_eval_lie_dualCobracket,
    hswap g (f ∘ₗ _root_.LieAlgebra.lieBracket K L x) y,
    hswap g (f ∘ₗ _root_.LieAlgebra.lieBracket K L y) x]; abel

end FiniteDimensionalDual

end LieAlgebra

/-! ### 5. Domain-Authentic `[Nontrivial R]` Positive and Negative Witnesses -/

namespace LieBialgebra

section Witnesses

open TauCeti.LieAlgebra

variable (R : Type u) [CommRing R]

/-- Standard skew-symmetric classical `r`-matrix `e₁ ⊗ₜ e₂ - e₂ ⊗ₜ e₁` on the `2`-dimensional
non-abelian affine-line Lie algebra `TauCeti.LieAlgebra.AffineLine R`. -/
@[expose] def affineLineRMatrix : AffineLine R ⊗[R] AffineLine R :=
  AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
    AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R

/-- Definitional unfolding of `PaperLib.LieBialgebra.affineLineRMatrix`. -/
theorem affineLineRMatrix_def :
    affineLineRMatrix R =
      AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
        AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R := by rfl

/-- `affineLineRMatrix R` is skew-symmetric. -/
theorem isSkewSymmRMatrix_affineLineRMatrix :
    PaperLib.LieAlgebra.IsSkewSymmRMatrix (affineLineRMatrix R) := by
  simp [affineLineRMatrix]

/-- `affineLineRMatrix R` satisfies the classical Yang–Baxter equation. -/
theorem satisfiesCYBE_affineLineRMatrix :
    PaperLib.LieAlgebra.SatisfiesCYBE (affineLineRMatrix R) := by
  let e₁ : AffineLine R := AffineLine.dilation R
  let e₂ : AffineLine R := AffineLine.translation R
  have h12 : ⁅e₁, e₂⁆ = e₂ := AffineLine.lie_dilation_translation
  have h21 : ⁅e₂, e₁⁆ = -e₂ := by rw [← lie_skew, h12]
  rw [PaperLib.LieAlgebra.satisfiesCYBE_iff, PaperLib.LieAlgebra.cybeTensor_def]
  change PaperLib.LieAlgebra.cybeBracket1213 (e₁ ⊗ₜ[R] e₂ - e₂ ⊗ₜ[R] e₁)
      (e₁ ⊗ₜ[R] e₂ - e₂ ⊗ₜ[R] e₁) +
      PaperLib.LieAlgebra.cybeBracket1223 (e₁ ⊗ₜ[R] e₂ - e₂ ⊗ₜ[R] e₁)
        (e₁ ⊗ₜ[R] e₂ - e₂ ⊗ₜ[R] e₁) +
      PaperLib.LieAlgebra.cybeBracket1323 (e₁ ⊗ₜ[R] e₂ - e₂ ⊗ₜ[R] e₁)
        (e₁ ⊗ₜ[R] e₂ - e₂ ⊗ₜ[R] e₁) = 0
  simp only [map_sub, LinearMap.sub_apply, PaperLib.LieAlgebra.cybeBracket1213_tmul,
    PaperLib.LieAlgebra.cybeBracket1223_tmul, PaperLib.LieAlgebra.cybeBracket1323_tmul, lie_self,
    h12, h21, TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg]
  module

/-- Nontrivial quasitriangular `LieCoalgebra` structure on `TauCeti.LieAlgebra.AffineLine R`. -/
@[expose, instance_reducible]
def affineLineLieCoalgebra : LieCoalgebra R (AffineLine R) :=
  PaperLib.LieAlgebra.quasitriangularLieCoalgebra
    (isSkewSymmRMatrix_affineLineRMatrix R) (satisfiesCYBE_affineLineRMatrix R)

/-- The cobracket of `affineLineLieCoalgebra R` is `rMatrixCobracket (affineLineRMatrix R)`. -/
@[simp] theorem cobracket_affineLineLieCoalgebra :
    (affineLineLieCoalgebra R).cobracket =
      PaperLib.LieAlgebra.rMatrixCobracket (affineLineRMatrix R) := by rfl

/-- Nontrivial quasitriangular `LieBialgebra` witness for `affineLineLieCoalgebra R`. -/
theorem affineLineLieBialgebra :
    @_root_.LieBialgebra R (AffineLine R) _ _ _ (affineLineLieCoalgebra R) :=
  PaperLib.LieAlgebra.quasitriangularLieBialgebra
    (isSkewSymmRMatrix_affineLineRMatrix R) (satisfiesCYBE_affineLineRMatrix R)

/-- Over any nontrivial commutative ring `R`, `TauCeti.LieAlgebra.AffineLine R` equipped with
`affineLineLieCoalgebra R` has both non-abelian Lie bracket and nonzero cobracket. -/
theorem exists_nontrivial_quasitriangular_affineLine [Nontrivial R] :
    ∃ x y : AffineLine R,
      ⁅x, y⁆ ≠ 0 ∧ (affineLineLieCoalgebra R).cobracket x ≠ 0 := by
  refine ⟨AffineLine.dilation R, AffineLine.translation R, ?_, ?_⟩
  · rw [AffineLine.lie_dilation_translation]; exact AffineLine.translation_ne_zero R
  · intro h0
    let α₁ : Module.Dual R (AffineLine R) := LinearMap.fst R R R
    let α₂ : Module.Dual R (AffineLine R) := LinearMap.snd R R R
    have hval := congrArg (PaperLib.LieAlgebra.pairDualEval α₁ α₂) h0
    rw [PaperLib.LieAlgebra.cobracket_quasitriangularLieCoalgebra] at hval
    simp [affineLineRMatrix, α₁, α₂] at hval

/-- Negative witness over any `[Nontrivial R]`: on the non-abelian semidirect-product Lie algebra
`PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R)`, there exists a genuine
nonzero `LieCoalgebra` structure whose cobracket violates the `LieBialgebra` `1`-cocycle
compatibility law. -/
theorem exists_lieCoalgebra_not_cobracket_lie [Nontrivial R] :
    ∃ (inst : LieCoalgebra R
        (PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R))),
      inst.cobracket ≠ 0 ∧
      ¬ ∀ x y : PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R),
        inst.cobracket ⁅x, y⁆ = ⁅x, inst.cobracket y⁆ - ⁅y, inst.cobracket x⁆ := by
  let v₁ : PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R) :=
    ⟨AffineLine.dilation R, 0⟩
  let v₂ : PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R) :=
    ⟨AffineLine.translation R, 0⟩
  let v₃ : PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R) :=
    ⟨0, AffineLine.dilation R⟩
  let v₄ : PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R) :=
    ⟨0, AffineLine.translation R⟩
  let π₄ :
      Module.Dual R (PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R)) :=
    LinearMap.snd R R R ∘ₗ
      PaperLib.LieAlgebra.LieModuleSemidirect.sndLinearMap R (AffineLine R) (AffineLine R)
  let δ :
      PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R) →ₗ[R]
        PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R) ⊗[R]
          PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R) :=
    LinearMap.toSpanSingleton R _ (v₁ ⊗ₜ[R] v₂ - v₂ ⊗ₜ[R] v₁) ∘ₗ π₄
  have hδ₁ : δ v₁ = 0 := by simp [δ, π₄, v₁]
  have hδ₂ : δ v₂ = 0 := by simp [δ, π₄, v₂]
  have hδ₃ : δ v₃ = 0 := by simp [δ, π₄, v₃]
  have hδ₄ : δ v₄ = v₁ ⊗ₜ[R] v₂ - v₂ ⊗ₜ[R] v₁ := by simp [δ, π₄, v₄]
  let φ₁ :
      Module.Dual R (PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R)) :=
    LinearMap.fst R R R ∘ₗ
      (LieAlgebra.LieModuleSemidirect.fstLieHom R (AffineLine R) (AffineLine R)).toLinearMap
  let φ₂ :
      Module.Dual R (PaperLib.LieAlgebra.LieModuleSemidirect (AffineLine R) (AffineLine R)) :=
    LinearMap.snd R R R ∘ₗ
      (LieAlgebra.LieModuleSemidirect.fstLieHom R (AffineLine R) (AffineLine R)).toLinearMap
  refine ⟨{
    cobracket := δ
    coskew := fun u ↦ by
      simp only [δ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, map_sub,
        TensorProduct.comm_tmul, smul_sub]; abel
    cojacobi := fun u ↦ by
      have hu : δ u = π₄ u • (v₁ ⊗ₜ[R] v₂ - v₂ ⊗ₜ[R] v₁) := rfl
      rw [hu, map_smul, map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hδ₁, hδ₂,
        TensorProduct.zero_tmul, TensorProduct.zero_tmul, sub_zero, smul_zero, map_zero]
  }, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun f ↦ PaperLib.LieAlgebra.pairDualEval φ₁ φ₂ (f v₄)) h0
    simp only [LinearMap.zero_apply, map_zero] at hval
    change PaperLib.LieAlgebra.pairDualEval φ₁ φ₂ (δ v₄) = 0 at hval
    rw [hδ₄] at hval; simp [φ₁, φ₂, v₁, v₂] at hval
  · intro hcocycle
    have h23 : ⁅v₂, v₃⁆ = -v₄ := by ext <;> simp [v₂, v₃, v₄]
    have hc := hcocycle v₂ v₃
    change δ ⁅v₂, v₃⁆ = ⁅v₂, δ v₃⁆ - ⁅v₃, δ v₂⁆ at hc
    rw [h23, map_neg, hδ₄, hδ₃, hδ₂, lie_zero, lie_zero, sub_zero, neg_eq_zero] at hc
    have hval := congrArg (PaperLib.LieAlgebra.pairDualEval φ₁ φ₂) hc
    simp [φ₁, φ₂, v₁, v₂] at hval

end Witnesses

end LieBialgebra

end PaperLib

end
