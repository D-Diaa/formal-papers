module

public import PaperLib.LinearAlgebra.Projective.DualBasis
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumRiemannian.BimoduleConnection

/-!
# Bimodule Connection Morphisms, Torsion, and Projective Dual Connections

Over a commutative ring `k`, an associative unital `k`-algebra `A`, and a first-order differential
calculus `d : BimoduleDerivation k A Ω`, this module develops:

1. **Automatic braiding intertwining**: for surjective `d`, any bimodule linear map preserving
   bimodule connections intertwines their generalized braidings.
2. **Second-order calculi and torsion**: `SecondOrderCalculus`, `LeftConnection.torsion`,
   `IsTorsionCompatible`, and the equivalence between right `A`-linearity of torsion and
   torsion-compatibility for surjective calculi.
3. **Projective bimodule duals and dual connections**: `RightBimoduleDual` (`E' = Hom_A(E, A)`) and
   `LeftBimoduleDual` (`E° = _A Hom(E, A)`), evaluation/coevaluation bimodule maps with zig-zag
   identities, tensor–Hom equivalences `rightDualTensorHomEquiv` and `leftDualTensorHomEquiv`,
   existence and uniqueness of `BimoduleConnection.leftDual` (plus Kronecker-delta identities), and
   `BimoduleConnection.rightDual` via `rightDualHatNabla` and `rightDualInvBraiding`.

## Main declarations

- `TauCeti.BimoduleConnection.braiding_intertwines_of_hom`, `TauCeti.SecondOrderCalculus`,
  `TauCeti.LeftConnection.torsion`, `TauCeti.IsTorsionCompatible`,
  `TauCeti.isRightLinear_torsion_iff_isTorsionCompatible`,
  `TauCeti.isTorsionCompatible_of_torsion_eq_zero`, `TauCeti.BimoduleConnection.torsionBimoduleMap`
- `TauCeti.RightBimoduleDual`, `TauCeti.leftDualEval`, `TauCeti.leftDualCoevElem`,
  `TauCeti.leftDualCoev`, `TauCeti.leftDual_zigzag_left`, `TauCeti.leftDual_zigzag_right`,
  `TauCeti.rightDualTensorHomEquiv`, `TauCeti.BimoduleConnection.leftDual`,
  `TauCeti.BimoduleConnection.leftDual_preserves_eval`,
  `TauCeti.BimoduleConnection.leftDual_unique`,
  `TauCeti.BimoduleConnection.leftDualCoevElem_tensor_nabla_eq_zero`,
  `TauCeti.BimoduleConnection.leftDualCoevElem_tensor_braiding`
- `TauCeti.LeftBimoduleDual`, `TauCeti.rightDualEval`, `TauCeti.rightDualCoevElem`,
  `TauCeti.rightDualCoev`, `TauCeti.rightDual_zigzag_left`, `TauCeti.rightDual_zigzag_right`,
  `TauCeti.leftDualTensorHomEquiv`, `TauCeti.BimoduleConnection.rightDualHatNabla`,
  `TauCeti.BimoduleConnection.rightDualInvBraiding`, `TauCeti.BimoduleConnection.rightDual`,
  `TauCeti.BimoduleConnection.rightDual_preserves_eval`
- `TauCeti.polynomialJetSecondOrderCalculus`,
  `TauCeti.polynomialJetSecondOrderCalculus_wedge_ne_zero`,
  `TauCeti.not_isTorsionCompatible_regular_polynomialJet`,
  `TauCeti.isTorsionCompatible_polynomialNegBraiding`,
  `TauCeti.polynomialRegularLeftDual_mul_ne_zero`
-/

public section
namespace TauCeti
open MulOpposite BalancedTensorProduct
universe u v w w'

/-! ### 1. Automatic braiding intertwining for connection-preserving bimodule maps -/
section BraidingIntertwines
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass
variable {k : Type u} {A : Type v} {Ω : Type w} {E F : Type*}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [SMulCommClass A k E] [SMulCommClass Aᵐᵒᵖ k E] [SMulCommClass A Aᵐᵒᵖ E]
  [AddCommGroup F] [Module k F] [Module A F] [Module Aᵐᵒᵖ F]
  [SMulCommClass A k F] [SMulCommClass Aᵐᵒᵖ k F] [SMulCommClass A Aᵐᵒᵖ F]
/-- For surjective `d`, any bimodule linear map `f : E → F` preserving bimodule connections
intertwines their generalized braidings: `(id ⊗_A f) ∘ σ_E = σ_F ∘ (f ⊗_A id)`. -/
theorem BimoduleConnection.braiding_intertwines_of_hom {d : BimoduleDerivation k A Ω}
    (hd : d.IsSurjective) {nablaE : BimoduleConnection d E} {nablaF : BimoduleConnection d F}
    (f : BimoduleLinearMap k A E F)
    (hf : ∀ e : E, nablaF (f e) = map (LinearMap.id : Ω →ₗ[k] Ω) f.toLinearMap (fun _ _ ↦ rfl)
        (fun a x ↦ f.map_smul_left a x) (nablaE e)) :
    map (LinearMap.id : Ω →ₗ[k] Ω) f.toLinearMap (fun _ _ ↦ rfl) (fun a x ↦ f.map_smul_left a x) ∘ₗ
      nablaE.braiding = nablaF.braiding ∘ₗ map f.toLinearMap (LinearMap.id : Ω →ₗ[k] Ω)
        (fun a x ↦ f.map_smul_right a x) (fun _ _ ↦ rfl) := hd.ext_balancedTensor_right fun e a ↦ by
  let idF := map (LinearMap.id : Ω →ₗ[k] Ω) f.toLinearMap (fun _ _ ↦ rfl)
    (fun b x ↦ f.map_smul_left b x)
  have hL : idF (nablaE (op a • e)) =
      idF (nablaE.braiding (tmul k A e (d a))) + op a • nablaF (f e) := by
    rw [nablaE.leibniz_right a e, _root_.map_add, map_smul_right Aᵐᵒᵖ _ _ _ _ (fun b x ↦ by
      simpa only [BimoduleLinearMap.coe_toLinearMap, op_unop] using f.map_smul_right b.unop x),
      ← hf e]
  have hR : idF (nablaE (op a • e)) =
      nablaF.braiding (tmul k A (f e) (d a)) + op a • nablaF (f e) := by
    rw [← hf (op a • e), f.map_smul_right a e, nablaF.leibniz_right a (f e)]
  simpa only [LinearMap.comp_apply, map_tmul, LinearMap.id_apply,
    BimoduleLinearMap.coe_toLinearMap] using add_right_cancel (hL.symm.trans hR)
end BraidingIntertwines

/-! ### 2. Second-order differential calculi and torsion -/
section Torsion
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass
variable {k : Type u} {A : Type v} {Ω : Type w} [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
/-- Second-order differential calculus extending `d : BimoduleDerivation k A Ω` to a bimodule `Ω₂`
of 2-forms, with `wedge : Ω ⊗_A Ω → Ω₂` and `d₁ : Ω →ₗ[k] Ω₂` obeying the graded Leibniz rules. -/
@[ext] structure SecondOrderCalculus (d : BimoduleDerivation k A Ω) (Ω₂ : Type w')
    [AddCommGroup Ω₂] [Module k Ω₂] [Module A Ω₂] [Module Aᵐᵒᵖ Ω₂] where
  /-- The `A`-bimodule wedge multiplication `∧ : Ω ⊗_A Ω → Ω₂`. -/
  wedge : BimoduleLinearMap k A (BalancedTensorProduct k A Ω Ω) Ω₂
  /-- The degree-1 exterior derivative `d₁ : Ω → Ω₂`. -/
  d₁ : Ω →ₗ[k] Ω₂
  /-- Left graded Leibniz rule `d₁ (a • ω) = (d a ∧ ω) + a • d₁ ω`. -/
  d₁_smul_left (a : A) (ω : Ω) : d₁ (a • ω) = wedge (tmul k A (d a) ω) + a • d₁ ω
  /-- Right graded Leibniz rule `d₁ (op a • ω) = op a • d₁ ω - (ω ∧ d a)`. -/
  d₁_smul_right (a : A) (ω : Ω) : d₁ (op a • ω) = op a • d₁ ω - wedge (tmul k A ω (d a))
variable {Ω₂ : Type w'} [AddCommGroup Ω₂] [Module k Ω₂] [Module A Ω₂] [Module Aᵐᵒᵖ Ω₂]
  {d : BimoduleDerivation k A Ω}
/-- The torsion `T = ∧ ∘ ∇ - d₁ : Ω →ₗ[A] Ω₂` of a left connection on `Ω`. -/
def LeftConnection.torsion (C₂ : SecondOrderCalculus d Ω₂) (nabla : LeftConnection d Ω) :
    Ω →ₗ[A] Ω₂ where
  toFun ω := C₂.wedge (nabla ω) - C₂.d₁ ω
  map_add' _ _ := by simp only [map_add]; abel
  map_smul' a ω := by
    simp only [RingHom.id_apply, nabla.leibniz_left, map_add, C₂.d₁_smul_left,
      C₂.wedge.map_smul_left, smul_sub]; abel
/-- Definitional unfolding of `LeftConnection.torsion`. -/
theorem LeftConnection.torsion_def (C₂ : SecondOrderCalculus d Ω₂) (nabla : LeftConnection d Ω) :
    (nabla.torsion C₂ : Ω → Ω₂) = fun ω ↦ C₂.wedge (nabla ω) - C₂.d₁ ω := by rfl
@[simp] theorem LeftConnection.torsion_apply (C₂ : SecondOrderCalculus d Ω₂)
    (nabla : LeftConnection d Ω) (ω : Ω) :
    nabla.torsion C₂ ω = C₂.wedge (nabla ω) - C₂.d₁ ω := by rfl
/-- A bimodule connection `nabla` on `Ω` is torsion-compatible with `C₂` if `wedge (x + σ x) = 0`
for all `x : Ω ⊗_A Ω`. -/
def IsTorsionCompatible (C₂ : SecondOrderCalculus d Ω₂) (nabla : BimoduleConnection d Ω) : Prop :=
  ∀ x : BalancedTensorProduct k A Ω Ω, C₂.wedge (x + nabla.braiding x) = 0
/-- Definitional unfolding of `IsTorsionCompatible`. -/
theorem isTorsionCompatible_def (C₂ : SecondOrderCalculus d Ω₂) (nabla : BimoduleConnection d Ω) :
    IsTorsionCompatible C₂ nabla ↔ ∀ x, C₂.wedge (x + nabla.braiding x) = 0 := by rfl
/-- Torsion-compatibility holds if and only if it holds on pure tensors `ω₁ ⊗_A ω₂`. -/
theorem isTorsionCompatible_iff_tmul (C₂ : SecondOrderCalculus d Ω₂)
    (nabla : BimoduleConnection d Ω) : IsTorsionCompatible C₂ nabla ↔
      ∀ ω₁ ω₂ : Ω, C₂.wedge (tmul k A ω₁ ω₂ + nabla.braiding (tmul k A ω₁ ω₂)) = 0 :=
  ⟨fun h ω₁ ω₂ ↦ h (tmul k A ω₁ ω₂), fun h x ↦ induction_on k A x h fun x y hx hy ↦ by
    rw [show (x + y) + nabla.braiding (x + y) = (x + nabla.braiding x) + (y + nabla.braiding y) by
      rw [_root_.map_add]; abel, _root_.map_add, hx, hy, add_zero]⟩
/-- Torsion-compatibility is equivalent to `LinearMap.range (id + σ) ≤ LinearMap.ker wedge`. -/
theorem isTorsionCompatible_iff_range_le_ker (C₂ : SecondOrderCalculus d Ω₂)
    (nabla : BimoduleConnection d Ω) : IsTorsionCompatible C₂ nabla ↔
      LinearMap.range (LinearMap.id + nabla.braiding) ≤ LinearMap.ker C₂.wedge.toLinearMap :=
  ⟨fun h _ hx ↦ by rcases LinearMap.mem_range.mp hx with ⟨x, rfl⟩; exact h x,
   fun h x ↦ h (LinearMap.mem_range.mpr ⟨x, rfl⟩)⟩
/-- Right `A`-action formula for the torsion of a bimodule connection on `Ω`. -/
theorem BimoduleConnection.torsion_smul_right (C₂ : SecondOrderCalculus d Ω₂)
    (nabla : BimoduleConnection d Ω) (a : A) (ω : Ω) :
    nabla.toLeftConnection.torsion C₂ (op a • ω) = op a • nabla.toLeftConnection.torsion C₂ ω +
      C₂.wedge (tmul k A ω (d a) + nabla.braiding (tmul k A ω (d a))) := by
  simp only [LeftConnection.torsion_apply, nabla.leibniz_right, _root_.map_add,
    C₂.wedge.map_smul_right, C₂.d₁_smul_right, smul_sub]; abel
/-- For surjective `d`, the torsion of a bimodule connection on `Ω` is right `A`-linear (hence an
`A`-bimodule map) if and only if the connection is torsion-compatible. -/
theorem isRightLinear_torsion_iff_isTorsionCompatible (hd : d.IsSurjective)
    (C₂ : SecondOrderCalculus d Ω₂) (nabla : BimoduleConnection d Ω) :
    (∀ (a : A) (ω : Ω), nabla.toLeftConnection.torsion C₂ (op a • ω) =
      op a • nabla.toLeftConnection.torsion C₂ ω) ↔ IsTorsionCompatible C₂ nabla := by
  refine ⟨fun hR x ↦ ?_, fun hT a ω ↦ by
    rw [nabla.torsion_smul_right C₂ a ω, hT (tmul k A ω (d a)), add_zero]⟩
  have hcomp : C₂.wedge.toLinearMap ∘ₗ (LinearMap.id + nabla.braiding) = 0 :=
    hd.ext_balancedTensor_right fun ω a ↦ by
      have h := nabla.torsion_smul_right C₂ a ω; rw [hR a ω] at h
      simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        BimoduleLinearMap.coe_toLinearMap, LinearMap.zero_apply] using
        add_left_cancel (by simpa only [add_zero] using h.symm)
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    BimoduleLinearMap.coe_toLinearMap, LinearMap.zero_apply] using LinearMap.congr_fun hcomp x
/-- Any torsion-free bimodule connection on a surjective calculus is torsion-compatible. -/
theorem isTorsionCompatible_of_torsion_eq_zero (hd : d.IsSurjective)
    (C₂ : SecondOrderCalculus d Ω₂) (nabla : BimoduleConnection d Ω)
    (h0 : nabla.toLeftConnection.torsion C₂ = 0) : IsTorsionCompatible C₂ nabla :=
  (isRightLinear_torsion_iff_isTorsionCompatible hd C₂ nabla).mp fun _ _ ↦ by simp [h0]
/-- The torsion of a torsion-compatible bimodule connection bundled as a `BimoduleLinearMap`. -/
def BimoduleConnection.torsionBimoduleMap (C₂ : SecondOrderCalculus d Ω₂)
    (nabla : BimoduleConnection d Ω) (hT : IsTorsionCompatible C₂ nabla) :
    BimoduleLinearMap k A Ω Ω₂ where
  toLinearMap := C₂.wedge.toLinearMap ∘ₗ nabla.toLinearMap - C₂.d₁
  map_smul_left' a ω := (nabla.toLeftConnection.torsion C₂).map_smul a ω
  map_smul_right' a ω := by
    have h := nabla.torsion_smul_right C₂ a ω; rw [hT (tmul k A ω (d a)), add_zero] at h; exact h
@[simp] theorem BimoduleConnection.torsionBimoduleMap_apply (C₂ : SecondOrderCalculus d Ω₂)
    (nabla : BimoduleConnection d Ω) (hT : IsTorsionCompatible C₂ nabla) (ω : Ω) :
    nabla.torsionBimoduleMap C₂ hT ω = nabla.toLeftConnection.torsion C₂ ω := by rfl
end Torsion

/-! ### 3. Right-linear dual `E' = Hom_A(E, A)` and projective duality -/
section RightDualType
/-- Right-linear bimodule dual `E' = Hom_A(E, A)`, wrapping `E →ₗ[Aᵐᵒᵖ] A` with bimodule actions
`(a • α) e = a * α e` and `(op a • α) e = α (a • e)`. -/
structure RightBimoduleDual (A : Type v) (E : Type w)
    [Semiring A] [AddCommMonoid E] [Module Aᵐᵒᵖ E] where
  /-- Underlying right `A`-linear functional `E →ₗ[Aᵐᵒᵖ] A`. -/
  toLinearMap : E →ₗ[Aᵐᵒᵖ] A
namespace RightBimoduleDual
section Basic
variable {A : Type v} {E : Type w} [Semiring A] [AddCommMonoid E] [Module Aᵐᵒᵖ E]
/-- Wrap a right `A`-linear functional `E →ₗ[Aᵐᵒᵖ] A` in `RightBimoduleDual A E`. -/
def of (α : E →ₗ[Aᵐᵒᵖ] A) : RightBimoduleDual A E := ⟨α⟩
/-- Convert an `Aᵐᵒᵖ`-linear functional `E →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ` into `RightBimoduleDual A E`. -/
def ofOp (α : E →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) : RightBimoduleDual A E :=
  ⟨{ toFun := fun e ↦ (α e).unop, map_add' := fun _ _ ↦ by simp [map_add]
     map_smul' := fun _ _ ↦ by simp [MulOpposite.smul_eq_mul_unop] }⟩
theorem toLinearMap_injective : Function.Injective (toLinearMap (A := A) (E := E)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h
instance instFunLike : FunLike (RightBimoduleDual A E) E A where
  coe α := α.toLinearMap; coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congrFun h))
instance instLinearMapClass : LinearMapClass (RightBimoduleDual A E) Aᵐᵒᵖ E A where
  map_add α := α.toLinearMap.map_add; map_smulₛₗ α := α.toLinearMap.map_smul
/-- Two right bimodule dual elements are equal if they agree on all elements of `E`. -/
@[ext] theorem ext {α β : RightBimoduleDual A E} (h : ∀ e, α e = β e) : α = β := DFunLike.ext α β h
@[simp] theorem of_toLinearMap (α : E →ₗ[Aᵐᵒᵖ] A) : (of α).toLinearMap = α := by rfl
@[simp] theorem of_apply (α : E →ₗ[Aᵐᵒᵖ] A) (e : E) : of α e = α e := by rfl
@[simp] theorem ofOp_apply (α : E →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) (e : E) : ofOp α e = (α e).unop := by rfl
@[simp] theorem coe_toLinearMap (α : RightBimoduleDual A E) : ⇑α.toLinearMap = α := by rfl
theorem map_smul_right (α : RightBimoduleDual A E) (a : A) (e : E) :
    α (op a • e) = α e * a := by
  simpa only [coe_toLinearMap, MulOpposite.smul_eq_mul_unop, unop_op] using
    α.toLinearMap.map_smul (op a) e
instance instZero : Zero (RightBimoduleDual A E) := ⟨⟨0⟩⟩
instance instAdd : Add (RightBimoduleDual A E) := ⟨fun α β ↦ ⟨α.toLinearMap + β.toLinearMap⟩⟩
instance instSMulNat : SMul ℕ (RightBimoduleDual A E) := ⟨fun n α ↦ ⟨n • α.toLinearMap⟩⟩
@[simp] theorem zero_apply (e : E) : (0 : RightBimoduleDual A E) e = 0 := by rfl
@[simp] theorem add_apply (α β : RightBimoduleDual A E) (e : E) : (α + β) e = α e + β e := by rfl
instance instAddCommMonoid : AddCommMonoid (RightBimoduleDual A E) :=
  toLinearMap_injective.addCommMonoid toLinearMap rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → RightBimoduleDual A E) (e : E) :
    (∑ i ∈ s, f i) e = ∑ i ∈ s, f i e := by
  classical exact Finset.induction_on s (by simp) fun i s hi ih ↦ by simp [Finset.sum_insert hi, ih]
/-- Left `A`-action on `RightBimoduleDual A E`: `(a • α) e = a * α e`. -/
instance instSMulLeft : SMul A (RightBimoduleDual A E) := ⟨fun a α ↦ ⟨a • α.toLinearMap⟩⟩
instance instModuleLeft : Module A (RightBimoduleDual A E) :=
  toLinearMap_injective.module A ⟨⟨toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
@[simp] theorem smul_left_apply (a : A) (α : RightBimoduleDual A E) (e : E) :
    (a • α) e = a * α e := by rfl
/-- Right `A`-action on `RightBimoduleDual A E`: `(op a • α) e = α (a • e)`. -/
instance instSMulRight [Module A E] [SMulCommClass A Aᵐᵒᵖ E] :
    SMul Aᵐᵒᵖ (RightBimoduleDual A E) where
  smul a α := ⟨{ toFun := fun e ↦ α (a.unop • e), map_add' := fun _ _ ↦ by simp [smul_add]
                 map_smul' := fun b e ↦ by simp [smul_comm a.unop b e] }⟩
instance instModuleRight [Module A E] [SMulCommClass A Aᵐᵒᵖ E] :
    Module Aᵐᵒᵖ (RightBimoduleDual A E) where
  one_smul α := ext fun e ↦ congrArg α (one_smul A e)
  mul_smul _ _ α := ext fun e ↦ congrArg α (mul_smul _ _ e)
  smul_zero _ := ext fun _ ↦ rfl; smul_add _ _ _ := ext fun _ ↦ rfl
  add_smul _ _ α := ext fun e ↦ (congrArg α (add_smul _ _ e)).trans (map_add α _ _)
  zero_smul α := ext fun e ↦ (congrArg α (zero_smul A e)).trans (map_zero α)
@[simp] theorem smul_right_apply [Module A E] [SMulCommClass A Aᵐᵒᵖ E]
    (a : A) (α : RightBimoduleDual A E) (e : E) : (op a • α) e = α (a • e) := by rfl
instance instSMulCommClassLeftRight [Module A E] [SMulCommClass A Aᵐᵒᵖ E] :
    SMulCommClass A Aᵐᵒᵖ (RightBimoduleDual A E) := ⟨fun _ _ _ ↦ ext fun _ ↦ rfl⟩
end Basic
section Group
variable {A : Type v} {E : Type w} [Ring A] [AddCommMonoid E] [Module Aᵐᵒᵖ E]
instance instNeg : Neg (RightBimoduleDual A E) := ⟨fun α ↦ ⟨-α.toLinearMap⟩⟩
instance instSub : Sub (RightBimoduleDual A E) := ⟨fun α β ↦ ⟨α.toLinearMap - β.toLinearMap⟩⟩
instance instSMulInt : SMul ℤ (RightBimoduleDual A E) := ⟨fun z α ↦ ⟨z • α.toLinearMap⟩⟩
@[simp] theorem neg_apply (α : RightBimoduleDual A E) (e : E) : (-α) e = -(α e) := by rfl
@[simp] theorem sub_apply (α β : RightBimoduleDual A E) (e : E) : (α - β) e = α e - β e := by rfl
instance instAddCommGroup : AddCommGroup (RightBimoduleDual A E) :=
  toLinearMap_injective.addCommGroup toLinearMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end Group
section BaseAlgebra
variable {k : Type u} {A : Type v} {E : Type w}
  [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid E] [Module Aᵐᵒᵖ E]
/-- Ground `k`-action on `RightBimoduleDual A E`: `(r • α) e = r • α e`. -/
instance instSMulBase : SMul k (RightBimoduleDual A E) := ⟨fun r α ↦ ⟨r • α.toLinearMap⟩⟩
@[simp] theorem smul_base_apply (r : k) (α : RightBimoduleDual A E) (e : E) :
    (r • α) e = r • α e := by rfl
instance instModuleBase : Module k (RightBimoduleDual A E) where
  one_smul _ := ext fun _ ↦ one_smul k _; mul_smul r s α := ext fun e ↦ mul_smul r s (α e)
  smul_zero _ := ext fun _ ↦ smul_zero _; smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _; zero_smul _ := ext fun _ ↦ zero_smul k _
instance instIsScalarTowerLeft : IsScalarTower k A (RightBimoduleDual A E) :=
  ⟨fun r a α ↦ ext fun e ↦ smul_mul_assoc r a (α e)⟩
instance instSMulCommClassLeftBase : SMulCommClass A k (RightBimoduleDual A E) :=
  ⟨fun a r α ↦ ext fun e ↦ mul_smul_comm r a (α e)⟩
instance instSMulCommClassRightBase [Module A E] [SMulCommClass A Aᵐᵒᵖ E] :
    SMulCommClass Aᵐᵒᵖ k (RightBimoduleDual A E) := ⟨fun _ _ _ ↦ ext fun _ ↦ rfl⟩
instance instIsScalarTowerRight [Module k E] [Module A E] [SMulCommClass A Aᵐᵒᵖ E]
    [IsScalarTower k A E] [IsScalarTower k Aᵐᵒᵖ E] :
    IsScalarTower k Aᵐᵒᵖ (RightBimoduleDual A E) :=
  ⟨fun r a α ↦ ext fun e ↦ by
    change α ((r • a.unop) • e) = r • α (a.unop • e)
    rw [smul_assoc, ← IsScalarTower.algebraMap_smul Aᵐᵒᵖ r (a.unop • e),
      MulOpposite.algebraMap_apply, α.map_smul_right, ← Algebra.commutes, ← Algebra.smul_def]⟩
end BaseAlgebra
end RightBimoduleDual
end RightDualType

section RightDualDuality
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass
  leftIsScalarTower rightIsScalarTower
section RightDualRightMod
variable {k : Type u} {A : Type v} {E : Type*} {ι : Type*}
  [CommRing k] [Ring A] [AddCommGroup E] [Module Aᵐᵒᵖ E] [Fintype ι]
/-- Reconstruction of `α : RightBimoduleDual A E` from a finite right projective dual basis `b`. -/
theorem rightDual_sum_coord_smul (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (α : RightBimoduleDual A E) :
    ∑ i : ι, α (b.vec i) • RightBimoduleDual.ofOp (b.coord i) = α := by
  ext e; rw [RightBimoduleDual.sum_apply]
  have hα := congrArg α (b.fintype_sum_coord_smul e); rw [map_sum] at hα
  simpa only [RightBimoduleDual.smul_left_apply, RightBimoduleDual.ofOp_apply,
    map_smul, MulOpposite.smul_eq_mul_unop] using hα
variable (k) in
/-- Kronecker-delta coevaluation element `δ_E = ∑ i, b.vec i ⊗_A ofOp (b.coord i) ∈ E ⊗_A E'`. -/
noncomputable def leftDualCoevElem [Algebra k A] [Module k E]
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) :
    BalancedTensorProduct k A E (RightBimoduleDual A E) :=
  ∑ i : ι, tmul k A (b.vec i) (RightBimoduleDual.ofOp (b.coord i))
/-- Definitional unfolding of `leftDualCoevElem`. -/
theorem leftDualCoevElem_def [Algebra k A] [Module k E] (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) :
    leftDualCoevElem k b =
      ∑ i : ι, tmul k A (b.vec i) (RightBimoduleDual.ofOp (b.coord i)) := by rfl
section TensorHomRight
variable [Algebra k A] {F : Type*}
  [AddCommGroup F] [Module k F] [Module Aᵐᵒᵖ F] [IsScalarTower k Aᵐᵒᵖ F]
private def rightDualTensorHomBilinear :
    F →ₗ[k] RightBimoduleDual A E →ₗ[k] (E →ₗ[Aᵐᵒᵖ] F) where
  toFun f :=
    { toFun := fun α ↦
        { toFun := fun e ↦ op (α e) • f, map_add' := fun _ _ ↦ by simp [map_add, add_smul]
          map_smul' := fun _ _ ↦ by simp [MulOpposite.smul_eq_mul_unop, mul_smul] }
      map_add' := fun _ _ ↦ by ext; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext; simp [op_smul, smul_assoc] }
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' r f := by
    ext α e; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ r f, ← smul_assoc, smul_eq_mul,
      MulOpposite.algebraMap_apply, ← op_mul, Algebra.commutes, op_mul, ← smul_eq_mul,
      smul_assoc, ← MulOpposite.algebraMap_apply, IsScalarTower.algebraMap_smul]
variable (k A E F) in
/-- Tensor–Hom isomorphism `F ⊗_A E' ≃ₗ[k] (E →ₗ[Aᵐᵒᵖ] F)` sending `f ⊗_A α ↦ (e ↦ op (α e) • f)`
with inverse `T ↦ ∑ i, T (b.vec i) ⊗_A ofOp (b.coord i)`. -/
noncomputable def rightDualTensorHomEquiv (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) :
    BalancedTensorProduct k A F (RightBimoduleDual A E) ≃ₗ[k] (E →ₗ[Aᵐᵒᵖ] F) :=
  LinearEquiv.ofLinearMap
    (lift (rightDualTensorHomBilinear (k := k)) fun a f α ↦ LinearMap.ext fun e ↦ by
      change op (α e) • (op a • f) = op (a * α e) • f; rw [← mul_smul, ← op_mul])
    { toFun := fun T ↦ ∑ i : ι, tmul k A (T (b.vec i)) (RightBimoduleDual.ofOp (b.coord i))
      map_add' := fun _ _ ↦ by simp [add_tmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
    (by
      ext T e; simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        LinearMap.sum_apply, LinearMap.id_apply, lift_tmul]
      change ∑ i : ι, op ((b.coord i e).unop) • T (b.vec i) = T e
      simpa only [op_unop, map_sum, map_smul] using congrArg T (b.fintype_sum_coord_smul e))
    (hom_ext fun f α ↦ by
      simp only [LinearMap.comp_apply, lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply]
      change ∑ i : ι, tmul k A (op (α (b.vec i)) • f) (RightBimoduleDual.ofOp (b.coord i)) =
        tmul k A f α
      rw [Finset.sum_congr rfl fun i _ ↦ balance k A (α (b.vec i)) f _,
        show ∑ i : ι, tmul k A f (α (b.vec i) • RightBimoduleDual.ofOp (b.coord i)) =
          tmul k A f (∑ i : ι, α (b.vec i) • RightBimoduleDual.ofOp (b.coord i)) by
          simp only [← mk_apply, ← map_sum], rightDual_sum_coord_smul b α])
@[simp] theorem rightDualTensorHomEquiv_tmul (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (f : F) (α : RightBimoduleDual A E) (e : E) :
    rightDualTensorHomEquiv k A E F b (tmul k A f α) e = op (α e) • f := by
  simp [rightDualTensorHomEquiv]; rfl
@[simp] theorem rightDualTensorHomEquiv_symm_apply (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (T : E →ₗ[Aᵐᵒᵖ] F) : (rightDualTensorHomEquiv k A E F b).symm T =
      ∑ i : ι, tmul k A (T (b.vec i)) (RightBimoduleDual.ofOp (b.coord i)) := by rfl
/-- `rightDualTensorHomEquiv` commutes with an outer left `A`-action on a bimodule `F`. -/
theorem rightDualTensorHomEquiv_smul_left [Module A F] [SMulCommClass A k F]
    [SMulCommClass A Aᵐᵒᵖ F] (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (a : A)
    (x : BalancedTensorProduct k A F (RightBimoduleDual A E)) (e : E) :
    rightDualTensorHomEquiv k A E F b (a • x) e =
      a • rightDualTensorHomEquiv k A E F b x e :=
  induction_on k A x (fun f α ↦ by
    simp only [smul_tmul_left, rightDualTensorHomEquiv_tmul]; exact (smul_comm a (op (α e)) f).symm)
    fun _ _ hx hy ↦ by simp [smul_add, hx, hy]
/-- `rightDualTensorHomEquiv` turns the outer right `A`-action on `E'` into left multiplication on
the argument `e : E`. -/
theorem rightDualTensorHomEquiv_smul_right [Module A E] [SMulCommClass A Aᵐᵒᵖ E]
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (a : A)
    (x : BalancedTensorProduct k A F (RightBimoduleDual A E)) (e : E) :
    rightDualTensorHomEquiv k A E F b (op a • x) e =
      rightDualTensorHomEquiv k A E F b x (a • e) :=
  induction_on k A x (fun _ _ ↦ by simp [smul_tmul_right])
    fun _ _ hx hy ↦ by simp [smul_add, hx, hy]
end TensorHomRight
end RightDualRightMod

section RightDualBimodule
variable {k : Type u} {A : Type v} {E : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [IsScalarTower k Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E]
variable (k A E) in
/-- Left-dual evaluation `ev_E^L : E' ⊗_A E → A` sending `α ⊗_A e ↦ α e`. -/
def leftDualEval [SMulCommClass Aᵐᵒᵖ k E] :
    BimoduleLinearMap k A (BalancedTensorProduct k A (RightBimoduleDual A E) E) A where
  toLinearMap := lift
    { toFun := fun α ↦
        { toFun := fun e ↦ α e, map_add' := fun e₁ e₂ ↦ map_add α e₁ e₂
          map_smul' := fun r e ↦ by
            rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul Aᵐᵒᵖ r e,
              MulOpposite.algebraMap_apply, α.map_smul_right, ← Algebra.commutes,
              ← Algebra.smul_def] }
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } fun _ _ _ ↦ rfl
  map_smul_left' a x := lift_smul_left A _ _ (fun _ _ _ ↦ rfl) a x
  map_smul_right' a x :=
    lift_smul_right Aᵐᵒᵖ _ _ (fun b α e ↦ α.map_smul_right b.unop e) (op a) x
@[simp] theorem leftDualEval_tmul [SMulCommClass Aᵐᵒᵖ k E] (α : RightBimoduleDual A E) (e : E) :
    leftDualEval k A E (tmul k A α e) = α e := by
  change (leftDualEval k A E).toLinearMap (tmul k A α e) = α e
  simp [leftDualEval]
variable {ι : Type*} [Fintype ι]
/-- `rightDualTensorHomEquiv` agrees with contracting the right factor against `leftDualEval`. -/
theorem rightDualTensorHomEquiv_apply_eq_eval [SMulCommClass Aᵐᵒᵖ k E] {F : Type*}
    [AddCommGroup F] [Module k F] [Module Aᵐᵒᵖ F] [IsScalarTower k Aᵐᵒᵖ F]
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (x : BalancedTensorProduct k A F (RightBimoduleDual A E)) (e : E) :
    rightDualTensorHomEquiv k A E F b x e =
      rid k A F (map (LinearMap.id : F →ₗ[k] F) (leftDualEval k A E).toLinearMap
        (fun _ _ ↦ rfl) (fun a y ↦ (leftDualEval k A E).map_smul_left a y)
        (assoc (tmul k A x e))) :=
  induction_on k A x (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by simp [add_tmul, hx, hy]
/-- The Kronecker delta `δ_E = leftDualCoevElem k b` is central: `a • δ_E = op a • δ_E`. -/
theorem leftDualCoevElem_central [SMulCommClass A k E] (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (a : A) : a • leftDualCoevElem k b = op a • leftDualCoevElem k b := by
  apply (rightDualTensorHomEquiv k A E E b).injective; ext e
  rw [leftDualCoevElem_def, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_tmul_left, smul_tmul_right, map_sum, LinearMap.sum_apply,
    rightDualTensorHomEquiv_tmul, RightBimoduleDual.smul_right_apply, RightBimoduleDual.ofOp_apply]
  have hL : ∑ i : ι, op (b.coord i e).unop • (a • b.vec i) = a • e := by
    rw [show (∑ i : ι, op (b.coord i e).unop • (a • b.vec i)) =
      ∑ i : ι, a • (b.coord i e • b.vec i) from Finset.sum_congr rfl fun i _ ↦ by
        rw [op_unop]; exact (smul_comm a (b.coord i e) (b.vec i)).symm, ← Finset.smul_sum,
      b.fintype_sum_coord_smul e]
  exact hL.trans (by simpa only [op_unop] using (b.fintype_sum_coord_smul (a • e)).symm)
variable [IsScalarTower k A E] [SMulCommClass A k E]
variable (k A E) in
/-- Left-dual coevaluation `coev_E^L : A → E ⊗_A E'` sending `a ↦ a • δ_E`. -/
noncomputable def leftDualCoev (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) :
    BimoduleLinearMap k A A (BalancedTensorProduct k A E (RightBimoduleDual A E)) :=
  (BimoduleLinearMap.centralEquiv k A _).symm
    ⟨leftDualCoevElem k b, (mem_centralSubmodule_iff k A _).mpr (leftDualCoevElem_central b)⟩
@[simp] theorem leftDualCoev_apply (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (a : A) :
    leftDualCoev k A E b a = a • leftDualCoevElem k b :=
  BimoduleLinearMap.centralEquiv_symm_apply k A _ _ a
variable [SMulCommClass Aᵐᵒᵖ k E]
/-- Left zig-zag identity for `(ev_E^L, coev_E^L)` on `E`. -/
theorem leftDual_zigzag_left (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (e : E) :
    rid k A E (map (LinearMap.id : E →ₗ[k] E) (leftDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
      (fun a y ↦ (leftDualEval k A E).map_smul_left a y)
      (assoc (tmul k A (leftDualCoev k A E b 1) e))) = e := by
  rw [← rightDualTensorHomEquiv_apply_eq_eval b (leftDualCoev k A E b 1) e,
    leftDualCoev_apply, one_smul, leftDualCoevElem_def]
  simpa only [map_sum, LinearMap.sum_apply, rightDualTensorHomEquiv_tmul,
    RightBimoduleDual.ofOp_apply, op_unop] using b.fintype_sum_coord_smul e
/-- Right zig-zag identity for `(ev_E^L, coev_E^L)` on `E'`. -/
theorem leftDual_zigzag_right (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (α : RightBimoduleDual A E) :
    lid k A (RightBimoduleDual A E) (map (leftDualEval k A E).toLinearMap
      (LinearMap.id : RightBimoduleDual A E →ₗ[k] RightBimoduleDual A E)
      (fun a y ↦ (leftDualEval k A E).map_smul_right a y) (fun _ _ ↦ rfl)
      (assoc.symm (tmul k A α (leftDualCoev k A E b 1)))) = α := by
  rw [leftDualCoev_apply, one_smul, leftDualCoevElem_def,
    show tmul k A α (∑ i : ι, tmul k A (b.vec i) (RightBimoduleDual.ofOp (b.coord i))) =
      ∑ i : ι, tmul k A α (tmul k A (b.vec i) (RightBimoduleDual.ofOp (b.coord i))) by
      simp only [← mk_apply, map_sum]]
  simpa only [map_sum, assoc_symm_tmul, map_tmul, LinearMap.id_apply,
    BimoduleLinearMap.coe_toLinearMap, leftDualEval_tmul, lid_tmul] using
    rightDual_sum_coord_smul b α
end RightDualBimodule
end RightDualDuality

/-! ### 4. Left dual bimodule connection and Kronecker-delta properties -/

namespace BimoduleConnection
section LeftDualConnection
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass
  leftIsScalarTower rightIsScalarTower
variable {k : Type u} {A : Type v} {Ω : Type w} {E : Type*} {ι : Type*}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [SMulCommClass A k E] [SMulCommClass Aᵐᵒᵖ k E] [SMulCommClass A Aᵐᵒᵖ E]
  {d : BimoduleDerivation k A Ω}

private noncomputable def braidingInv (nablaE : BimoduleConnection d E)
    (hσ : Function.Bijective nablaE.braiding) :
    BalancedTensorProduct k A Ω E ≃ₗ[k] BalancedTensorProduct k A E Ω :=
  (LinearEquiv.ofBijective nablaE.braiding hσ).symm
private theorem braidingInv_smul_left (nablaE : BimoduleConnection d E)
    (hσ : Function.Bijective nablaE.braiding) (a : A) (y : BalancedTensorProduct k A Ω E) :
    braidingInv nablaE hσ (a • y) = a • braidingInv nablaE hσ y := hσ.injective <| by
  have h := (LinearEquiv.ofBijective nablaE.braiding hσ).apply_symm_apply
  exact (h (a • y)).trans (by rw [nablaE.braiding_smul_left]; exact congrArg (a • ·) (h y).symm)
variable [IsScalarTower k A Ω] [IsScalarTower k Aᵐᵒᵖ E]
/-- Contraction `E' ⊗_A (Ω ⊗_A E) → Ω` given by `lid ∘ (ev_E^L ⊗ id_Ω) ∘ assoc⁻¹ ∘ (id ⊗ σ_E⁻¹)`. -/
noncomputable def leftDualContract (nablaE : BimoduleConnection d E)
    (hσ : Function.Bijective nablaE.braiding) :
    BalancedTensorProduct k A (RightBimoduleDual A E) (BalancedTensorProduct k A Ω E) →ₗ[k] Ω :=
  (lid k A Ω).toLinearMap ∘ₗ map (leftDualEval k A E).toLinearMap (LinearMap.id : Ω →ₗ[k] Ω)
    (fun a x ↦ (leftDualEval k A E).map_smul_right a x) (fun _ _ ↦ rfl) ∘ₗ
    assoc.symm.toLinearMap ∘ₗ
    map (LinearMap.id : RightBimoduleDual A E →ₗ[k] RightBimoduleDual A E)
      (braidingInv nablaE hσ).toLinearMap (fun _ _ ↦ rfl) (braidingInv_smul_left nablaE hσ)
/-- Evaluation of `leftDualContract` against an element in the image of `nablaE.braiding`. -/
@[simp] theorem leftDualContract_braiding (nablaE : BimoduleConnection d E)
    (hσ : Function.Bijective nablaE.braiding) (α : RightBimoduleDual A E) (e : E) (ω : Ω) :
    nablaE.leftDualContract hσ (tmul k A α (nablaE.braiding (tmul k A e ω))) = α e • ω := by
  have hinv : braidingInv nablaE hσ (nablaE.braiding (tmul k A e ω)) = tmul k A e ω :=
    (LinearEquiv.ofBijective nablaE.braiding hσ).symm_apply_apply _
  simp only [leftDualContract, LinearMap.comp_apply, map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, hinv, assoc_symm_tmul, BimoduleLinearMap.coe_toLinearMap,
    leftDualEval_tmul, lid_tmul]
/-- Left `A`-linearity of `BimoduleConnection.leftDualContract`. -/
theorem leftDualContract_smul_left (nablaE : BimoduleConnection d E)
    (hσ : Function.Bijective nablaE.braiding) (a : A)
    (z : BalancedTensorProduct k A (RightBimoduleDual A E) (BalancedTensorProduct k A Ω E)) :
    nablaE.leftDualContract hσ (a • z) = a • nablaE.leftDualContract hσ z :=
  induction_on k A z (fun α y ↦ by
    obtain ⟨w, rfl⟩ := hσ.surjective y
    exact induction_on k A w (fun _ _ ↦ by simp [smul_tmul_left, mul_smul])
      fun _ _ h₁ h₂ ↦ by simp only [_root_.map_add, tmul_add, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂])
    fun _ _ h₁ h₂ ↦ by simp [smul_add, h₁, h₂]
/-- Right `A`-linearity of `BimoduleConnection.leftDualContract`. -/
theorem leftDualContract_smul_right (nablaE : BimoduleConnection d E)
    (hσ : Function.Bijective nablaE.braiding) (a : A)
    (z : BalancedTensorProduct k A (RightBimoduleDual A E) (BalancedTensorProduct k A Ω E)) :
    nablaE.leftDualContract hσ (op a • z) = op a • nablaE.leftDualContract hσ z :=
  induction_on k A z (fun α y ↦ by
    obtain ⟨w, rfl⟩ := hσ.surjective y
    exact induction_on k A w (fun _ _ ↦ by
      rw [smul_tmul_right, ← nablaE.braiding_smul_right, smul_tmul_right,
        leftDualContract_braiding, leftDualContract_braiding, smul_comm])
      fun _ _ h₁ h₂ ↦ by simp only [_root_.map_add, tmul_add, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂])
    fun _ _ h₁ h₂ ↦ by simp [smul_add, h₁, h₂]
variable [IsScalarTower k Aᵐᵒᵖ Ω] [Fintype ι]
private noncomputable def leftDualBraidingHom (nablaE : BimoduleConnection d E)
    (hσ : Function.Bijective nablaE.braiding) :
    BalancedTensorProduct k A (RightBimoduleDual A E) Ω →ₗ[k] (E →ₗ[Aᵐᵒᵖ] Ω) where
  toFun x :=
    { toFun := fun e ↦ nablaE.leftDualContract hσ (assoc (tmul k A x e))
      map_add' := fun _ _ ↦ by simp [tmul_add]
      map_smul' := fun a e ↦ by
        rw [RingHom.id_apply, ← smul_tmul_right Aᵐᵒᵖ a x e, assoc_smul_right Aᵐᵒᵖ, ← op_unop a,
          nablaE.leftDualContract_smul_right hσ] }
  map_add' _ _ := by ext; simp [add_tmul]
  map_smul' _ _ := by ext; simp
private noncomputable def leftDualNablaHom (nablaE : BimoduleConnection d E)
    (hσ : Function.Bijective nablaE.braiding) : RightBimoduleDual A E →ₗ[k] (E →ₗ[Aᵐᵒᵖ] Ω) where
  toFun α :=
    { toFun := fun e ↦ d (α e) - nablaE.leftDualContract hσ (tmul k A α (nablaE e))
      map_add' := fun _ _ ↦ by simp [map_add, tmul_add]; abel
      map_smul' := fun a e ↦ by
        rw [RingHom.id_apply, ← op_unop a, RightBimoduleDual.map_smul_right,
          BimoduleDerivation.leibniz, nablaE.leibniz_right, tmul_add, _root_.map_add,
          nablaE.leftDualContract_braiding hσ, ← smul_tmul_right Aᵐᵒᵖ,
          nablaE.leftDualContract_smul_right hσ, smul_sub]; abel }
  map_add' _ _ := by ext; simp [add_tmul]; abel
  map_smul' _ _ := by ext; simp [smul_sub]
/-- Left dual bimodule connection `(E', ∇_{E'}, σ_{E'})` on `RightBimoduleDual A E` induced by
`nablaE` with bijective braiding `hσ` and finite right projective dual basis `b`. -/
noncomputable def leftDual (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (hσ : Function.Bijective nablaE.braiding) :
    BimoduleConnection d (RightBimoduleDual A E) where
  toLinearMap :=
    (rightDualTensorHomEquiv k A E Ω b).symm.toLinearMap ∘ₗ leftDualNablaHom nablaE hσ
  leibniz_left' a α := (rightDualTensorHomEquiv k A E Ω b).injective <| LinearMap.ext fun e ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.map_add,
      LinearMap.add_apply, rightDualTensorHomEquiv_tmul, rightDualTensorHomEquiv_smul_left,
      LinearEquiv.apply_symm_apply]
    change d (a * α e) - nablaE.leftDualContract hσ (tmul k A (a • α) (nablaE e)) =
      op (α e) • d a + a • (d (α e) - nablaE.leftDualContract hσ (tmul k A α (nablaE e)))
    rw [BimoduleDerivation.leibniz, ← smul_tmul_left A a α (nablaE e),
      nablaE.leftDualContract_smul_left hσ, smul_sub]; abel
  braiding :=
    (rightDualTensorHomEquiv k A E Ω b).symm.toLinearMap ∘ₗ leftDualBraidingHom nablaE hσ
  braiding_smul_left' a x := (rightDualTensorHomEquiv k A E Ω b).injective <|
    LinearMap.ext fun e ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        rightDualTensorHomEquiv_smul_left, LinearEquiv.apply_symm_apply]
      change nablaE.leftDualContract hσ (assoc (tmul k A (a • x) e)) =
        a • nablaE.leftDualContract hσ (assoc (tmul k A x e))
      rw [← smul_tmul_left A a x e, assoc_smul_left A, nablaE.leftDualContract_smul_left hσ]
  braiding_smul_right' a x := (rightDualTensorHomEquiv k A E Ω b).injective <|
    LinearMap.ext fun e ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        rightDualTensorHomEquiv_smul_right, LinearEquiv.apply_symm_apply]
      exact congrArg (nablaE.leftDualContract hσ ∘ assoc) (balance k A a x e)
  leibniz_right' a α := (rightDualTensorHomEquiv k A E Ω b).injective <| LinearMap.ext fun e ↦ by
    change rightDualTensorHomEquiv k A E Ω b
      ((rightDualTensorHomEquiv k A E Ω b).symm (leftDualNablaHom nablaE hσ (op a • α))) e =
      rightDualTensorHomEquiv k A E Ω b
        ((rightDualTensorHomEquiv k A E Ω b).symm
            (leftDualBraidingHom nablaE hσ (tmul k A α (d a))) +
          op a • (rightDualTensorHomEquiv k A E Ω b).symm (leftDualNablaHom nablaE hσ α)) e
    simp only [_root_.map_add, LinearMap.add_apply, rightDualTensorHomEquiv_smul_right,
      LinearEquiv.apply_symm_apply]
    change d (α (a • e)) - nablaE.leftDualContract hσ (tmul k A (op a • α) (nablaE e)) =
      nablaE.leftDualContract hσ (assoc (tmul k A (tmul k A α (d a)) e)) +
        (d (α (a • e)) - nablaE.leftDualContract hσ (tmul k A α (nablaE.toLeftConnection (a • e))))
    rw [assoc_tmul, balance k A a α (nablaE e), nablaE.toLeftConnection.leibniz_left a e,
      tmul_add, _root_.map_add]; abel
/-- Explicit dual-basis formula for `BimoduleConnection.leftDual`. -/
theorem leftDual_apply (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (hσ : Function.Bijective nablaE.braiding)
    (α : RightBimoduleDual A E) : nablaE.leftDual b hσ α = ∑ i : ι, tmul k A
      (d (α (b.vec i)) - nablaE.leftDualContract hσ (tmul k A α (nablaE (b.vec i))))
      (RightBimoduleDual.ofOp (b.coord i)) := by rfl
/-- Explicit dual-basis formula for the braiding of `BimoduleConnection.leftDual`. -/
theorem leftDual_braiding_tmul (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (hσ : Function.Bijective nablaE.braiding)
    (α : RightBimoduleDual A E) (ξ : Ω) : (nablaE.leftDual b hσ).braiding (tmul k A α ξ) =
      ∑ i : ι, tmul k A (nablaE.leftDualContract hσ (tmul k A α (tmul k A ξ (b.vec i))))
        (RightBimoduleDual.ofOp (b.coord i)) := by
  change ∑ i : ι, tmul k A (nablaE.leftDualContract hσ (assoc (tmul k A (tmul k A α ξ) (b.vec i))))
    (RightBimoduleDual.ofOp (b.coord i)) = _; simp only [assoc_tmul]
/-- Characterization of `BimoduleConnection.leftDual` via `rightDualTensorHomEquiv`. -/
@[simp] theorem rightDualTensorHomEquiv_leftDual
    (nablaE : BimoduleConnection d E) (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (hσ : Function.Bijective nablaE.braiding) (α : RightBimoduleDual A E) (e : E) :
    rightDualTensorHomEquiv k A E Ω b (nablaE.leftDual b hσ α) e =
      d (α e) - nablaE.leftDualContract hσ (tmul k A α (nablaE e)) :=
  congrFun (congrArg DFunLike.coe
    ((rightDualTensorHomEquiv k A E Ω b).apply_symm_apply (leftDualNablaHom nablaE hσ α))) e
/-- Characterization of `(nablaE.leftDual b hσ).braiding` via `rightDualTensorHomEquiv`. -/
@[simp] theorem rightDualTensorHomEquiv_leftDual_braiding
    (nablaE : BimoduleConnection d E) (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (hσ : Function.Bijective nablaE.braiding) (α : RightBimoduleDual A E) (ξ : Ω) (e : E) :
    rightDualTensorHomEquiv k A E Ω b ((nablaE.leftDual b hσ).braiding (tmul k A α ξ)) e =
      nablaE.leftDualContract hσ (tmul k A α (tmul k A ξ e)) := by
  have h := congrFun (congrArg DFunLike.coe ((rightDualTensorHomEquiv k A E Ω b).apply_symm_apply
    (leftDualBraidingHom nablaE hσ (tmul k A α ξ)))) e
  exact h.trans (congrArg (nablaE.leftDualContract hσ) (assoc_tmul _ _ _))
private theorem rid_eval_leftDual_braidingRight (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (hσ : Function.Bijective nablaE.braiding)
    (α : RightBimoduleDual A E) (y : BalancedTensorProduct k A Ω E) :
    rid k A Ω (map (LinearMap.id : Ω →ₗ[k] Ω) (leftDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
      (fun a z ↦ (leftDualEval k A E).map_smul_left a z)
      ((nablaE.leftDual b hσ).braidingRight E (tmul k A α y))) =
      nablaE.leftDualContract hσ (tmul k A α y) :=
  induction_on k A y (fun _ _ ↦ by
    rw [braidingRight_tmul, ← rightDualTensorHomEquiv_apply_eq_eval b,
      nablaE.rightDualTensorHomEquiv_leftDual_braiding b hσ])
    fun _ _ h₁ h₂ ↦ by simp only [tmul_add, _root_.map_add, h₁, h₂]
/-- Left-dual evaluation `ev_E^L : E' ⊗_A E → A` is preserved by `(∇_{E'} ⊗ ∇_E)` and
`BimoduleConnection.regular d`. -/
theorem leftDual_preserves_eval (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (hσ : Function.Bijective nablaE.braiding)
    (x : BalancedTensorProduct k A (RightBimoduleDual A E) E) :
    regular d (leftDualEval k A E x) =
      map (LinearMap.id : Ω →ₗ[k] Ω) (leftDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
        (fun a z ↦ (leftDualEval k A E).map_smul_left a z)
        (((nablaE.leftDual b hσ).tensor nablaE) x) :=
  induction_on k A x (fun α e ↦ (rid k A Ω).injective <| by
    rw [leftDualEval_tmul, regular_apply, rid_tmul, op_one, one_smul, tensor_tmul, _root_.map_add,
      _root_.map_add, ← rightDualTensorHomEquiv_apply_eq_eval b,
      nablaE.rightDualTensorHomEquiv_leftDual b hσ α e,
      rid_eval_leftDual_braidingRight nablaE b hσ α (nablaE e), sub_add_cancel])
    fun _ _ hx hy ↦ by simp only [_root_.map_add, hx, hy]
/-- For surjective `d`, `BimoduleConnection.leftDual nablaE b hσ` is the unique bimodule connection
on `RightBimoduleDual A E` preserving `ev_E^L : E' ⊗_A E → A`. -/
theorem leftDual_unique (hd : d.IsSurjective) (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (hσ : Function.Bijective nablaE.braiding)
    (nabla' : BimoduleConnection d (RightBimoduleDual A E))
    (hev : ∀ x : BalancedTensorProduct k A (RightBimoduleDual A E) E,
      regular d (leftDualEval k A E x) =
        map (LinearMap.id : Ω →ₗ[k] Ω) (leftDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
          (fun a z ↦ (leftDualEval k A E).map_smul_left a z) ((nabla'.tensor nablaE) x)) :
    nabla' = nablaE.leftDual b hσ := by
  have hinter := braiding_intertwines_of_hom hd (nablaE := nabla'.tensor nablaE)
    (nablaF := regular d) (leftDualEval k A E) hev
  have hbraidRight : ∀ (α : RightBimoduleDual A E) (y : BalancedTensorProduct k A Ω E),
      rid k A Ω (map (LinearMap.id : Ω →ₗ[k] Ω) (leftDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
        (fun a z ↦ (leftDualEval k A E).map_smul_left a z)
        (nabla'.braidingRight E (tmul k A α y))) = nablaE.leftDualContract hσ (tmul k A α y) := by
    intro α y; obtain ⟨z, rfl⟩ := hσ.surjective y
    exact induction_on k A z (fun e ω ↦ by
      have hpt := congrArg (rid k A Ω) (LinearMap.congr_fun hinter (tmul k A (tmul k A α e) ω))
      simpa only [LinearMap.comp_apply, tensor_braiding_tmul, map_tmul, LinearMap.id_apply,
        BimoduleLinearMap.coe_toLinearMap, leftDualEval_tmul, regular_braiding_tmul, rid_tmul,
        op_one, one_smul, nablaE.leftDualContract_braiding hσ] using hpt)
      fun _ _ h₁ h₂ ↦ by simp only [_root_.map_add, tmul_add, h₁, h₂]
  have hbraid : nabla'.braiding = (nablaE.leftDual b hσ).braiding := hom_ext fun α ξ ↦
    (rightDualTensorHomEquiv k A E Ω b).injective <| LinearMap.ext fun e ↦ by
      rw [rightDualTensorHomEquiv_apply_eq_eval b,
        nablaE.rightDualTensorHomEquiv_leftDual_braiding b hσ]
      simpa only [braidingRight_tmul] using hbraidRight α (tmul k A ξ e)
  refine BimoduleConnection.ext (LeftConnection.ext fun α ↦
    (rightDualTensorHomEquiv k A E Ω b).injective <| LinearMap.ext fun e ↦ ?_) hbraid
  have hpt := congrArg (rid k A Ω) (hev (tmul k A α e))
  rw [leftDualEval_tmul, regular_apply, rid_tmul, op_one, one_smul, tensor_tmul, _root_.map_add,
    _root_.map_add, ← rightDualTensorHomEquiv_apply_eq_eval b, hbraidRight α (nablaE e)] at hpt
  rw [nablaE.rightDualTensorHomEquiv_leftDual b hσ α e]; exact eq_sub_of_add_eq hpt.symm
omit [IsScalarTower k A Ω] in
private theorem rightDualTensorHomEquiv_braidingRight_leftDual (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (v : E)
    (y : BalancedTensorProduct k A Ω (RightBimoduleDual A E)) (e : E) :
    rightDualTensorHomEquiv k A E (BalancedTensorProduct k A Ω E) b
      (assoc.symm (nablaE.braidingRight (RightBimoduleDual A E) (tmul k A v y))) e =
      nablaE.braiding (tmul k A v (rightDualTensorHomEquiv k A E Ω b y e)) :=
  induction_on k A y (fun ω α ↦ by
    rw [braidingRight_tmul, LinearEquiv.symm_apply_apply, rightDualTensorHomEquiv_tmul,
      rightDualTensorHomEquiv_tmul, ← smul_tmul_right Aᵐᵒᵖ (op (α e)) v ω,
      nablaE.braiding_smul_right])
    fun _ _ h₁ h₂ ↦ by simp only [tmul_add, _root_.map_add, LinearMap.add_apply, h₁, h₂]
omit [IsScalarTower k Aᵐᵒᵖ Ω] in
private theorem sum_vec_leftDualContract_eq_braidingInv (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (hσ : Function.Bijective nablaE.braiding)
    (y : BalancedTensorProduct k A Ω E) : ∑ i : ι, tmul k A (b.vec i)
      (nablaE.leftDualContract hσ (tmul k A (RightBimoduleDual.ofOp (b.coord i)) y)) =
      braidingInv nablaE hσ y := by
  obtain ⟨z, rfl⟩ := hσ.surjective y
  rw [show braidingInv nablaE hσ (nablaE.braiding z) = z from
    (LinearEquiv.ofBijective nablaE.braiding hσ).symm_apply_apply z]
  exact induction_on k A z (fun f η ↦ by
    simp only [nablaE.leftDualContract_braiding hσ, RightBimoduleDual.ofOp_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ (balance k A (b.coord i f).unop (b.vec i) η).symm,
      show ∑ i : ι, tmul k A (op (b.coord i f).unop • b.vec i) η =
        tmul k A (∑ i : ι, b.coord i f • b.vec i) η by
        simp only [op_unop, ← mk_apply, ← LinearMap.sum_apply, ← map_sum],
      b.fintype_sum_coord_smul f])
    fun _ _ h₁ h₂ ↦ by simp only [_root_.map_add, tmul_add, Finset.sum_add_distrib, h₁, h₂]
/-- The tensor-product connection `∇_{E ⊗ E'}` annihilates `δ_E = leftDualCoevElem k b`. -/
theorem leftDualCoevElem_tensor_nabla_eq_zero (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E) (hσ : Function.Bijective nablaE.braiding) :
    (nablaE.tensor (nablaE.leftDual b hσ)) (leftDualCoevElem k b) = 0 := by
  apply assoc.symm.injective; rw [_root_.map_zero]
  apply (rightDualTensorHomEquiv k A E (BalancedTensorProduct k A Ω E) b).injective
  rw [_root_.map_zero]; ext e; rw [LinearMap.zero_apply, leftDualCoevElem_def]; dsimp only
  rw [map_sum (nablaE.tensor (nablaE.leftDual b hσ)).toLeftConnection, map_sum, map_sum,
    LinearMap.sum_apply]
  simp_rw [show ∀ i : ι, rightDualTensorHomEquiv k A E (BalancedTensorProduct k A Ω E) b
      (assoc.symm ((nablaE.tensor (nablaE.leftDual b hσ))
        (tmul k A (b.vec i) (RightBimoduleDual.ofOp (b.coord i))))) e =
      nablaE (b.coord i e • b.vec i) - nablaE.braiding (tmul k A (b.vec i)
        (nablaE.leftDualContract hσ (tmul k A (RightBimoduleDual.ofOp (b.coord i)) (nablaE e))))
    from fun i ↦ by
      rw [tensor_tmul, _root_.map_add, LinearEquiv.symm_apply_apply, _root_.map_add,
        LinearMap.add_apply, rightDualTensorHomEquiv_tmul,
        rightDualTensorHomEquiv_braidingRight_leftDual nablaE b,
        nablaE.rightDualTensorHomEquiv_leftDual b hσ, RightBimoduleDual.ofOp_apply,
        ← mk_apply, map_sub, mk_apply, mk_apply, _root_.map_sub]
      have hleib := nablaE.leibniz_right (b.coord i e).unop (b.vec i)
      rw [op_unop] at hleib ⊢; rw [hleib]; abel]
  rw [Finset.sum_sub_distrib, ← map_sum nablaE.toLeftConnection, b.fintype_sum_coord_smul e,
    ← map_sum, sum_vec_leftDualContract_eq_braidingInv nablaE b hσ (nablaE e)]
  exact sub_eq_zero.mpr ((LinearEquiv.ofBijective nablaE.braiding hσ).apply_symm_apply _).symm
/-- For surjective `d`, `σ_{E ⊗ E'}(δ_E ⊗_A ξ) = ξ ⊗_A δ_E` for every 1-form `ξ : Ω`. -/
theorem leftDualCoevElem_tensor_braiding (hd : d.IsSurjective)
    (nablaE : BimoduleConnection d E) (b : Module.ProjectiveDualBasis ι Aᵐᵒᵖ E)
    (hσ : Function.Bijective nablaE.braiding) (ξ : Ω) :
    (nablaE.tensor (nablaE.leftDual b hσ)).braiding (tmul k A (leftDualCoevElem k b) ξ) =
      tmul k A ξ (leftDualCoevElem k b) := by
  induction ξ using hd.induction_on with
  | h0 => simp
  | hd_mem a =>
    let nablaT := nablaE.tensor (nablaE.leftDual b hσ)
    have h0 : nablaT.toLeftConnection (leftDualCoevElem k b) = 0 :=
      nablaE.leftDualCoevElem_tensor_nabla_eq_zero b hσ
    have hL := nablaT.toLeftConnection.leibniz_left a (leftDualCoevElem k b)
    have hR := nablaT.leibniz_right a (leftDualCoevElem k b); dsimp only at hL hR
    rw [h0, smul_zero, add_zero] at hL hR; rw [← hR, ← leftDualCoevElem_central b a, hL]
  | hadd _ _ hx hy => rw [tmul_add, _root_.map_add, hx, hy, add_tmul]
  | hsmul a x hx =>
    rw [← balance k A a (leftDualCoevElem k b) x, ← leftDualCoevElem_central b a,
      ← smul_tmul_left A a (leftDualCoevElem k b) x,
      (nablaE.tensor (nablaE.leftDual b hσ)).braiding_smul_left a, hx, smul_tmul_left]
end LeftDualConnection
end BimoduleConnection

/-! ### 5. Left-linear dual `E° = _A Hom(E, A)` and right-dual connection -/
section LeftDualType
/-- Left-linear bimodule dual `E° = _A Hom(E, A)`, wrapping `E →ₗ[A] A` with bimodule actions
`(a • α) e = α (op a • e)` and `(op a • α) e = α e * a`. -/
structure LeftBimoduleDual (A : Type v) (E : Type w)
    [Semiring A] [AddCommMonoid E] [Module A E] where
  /-- Underlying left `A`-linear functional `E →ₗ[A] A`. -/
  toLinearMap : E →ₗ[A] A
namespace LeftBimoduleDual
section Basic
variable {A : Type v} {E : Type w} [Semiring A] [AddCommMonoid E] [Module A E]
/-- Wrap a left `A`-linear functional `E →ₗ[A] A` in `LeftBimoduleDual A E`. -/
def of (α : E →ₗ[A] A) : LeftBimoduleDual A E := ⟨α⟩
theorem toLinearMap_injective : Function.Injective (toLinearMap (A := A) (E := E)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h
instance instFunLike : FunLike (LeftBimoduleDual A E) E A where
  coe α := α.toLinearMap; coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congrFun h))
instance instLinearMapClass : LinearMapClass (LeftBimoduleDual A E) A E A where
  map_add α := α.toLinearMap.map_add; map_smulₛₗ α := α.toLinearMap.map_smul
/-- Two left bimodule dual elements are equal if they agree on all elements of `E`. -/
@[ext] theorem ext {α β : LeftBimoduleDual A E} (h : ∀ e, α e = β e) : α = β := DFunLike.ext α β h
@[simp] theorem of_toLinearMap (α : E →ₗ[A] A) : (of α).toLinearMap = α := by rfl
@[simp] theorem of_apply (α : E →ₗ[A] A) (e : E) : of α e = α e := by rfl
@[simp] theorem coe_toLinearMap (α : LeftBimoduleDual A E) : ⇑α.toLinearMap = α := by rfl
theorem map_smul_left (α : LeftBimoduleDual A E) (a : A) (e : E) :
    α (a • e) = a * α e := α.toLinearMap.map_smul a e
instance instZero : Zero (LeftBimoduleDual A E) := ⟨⟨0⟩⟩
instance instAdd : Add (LeftBimoduleDual A E) := ⟨fun α β ↦ ⟨α.toLinearMap + β.toLinearMap⟩⟩
instance instSMulNat : SMul ℕ (LeftBimoduleDual A E) := ⟨fun n α ↦ ⟨n • α.toLinearMap⟩⟩
@[simp] theorem zero_apply (e : E) : (0 : LeftBimoduleDual A E) e = 0 := by rfl
@[simp] theorem add_apply (α β : LeftBimoduleDual A E) (e : E) : (α + β) e = α e + β e := by rfl
instance instAddCommMonoid : AddCommMonoid (LeftBimoduleDual A E) :=
  toLinearMap_injective.addCommMonoid toLinearMap rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → LeftBimoduleDual A E) (e : E) :
    (∑ i ∈ s, f i) e = ∑ i ∈ s, f i e := by
  classical exact Finset.induction_on s (by simp) fun i s hi ih ↦ by simp [Finset.sum_insert hi, ih]
/-- Left `A`-action on `LeftBimoduleDual A E`: `(a • α) e = α (op a • e)`. -/
instance instSMulLeft [Module Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E] :
    SMul A (LeftBimoduleDual A E) where
  smul a α := ⟨{ toFun := fun e ↦ α (op a • e), map_add' := fun _ _ ↦ by simp [smul_add]
                 map_smul' := fun b e ↦ by simp [← smul_comm b (op a) e] }⟩
instance instModuleLeft [Module Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E] :
    Module A (LeftBimoduleDual A E) where
  one_smul α := ext fun e ↦ by change α (op (1 : A) • e) = α e; rw [op_one, one_smul]
  mul_smul a b α := ext fun e ↦ by
    change α (op (a * b) • e) = α (op b • (op a • e)); rw [op_mul, mul_smul]
  smul_zero _ := ext fun _ ↦ rfl; smul_add _ _ _ := ext fun _ ↦ rfl
  add_smul a b α := ext fun e ↦ by
    change α (op (a + b) • e) = α (op a • e) + α (op b • e); rw [op_add, add_smul, map_add]
  zero_smul α := ext fun e ↦ by change α (op (0 : A) • e) = 0; rw [op_zero, zero_smul, map_zero]
@[simp] theorem smul_left_apply [Module Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E]
    (a : A) (α : LeftBimoduleDual A E) (e : E) : (a • α) e = α (op a • e) := by rfl
/-- Right `A`-action on `LeftBimoduleDual A E`: `(op a • α) e = α e * a`. -/
instance instSMulRight : SMul Aᵐᵒᵖ (LeftBimoduleDual A E) := ⟨fun a α ↦ ⟨a • α.toLinearMap⟩⟩
instance instModuleRight : Module Aᵐᵒᵖ (LeftBimoduleDual A E) :=
  toLinearMap_injective.module Aᵐᵒᵖ ⟨⟨toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
@[simp] theorem smul_right_apply (a : A) (α : LeftBimoduleDual A E) (e : E) :
    (op a • α) e = α e * a := by rfl
instance instSMulCommClassLeftRight [Module Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E] :
    SMulCommClass A Aᵐᵒᵖ (LeftBimoduleDual A E) := ⟨fun _ _ _ ↦ ext fun _ ↦ rfl⟩
end Basic
section Group
variable {A : Type v} {E : Type w} [Ring A] [AddCommMonoid E] [Module A E]
instance instNeg : Neg (LeftBimoduleDual A E) := ⟨fun α ↦ ⟨-α.toLinearMap⟩⟩
instance instSub : Sub (LeftBimoduleDual A E) := ⟨fun α β ↦ ⟨α.toLinearMap - β.toLinearMap⟩⟩
instance instSMulInt : SMul ℤ (LeftBimoduleDual A E) := ⟨fun z α ↦ ⟨z • α.toLinearMap⟩⟩
@[simp] theorem neg_apply (α : LeftBimoduleDual A E) (e : E) : (-α) e = -(α e) := by rfl
@[simp] theorem sub_apply (α β : LeftBimoduleDual A E) (e : E) : (α - β) e = α e - β e := by rfl
instance instAddCommGroup : AddCommGroup (LeftBimoduleDual A E) :=
  toLinearMap_injective.addCommGroup toLinearMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end Group
section BaseAlgebra
variable {k : Type u} {A : Type v} {E : Type w}
  [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid E] [Module A E]
/-- Ground `k`-action on `LeftBimoduleDual A E`: `(r • α) e = r • α e`. -/
instance instSMulBase : SMul k (LeftBimoduleDual A E) := ⟨fun r α ↦ ⟨r • α.toLinearMap⟩⟩
@[simp] theorem smul_base_apply (r : k) (α : LeftBimoduleDual A E) (e : E) :
    (r • α) e = r • α e := by rfl
instance instModuleBase : Module k (LeftBimoduleDual A E) where
  one_smul _ := ext fun _ ↦ one_smul k _; mul_smul r s α := ext fun e ↦ mul_smul r s (α e)
  smul_zero _ := ext fun _ ↦ smul_zero _; smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _; zero_smul _ := ext fun _ ↦ zero_smul k _
instance instIsScalarTowerRight : IsScalarTower k Aᵐᵒᵖ (LeftBimoduleDual A E) :=
  ⟨fun r a α ↦ ext fun e ↦ mul_smul_comm r (α e) a.unop⟩
instance instSMulCommClassRightBase : SMulCommClass Aᵐᵒᵖ k (LeftBimoduleDual A E) :=
  ⟨fun a r α ↦ ext fun e ↦ smul_mul_assoc r (α e) a.unop⟩
instance instSMulCommClassLeftBase [Module Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E] :
    SMulCommClass A k (LeftBimoduleDual A E) := ⟨fun _ _ _ ↦ ext fun _ ↦ rfl⟩
instance instIsScalarTowerLeft [Module k E] [Module Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E]
    [IsScalarTower k A E] [IsScalarTower k Aᵐᵒᵖ E] :
    IsScalarTower k A (LeftBimoduleDual A E) :=
  ⟨fun r a α ↦ ext fun e ↦ by
    change α (op (r • a) • e) = r • α (op a • e)
    rw [op_smul, smul_assoc, ← IsScalarTower.algebraMap_smul A r (op a • e),
      α.map_smul_left, ← Algebra.smul_def]⟩
end BaseAlgebra
end LeftBimoduleDual
end LeftDualType

section LeftDualDuality
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass
  leftIsScalarTower rightIsScalarTower
section LeftDualLeftMod
variable {k : Type u} {A : Type v} {E : Type*} {ι : Type*}
  [CommRing k] [Ring A] [AddCommGroup E] [Module A E] [Fintype ι]
/-- Reconstruction of `α : LeftBimoduleDual A E` from a finite left projective dual basis `b`. -/
theorem leftDual_sum_coord_smul (b : Module.ProjectiveDualBasis ι A E) (α : LeftBimoduleDual A E) :
    ∑ i : ι, op (α (b.vec i)) • LeftBimoduleDual.of (b.coord i) = α := by
  ext e; rw [LeftBimoduleDual.sum_apply]
  have hα := congrArg α (b.fintype_sum_coord_smul e); rw [map_sum] at hα
  simpa only [LeftBimoduleDual.smul_right_apply, LeftBimoduleDual.of_apply,
    LeftBimoduleDual.map_smul_left] using hα
variable (k) in
/-- Right-dual coevaluation element `∑ i, of (b.coord i) ⊗_A b.vec i ∈ E° ⊗_A E`. -/
noncomputable def rightDualCoevElem [Algebra k A] [Module k E]
    (b : Module.ProjectiveDualBasis ι A E) :
    BalancedTensorProduct k A (LeftBimoduleDual A E) E :=
  ∑ i : ι, tmul k A (LeftBimoduleDual.of (b.coord i)) (b.vec i)
/-- Definitional unfolding of `rightDualCoevElem`. -/
theorem rightDualCoevElem_def [Algebra k A] [Module k E] (b : Module.ProjectiveDualBasis ι A E) :
    rightDualCoevElem k b = ∑ i : ι, tmul k A (LeftBimoduleDual.of (b.coord i)) (b.vec i) := by rfl
section TensorHomLeft
variable [Algebra k A] {F : Type*}
  [AddCommGroup F] [Module k F] [Module A F] [IsScalarTower k A F]
private def leftDualTensorHomBilinear : LeftBimoduleDual A E →ₗ[k] F →ₗ[k] (E →ₗ[A] F) where
  toFun α :=
    { toFun := fun f ↦
        { toFun := fun e ↦ α e • f, map_add' := fun _ _ ↦ by simp [map_add, add_smul]
          map_smul' := fun _ _ ↦ by simp [mul_smul] }
      map_add' := fun _ _ ↦ by ext; simp [smul_add]
      map_smul' := fun r f ↦ by
        ext e; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [← IsScalarTower.algebraMap_smul A r f, ← smul_assoc, smul_eq_mul,
          ← Algebra.commutes r (α e), ← smul_eq_mul, smul_assoc,
          IsScalarTower.algebraMap_smul A r (α e • f)] }
  map_add' _ _ := by ext; simp [add_smul]
  map_smul' _ _ := by ext; simp [smul_assoc]
variable (k A E F) in
/-- Tensor–Hom isomorphism `E° ⊗_A F ≃ₗ[k] (E →ₗ[A] F)` sending `α ⊗_A f ↦ (e ↦ α e • f)`
with inverse `T ↦ ∑ i, of (b.coord i) ⊗_A T (b.vec i)`. -/
noncomputable def leftDualTensorHomEquiv (b : Module.ProjectiveDualBasis ι A E) :
    BalancedTensorProduct k A (LeftBimoduleDual A E) F ≃ₗ[k] (E →ₗ[A] F) :=
  LinearEquiv.ofLinearMap
    (lift (leftDualTensorHomBilinear (k := k)) fun a α f ↦ LinearMap.ext fun e ↦ by
      change (α e * a) • f = α e • (a • f); rw [mul_smul])
    { toFun := fun T ↦ ∑ i : ι, tmul k A (LeftBimoduleDual.of (b.coord i)) (T (b.vec i))
      map_add' := fun _ _ ↦ by simp [tmul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
    (by
      ext T e; simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        LinearMap.sum_apply, LinearMap.id_apply, lift_tmul]
      change ∑ i : ι, b.coord i e • T (b.vec i) = T e
      simpa only [map_sum, map_smul] using congrArg T (b.fintype_sum_coord_smul e))
    (hom_ext fun α f ↦ by
      simp only [LinearMap.comp_apply, lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply]
      change ∑ i : ι, tmul k A (LeftBimoduleDual.of (b.coord i)) (α (b.vec i) • f) = tmul k A α f
      rw [Finset.sum_congr rfl fun i _ ↦ (balance k A (α (b.vec i)) _ f).symm,
        show ∑ i : ι, tmul k A (op (α (b.vec i)) • LeftBimoduleDual.of (b.coord i)) f =
          tmul k A (∑ i : ι, op (α (b.vec i)) • LeftBimoduleDual.of (b.coord i)) f by
          simp only [← mk_apply, ← LinearMap.sum_apply, ← map_sum], leftDual_sum_coord_smul b α])
@[simp] theorem leftDualTensorHomEquiv_tmul (b : Module.ProjectiveDualBasis ι A E)
    (α : LeftBimoduleDual A E) (f : F) (e : E) :
    leftDualTensorHomEquiv k A E F b (tmul k A α f) e = α e • f := by
  simp [leftDualTensorHomEquiv]; rfl
@[simp] theorem leftDualTensorHomEquiv_symm_apply (b : Module.ProjectiveDualBasis ι A E)
    (T : E →ₗ[A] F) : (leftDualTensorHomEquiv k A E F b).symm T =
      ∑ i : ι, tmul k A (LeftBimoduleDual.of (b.coord i)) (T (b.vec i)) := by rfl
/-- `leftDualTensorHomEquiv` commutes with an outer right `A`-action on a bimodule `F`. -/
theorem leftDualTensorHomEquiv_smul_right [Module Aᵐᵒᵖ F] [SMulCommClass Aᵐᵒᵖ k F]
    [SMulCommClass A Aᵐᵒᵖ F] (b : Module.ProjectiveDualBasis ι A E) (a : A)
    (x : BalancedTensorProduct k A (LeftBimoduleDual A E) F) (e : E) :
    leftDualTensorHomEquiv k A E F b (op a • x) e =
      op a • leftDualTensorHomEquiv k A E F b x e :=
  induction_on k A x (fun α f ↦ by
    simp only [smul_tmul_right, leftDualTensorHomEquiv_tmul]; exact smul_comm (α e) _ f)
    fun _ _ hx hy ↦ by simp [smul_add, hx, hy]
/-- `leftDualTensorHomEquiv` turns the outer left `A`-action on `E°` into right multiplication on
the argument `e : E`. -/
theorem leftDualTensorHomEquiv_smul_left [Module Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E]
    (b : Module.ProjectiveDualBasis ι A E) (a : A)
    (x : BalancedTensorProduct k A (LeftBimoduleDual A E) F) (e : E) :
    leftDualTensorHomEquiv k A E F b (a • x) e =
      leftDualTensorHomEquiv k A E F b x (op a • e) :=
  induction_on k A x (fun _ _ ↦ by simp [smul_tmul_left])
    fun _ _ hx hy ↦ by simp [smul_add, hx, hy]
end TensorHomLeft
end LeftDualLeftMod

section LeftDualBimodule
variable {k : Type u} {A : Type v} {E : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [IsScalarTower k A E] [SMulCommClass A Aᵐᵒᵖ E]
variable (k A E) in
/-- Right-dual evaluation `ev_E^R : E ⊗_A E° → A` sending `e ⊗_A α ↦ α e`. -/
def rightDualEval [SMulCommClass A k E] :
    BimoduleLinearMap k A (BalancedTensorProduct k A E (LeftBimoduleDual A E)) A where
  toLinearMap := lift
    { toFun := fun e ↦ { toFun := fun α ↦ α e, map_add' := fun _ _ ↦ rfl
                         map_smul' := fun _ _ ↦ rfl }
      map_add' := fun _ _ ↦ by ext; simp [map_add]
      map_smul' := fun r e ↦ by
        ext α; change α (r • e) = r • α e
        rw [← IsScalarTower.algebraMap_smul A r e, α.map_smul_left, ← Algebra.smul_def] }
    fun _ _ _ ↦ rfl
  map_smul_left' a x := lift_smul_left A _ _ (fun b e α ↦ α.map_smul_left b e) a x
  map_smul_right' a x := lift_smul_right Aᵐᵒᵖ _ _ (fun _ _ _ ↦ rfl) (op a) x
@[simp] theorem rightDualEval_tmul [SMulCommClass A k E] (e : E) (α : LeftBimoduleDual A E) :
    rightDualEval k A E (tmul k A e α) = α e := by
  change (rightDualEval k A E).toLinearMap (tmul k A e α) = α e
  simp [rightDualEval]
variable {ι : Type*} [Fintype ι]
/-- `leftDualTensorHomEquiv` agrees with contracting the left factor against `rightDualEval`. -/
theorem leftDualTensorHomEquiv_apply_eq_eval [SMulCommClass A k E] {F : Type*} [AddCommGroup F]
    [Module k F] [Module A F] [IsScalarTower k A F] (b : Module.ProjectiveDualBasis ι A E)
    (x : BalancedTensorProduct k A (LeftBimoduleDual A E) F) (e : E) :
    leftDualTensorHomEquiv k A E F b x e =
      lid k A F (map (rightDualEval k A E).toLinearMap (LinearMap.id : F →ₗ[k] F)
        (fun a y ↦ (rightDualEval k A E).map_smul_right a y) (fun _ _ ↦ rfl)
        (assoc.symm (tmul k A e x))) :=
  induction_on k A x (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by simp [tmul_add, hx, hy]
/-- The right-dual coevaluation element is central: `a • c = op a • c`. -/
theorem rightDualCoevElem_central [SMulCommClass Aᵐᵒᵖ k E] (b : Module.ProjectiveDualBasis ι A E)
    (a : A) : a • rightDualCoevElem k b = op a • rightDualCoevElem k b := by
  apply (leftDualTensorHomEquiv k A E E b).injective; ext e
  rw [rightDualCoevElem_def, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_tmul_left, smul_tmul_right, map_sum, LinearMap.sum_apply,
    leftDualTensorHomEquiv_tmul, LeftBimoduleDual.smul_left_apply, LeftBimoduleDual.of_apply]
  have hR : ∑ i : ι, b.coord i e • (op a • b.vec i) = op a • e := by
    rw [Finset.sum_congr rfl fun i _ ↦ smul_comm (b.coord i e) (op a) (b.vec i),
      ← Finset.smul_sum, b.fintype_sum_coord_smul e]
  exact (b.fintype_sum_coord_smul (op a • e)).trans hR.symm
variable [IsScalarTower k Aᵐᵒᵖ E] [SMulCommClass Aᵐᵒᵖ k E]
variable (k A E) in
/-- Right-dual coevaluation `coev_E^R : A → E° ⊗_A E` sending `a ↦ a • rightDualCoevElem k b`. -/
noncomputable def rightDualCoev (b : Module.ProjectiveDualBasis ι A E) :
    BimoduleLinearMap k A A (BalancedTensorProduct k A (LeftBimoduleDual A E) E) :=
  (BimoduleLinearMap.centralEquiv k A _).symm
    ⟨rightDualCoevElem k b, (mem_centralSubmodule_iff k A _).mpr (rightDualCoevElem_central b)⟩
@[simp] theorem rightDualCoev_apply (b : Module.ProjectiveDualBasis ι A E) (a : A) :
    rightDualCoev k A E b a = a • rightDualCoevElem k b :=
  BimoduleLinearMap.centralEquiv_symm_apply k A _ _ a
variable [SMulCommClass A k E]
/-- Left zig-zag identity for `(ev_E^R, coev_E^R)` on `E`. -/
theorem rightDual_zigzag_left (b : Module.ProjectiveDualBasis ι A E) (e : E) :
    lid k A E (map (rightDualEval k A E).toLinearMap (LinearMap.id : E →ₗ[k] E)
      (fun a y ↦ (rightDualEval k A E).map_smul_right a y) (fun _ _ ↦ rfl)
      (assoc.symm (tmul k A e (rightDualCoev k A E b 1)))) = e := by
  rw [← leftDualTensorHomEquiv_apply_eq_eval b (rightDualCoev k A E b 1) e,
    rightDualCoev_apply, one_smul, rightDualCoevElem_def]
  simpa only [map_sum, LinearMap.sum_apply, leftDualTensorHomEquiv_tmul,
    LeftBimoduleDual.of_apply] using b.fintype_sum_coord_smul e
/-- Right zig-zag identity for `(ev_E^R, coev_E^R)` on `E°`. -/
theorem rightDual_zigzag_right (b : Module.ProjectiveDualBasis ι A E)
    (α : LeftBimoduleDual A E) :
    rid k A (LeftBimoduleDual A E)
      (map (LinearMap.id : LeftBimoduleDual A E →ₗ[k] LeftBimoduleDual A E)
        (rightDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
        (fun a y ↦ (rightDualEval k A E).map_smul_left a y)
        (assoc (tmul k A (rightDualCoev k A E b 1) α))) = α := by
  rw [rightDualCoev_apply, one_smul, rightDualCoevElem_def,
    show tmul k A (∑ i : ι, tmul k A (LeftBimoduleDual.of (b.coord i)) (b.vec i)) α =
      ∑ i : ι, tmul k A (tmul k A (LeftBimoduleDual.of (b.coord i)) (b.vec i)) α by
      simp only [← mk_apply, ← LinearMap.sum_apply, map_sum]]
  simpa only [map_sum, assoc_tmul, map_tmul, LinearMap.id_apply,
    BimoduleLinearMap.coe_toLinearMap, rightDualEval_tmul, rid_tmul] using
    leftDual_sum_coord_smul b α
end LeftDualBimodule
end LeftDualDuality

section RightDualConnection
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass
  leftIsScalarTower rightIsScalarTower
variable {k : Type u} {A : Type v} {Ω : Type w} {E : Type*} {ι : Type*}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module Aᵐᵒᵖ Ω] [IsScalarTower k Aᵐᵒᵖ Ω]
  [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [IsScalarTower k A E] [SMulCommClass A k E] [SMulCommClass Aᵐᵒᵖ k E] [SMulCommClass A Aᵐᵒᵖ E]
/-- Contraction `(Ω ⊗_A E) ⊗_A E° → Ω` given by `rid ∘ (id_Ω ⊗ ev_E^R) ∘ assoc`. -/
noncomputable def rightDualContractΩ :
    BalancedTensorProduct k A (BalancedTensorProduct k A Ω E) (LeftBimoduleDual A E) →ₗ[k] Ω :=
  (rid k A Ω).toLinearMap ∘ₗ map (LinearMap.id : Ω →ₗ[k] Ω) (rightDualEval k A E).toLinearMap
    (fun _ _ ↦ rfl) (fun a y ↦ (rightDualEval k A E).map_smul_left a y) ∘ₗ assoc.toLinearMap
@[simp] theorem rightDualContractΩ_tmul (ω : Ω) (e : E) (α : LeftBimoduleDual A E) :
    rightDualContractΩ (k := k) (tmul k A (tmul k A ω e) α) = op (α e) • ω := by
  simp [rightDualContractΩ]
private theorem rightDualContractΩ_smul_right (a : A) (x : BalancedTensorProduct k A Ω E)
    (α : LeftBimoduleDual A E) : rightDualContractΩ (k := k) (tmul k A x (op a • α)) =
      op a • rightDualContractΩ (k := k) (tmul k A x α) :=
  induction_on k A x (fun _ _ ↦ by
    rw [rightDualContractΩ_tmul, rightDualContractΩ_tmul, LeftBimoduleDual.smul_right_apply,
      op_mul, mul_smul]) fun _ _ hx hy ↦ by simp [add_tmul, smul_add, hx, hy]
variable [Module A Ω] [SMulCommClass A k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
private theorem rightDualContractΩ_smul_left (a : A) (x : BalancedTensorProduct k A Ω E)
    (α : LeftBimoduleDual A E) : rightDualContractΩ (k := k) (tmul k A (a • x) α) =
      a • rightDualContractΩ (k := k) (tmul k A x α) :=
  induction_on k A x (fun ω e ↦ by
    rw [smul_tmul_left, rightDualContractΩ_tmul, rightDualContractΩ_tmul]
    exact (smul_comm a (op (α e)) ω).symm) fun _ _ hx hy ↦ by simp [smul_add, add_tmul, hx, hy]
namespace BimoduleConnection
variable {d : BimoduleDerivation k A Ω} [Fintype ι]
private noncomputable def rightDualHatNablaHom (nablaE : LeftConnection d E) :
    LeftBimoduleDual A E →ₗ[k] (E →ₗ[A] Ω) where
  toFun α :=
    { toFun := fun e ↦ d (α e) - rightDualContractΩ (k := k) (tmul k A (nablaE e) α)
      map_add' := fun _ _ ↦ by simp [add_tmul]; abel
      map_smul' := fun a e ↦ by
        rw [RingHom.id_apply, LeftBimoduleDual.map_smul_left, BimoduleDerivation.leibniz,
          nablaE.leibniz_left, add_tmul, _root_.map_add, rightDualContractΩ_tmul,
          rightDualContractΩ_smul_left (a := a), smul_sub]; abel }
  map_add' _ _ := by ext; simp [tmul_add]; abel
  map_smul' _ _ := by ext; simp [smul_sub]
/-- The right connection `∇̂_{E°} : E° → E° ⊗_A Ω` induced by a left connection `nablaE` on `E` and
a finite left projective dual basis `b` of `E`. -/
noncomputable def rightDualHatNabla [IsScalarTower k A Ω] (nablaE : LeftConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) :
    LeftBimoduleDual A E →ₗ[k] BalancedTensorProduct k A (LeftBimoduleDual A E) Ω :=
  (leftDualTensorHomEquiv k A E Ω b).symm.toLinearMap ∘ₗ rightDualHatNablaHom nablaE
/-- Explicit dual-basis formula for `BimoduleConnection.rightDualHatNabla`. -/
theorem rightDualHatNabla_apply [IsScalarTower k A Ω] (nablaE : LeftConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) (α : LeftBimoduleDual A E) :
    rightDualHatNabla nablaE b α = ∑ i : ι, tmul k A (LeftBimoduleDual.of (b.coord i))
      (d (α (b.vec i)) - rightDualContractΩ (k := k) (tmul k A (nablaE (b.vec i)) α)) := by rfl
/-- Characterization of `BimoduleConnection.rightDualHatNabla` via `leftDualTensorHomEquiv`. -/
@[simp] theorem leftDualTensorHomEquiv_rightDualHatNabla [IsScalarTower k A Ω]
    (nablaE : LeftConnection d E) (b : Module.ProjectiveDualBasis ι A E)
    (α : LeftBimoduleDual A E) (e : E) :
    leftDualTensorHomEquiv k A E Ω b (rightDualHatNabla nablaE b α) e =
      d (α e) - rightDualContractΩ (k := k) (tmul k A (nablaE e) α) := by
  change leftDualTensorHomEquiv k A E Ω b
    ((leftDualTensorHomEquiv k A E Ω b).symm (rightDualHatNablaHom nablaE α)) e = _
  rw [LinearEquiv.apply_symm_apply]; rfl
/-- `rightDualHatNabla` preserves the right-dual evaluation:
`d (ev^R (e ⊗ α)) = (id ⊗ ev^R) (∇e ⊗ α) + (ev^R ⊗ id) (e ⊗ ∇̂α)`. -/
theorem rightDualHatNabla_preserves_eval [IsScalarTower k A Ω] (nablaE : LeftConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) (e : E) (α : LeftBimoduleDual A E) :
    d (rightDualEval k A E (tmul k A e α)) =
      rid k A Ω (map (LinearMap.id : Ω →ₗ[k] Ω) (rightDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
        (fun a y ↦ (rightDualEval k A E).map_smul_left a y) (assoc (tmul k A (nablaE e) α))) +
      lid k A Ω (map (rightDualEval k A E).toLinearMap (LinearMap.id : Ω →ₗ[k] Ω)
        (fun a y ↦ (rightDualEval k A E).map_smul_right a y) (fun _ _ ↦ rfl)
        (assoc.symm (tmul k A e (rightDualHatNabla nablaE b α)))) := by
  rw [rightDualEval_tmul, ← leftDualTensorHomEquiv_apply_eq_eval b,
    leftDualTensorHomEquiv_rightDualHatNabla]; exact (add_sub_cancel _ _).symm
variable [SMulCommClass Aᵐᵒᵖ k Ω]
/-- `rightDualHatNabla` obeys the right Leibniz rule `∇̂(op a • α) = α ⊗_A d a + op a • ∇̂ α`. -/
theorem rightDualHatNabla_leibniz_right [IsScalarTower k A Ω] (nablaE : LeftConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) (a : A) (α : LeftBimoduleDual A E) :
    rightDualHatNabla nablaE b (op a • α) =
      tmul k A α (d a) + op a • rightDualHatNabla nablaE b α :=
  (leftDualTensorHomEquiv k A E Ω b).injective <| LinearMap.ext fun e ↦ by
    rw [leftDualTensorHomEquiv_rightDualHatNabla, _root_.map_add, LinearMap.add_apply,
      leftDualTensorHomEquiv_tmul, leftDualTensorHomEquiv_smul_right,
      leftDualTensorHomEquiv_rightDualHatNabla, LeftBimoduleDual.smul_right_apply,
      BimoduleDerivation.leibniz, rightDualContractΩ_smul_right (a := a), smul_sub]; abel
private noncomputable def rightDualInvBraidingBilinear (nablaE : BimoduleConnection d E) :
    Ω →ₗ[k] LeftBimoduleDual A E →ₗ[k] (E →ₗ[A] Ω) where
  toFun ξ :=
    { toFun := fun α ↦
        { toFun := fun e ↦ rightDualContractΩ (k := k) (tmul k A (nablaE.braiding (tmul k A e ξ)) α)
          map_add' := fun _ _ ↦ by simp [add_tmul]
          map_smul' := fun a e ↦ by
            rw [RingHom.id_apply, ← smul_tmul_left A a e ξ, nablaE.braiding_smul_left,
              rightDualContractΩ_smul_left (a := a)] }
      map_add' := fun _ _ ↦ by ext; simp [tmul_add]
      map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp [tmul_add, add_tmul]
  map_smul' _ _ := by ext; simp
variable [IsScalarTower k A Ω]
/-- Inverse braiding `σ_{E°}⁻¹ : Ω ⊗_A E° → E° ⊗_A Ω` for a bimodule connection `nablaE` and a
finite left projective dual basis `b` of `E`. -/
noncomputable def rightDualInvBraiding (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) :
    BalancedTensorProduct k A Ω (LeftBimoduleDual A E) →ₗ[k]
      BalancedTensorProduct k A (LeftBimoduleDual A E) Ω :=
  (leftDualTensorHomEquiv k A E Ω b).symm.toLinearMap ∘ₗ
    lift (rightDualInvBraidingBilinear nablaE) fun a ξ α ↦ LinearMap.ext fun e ↦ by
      change rightDualContractΩ (k := k) (tmul k A (nablaE.braiding (tmul k A e (op a • ξ))) α) =
        rightDualContractΩ (k := k) (tmul k A (nablaE.braiding (tmul k A e ξ)) (a • α))
      rw [← smul_tmul_right Aᵐᵒᵖ (op a) e ξ, nablaE.braiding_smul_right, balance k A a]
/-- Characterization of `rightDualInvBraiding` via `leftDualTensorHomEquiv`. -/
@[simp] theorem leftDualTensorHomEquiv_rightDualInvBraiding
    (nablaE : BimoduleConnection d E) (b : Module.ProjectiveDualBasis ι A E)
    (ξ : Ω) (α : LeftBimoduleDual A E) (e : E) :
    leftDualTensorHomEquiv k A E Ω b (nablaE.rightDualInvBraiding b (tmul k A ξ α)) e =
      rightDualContractΩ (k := k) (tmul k A (nablaE.braiding (tmul k A e ξ)) α) := by
  change leftDualTensorHomEquiv k A E Ω b
    ((leftDualTensorHomEquiv k A E Ω b).symm
      (lift (rightDualInvBraidingBilinear nablaE) _ (tmul k A ξ α))) e = _
  rw [LinearEquiv.apply_symm_apply, lift_tmul]; rfl
/-- Explicit dual-basis formula for `BimoduleConnection.rightDualInvBraiding`. -/
theorem rightDualInvBraiding_tmul (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) (ξ : Ω) (α : LeftBimoduleDual A E) :
    nablaE.rightDualInvBraiding b (tmul k A ξ α) =
      ∑ i : ι, tmul k A (LeftBimoduleDual.of (b.coord i))
        (rightDualContractΩ (k := k) (tmul k A (nablaE.braiding (tmul k A (b.vec i) ξ)) α)) := by
  simp [rightDualInvBraiding]; rfl
/-- Left `A`-linearity of `BimoduleConnection.rightDualInvBraiding`. -/
theorem rightDualInvBraiding_smul_left (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) (a : A)
    (x : BalancedTensorProduct k A Ω (LeftBimoduleDual A E)) :
    nablaE.rightDualInvBraiding b (a • x) = a • nablaE.rightDualInvBraiding b x :=
  induction_on k A x (fun ξ α ↦ (leftDualTensorHomEquiv k A E Ω b).injective <|
    LinearMap.ext fun e ↦ by
      rw [smul_tmul_left, nablaE.leftDualTensorHomEquiv_rightDualInvBraiding,
        leftDualTensorHomEquiv_smul_left, nablaE.leftDualTensorHomEquiv_rightDualInvBraiding,
        balance k A a e ξ]) fun _ _ hx hy ↦ by simp [smul_add, hx, hy]
/-- Right `A`-linearity of `BimoduleConnection.rightDualInvBraiding`. -/
theorem rightDualInvBraiding_smul_right (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) (a : A)
    (x : BalancedTensorProduct k A Ω (LeftBimoduleDual A E)) :
    nablaE.rightDualInvBraiding b (op a • x) = op a • nablaE.rightDualInvBraiding b x :=
  induction_on k A x (fun _ _ ↦ (leftDualTensorHomEquiv k A E Ω b).injective <|
    LinearMap.ext fun e ↦ by
      rw [smul_tmul_right, nablaE.leftDualTensorHomEquiv_rightDualInvBraiding,
        leftDualTensorHomEquiv_smul_right, nablaE.leftDualTensorHomEquiv_rightDualInvBraiding,
        rightDualContractΩ_smul_right (a := a)]) fun _ _ hx hy ↦ by simp [smul_add, hx, hy]
/-- Left-action formula for `rightDualHatNabla`: `∇̂(a • α) = σ_{E°}⁻¹(d a ⊗_A α) + a • ∇̂ α`. -/
theorem rightDualHatNabla_leibniz_left (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E) (a : A) (α : LeftBimoduleDual A E) :
    rightDualHatNabla nablaE.toLeftConnection b (a • α) =
      nablaE.rightDualInvBraiding b (tmul k A (d a) α) +
        a • rightDualHatNabla nablaE.toLeftConnection b α :=
  (leftDualTensorHomEquiv k A E Ω b).injective <| LinearMap.ext fun e ↦ by
    rw [leftDualTensorHomEquiv_rightDualHatNabla, _root_.map_add, LinearMap.add_apply,
      nablaE.leftDualTensorHomEquiv_rightDualInvBraiding, leftDualTensorHomEquiv_smul_left,
      leftDualTensorHomEquiv_rightDualHatNabla, LeftBimoduleDual.smul_left_apply,
      ← balance k A a (nablaE.toLeftConnection e) α]
    have hleib : nablaE.toLeftConnection (op a • e) =
        nablaE.braiding (tmul k A e (d a)) + op a • nablaE.toLeftConnection e :=
      nablaE.leibniz_right a e
    rw [hleib, add_tmul, _root_.map_add]; abel
/-- When `rightDualInvBraiding nablaE b` is bijective, its inverse `σ_{E°}` and
`∇_{E°} = σ_{E°} ∘ ∇̂_{E°}` form a bimodule connection on `LeftBimoduleDual A E`. -/
noncomputable def rightDual (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E)
    (hσ' : Function.Bijective (nablaE.rightDualInvBraiding b)) :
    BimoduleConnection d (LeftBimoduleDual A E) :=
  let σ := (LinearEquiv.ofBijective (nablaE.rightDualInvBraiding b) hσ').symm
  have hinv : ∀ y, nablaE.rightDualInvBraiding b (σ y) = y := σ.symm_apply_apply
  { toLinearMap := σ.toLinearMap ∘ₗ rightDualHatNabla nablaE.toLeftConnection b
    leibniz_left' := fun a α ↦ hσ'.injective <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.map_add,
        nablaE.rightDualInvBraiding_smul_left b, hinv, nablaE.rightDualHatNabla_leibniz_left b]
    braiding := σ.toLinearMap
    braiding_smul_left' := fun a x ↦ hσ'.injective <| by
      simp only [LinearEquiv.coe_toLinearMap, nablaE.rightDualInvBraiding_smul_left b, hinv]
    braiding_smul_right' := fun a x ↦ hσ'.injective <| by
      simp only [LinearEquiv.coe_toLinearMap, nablaE.rightDualInvBraiding_smul_right b, hinv]
    leibniz_right' := fun a α ↦ hσ'.injective <| by
      change nablaE.rightDualInvBraiding b
        (σ (rightDualHatNabla nablaE.toLeftConnection b (op a • α))) =
        nablaE.rightDualInvBraiding b (σ (tmul k A α (d a)) +
          op a • σ (rightDualHatNabla nablaE.toLeftConnection b α))
      rw [hinv, _root_.map_add, hinv, nablaE.rightDualInvBraiding_smul_right b, hinv,
        rightDualHatNabla_leibniz_right] }
@[simp] theorem rightDual_apply (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E)
    (hσ' : Function.Bijective (nablaE.rightDualInvBraiding b)) (α : LeftBimoduleDual A E) :
    nablaE.rightDual b hσ' α = (nablaE.rightDual b hσ').braiding
      (rightDualHatNabla nablaE.toLeftConnection b α) := by rfl
@[simp] theorem rightDualInvBraiding_rightDual_braiding
    (nablaE : BimoduleConnection d E) (b : Module.ProjectiveDualBasis ι A E)
    (hσ' : Function.Bijective (nablaE.rightDualInvBraiding b))
    (x : BalancedTensorProduct k A (LeftBimoduleDual A E) Ω) :
    nablaE.rightDualInvBraiding b ((nablaE.rightDual b hσ').braiding x) = x :=
  (LinearEquiv.ofBijective (nablaE.rightDualInvBraiding b) hσ').apply_symm_apply x
@[simp] theorem rightDual_braiding_rightDualInvBraiding
    (nablaE : BimoduleConnection d E) (b : Module.ProjectiveDualBasis ι A E)
    (hσ' : Function.Bijective (nablaE.rightDualInvBraiding b))
    (y : BalancedTensorProduct k A Ω (LeftBimoduleDual A E)) :
    (nablaE.rightDual b hσ').braiding (nablaE.rightDualInvBraiding b y) = y :=
  (LinearEquiv.ofBijective (nablaE.rightDualInvBraiding b) hσ').symm_apply_apply y
theorem rightDualInvBraiding_rightDual_apply
    (nablaE : BimoduleConnection d E) (b : Module.ProjectiveDualBasis ι A E)
    (hσ' : Function.Bijective (nablaE.rightDualInvBraiding b)) (α : LeftBimoduleDual A E) :
    nablaE.rightDualInvBraiding b (nablaE.rightDual b hσ' α) =
      rightDualHatNabla nablaE.toLeftConnection b α :=
  nablaE.rightDualInvBraiding_rightDual_braiding b hσ' _
/-- The braiding of `BimoduleConnection.rightDual` is bijective. -/
theorem bijective_rightDual_braiding (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E)
    (hσ' : Function.Bijective (nablaE.rightDualInvBraiding b)) :
    Function.Bijective (nablaE.rightDual b hσ').braiding :=
  (LinearEquiv.ofBijective (nablaE.rightDualInvBraiding b) hσ').symm.bijective
/-- Right-dual evaluation `ev_E^R : E ⊗_A E° → A` is preserved by `(∇_E ⊗ ∇_{E°})` and
`BimoduleConnection.regular d`. -/
theorem rightDual_preserves_eval (nablaE : BimoduleConnection d E)
    (b : Module.ProjectiveDualBasis ι A E)
    (hσ' : Function.Bijective (nablaE.rightDualInvBraiding b))
    (x : BalancedTensorProduct k A E (LeftBimoduleDual A E)) :
    regular d (rightDualEval k A E x) =
      map (LinearMap.id : Ω →ₗ[k] Ω) (rightDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
        (fun a z ↦ (rightDualEval k A E).map_smul_left a z)
        ((nablaE.tensor (nablaE.rightDual b hσ')) x) := by
  have hbr : ∀ (e : E) (y : BalancedTensorProduct k A Ω (LeftBimoduleDual A E)),
      rid k A Ω (map (LinearMap.id : Ω →ₗ[k] Ω) (rightDualEval k A E).toLinearMap (fun _ _ ↦ rfl)
        (fun a z ↦ (rightDualEval k A E).map_smul_left a z)
        (nablaE.braidingRight (LeftBimoduleDual A E) (tmul k A e y))) =
        leftDualTensorHomEquiv k A E Ω b (nablaE.rightDualInvBraiding b y) e := fun e y ↦
    induction_on k A y (fun _ _ ↦ by
      rw [braidingRight_tmul, nablaE.leftDualTensorHomEquiv_rightDualInvBraiding]; rfl)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, _root_.map_add, LinearMap.add_apply, h₁, h₂]
  exact induction_on k A x (fun e α ↦ (rid k A Ω).injective <| by
    rw [rightDualEval_tmul, regular_apply, rid_tmul, op_one, one_smul, tensor_tmul, _root_.map_add,
      _root_.map_add, hbr, nablaE.rightDualInvBraiding_rightDual_apply,
      leftDualTensorHomEquiv_rightDualHatNabla]
    exact (add_sub_cancel _ _).symm) fun _ _ hx hy ↦ by simp only [_root_.map_add, hx, hy]
end BimoduleConnection
end RightDualConnection

/-! ### 6. Non-vacuity witnesses on `Polynomial k` -/
section Witnesses
/-- Jet bimodule carrier `Polynomial k × Polynomial k` for second-order forms on `Polynomial k`,
with `p • (u, v) = (p * u, p * v)` and `op p • (u, v) = (p * u, p * v + p' * u)`. -/
structure PolynomialJet2 (k : Type u) [CommRing k] where
  /-- First polynomial component. -/
  fst : Polynomial k
  /-- Second polynomial component. -/
  snd : Polynomial k
namespace PolynomialJet2
variable {k : Type u} [CommRing k]
@[ext] theorem ext {x y : PolynomialJet2 k} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr
noncomputable instance instZero : Zero (PolynomialJet2 k) := ⟨⟨0, 0⟩⟩
noncomputable instance instAdd : Add (PolynomialJet2 k) := ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2⟩⟩
noncomputable instance instNeg : Neg (PolynomialJet2 k) := ⟨fun x ↦ ⟨-x.1, -x.2⟩⟩
noncomputable instance instSub : Sub (PolynomialJet2 k) := ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2⟩⟩
@[simp] theorem zero_fst : (0 : PolynomialJet2 k).fst = 0 := by rfl
@[simp] theorem zero_snd : (0 : PolynomialJet2 k).snd = 0 := by rfl
@[simp] theorem add_fst (x y : PolynomialJet2 k) : (x + y).fst = x.fst + y.fst := by rfl
@[simp] theorem add_snd (x y : PolynomialJet2 k) : (x + y).snd = x.snd + y.snd := by rfl
@[simp] theorem sub_fst (x y : PolynomialJet2 k) : (x - y).fst = x.fst - y.fst := by rfl
@[simp] theorem sub_snd (x y : PolynomialJet2 k) : (x - y).snd = x.snd - y.snd := by rfl
noncomputable instance instAddCommGroup : AddCommGroup (PolynomialJet2 k) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _); add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
noncomputable instance instSMulBase : SMul k (PolynomialJet2 k) := ⟨fun r x ↦ ⟨r • x.1, r • x.2⟩⟩
@[simp] theorem smul_base_fst (r : k) (x : PolynomialJet2 k) : (r • x).fst = r • x.fst := by rfl
@[simp] theorem smul_base_snd (r : k) (x : PolynomialJet2 k) : (r • x).snd = r • x.snd := by rfl
noncomputable instance instModuleBase : Module k (PolynomialJet2 k) where
  one_smul _ := ext (one_smul _ _) (one_smul _ _); smul_zero _ := ext (smul_zero _) (smul_zero _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)
noncomputable instance instSMulLeft : SMul (Polynomial k) (PolynomialJet2 k) :=
  ⟨fun p x ↦ ⟨p * x.fst, p * x.snd⟩⟩
@[simp] theorem smul_left_fst (p : Polynomial k) (x : PolynomialJet2 k) :
    (p • x).fst = p * x.fst := by rfl
@[simp] theorem smul_left_snd (p : Polynomial k) (x : PolynomialJet2 k) :
    (p • x).snd = p * x.snd := by rfl
noncomputable instance instModuleLeft : Module (Polynomial k) (PolynomialJet2 k) where
  one_smul _ := ext (one_mul _) (one_mul _); smul_zero _ := ext (mul_zero _) (mul_zero _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_add _ _ _ := ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := ext (zero_mul _) (zero_mul _)
noncomputable instance instSMulRight : SMul (Polynomial k)ᵐᵒᵖ (PolynomialJet2 k) :=
  ⟨fun p x ↦ ⟨p.unop * x.fst, p.unop * x.snd + Polynomial.derivative p.unop * x.fst⟩⟩
@[simp] theorem smul_right_fst (p : (Polynomial k)ᵐᵒᵖ) (x : PolynomialJet2 k) :
    (p • x).fst = p.unop * x.fst := by rfl
@[simp] theorem smul_right_snd (p : (Polynomial k)ᵐᵒᵖ) (x : PolynomialJet2 k) :
    (p • x).snd = p.unop * x.snd + Polynomial.derivative p.unop * x.fst := by rfl
noncomputable instance instModuleRight : Module (Polynomial k)ᵐᵒᵖ (PolynomialJet2 k) where
  one_smul _ := ext (by simp) (by simp); smul_zero _ := ext (by simp) (by simp)
  zero_smul _ := ext (by simp) (by simp)
  mul_smul _ _ _ := ext (by simp only [smul_right_fst, unop_mul]; ring)
    (by simp only [smul_right_snd, smul_right_fst, unop_mul, Polynomial.derivative_mul]; ring)
  smul_add _ _ _ := ext (by simp [mul_add]) (by simp only [smul_right_snd, add_snd, add_fst]; ring)
  add_smul _ _ _ := ext (by simp [add_mul])
    (by simp only [smul_right_snd, add_snd, unop_add, map_add]; ring)
end PolynomialJet2
private abbrev PolyBTP (k : Type u) [CommRing k] :=
  BalancedTensorProduct k (Polynomial k) (Polynomial k) (Polynomial k)
private noncomputable local instance instPolyBalancedLeft {k : Type u} [CommRing k] :
    Module (Polynomial k) (PolyBTP k) := leftModule (Polynomial k)
private noncomputable local instance instPolyBalancedRight {k : Type u} [CommRing k] :
    Module (Polynomial k)ᵐᵒᵖ (PolyBTP k) := rightModule (Polynomial k)ᵐᵒᵖ
variable (k : Type u) [CommRing k]
/-- Nontrivial `SecondOrderCalculus` extending `polynomialDerivativeBimoduleDerivation k` into
`PolynomialJet2 k`, with `wedge (p ⊗ q) = (0, p * q)` and `d₁ ω = (2 * ω, ω')`. -/
noncomputable def polynomialJetSecondOrderCalculus :
    SecondOrderCalculus (polynomialDerivativeBimoduleDerivation k) (PolynomialJet2 k) where
  wedge :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨0, lid k (Polynomial k) (Polynomial k) x⟩
          map_add' := fun x y ↦ PolynomialJet2.ext (add_zero 0).symm (map_add _ x y)
          map_smul' := fun r x ↦ PolynomialJet2.ext (smul_zero r).symm (map_smul _ r x) }
      map_smul_left' := fun p x ↦ PolynomialJet2.ext (mul_zero p).symm
        (lid_smul_left k (Polynomial k) (Polynomial k) p x)
      map_smul_right' := fun p x ↦ PolynomialJet2.ext (mul_zero p).symm <| by
        change lid k (Polynomial k) (Polynomial k) (op p • x) =
          p * lid k (Polynomial k) (Polynomial k) x + Polynomial.derivative p * 0
        rw [lid_smul_right k (Polynomial k) (Polynomial k) (Polynomial k)ᵐᵒᵖ, mul_zero, add_zero]
        exact mul_comm _ p }
  d₁ := { toFun := fun ω ↦ ⟨2 * ω, Polynomial.derivative ω⟩
          map_add' := fun ω₁ ω₂ ↦ PolynomialJet2.ext (mul_add 2 ω₁ ω₂) (map_add _ ω₁ ω₂)
          map_smul' := fun r ω ↦ PolynomialJet2.ext (mul_smul_comm r 2 ω) (map_smul _ r ω) }
  d₁_smul_left p ω := PolynomialJet2.ext (by change 2 * (p * ω) = 0 + p * (2 * ω); ring) <| by
    change Polynomial.derivative (p * ω) =
      lid k _ _ (tmul k _ (polynomialDerivativeBimoduleDerivation k p) ω) +
        p * Polynomial.derivative ω
    simp [Polynomial.derivative_mul]
  d₁_smul_right p ω := PolynomialJet2.ext (by change 2 * (ω * p) = p * (2 * ω) - 0; ring) <| by
    change Polynomial.derivative (ω * p) =
      (p * Polynomial.derivative ω + Polynomial.derivative p * (2 * ω)) -
        lid k _ _ (tmul k _ ω (polynomialDerivativeBimoduleDerivation k p))
    simp [Polynomial.derivative_mul]; ring
@[simp] theorem polynomialJetSecondOrderCalculus_wedge_snd
    (x : BalancedTensorProduct k (Polynomial k) (Polynomial k) (Polynomial k)) :
    ((polynomialJetSecondOrderCalculus k).wedge x).snd =
      lid k (Polynomial k) (Polynomial k) x := by rfl
/-- Positive `[Nontrivial]` witness: `polynomialJetSecondOrderCalculus` has nonzero wedge. -/
theorem polynomialJetSecondOrderCalculus_wedge_ne_zero [Nontrivial k] :
    (polynomialJetSecondOrderCalculus k).wedge (tmul k (Polynomial k) 1 1) ≠ 0 := fun h ↦ by
  have hsnd := congrArg PolynomialJet2.snd h
  rw [polynomialJetSecondOrderCalculus_wedge_snd, lid_tmul, one_smul,
    PolynomialJet2.zero_snd] at hsnd; exact one_ne_zero hsnd
/-- Negative `[Nontrivial]` witness: on `Polynomial.derivative` over `ℚ`,
`BimoduleConnection.regular` is not torsion-compatible with `polynomialJetSecondOrderCalculus ℚ`. -/
theorem not_isTorsionCompatible_regular_polynomialJet :
    ¬ IsTorsionCompatible (polynomialJetSecondOrderCalculus ℚ)
        (BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation ℚ)) := fun h ↦ by
  have hsnd := congrArg PolynomialJet2.snd (h (tmul ℚ (Polynomial ℚ) 1 1))
  rw [BimoduleConnection.regular_braiding_tmul, one_smul, _root_.map_add, PolynomialJet2.add_snd,
    polynomialJetSecondOrderCalculus_wedge_snd, lid_tmul, one_smul, PolynomialJet2.zero_snd] at hsnd
  exact (by norm_num : (2 : Polynomial ℚ) ≠ 0) (by simpa only [one_add_one_eq_two] using hsnd)
/-- Positive `[Nontrivial]` witness: on `Polynomial k` with the zero derivation, `wedge = lid` and
the bimodule connection `(0, -id)` satisfy `IsTorsionCompatible` while `wedge ≠ 0`. -/
theorem isTorsionCompatible_polynomialNegBraiding [Nontrivial k] :
    let _ : Module (Polynomial k)
      (BalancedTensorProduct k (Polynomial k) (Polynomial k) (Polynomial k)) := leftModule _
    let _ : Module (Polynomial k)ᵐᵒᵖ
      (BalancedTensorProduct k (Polynomial k) (Polynomial k) (Polynomial k)) := rightModule _
    let d0 : BimoduleDerivation k (Polynomial k) (Polynomial k) :=
      { toLinearMap := 0, map_one_eq_zero' := rfl, leibniz' := fun _ _ ↦ by simp }
    let C₂ : SecondOrderCalculus d0 (Polynomial k) :=
      { wedge :=
          { toLinearMap := (lid k (Polynomial k) (Polynomial k)).toLinearMap
            map_smul_left' := fun p x ↦ lid_smul_left k (Polynomial k) (Polynomial k) p x
            map_smul_right' := fun p x ↦ lid_smul_right k _ _ (Polynomial k)ᵐᵒᵖ (op p) x }
        d₁ := 0
        d₁_smul_left := fun p ω ↦ by
          change (0 : Polynomial k) = lid k _ _ (tmul k _ 0 ω) + p • 0; simp
        d₁_smul_right := fun p ω ↦ by
          change (0 : Polynomial k) = op p • (0 : Polynomial k) - lid k _ _ (tmul k _ ω 0); simp }
    let nabla : BimoduleConnection d0 (Polynomial k) :=
      { toLinearMap := 0, braiding := -LinearMap.id
        leibniz_left' := fun p ω ↦ by change (0 : PolyBTP k) = tmul k _ 0 ω + p • 0; simp
        braiding_smul_left' := fun p x ↦ by change -(p • x) = p • -x; rw [smul_neg]
        braiding_smul_right' := fun p x ↦ by change -(op p • x) = op p • -x; rw [smul_neg]
        leibniz_right' := fun p ω ↦ by change (0 : PolyBTP k) = -(tmul k _ ω 0) + op p • 0; simp }
    C₂.wedge (tmul k (Polynomial k) 1 1) ≠ 0 ∧ IsTorsionCompatible C₂ nabla := by
  refine ⟨?_, fun x ↦ by simp⟩
  change lid k (Polynomial k) (Polynomial k) (tmul k (Polynomial k) 1 1) ≠ 0; simp
/-- Bijectivity of the regular braiding on `A = Polynomial k` for `Polynomial.derivative`. -/
theorem bijective_regular_braiding_polynomial :
    Function.Bijective
      (BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k)).braiding := by
  have heq : (BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k)).braiding =
      (rid k (Polynomial k) (Polynomial k)).symm.toLinearMap ∘ₗ
        (lid k (Polynomial k) (Polynomial k)).toLinearMap := hom_ext fun p q ↦ by simp
  rw [heq]; exact (rid k (Polynomial k) (Polynomial k)).symm.bijective.comp
    (lid k (Polynomial k) (Polynomial k)).bijective
/-- Positive `[Nontrivial]` witness: on `E = Polynomial k` with canonical right projective dual
basis, `BimoduleConnection.leftDual` evaluates nontrivially on multiplication by `Polynomial.X`. -/
theorem polynomialRegularLeftDual_mul_ne_zero [Nontrivial k] :
    let d := polynomialDerivativeBimoduleDerivation k
    let nablaE := BimoduleConnection.regular d
    let b : Module.ProjectiveDualBasis PUnit (Polynomial k)ᵐᵒᵖ (Polynomial k) :=
      Module.ProjectiveDualBasis.ofFintype (fun _ ↦ (1 : Polynomial k))
        (fun _ ↦ { toFun := op, map_add' := op_add
                   map_smul' := fun _ _ ↦ by simp [MulOpposite.smul_eq_mul_unop] }) fun p ↦ by simp
    let α : RightBimoduleDual (Polynomial k) (Polynomial k) :=
      RightBimoduleDual.of { toFun := fun p ↦ Polynomial.X * p, map_add' := fun _ _ ↦ mul_add _ _ _
                             map_smul' := fun _ _ ↦ by simp [MulOpposite.smul_eq_mul_unop]; ring }
    nablaE.leftDual b (bijective_regular_braiding_polynomial k) α ≠ 0 := by
  intro d nablaE b α h0
  have hev := (nablaE.rightDualTensorHomEquiv_leftDual b
    (bijective_regular_braiding_polynomial k) α 1).symm
  have h1 : nablaE 1 = 0 := by simp [nablaE, d]
  rw [h0, _root_.map_zero, LinearMap.zero_apply, h1, tmul_zero, _root_.map_zero, sub_zero,
    show α 1 = Polynomial.X from mul_one Polynomial.X, polynomialDerivativeBimoduleDerivation_apply,
    Polynomial.derivative_X] at hev; exact one_ne_zero hev
end Witnesses
end TauCeti
