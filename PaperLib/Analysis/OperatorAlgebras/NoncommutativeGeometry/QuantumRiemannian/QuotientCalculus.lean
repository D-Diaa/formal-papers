module

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
public import TauCeti.RingTheory.Derivation.Bimodule
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumRiemannian.BimoduleConnection
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Quotient First-Order Differential Calculi and Module Base Change

Base change along `A → A ⧸ I` for left `A`-modules (`E / I E`) and `(A, A)`-bimodules
(`V / (I V + V I)`), tensor-product comparisons and compatibility equivalences, and the quotient
first-order differential calculus `(Ω_B, d_B)` from a bimodule derivation `d : A → Ω`.

## Main declarations

- `leftIdealSubmodule`, `LeftModBaseChange`, `leftModBaseChangeEquiv`, `twoSidedIdealSubmodule`,
  `BimodBaseChange`, `bimodBaseChangeUnitEquiv`, `bimodBaseChangeTensorMap`,
  `bimodBaseChangeTensorEquiv`, `bimodLeftBaseChangeTensorMap`, `bimodLeftBaseChangeTensorEquiv`
- `conormalSubmodule`, `QuotientOneForms`, `quotientOneFormsProj`, `quotientDerivation`,
  `quotientDerivation_unique`, `quotientDerivation_span_eq_top`,
  `conormalSubmodule_span_singleton`, `conormalSubmodule_of_central`,
  `nontrivial_quotientOneForms_polynomial`, `nontrivial_conormalSubmodule_polynomial`
-/

public section
namespace TauCeti
open MulOpposite
open BalancedTensorProduct (tmul balance lift_tmul zero_tmul tmul_zero add_tmul smul_tmul
  smul_tmul_left smul_tmul_right)

/-! ### Shared scalar-commutation and quotient-action helpers -/
section Helpers
variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
private lemma qMk_surj (I : TwoSidedIdeal A) : Function.Surjective (TwoSidedIdeal.Quotient.mk I) :=
  TwoSidedIdeal.Quotient.mk_surjective I

private lemma instSMulCommLeft {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] : SMulCommClass A k M := ⟨fun _ r m ↦ by
  rw [← IsScalarTower.algebraMap_smul A r m, ← mul_smul, ← Algebra.commutes, mul_smul,
    IsScalarTower.algebraMap_smul]⟩

private lemma instSMulCommRight {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k Aᵐᵒᵖ M] : SMulCommClass Aᵐᵒᵖ k M := ⟨fun a r m ↦ by
  obtain ⟨_, rfl⟩ := op_surjective a
  rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ r m, MulOpposite.algebraMap_apply, ← mul_smul,
    ← op_mul, Algebra.commutes, op_mul, mul_smul, ← MulOpposite.algebraMap_apply,
    IsScalarTower.algebraMap_smul]⟩
attribute [local instance 100] instSMulCommLeft instSMulCommRight
private lemma span_smul_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module k M] [Module R M]
    [SMulCommClass R k M] {G : Set M} (r : R) {x : M} (hx : x ∈ Submodule.span k G)
    (hG : ∀ y ∈ G, r • y ∈ Submodule.span k G) : r • x ∈ Submodule.span k G :=
  (Submodule.span_le (p := (Submodule.span k G).comap (DistribSMul.toLinearMap k M r))).2 hG hx

/-- Unital ring hom `(A ⧸ I) →+* R` lifted from a ring hom `f : A →+* R` vanishing on `I`. -/
def quotientLiftRingHom {R : Type*} [Ring R] (I : TwoSidedIdeal A) (f : A →+* R)
    (hf : ∀ a ∈ I, f a = 0) : (A ⧸ I) →+* R :=
  { TwoSidedIdeal.Quotient.lift I f.toNonUnitalRingHom hf with
    map_one' := by
      change TwoSidedIdeal.Quotient.lift I f.toNonUnitalRingHom hf 1 = 1
      rw [← TwoSidedIdeal.Quotient.mk_one, TwoSidedIdeal.Quotient.lift_mk]; exact f.map_one }

/-- Ring hom `R →+* Module.End k (M ⧸ S)` induced by an `R`-action preserving `S`. -/
def submoduleQuotHom {R M : Type*} [Ring R] [AddCommGroup M] [Module k M] [Module R M]
    [SMulCommClass R k M] (S : Submodule k M)
    (hS : ∀ (r : R) {x : M}, x ∈ S → r • x ∈ S) : R →+* Module.End k (M ⧸ S) where
  toFun r := S.mapQ S (DistribSMul.toLinearMap k M r) fun _ hx ↦ hS r hx
  map_one' := S.linearMap_qext <| LinearMap.ext fun m ↦ congrArg S.mkQ (one_smul R m)
  map_mul' _ _ := S.linearMap_qext <| LinearMap.ext fun m ↦ congrArg S.mkQ (mul_smul _ _ m)
  map_zero' := S.linearMap_qext <| LinearMap.ext fun m ↦ by change S.mkQ ((0 : R) • m) = 0; simp
  map_add' r₁ r₂ := S.linearMap_qext <| LinearMap.ext fun m ↦ by
    change S.mkQ ((r₁ + r₂) • m) = S.mkQ (r₁ • m) + S.mkQ (r₂ • m)
    rw [add_smul, map_add]

/-- Module structure on `M ⧸ S` induced by an `R`-action commuting with `k` and preserving `S`. -/
@[instance_reducible] def submoduleQuotModule {R M : Type*} [Ring R] [AddCommGroup M] [Module k M]
    [Module R M] [SMulCommClass R k M] (S : Submodule k M)
    (hS : ∀ (r : R) {x : M}, x ∈ S → r • x ∈ S) : Module R (M ⧸ S) :=
  Module.compHom (M ⧸ S) (submoduleQuotHom S hS)
section QuotAction
variable {M : Type*} [AddCommGroup M] [Module k M] (I : TwoSidedIdeal A) (S : Submodule k M)
/-- Left `(A ⧸ I)`-module on `M ⧸ S` when `A` preserves `S` and `I • M ⊆ S`. -/
@[instance_reducible] def quotientModLeft [Module A M] [IsScalarTower k A M]
    (hS : ∀ (a : A) {x : M}, x ∈ S → a • x ∈ S)
    (hI : ∀ a ∈ I, ∀ m : M, a • m ∈ S) : Module (A ⧸ I) (M ⧸ S) :=
  Module.compHom (M ⧸ S) <| quotientLiftRingHom I (submoduleQuotHom (R := A) S hS) fun a ha ↦
    S.linearMap_qext <| LinearMap.ext fun m ↦ (Submodule.Quotient.mk_eq_zero S).2 (hI a ha m)

/-- Right `(A ⧸ I)`-module on `M ⧸ S` when `Aᵐᵒᵖ` preserves `S` and `M • I ⊆ S`. -/
@[instance_reducible] def quotientModRight [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
    (hS : ∀ (a : Aᵐᵒᵖ) {x : M}, x ∈ S → a • x ∈ S)
    (hI : ∀ a ∈ I, ∀ m : M, op a • m ∈ S) : Module (A ⧸ I)ᵐᵒᵖ (M ⧸ S) :=
  let f : A →+* (Module.End k (M ⧸ S))ᵐᵒᵖ :=
    { toFun a := op (submoduleQuotHom (R := Aᵐᵒᵖ) S hS (op a))
      map_one' := by simp, map_zero' := by simp, map_add' _ _ := by simp, map_mul' _ _ := by simp }
  let g := quotientLiftRingHom I f fun a ha ↦ by
    rw [← op_zero]; exact congrArg op <| S.linearMap_qext <| LinearMap.ext fun m ↦
      (Submodule.Quotient.mk_eq_zero S).2 (hI a ha m)
  Module.compHom (M ⧸ S)
    { toFun b := unop (g (unop b))
      map_one' := by simp, map_zero' := by simp, map_add' _ _ := by simp, map_mul' _ _ := by simp }

private lemma quotientModLeft_smul [Module A M] [IsScalarTower k A M]
    (hS : ∀ (a : A) {x : M}, x ∈ S → a • x ∈ S)
    (hI : ∀ a ∈ I, ∀ m : M, a • m ∈ S) (a : A) (m : M) :
    let _ := quotientModLeft (k := k) I S hS hI
    TwoSidedIdeal.Quotient.mk I a • S.mkQ m = S.mkQ (a • m) := by
  let _ := quotientModLeft (k := k) I S hS hI
  change (TwoSidedIdeal.Quotient.lift I _ _ (TwoSidedIdeal.Quotient.mk I a) :
    Module.End k (M ⧸ S)) (S.mkQ m) = _; rw [TwoSidedIdeal.Quotient.lift_mk]; rfl

private lemma quotientModRight_smul [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
    (hS : ∀ (a : Aᵐᵒᵖ) {x : M}, x ∈ S → a • x ∈ S)
    (hI : ∀ a ∈ I, ∀ m : M, op a • m ∈ S) (a : A) (m : M) :
    let _ := quotientModRight (k := k) I S hS hI
    op (TwoSidedIdeal.Quotient.mk I a) • S.mkQ m = S.mkQ (op a • m) := by
  let _ := quotientModRight (k := k) I S hS hI
  change (unop (TwoSidedIdeal.Quotient.lift I _ _ (TwoSidedIdeal.Quotient.mk I a)) :
    Module.End k (M ⧸ S)) (S.mkQ m) = _; rw [TwoSidedIdeal.Quotient.lift_mk]; rfl
end QuotAction
private lemma quotient_mk_smul (I : TwoSidedIdeal A) (r : k) (a : A) :
    TwoSidedIdeal.Quotient.mk I (r • a) = r • TwoSidedIdeal.Quotient.mk I a := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]; congr 1
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]; rfl

/-- Right `A`-module structure on `A ⧸ I` via right multiplication by the quotient map. -/
@[instance_reducible] def quotientRightModule (I : TwoSidedIdeal A) : Module Aᵐᵒᵖ (A ⧸ I) :=
  Module.compHom (A ⧸ I) (RingHom.op (TwoSidedIdeal.Quotient.mkRingHom I))

private lemma quotientRightModule_smul (I : TwoSidedIdeal A) (a : A) (b : A ⧸ I) :
    let _ := quotientRightModule I; op a • b = b * TwoSidedIdeal.Quotient.mk I a :=
  congrArg (b * ·) (TwoSidedIdeal.Quotient.coe_mkRingHom I ▸ rfl)

/-- Left multiplication on `A ⧸ I` commutes with `quotientRightModule I`. -/
theorem quotientRightSMulCommClass (I : TwoSidedIdeal A) :
    let _ := quotientRightModule I; SMulCommClass (A ⧸ I) Aᵐᵒᵖ (A ⧸ I) := by
  let _ := quotientRightModule I
  refine ⟨fun _ a _ ↦ ?_⟩; obtain ⟨_, rfl⟩ := op_surjective a
  rw [quotientRightModule_smul, quotientRightModule_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

private def quotientLiftLinearMap {P : Type*} [AddCommGroup P] [Module k P]
    (I : TwoSidedIdeal A) (f : A →ₗ[k] P) (hf : ∀ a ∈ I, f a = 0) :
    (A ⧸ I) →ₗ[k] P where
  toFun := QuotientAddGroup.lift (AddSubgroup.ofClass I) f.toAddMonoidHom hf
  map_add' := (QuotientAddGroup.lift (AddSubgroup.ofClass I) f.toAddMonoidHom hf).map_add
  map_smul' r b := by obtain ⟨a, rfl⟩ := qMk_surj I b
                      rw [← quotient_mk_smul, ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk,
                        ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]; exact f.map_smul r a

private lemma quotientLiftLinearMap_mk {P : Type*} [AddCommGroup P] [Module k P]
    (I : TwoSidedIdeal A) (f : A →ₗ[k] P) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    quotientLiftLinearMap I f hf (TwoSidedIdeal.Quotient.mk I a) = f a := by
  rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]; rfl
end Helpers
attribute [local instance 100] instSMulCommLeft instSMulCommRight

/-! ### Left module base change (`E / I E`) -/
section LeftModBaseChange
variable (k : Type*) {A : Type*} [CommRing k] [Ring A] (I : TwoSidedIdeal A)
  (E : Type*) [AddCommGroup E] [Module k E] [Module A E]
/-- The `k`-submodule `I • E ⊆ E` spanned by products `a • e` with `a ∈ I` and `e : E`. -/
def leftIdealSubmodule : Submodule k E := Submodule.span k {x | ∃ a ∈ I, ∃ e : E, x = a • e}

/-- Every product `a • e` with `a ∈ I` lies in `leftIdealSubmodule k I E`. -/
theorem smul_mem_leftIdealSubmodule {a : A} (ha : a ∈ I) (e : E) :
    a • e ∈ leftIdealSubmodule k I E := Submodule.subset_span ⟨a, ha, e, rfl⟩

/-- `leftIdealSubmodule k I E` is closed under the left `A`-action. -/
theorem leftIdealSubmodule_smul_mem [Algebra k A] [IsScalarTower k A E]
    (a : A) {x : E} (hx : x ∈ leftIdealSubmodule k I E) : a • x ∈ leftIdealSubmodule k I E :=
  span_smul_mem a hx fun _ ⟨b, hb, e, hy⟩ ↦ by
    rw [hy, ← mul_smul]; exact smul_mem_leftIdealSubmodule k I E (I.mul_mem_left a b hb) e

/-- Base change of a left `A`-module `E` along `A → A ⧸ I`, realized as `E / I E`. -/
abbrev LeftModBaseChange := E ⧸ leftIdealSubmodule k I E
namespace LeftModBaseChange
variable {E}
/-- The canonical quotient `k`-linear map `E →ₗ[k] LeftModBaseChange k I E`. -/
def mk : E →ₗ[k] LeftModBaseChange k I E := (leftIdealSubmodule k I E).mkQ

/-- The canonical quotient map `LeftModBaseChange.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk k I (E := E)) :=
  (leftIdealSubmodule k I E).mkQ_surjective

/-- Induction principle on `LeftModBaseChange k I E` along `mk`. -/
@[elab_as_elim] theorem induction_on {P : LeftModBaseChange k I E → Prop}
    (x : LeftModBaseChange k I E) (h : ∀ e : E, P (mk k I e)) : P x :=
  let ⟨e, he⟩ := mk_surjective k I x; he ▸ h e

/-- Elements `a • e` with `a ∈ I` vanish in `LeftModBaseChange k I E`. -/
theorem mk_eq_zero_of_mem_ideal {a : A} (ha : a ∈ I) (e : E) : mk k I (a • e) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (smul_mem_leftIdealSubmodule k I E ha e)

/-- Two `k`-linear maps out of `LeftModBaseChange k I E` agree if they agree on `mk`. -/
@[ext high] theorem hom_ext {P : Type*} [AddCommGroup P] [Module k P]
    {f g : LeftModBaseChange k I E →ₗ[k] P}
    (h : ∀ e : E, f (mk k I e) = g (mk k I e)) : f = g :=
  (leftIdealSubmodule k I E).linearMap_qext (LinearMap.ext h)

/-- Universal property of `LeftModBaseChange`: a `k`-linear map vanishing on `I • E` descends. -/
def lift {P : Type*} [AddCommGroup P] [Module k P] (f : E →ₗ[k] P)
    (hf : ∀ a ∈ I, ∀ e : E, f (a • e) = 0) : LeftModBaseChange k I E →ₗ[k] P :=
  (leftIdealSubmodule k I E).liftQ f <|
    Submodule.span_le.2 fun _ ⟨a, ha, e, hx⟩ ↦ hx ▸ hf a ha e

/-- Evaluation of `LeftModBaseChange.lift` on `mk`. -/
@[simp] theorem lift_mk {P : Type*} [AddCommGroup P] [Module k P] (f : E →ₗ[k] P)
    (hf : ∀ a ∈ I, ∀ e : E, f (a • e) = 0) (e : E) : lift k I f hf (mk k I e) = f e := (rfl)

instance instModuleQuotient [Algebra k A] [IsScalarTower k A E] :
    Module (A ⧸ I) (LeftModBaseChange k I E) := quotientModLeft (k := k) I _
  (leftIdealSubmodule_smul_mem k I E) fun _ ha ↦ smul_mem_leftIdealSubmodule k I E ha

/-- `LeftModBaseChange.mk` intertwines the left `A`-action with the `A ⧸ I`-action. -/
@[simp] theorem mk_smul [Algebra k A] [IsScalarTower k A E] (a : A) (e : E) :
    mk k I (a • e) = TwoSidedIdeal.Quotient.mk I a • mk k I e := (quotientModLeft_smul I _
  (leftIdealSubmodule_smul_mem k I E) (fun _ ha ↦ smul_mem_leftIdealSubmodule k I E ha) a e).symm

instance instIsScalarTower [Algebra k A] [IsScalarTower k A E] :
    IsScalarTower k (A ⧸ I) (LeftModBaseChange k I E) := ⟨fun _ b x ↦ by
  obtain ⟨_, rfl⟩ := qMk_surj I b; obtain ⟨_, rfl⟩ := mk_surjective k I x
  rw [← quotient_mk_smul, ← mk_smul, smul_assoc, map_smul, mk_smul]⟩
section Map
variable {F : Type*} [AddCommGroup F] [Module k F] [Module A F]
  (f : E →ₗ[k] F) (hf : ∀ (a : A) (e : E), f (a • e) = a • f e)
/-- Functoriality of `LeftModBaseChange` on left `A`-linear maps. -/
def map : LeftModBaseChange k I E →ₗ[k] LeftModBaseChange k I F := lift k I ((mk k I).comp f)
  fun _ ha e ↦ by simp only [LinearMap.comp_apply, hf]; exact mk_eq_zero_of_mem_ideal k I ha (f e)

/-- Evaluation of `LeftModBaseChange.map` on `mk`. -/
@[simp] theorem map_mk (e : E) : map k I f hf (mk k I e) = mk k I (f e) := (rfl)

/-- `LeftModBaseChange.map` is left `(A ⧸ I)`-linear. -/
@[simp] theorem map_smul [Algebra k A] [IsScalarTower k A E] [IsScalarTower k A F] (b : A ⧸ I)
    (x : LeftModBaseChange k I E) : map k I f hf (b • x) = b • map k I f hf x := by
  obtain ⟨_, rfl⟩ := qMk_surj I b; obtain ⟨_, rfl⟩ := mk_surjective k I x
  rw [← mk_smul, map_mk, hf, mk_smul, map_mk]
end Map
end LeftModBaseChange
variable [Algebra k A] [IsScalarTower k A E]
attribute [local instance 100] quotientRightModule
/-- Canonical `k`-linear equivalence `(A ⧸ I) ⊗_A E ≃ₗ[k] LeftModBaseChange k I E`. -/
def leftModBaseChangeEquiv :
    BalancedTensorProduct k A (A ⧸ I) E ≃ₗ[k] LeftModBaseChange k I E :=
  LinearEquiv.ofLinearMap (BalancedTensorProduct.lift ((Algebra.lsmul k k (LeftModBaseChange k I E)
      (A := A ⧸ I)).toLinearMap.compl₂ (LeftModBaseChange.mk k I)) fun _ _ _ ↦ by
    simp only [LinearMap.compl₂_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_apply,
      quotientRightModule_smul, mul_smul, LeftModBaseChange.mk_smul])
    (LeftModBaseChange.lift k I (BalancedTensorProduct.mk k A (1 : A ⧸ I)) fun _ ha _ ↦ by
      rw [BalancedTensorProduct.mk_apply, ← balance, quotientRightModule_smul, one_mul,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem.2 ha, zero_tmul])
    (LeftModBaseChange.hom_ext k I fun _ ↦ by simp [lift_tmul])
    (BalancedTensorProduct.hom_ext fun b _ ↦ by
      obtain ⟨_, rfl⟩ := qMk_surj I b
      simp only [LinearMap.comp_apply, lift_tmul, LinearMap.compl₂_apply,
        AlgHom.toLinearMap_apply, Algebra.lsmul_apply, LinearMap.id_apply]
      rw [← LeftModBaseChange.mk_smul, LeftModBaseChange.lift_mk, BalancedTensorProduct.mk_apply,
        ← balance, quotientRightModule_smul, one_mul])

/-- Evaluation of `leftModBaseChangeEquiv` on pure tensors. -/
@[simp] theorem leftModBaseChangeEquiv_tmul (b : A ⧸ I) (e : E) :
    leftModBaseChangeEquiv k I E (tmul k A b e) = b • LeftModBaseChange.mk k I e := by
  simp [leftModBaseChangeEquiv, lift_tmul]

/-- Evaluation of `(leftModBaseChangeEquiv k I E).symm` on `mk`. -/
@[simp] theorem leftModBaseChangeEquiv_symm_mk (e : E) :
    (leftModBaseChangeEquiv k I E).symm (LeftModBaseChange.mk k I e) =
      tmul k A (1 : A ⧸ I) e := by
  simp [leftModBaseChangeEquiv]

/-- `leftModBaseChangeEquiv` is left `(A ⧸ I)`-linear for the outer left action. -/
@[simp] theorem leftModBaseChangeEquiv_smul (b : A ⧸ I)
    (x : BalancedTensorProduct k A (A ⧸ I) E) :
    let _ := quotientRightSMulCommClass I
    let _ := BalancedTensorProduct.leftModule (k := k) (A := A) (M := A ⧸ I) (N := E) (A ⧸ I)
    leftModBaseChangeEquiv k I E (b • x) = b • leftModBaseChangeEquiv k I E x := by
  dsimp only; let _ := quotientRightSMulCommClass I
  let _ := BalancedTensorProduct.leftModule (k := k) (A := A) (M := A ⧸ I) (N := E) (A ⧸ I)
  induction x using BalancedTensorProduct.induction_on with
  | ht _ _ => rw [smul_tmul_left, leftModBaseChangeEquiv_tmul, leftModBaseChangeEquiv_tmul,
      smul_eq_mul, mul_smul]
  | ha _ _ hx hy => simp only [smul_add, map_add, hx, hy]
end LeftModBaseChange

/-! ### Bimodule base change (`q_!(V) = V / (I V + V I)`) -/
section BimodBaseChange
variable (k : Type*) {A : Type*} [CommRing k] [Ring A] (I : TwoSidedIdeal A)
  (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
/-- The `k`-submodule `I • V + V • I ⊆ V` spanned by left and right `I`-multiples. -/
def twoSidedIdealSubmodule : Submodule k V :=
  Submodule.span k
    {x | (∃ a ∈ I, ∃ v : V, x = a • v) ∨ (∃ a ∈ I, ∃ v : V, x = op a • v)}

/-- Every left multiple `a • v` with `a ∈ I` lies in `twoSidedIdealSubmodule k I V`. -/
theorem smul_left_mem_twoSidedIdealSubmodule {a : A} (ha : a ∈ I) (v : V) :
    a • v ∈ twoSidedIdealSubmodule k I V := Submodule.subset_span (Or.inl ⟨a, ha, v, rfl⟩)

/-- Every right multiple `op a • v` with `a ∈ I` lies in `twoSidedIdealSubmodule k I V`. -/
theorem smul_right_mem_twoSidedIdealSubmodule {a : A} (ha : a ∈ I) (v : V) :
    op a • v ∈ twoSidedIdealSubmodule k I V :=
  Submodule.subset_span (Or.inr ⟨a, ha, v, rfl⟩)

/-- `twoSidedIdealSubmodule k I V` is closed under the left `A`-action. -/
theorem twoSidedIdealSubmodule_smul_left_mem [Algebra k A] [SMulCommClass A Aᵐᵒᵖ V]
    [IsScalarTower k A V] (a : A) {x : V} (hx : x ∈ twoSidedIdealSubmodule k I V) :
    a • x ∈ twoSidedIdealSubmodule k I V := span_smul_mem a hx fun _ hy ↦ by
  rcases hy with ⟨b, hb, v, rfl⟩ | ⟨b, hb, v, rfl⟩
  · rw [← mul_smul]; exact smul_left_mem_twoSidedIdealSubmodule k I V (I.mul_mem_left a b hb) v
  · rw [smul_comm]; exact smul_right_mem_twoSidedIdealSubmodule k I V hb (a • v)

/-- `twoSidedIdealSubmodule k I V` is closed under the right `Aᵐᵒᵖ`-action. -/
theorem twoSidedIdealSubmodule_smul_right_mem [Algebra k A] [SMulCommClass A Aᵐᵒᵖ V]
    [IsScalarTower k Aᵐᵒᵖ V] (a : Aᵐᵒᵖ) {x : V}
    (hx : x ∈ twoSidedIdealSubmodule k I V) :
    a • x ∈ twoSidedIdealSubmodule k I V := by
  obtain ⟨a, rfl⟩ := op_surjective a; exact span_smul_mem (op a) hx fun _ hy ↦ by
    rcases hy with ⟨b, hb, v, rfl⟩ | ⟨b, hb, v, rfl⟩
    · rw [← smul_comm]; exact smul_left_mem_twoSidedIdealSubmodule k I V hb (op a • v)
    · rw [← mul_smul, ← op_mul]
      exact smul_right_mem_twoSidedIdealSubmodule k I V (I.mul_mem_right b a hb) v

/-- Bimodule base change `q_!(V)` along `A → A ⧸ I`, realized as `V / (I V + V I)`. -/
abbrev BimodBaseChange := V ⧸ twoSidedIdealSubmodule k I V
namespace BimodBaseChange
variable {V}
/-- The canonical quotient `k`-linear map `V →ₗ[k] BimodBaseChange k I V`. -/
def mk : V →ₗ[k] BimodBaseChange k I V := (twoSidedIdealSubmodule k I V).mkQ

/-- The canonical quotient map `BimodBaseChange.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk k I (V := V)) :=
  (twoSidedIdealSubmodule k I V).mkQ_surjective

/-- Induction principle on `BimodBaseChange k I V` along `mk`. -/
@[elab_as_elim] theorem induction_on {P : BimodBaseChange k I V → Prop}
    (x : BimodBaseChange k I V) (h : ∀ v : V, P (mk k I v)) : P x :=
  let ⟨v, hv⟩ := mk_surjective k I x; hv ▸ h v

/-- Left multiples `a • v` with `a ∈ I` vanish in `BimodBaseChange k I V`. -/
theorem mk_eq_zero_of_mem_ideal_left {a : A} (ha : a ∈ I) (v : V) : mk k I (a • v) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (smul_left_mem_twoSidedIdealSubmodule k I V ha v)

/-- Right multiples `op a • v` with `a ∈ I` vanish in `BimodBaseChange k I V`. -/
theorem mk_eq_zero_of_mem_ideal_right {a : A} (ha : a ∈ I) (v : V) : mk k I (op a • v) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (smul_right_mem_twoSidedIdealSubmodule k I V ha v)

/-- Two `k`-linear maps out of `BimodBaseChange k I V` agree if they agree on `mk`. -/
@[ext high] theorem hom_ext {P : Type*} [AddCommGroup P] [Module k P]
    {f g : BimodBaseChange k I V →ₗ[k] P}
    (h : ∀ v : V, f (mk k I v) = g (mk k I v)) : f = g :=
  (twoSidedIdealSubmodule k I V).linearMap_qext (LinearMap.ext h)

/-- Universal property of `BimodBaseChange`: maps vanishing on `I • V` and `V • I` descend. -/
def lift {P : Type*} [AddCommGroup P] [Module k P] (f : V →ₗ[k] P)
    (hL : ∀ a ∈ I, ∀ v : V, f (a • v) = 0)
    (hR : ∀ a ∈ I, ∀ v : V, f (op a • v) = 0) :
    BimodBaseChange k I V →ₗ[k] P :=
  (twoSidedIdealSubmodule k I V).liftQ f <| Submodule.span_le.2 fun _ hy ↦ by
    rcases hy with ⟨a, ha, v, rfl⟩ | ⟨a, ha, v, rfl⟩; exacts [hL a ha v, hR a ha v]

/-- Evaluation of `BimodBaseChange.lift` on `mk`. -/
@[simp] theorem lift_mk {P : Type*} [AddCommGroup P] [Module k P] (f : V →ₗ[k] P)
    (hL : ∀ a ∈ I, ∀ v : V, f (a • v) = 0)
    (hR : ∀ a ∈ I, ∀ v : V, f (op a • v) = 0) (v : V) :
    lift k I f hL hR (mk k I v) = f v := (rfl)
section Actions
variable [Algebra k A] [SMulCommClass A Aᵐᵒᵖ V]
instance instModuleLeft [IsScalarTower k A V] : Module (A ⧸ I) (BimodBaseChange k I V) :=
  quotientModLeft (k := k) I _ (twoSidedIdealSubmodule_smul_left_mem k I V)
    fun _ ha ↦ smul_left_mem_twoSidedIdealSubmodule k I V ha

instance instModuleRight [IsScalarTower k Aᵐᵒᵖ V] :
    Module (A ⧸ I)ᵐᵒᵖ (BimodBaseChange k I V) :=
  quotientModRight (k := k) I _ (twoSidedIdealSubmodule_smul_right_mem k I V)
    fun _ ha ↦ smul_right_mem_twoSidedIdealSubmodule k I V ha

/-- `BimodBaseChange.mk` intertwines the left `A`-action with the left `A ⧸ I`-action. -/
@[simp] theorem mk_smul_left [IsScalarTower k A V] (a : A) (v : V) :
    mk k I (a • v) = TwoSidedIdeal.Quotient.mk I a • mk k I v :=
  (quotientModLeft_smul I _ (twoSidedIdealSubmodule_smul_left_mem k I V)
    (fun _ ha ↦ smul_left_mem_twoSidedIdealSubmodule k I V ha) a v).symm

/-- `BimodBaseChange.mk` intertwines the right `Aᵐᵒᵖ`-action with the right
`(A ⧸ I)ᵐᵒᵖ`-action. -/
@[simp] theorem mk_smul_right [IsScalarTower k Aᵐᵒᵖ V] (a : A) (v : V) :
    mk k I (op a • v) = op (TwoSidedIdeal.Quotient.mk I a) • mk k I v :=
  (quotientModRight_smul I _ (twoSidedIdealSubmodule_smul_right_mem k I V)
    (fun _ ha ↦ smul_right_mem_twoSidedIdealSubmodule k I V ha) a v).symm

instance instSMulCommClass [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] :
    SMulCommClass (A ⧸ I) (A ⧸ I)ᵐᵒᵖ (BimodBaseChange k I V) := ⟨fun b₁ b₂ x ↦ by
  obtain ⟨b₂, rfl⟩ := op_surjective b₂; obtain ⟨_, rfl⟩ := qMk_surj I b₁
  obtain ⟨_, rfl⟩ := qMk_surj I b₂; obtain ⟨_, rfl⟩ := mk_surjective k I x
  rw [← mk_smul_right, ← mk_smul_left, ← mk_smul_left, ← mk_smul_right, smul_comm]⟩

instance instIsScalarTowerLeft [IsScalarTower k A V] :
    IsScalarTower k (A ⧸ I) (BimodBaseChange k I V) := ⟨fun _ b x ↦ by
  obtain ⟨_, rfl⟩ := qMk_surj I b; obtain ⟨_, rfl⟩ := mk_surjective k I x
  rw [← quotient_mk_smul, ← mk_smul_left, smul_assoc, map_smul, mk_smul_left]⟩

instance instIsScalarTowerRight [IsScalarTower k Aᵐᵒᵖ V] :
    IsScalarTower k (A ⧸ I)ᵐᵒᵖ (BimodBaseChange k I V) := ⟨fun _ b x ↦ by
  obtain ⟨b, rfl⟩ := op_surjective b; obtain ⟨_, rfl⟩ := qMk_surj I b
  obtain ⟨_, rfl⟩ := mk_surjective k I x
  rw [← op_smul, ← quotient_mk_smul, ← mk_smul_right, op_smul, smul_assoc, map_smul,
    mk_smul_right]⟩
end Actions
section Map
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [Module Aᵐᵒᵖ W]
  (φ : V →ₗ[k] W) (hL : ∀ (a : A) (v : V), φ (a • v) = a • φ v)
  (hR : ∀ (a : A) (v : V), φ (op a • v) = op a • φ v)
/-- Functoriality `q_!(φ)` of `BimodBaseChange` on `(A, A)`-bimodule maps. -/
def map : BimodBaseChange k I V →ₗ[k] BimodBaseChange k I W := lift k I ((mk k I).comp φ)
  (fun _ ha _ ↦ (congrArg (mk k I) (hL _ _)).trans (mk_eq_zero_of_mem_ideal_left k I ha _))
  (fun _ ha _ ↦ (congrArg (mk k I) (hR _ _)).trans (mk_eq_zero_of_mem_ideal_right k I ha _))

/-- Evaluation of `BimodBaseChange.map` on `mk`. -/
@[simp] theorem map_mk (v : V) : map k I φ hL hR (mk k I v) = mk k I (φ v) := (rfl)

/-- `BimodBaseChange.map` is left `(A ⧸ I)`-linear. -/
@[simp] theorem map_smul_left [Algebra k A] [SMulCommClass A Aᵐᵒᵖ V]
    [SMulCommClass A Aᵐᵒᵖ W] [IsScalarTower k A V] [IsScalarTower k A W] (b : A ⧸ I)
    (x : BimodBaseChange k I V) : map k I φ hL hR (b • x) = b • map k I φ hL hR x := by
  obtain ⟨_, rfl⟩ := qMk_surj I b; obtain ⟨_, rfl⟩ := mk_surjective k I x
  rw [← mk_smul_left, map_mk, hL, mk_smul_left, map_mk]

/-- `BimodBaseChange.map` is right `(A ⧸ I)ᵐᵒᵖ`-linear. -/
@[simp] theorem map_smul_right [Algebra k A] [SMulCommClass A Aᵐᵒᵖ V]
    [SMulCommClass A Aᵐᵒᵖ W] [IsScalarTower k Aᵐᵒᵖ V] [IsScalarTower k Aᵐᵒᵖ W]
    (b : (A ⧸ I)ᵐᵒᵖ) (x : BimodBaseChange k I V) :
    map k I φ hL hR (b • x) = b • map k I φ hL hR x := by
  obtain ⟨b, rfl⟩ := op_surjective b; obtain ⟨_, rfl⟩ := qMk_surj I b
  obtain ⟨_, rfl⟩ := mk_surjective k I x
  rw [← mk_smul_right, map_mk, hR, mk_smul_right, map_mk]
end Map
end BimodBaseChange

/-! ### Unit and tensor-product identifications for `BimodBaseChange` -/
section BimodTensorAndUnit
variable [Algebra k A]
/-- Canonical `k`-linear equivalence `BimodBaseChange k I A ≃ₗ[k] A ⧸ I` sending
`[a] ↦ [a]`. -/
def bimodBaseChangeUnitEquiv : BimodBaseChange k I A ≃ₗ[k] (A ⧸ I) :=
  let q : A →ₗ[k] (A ⧸ I) :=
    { toFun := TwoSidedIdeal.Quotient.mk I, map_add' := map_add _, map_smul' := quotient_mk_smul I }
  LinearEquiv.ofLinearMap (BimodBaseChange.lift k I q
      (fun _ ha _ ↦ by simp [q, TwoSidedIdeal.Quotient.eq_zero_iff_mem.2 ha])
      (fun _ ha _ ↦ by simp [q, TwoSidedIdeal.Quotient.eq_zero_iff_mem.2 ha]))
    (quotientLiftLinearMap I (BimodBaseChange.mk k I) fun _ ha ↦ by
      simpa using BimodBaseChange.mk_eq_zero_of_mem_ideal_left k I ha (1 : A))
    (LinearMap.ext fun b ↦ by
      obtain ⟨_, rfl⟩ := qMk_surj I b; rw [LinearMap.comp_apply, quotientLiftLinearMap_mk]; rfl)
    (BimodBaseChange.hom_ext k I fun _ ↦ by
      rw [LinearMap.comp_apply, BimodBaseChange.lift_mk]; exact quotientLiftLinearMap_mk I _ _ _)

/-- Evaluation of `bimodBaseChangeUnitEquiv` on `BimodBaseChange.mk`. -/
@[simp] theorem bimodBaseChangeUnitEquiv_mk (a : A) :
    bimodBaseChangeUnitEquiv k I (BimodBaseChange.mk k I a) = TwoSidedIdeal.Quotient.mk I a := (rfl)

/-- Evaluation of `(bimodBaseChangeUnitEquiv k I).symm` on `TwoSidedIdeal.Quotient.mk`. -/
@[simp] theorem bimodBaseChangeUnitEquiv_symm_mk (a : A) :
    (bimodBaseChangeUnitEquiv k I).symm (TwoSidedIdeal.Quotient.mk I a) =
      BimodBaseChange.mk k I a := by simp [bimodBaseChangeUnitEquiv, quotientLiftLinearMap_mk]

/-- `bimodBaseChangeUnitEquiv` is left `(A ⧸ I)`-equivariant. -/
@[simp] theorem bimodBaseChangeUnitEquiv_smul_left (b : A ⧸ I) (x : BimodBaseChange k I A) :
    bimodBaseChangeUnitEquiv k I (b • x) = b • bimodBaseChangeUnitEquiv k I x := by
  obtain ⟨_, rfl⟩ := qMk_surj I b; obtain ⟨_, rfl⟩ := BimodBaseChange.mk_surjective k I x
  rw [← BimodBaseChange.mk_smul_left, bimodBaseChangeUnitEquiv_mk, bimodBaseChangeUnitEquiv_mk,
    smul_eq_mul, smul_eq_mul, map_mul]

/-- `bimodBaseChangeUnitEquiv` is right `(A ⧸ I)ᵐᵒᵖ`-equivariant. -/
@[simp] theorem bimodBaseChangeUnitEquiv_smul_right (b : (A ⧸ I)ᵐᵒᵖ)
    (x : BimodBaseChange k I A) :
    bimodBaseChangeUnitEquiv k I (b • x) = b • bimodBaseChangeUnitEquiv k I x := by
  obtain ⟨b, rfl⟩ := op_surjective b; obtain ⟨_, rfl⟩ := qMk_surj I b
  obtain ⟨_, rfl⟩ := BimodBaseChange.mk_surjective k I x
  rw [← BimodBaseChange.mk_smul_right, bimodBaseChangeUnitEquiv_mk, bimodBaseChangeUnitEquiv_mk,
    MulOpposite.smul_eq_mul_unop, MulOpposite.smul_eq_mul_unop, unop_op, unop_op, map_mul]
variable [SMulCommClass A Aᵐᵒᵖ V]
attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftSMulCommClass BalancedTensorProduct.rightSMulCommClass
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass
section TensorHelper
variable [IsScalarTower k Aᵐᵒᵖ V] {N : Type*} [AddCommGroup N] [Module k N] [Module A N]
  (T : Submodule k N) [Module (A ⧸ I) (N ⧸ T)]
  (hmk : ∀ (a : A) (n : N), T.mkQ (a • n) = TwoSidedIdeal.Quotient.mk I a • T.mkQ n)
private def tensorQuotLift : BalancedTensorProduct k A V N →ₗ[k]
    BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (N ⧸ T) :=
  BalancedTensorProduct.lift (((BalancedTensorProduct.mk k (A ⧸ I)).comp
    (BimodBaseChange.mk k I)).compl₂ T.mkQ) fun _ _ _ ↦ by
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, BalancedTensorProduct.mk_apply,
        BimodBaseChange.mk_smul_right, hmk]; exact balance k (A ⧸ I) _ _ _

private lemma tensorQuotLift_tmul (v : V) (n : N) : tensorQuotLift k I V T hmk (tmul k A v n) =
    tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (T.mkQ n) := by simp [tensorQuotLift, lift_tmul]

private lemma tensorQuotLift_smul_left [IsScalarTower k A V] {a : A} (ha : a ∈ I)
    (x : BalancedTensorProduct k A V N) : tensorQuotLift k I V T hmk (a • x) = 0 := by
  induction x using BalancedTensorProduct.induction_on with
  | ht v _ => rw [smul_tmul_left, tensorQuotLift_tmul,
      BimodBaseChange.mk_eq_zero_of_mem_ideal_left k I ha v, zero_tmul]
  | ha _ _ hx hy => simp only [smul_add, map_add, hx, hy, add_zero]

private lemma tensorQuotLift_surjective : Function.Surjective (tensorQuotLift k I V T hmk) := by
  intro z; induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    obtain ⟨v, rfl⟩ := BimodBaseChange.mk_surjective k I x
    obtain ⟨n, rfl⟩ := T.mkQ_surjective y; exact ⟨_, tensorQuotLift_tmul k I V T hmk v n⟩
  | ha _ _ h₁ h₂ =>
    rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; exact ⟨_, map_add _ _ _⟩
section Equiv
variable (S : Submodule k (BalancedTensorProduct k A V N))
  (hS_L : ∀ a ∈ I, ∀ (v : V) (n : N), tmul k A (a • v) n ∈ S)
  (hS_mid : ∀ a ∈ I, ∀ (v : V) (n : N), tmul k A (op a • v) n ∈ S)
  (hS_T : ∀ (v : V) {n : N}, n ∈ T → tmul k A v n ∈ S)
  (inv : (BalancedTensorProduct k A V N ⧸ S) →ₗ[k]
    BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (N ⧸ T))
  (hinv : ∀ (v : V) (n : N),
    inv (S.mkQ (tmul k A v n)) = tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (T.mkQ n))
private def tensorQuotEquiv :
    BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (N ⧸ T) ≃ₗ[k]
      BalancedTensorProduct k A V N ⧸ S :=
  let pre : V →ₗ[k] (N ⧸ T) →ₗ[k] (BalancedTensorProduct k A V N ⧸ S) :=
    { toFun v := T.liftQ (S.mkQ.comp (BalancedTensorProduct.mk k A v)) fun n hn ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, BalancedTensorProduct.mk_apply]
        exact (Submodule.Quotient.mk_eq_zero S).2 (hS_T v hn)
      map_add' _ _ := T.linearMap_qext <| LinearMap.ext fun _ ↦ by simp [map_add]
      map_smul' _ _ := T.linearMap_qext <| LinearMap.ext fun _ ↦ by simp [map_smul] }
  have hpre (v : V) (n : N) : pre v (T.mkQ n) = S.mkQ (tmul k A v n) := by simp [pre]
  let bil := BimodBaseChange.lift k I pre
    (fun a ha v ↦ T.linearMap_qext <| LinearMap.ext fun n ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hpre]
      exact (Submodule.Quotient.mk_eq_zero S).2 (hS_L a ha v n))
    (fun a ha v ↦ T.linearMap_qext <| LinearMap.ext fun n ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hpre]
      exact (Submodule.Quotient.mk_eq_zero S).2 (hS_mid a ha v n))
  LinearEquiv.ofLinearMap (BalancedTensorProduct.lift bil fun b x y ↦ by
      obtain ⟨_, rfl⟩ := qMk_surj I b
      obtain ⟨_, rfl⟩ := BimodBaseChange.mk_surjective k I x
      obtain ⟨_, rfl⟩ := T.mkQ_surjective y; rw [← BimodBaseChange.mk_smul_right, ← hmk]
      change pre _ _ = pre _ _; rw [hpre, hpre, balance])
    inv (S.linearMap_qext <| LinearMap.ext fun z ↦ by
      induction z using BalancedTensorProduct.induction_on with
      | ht v n =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, hinv, lift_tmul]; exact hpre v n
      | ha _ _ h₁ h₂ =>
        simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at h₁ h₂ ⊢
        rw [h₁, h₂])
    (BalancedTensorProduct.hom_ext fun x y ↦ by
      obtain ⟨_, rfl⟩ := BimodBaseChange.mk_surjective k I x
      obtain ⟨_, rfl⟩ := T.mkQ_surjective y
      rw [LinearMap.comp_apply, lift_tmul, BimodBaseChange.lift_mk, hpre, LinearMap.id_apply]
      exact hinv _ _)

private lemma tensorQuotEquiv_tmul (v : V) (n : N) :
    tensorQuotEquiv k I V T hmk S hS_L hS_mid hS_T inv hinv
        (tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (T.mkQ n)) = S.mkQ (tmul k A v n) := by
  simp [tensorQuotEquiv, lift_tmul]

private lemma tensorQuotEquiv_smul_left [IsScalarTower k A V]
    [Module (A ⧸ I) (BalancedTensorProduct k A V N ⧸ S)]
    (hSmk : ∀ (a : A) (x : BalancedTensorProduct k A V N),
      S.mkQ (a • x) = TwoSidedIdeal.Quotient.mk I a • S.mkQ x) (b : A ⧸ I)
    (z : BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (N ⧸ T)) :
    tensorQuotEquiv k I V T hmk S hS_L hS_mid hS_T inv hinv (b • z) =
      b • tensorQuotEquiv k I V T hmk S hS_L hS_mid hS_T inv hinv z := by
  obtain ⟨_, rfl⟩ := qMk_surj I b; induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    obtain ⟨_, rfl⟩ := BimodBaseChange.mk_surjective k I x
    obtain ⟨_, rfl⟩ := T.mkQ_surjective y
    rw [smul_tmul_left, ← BimodBaseChange.mk_smul_left, tensorQuotEquiv_tmul,
      tensorQuotEquiv_tmul, ← smul_tmul_left, hSmk]
  | ha _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
end Equiv
end TensorHelper
private lemma tmul_mem_of_right_le_left [IsScalarTower k A V] {N : Type*} [AddCommGroup N]
    [Module k N] [Module A N] (S : Submodule k (BalancedTensorProduct k A V N))
    (hS : ∀ a ∈ I, ∀ z : BalancedTensorProduct k A V N, a • z ∈ S)
    (hVI : ∀ a ∈ I, ∀ v : V, op a • v ∈ leftIdealSubmodule k I V) {a : A} (ha : a ∈ I)
    (v : V) (n : N) : tmul k A (op a • v) n ∈ S :=
  BalancedTensorProduct.mk_apply k A (op a • v) n ▸
    (show leftIdealSubmodule k I V ≤ S.comap ((BalancedTensorProduct.mk k A).flip n) from
      Submodule.span_le.2 fun _ ⟨b, hb, w, hx⟩ ↦ by
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.flip_apply,
          BalancedTensorProduct.mk_apply, hx, ← smul_tmul_left]; exact hS b hb _) (hVI a ha v)
section BimodTensor
variable [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] (W : Type*) [AddCommGroup W]
  [Module k W] [Module A W] [Module Aᵐᵒᵖ W] [SMulCommClass A Aᵐᵒᵖ W]
  [IsScalarTower k A W]
private lemma bimodMkQ_smul (a : A) (w : W) : (twoSidedIdealSubmodule k I W).mkQ (a • w) =
    TwoSidedIdeal.Quotient.mk I a • (twoSidedIdealSubmodule k I W).mkQ w :=
  BimodBaseChange.mk_smul_left k I a w
variable [IsScalarTower k Aᵐᵒᵖ W]
omit [IsScalarTower k A V] in
private lemma tensorQuotLift_smul_right {a : A} (ha : a ∈ I) (x : BalancedTensorProduct k A V W) :
    tensorQuotLift k I V (twoSidedIdealSubmodule k I W) (bimodMkQ_smul k I W) (op a • x) = 0 := by
  induction x using BalancedTensorProduct.induction_on with
  | ht _ w => rw [smul_tmul_right, tensorQuotLift_tmul]; exact (congrArg (tmul k (A ⧸ I) _)
      (BimodBaseChange.mk_eq_zero_of_mem_ideal_right k I ha w)).trans (tmul_zero _ _ _)
  | ha _ _ hx hy => simp only [smul_add, map_add, hx, hy, add_zero]

/-- Canonical surjective `k`-linear map `q_!(V ⊗_A W) →ₗ[k] q_!(V) ⊗_{A ⧸ I} q_!(W)`. -/
def bimodBaseChangeTensorMap : BimodBaseChange k I (BalancedTensorProduct k A V W) →ₗ[k]
    BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (BimodBaseChange k I W) :=
  BimodBaseChange.lift k I (tensorQuotLift k I V _ (bimodMkQ_smul k I W))
    (fun _ ha ↦ tensorQuotLift_smul_left k I V _ _ ha)
    fun _ ha ↦ tensorQuotLift_smul_right k I V W ha

/-- Evaluation of `bimodBaseChangeTensorMap` on `[v ⊗_A w]`. -/
@[simp] theorem bimodBaseChangeTensorMap_mk_tmul (v : V) (w : W) :
    bimodBaseChangeTensorMap k I V W (BimodBaseChange.mk k I (tmul k A v w)) =
      tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (BimodBaseChange.mk k I w) :=
  tensorQuotLift_tmul k I V _ (bimodMkQ_smul k I W) v w

/-- `bimodBaseChangeTensorMap` is always surjective. -/
theorem bimodBaseChangeTensorMap_surjective :
    Function.Surjective (bimodBaseChangeTensorMap k I V W) := fun z ↦
  let ⟨x, hx⟩ := tensorQuotLift_surjective k I V _ (bimodMkQ_smul k I W) z; ⟨.mk k I x, hx⟩

omit [IsScalarTower k Aᵐᵒᵖ V] [IsScalarTower k A W] in
/-- If `V • I ⊆ I • V`, middle-ideal compatibility for `bimodBaseChangeTensorEquiv` holds. -/
theorem mem_twoSidedIdealSubmodule_tmul_of_right_le_left
    (hVI : ∀ a ∈ I, ∀ v : V, op a • v ∈ leftIdealSubmodule k I V) {a : A} (ha : a ∈ I)
    (v : V) (w : W) :
    tmul k A (op a • v) w ∈ twoSidedIdealSubmodule k I (BalancedTensorProduct k A V W) :=
  tmul_mem_of_right_le_left k I V _ (fun _ hb _ ↦ smul_left_mem_twoSidedIdealSubmodule k I _ hb _)
    hVI ha v w
variable (h : ∀ a ∈ I, ∀ (v : V) (w : W),
  tmul k A (op a • v) w ∈ twoSidedIdealSubmodule k I (BalancedTensorProduct k A V W))
/-- Canonical `k`-linear equivalence `q_!(V) ⊗_{A ⧸ I} q_!(W) ≃ₗ[k] q_!(V ⊗_A W)` under
sharp middle-ideal compatibility `(op a • v) ⊗_A w ∈ I(V ⊗_A W) + (V ⊗_A W)I`. -/
def bimodBaseChangeTensorEquiv :
    BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (BimodBaseChange k I W) ≃ₗ[k]
      BimodBaseChange k I (BalancedTensorProduct k A V W) :=
  tensorQuotEquiv k I V (twoSidedIdealSubmodule k I W) (bimodMkQ_smul k I W)
    (twoSidedIdealSubmodule k I (BalancedTensorProduct k A V W))
    (fun _ ha _ _ ↦ by
      rw [← smul_tmul_left]; exact smul_left_mem_twoSidedIdealSubmodule k I _ ha _)
    h (fun v w hw ↦ BalancedTensorProduct.mk_apply k A v w ▸
      (show twoSidedIdealSubmodule k I W ≤ (twoSidedIdealSubmodule k I
          (BalancedTensorProduct k A V W)).comap (BalancedTensorProduct.mk k A v) from
        Submodule.span_le.2 fun _ hy ↦ by
          rw [SetLike.mem_coe, Submodule.mem_comap, BalancedTensorProduct.mk_apply]
          rcases hy with ⟨a, ha, u, rfl⟩ | ⟨a, ha, u, rfl⟩
          · rw [← balance]; exact h a ha v u
          · rw [← smul_tmul_right]; exact smul_right_mem_twoSidedIdealSubmodule k I _ ha _) hw)
    (bimodBaseChangeTensorMap k I V W) (bimodBaseChangeTensorMap_mk_tmul k I V W)

/-- Evaluation of `bimodBaseChangeTensorEquiv` on pure tensors. -/
@[simp] theorem bimodBaseChangeTensorEquiv_tmul (v : V) (w : W) :
    bimodBaseChangeTensorEquiv k I V W h
        (tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (BimodBaseChange.mk k I w)) =
      BimodBaseChange.mk k I (tmul k A v w) := tensorQuotEquiv_tmul k I V _ _ _ _ _ _ _ _ v w

/-- Evaluation of `(bimodBaseChangeTensorEquiv k I V W h).symm` on `[v ⊗_A w]`. -/
@[simp] theorem bimodBaseChangeTensorEquiv_symm_mk_tmul (v : V) (w : W) :
    (bimodBaseChangeTensorEquiv k I V W h).symm (BimodBaseChange.mk k I (tmul k A v w)) =
      tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (BimodBaseChange.mk k I w) :=
  bimodBaseChangeTensorMap_mk_tmul k I V W v w

/-- `bimodBaseChangeTensorEquiv` is left `(A ⧸ I)`-equivariant. -/
@[simp] theorem bimodBaseChangeTensorEquiv_smul_left (b : A ⧸ I)
    (z : BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (BimodBaseChange k I W)) :
    bimodBaseChangeTensorEquiv k I V W h (b • z) = b • bimodBaseChangeTensorEquiv k I V W h z :=
  tensorQuotEquiv_smul_left k I V _ _ _ _ _ _ _ _ (BimodBaseChange.mk_smul_left k I) b z

/-- `bimodBaseChangeTensorEquiv` is right `(A ⧸ I)ᵐᵒᵖ`-equivariant. -/
@[simp] theorem bimodBaseChangeTensorEquiv_smul_right (b : (A ⧸ I)ᵐᵒᵖ)
    (z : BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (BimodBaseChange k I W)) :
    bimodBaseChangeTensorEquiv k I V W h (b • z) =
      b • bimodBaseChangeTensorEquiv k I V W h z := by
  obtain ⟨b, rfl⟩ := op_surjective b; obtain ⟨_, rfl⟩ := qMk_surj I b
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    obtain ⟨_, rfl⟩ := BimodBaseChange.mk_surjective k I x
    obtain ⟨_, rfl⟩ := BimodBaseChange.mk_surjective k I y
    rw [smul_tmul_right, ← BimodBaseChange.mk_smul_right, bimodBaseChangeTensorEquiv_tmul,
      bimodBaseChangeTensorEquiv_tmul, ← smul_tmul_right, BimodBaseChange.mk_smul_right]
  | ha _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
end BimodTensor
section BimodLeftTensor
variable [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] (E : Type*) [AddCommGroup E]
  [Module k E] [Module A E] [IsScalarTower k A E]
private lemma leftMkQ_smul (a : A) (e : E) : (leftIdealSubmodule k I E).mkQ (a • e) =
    TwoSidedIdeal.Quotient.mk I a • (leftIdealSubmodule k I E).mkQ e :=
  LeftModBaseChange.mk_smul k I a e

/-- Canonical surjective `k`-linear map
`LeftModBaseChange k I (V ⊗_A E) →ₗ[k]`
`BimodBaseChange k I V ⊗_{A ⧸ I} LeftModBaseChange k I E`. -/
def bimodLeftBaseChangeTensorMap : LeftModBaseChange k I (BalancedTensorProduct k A V E) →ₗ[k]
    BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (LeftModBaseChange k I E) :=
  LeftModBaseChange.lift k I (tensorQuotLift k I V _ (leftMkQ_smul k I E))
    fun _ ha ↦ tensorQuotLift_smul_left k I V _ _ ha

/-- Evaluation of `bimodLeftBaseChangeTensorMap` on `[v ⊗_A e]`. -/
@[simp] theorem bimodLeftBaseChangeTensorMap_mk_tmul (v : V) (e : E) :
    bimodLeftBaseChangeTensorMap k I V E (LeftModBaseChange.mk k I (tmul k A v e)) =
      tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (LeftModBaseChange.mk k I e) :=
  tensorQuotLift_tmul k I V _ (leftMkQ_smul k I E) v e

/-- `bimodLeftBaseChangeTensorMap` is always surjective. -/
theorem bimodLeftBaseChangeTensorMap_surjective :
    Function.Surjective (bimodLeftBaseChangeTensorMap k I V E) := fun z ↦
  let ⟨x, hx⟩ := tensorQuotLift_surjective k I V _ (leftMkQ_smul k I E) z; ⟨.mk k I x, hx⟩

omit [IsScalarTower k Aᵐᵒᵖ V] [IsScalarTower k A E] in
/-- If `V • I ⊆ I • V`, middle-ideal compatibility for `bimodLeftBaseChangeTensorEquiv` holds.
-/
theorem mem_leftIdealSubmodule_tmul_of_right_le_left
    (hVI : ∀ a ∈ I, ∀ v : V, op a • v ∈ leftIdealSubmodule k I V) {a : A} (ha : a ∈ I)
    (v : V) (e : E) :
    tmul k A (op a • v) e ∈ leftIdealSubmodule k I (BalancedTensorProduct k A V E) :=
  tmul_mem_of_right_le_left k I V _ (fun _ hb _ ↦ smul_mem_leftIdealSubmodule k I _ hb _)
    hVI ha v e
variable (h : ∀ a ∈ I, ∀ (v : V) (e : E),
  tmul k A (op a • v) e ∈ leftIdealSubmodule k I (BalancedTensorProduct k A V E))
/-- Canonical `k`-linear equivalence
`q_!(V) ⊗_{A ⧸ I} (E / I E) ≃ₗ[k] (V ⊗_A E) / I(V ⊗_A E)` under sharp middle-ideal
compatibility `(op a • v) ⊗_A e ∈ I(V ⊗_A E)`. -/
def bimodLeftBaseChangeTensorEquiv :
    BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (LeftModBaseChange k I E) ≃ₗ[k]
      LeftModBaseChange k I (BalancedTensorProduct k A V E) :=
  tensorQuotEquiv k I V (leftIdealSubmodule k I E) (leftMkQ_smul k I E)
    (leftIdealSubmodule k I (BalancedTensorProduct k A V E))
    (fun _ ha _ _ ↦ by rw [← smul_tmul_left]; exact smul_mem_leftIdealSubmodule k I _ ha _)
    h (fun v e he ↦ BalancedTensorProduct.mk_apply k A v e ▸
      (show leftIdealSubmodule k I E ≤ (leftIdealSubmodule k I
          (BalancedTensorProduct k A V E)).comap (BalancedTensorProduct.mk k A v) from
        Submodule.span_le.2 fun _ ⟨a, ha, u, hx⟩ ↦ by
          rw [SetLike.mem_coe, Submodule.mem_comap, BalancedTensorProduct.mk_apply, hx, ← balance]
          exact h a ha v u) he)
    (bimodLeftBaseChangeTensorMap k I V E) (bimodLeftBaseChangeTensorMap_mk_tmul k I V E)

/-- Evaluation of `bimodLeftBaseChangeTensorEquiv` on pure tensors. -/
@[simp] theorem bimodLeftBaseChangeTensorEquiv_tmul (v : V) (e : E) :
    bimodLeftBaseChangeTensorEquiv k I V E h
        (tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (LeftModBaseChange.mk k I e)) =
      LeftModBaseChange.mk k I (tmul k A v e) := tensorQuotEquiv_tmul k I V _ _ _ _ _ _ _ _ v e

/-- Evaluation of `(bimodLeftBaseChangeTensorEquiv k I V E h).symm` on `[v ⊗_A e]`. -/
@[simp] theorem bimodLeftBaseChangeTensorEquiv_symm_mk_tmul (v : V) (e : E) :
    (bimodLeftBaseChangeTensorEquiv k I V E h).symm (LeftModBaseChange.mk k I (tmul k A v e)) =
      tmul k (A ⧸ I) (BimodBaseChange.mk k I v) (LeftModBaseChange.mk k I e) :=
  bimodLeftBaseChangeTensorMap_mk_tmul k I V E v e

/-- `bimodLeftBaseChangeTensorEquiv` is left `(A ⧸ I)`-equivariant. -/
@[simp] theorem bimodLeftBaseChangeTensorEquiv_smul (b : A ⧸ I)
    (z : BalancedTensorProduct k (A ⧸ I) (BimodBaseChange k I V) (LeftModBaseChange k I E)) :
    bimodLeftBaseChangeTensorEquiv k I V E h (b • z) =
      b • bimodLeftBaseChangeTensorEquiv k I V E h z :=
  tensorQuotEquiv_smul_left k I V _ _ _ _ _ _ _ _ (LeftModBaseChange.mk_smul k I) b z
end BimodLeftTensor
end BimodTensorAndUnit
end BimodBaseChange

/-! ### Conormal subbimodule and quotient first-order differential calculus -/
section QuotientCalculus
variable {k A Ω : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup Ω] [Module k Ω]
  [Module A Ω] [Module Aᵐᵒᵖ Ω] [SMulCommClass A Aᵐᵒᵖ Ω] [IsScalarTower k A Ω]
  [IsScalarTower k Aᵐᵒᵖ Ω]
section WithIdeal
variable (I : TwoSidedIdeal A) (d : BimoduleDerivation k A Ω)
/-- The conormal subbimodule `B [d I] B ⊆ BimodBaseChange k I Ω` generated by `[d a]`
(`a ∈ I`). -/
def conormalSubmodule : Submodule k (BimodBaseChange k I Ω) := Submodule.span k
  {x | ∃ (b₁ b₂ : A ⧸ I) (a : A),
    a ∈ I ∧ x = b₁ • op b₂ • BimodBaseChange.mk k I (d a)}

/-- For any `a ∈ I`, the image `[d a]` lies in `conormalSubmodule I d`. -/
theorem mk_deriv_mem_conormalSubmodule {a : A} (ha : a ∈ I) :
    BimodBaseChange.mk k I (d a) ∈ conormalSubmodule I d :=
  Submodule.subset_span ⟨1, 1, a, ha, by simp⟩

/-- `conormalSubmodule I d` is closed under the left `(A ⧸ I)`-action. -/
theorem conormalSubmodule_smul_left_mem (b : A ⧸ I) {x : BimodBaseChange k I Ω}
    (hx : x ∈ conormalSubmodule I d) : b • x ∈ conormalSubmodule I d :=
  span_smul_mem b hx fun _ ⟨b₁, b₂, a, ha, hy⟩ ↦ by
    rw [hy, ← mul_smul]; exact Submodule.subset_span ⟨b * b₁, b₂, a, ha, rfl⟩

/-- `conormalSubmodule I d` is closed under the right `(A ⧸ I)ᵐᵒᵖ`-action. -/
theorem conormalSubmodule_smul_right_mem (b : (A ⧸ I)ᵐᵒᵖ) {x : BimodBaseChange k I Ω}
    (hx : x ∈ conormalSubmodule I d) : b • x ∈ conormalSubmodule I d := by
  obtain ⟨b, rfl⟩ := op_surjective b
  exact span_smul_mem (op b) hx fun _ ⟨b₁, b₂, a, ha, hy⟩ ↦ by
    rw [hy, ← smul_comm, ← mul_smul, ← op_mul]
    exact Submodule.subset_span ⟨b₁, b₂ * b, a, ha, rfl⟩

/-- The `(A ⧸ I)`-bimodule of quotient one-forms `Ω_B := q_!(Ω) / B [d I] B`. -/
abbrev QuotientOneForms := BimodBaseChange k I Ω ⧸ conormalSubmodule I d

/-- The canonical projection `π : BimodBaseChange k I Ω →ₗ[k] QuotientOneForms I d`. -/
def quotientOneFormsProj : BimodBaseChange k I Ω →ₗ[k] QuotientOneForms I d :=
  (conormalSubmodule I d).mkQ

/-- The canonical projection `quotientOneFormsProj I d` is surjective. -/
theorem quotientOneFormsProj_surjective : Function.Surjective (quotientOneFormsProj I d) :=
  (conormalSubmodule I d).mkQ_surjective

/-- The kernel of `quotientOneFormsProj I d` is precisely `conormalSubmodule I d`. -/
theorem ker_quotientOneFormsProj :
    LinearMap.ker (quotientOneFormsProj I d) = conormalSubmodule I d :=
  (conormalSubmodule I d).ker_mkQ

/-- For `a ∈ I`, the image `[d a]` vanishes under `quotientOneFormsProj I d`. -/
theorem quotientOneFormsProj_mk_deriv_of_mem {a : A} (ha : a ∈ I) :
    quotientOneFormsProj I d (BimodBaseChange.mk k I (d a)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (mk_deriv_mem_conormalSubmodule I d ha)

/-- Universal property of `QuotientOneForms`: maps vanishing on `conormalSubmodule I d` descend. -/
def QuotientOneForms.lift {P : Type*} [AddCommGroup P] [Module k P]
    (f : BimodBaseChange k I Ω →ₗ[k] P) (hf : ∀ x ∈ conormalSubmodule I d, f x = 0) :
    QuotientOneForms I d →ₗ[k] P := (conormalSubmodule I d).liftQ f fun x hx ↦ hf x hx

/-- Evaluation of `QuotientOneForms.lift` on `quotientOneFormsProj`. -/
@[simp] theorem QuotientOneForms.lift_proj {P : Type*} [AddCommGroup P] [Module k P]
    (f : BimodBaseChange k I Ω →ₗ[k] P) (hf : ∀ x ∈ conormalSubmodule I d, f x = 0)
    (y : BimodBaseChange k I Ω) :
    QuotientOneForms.lift I d f hf (quotientOneFormsProj I d y) = f y := (rfl)

instance QuotientOneForms.instModuleLeft : Module (A ⧸ I) (QuotientOneForms I d) :=
  submoduleQuotModule (conormalSubmodule I d) (conormalSubmodule_smul_left_mem I d)

instance QuotientOneForms.instModuleRight : Module (A ⧸ I)ᵐᵒᵖ (QuotientOneForms I d) :=
  submoduleQuotModule (conormalSubmodule I d) (conormalSubmodule_smul_right_mem I d)

/-- `quotientOneFormsProj` is left `(A ⧸ I)`-linear. -/
@[simp] theorem quotientOneFormsProj_smul_left (b : A ⧸ I) (x : BimodBaseChange k I Ω) :
    quotientOneFormsProj I d (b • x) = b • quotientOneFormsProj I d x := (rfl)

/-- `quotientOneFormsProj` is right `(A ⧸ I)ᵐᵒᵖ`-linear. -/
@[simp] theorem quotientOneFormsProj_smul_right (b : (A ⧸ I)ᵐᵒᵖ)
    (x : BimodBaseChange k I Ω) :
    quotientOneFormsProj I d (b • x) = b • quotientOneFormsProj I d x := (rfl)

instance QuotientOneForms.instSMulCommClass :
    SMulCommClass (A ⧸ I) (A ⧸ I)ᵐᵒᵖ (QuotientOneForms I d) := ⟨fun _ _ x ↦ by
  obtain ⟨_, rfl⟩ := quotientOneFormsProj_surjective I d x
  exact congrArg (quotientOneFormsProj I d) (smul_comm _ _ _)⟩

instance QuotientOneForms.instIsScalarTowerLeft :
    IsScalarTower k (A ⧸ I) (QuotientOneForms I d) := ⟨fun _ _ x ↦ by
  obtain ⟨_, rfl⟩ := quotientOneFormsProj_surjective I d x
  exact congrArg (quotientOneFormsProj I d) (smul_assoc _ _ _)⟩

instance QuotientOneForms.instIsScalarTowerRight :
    IsScalarTower k (A ⧸ I)ᵐᵒᵖ (QuotientOneForms I d) := ⟨fun _ _ x ↦ by
  obtain ⟨_, rfl⟩ := quotientOneFormsProj_surjective I d x
  exact congrArg (quotientOneFormsProj I d) (smul_assoc _ _ _)⟩

/-- The induced bimodule derivation `d_B : A ⧸ I → QuotientOneForms I d` sending
`[a] ↦ [d a]`. -/
def quotientDerivation : BimoduleDerivation k (A ⧸ I) (QuotientOneForms I d) where
  toLinearMap := quotientLiftLinearMap I
    ((quotientOneFormsProj I d).comp ((BimodBaseChange.mk k I).comp d.toLinearMap))
    fun _ ha ↦ quotientOneFormsProj_mk_deriv_of_mem I d ha
  map_one_eq_zero' := by rw [← TwoSidedIdeal.Quotient.mk_one, quotientLiftLinearMap_mk]; simp
  leibniz' b₁ b₂ := by
    obtain ⟨_, rfl⟩ := qMk_surj I b₁; obtain ⟨_, rfl⟩ := qMk_surj I b₂
    rw [← map_mul, quotientLiftLinearMap_mk, quotientLiftLinearMap_mk, quotientLiftLinearMap_mk]
    simp only [LinearMap.comp_apply, BimoduleDerivation.coe_toLinearMap, d.leibniz, map_add,
      BimodBaseChange.mk_smul_left, BimodBaseChange.mk_smul_right,
      quotientOneFormsProj_smul_left, quotientOneFormsProj_smul_right]

/-- Evaluation of `quotientDerivation I d` on `TwoSidedIdeal.Quotient.mk I a`. -/
@[simp] theorem quotientDerivation_mk (a : A) :
    quotientDerivation I d (TwoSidedIdeal.Quotient.mk I a) =
      quotientOneFormsProj I d (BimodBaseChange.mk k I (d a)) := quotientLiftLinearMap_mk I _ _ a

/-- Uniqueness of the quotient bimodule derivation `quotientDerivation I d`: any derivation on
`A ⧸ I` into `QuotientOneForms I d` commuting with the quotient projections equals
`quotientDerivation I d`. -/
theorem quotientDerivation_unique (d' : BimoduleDerivation k (A ⧸ I) (QuotientOneForms I d))
    (hd' : ∀ a : A, d' (TwoSidedIdeal.Quotient.mk I a) =
      quotientOneFormsProj I d (BimodBaseChange.mk k I (d a))) :
    d' = quotientDerivation I d :=
  BimoduleDerivation.ext fun b ↦ by
    obtain ⟨a, rfl⟩ := qMk_surj I b
    rw [hd' a, quotientDerivation_mk]

/-- Surjectivity of a first-order differential calculus descends to the quotient. -/
theorem quotientDerivation_span_eq_top (hspan : Submodule.span A (Set.range d) = ⊤) :
    Submodule.span (A ⧸ I) (Set.range (quotientDerivation I d)) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro x; obtain ⟨y, rfl⟩ := quotientOneFormsProj_surjective I d x
  obtain ⟨ω, rfl⟩ := BimodBaseChange.mk_surjective k I y
  have hω : ω ∈ Submodule.span A (Set.range d) := hspan ▸ Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem _ hz =>
    rcases hz with ⟨a, rfl⟩; exact Submodule.subset_span ⟨_, quotientDerivation_mk ..⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ hz => rw [BimodBaseChange.mk_smul_left]; exact Submodule.smul_mem _ _ hz
end WithIdeal
/-- For any principal two-sided ideal `I = TwoSidedIdeal.span {f}`, the conormal subbimodule is
generated as an `(A ⧸ I)`-subbimodule by `[d f]`. -/
theorem conormalSubmodule_span_singleton (d : BimoduleDerivation k A Ω) (f : A) :
    conormalSubmodule (TwoSidedIdeal.span {f}) d = Submodule.span k
      {x | ∃ (b₁ b₂ : A ⧸ TwoSidedIdeal.span {f}),
        x = b₁ • op b₂ • BimodBaseChange.mk k (TwoSidedIdeal.span {f}) (d f)} := by
  set I := TwoSidedIdeal.span ({f} : Set A); set S : Submodule k (BimodBaseChange k I Ω) :=
    Submodule.span k
      {x | ∃ (b₁ b₂ : A ⧸ I), x = b₁ • op b₂ • BimodBaseChange.mk k I (d f)}
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ ⟨b₁, b₂, hx⟩ ↦
    hx ▸ Submodule.subset_span ⟨b₁, b₂, f, TwoSidedIdeal.subset_span rfl, rfl⟩)
  rw [conormalSubmodule, Submodule.span_le]; rintro _ ⟨b₁, b₂, a, ha, rfl⟩
  have hmem : BimodBaseChange.mk k I (d a) ∈ S :=
    (show (I : Set A) ⊆
        ((S.comap ((BimodBaseChange.mk k I).comp d.toLinearMap)).toAddSubgroup : Set A) by
      rw [TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff]
      intro x g hg y; rcases Set.mem_singleton_iff.1 hg with rfl
      have hgI : g ∈ I := TwoSidedIdeal.subset_span rfl
      change BimodBaseChange.mk k I (d (x * g * y)) ∈ S
      rw [d.leibniz, d.leibniz, smul_add, map_add, map_add,
        BimodBaseChange.mk_eq_zero_of_mem_ideal_left k I (I.mul_mem_left x g hgI), zero_add,
        ← mul_smul, ← op_mul,
        BimodBaseChange.mk_eq_zero_of_mem_ideal_right k I (I.mul_mem_right g y hgI), add_zero,
        ← smul_comm, BimodBaseChange.mk_smul_left, BimodBaseChange.mk_smul_right]
      exact Submodule.subset_span ⟨_, _, rfl⟩) ha
  refine span_smul_mem b₁ (span_smul_mem (op b₂) hmem fun _ ⟨_, _, hy⟩ ↦ ?_)
    fun _ ⟨_, _, hy⟩ ↦ ?_
  · rw [hy, ← smul_comm, ← mul_smul, ← op_mul]; exact Submodule.subset_span ⟨_, _, rfl⟩
  · rw [hy, ← mul_smul]; exact Submodule.subset_span ⟨_, _, rfl⟩

/-- When `I = TwoSidedIdeal.span {f}` and `[d f]` is central in `BimodBaseChange k I Ω`, the
conormal subbimodule consists precisely of left `(A ⧸ I)`-multiples of `[d f]`. -/
theorem conormalSubmodule_of_central (d : BimoduleDerivation k A Ω) (f : A)
    (hcent : ∀ b : A ⧸ TwoSidedIdeal.span {f},
      op b • BimodBaseChange.mk k (TwoSidedIdeal.span {f}) (d f) =
        b • BimodBaseChange.mk k (TwoSidedIdeal.span {f}) (d f))
    (x : BimodBaseChange k (TwoSidedIdeal.span {f}) Ω) :
    x ∈ conormalSubmodule (TwoSidedIdeal.span {f}) d ↔ ∃ b : A ⧸ TwoSidedIdeal.span {f},
      x = b • BimodBaseChange.mk k (TwoSidedIdeal.span {f}) (d f) := by
  refine ⟨fun hx ↦ ?_, fun ⟨b, hx⟩ ↦
    hx ▸ Submodule.subset_span ⟨b, 1, f, TwoSidedIdeal.subset_span rfl, by simp⟩⟩
  rw [conormalSubmodule_span_singleton] at hx; induction hx using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨b₁, b₂, rfl⟩; exact ⟨b₁ * b₂, by rw [hcent b₂, mul_smul]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hy hz =>
    rcases hy with ⟨b₁, rfl⟩; rcases hz with ⟨b₂, rfl⟩
    exact ⟨_, (add_smul b₁ b₂ _).symm⟩
  | smul r _ _ hy => rcases hy with ⟨b, rfl⟩; exact ⟨r • b, (smul_assoc r b _).symm⟩
end QuotientCalculus

/-! ### Non-vacuity witnesses on `Polynomial k` -/
section PolynomialWitness
variable (k : Type*) [CommRing k]
private lemma aeval_zero_of_mem_span_X_pow (n : ℕ) (hn : n ≠ 0) {p : Polynomial k}
    (hp : p ∈ TwoSidedIdeal.span {(Polynomial.X : Polynomial k) ^ n}) :
    Polynomial.aeval (0 : k) p = 0 := by
  let H : AddSubgroup (Polynomial k) :=
    (LinearMap.ker (Polynomial.aeval (0 : k)).toLinearMap).toAddSubgroup
  exact (show (TwoSidedIdeal.span {(Polynomial.X : Polynomial k) ^ n} : Set (Polynomial k)) ⊆
      (H : Set (Polynomial k)) by
    rw [TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff]
    intro a g hg b; rcases Set.mem_singleton_iff.1 hg with rfl
    change Polynomial.aeval (0 : k) (a * Polynomial.X ^ n * b) = 0; simp [zero_pow hn]) hp

private noncomputable def polyEvalZero (I : TwoSidedIdeal (Polynomial k))
    (hI : ∀ p ∈ I, Polynomial.aeval (0 : k) p = 0) :
    BimodBaseChange k I (Polynomial k) →ₗ[k] k :=
  BimodBaseChange.lift k I (Polynomial.aeval (0 : k)).toLinearMap
    (fun a ha _ ↦ by change Polynomial.aeval (0 : k) (a * _) = 0; rw [map_mul, hI a ha, zero_mul])
    (fun a ha _ ↦ by change Polynomial.aeval (0 : k) (_ * a) = 0; rw [map_mul, hI a ha, mul_zero])

/-- For any nontrivial `k`, `QuotientOneForms` of `Polynomial k` modulo `(X ^ 2)` is nontrivial
for the standard polynomial derivative bimodule derivation. -/
theorem nontrivial_quotientOneForms_polynomial [Nontrivial k] :
    ∃ d : BimoduleDerivation k (Polynomial k) (Polynomial k),
      (∀ p, d p = Polynomial.derivative p) ∧
      Nontrivial (QuotientOneForms (TwoSidedIdeal.span {(Polynomial.X : Polynomial k) ^ 2}) d) := by
  refine ⟨polynomialDerivativeBimoduleDerivation k,
    polynomialDerivativeBimoduleDerivation_apply k, ?_⟩
  set I := TwoSidedIdeal.span ({(Polynomial.X : Polynomial k) ^ 2} : Set (Polynomial k))
  let φ := polyEvalZero k I fun _ hp ↦ aeval_zero_of_mem_span_X_pow k 2 (by decide) hp
  let ψ := QuotientOneForms.lift I (polynomialDerivativeBimoduleDerivation k) φ fun _ hx ↦ by
    rw [conormalSubmodule_span_singleton] at hx
    refine (Submodule.span_le (p := LinearMap.ker φ)).2 ?_ hx
    rintro _ ⟨b₁, b₂, rfl⟩
    obtain ⟨p₁, rfl⟩ := qMk_surj I b₁; obtain ⟨p₂, rfl⟩ := qMk_surj I b₂
    change φ _ = 0; rw [← BimodBaseChange.mk_smul_right, ← BimodBaseChange.mk_smul_left]
    rw [polynomialDerivativeBimoduleDerivation_apply]
    change Polynomial.aeval (0 : k) (p₁ * (Polynomial.derivative (Polynomial.X ^ 2) * p₂)) = 0
    simp [Polynomial.derivative_pow]
  refine ⟨⟨quotientOneFormsProj I _ (BimodBaseChange.mk k I 1), 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg ψ h; simp [ψ, φ, polyEvalZero] at h1

/-- For any nontrivial `k`, `conormalSubmodule` of `Polynomial k` modulo `(X)` is nontrivial
for the standard polynomial derivative bimodule derivation. -/
theorem nontrivial_conormalSubmodule_polynomial [Nontrivial k] :
    ∃ d : BimoduleDerivation k (Polynomial k) (Polynomial k),
      (∀ p, d p = Polynomial.derivative p) ∧
      Nontrivial (conormalSubmodule (TwoSidedIdeal.span {(Polynomial.X : Polynomial k)}) d) := by
  refine ⟨polynomialDerivativeBimoduleDerivation k,
    polynomialDerivativeBimoduleDerivation_apply k, ?_⟩
  set I := TwoSidedIdeal.span ({(Polynomial.X : Polynomial k)} : Set (Polynomial k))
  let φ := polyEvalZero k I fun _ hp ↦
    aeval_zero_of_mem_span_X_pow k 1 one_ne_zero (by simpa [I] using hp)
  refine ⟨⟨⟨BimodBaseChange.mk k I (polynomialDerivativeBimoduleDerivation k Polynomial.X),
    mk_deriv_mem_conormalSubmodule I _ (TwoSidedIdeal.subset_span rfl)⟩, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun z ↦ φ z.1) h; simp only [ZeroMemClass.coe_zero, map_zero] at h1
  rw [polynomialDerivativeBimoduleDerivation_apply] at h1
  change Polynomial.aeval (0 : k) (Polynomial.derivative Polynomial.X) = 0 at h1; simp at h1
end PolynomialWitness
end TauCeti
