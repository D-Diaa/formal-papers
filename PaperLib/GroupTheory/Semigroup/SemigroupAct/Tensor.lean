module

public import PaperLib.GroupTheory.Semigroup.SemigroupAct.Basic

/-!
# Tensor Products of Semigroup Acts, $S$-Tossing, and Firm Semigroups

Tensor product `PaperLib.Semigroup.ActTensor` ($A \otimes_S B$) of a right $S$-act $A_S$ and a left
$S$-act ${}_S B$: universal property (`PaperLib.Semigroup.ActTensor.lift`,
`PaperLib.Semigroup.ActTensor.liftEquiv`), $(R, T)$-biact structure, unitarity, functoriality
(`PaperLib.Semigroup.ActTensor.map`, `PaperLib.Semigroup.ActTensor.equiv`), associativity
(`PaperLib.Semigroup.ActTensor.assoc`), $S$-tossing (`PaperLib.Semigroup.ActTensor.HasAltTossing`,
`PaperLib.Semigroup.ActTensor.HasTossing`, `PaperLib.Semigroup.ActTensor.tmul_eq_tfae`),
multiplication on $S \otimes_S S$, firm acts and semigroups (`PaperLib.Semigroup.IsLeftFirm`,
`PaperLib.Semigroup.IsRightFirm`, `PaperLib.Semigroup.IsFirm`), Laan–Reimaa's characterization
(`PaperLib.Semigroup.isFirm_actTensorSelf_iff_isFactorizable`), almost injectivity and strict
local isomorphism of $\mu_S$, and `PaperLib.Semigroup.FourEltSemigroup`.

## Main definitions

- `PaperLib.Semigroup.ActTensorRel`, `PaperLib.Semigroup.actTensorSetoid`,
  `PaperLib.Semigroup.ActTensor`, `PaperLib.Semigroup.ActTensor.tmul`,
  `PaperLib.Semigroup.ActTensor.lift`, `PaperLib.Semigroup.ActTensor.liftEquiv`,
  `PaperLib.Semigroup.ActTensor.lift₂`, `PaperLib.Semigroup.ActTensor.instSMulLeft`,
  `PaperLib.Semigroup.ActTensor.instSemigroupActionLeft`,
  `PaperLib.Semigroup.ActTensor.instSMulRight`,
  `PaperLib.Semigroup.ActTensor.instSemigroupActionRight`,
  `PaperLib.Semigroup.ActTensor.instSMulCommClass`, `PaperLib.Semigroup.ActTensor.map`,
  `PaperLib.Semigroup.ActTensor.equiv`, `PaperLib.Semigroup.ActTensor.assoc`.
- `PaperLib.Semigroup.withOneActLeft`, `PaperLib.Semigroup.withOneActRight`,
  `PaperLib.Semigroup.ActTensor.HasAltTossing`, `PaperLib.Semigroup.ActTensor.HasTossing`.
- `PaperLib.Semigroup.ActTensor.leftActMap`, `PaperLib.Semigroup.ActTensor.rightActMap`,
  `PaperLib.Semigroup.ActTensor.mulMap`,
  `PaperLib.Semigroup.ActTensor.instSemigroupActTensorSelf`,
  `PaperLib.Semigroup.ActTensor.mulMapHom`, `PaperLib.Semigroup.ActTensor.mulEquivCongr`.
- `PaperLib.Semigroup.IsLeftFirm`, `PaperLib.Semigroup.IsRightFirm`,
  `PaperLib.Semigroup.IsFirm`, `PaperLib.Semigroup.IsFirm.mulEquiv`,
  `PaperLib.Semigroup.FourEltSemigroup`.

## Main results

- `PaperLib.Semigroup.ActTensor.inductionOn`, `PaperLib.Semigroup.ActTensor.surjective_tmul`,
  `PaperLib.Semigroup.ActTensor.exists_tmul`, `PaperLib.Semigroup.ActTensor.tmul_smul`,
  `PaperLib.Semigroup.ActTensor.fun_ext`, `PaperLib.Semigroup.ActTensor.lift_unique`,
  `PaperLib.Semigroup.ActTensor.isLeftUnitary`, `PaperLib.Semigroup.ActTensor.isRightUnitary`,
  `PaperLib.Semigroup.ActTensor.isBiunitary`.
- `PaperLib.Semigroup.ActTensor.tmul_eq_tfae`,
  `PaperLib.Semigroup.ActTensor.tmul_eq_iff_hasAltTossing`,
  `PaperLib.Semigroup.ActTensor.tmul_eq_iff_hasTossing`.
- `PaperLib.Monoid.isLeftFirm`, `PaperLib.Monoid.isRightFirm`, `PaperLib.Monoid.isFirm`,
  `PaperLib.MulEquiv.isFirm_iff`, `PaperLib.Semigroup.isFirm_op_iff`,
  `PaperLib.Semigroup.HasWeakLocalUnits.isFirm`, `PaperLib.Semigroup.IsFirm.isFactorizable`,
  `PaperLib.Semigroup.IsFactorizable.isFirm_actTensorSelf`,
  `PaperLib.Semigroup.isFirm_actTensorSelf_iff_isFactorizable`.
- `PaperLib.Semigroup.ActTensor.mulMapHom_isAlmostInjective`,
  `PaperLib.Semigroup.ActTensor.idempotentsLiftAlong_mulMapHom`,
  `PaperLib.Semigroup.IsFactorizable.isStrictLocalIso_mulMapHom`,
  `PaperLib.Semigroup.IsFactorizable.regularElemsLiftAlong_mulMapHom`.
- `PaperLib.Semigroup.FourEltSemigroup.isFactorizable`,
  `PaperLib.Semigroup.FourEltSemigroup.not_isFirm`,
  `PaperLib.Semigroup.FourEltSemigroup.isStrictLocalIso_mulMapHom`,
  `PaperLib.Semigroup.FourEltSemigroup.idempotentsLiftAlong_mulMapHom`,
  `PaperLib.Semigroup.FourEltSemigroup.not_injective_mulMapHom`,
  `PaperLib.Semigroup.FourEltSemigroup.not_injOn_rightMul_mulMapHom`,
  `PaperLib.Semigroup.FourEltSemigroup.isFirm_actTensorSelf`,
  `PaperLib.Semigroup.FourEltSemigroup.not_hasWeakLocalUnits_actTensorSelf`.

## References

- M. Kilp, U. Knauer, and A. V. Mikhalev, *Monoids, Acts and Categories*, de Gruyter Expositions
  in Mathematics **29**, Walter de Gruyter, 2000, `doi:10.1515/9783110812909`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  ISBN `0-19-851194-9`, `doi:10.1093/oso/9780198511946.001.0001`.
- S. Talwar, *Morita equivalence for semigroups*, J. Aust. Math. Soc. Ser. A **59** (1995),
  81–111, `doi:10.1017/s1446788700038489`.
- S. Talwar, *Strong Morita equivalence and a generalisation of the Rees theorem*,
  J. Algebra **181** (1996), 371–394, `doi:10.1006/jabr.1996.0125`.
- V. Laan and L. Márki, *Strong Morita equivalence of semigroups with local units*,
  J. Pure Appl. Algebra **215** (2011), 2538–2546, `doi:10.1016/j.jpaa.2011.02.017`.

## Tags

semigroup act, tensor product, unitary act, local units, factorizable semigroup,
firm semigroup, strict local isomorphism
-/

public section

namespace PaperLib

open _root_.Semigroup
open scoped RightActions

namespace Semigroup
/-! ### 1. Tensor Product of Semigroup Acts and Universal Property -/
section TensorDef
variable (S A B : Type*) [Semigroup S] [SemigroupAction Sᵐᵒᵖ A] [SemigroupAction S B]
/-- The $S$-balancing equivalence relation on $A \times B$. -/
@[expose] def ActTensorRel : A × B → A × B → Prop :=
  Relation.EqvGen (fun p q : A × B ↦ ∃ s : S, p.1 = q.1 <• s ∧ s • p.2 = q.2)

lemma actTensorRel_def : ActTensorRel S A B =
    Relation.EqvGen (fun p q : A × B ↦ ∃ s : S, p.1 = q.1 <• s ∧ s • p.2 = q.2) := rfl

/-- The setoid on $A \times B$ induced by `PaperLib.Semigroup.ActTensorRel`. -/
@[expose] def actTensorSetoid : Setoid (A × B) :=
  ⟨ActTensorRel S A B, Relation.EqvGen.is_equivalence _⟩

/-- The tensor product $A \otimes_S B$ of a right $S$-act $A$ and a left $S$-act $B$. -/
@[expose] def ActTensor : Type _ := Quotient (actTensorSetoid S A B)
end TensorDef

namespace ActTensor
section Core
variable {S A B : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ A] [SemigroupAction S B]
/-- Elementary tensor $a \otimes_S b$ in `ActTensor S A B`. -/
@[expose] def tmul (a : A) (b : B) : ActTensor S A B :=
  Quotient.mk (actTensorSetoid S A B) (a, b)
/-- Scoped notation `a ⊗ₛ b` for elementary tensors in `ActTensor S A B`. -/
scoped infixl:71 " ⊗ₛ " => ActTensor.tmul
/-- Elimination principle reducing a predicate on `ActTensor S A B` to elementary tensors. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {motive : ActTensor S A B → Prop} (x : ActTensor S A B)
    (h : ∀ (a : A) (b : B), motive (a ⊗ₛ b)) : motive x := Quotient.inductionOn x fun ⟨a, b⟩ ↦ h a b

/-- Every element of `ActTensor S A B` is an elementary tensor $a \otimes_S b$. -/
theorem exists_tmul (x : ActTensor S A B) : ∃ (a : A) (b : B), a ⊗ₛ b = x :=
  Quotient.inductionOn x fun ⟨a, b⟩ ↦ ⟨a, b, rfl⟩

/-- The canonical pairing $(a, b) \mapsto a \otimes_S b$ is surjective onto `ActTensor S A B`. -/
theorem surjective_tmul : Function.Surjective (fun p : A × B ↦ (p.1 ⊗ₛ p.2 : ActTensor S A B)) :=
  fun x ↦ Quotient.inductionOn x fun ⟨a, b⟩ ↦ ⟨(a, b), rfl⟩

/-- Elementary $S$-balancing identity $(a \mathrel{<\!\!\bullet} s) \otimes_S b = a \otimes_S
(s \bullet b)$. -/
theorem tmul_smul (a : A) (s : S) (b : B) : ((a <• s) ⊗ₛ b : ActTensor S A B) = a ⊗ₛ (s • b) :=
  Quotient.sound (Relation.EqvGen.rel (a <• s, b) (a, s • b) ⟨s, rfl, rfl⟩)

/-- Universal property of `ActTensor S A B`: lift an $S$-balanced map $f : A \to B \to C$. -/
@[expose] def lift {C : Type*} (f : A → B → C)
    (hf : ∀ (a : A) (s : S) (b : B), f (a <• s) b = f a (s • b)) : ActTensor S A B → C :=
  Quotient.lift (fun p : A × B ↦ f p.1 p.2) fun p q hpq ↦ by
    induction hpq with
    | rel x y h => rcases h with ⟨s, hx, hy⟩; rw [hx, ← hy]; exact hf y.1 s x.2
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

@[simp, grind =] theorem lift_tmul {C : Type*} (f : A → B → C)
    (hf : ∀ (a : A) (s : S) (b : B), f (a <• s) b = f a (s • b)) (a : A) (b : B) :
    lift f hf (a ⊗ₛ b) = f a b := rfl

/-- Function extensionality on `ActTensor S A B`. -/
@[ext] theorem fun_ext {C : Type*} {g h : ActTensor S A B → C}
    (H : ∀ (a : A) (b : B), g (a ⊗ₛ b) = h (a ⊗ₛ b)) : g = h :=
  funext fun x ↦ ActTensor.inductionOn x H

/-- Uniqueness part of the universal property of `ActTensor S A B`. -/
theorem lift_unique {C : Type*} (g : ActTensor S A B → C) :
    lift (fun a b ↦ g (a ⊗ₛ b)) (fun a s b ↦ congrArg g (tmul_smul a s b)) = g :=
  fun_ext fun _ _ ↦ rfl

/-- Universal bijection between $S$-balanced maps $A \to B \to C$ and `ActTensor S A B → C`. -/
@[expose] def liftEquiv {C : Type*} :
    {f : A → B → C // ∀ (a : A) (s : S) (b : B), f (a <• s) b = f a (s • b)} ≃
      (ActTensor S A B → C) :=
  ⟨fun f ↦ lift f.1 f.2, fun g ↦ ⟨fun a b ↦ g (a ⊗ₛ b), fun a s b ↦ congrArg g (tmul_smul a s b)⟩,
    fun _ ↦ rfl, fun g ↦ lift_unique g⟩

@[simp, grind =] theorem liftEquiv_apply {C : Type*}
    (f : {f : A → B → C // ∀ (a : A) (s : S) (b : B), f (a <• s) b = f a (s • b)}) :
    liftEquiv f = lift f.1 f.2 := rfl

@[simp, grind =] theorem liftEquiv_symm_apply {C : Type*} (g : ActTensor S A B → C)
    (a : A) (b : B) : (liftEquiv.symm g).1 a b = g (a ⊗ₛ b) := rfl
end Core

section LiftTwo
variable {S₁ S₂ A₁ B₁ A₂ B₂ C : Type*} [Semigroup S₁] [Semigroup S₂] [SemigroupAction S₁ᵐᵒᵖ A₁]
  [SemigroupAction S₁ B₁] [SemigroupAction S₂ᵐᵒᵖ A₂] [SemigroupAction S₂ B₂]
  (f : A₁ → B₁ → A₂ → B₂ → C) (hf₁ : ∀ (a₁ : A₁) (s₁ : S₁) (b₁ : B₁) (a₂ : A₂) (b₂ : B₂),
    f (a₁ <• s₁) b₁ a₂ b₂ = f a₁ (s₁ • b₁) a₂ b₂) (hf₂ : ∀ (a₁ : A₁) (b₁ : B₁) (a₂ : A₂) (s₂ : S₂)
    (b₂ : B₂), f a₁ b₁ (a₂ <• s₂) b₂ = f a₁ b₁ a₂ (s₂ • b₂))
/-- Lift a doubly balanced map to `ActTensor S₁ A₁ B₁ → ActTensor S₂ A₂ B₂ → C`. -/
@[expose] def lift₂ : ActTensor S₁ A₁ B₁ → ActTensor S₂ A₂ B₂ → C :=
  lift (fun a₁ b₁ ↦ lift (f a₁ b₁) (hf₂ a₁ b₁)) (fun _ _ _ ↦ fun_ext fun _ _ ↦ hf₁ _ _ _ _ _)

@[simp, grind =] theorem lift₂_tmul (a₁ : A₁) (b₁ : B₁) (a₂ : A₂) (b₂ : B₂) :
    lift₂ f hf₁ hf₂ (a₁ ⊗ₛ b₁) (a₂ ⊗ₛ b₂) = f a₁ b₁ a₂ b₂ := rfl
end LiftTwo
/-! ### 2. Biact Structure, Unitarity, Functoriality, and Associativity -/
section LeftRightBiact
variable {R S T A B : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ A] [SemigroupAction S B]
/-- Induced left $R$-scalar multiplication on `ActTensor S A B`. -/
instance (priority := 900) instSMulLeft [SMul R A] [SMulCommClass R Sᵐᵒᵖ A] :
    SMul R (ActTensor S A B) where
  smul r := lift (fun a b ↦ (r • a) ⊗ₛ b) fun a s b ↦ by
    rw [smul_comm r (MulOpposite.op s) a]; exact tmul_smul (r • a) s b

@[simp] theorem smul_tmul [SMul R A] [SMulCommClass R Sᵐᵒᵖ A] (r : R) (a : A) (b : B) :
    r • (a ⊗ₛ b : ActTensor S A B) = (r • a) ⊗ₛ b := rfl

/-- Induced left semigroup action of $R$ on `ActTensor S A B`. -/
instance (priority := 900) instSemigroupActionLeft [Semigroup R] [SemigroupAction R A]
    [SMulCommClass R Sᵐᵒᵖ A] : SemigroupAction R (ActTensor S A B) where
  mul_smul _ _ x := ActTensor.inductionOn x fun _ _ ↦ by simp only [smul_tmul, mul_smul]

/-- Induced left monoid action of $R$ on `ActTensor S A B`. -/
instance (priority := 900) instMulActionLeft [Monoid R] [MulAction R A]
    [SMulCommClass R Sᵐᵒᵖ A] : MulAction R (ActTensor S A B) where
  one_smul x := ActTensor.inductionOn x fun _ _ ↦ by simp only [smul_tmul, one_smul]

/-- Left unitarity passes from $A$ to $A \otimes_S B$. -/
theorem isLeftUnitary [Semigroup R] [SemigroupAction R A] [SMulCommClass R Sᵐᵒᵖ A]
    (hA : IsLeftUnitary R A) : IsLeftUnitary R (ActTensor S A B) := by
  rw [isLeftUnitary_iff]; intro x; obtain ⟨a, b, rfl⟩ := exists_tmul x
  obtain ⟨r, a', ha'⟩ := isLeftUnitary_iff.mp hA a; exact ⟨r, a' ⊗ₛ b, by rw [smul_tmul, ha']⟩

/-- Induced right $T$-scalar multiplication on `ActTensor S A B`. -/
instance instSMulRight [SMul Tᵐᵒᵖ B] [SMulCommClass S Tᵐᵒᵖ B] :
    SMul Tᵐᵒᵖ (ActTensor S A B) where
  smul t := lift (fun a b ↦ a ⊗ₛ (t • b)) fun a s b ↦ by rw [tmul_smul, smul_comm s t b]

theorem op_smul_tmul [SMul Tᵐᵒᵖ B] [SMulCommClass S Tᵐᵒᵖ B] (t : Tᵐᵒᵖ) (a : A) (b : B) :
    t • (a ⊗ₛ b : ActTensor S A B) = a ⊗ₛ (t • b) := rfl

@[simp] theorem tmul_op_smul [SMul Tᵐᵒᵖ B] [SMulCommClass S Tᵐᵒᵖ B] (a : A) (b : B) (t : T) :
    (a ⊗ₛ b : ActTensor S A B) <• t = a ⊗ₛ (b <• t) := rfl

/-- Induced right semigroup action of $T$ on `ActTensor S A B`. -/
instance instSemigroupActionRight [Semigroup T] [SemigroupAction Tᵐᵒᵖ B]
    [SMulCommClass S Tᵐᵒᵖ B] : SemigroupAction Tᵐᵒᵖ (ActTensor S A B) where
  mul_smul _ _ x := ActTensor.inductionOn x fun _ _ ↦ by simp only [op_smul_tmul, mul_smul]

/-- Induced right monoid action of $T$ on `ActTensor S A B`. -/
instance instMulActionRight [Monoid T] [MulAction Tᵐᵒᵖ B]
    [SMulCommClass S Tᵐᵒᵖ B] : MulAction Tᵐᵒᵖ (ActTensor S A B) where
  one_smul x := ActTensor.inductionOn x fun _ _ ↦ by simp only [op_smul_tmul, one_smul]

/-- Right unitarity passes from $B$ to $A \otimes_S B$. -/
theorem isRightUnitary [Semigroup T] [SemigroupAction Tᵐᵒᵖ B] [SMulCommClass S Tᵐᵒᵖ B]
    (hB : IsRightUnitary T B) : IsRightUnitary T (ActTensor S A B) := by
  rw [isRightUnitary_iff]; intro x; obtain ⟨a, b, rfl⟩ := exists_tmul x
  obtain ⟨b', t, hb'⟩ := isRightUnitary_iff.mp hB b; exact ⟨a ⊗ₛ b', t, by rw [tmul_op_smul, hb']⟩

/-- Commutation of the induced left $R$-action and right $T$-action on `ActTensor S A B`. -/
instance instSMulCommClass [SMul R A] [SMulCommClass R Sᵐᵒᵖ A] [SMul Tᵐᵒᵖ B]
    [SMulCommClass S Tᵐᵒᵖ B] : SMulCommClass R Tᵐᵒᵖ (ActTensor S A B) where
  smul_comm _ _ x := ActTensor.inductionOn x fun _ _ ↦ rfl

/-- Biunitarity passes from ${}_R A_S$ and ${}_S B_T$ to $A \otimes_S B$. -/
theorem isBiunitary [Semigroup R] [Semigroup T] [SemigroupAction R A] [SMulCommClass R Sᵐᵒᵖ A]
    [SemigroupAction Tᵐᵒᵖ B] [SMulCommClass S Tᵐᵒᵖ B] (hA : IsLeftUnitary R A)
    (hB : IsRightUnitary T B) : IsBiunitary R T (ActTensor S A B) :=
  (isBiunitary_iff).mpr ⟨isLeftUnitary hA, isRightUnitary hB⟩
end LeftRightBiact

section Functoriality
variable {S A A' A'' B B' B'' : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ A]
  [SemigroupAction Sᵐᵒᵖ A'] [SemigroupAction Sᵐᵒᵖ A'']
  [SemigroupAction S B] [SemigroupAction S B'] [SemigroupAction S B'']
/-- Functorial tensor product map $f \otimes_S g : A \otimes_S B \to A' \otimes_S B'$. -/
@[expose] def map (f : A →[Sᵐᵒᵖ] A') (g : B →[S] B') : ActTensor S A B → ActTensor S A' B' :=
  lift (fun a b ↦ f a ⊗ₛ g b) fun a s b ↦ by
    change f (MulOpposite.op s • a) ⊗ₛ g b = f a ⊗ₛ g (s • b)
    rw [map_smul, map_smul]; exact tmul_smul (f a) s (g b)

@[simp, grind =] theorem map_tmul (f : A →[Sᵐᵒᵖ] A') (g : B →[S] B') (a : A) (b : B) :
    map f g (a ⊗ₛ b) = f a ⊗ₛ g b := rfl

@[simp] theorem map_id : map (MulActionHom.id Sᵐᵒᵖ : A →[Sᵐᵒᵖ] A)
    (MulActionHom.id S : B →[S] B) = id := fun_ext fun _ _ ↦ rfl

/-- Functoriality of `ActTensor.map` with respect to composition. -/
theorem map_comp (f' : A' →[Sᵐᵒᵖ] A'') (g' : B' →[S] B'') (f : A →[Sᵐᵒᵖ] A') (g : B →[S] B') :
    map (f'.comp f) (g'.comp g) = (map f' g').comp (map f g) := fun_ext fun _ _ ↦ rfl

/-- Left $R$-equivariance of `ActTensor.map` when $f$ preserves the left $R$-action. -/
theorem map_smul {R : Type*} [SMul R A] [SMul R A'] [SMulCommClass R Sᵐᵒᵖ A]
    [SMulCommClass R Sᵐᵒᵖ A'] (f : A →[Sᵐᵒᵖ] A') (hf : ∀ (r : R) (a : A), f (r • a) = r • f a)
    (g : B →[S] B') (r : R) (x : ActTensor S A B) : map f g (r • x) = r • map f g x :=
  ActTensor.inductionOn x fun _ _ ↦ by simp only [smul_tmul, map_tmul, hf]

/-- Right $T$-equivariance of `ActTensor.map` when $g$ preserves the right $T$-action. -/
theorem map_op_smul {T : Type*} [SMul Tᵐᵒᵖ B] [SMul Tᵐᵒᵖ B'] [SMulCommClass S Tᵐᵒᵖ B]
    [SMulCommClass S Tᵐᵒᵖ B'] (f : A →[Sᵐᵒᵖ] A') (g : B →[S] B')
    (hg : ∀ (b : B) (t : T), g (b <• t) = g b <• t) (x : ActTensor S A B) (t : T) :
    map f g (x <• t) = map f g x <• t :=
  ActTensor.inductionOn x fun _ _ ↦ by simp only [tmul_op_smul, map_tmul, hg]
section Equiv
variable (eA : A ≃ A') (heA : ∀ (a : A) (s : S), eA (a <• s) = eA a <• s)
  (eB : B ≃ B') (heB : ∀ (s : S) (b : B), eB (s • b) = s • eB b)
/-- Equivalence $A \otimes_S B \simeq A' \otimes_S B'$ induced by equivariant bijections. -/
@[expose] def equiv : ActTensor S A B ≃ ActTensor S A' B' :=
  let fA : A →[Sᵐᵒᵖ] A' := ⟨eA, fun s a ↦ MulOpposite.rec' (fun s₀ ↦ heA a s₀) s⟩
  let fB : B →[S] B' := ⟨eB, heB⟩
  ⟨map fA fB, map (fA.inverse eA.symm eA.left_inv eA.right_inv)
      (fB.inverse eB.symm eB.left_inv eB.right_inv),
    fun x ↦ ActTensor.inductionOn x fun _ _ ↦ congrArg₂ (· ⊗ₛ ·) (eA.left_inv _) (eB.left_inv _),
    fun y ↦ ActTensor.inductionOn y fun _ _ ↦ congrArg₂ (· ⊗ₛ ·) (eA.right_inv _) (eB.right_inv _)⟩

@[simp, grind =] theorem equiv_tmul (a : A) (b : B) :
    equiv eA heA eB heB (a ⊗ₛ b) = eA a ⊗ₛ eB b := rfl

@[simp, grind =] theorem equiv_symm_tmul (a' : A') (b' : B') :
    (equiv eA heA eB heB).symm (a' ⊗ₛ b') = eA.symm a' ⊗ₛ eB.symm b' := rfl

/-- Left $R$-equivariance of `ActTensor.equiv`. -/
theorem equiv_smul {R : Type*} [SMul R A] [SMul R A'] [SMulCommClass R Sᵐᵒᵖ A]
    [SMulCommClass R Sᵐᵒᵖ A'] (heAR : ∀ (r : R) (a : A), eA (r • a) = r • eA a) (r : R)
    (x : ActTensor S A B) : equiv eA heA eB heB (r • x) = r • equiv eA heA eB heB x :=
  ActTensor.inductionOn x fun _ _ ↦ by simp only [smul_tmul, equiv_tmul, heAR]

/-- Right $T$-equivariance of `ActTensor.equiv`. -/
theorem equiv_op_smul {T : Type*} [SMul Tᵐᵒᵖ B] [SMul Tᵐᵒᵖ B'] [SMulCommClass S Tᵐᵒᵖ B]
    [SMulCommClass S Tᵐᵒᵖ B'] (heBT : ∀ (b : B) (t : T), eB (b <• t) = eB b <• t)
    (x : ActTensor S A B) (t : T) : equiv eA heA eB heB (x <• t) = equiv eA heA eB heB x <• t :=
  ActTensor.inductionOn x fun _ _ ↦ by simp only [tmul_op_smul, equiv_tmul, heBT]
end Equiv
end Functoriality

section Associativity
variable {S T A B C : Type*} [Semigroup S] [Semigroup T] [SemigroupAction Sᵐᵒᵖ A]
  [SemigroupAction S B] [SemigroupAction Tᵐᵒᵖ B] [SMulCommClass S Tᵐᵒᵖ B] [SemigroupAction T C]
/-- Canonical associativity bijection $(A \otimes_S B) \otimes_T C \simeq
A \otimes_S (B \otimes_T C)$. -/
@[expose] def assoc : ActTensor T (ActTensor S A B) C ≃ ActTensor S A (ActTensor T B C) where
  toFun := lift (fun x c ↦ lift (fun a b ↦ (a ⊗ₛ (b ⊗ₛ c : ActTensor T B C) :
      ActTensor S A (ActTensor T B C))) (fun a s b ↦ by rw [tmul_smul]; rfl) x)
    (fun x _ _ ↦ ActTensor.inductionOn x fun _ _ ↦ by
      simp only [tmul_op_smul, lift_tmul, tmul_smul])
  invFun := lift (fun a y ↦ lift (fun b c ↦ ((a ⊗ₛ b : ActTensor S A B) ⊗ₛ c :
      ActTensor T (ActTensor S A B) C)) (fun b t c ↦ by rw [← tmul_op_smul, tmul_smul]) y)
    (fun a _ y ↦ ActTensor.inductionOn y fun _ _ ↦ by simp only [smul_tmul, lift_tmul, tmul_smul])
  left_inv x := ActTensor.inductionOn x fun ab _ ↦ ActTensor.inductionOn ab fun _ _ ↦ rfl
  right_inv y := ActTensor.inductionOn y fun _ bc ↦ ActTensor.inductionOn bc fun _ _ ↦ rfl

@[simp, grind =] theorem assoc_tmul (a : A) (b : B) (c : C) :
    (assoc ((a ⊗ₛ b : ActTensor S A B) ⊗ₛ c : ActTensor T (ActTensor S A B) C)) =
      a ⊗ₛ (b ⊗ₛ c) := rfl

@[simp, grind =] theorem assoc_symm_tmul (a : A) (b : B) (c : C) :
    (assoc.symm (a ⊗ₛ (b ⊗ₛ c : ActTensor T B C) : ActTensor S A (ActTensor T B C))) =
      (a ⊗ₛ b) ⊗ₛ c := rfl
section
variable {R U : Type*} [SMul R A] [SMulCommClass R Sᵐᵒᵖ A] [SMul Uᵐᵒᵖ C] [SMulCommClass T Uᵐᵒᵖ C]
@[simp] theorem assoc_smul (r : R) (x : ActTensor T (ActTensor S A B) C) :
    assoc (r • x) = r • assoc x :=
  ActTensor.inductionOn x fun ab _ ↦ ActTensor.inductionOn ab fun _ _ ↦ rfl

@[simp] theorem assoc_symm_smul (r : R) (y : ActTensor S A (ActTensor T B C)) :
    assoc.symm (r • y) = r • assoc.symm y :=
  ActTensor.inductionOn y fun _ bc ↦ ActTensor.inductionOn bc fun _ _ ↦ rfl

@[simp] theorem assoc_op_smul (x : ActTensor T (ActTensor S A B) C) (u : U) :
    assoc (x <• u) = assoc x <• u :=
  ActTensor.inductionOn x fun ab _ ↦ ActTensor.inductionOn ab fun _ _ ↦ rfl

@[simp] theorem assoc_symm_op_smul (y : ActTensor S A (ActTensor T B C)) (u : U) :
    assoc.symm (y <• u) = assoc.symm y <• u :=
  ActTensor.inductionOn y fun _ bc ↦ ActTensor.inductionOn bc fun _ _ ↦ rfl
end
end Associativity
end ActTensor

open scoped ActTensor
/-! ### 3. S-Tossing Characterization of Tensor Equality -/
section Tossing
section
variable {S A B : Type*}
/-- Canonical extension of a left $S$-action on $B$ to $S^1 = \mathrm{WithOne}\;S$. -/
@[expose] def withOneActLeft [SMul S B] (x : WithOne S) (b : B) : B :=
  WithOne.recOneCoe b (fun s ↦ s • b) x

@[simp, grind =] theorem withOneActLeft_one [SMul S B] (b : B) :
    withOneActLeft (1 : WithOne S) b = b := rfl

@[simp, grind =] theorem withOneActLeft_coe [SMul S B] (s : S) (b : B) :
    withOneActLeft (s : WithOne S) b = s • b := rfl

/-- Associativity of `PaperLib.Semigroup.withOneActLeft`. -/
theorem withOneActLeft_mul [Semigroup S] [SemigroupAction S B] (x y : WithOne S) (b : B) :
    withOneActLeft (x * y) b = withOneActLeft x (withOneActLeft y b) :=
  WithOne.cases_on x (by simp) fun _ ↦ WithOne.cases_on y (by simp) fun _ ↦ by
    rw [← WithOne.coe_mul, withOneActLeft_coe, withOneActLeft_coe, withOneActLeft_coe, mul_smul]

/-- Canonical extension of a right $S$-action on $A$ to $S^1 = \mathrm{WithOne}\;S$. -/
@[expose] def withOneActRight [SMul Sᵐᵒᵖ A] (a : A) (x : WithOne S) : A :=
  WithOne.recOneCoe a (fun s ↦ a <• s) x

@[simp, grind =] theorem withOneActRight_one [SMul Sᵐᵒᵖ A] (a : A) :
    withOneActRight a (1 : WithOne S) = a := rfl

@[simp, grind =] theorem withOneActRight_coe [SMul Sᵐᵒᵖ A] (a : A) (s : S) :
    withOneActRight a (s : WithOne S) = a <• s := rfl

/-- Associativity of `PaperLib.Semigroup.withOneActRight`. -/
theorem withOneActRight_mul [Semigroup S] [SemigroupAction Sᵐᵒᵖ A] (a : A) (x y : WithOne S) :
    withOneActRight a (x * y) = withOneActRight (withOneActRight a x) y :=
  WithOne.cases_on x (by simp) fun s₁ ↦ WithOne.cases_on y (by simp) fun s₂ ↦ by
    rw [← WithOne.coe_mul, withOneActRight_coe, withOneActRight_coe, withOneActRight_coe,
      show a <• (s₁ * s₂) = MulOpposite.op (s₁ * s₂) • a from rfl, MulOpposite.op_mul, mul_smul]

/-- $S^1$-balancing in `ActTensor S A B`. -/
theorem withOneActRight_tmul [Semigroup S] [SemigroupAction Sᵐᵒᵖ A] [SemigroupAction S B]
    (a : A) (x : WithOne S) (b : B) :
    (withOneActRight a x ⊗ₛ b : ActTensor S A B) = a ⊗ₛ withOneActLeft x b :=
  WithOne.cases_on x rfl fun s ↦ ActTensor.tmul_smul a s b
end

namespace ActTensor
section TossingDefs
variable (S : Type*) {A B : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ A] [SemigroupAction S B]
/-- Alternating $S$-tossing chain from $(a, b)$ to $(a', b')$. -/
@[expose] def HasAltTossing (a : A) (b : B) (a' : A) (b' : B) : Prop := (a, b) = (a', b') ∨
    ∃ (m : ℕ) (_ : 1 ≤ m) (ab : Fin (m + 1) → A × B) (s : Fin m → S) (d : Fin m → Bool),
      ab 0 = (a, b) ∧ ab (Fin.last m) = (a', b') ∧
        (∀ i : Fin m, if d i then (ab i.castSucc).1 = (ab i.succ).1 <• s i ∧
            s i • (ab i.castSucc).2 = (ab i.succ).2
          else (ab i.succ).1 = (ab i.castSucc).1 <• s i ∧
            (ab i.castSucc).2 = s i • (ab i.succ).2) ∧
        (∀ (i : ℕ) (hi : i + 1 < m), d ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ d ⟨i + 1, hi⟩)

/-- Standard $S^1$-tossing scheme from $(a, b)$ to $(a', b')$ using elements of $S^1$. -/
@[expose] def HasTossing (a : A) (b : B) (a' : A) (b' : B) : Prop :=
  ∃ (n : ℕ) (hn : 1 ≤ n) (aSeq : Fin (n + 1) → A) (bSeq : Fin n → B)
    (s t : Fin n → WithOne S), aSeq 0 = a ∧ aSeq (Fin.last n) = a' ∧
      b = withOneActLeft (s ⟨0, hn⟩) (bSeq ⟨0, hn⟩) ∧
      (∀ (i : ℕ) (hi : i + 1 < n),
        withOneActLeft (t ⟨i, Nat.lt_of_succ_lt hi⟩) (bSeq ⟨i, Nat.lt_of_succ_lt hi⟩) =
          withOneActLeft (s ⟨i + 1, hi⟩) (bSeq ⟨i + 1, hi⟩)) ∧
      withOneActLeft (t ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (bSeq ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = b' ∧
      (∀ i : Fin n,
        withOneActRight (aSeq i.castSucc) (s i) = withOneActRight (aSeq i.succ) (t i))
end TossingDefs

private def AltList {S A B : Type*} : List (Bool × S × A × B) → Prop
  | [] | [_] => True | (d₁, _, _) :: (d₂, s₂, q₂) :: r => d₁ ≠ d₂ ∧ AltList ((d₂, s₂, q₂) :: r)

private def compressStep {S A B : Type*} [Mul S] (e : Bool × S × A × B) :
    List (Bool × S × A × B) → List (Bool × S × A × B)
  | [] => [e]
  | (d', s', q') :: r => if e.1 = d' then (e.1, (if e.1 then s' * e.2.1 else e.2.1 * s'), q') :: r
      else e :: (d', s', q') :: r

private lemma compressStep_alt {S A B : Type*} [Mul S] {e : Bool × S × A × B} :
    ∀ {l : List (Bool × S × A × B)}, AltList l → AltList (compressStep e l)
  | [], _ => trivial
  | (d', s', q') :: rest, hl => by
    change AltList (if e.1 = d' then _ else _); by_cases h : e.1 = d'
    · simp only [h, ↓reduceIte]; rcases rest with _ | ⟨⟨_, _, _⟩, _⟩
      exacts [trivial, ⟨h ▸ hl.1, hl.2⟩]
    · simp only [h, ↓reduceIte]; exact ⟨h, hl⟩

private lemma altList_adj {S A B : Type*} : ∀ {l : List (Bool × S × A × B)}, AltList l →
    ∀ (i : ℕ) (hi : i + 1 < l.length), (l[i]).1 ≠ (l[i + 1]).1
  | [], _, _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: [], _, _, hi => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)).elim
  | _ :: _ :: _, hal, 0, _ => hal.1
  | _ :: _ :: _, hal, k + 1, hi => altList_adj hal.2 k (Nat.lt_of_succ_lt_succ hi)

section TossingProofs
variable {S A B : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ A] [SemigroupAction S B]
private def tossStep (d : Bool) (s : S) (p q : A × B) : Prop :=
  if d then p.1 = q.1 <• s ∧ s • p.2 = q.2 else q.1 = p.1 <• s ∧ p.2 = s • q.2

private lemma tossStep_symm {d : Bool} {s : S} {p q : A × B} (h : tossStep d s p q) :
    tossStep (!d) s q p := by cases d <;> exact h.imp_right Eq.symm

private lemma tossStep_merge {d : Bool} {s₁ s₂ : S} {p q r : A × B}
    (h₁ : tossStep d s₁ p q) (h₂ : tossStep d s₂ q r) :
    tossStep d (if d then s₂ * s₁ else s₁ * s₂) p r := by
  have hop : ∀ (x : A) (u v : S), (x <• u) <• v = x <• (u * v) := fun x u v ↦ by
    rw [← mul_smul, MulOpposite.op_mul]
  cases d <;> simp only [tossStep, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
  · exact ⟨by rw [h₂.1, h₁.1, hop], by rw [h₁.2, h₂.2, mul_smul]⟩
  · exact ⟨by rw [h₁.1, h₂.1, hop], by rw [mul_smul, h₁.2, h₂.2]⟩

private def ValidTossList : A × B → A × B → List (Bool × S × A × B) → Prop
  | p, q, [] => p = q
  | p, q, (d, s, mid) :: rest => tossStep d s p mid ∧ ValidTossList mid q rest

private lemma compressStep_valid {p q : A × B} {e : Bool × S × A × B} :
    ∀ {l : List (Bool × S × A × B)}, tossStep e.1 e.2.1 p e.2.2 → ValidTossList e.2.2 q l →
      ValidTossList p q (compressStep e l)
  | [], he, hl => ⟨he, hl⟩
  | (d', s', q') :: rest, he, hl => by
    change ValidTossList p q (if e.1 = d' then _ else _); by_cases h : e.1 = d'
    · simp only [h, ↓reduceIte]; exact ⟨tossStep_merge (h ▸ he) hl.1, hl.2⟩
    · simp only [h, ↓reduceIte]; exact ⟨he, hl⟩

private lemma exists_altList_of_valid {p q : A × B} : ∀ {l : List (Bool × S × A × B)},
    ValidTossList p q l → ∃ l' : List (Bool × S × A × B), ValidTossList p q l' ∧ AltList l'
  | [], hl => ⟨[], hl, trivial⟩
  | e :: _, hl => let ⟨l', hvl', hal'⟩ := exists_altList_of_valid hl.2
    ⟨compressStep e l', compressStep_valid hl.1 hvl', compressStep_alt hal'⟩

private lemma validTossList_append {p q r : A × B} : ∀ {l₁ l₂ : List (Bool × S × A × B)},
    ValidTossList p q l₁ → ValidTossList q r l₂ → ValidTossList p r (l₁ ++ l₂)
  | [], _, h₁, h₂ => h₁ ▸ h₂
  | _ :: _, _, h₁, h₂ => ⟨h₁.1, validTossList_append h₁.2 h₂⟩

private lemma validTossList_reverseAux {p q : A × B} : ∀ l : List (Bool × S × A × B),
    ValidTossList p q l → ∃ l' : List (Bool × S × A × B), ValidTossList q p l'
  | [], hl => ⟨[], hl.symm⟩
  | e :: rest, hl => let ⟨l', hl'⟩ := validTossList_reverseAux rest hl.2
    ⟨l' ++ [(!e.1, e.2.1, p)], validTossList_append hl' ⟨tossStep_symm hl.1, rfl⟩⟩

private lemma exists_validTossList_of_rel {p q : A × B} (hpq : ActTensorRel S A B p q) :
    ∃ l : List (Bool × S × A × B), ValidTossList p q l := by
  induction hpq with
  | rel _ y h => rcases h with ⟨s, hx1, hy2⟩; exact ⟨[(true, s, y)], ⟨⟨hx1, hy2⟩, rfl⟩⟩
  | refl _ => exact ⟨[], rfl⟩
  | symm _ _ _ ih => exact let ⟨_, hl⟩ := ih; validTossList_reverseAux _ hl
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨l₁, hl₁⟩ := ih₁; obtain ⟨l₂, hl₂⟩ := ih₂; exact ⟨l₁ ++ l₂, validTossList_append hl₁ hl₂⟩

private lemma validTossList_get_step {p q : A × B} :
    ∀ (l : List (Bool × S × A × B)) (_ : ValidTossList p q l) (i : ℕ) (hi : i < l.length),
      tossStep (l[i]).1 (l[i]).2.1 (if i = 0 then p else (l[i - 1]).2.2) (l[i]).2.2
  | _ :: _, hl, 0, _ => hl.1
  | _ :: _ :: _, hl, i + 1, hi => by
    cases i; exacts [hl.2.1, validTossList_get_step _ hl.2 (_ + 1) (Nat.lt_of_succ_lt_succ hi)]

private lemma validTossList_getLast {p q : A × B} :
    ∀ (l : List (Bool × S × A × B)) (_ : ValidTossList p q l) (hn : 1 ≤ l.length),
      (l[l.length - 1]).2.2 = q
  | [_], hl, _ => hl.2
  | _ :: e₂ :: rest, hl, _ => validTossList_getLast (e₂ :: rest) hl.2 (by simp)

private lemma hasAltTossing_of_tmul_eq {a a' : A} {b b' : B}
    (h : (a ⊗ₛ b : ActTensor S A B) = a' ⊗ₛ b') : HasAltTossing S a b a' b' := by
  obtain ⟨l₀, hl₀⟩ := exists_validTossList_of_rel (Quotient.exact h)
  obtain ⟨l, hvl, hal⟩ := exists_altList_of_valid hl₀
  rcases Nat.eq_zero_or_pos l.length with hlen | hlen
  · rw [List.length_eq_zero_iff] at hlen; subst hlen; exact Or.inl hvl
  · exact Or.inr ⟨l.length, hlen, fun i ↦ if i.1 = 0 then (a, b) else (l[i.1 - 1]).2.2,
      fun i ↦ (l[i.1]).2.1, fun i ↦ (l[i.1]).1, rfl,
      by simp [Nat.ne_of_gt hlen, validTossList_getLast l hvl hlen],
      fun i ↦ by simpa [Fin.val_castSucc, Fin.val_succ, tossStep] using
        validTossList_get_step l hvl i.1 i.2, fun i hi ↦ altList_adj hal i hi⟩

private lemma hasTossing_of_hasAltTossing {a a' : A} {b b' : B}
    (h : HasAltTossing S a b a' b') : HasTossing S a b a' b' := by
  rcases h with hEq | ⟨m, hm, ab, u, d, hab0, habm, hstep, _⟩
  · rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
    exact ⟨1, le_rfl, fun _ ↦ a, fun _ ↦ b, fun _ ↦ 1, fun _ ↦ 1, rfl, rfl, rfl,
      fun _ hi ↦ (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)).elim, rfl, fun _ ↦ rfl⟩
  · let s : Fin m → WithOne S := fun i ↦ if d i then 1 else ↑(u i)
    let t : Fin m → WithOne S := fun i ↦ if d i then ↑(u i) else 1
    let bSeq : Fin m → B := fun i ↦ if d i then (ab i.castSucc).2 else (ab i.succ).2
    have hL : ∀ i : Fin m, withOneActLeft (s i) (bSeq i) = (ab i.castSucc).2 := fun i ↦ by
      have hs := hstep i; cases hd : d i <;> simp only [s, bSeq, hd, ↓reduceIte] at hs ⊢
      exacts [hs.2.symm, rfl]
    have hR : ∀ i : Fin m, withOneActLeft (t i) (bSeq i) = (ab i.succ).2 := fun i ↦ by
      have hs := hstep i; cases hd : d i <;> simp only [t, bSeq, hd, ↓reduceIte] at hs ⊢
      exacts [rfl, hs.2]
    refine ⟨m, hm, fun i ↦ (ab i).1, bSeq, s, t, by dsimp only; rw [hab0],
      by dsimp only; rw [habm], by rw [hL ⟨0, hm⟩]; change b = (ab 0).2; rw [hab0],
      fun i hi ↦ by rw [hR ⟨i, Nat.lt_of_succ_lt hi⟩, hL ⟨i + 1, hi⟩]; rfl,
      by rw [hR ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, show (⟨m - 1, _⟩ : Fin m).succ = Fin.last m by
        ext; simp [Nat.sub_add_cancel hm], habm],
      fun i ↦ by have hs := hstep i; cases hd : d i <;> simp only [s, t, hd, ↓reduceIte,
        withOneActRight_one, withOneActRight_coe] at hs ⊢; exacts [hs.1.symm, hs.1]⟩

private lemma tmul_eq_of_hasTossing {a a' : A} {b b' : B}
    (h : HasTossing S a b a' b') : (a ⊗ₛ b : ActTensor S A B) = a' ⊗ₛ b' := by
  rcases h with ⟨n, hn, aSeq, bSeq, s, t, ha0, han, hb0, hmid, hbn, ha⟩
  have hprefix : ∀ (k : ℕ) (hk : k < n), (a ⊗ₛ b : ActTensor S A B) =
      aSeq ⟨k, Nat.lt_succ_of_lt hk⟩ ⊗ₛ withOneActLeft (s ⟨k, hk⟩) (bSeq ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => intro _; rw [← ha0, ← hb0]; rfl
    | succ k ih =>
      intro hk; have hkn : k < n := Nat.lt_of_succ_lt hk; rw [ih hkn]
      have hstep : (aSeq ⟨k, Nat.lt_succ_of_lt hkn⟩ ⊗ₛ
            withOneActLeft (s ⟨k, hkn⟩) (bSeq ⟨k, hkn⟩) : ActTensor S A B) =
          aSeq ⟨k + 1, Nat.lt_succ_of_lt hk⟩ ⊗ₛ withOneActLeft (t ⟨k, hkn⟩) (bSeq ⟨k, hkn⟩) := by
        rw [← withOneActRight_tmul, ← withOneActRight_tmul]
        exact congrArg (· ⊗ₛ bSeq ⟨k, hkn⟩) (ha ⟨k, hkn⟩)
      rw [hstep, hmid k hk]
  have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hlast_step := ha ⟨n - 1, hn1⟩; simp only [Fin.castSucc_mk, Fin.succ_mk] at hlast_step
  rw [hprefix (n - 1) hn1, ← withOneActRight_tmul, hlast_step, withOneActRight_tmul, hbn,
    show (⟨n - 1 + 1, Nat.succ_lt_succ hn1⟩ : Fin (n + 1)) = Fin.last n by
      ext; simp [Nat.sub_add_cancel hn], han]

/-- Three-way `List.TFAE` between tensor equality, `HasAltTossing`, and `HasTossing`. -/
theorem tmul_eq_tfae (a a' : A) (b b' : B) : List.TFAE [(a ⊗ₛ b : ActTensor S A B) = a' ⊗ₛ b',
    HasAltTossing S a b a' b', HasTossing S a b a' b'] := by
  tfae_have 1 → 2 := hasAltTossing_of_tmul_eq; tfae_have 2 → 3 := hasTossing_of_hasAltTossing
  tfae_have 3 → 1 := tmul_eq_of_hasTossing; tfae_finish

/-- $S$-tossing equivalence with alternating $S$-tossing chains. -/
theorem tmul_eq_iff_hasAltTossing {a a' : A} {b b' : B} :
    (a ⊗ₛ b : ActTensor S A B) = a' ⊗ₛ b' ↔ HasAltTossing S a b a' b' :=
  (tmul_eq_tfae a a' b b').out 1 2

/-- $S$-tossing equivalence with standard $S^1$-tossing schemes. -/
theorem tmul_eq_iff_hasTossing {a a' : A} {b b' : B} :
    (a ⊗ₛ b : ActTensor S A B) = a' ⊗ₛ b' ↔ HasTossing S a b a' b' :=
  (tmul_eq_tfae a a' b b').out 1 3
end TossingProofs
end ActTensor
end Tossing

/-! ### 4. Canonical Multiplication on S ⊗_S S, Firm Acts, and Firmness Hierarchy -/

namespace ActTensor
section ActionMaps
/-- Canonical action map $S \otimes_S A \to A$ sending $s \otimes_S a \mapsto s \bullet a$. -/
@[expose] def leftActMap (S A : Type*) [Semigroup S] [SemigroupAction S A] :
    ActTensor S S A → A :=
  lift (· • ·) (fun s₁ s₂ a ↦ mul_smul s₁ s₂ a)

@[simp, grind =] theorem leftActMap_tmul {S A : Type*} [Semigroup S] [SemigroupAction S A]
    (s : S) (a : A) : leftActMap S A (s ⊗ₛ a) = s • a := rfl

@[simp, grind =] theorem leftActMap_smul {S A : Type*} [Semigroup S] [SemigroupAction S A] (s : S)
    (x : ActTensor S S A) : leftActMap S A (s • x) = s • leftActMap S A x :=
  ActTensor.inductionOn x fun s₁ a ↦ by
    simp only [smul_tmul, leftActMap_tmul]; exact mul_smul s s₁ a

@[simp, grind =] theorem leftActMap_op_smul {S T A : Type*} [Semigroup S] [Semigroup T]
    [SemigroupAction S A] [SemigroupAction Tᵐᵒᵖ A] [SMulCommClass S Tᵐᵒᵖ A]
    (x : ActTensor S S A) (t : T) : leftActMap S A (x <• t) = leftActMap S A x <• t :=
  ActTensor.inductionOn x fun s a ↦ by
    simp only [tmul_op_smul, leftActMap_tmul]; exact smul_comm s (MulOpposite.op t) a

/-- Canonical action map $B \otimes_S S \to B$ sending $b \otimes_S s \mapsto b <\!\bullet s$. -/
@[expose] def rightActMap (S B : Type*) [Semigroup S] [SemigroupAction Sᵐᵒᵖ B] :
    ActTensor S B S → B :=
  lift (fun b s ↦ b <• s) fun b s₁ s₂ ↦ by
    change MulOpposite.op s₂ • (MulOpposite.op s₁ • b) = MulOpposite.op (s₁ * s₂) • b
    rw [← mul_smul, ← MulOpposite.op_mul]

@[simp, grind =] theorem rightActMap_tmul {S B : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ B]
    (b : B) (s : S) : rightActMap S B (b ⊗ₛ s) = b <• s := rfl

@[simp, grind =] theorem rightActMap_op_smul {S B : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ B]
    (x : ActTensor S B S) (s : S) : rightActMap S B (x <• s) = rightActMap S B x <• s :=
  ActTensor.inductionOn x fun b s₁ ↦ by
    change MulOpposite.op (s₁ * s) • b = MulOpposite.op s • (MulOpposite.op s₁ • b)
    rw [MulOpposite.op_mul, mul_smul]

@[simp, grind =] theorem rightActMap_smul {R S B : Type*} [Semigroup R] [Semigroup S]
    [SemigroupAction R B] [SemigroupAction Sᵐᵒᵖ B] [SMulCommClass R Sᵐᵒᵖ B] (r : R)
    (x : ActTensor S B S) : rightActMap S B (r • x) = r • rightActMap S B x :=
  ActTensor.inductionOn x fun b s ↦ by
    simp only [smul_tmul, rightActMap_tmul]; exact (smul_comm r (MulOpposite.op s) b).symm
end ActionMaps

section SelfMul
/-- Canonical multiplication map $\mu_S : S \otimes_S S \to S$ sending $s_1 \otimes_S s_2 \mapsto
s_1 s_2$. -/
@[expose] def mulMap (S : Type*) [Semigroup S] : ActTensor S S S → S :=
  lift (· * ·) (fun _ _ _ ↦ mul_assoc _ _ _)

/-- Canonical associative multiplication on $S \otimes_S S$. -/
instance instSemigroupActTensorSelf (S : Type*) [Semigroup S] : Semigroup (ActTensor S S S) where
  mul := lift₂ (fun s₁ s₂ t₁ t₂ : S ↦ ((s₁ * s₂ * t₁) ⊗ₛ t₂ : ActTensor S S S))
    (fun s₁ u s₂ t₁ t₂ ↦ by
      simp only [show s₁ <• u = s₁ * u from rfl, show u • s₂ = u * s₂ from rfl, mul_assoc])
    (fun s₁ s₂ t₁ u t₂ ↦ by
      simp only [show t₁ <• u = t₁ * u from rfl, show u • t₂ = u * t₂ from rfl]
      rw [← mul_assoc (s₁ * s₂) t₁ u]; exact tmul_smul (s₁ * s₂ * t₁) u t₂)
  mul_assoc x y z := ActTensor.inductionOn x fun _ _ ↦ ActTensor.inductionOn y fun _ _ ↦
    ActTensor.inductionOn z fun _ _ ↦ by
      change ((_ * _ * _) * _ * _) ⊗ₛ _ = (_ * _ * (_ * _ * _)) ⊗ₛ _; simp only [mul_assoc]

/-- The canonical multiplication map $\mu_S : S \otimes_S S \to_{\mathrm{n}*} S$. -/
@[expose] def mulMapHom (S : Type*) [Semigroup S] : ActTensor S S S →ₙ* S where
  toFun := mulMap S
  map_mul' x y := ActTensor.inductionOn x fun _ _ ↦ ActTensor.inductionOn y fun _ _ ↦ by
    change (_ * _ * _) * _ = (_ * _) * (_ * _); simp only [mul_assoc]
section
variable {S : Type*} [Semigroup S]
@[simp, grind =] theorem mulMap_tmul (s₁ s₂ : S) : mulMap S (s₁ ⊗ₛ s₂) = s₁ * s₂ := rfl

@[simp, grind =] theorem mulMap_smul (s : S) (x : ActTensor S S S) :
    mulMap S (s • x) = s * mulMap S x := ActTensor.inductionOn x fun _ _ ↦ mul_assoc _ _ _

@[simp, grind =] theorem mulMap_op_smul (x : ActTensor S S S) (s : S) :
    mulMap S (x <• s) = mulMap S x * s := ActTensor.inductionOn x fun _ _ ↦ (mul_assoc _ _ _).symm

@[simp, grind =] theorem tmul_mul_tmul (s₁ s₂ t₁ t₂ : S) :
    (s₁ ⊗ₛ s₂ : ActTensor S S S) * (t₁ ⊗ₛ t₂) = (s₁ * s₂ * t₁) ⊗ₛ t₂ := rfl

/-- Right-balanced formula $(s_1 \otimes_S s_2)(t_1 \otimes_S t_2) = s_1 \otimes_S (s_2t_1t_2)$. -/
theorem tmul_mul_tmul_right (s₁ s₂ t₁ t₂ : S) :
    (s₁ ⊗ₛ s₂ : ActTensor S S S) * (t₁ ⊗ₛ t₂) = s₁ ⊗ₛ (s₂ * t₁ * t₂) := by
  rw [tmul_mul_tmul, mul_assoc s₁ s₂ t₁]; exact tmul_smul s₁ (s₂ * t₁) t₂

/-- Multiplication in $S \otimes_S S$ agrees with left $S$-action by `mulMap S x`. -/
theorem mul_eq_mulMap_smul (x y : ActTensor S S S) : x * y = mulMap S x • y :=
  ActTensor.inductionOn x fun _ _ ↦ ActTensor.inductionOn y fun _ _ ↦ rfl

/-- Multiplication in $S \otimes_S S$ agrees with right $S$-action by `mulMap S y`. -/
theorem mul_eq_op_smul_mulMap (x y : ActTensor S S S) : x * y = x <• mulMap S y :=
  ActTensor.inductionOn x fun s₁ s₂ ↦ ActTensor.inductionOn y fun t₁ t₂ ↦ by
    rw [tmul_mul_tmul_right, mulMap_tmul, mul_assoc s₂ t₁ t₂]; rfl

@[simp, grind =] theorem mulMapHom_apply (x : ActTensor S S S) : mulMapHom S x = mulMap S x := rfl
end
/-- Semigroup isomorphism $S \otimes_S S \simeq^* T \otimes_T T$ induced by $e : S \simeq^* T$. -/
@[expose] def mulEquivCongr {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    ActTensor S S S ≃* ActTensor T T T where
  toFun := lift (fun s₁ s₂ ↦ (e s₁ ⊗ₛ e s₂ : ActTensor T T T)) fun s₁ u s₂ ↦ by
    change (e (s₁ * u) ⊗ₛ e s₂ : ActTensor T T T) = e s₁ ⊗ₛ e (u * s₂)
    rw [map_mul, map_mul]; exact tmul_smul (e s₁) (e u) (e s₂)
  invFun := lift (fun t₁ t₂ ↦ (e.symm t₁ ⊗ₛ e.symm t₂ : ActTensor S S S)) fun t₁ u t₂ ↦ by
    change (e.symm (t₁ * u) ⊗ₛ e.symm t₂ : ActTensor S S S) = e.symm t₁ ⊗ₛ e.symm (u * t₂)
    rw [map_mul, map_mul]; exact tmul_smul (e.symm t₁) (e.symm u) (e.symm t₂)
  left_inv x := ActTensor.inductionOn x fun _ _ ↦ by simp
  right_inv y := ActTensor.inductionOn y fun _ _ ↦ by simp
  map_mul' x y := ActTensor.inductionOn x fun _ _ ↦ ActTensor.inductionOn y fun _ _ ↦ by
    simp [map_mul]

@[simp, grind =] theorem mulEquivCongr_tmul {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (s₁ s₂ : S) : mulEquivCongr e (s₁ ⊗ₛ s₂) = e s₁ ⊗ₛ e s₂ := rfl

@[simp, grind =] theorem mulEquivCongr_symm_tmul {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (t₁ t₂ : T) : (mulEquivCongr e).symm (t₁ ⊗ₛ t₂) = e.symm t₁ ⊗ₛ e.symm t₂ := rfl
end SelfMul
end ActTensor

section FirmnessDefs
/-- A left $S$-act $A$ is *firm* if $S \otimes_S A \to A$ is bijective. -/
@[expose] def IsLeftFirm (S A : Type*) [Semigroup S] [SemigroupAction S A] : Prop :=
  Function.Bijective (ActTensor.leftActMap S A)

lemma isLeftFirm_def (S A : Type*) [Semigroup S] [SemigroupAction S A] :
    IsLeftFirm S A = Function.Bijective (ActTensor.leftActMap S A) := rfl

/-- Characterization of `PaperLib.Semigroup.IsLeftFirm` via bijectivity of `leftActMap`. -/
@[grind =] theorem isLeftFirm_iff {S A : Type*} [Semigroup S] [SemigroupAction S A] :
    IsLeftFirm S A ↔ Function.Bijective (ActTensor.leftActMap S A) := Iff.rfl

/-- Every left firm $S$-act is left unitary. -/
theorem IsLeftFirm.isLeftUnitary {S A : Type*} [Semigroup S] [SemigroupAction S A]
    (hA : IsLeftFirm S A) : IsLeftUnitary S A := by
  rw [isLeftUnitary_iff]; intro a; obtain ⟨x, hx⟩ := hA.2 a
  obtain ⟨s, a', rfl⟩ := ActTensor.exists_tmul x; exact ⟨s, a', hx⟩

/-- A right $S$-act $B$ is *firm* if $B \otimes_S S \to B$ is bijective. -/
@[expose] def IsRightFirm (S B : Type*) [Semigroup S] [SemigroupAction Sᵐᵒᵖ B] : Prop :=
  Function.Bijective (ActTensor.rightActMap S B)

lemma isRightFirm_def (S B : Type*) [Semigroup S] [SemigroupAction Sᵐᵒᵖ B] :
    IsRightFirm S B = Function.Bijective (ActTensor.rightActMap S B) := rfl

/-- Characterization of `PaperLib.Semigroup.IsRightFirm` via bijectivity of `rightActMap`. -/
@[grind =] theorem isRightFirm_iff {S B : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ B] :
    IsRightFirm S B ↔ Function.Bijective (ActTensor.rightActMap S B) := Iff.rfl

/-- Every right firm $S$-act is right unitary. -/
theorem IsRightFirm.isRightUnitary {S B : Type*} [Semigroup S] [SemigroupAction Sᵐᵒᵖ B]
    (hB : IsRightFirm S B) : IsRightUnitary S B := by
  rw [isRightUnitary_iff]; intro b; obtain ⟨x, hx⟩ := hB.2 b
  obtain ⟨b', s, rfl⟩ := ActTensor.exists_tmul x; exact ⟨b', s, hx⟩

/-- A semigroup $S$ is *firm* if $\mu_S : S \otimes_S S \to S$ is bijective. -/
@[expose] def IsFirm (S : Type*) [Semigroup S] : Prop := Function.Bijective (ActTensor.mulMap S)

lemma isFirm_def (S : Type*) [Semigroup S] :
    IsFirm S = Function.Bijective (ActTensor.mulMap S) := rfl

/-- A semigroup $S$ is firm iff it is left firm as a regular left $S$-act over itself. -/
theorem isFirm_iff_isLeftFirm_self (S : Type*) [Semigroup S] : IsFirm S ↔ IsLeftFirm S S := Iff.rfl

/-- A semigroup $S$ is firm iff it is right firm as a regular right $S$-act over itself. -/
theorem isFirm_iff_isRightFirm_self (S : Type*) [Semigroup S] :
    IsFirm S ↔ IsRightFirm S S := Iff.rfl

/-- Characterization of `PaperLib.Semigroup.IsFirm` via bijectivity of `mulMap`. -/
@[grind =] theorem isFirm_iff {S : Type*} [Semigroup S] :
    IsFirm S ↔ Function.Bijective (ActTensor.mulMap S) := Iff.rfl

/-- A firm semigroup $S$ is canonically isomorphic to $S \otimes_S S$ via $\mu_S$. -/
@[expose] noncomputable def IsFirm.mulEquiv {S : Type*} [Semigroup S] (hS : IsFirm S) :
    ActTensor S S S ≃* S := _root_.MulEquiv.ofBijective (ActTensor.mulMapHom S) hS

@[simp, grind =] theorem IsFirm.mulEquiv_apply {S : Type*} [Semigroup S] (hS : IsFirm S)
    (x : ActTensor S S S) : hS.mulEquiv x = ActTensor.mulMap S x := rfl

/-- Passing to `MulOpposite` preserves and reflects firmness. -/
theorem isFirm_op_iff {S : Type*} [Semigroup S] : IsFirm Sᵐᵒᵖ ↔ IsFirm S := by
  let e : ActTensor Sᵐᵒᵖ Sᵐᵒᵖ Sᵐᵒᵖ ≃ ActTensor S S S :=
    ⟨ActTensor.lift (fun x y ↦ y.unop ⊗ₛ x.unop) fun x u y ↦ by
        change y.unop ⊗ₛ (u.unop * x.unop) = (y.unop * u.unop) ⊗ₛ x.unop
        exact (ActTensor.tmul_smul y.unop u.unop x.unop).symm,
      ActTensor.lift (fun a b ↦ MulOpposite.op b ⊗ₛ MulOpposite.op a) fun a s b ↦ by
        change MulOpposite.op b ⊗ₛ MulOpposite.op (a * s) =
          MulOpposite.op (s * b) ⊗ₛ MulOpposite.op a
        rw [MulOpposite.op_mul, MulOpposite.op_mul]
        exact (ActTensor.tmul_smul (MulOpposite.op b) (MulOpposite.op s) (MulOpposite.op a)).symm,
      fun x ↦ ActTensor.inductionOn x fun _ _ ↦ rfl, fun x ↦ ActTensor.inductionOn x fun _ _ ↦ rfl⟩
  have h1 : ActTensor.mulMap S = MulOpposite.unop ∘ ActTensor.mulMap Sᵐᵒᵖ ∘ e.symm :=
    funext fun x ↦ ActTensor.inductionOn x fun _ _ ↦ rfl
  have h2 : ActTensor.mulMap Sᵐᵒᵖ = MulOpposite.op ∘ ActTensor.mulMap S ∘ e :=
    funext fun x ↦ ActTensor.inductionOn x fun _ _ ↦ rfl
  rw [isFirm_iff, isFirm_iff]
  exact ⟨fun h ↦ h1 ▸ MulOpposite.unop_bijective.comp (h.comp e.symm.bijective),
    fun h ↦ h2 ▸ MulOpposite.op_bijective.comp (h.comp e.bijective)⟩
end FirmnessDefs
end Semigroup

namespace Monoid
open Semigroup
open scoped Semigroup.ActTensor
/-- Every monoid action `MulAction M A` is left firm. -/
theorem isLeftFirm (M A : Type*) [Monoid M] [MulAction M A] : IsLeftFirm M A := by
  rw [isLeftFirm_iff]; refine ⟨fun x y hxy ↦ ?_, fun a ↦ ⟨(1 : M) ⊗ₛ a, one_smul M a⟩⟩
  obtain ⟨m₁, a₁, rfl⟩ := ActTensor.exists_tmul x; obtain ⟨m₂, a₂, rfl⟩ := ActTensor.exists_tmul y
  simp only [ActTensor.leftActMap_tmul] at hxy
  rw [← show (1 : M) <• m₁ = m₁ from one_mul m₁, ActTensor.tmul_smul, hxy,
    ← ActTensor.tmul_smul, show (1 : M) <• m₂ = m₂ from one_mul m₂]

/-- Every right monoid action `MulAction Mᵐᵒᵖ B` is right firm. -/
theorem isRightFirm (M B : Type*) [Monoid M] [MulAction Mᵐᵒᵖ B] : IsRightFirm M B := by
  rw [isRightFirm_iff]; refine ⟨fun x y hxy ↦ ?_, fun b ↦ ⟨b ⊗ₛ (1 : M), ?_⟩⟩
  · obtain ⟨b₁, m₁, rfl⟩ := ActTensor.exists_tmul x; obtain ⟨b₂, m₂, rfl⟩ := ActTensor.exists_tmul y
    simp only [ActTensor.rightActMap_tmul] at hxy
    rw [← show m₁ • (1 : M) = m₁ from mul_one m₁, ← ActTensor.tmul_smul, hxy,
      ActTensor.tmul_smul, show m₂ • (1 : M) = m₂ from mul_one m₂]
  · change MulOpposite.op (1 : M) • b = b; rw [MulOpposite.op_one, one_smul]

/-- Every monoid is a firm semigroup. -/
theorem isFirm (M : Type*) [Monoid M] : IsFirm M := isLeftFirm M M
end Monoid

namespace MulEquiv
open Semigroup
open scoped Semigroup.ActTensor
/-- Semigroup isomorphisms preserve and reflect firmness. -/
theorem isFirm_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsFirm S ↔ IsFirm T := by
  have h1 : ActTensor.mulMap T = (e : S → T) ∘ ActTensor.mulMap S ∘
      (ActTensor.mulEquivCongr e).symm := funext fun x ↦ ActTensor.inductionOn x fun _ _ ↦ by
    simp [map_mul]
  have h2 : ActTensor.mulMap S = e.symm ∘ ActTensor.mulMap T ∘ ActTensor.mulEquivCongr e :=
    funext fun x ↦ ActTensor.inductionOn x fun _ _ ↦ by simp [map_mul]
  rw [Semigroup.isFirm_iff, Semigroup.isFirm_iff]
  exact ⟨fun h ↦ h1 ▸ e.bijective.comp (h.comp (ActTensor.mulEquivCongr e).symm.bijective),
    fun h ↦ h2 ▸ e.symm.bijective.comp (h.comp (ActTensor.mulEquivCongr e).bijective)⟩
end MulEquiv

namespace Semigroup
open scoped ActTensor

section FirmHierarchy
variable {S : Type*} [Semigroup S]
/-- Every semigroup with weak local units is firm. -/
theorem HasWeakLocalUnits.isFirm (hS : HasWeakLocalUnits S) : IsFirm S := by
  rw [hasWeakLocalUnits_iff] at hS; rw [isFirm_iff]
  refine ⟨fun x y hxy ↦ ?_, fun s ↦ let ⟨u, _, hus, _⟩ := hS s; ⟨u ⊗ₛ s, hus⟩⟩
  obtain ⟨s, t, rfl⟩ := ActTensor.exists_tmul x; obtain ⟨s', t', rfl⟩ := ActTensor.exists_tmul y
  simp only [ActTensor.mulMap_tmul] at hxy
  obtain ⟨u, _, hus, _⟩ := hS s; obtain ⟨_, v', _, ht'v'⟩ := hS t'
  calc (s ⊗ₛ t : ActTensor S S S) = (u * s) ⊗ₛ t := by rw [hus]
    _ = u ⊗ₛ (s' * (t' * v')) := (ActTensor.tmul_smul u s t).trans
        (by change u ⊗ₛ (s * t) = _; rw [hxy, ht'v'])
    _ = (u * (s' * t')) ⊗ₛ v' := by
        rw [← mul_assoc s' t' v']; exact (ActTensor.tmul_smul u _ v').symm
    _ = (s' * t') ⊗ₛ v' := by rw [← hxy, ← mul_assoc, hus]
    _ = s' ⊗ₛ t' := (ActTensor.tmul_smul s' t' v').trans
        (by change s' ⊗ₛ (t' * v') = _; rw [ht'v'])

/-- Every firm semigroup is factorizable ($S^2 = S$). -/
theorem IsFirm.isFactorizable (hS : IsFirm S) : IsFactorizable S := by
  rw [isFactorizable_iff]; intro s; obtain ⟨x, hx⟩ := (isFirm_iff.mp hS).2 s
  obtain ⟨s₁, s₂, rfl⟩ := ActTensor.exists_tmul x; exact ⟨s₁, s₂, hx.symm⟩

private lemma triple_factorization (hS : IsFactorizable S) (s : S) :
    ∃ s₁ s₂ s₃ : S, s = s₁ * s₂ * s₃ := by
  obtain ⟨a, b, rfl⟩ := isFactorizable_iff.mp hS s
  obtain ⟨a₁, a₂, rfl⟩ := isFactorizable_iff.mp hS a; exact ⟨a₁, a₂, b, rfl⟩

private lemma double_tensor_reassoc (a b a₁ a₂ a₃ u₁ u₂ u₃ : S) (ha : a = a₁ * a₂ * a₃)
    (hb : b = u₁ * u₂ * u₃) : (((a ⊗ₛ u₁ : ActTensor S S S) ⊗ₛ (u₂ ⊗ₛ u₃)) :
      ActTensor (ActTensor S S S) (ActTensor S S S) (ActTensor S S S)) =
    (a₁ ⊗ₛ a₂) ⊗ₛ (a₃ ⊗ₛ b) := by
  calc (((a ⊗ₛ u₁ : ActTensor S S S) ⊗ₛ (u₂ ⊗ₛ u₃)) :
        ActTensor (ActTensor S S S) (ActTensor S S S) (ActTensor S S S))
      = ((a₁ ⊗ₛ (a₂ * a₃ * u₁) : ActTensor S S S) ⊗ₛ (u₂ ⊗ₛ u₃)) := by
          rw [ha, mul_assoc a₁ a₂ a₃, show a₁ * (a₂ * a₃) = a₁ <• (a₂ * a₃) from rfl,
            ActTensor.tmul_smul, show (a₂ * a₃) • u₁ = a₂ * a₃ * u₁ from rfl, mul_assoc]
    _ = (a₁ ⊗ₛ a₂) ⊗ₛ ((a₃ ⊗ₛ u₁) * (u₂ ⊗ₛ u₃)) := by
          rw [← ActTensor.tmul_mul_tmul_right a₁ a₂ a₃ u₁]
          exact ActTensor.tmul_smul (a₁ ⊗ₛ a₂) (a₃ ⊗ₛ u₁) (u₂ ⊗ₛ u₃)
    _ = (a₁ ⊗ₛ a₂) ⊗ₛ (a₃ ⊗ₛ b) := by rw [ActTensor.tmul_mul_tmul_right, ← hb]

/-- Forward direction of **Laan–Reimaa's characterization**: $S$ factorizable $\implies$
$S \otimes_S S$ firm. -/
theorem IsFactorizable.isFirm_actTensorSelf (hS : IsFactorizable S) : IsFirm (ActTensor S S S) := by
  classical
  let T := ActTensor S S S; let f := triple_factorization hS
  let u₁ (b : S) := (f b).choose; let u₂ (b : S) := (f b).choose_spec.choose
  let u₃ (b : S) := (f b).choose_spec.choose_spec.choose
  have hu : ∀ b : S, b = u₁ b * u₂ b * u₃ b := fun b ↦ (f b).choose_spec.choose_spec.choose_spec
  let Φ : S → S → ActTensor T T T := fun a b ↦ (a ⊗ₛ u₁ b) ⊗ₛ (u₂ b ⊗ₛ u₃ b)
  have hΦ : ∀ (a s b : S), Φ (a <• s) b = Φ a (s • b) := fun a s b ↦ by
    obtain ⟨a₁, a₂, a₃, ha⟩ := f a
    have hsb : s * b = (s * u₁ b) * u₂ b * u₃ b := by (conv_lhs => rw [hu b]); simp [mul_assoc]
    have hL : (((a * s) ⊗ₛ u₁ b : T) ⊗ₛ (u₂ b ⊗ₛ u₃ b) : ActTensor T T T) =
        (a₁ ⊗ₛ a₂) ⊗ₛ (a₃ ⊗ₛ (s * b)) := by
      rw [show (a * s : S) = a <• s from rfl, ActTensor.tmul_smul a s (u₁ b)]
      exact double_tensor_reassoc a (s * b) a₁ a₂ a₃ (s * u₁ b) (u₂ b) (u₃ b) ha hsb
    exact hL.trans (double_tensor_reassoc a (s * b) a₁ a₂ a₃
      (u₁ (s * b)) (u₂ (s * b)) (u₃ (s * b)) ha (hu (s * b))).symm
  let σ : T → ActTensor T T T := ActTensor.lift Φ hΦ
  have hσ : ∀ (a b w₁ w₂ w₃ : S), b = w₁ * w₂ * w₃ → σ (a ⊗ₛ b) = (a ⊗ₛ w₁) ⊗ₛ (w₂ ⊗ₛ w₃) := by
    intro a b w₁ w₂ w₃ hb; obtain ⟨a₁, a₂, a₃, ha⟩ := f a
    exact (double_tensor_reassoc a b a₁ a₂ a₃ (u₁ b) (u₂ b) (u₃ b) ha (hu b)).trans
      (double_tensor_reassoc a b a₁ a₂ a₃ w₁ w₂ w₃ ha hb).symm
  rw [isFirm_iff]; refine Function.bijective_iff_has_inverse.mpr ⟨σ, fun z ↦ ?_, fun x ↦ ?_⟩
  · refine ActTensor.inductionOn z fun x y ↦ ActTensor.inductionOn x fun x₁ x₂ ↦
      ActTensor.inductionOn y fun y₁ y₂ ↦ ?_
    rw [ActTensor.mulMap_tmul, ActTensor.tmul_mul_tmul_right]
    exact hσ x₁ (x₂ * y₁ * y₂) x₂ y₁ y₂ rfl
  · refine ActTensor.inductionOn x fun a b ↦ ?_
    change ActTensor.mulMap T ((a ⊗ₛ u₁ b) ⊗ₛ (u₂ b ⊗ₛ u₃ b)) = a ⊗ₛ b
    rw [ActTensor.mulMap_tmul, ActTensor.tmul_mul_tmul_right, ← hu b]

/-- **Laan–Reimaa's characterization**: $S \otimes_S S$ is firm iff $S$ is factorizable. -/
theorem isFirm_actTensorSelf_iff_isFactorizable : IsFirm (ActTensor S S S) ↔ IsFactorizable S := by
  refine ⟨fun hT ↦ ?_, fun hS ↦ hS.isFirm_actTensorSelf⟩
  rw [isFactorizable_iff]; intro s; by_contra hs
  obtain ⟨x, y, hxy⟩ := isFactorizable_iff.mp hT.isFactorizable (s ⊗ₛ s)
  obtain ⟨x₁, x₂, rfl⟩ := ActTensor.exists_tmul x; obtain ⟨y₁, y₂, rfl⟩ := ActTensor.exists_tmul y
  rw [ActTensor.tmul_mul_tmul_right] at hxy
  let g : ActTensor S S S → Prop := ActTensor.lift (fun p q ↦ (p, q) = (s, s)) fun p u q ↦
    propext ⟨fun h ↦ (hs ⟨p, u, (congrArg Prod.fst h).symm⟩).elim,
      fun h ↦ (hs ⟨u, q, (congrArg Prod.snd h).symm⟩).elim⟩
  have heq : (x₁, x₂ * y₁ * y₂) = (s, s) := Eq.mp (congrArg g hxy) rfl
  exact hs ⟨x₂, y₁ * y₂, (congrArg Prod.snd heq).symm.trans (mul_assoc x₂ y₁ y₂)⟩
end FirmHierarchy

namespace ActTensor
/-- Equal $\mu_S$-images yield identical left products in $S \otimes_S S$. -/
theorem mulMapHom_mul_left_eq {S : Type*} [Semigroup S] {x y : ActTensor S S S}
    (h : mulMap S x = mulMap S y) (u : ActTensor S S S) : u * x = u * y := by
  rw [mul_eq_op_smul_mulMap, mul_eq_op_smul_mulMap, h]

/-- Equal $\mu_S$-images yield identical right products in $S \otimes_S S$. -/
theorem mulMapHom_mul_right_eq {S : Type*} [Semigroup S] {x y : ActTensor S S S}
    (h : mulMap S x = mulMap S y) (u : ActTensor S S S) : x * u = y * u := by
  rw [mul_eq_mulMap_smul, mul_eq_mulMap_smul, h]

/-- Unconditionally for every semigroup $S$, $\mu_S$ is almost injective. -/
theorem mulMapHom_isAlmostInjective (S : Type*) [Semigroup S] :
    IsAlmostInjective (mulMapHom S) := by
  rw [isAlmostInjective_iff_mul]; rintro a b ⟨x, hxa⟩ _ s₁ s₂ hφ
  calc a * s₁ * b = x * (a * s₁ * b) := by rw [← mul_assoc, ← mul_assoc, hxa]
    _ = x * (a * s₂ * b) := mulMapHom_mul_left_eq hφ x
    _ = a * s₂ * b := by rw [← mul_assoc, ← mul_assoc, hxa]

/-- Unconditionally for every semigroup $S$, idempotents lift along $\mu_S$ via
$f \mapsto f \otimes_S f$. -/
theorem idempotentsLiftAlong_mulMapHom (S : Type*) [Semigroup S] :
    IdempotentsLiftAlong (mulMapHom S) := by
  rw [idempotentsLiftAlong_iff]; intro f hf
  exact ⟨f ⊗ₛ f, by rw [isIdempotentElem_iff, tmul_mul_tmul, hf.eq, hf.eq],
    by simp only [mulMapHom_apply, mulMap_tmul, hf.eq]⟩
end ActTensor

/-- If $S$ is factorizable, then $\mu_S$ is a strict local isomorphism. -/
theorem IsFactorizable.isStrictLocalIso_mulMapHom {S : Type*} [Semigroup S]
    (hS : IsFactorizable S) : IsStrictLocalIso (ActTensor.mulMapHom S) := by
  rw [isStrictLocalIso_iff]; refine ⟨ActTensor.mulMapHom_isAlmostInjective S, fun s ↦ ?_⟩
  obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s; exact ⟨s₁ ⊗ₛ s₂, rfl⟩

/-- If $S$ is factorizable, then von Neumann regular elements lift along $\mu_S$. -/
theorem IsFactorizable.regularElemsLiftAlong_mulMapHom {S : Type*} [Semigroup S]
    (hS : IsFactorizable S) : RegularElemsLiftAlong (ActTensor.mulMapHom S) :=
  hS.isStrictLocalIso_mulMapHom.regularElemsLiftAlong (ActTensor.idempotentsLiftAlong_mulMapHom S)

/-! ### 5. Four-Element Separation Witness -/

/-- Four-element semigroup $S_4 = \{0, e, a, c\}$ with $e^2 = e$, $e a = a$, $c e = c$ (other
products $0$), separating factorizability from firmness. -/
inductive FourEltSemigroup : Type | zero | e | a | c deriving DecidableEq

namespace FourEltSemigroup
/-- Finite enumeration instance for `FourEltSemigroup`. -/
instance : Fintype FourEltSemigroup := ⟨{.zero, .e, .a, .c}, fun x ↦ by cases x <;> decide⟩

/-- `FourEltSemigroup` is nontrivial. -/
instance : Nontrivial FourEltSemigroup := ⟨⟨.zero, .e, by decide⟩⟩

/-- Multiplication on `FourEltSemigroup`: $e^2 = e$, $e a = a$, $c e = c$, all else $0$. -/
instance : Mul FourEltSemigroup where
  mul | .e, .e => .e | .e, .a => .a | .c, .e => .c | _, _ => .zero

/-- Associative semigroup structure on `FourEltSemigroup`. -/
instance : Semigroup FourEltSemigroup where
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- `FourEltSemigroup` is factorizable. -/
theorem isFactorizable : IsFactorizable FourEltSemigroup := by
  rw [isFactorizable_iff]; rintro (_ | _ | _ | _)
  exacts [⟨.zero, .zero, rfl⟩, ⟨.e, .e, rfl⟩, ⟨.e, .a, rfl⟩, ⟨.c, .e, rfl⟩]

/-- In $S_4 \otimes_{S_4} S_4$, $c \otimes a \ne 0 \otimes 0$. -/
theorem tmul_c_a_ne_tmul_zero_zero :
    (.c ⊗ₛ .a : ActTensor FourEltSemigroup FourEltSemigroup FourEltSemigroup) ≠ .zero ⊗ₛ .zero := by
  let g := ActTensor.lift (S := FourEltSemigroup) (fun x y : FourEltSemigroup ↦
    decide (x = .c ∧ y = .a)) fun x s y ↦ by cases x <;> cases s <;> cases y <;> rfl
  intro h; exact absurd (congrArg g h) (by decide)

/-- `FourEltSemigroup` is not firm. -/
theorem not_isFirm : ¬ IsFirm FourEltSemigroup := fun h ↦
  tmul_c_a_ne_tmul_zero_zero ((isFirm_iff.mp h).1 rfl)

/-- $\mu_{S_4} : S_4 \otimes_{S_4} S_4 \to_{\mathrm{n}*} S_4$ is a strict local isomorphism. -/
theorem isStrictLocalIso_mulMapHom : IsStrictLocalIso (ActTensor.mulMapHom FourEltSemigroup) :=
  isFactorizable.isStrictLocalIso_mulMapHom

/-- Idempotents lift along $\mu_{S_4}$. -/
theorem idempotentsLiftAlong_mulMapHom :
    IdempotentsLiftAlong (ActTensor.mulMapHom FourEltSemigroup) :=
  ActTensor.idempotentsLiftAlong_mulMapHom FourEltSemigroup

/-- $\mu_{S_4}$ is not injective. -/
theorem not_injective_mulMapHom : ¬ Function.Injective (ActTensor.mulMapHom FourEltSemigroup) :=
  fun hinj ↦ tmul_c_a_ne_tmul_zero_zero (hinj rfl)

/-- $\mu_{S_4}$ fails to be injective on $(c \otimes e)(S_4 \otimes_{S_4} S_4)$. -/
theorem not_injOn_rightMul_mulMapHom :
    ¬ Set.InjOn (ActTensor.mulMapHom FourEltSemigroup) (Set.range (((.c ⊗ₛ .e :
        ActTensor FourEltSemigroup FourEltSemigroup FourEltSemigroup)) * ·)) := fun hinj ↦
  tmul_c_a_ne_tmul_zero_zero (hinj (show (.c ⊗ₛ .a : ActTensor FourEltSemigroup
      FourEltSemigroup FourEltSemigroup) ∈ _ from ⟨.e ⊗ₛ .a, rfl⟩)
    (show (.zero ⊗ₛ .zero : ActTensor FourEltSemigroup
      FourEltSemigroup FourEltSemigroup) ∈ _ from ⟨.zero ⊗ₛ .zero, rfl⟩) rfl)

/-- $S_4 \otimes_{S_4} S_4$ is a firm semigroup. -/
theorem isFirm_actTensorSelf :
    IsFirm (ActTensor FourEltSemigroup FourEltSemigroup FourEltSemigroup) :=
  isFactorizable.isFirm_actTensorSelf

/-- $S_4 \otimes_{S_4} S_4$ does not have weak local units. -/
theorem not_hasWeakLocalUnits_actTensorSelf :
    ¬ HasWeakLocalUnits (ActTensor FourEltSemigroup FourEltSemigroup FourEltSemigroup) := by
  intro hW; obtain ⟨u, _, hu, _⟩ := hasWeakLocalUnits_iff.mp hW (.c ⊗ₛ .a)
  obtain ⟨x, y, rfl⟩ := ActTensor.exists_tmul u
  have hyc : y * .c = .zero := by cases y <;> rfl
  have hx0 : x * .zero = .zero := by cases x <;> rfl
  have hprod : (x ⊗ₛ y : ActTensor FourEltSemigroup FourEltSemigroup FourEltSemigroup) *
      (.c ⊗ₛ .a) = .zero ⊗ₛ .zero := by
    calc (x ⊗ₛ y : ActTensor FourEltSemigroup FourEltSemigroup FourEltSemigroup) * (.c ⊗ₛ .a)
        = x ⊗ₛ (y * .c * .a) := ActTensor.tmul_mul_tmul_right x y .c .a
      _ = x ⊗ₛ (.zero * .zero) := by rw [hyc]; rfl
      _ = (x <• FourEltSemigroup.zero) ⊗ₛ FourEltSemigroup.zero :=
          (ActTensor.tmul_smul x FourEltSemigroup.zero FourEltSemigroup.zero).symm
      _ = .zero ⊗ₛ .zero := by rw [show x <• FourEltSemigroup.zero = x * .zero from rfl, hx0]
  exact tmul_c_a_ne_tmul_zero_zero (hu.symm.trans hprod)
end FourEltSemigroup
end Semigroup

end PaperLib
