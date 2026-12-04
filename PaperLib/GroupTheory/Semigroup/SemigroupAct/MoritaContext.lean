module

public import PaperLib.GroupTheory.Semigroup.SemigroupAct.Tensor
public import PaperLib.GroupTheory.Semigroup.SemigroupAct.ReesMatrix
import Mathlib.Logic.Small.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Morita Contexts, Morita Semigroups, and Strong Morita Equivalence

Foundations of Morita theory for semigroups following Talwar (1995), Laan–Márki (2011), and
Lawson (2011): balanced biact pairings (`PaperLib.Semigroup.BiactPairing`), Morita semigroups
(`PaperLib.Semigroup.MoritaSemigroup`) constructed from tensor products $Q \otimes_S P$ with
associative sandwich multiplication, Morita contexts (`PaperLib.Semigroup.MoritaPairing`) between
semigroups $S$ and $T$, strong Morita equivalence (`PaperLib.Semigroup.StronglyMoritaEquiv`) with
universe-shrinking invariance (`PaperLib.Semigroup.StronglyMoritaEquiv.of_context`),
equivalence-relation properties on factorizable semigroups, strong Morita equivalence of Rees
matrix semigroups (`Semigroup.ReesMatrix`), and a concrete `[Nontrivial]` witness showing strong
Morita equivalence strictly generalizes isomorphism.

## Main definitions

- `PaperLib.Semigroup.BiactPairing`, `PaperLib.Semigroup.BiactPairing.IsSurjective`: balanced
  pairings $\beta : P \times Q \to S$ for a left $S$-act $P$ and right $S$-act $Q$.
- `PaperLib.Semigroup.MoritaSemigroup`, `PaperLib.Semigroup.MoritaSemigroup.tmul`,
  `PaperLib.Semigroup.MoritaSemigroup.equivActTensor`, `PaperLib.Semigroup.MoritaSemigroup.lift`,
  `PaperLib.Semigroup.MoritaSemigroup.instSemigroup`,
  `PaperLib.Semigroup.MoritaSemigroup.IsUnitary`,
  `PaperLib.Semigroup.MoritaSemigroup.IsSurjectivelyDefined`: Morita semigroup
  $\mathcal{M}(S; P, Q; \beta)$ with carrier $Q \otimes_S P$ and multiplication
  $(q \otimes p)(q' \otimes p') = q \otimes (\beta(p, q') \bullet p')$.
- `PaperLib.Semigroup.MoritaPairing`, `PaperLib.Semigroup.MoritaPairing.IsUnitary`,
  `PaperLib.Semigroup.MoritaPairing.IsSurjective`, `PaperLib.Semigroup.MoritaPairing.symm`,
  `PaperLib.Semigroup.MoritaPairing.rightPairing`,
  `PaperLib.Semigroup.MoritaPairing.leftPairing`, `PaperLib.Semigroup.MoritaPairing.phiHom`,
  `PaperLib.Semigroup.MoritaPairing.thetaHom`: Morita contexts
  $(S, T, {}_S P_T, {}_T Q_S, \theta, \phi)$ and induced Morita semigroup homomorphisms.
- `PaperLib.Semigroup.StronglyMoritaEquiv`: universe-polymorphic strong Morita equivalence.

## Main results

- `PaperLib.Semigroup.MoritaSemigroup.inductionOn`,
  `PaperLib.Semigroup.MoritaSemigroup.exists_tmul`,
  `PaperLib.Semigroup.MoritaSemigroup.tmul_smul`,
  `PaperLib.Semigroup.MoritaSemigroup.tmul_mul_tmul`,
  `PaperLib.Semigroup.MoritaSemigroup.tmul_mul_tmul_left`: elementary tensor calculus and
  multiplication laws in Morita semigroups.
- `PaperLib.Semigroup.MoritaPairing.isFactorizable_left`,
  `PaperLib.Semigroup.MoritaPairing.isFactorizable_right`: factorizability of both semigroups from
  a unitary surjective Morita context.
- `PaperLib.Semigroup.StronglyMoritaEquiv.of_context`,
  `PaperLib.Semigroup.StronglyMoritaEquiv.isFactorizable_left`,
  `PaperLib.Semigroup.StronglyMoritaEquiv.isFactorizable_right`,
  `PaperLib.Semigroup.StronglyMoritaEquiv.refl_of_isFactorizable`,
  `PaperLib.Semigroup.StronglyMoritaEquiv.symm`, `PaperLib.Semigroup.StronglyMoritaEquiv.trans`,
  `PaperLib.MulEquiv.stronglyMoritaEquiv`, `PaperLib.MulEquiv.stronglyMoritaEquiv_iff_left`,
  `PaperLib.MulEquiv.stronglyMoritaEquiv_iff_right`: universe-shrinking invariance and
  equivalence-relation properties on factorizable semigroups.
- `PaperLib.Semigroup.ReesMatrix.stronglyMoritaEquiv_of_isFactorizable`,
  `PaperLib.Semigroup.ReesMatrix.stronglyMoritaEquiv_iff_isFactorizable`,
  `PaperLib.Semigroup.stronglyMoritaEquiv_zmod2_reesMatrix_bool`,
  `PaperLib.Semigroup.isEmpty_mulEquiv_zmod2_reesMatrix_bool`: Rees matrix strong Morita
  equivalence and nontrivial separation from semigroup isomorphism.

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

semigroup act, Morita context, Morita semigroup, strong Morita equivalence, Rees matrix semigroup
-/

public section

universe u u' v v' w w₁ w₂

namespace PaperLib

open _root_.Semigroup
open scoped RightActions

namespace Semigroup

open scoped ActTensor

/-! ### 1. Biact Pairings -/

section BiactPairingDef

/-- A balanced pairing $\beta : P \times Q \to S$ from a left $S$-act $P$ and a right $S$-act $Q$
into a semigroup $S$, satisfying $\beta(s \bullet p, q) = s\,\beta(p, q)$ and
$\beta(p, q \mathrel{<\!\!\bullet} s) = \beta(p, q)\,s$. -/
@[ext]
structure BiactPairing (S P Q : Type*) [Semigroup S] [SMul S P] [SMul Sᵐᵒᵖ Q] where
  /-- The underlying two-variable map $P \to Q \to S$. -/
  toFun : P → Q → S
  /-- Left $S$-equivariance in the first argument: $\beta(s \bullet p, q) = s\,\beta(p, q)$. -/
  map_smul_left : ∀ (s : S) (p : P) (q : Q), toFun (s • p) q = s * toFun p q
  /-- Right $S$-equivariance in the second argument: $\beta(p, q <\!\bullet s) = \beta(p, q)\,s$. -/
  map_smul_right : ∀ (p : P) (q : Q) (s : S), toFun p (q <• s) = toFun p q * s

namespace BiactPairing

variable {S P Q : Type*} [Semigroup S] [SMul S P] [SMul Sᵐᵒᵖ Q]

/-- Function coercion on `PaperLib.Semigroup.BiactPairing S P Q`. -/
instance instCoeFun : CoeFun (BiactPairing S P Q) (fun _ ↦ P → Q → S) :=
  ⟨BiactPairing.toFun⟩

@[simp] theorem coe_mk (f : P → Q → S)
    (hL : ∀ (s : S) (p : P) (q : Q), f (s • p) q = s * f p q)
    (hR : ∀ (p : P) (q : Q) (s : S), f p (q <• s) = f p q * s) (p : P) (q : Q) :
    (BiactPairing.mk f hL hR) p q = f p q := rfl

@[simp, grind =] theorem map_smul_left' (β : BiactPairing S P Q) (s : S) (p : P) (q : Q) :
    β (s • p) q = s * β p q := β.map_smul_left s p q

@[simp, grind =] theorem map_smul_right' (β : BiactPairing S P Q) (p : P) (q : Q) (s : S) :
    β p (q <• s) = β p q * s := β.map_smul_right p q s

/-- A biact pairing $\beta : P \times Q \to S$ is *surjective* if every $s \in S$ lies in the
image of $\beta$. -/
@[expose] def IsSurjective (β : BiactPairing S P Q) : Prop :=
  ∀ s : S, ∃ p : P, ∃ q : Q, β p q = s

/-- Definitional unfolding of `PaperLib.Semigroup.BiactPairing.IsSurjective`. -/
theorem isSurjective_def (β : BiactPairing S P Q) :
    β.IsSurjective = ∀ s : S, ∃ p : P, ∃ q : Q, β p q = s := by rfl

/-- Characterization of `PaperLib.Semigroup.BiactPairing.IsSurjective`. -/
@[grind =] theorem isSurjective_iff (β : BiactPairing S P Q) :
    β.IsSurjective ↔ ∀ s : S, ∃ p : P, ∃ q : Q, β p q = s := Iff.rfl

end BiactPairing
end BiactPairingDef

/-! ### 2. Morita Semigroups -/

section MoritaSemigroupDef

/-- The Morita semigroup $\mathcal{M}(S; P, Q; \beta)$ associated to a semigroup $S$, a left $S$-act
$P$, a right $S$-act $Q$, and a biact pairing $\beta : P \times Q \to S$. Wrapping `ActTensor S Q P`
in a dedicated structure avoids a `Semigroup` instance diamond with `ActTensor S S S`. -/
@[ext]
structure MoritaSemigroup {S P Q : Type*} [Semigroup S] [SemigroupAction S P]
    [SemigroupAction Sᵐᵒᵖ Q] (β : BiactPairing S P Q) where
  /-- The underlying tensor element in $Q \otimes_S P$. -/
  toTensor : ActTensor S Q P

namespace MoritaSemigroup

variable {S P Q : Type*} [Semigroup S] [SemigroupAction S P] [SemigroupAction Sᵐᵒᵖ Q]

/-- Elementary tensor $q \otimes p$ in `PaperLib.Semigroup.MoritaSemigroup β`. -/
@[expose] def tmul {β : BiactPairing S P Q} (q : Q) (p : P) : MoritaSemigroup β := ⟨q ⊗ₛ p⟩

/-- Definitional unfolding of `PaperLib.Semigroup.MoritaSemigroup.tmul`. -/
theorem tmul_def {β : BiactPairing S P Q} (q : Q) (p : P) :
    (tmul q p : MoritaSemigroup β) = ⟨q ⊗ₛ p⟩ := by rfl

@[simp, grind =] theorem toTensor_tmul {β : BiactPairing S P Q} (q : Q) (p : P) :
    (tmul q p : MoritaSemigroup β).toTensor = q ⊗ₛ p := by rfl

/-- Canonical bijection between `PaperLib.Semigroup.MoritaSemigroup β` and `ActTensor S Q P`. -/
@[expose] def equivActTensor (β : BiactPairing S P Q) : MoritaSemigroup β ≃ ActTensor S Q P where
  toFun := MoritaSemigroup.toTensor
  invFun := MoritaSemigroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivActTensor_apply {β : BiactPairing S P Q} (x : MoritaSemigroup β) :
    equivActTensor β x = x.toTensor := by rfl

@[simp, grind =] theorem equivActTensor_symm_apply {β : BiactPairing S P Q}
    (x : ActTensor S Q P) : (equivActTensor β).symm x = ⟨x⟩ := by rfl

/-- Elimination principle reducing a predicate on `PaperLib.Semigroup.MoritaSemigroup β` to
elementary tensors `tmul q p`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {β : BiactPairing S P Q} {motive : MoritaSemigroup β → Prop}
    (x : MoritaSemigroup β) (h : ∀ (q : Q) (p : P), motive (tmul q p)) : motive x := by
  rcases x with ⟨t⟩
  exact ActTensor.inductionOn t h

/-- Every element of `PaperLib.Semigroup.MoritaSemigroup β` is an elementary tensor `tmul q p`. -/
theorem exists_tmul {β : BiactPairing S P Q} (x : MoritaSemigroup β) :
    ∃ (q : Q) (p : P), tmul q p = x := by
  induction x with
  | h q p => exact ⟨q, p, rfl⟩

/-- Elementary $S$-balancing identity `(q <• s) ⊗ p = q ⊗ (s • p)` in `MoritaSemigroup β`. -/
theorem tmul_smul {β : BiactPairing S P Q} (q : Q) (s : S) (p : P) :
    (tmul (q <• s) p : MoritaSemigroup β) = tmul q (s • p) :=
  MoritaSemigroup.ext (ActTensor.tmul_smul q s p)

/-- Universal property of `PaperLib.Semigroup.MoritaSemigroup β`: lift an $S$-balanced map
$f : Q \to P \to C$. -/
@[expose] def lift {β : BiactPairing S P Q} {C : Type*} (f : Q → P → C)
    (hf : ∀ (q : Q) (s : S) (p : P), f (q <• s) p = f q (s • p)) : MoritaSemigroup β → C :=
  fun x ↦ ActTensor.lift f hf x.toTensor

@[simp, grind =] theorem lift_tmul {β : BiactPairing S P Q} {C : Type*} (f : Q → P → C)
    (hf : ∀ (q : Q) (s : S) (p : P), f (q <• s) p = f q (s • p)) (q : Q) (p : P) :
    lift (β := β) f hf (tmul q p) = f q p := by rfl

/-- Function extensionality on `PaperLib.Semigroup.MoritaSemigroup β`. -/
@[ext] theorem fun_ext {β : BiactPairing S P Q} {C : Type*} {g h : MoritaSemigroup β → C}
    (H : ∀ (q : Q) (p : P), g (tmul q p) = h (tmul q p)) : g = h :=
  funext fun x ↦ MoritaSemigroup.inductionOn x H

/-- Associative Morita semigroup multiplication $(q \otimes p)(q' \otimes p') =
q \otimes (\beta(p, q') \bullet p')$. -/
instance instSemigroup (β : BiactPairing S P Q) : Semigroup (MoritaSemigroup β) where
  mul x y :=
    ⟨ActTensor.lift₂ (fun q p q' p' ↦ (q ⊗ₛ (β p q' • p') : ActTensor S Q P))
      (fun q s p q' p' ↦ by
        simp only [BiactPairing.map_smul_left', mul_smul]
        exact ActTensor.tmul_smul q s (β p q' • p'))
      (fun q p q' s p' ↦ by
        simp only [BiactPairing.map_smul_right', mul_smul])
      x.toTensor y.toTensor⟩
  mul_assoc x y z := by
    induction x with
    | h q₁ p₁ =>
      induction y with
      | h q₂ p₂ =>
        induction z with
        | h q₃ p₃ =>
          apply MoritaSemigroup.ext
          change q₁ ⊗ₛ (β (β p₁ q₂ • p₂) q₃ • p₃) = q₁ ⊗ₛ (β p₁ q₂ • (β p₂ q₃ • p₃))
          rw [BiactPairing.map_smul_left', mul_smul]

@[simp, grind =] theorem tmul_mul_tmul {β : BiactPairing S P Q} (q : Q) (p : P) (q' : Q)
    (p' : P) : (tmul q p : MoritaSemigroup β) * tmul q' p' = tmul q (β p q' • p') := by rfl

/-- Left-balanced multiplication formula $(q \otimes p)(q' \otimes p') =
(q \mathrel{<\!\!\bullet} \beta(p, q')) \otimes p'$. -/
theorem tmul_mul_tmul_left {β : BiactPairing S P Q} (q : Q) (p : P) (q' : Q) (p' : P) :
    (tmul q p : MoritaSemigroup β) * tmul q' p' = tmul (q <• β p q') p' :=
  (tmul_smul q (β p q') p').symm

/-- A Morita semigroup $\mathcal{M}(S; P, Q; \beta)$ is *unitary* if $P$ is left $S$-unitary and
$Q$ is right $S$-unitary. -/
structure IsUnitary (_β : BiactPairing S P Q) : Prop where
  /-- $P$ is left $S$-unitary. -/
  isLeftUnitary : IsLeftUnitary S P
  /-- $Q$ is right $S$-unitary. -/
  isRightUnitary : IsRightUnitary S Q

/-- Characterization of `PaperLib.Semigroup.MoritaSemigroup.IsUnitary`. -/
@[grind =] theorem isUnitary_iff (β : BiactPairing S P Q) :
    IsUnitary β ↔ IsLeftUnitary S P ∧ IsRightUnitary S Q :=
  ⟨fun h ↦ ⟨h.isLeftUnitary, h.isRightUnitary⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A Morita semigroup $\mathcal{M}(S; P, Q; \beta)$ is *surjectively defined* if $\beta$ is
surjective onto $S$. -/
@[expose] def IsSurjectivelyDefined (β : BiactPairing S P Q) : Prop :=
  β.IsSurjective

/-- Definitional unfolding of `PaperLib.Semigroup.MoritaSemigroup.IsSurjectivelyDefined`. -/
theorem isSurjectivelyDefined_def (β : BiactPairing S P Q) :
    IsSurjectivelyDefined β = β.IsSurjective := by rfl

/-- Characterization of `PaperLib.Semigroup.MoritaSemigroup.IsSurjectivelyDefined`. -/
@[grind =] theorem isSurjectivelyDefined_iff (β : BiactPairing S P Q) :
    IsSurjectivelyDefined β ↔ β.IsSurjective := Iff.rfl

end MoritaSemigroup
end MoritaSemigroupDef

/-! ### 3. Morita Contexts -/

section MoritaPairingDef

/-- A Morita context $(S, T, {}_S P_T, {}_T Q_S, \theta, \phi)$ between semigroups $S$ and $T$,
consisting of biacts ${}_S P_T$ and ${}_T Q_S$ together with biact homomorphisms
$\theta : P \otimes_T Q \to S$ and $\phi : Q \otimes_S P \to T$ satisfying the associativity
compatibility axioms $\theta(p \otimes q) \bullet p' = p \mathrel{<\!\!\bullet} \phi(q \otimes p')$
and $q' \mathrel{<\!\!\bullet} \theta(p \otimes q) = \phi(q' \otimes p) \bullet q$. -/
structure MoritaPairing (S : Type u) (T : Type v) (P : Type w₁) (Q : Type w₂)
    [Semigroup S] [Semigroup T] [SemigroupAction S P] [SemigroupAction Tᵐᵒᵖ P]
    [SMulCommClass S Tᵐᵒᵖ P] [SemigroupAction T Q] [SemigroupAction Sᵐᵒᵖ Q]
    [SMulCommClass T Sᵐᵒᵖ Q] where
  /-- The $(S, S)$-biact map $\theta : P \otimes_T Q \to S$. -/
  theta : ActTensor T P Q → S
  /-- The $(T, T)$-biact map $\phi : Q \otimes_S P \to T$. -/
  phi : ActTensor S Q P → T
  /-- Left $S$-equivariance of $\theta$. -/
  theta_smul : ∀ (s : S) (x : ActTensor T P Q), theta (s • x) = s * theta x
  /-- Right $S$-equivariance of $\theta$. -/
  theta_op_smul : ∀ (x : ActTensor T P Q) (s : S), theta (x <• s) = theta x * s
  /-- Left $T$-equivariance of $\phi$. -/
  phi_smul : ∀ (t : T) (x : ActTensor S Q P), phi (t • x) = t * phi x
  /-- Right $T$-equivariance of $\phi$. -/
  phi_op_smul : ∀ (x : ActTensor S Q P) (t : T), phi (x <• t) = phi x * t
  /-- First Morita compatibility identity:
  $\theta(p \otimes_T q) \bullet p' = p \mathrel{<\!\!\bullet} \phi(q \otimes_S p')$. -/
  theta_smul_eq_smul_phi :
    ∀ (p : P) (q : Q) (p' : P), theta (p ⊗ₛ q) • p' = p <• phi (q ⊗ₛ p')
  /-- Second Morita compatibility identity:
  $q' \mathrel{<\!\!\bullet} \theta(p \otimes_T q) = \phi(q' \otimes_S p) \bullet q$. -/
  op_smul_theta_eq_phi_smul :
    ∀ (q' : Q) (p : P) (q : Q), q' <• theta (p ⊗ₛ q) = phi (q' ⊗ₛ p) • q

namespace MoritaPairing

variable {S : Type u} {T : Type v} {P : Type w₁} {Q : Type w₂}
  [Semigroup S] [Semigroup T] [SemigroupAction S P] [SemigroupAction Tᵐᵒᵖ P]
  [SMulCommClass S Tᵐᵒᵖ P] [SemigroupAction T Q] [SemigroupAction Sᵐᵒᵖ Q]
  [SMulCommClass T Sᵐᵒᵖ Q]

/-- A Morita context is *unitary* if both biacts ${}_S P_T$ and ${}_T Q_S$ are biunitary. -/
structure IsUnitary (_C : MoritaPairing S T P Q) : Prop where
  /-- The $(S, T)$-biact $P$ is biunitary. -/
  isBiunitary_left : IsBiunitary S T P
  /-- The $(T, S)$-biact $Q$ is biunitary. -/
  isBiunitary_right : IsBiunitary T S Q

/-- Characterization of `PaperLib.Semigroup.MoritaPairing.IsUnitary`. -/
@[grind =] theorem isUnitary_iff (C : MoritaPairing S T P Q) :
    C.IsUnitary ↔ IsBiunitary S T P ∧ IsBiunitary T S Q :=
  ⟨fun h ↦ ⟨h.isBiunitary_left, h.isBiunitary_right⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A Morita context is *surjective* if both $\theta$ and $\phi$ are surjective. -/
@[expose] def IsSurjective (C : MoritaPairing S T P Q) : Prop :=
  Function.Surjective C.theta ∧ Function.Surjective C.phi

/-- Definitional unfolding of `PaperLib.Semigroup.MoritaPairing.IsSurjective`. -/
theorem isSurjective_def (C : MoritaPairing S T P Q) :
    C.IsSurjective = (Function.Surjective C.theta ∧ Function.Surjective C.phi) := by rfl

/-- Characterization of `PaperLib.Semigroup.MoritaPairing.IsSurjective`. -/
@[grind =] theorem isSurjective_iff (C : MoritaPairing S T P Q) :
    C.IsSurjective ↔ Function.Surjective C.theta ∧ Function.Surjective C.phi := Iff.rfl

/-- Symmetry of a Morita context, swapping $(S, P, \theta)$ and $(T, Q, \phi)$. -/
@[expose] def symm (C : MoritaPairing S T P Q) : MoritaPairing T S Q P where
  theta := C.phi
  phi := C.theta
  theta_smul := C.phi_smul
  theta_op_smul := C.phi_op_smul
  phi_smul := C.theta_smul
  phi_op_smul := C.theta_op_smul
  theta_smul_eq_smul_phi q p q' := (C.op_smul_theta_eq_phi_smul q p q').symm
  op_smul_theta_eq_phi_smul p' q p := (C.theta_smul_eq_smul_phi p' q p).symm

@[simp, grind =] theorem symm_theta (C : MoritaPairing S T P Q) : C.symm.theta = C.phi := by rfl

@[simp, grind =] theorem symm_phi (C : MoritaPairing S T P Q) : C.symm.phi = C.theta := by rfl

/-- Symmetry of a Morita context preserves and reflects unitarity. -/
theorem isUnitary_symm_iff (C : MoritaPairing S T P Q) :
    C.symm.IsUnitary ↔ C.IsUnitary :=
  ⟨fun h ↦ ⟨h.isBiunitary_right, h.isBiunitary_left⟩,
   fun h ↦ ⟨h.isBiunitary_right, h.isBiunitary_left⟩⟩

/-- Symmetry of a Morita context preserves and reflects surjectivity. -/
theorem isSurjective_symm_iff (C : MoritaPairing S T P Q) :
    C.symm.IsSurjective ↔ C.IsSurjective :=
  and_comm

/-- The biact pairing $P \times Q \to S$, $(p, q) \mapsto \theta(p \otimes_T q)$, induced by a
Morita context. -/
@[expose] def rightPairing (C : MoritaPairing S T P Q) : BiactPairing S P Q where
  toFun p q := C.theta (p ⊗ₛ q)
  map_smul_left s p q := C.theta_smul s (p ⊗ₛ q)
  map_smul_right p q s := C.theta_op_smul (p ⊗ₛ q) s

@[simp, grind =] theorem rightPairing_apply (C : MoritaPairing S T P Q) (p : P) (q : Q) :
    C.rightPairing p q = C.theta (p ⊗ₛ q) := by rfl

/-- Surjectivity of `rightPairing` is equivalent to surjectivity of $\theta$. -/
theorem isSurjective_rightPairing_iff (C : MoritaPairing S T P Q) :
    C.rightPairing.IsSurjective ↔ Function.Surjective C.theta := by
  rw [BiactPairing.isSurjective_iff]
  constructor
  · intro h s
    obtain ⟨p, q, hpq⟩ := h s
    exact ⟨p ⊗ₛ q, hpq⟩
  · intro h s
    obtain ⟨x, hx⟩ := h s
    obtain ⟨p, q, rfl⟩ := ActTensor.exists_tmul x
    exact ⟨p, q, hx⟩

/-- The biact pairing $Q \times P \to T$, $(q, p) \mapsto \phi(q \otimes_S p)$, induced by a
Morita context. -/
@[expose] def leftPairing (C : MoritaPairing S T P Q) : BiactPairing T Q P :=
  C.symm.rightPairing

@[simp, grind =] theorem leftPairing_apply (C : MoritaPairing S T P Q) (q : Q) (p : P) :
    C.leftPairing q p = C.phi (q ⊗ₛ p) := by rfl

/-- Surjectivity of `leftPairing` is equivalent to surjectivity of $\phi$. -/
theorem isSurjective_leftPairing_iff (C : MoritaPairing S T P Q) :
    C.leftPairing.IsSurjective ↔ Function.Surjective C.phi :=
  C.symm.isSurjective_rightPairing_iff

/-- Semigroup homomorphism $\mathcal{M}(S; P, Q; \theta) \to_{\mathrm{n}*} T$ induced by $\phi$. -/
@[expose] def phiHom (C : MoritaPairing S T P Q) : MoritaSemigroup C.rightPairing →ₙ* T where
  toFun x := C.phi x.toTensor
  map_mul' x y := by
    induction x with
    | h q p =>
      induction y with
      | h q' p' =>
        change C.phi (q ⊗ₛ (C.theta (p ⊗ₛ q') • p')) = C.phi (q ⊗ₛ p) * C.phi (q' ⊗ₛ p')
        rw [C.theta_smul_eq_smul_phi p q' p']
        exact C.phi_op_smul (q ⊗ₛ p) (C.phi (q' ⊗ₛ p'))

@[simp, grind =] theorem phiHom_apply (C : MoritaPairing S T P Q)
    (x : MoritaSemigroup C.rightPairing) : C.phiHom x = C.phi x.toTensor := by rfl

/-- Evaluation of `phiHom` on an elementary tensor $q \otimes p$. -/
theorem phiHom_tmul (C : MoritaPairing S T P Q) (q : Q) (p : P) :
    C.phiHom (MoritaSemigroup.tmul q p) = C.phi (q ⊗ₛ p) := by rfl

/-- Surjectivity of `phiHom` is equivalent to surjectivity of $\phi$. -/
theorem surjective_phiHom_iff (C : MoritaPairing S T P Q) :
    Function.Surjective C.phiHom ↔ Function.Surjective C.phi := by
  constructor
  · intro h t
    obtain ⟨x, hx⟩ := h t
    exact ⟨x.toTensor, hx⟩
  · intro h t
    obtain ⟨x, hx⟩ := h t
    exact ⟨⟨x⟩, hx⟩

/-- Semigroup homomorphism $\mathcal{M}(T; Q, P; \phi) \to_{\mathrm{n}*} S$ induced by $\theta$. -/
@[expose] def thetaHom (C : MoritaPairing S T P Q) : MoritaSemigroup C.leftPairing →ₙ* S :=
  C.symm.phiHom

@[simp, grind =] theorem thetaHom_apply (C : MoritaPairing S T P Q)
    (x : MoritaSemigroup C.leftPairing) : C.thetaHom x = C.theta x.toTensor := by rfl

/-- Evaluation of `thetaHom` on an elementary tensor $p \otimes q$. -/
theorem thetaHom_tmul (C : MoritaPairing S T P Q) (p : P) (q : Q) :
    C.thetaHom (MoritaSemigroup.tmul p q) = C.theta (p ⊗ₛ q) := by rfl

/-- Surjectivity of `thetaHom` is equivalent to surjectivity of $\theta$. -/
theorem surjective_thetaHom_iff (C : MoritaPairing S T P Q) :
    Function.Surjective C.thetaHom ↔ Function.Surjective C.theta :=
  C.symm.surjective_phiHom_iff

/-- **Laan–Márki Proposition 1 (left)**: if $(S, T, P, Q, \theta, \phi)$ is a unitary surjective
Morita context, then $S$ is factorizable ($S^2 = S$). -/
theorem isFactorizable_left (C : MoritaPairing S T P Q) (hu : C.IsUnitary) (hs : C.IsSurjective) :
    IsFactorizable S := by
  rw [isFactorizable_iff]
  intro s
  obtain ⟨x, hx⟩ := hs.1 s
  obtain ⟨p, q, rfl⟩ := ActTensor.exists_tmul x
  obtain ⟨s₁, p', hp'⟩ := isLeftUnitary_iff.mp hu.isBiunitary_left.1 p
  refine ⟨s₁, C.theta (p' ⊗ₛ q), ?_⟩
  rw [← hx, ← hp', ← ActTensor.smul_tmul, C.theta_smul]

/-- **Laan–Márki Proposition 1 (right)**: if $(S, T, P, Q, \theta, \phi)$ is a unitary surjective
Morita context, then $T$ is factorizable ($T^2 = T$). -/
theorem isFactorizable_right (C : MoritaPairing S T P Q) (hu : C.IsUnitary)
    (hs : C.IsSurjective) : IsFactorizable T :=
  C.symm.isFactorizable_left ((isUnitary_symm_iff C).mpr hu) ((isSurjective_symm_iff C).mpr hs)

end MoritaPairing
end MoritaPairingDef

/-! ### 4. Strong Morita Equivalence, Universe Shrinking, and Equivalence Relation -/

section StronglyMoritaEquivDef

/-- Semigroups $S : \mathrm{Type}\;u$ and $T : \mathrm{Type}\;v$ are *strongly Morita equivalent*
if there exist biacts $P, Q : \mathrm{Type}\;(\max u\;v)$ and a unitary surjective Morita context
$(S, T, P, Q, \theta, \phi)$. -/
@[expose] def StronglyMoritaEquiv (S : Type u) (T : Type v) [Semigroup S] [Semigroup T] : Prop :=
  ∃ (P Q : Type (max u v)) (_ : SemigroupAction S P) (_ : SemigroupAction Tᵐᵒᵖ P)
    (_ : SMulCommClass S Tᵐᵒᵖ P) (_ : SemigroupAction T Q) (_ : SemigroupAction Sᵐᵒᵖ Q)
    (_ : SMulCommClass T Sᵐᵒᵖ Q) (C : MoritaPairing S T P Q),
    C.IsUnitary ∧ C.IsSurjective

/-- Definitional unfolding of `PaperLib.Semigroup.StronglyMoritaEquiv`. -/
theorem stronglyMoritaEquiv_def (S : Type u) (T : Type v) [Semigroup S] [Semigroup T] :
    StronglyMoritaEquiv S T =
      (∃ (P Q : Type (max u v)) (_ : SemigroupAction S P) (_ : SemigroupAction Tᵐᵒᵖ P)
        (_ : SMulCommClass S Tᵐᵒᵖ P) (_ : SemigroupAction T Q) (_ : SemigroupAction Sᵐᵒᵖ Q)
        (_ : SMulCommClass T Sᵐᵒᵖ Q) (C : MoritaPairing S T P Q),
        C.IsUnitary ∧ C.IsSurjective) := by rfl

namespace StronglyMoritaEquiv

private lemma triple_factor {S : Type*} [Semigroup S] (hS : IsFactorizable S) (s : S) :
    ∃ s₁ s₂ s₃ : S, s = s₁ * s₂ * s₃ := by
  obtain ⟨a, b, rfl⟩ := isFactorizable_iff.mp hS s
  obtain ⟨a₁, a₂, rfl⟩ := isFactorizable_iff.mp hS a
  exact ⟨a₁, a₂, b, rfl⟩

/-- Transport a unitary surjective Morita context across arbitrary bijections `eP : P ≃ P'` and
`eQ : Q ≃ Q'`. -/
private lemma exists_context_of_equiv {S : Type u} {T : Type v} {P : Type w₁} {Q : Type w₂}
    {P' : Type u'} {Q' : Type v'} [Semigroup S] [Semigroup T] [SemigroupAction S P]
    [SemigroupAction Tᵐᵒᵖ P] [SMulCommClass S Tᵐᵒᵖ P] [SemigroupAction T Q]
    [SemigroupAction Sᵐᵒᵖ Q] [SMulCommClass T Sᵐᵒᵖ Q] (C : MoritaPairing S T P Q)
    (hu : C.IsUnitary) (hs : C.IsSurjective) (eP : P ≃ P') (eQ : Q ≃ Q') :
    ∃ (_ : SemigroupAction S P') (_ : SemigroupAction Tᵐᵒᵖ P') (_ : SMulCommClass S Tᵐᵒᵖ P')
      (_ : SemigroupAction T Q') (_ : SemigroupAction Sᵐᵒᵖ Q') (_ : SMulCommClass T Sᵐᵒᵖ Q')
      (C' : MoritaPairing S T P' Q'), C'.IsUnitary ∧ C'.IsSurjective := by
  let _instSP' : SemigroupAction S P' :=
    { smul := fun s p' ↦ eP (s • eP.symm p')
      mul_smul := fun s₁ s₂ p' ↦ by
        change eP ((s₁ * s₂) • eP.symm p') = eP (s₁ • eP.symm (eP (s₂ • eP.symm p')))
        simp only [_root_.Equiv.symm_apply_apply, mul_smul] }
  let _instTP' : SemigroupAction Tᵐᵒᵖ P' :=
    { smul := fun t p' ↦ eP (t • eP.symm p')
      mul_smul := fun t₁ t₂ p' ↦ by
        change eP ((t₁ * t₂) • eP.symm p') = eP (t₁ • eP.symm (eP (t₂ • eP.symm p')))
        simp only [_root_.Equiv.symm_apply_apply, mul_smul] }
  let _instCommP' : SMulCommClass S Tᵐᵒᵖ P' :=
    { smul_comm := fun s t p' ↦ by
        change eP (s • eP.symm (eP (t • eP.symm p'))) = eP (t • eP.symm (eP (s • eP.symm p')))
        simp only [_root_.Equiv.symm_apply_apply, smul_comm] }
  let _instTQ' : SemigroupAction T Q' :=
    { smul := fun t q' ↦ eQ (t • eQ.symm q')
      mul_smul := fun t₁ t₂ q' ↦ by
        change eQ ((t₁ * t₂) • eQ.symm q') = eQ (t₁ • eQ.symm (eQ (t₂ • eQ.symm q')))
        simp only [_root_.Equiv.symm_apply_apply, mul_smul] }
  let _instSQ' : SemigroupAction Sᵐᵒᵖ Q' :=
    { smul := fun s q' ↦ eQ (s • eQ.symm q')
      mul_smul := fun s₁ s₂ q' ↦ by
        change eQ ((s₁ * s₂) • eQ.symm q') = eQ (s₁ • eQ.symm (eQ (s₂ • eQ.symm q')))
        simp only [_root_.Equiv.symm_apply_apply, mul_smul] }
  let _instCommQ' : SMulCommClass T Sᵐᵒᵖ Q' :=
    { smul_comm := fun t s q' ↦ by
        change eQ (t • eQ.symm (eQ (s • eQ.symm q'))) = eQ (s • eQ.symm (eQ (t • eQ.symm q')))
        simp only [_root_.Equiv.symm_apply_apply, smul_comm] }
  have hPL : ∀ (s : S) (p : P), eP (s • p) = s • eP p := fun s p ↦ by
    change eP (s • p) = eP (s • eP.symm (eP p)); simp
  have hPR : ∀ (p : P) (t : T), eP (p <• t) = eP p <• t := fun p t ↦ by
    change eP (p <• t) = eP (eP.symm (eP p) <• t); simp
  have hQL : ∀ (t : T) (q : Q), eQ (t • q) = t • eQ q := fun t q ↦ by
    change eQ (t • q) = eQ (t • eQ.symm (eQ q)); simp
  have hQR : ∀ (q : Q) (s : S), eQ (q <• s) = eQ q <• s := fun q s ↦ by
    change eQ (q <• s) = eQ (eQ.symm (eQ q) <• s); simp
  let ePQ : ActTensor T P Q ≃ ActTensor T P' Q' := ActTensor.equiv eP hPR eQ hQL
  let eQP : ActTensor S Q P ≃ ActTensor S Q' P' := ActTensor.equiv eQ hQR eP hPL
  let C' : MoritaPairing S T P' Q' :=
    { theta := fun x ↦ C.theta (ePQ.symm x)
      phi := fun y ↦ C.phi (eQP.symm y)
      theta_smul := fun s x ↦ by
        induction x with
        | h p' q' =>
          have h1 : ePQ.symm (s • (p' ⊗ₛ q')) = s • ePQ.symm (p' ⊗ₛ q') := by
            change eP.symm (eP (s • eP.symm p')) ⊗ₛ eQ.symm q' =
              (s • eP.symm p') ⊗ₛ eQ.symm q'
            simp
          rw [h1, C.theta_smul]
      theta_op_smul := fun x s ↦ by
        induction x with
        | h p' q' =>
          have h1 : ePQ.symm ((p' ⊗ₛ q') <• s) = ePQ.symm (p' ⊗ₛ q') <• s := by
            change eP.symm p' ⊗ₛ eQ.symm (eQ (eQ.symm q' <• s)) =
              eP.symm p' ⊗ₛ (eQ.symm q' <• s)
            simp
          rw [h1, C.theta_op_smul]
      phi_smul := fun t y ↦ by
        induction y with
        | h q' p' =>
          have h1 : eQP.symm (t • (q' ⊗ₛ p')) = t • eQP.symm (q' ⊗ₛ p') := by
            change eQ.symm (eQ (t • eQ.symm q')) ⊗ₛ eP.symm p' =
              (t • eQ.symm q') ⊗ₛ eP.symm p'
            simp
          rw [h1, C.phi_smul]
      phi_op_smul := fun y t ↦ by
        induction y with
        | h q' p' =>
          have h1 : eQP.symm ((q' ⊗ₛ p') <• t) = eQP.symm (q' ⊗ₛ p') <• t := by
            change eQ.symm q' ⊗ₛ eP.symm (eP (eP.symm p' <• t)) =
              eQ.symm q' ⊗ₛ (eP.symm p' <• t)
            simp
          rw [h1, C.phi_op_smul]
      theta_smul_eq_smul_phi := fun p₁' q' p₂' ↦ by
        change eP (C.theta (eP.symm p₁' ⊗ₛ eQ.symm q') • eP.symm p₂') =
          eP (eP.symm p₁' <• C.phi (eQ.symm q' ⊗ₛ eP.symm p₂'))
        rw [C.theta_smul_eq_smul_phi]
      op_smul_theta_eq_phi_smul := fun q₁' p' q₂' ↦ by
        change eQ (eQ.symm q₁' <• C.theta (eP.symm p' ⊗ₛ eQ.symm q₂')) =
          eQ (C.phi (eQ.symm q₁' ⊗ₛ eP.symm p') • eQ.symm q₂')
        rw [C.op_smul_theta_eq_phi_smul] }
  refine ⟨_instSP', _instTP', _instCommP', _instTQ', _instSQ', _instCommQ', C', ?_, ?_⟩
  · exact ⟨(Equiv.isBiunitary_iff eP hPL hPR).mp hu.isBiunitary_left,
      (Equiv.isBiunitary_iff eQ hQL hQR).mp hu.isBiunitary_right⟩
  · exact ⟨hs.1.comp ePQ.symm.surjective, hs.2.comp eQP.symm.surjective⟩

/-- **Universe-shrinking theorem**: any unitary surjective Morita context $(S, T, P, Q, \theta,
\phi)$ with $P : \mathrm{Type}\;w_1$ and $Q : \mathrm{Type}\;w_2$ in arbitrary universes witnesses
`StronglyMoritaEquiv S T` (with biacts in $\mathrm{Type}\;(\max u\;v)$). -/
theorem of_context {S : Type u} {T : Type v} {P : Type w₁} {Q : Type w₂}
    [Semigroup S] [Semigroup T] [SemigroupAction S P] [SemigroupAction Tᵐᵒᵖ P]
    [SMulCommClass S Tᵐᵒᵖ P] [SemigroupAction T Q] [SemigroupAction Sᵐᵒᵖ Q]
    [SMulCommClass T Sᵐᵒᵖ Q] (C : MoritaPairing S T P Q)
    (hu : C.IsUnitary) (hs : C.IsSurjective) : StronglyMoritaEquiv S T := by
  classical
  have hS : IsFactorizable S := C.isFactorizable_left hu hs
  have hT : IsFactorizable T := C.isFactorizable_right hu hs
  -- Step 1: Choose generating elements of P and Q indexed by S ⊕ T.
  have hθ : ∀ s : S, ∃ p : P, ∃ q : Q, C.theta (p ⊗ₛ q) = s :=
    (C.isSurjective_rightPairing_iff).mpr hs.1
  have hφ : ∀ t : T, ∃ q : Q, ∃ p : P, C.phi (q ⊗ₛ p) = t :=
    (C.isSurjective_leftPairing_iff).mpr hs.2
  let pS (s : S) : P := (hθ s).choose
  let qS (s : S) : Q := (hθ s).choose_spec.choose
  have hθS (s : S) : C.theta (pS s ⊗ₛ qS s) = s := (hθ s).choose_spec.choose_spec
  let qT (t : T) : Q := (hφ t).choose
  let pT (t : T) : P := (hφ t).choose_spec.choose
  have hφT (t : T) : C.phi (qT t ⊗ₛ pT t) = t := (hφ t).choose_spec.choose_spec
  -- Decompose pS s = pS' s <• tS s and qT t = qT' t <• sT t via right unitarity.
  let pS' (s : S) : P := (isRightUnitary_iff.mp hu.isBiunitary_left.2 (pS s)).choose
  let tS (s : S) : T := (isRightUnitary_iff.mp hu.isBiunitary_left.2 (pS s)).choose_spec.choose
  have hpS' (s : S) : pS' s <• tS s = pS s :=
    (isRightUnitary_iff.mp hu.isBiunitary_left.2 (pS s)).choose_spec.choose_spec
  let qT' (t : T) : Q := (isRightUnitary_iff.mp hu.isBiunitary_right.2 (qT t)).choose
  let sT (t : T) : S := (isRightUnitary_iff.mp hu.isBiunitary_right.2 (qT t)).choose_spec.choose
  have hqT' (t : T) : qT' t <• sT t = qT t :=
    (isRightUnitary_iff.mp hu.isBiunitary_right.2 (qT t)).choose_spec.choose_spec
  -- Generators indexed by S ⊕ T.
  let gP : S ⊕ T → P := Sum.elim pS' pT
  let gQ : S ⊕ T → Q := Sum.elim qS qT'
  -- Step 2: Subbiacts P₀ = S • gP(S ⊕ T) <• T and Q₀ = T • gQ(S ⊕ T) <• S.
  let P₀ : Type w₁ := {p : P // ∃ (s : S) (i : S ⊕ T) (t : T), (s • gP i) <• t = p}
  let Q₀ : Type w₂ := {q : Q // ∃ (t : T) (i : S ⊕ T) (s : S), (t • gQ i) <• s = q}
  have hP₀_smul : ∀ (s : S) (p : P₀),
      ∃ (s' : S) (i : S ⊕ T) (t : T), (s' • gP i) <• t = s • p.1 := by
    intro s ⟨_, ⟨s₁, i, t, rfl⟩⟩
    exact ⟨s * s₁, i, t, by
      change ((s * s₁) • gP i) <• t = s • ((s₁ • gP i) <• t)
      rw [mul_smul, smul_comm s (MulOpposite.op t) (s₁ • gP i)]⟩
  have hP₀_op : ∀ (p : P₀) (t : T),
      ∃ (s : S) (i : S ⊕ T) (t' : T), (s • gP i) <• t' = p.1 <• t := by
    intro ⟨_, ⟨s, i, t₁, rfl⟩⟩ t
    exact ⟨s, i, t₁ * t, by
      change MulOpposite.op (t₁ * t) • (s • gP i) = MulOpposite.op t • (MulOpposite.op t₁ • _)
      rw [MulOpposite.op_mul, mul_smul]⟩
  have hQ₀_smul : ∀ (t : T) (q : Q₀),
      ∃ (t' : T) (i : S ⊕ T) (s : S), (t' • gQ i) <• s = t • q.1 := by
    intro t ⟨_, ⟨t₁, i, s, rfl⟩⟩
    exact ⟨t * t₁, i, s, by
      change ((t * t₁) • gQ i) <• s = t • ((t₁ • gQ i) <• s)
      rw [mul_smul, smul_comm t (MulOpposite.op s) (t₁ • gQ i)]⟩
  have hQ₀_op : ∀ (q : Q₀) (s : S),
      ∃ (t : T) (i : S ⊕ T) (s' : S), (t • gQ i) <• s' = q.1 <• s := by
    intro ⟨_, ⟨t, i, s₁, rfl⟩⟩ s
    exact ⟨t, i, s₁ * s, by
      change MulOpposite.op (s₁ * s) • (t • gQ i) = MulOpposite.op s • (MulOpposite.op s₁ • _)
      rw [MulOpposite.op_mul, mul_smul]⟩
  let _instSP₀ : SemigroupAction S P₀ :=
    { smul := fun s p ↦ ⟨s • p.1, hP₀_smul s p⟩
      mul_smul := fun s₁ s₂ p ↦ Subtype.ext (mul_smul s₁ s₂ p.1) }
  let _instTP₀ : SemigroupAction Tᵐᵒᵖ P₀ :=
    { smul := fun t p ↦ ⟨t • p.1, hP₀_op p t.unop⟩
      mul_smul := fun t₁ t₂ p ↦ Subtype.ext (mul_smul t₁ t₂ p.1) }
  let _instCommP₀ : SMulCommClass S Tᵐᵒᵖ P₀ :=
    { smul_comm := fun s t p ↦ Subtype.ext (smul_comm s t p.1) }
  let _instTQ₀ : SemigroupAction T Q₀ :=
    { smul := fun t q ↦ ⟨t • q.1, hQ₀_smul t q⟩
      mul_smul := fun t₁ t₂ q ↦ Subtype.ext (mul_smul t₁ t₂ q.1) }
  let _instSQ₀ : SemigroupAction Sᵐᵒᵖ Q₀ :=
    { smul := fun s q ↦ ⟨s • q.1, hQ₀_op q s.unop⟩
      mul_smul := fun s₁ s₂ q ↦ Subtype.ext (mul_smul s₁ s₂ q.1) }
  let _instCommQ₀ : SMulCommClass T Sᵐᵒᵖ Q₀ :=
    { smul_comm := fun t s q ↦ Subtype.ext (smul_comm t s q.1) }
  -- Step 3: Biunitarity of P₀ and Q₀ (via factorizability of S and T).
  have hP₀_uni : IsBiunitary S T P₀ := by
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · intro ⟨p, s, i, t, hp⟩
      obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
      refine ⟨s₁, ⟨(s₂ • gP i) <• t, s₂, i, t, rfl⟩, Subtype.ext ?_⟩
      change s₁ • ((s₂ • gP i) <• t) = p
      rw [← hp, smul_comm s₁ (MulOpposite.op t) (s₂ • gP i), mul_smul]
    · intro ⟨p, s, i, t, hp⟩
      obtain ⟨t₁, t₂, rfl⟩ := isFactorizable_iff.mp hT t
      refine ⟨⟨(s • gP i) <• t₁, s, i, t₁, rfl⟩, t₂, Subtype.ext ?_⟩
      change ((s • gP i) <• t₁) <• t₂ = p
      rw [← hp, MulOpposite.op_mul, mul_smul]
  have hQ₀_uni : IsBiunitary T S Q₀ := by
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · intro ⟨q, t, i, s, hq⟩
      obtain ⟨t₁, t₂, rfl⟩ := isFactorizable_iff.mp hT t
      refine ⟨t₁, ⟨(t₂ • gQ i) <• s, t₂, i, s, rfl⟩, Subtype.ext ?_⟩
      change t₁ • ((t₂ • gQ i) <• s) = q
      rw [← hq, smul_comm t₁ (MulOpposite.op s) (t₂ • gQ i), mul_smul]
    · intro ⟨q, t, i, s, hq⟩
      obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
      refine ⟨⟨(t • gQ i) <• s₁, t, i, s₁, rfl⟩, s₂, Subtype.ext ?_⟩
      change ((t • gQ i) <• s₁) <• s₂ = q
      rw [← hq, MulOpposite.op_mul, mul_smul]
  -- Step 4: Restricted Morita context C₀ on (P₀, Q₀).
  let inclP_T : P₀ →[Tᵐᵒᵖ] P := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  let inclQ_T : Q₀ →[T] Q := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  let inclQ_S : Q₀ →[Sᵐᵒᵖ] Q := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  let inclP_S : P₀ →[S] P := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  let C₀ : MoritaPairing S T P₀ Q₀ :=
    { theta := fun x ↦ C.theta (ActTensor.map inclP_T inclQ_T x)
      phi := fun y ↦ C.phi (ActTensor.map inclQ_S inclP_S y)
      theta_smul := fun s x ↦ by
        rw [ActTensor.map_smul inclP_T (fun _ _ ↦ rfl), C.theta_smul]
      theta_op_smul := fun x s ↦ by
        rw [ActTensor.map_op_smul inclP_T inclQ_T (fun _ _ ↦ rfl), C.theta_op_smul]
      phi_smul := fun t y ↦ by
        rw [ActTensor.map_smul inclQ_S (fun _ _ ↦ rfl), C.phi_smul]
      phi_op_smul := fun y t ↦ by
        rw [ActTensor.map_op_smul inclQ_S inclP_S (fun _ _ ↦ rfl), C.phi_op_smul]
      theta_smul_eq_smul_phi := fun p₁ q p₂ ↦ Subtype.ext (C.theta_smul_eq_smul_phi p₁.1 q.1 p₂.1)
      op_smul_theta_eq_phi_smul := fun q₁ p q₂ ↦
        Subtype.ext (C.op_smul_theta_eq_phi_smul q₁.1 p.1 q₂.1) }
  -- Step 5: Surjectivity of C₀.theta and C₀.phi.
  have hθ₀_surj : Function.Surjective C₀.theta := by
    intro s
    obtain ⟨s₁, s₂, s₃, rfl⟩ := triple_factor hS s
    obtain ⟨t₁, t₂, ht⟩ := isFactorizable_iff.mp hT (tS s₂)
    let p₀ : P₀ := ⟨(s₁ • gP (Sum.inl s₂)) <• t₁, s₁, Sum.inl s₂, t₁, rfl⟩
    let q₀ : Q₀ := ⟨(t₂ • gQ (Sum.inl s₂)) <• s₃, t₂, Sum.inl s₂, s₃, rfl⟩
    refine ⟨p₀ ⊗ₛ q₀, ?_⟩
    change C.theta (((s₁ • pS' s₂) <• t₁) ⊗ₛ ((t₂ • qS s₂) <• s₃)) = s₁ * s₂ * s₃
    rw [show ((s₁ • pS' s₂) <• t₁) ⊗ₛ ((t₂ • qS s₂) <• s₃) =
        (((s₁ • pS' s₂) <• t₁) ⊗ₛ (t₂ • qS s₂)) <• s₃ from rfl,
      C.theta_op_smul, ← ActTensor.tmul_smul,
      show (((s₁ • pS' s₂) <• t₁) <• t₂) = (s₁ • pS' s₂) <• (t₁ * t₂) by
        rw [MulOpposite.op_mul, mul_smul],
      ← ht, ← smul_comm s₁ (MulOpposite.op (tS s₂)) (pS' s₂), hpS' s₂,
      ← ActTensor.smul_tmul, C.theta_smul, hθS s₂]
  have hφ₀_surj : Function.Surjective C₀.phi := by
    intro t
    obtain ⟨t₁, t₂, t₃, rfl⟩ := triple_factor hT t
    obtain ⟨s₁, s₂, hs'⟩ := isFactorizable_iff.mp hS (sT t₂)
    let q₀ : Q₀ := ⟨(t₁ • gQ (Sum.inr t₂)) <• s₁, t₁, Sum.inr t₂, s₁, rfl⟩
    let p₀ : P₀ := ⟨(s₂ • gP (Sum.inr t₂)) <• t₃, s₂, Sum.inr t₂, t₃, rfl⟩
    refine ⟨q₀ ⊗ₛ p₀, ?_⟩
    change C.phi (((t₁ • qT' t₂) <• s₁) ⊗ₛ ((s₂ • pT t₂) <• t₃)) = t₁ * t₂ * t₃
    rw [show ((t₁ • qT' t₂) <• s₁) ⊗ₛ ((s₂ • pT t₂) <• t₃) =
        (((t₁ • qT' t₂) <• s₁) ⊗ₛ (s₂ • pT t₂)) <• t₃ from rfl,
      C.phi_op_smul, ← ActTensor.tmul_smul,
      show (((t₁ • qT' t₂) <• s₁) <• s₂) = (t₁ • qT' t₂) <• (s₁ * s₂) by
        rw [MulOpposite.op_mul, mul_smul],
      ← hs', ← smul_comm t₁ (MulOpposite.op (sT t₂)) (qT' t₂), hqT' t₂,
      ← ActTensor.smul_tmul, C.phi_smul, hφT t₂]
  -- Step 6: Smallness of P₀ and Q₀ in max u v, then shrink via equivShrink.
  have hP₀_small : Small.{max u v} P₀ := by
    let fP : S × (S ⊕ T) × T → P₀ := fun x ↦
      ⟨(x.1 • gP x.2.1) <• x.2.2, x.1, x.2.1, x.2.2, rfl⟩
    have hfP : Function.Surjective fP := fun ⟨p, s, i, t, hp⟩ ↦ ⟨(s, i, t), Subtype.ext hp⟩
    exact small_of_surjective hfP
  have hQ₀_small : Small.{max u v} Q₀ := by
    let fQ : T × (S ⊕ T) × S → Q₀ := fun x ↦
      ⟨(x.1 • gQ x.2.1) <• x.2.2, x.1, x.2.1, x.2.2, rfl⟩
    have hfQ : Function.Surjective fQ := fun ⟨q, t, i, s, hq⟩ ↦ ⟨(t, i, s), Subtype.ext hq⟩
    exact small_of_surjective hfQ
  obtain ⟨i1, i2, i3, i4, i5, i6, C', hu', hs'⟩ :=
    exists_context_of_equiv C₀ ⟨hP₀_uni, hQ₀_uni⟩ ⟨hθ₀_surj, hφ₀_surj⟩
      (equivShrink.{max u v} P₀) (equivShrink.{max u v} Q₀)
  exact ⟨Shrink.{max u v} P₀, Shrink.{max u v} Q₀, i1, i2, i3, i4, i5, i6, C', hu', hs'⟩

/-- If $S$ and $T$ are strongly Morita equivalent, then $S$ is factorizable. -/
theorem isFactorizable_left {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (h : StronglyMoritaEquiv S T) : IsFactorizable S := by
  rcases h with ⟨_, _, _, _, _, _, _, _, C, hu, hs⟩
  exact C.isFactorizable_left hu hs

/-- If $S$ and $T$ are strongly Morita equivalent, then $T$ is factorizable. -/
theorem isFactorizable_right {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (h : StronglyMoritaEquiv S T) : IsFactorizable T := by
  rcases h with ⟨_, _, _, _, _, _, _, _, C, hu, hs⟩
  exact C.isFactorizable_right hu hs

/-- Every factorizable semigroup is strongly Morita equivalent to itself. -/
theorem refl_of_isFactorizable {S : Type u} [Semigroup S] (hS : IsFactorizable S) :
    StronglyMoritaEquiv S S := by
  have hcomm : SMulCommClass S Sᵐᵒᵖ S :=
    { smul_comm := fun s₁ s₂ x ↦ (mul_assoc s₁ x s₂.unop).symm }
  let C : MoritaPairing S S S S :=
    { theta := ActTensor.mulMap S
      phi := ActTensor.mulMap S
      theta_smul := ActTensor.mulMap_smul
      theta_op_smul := ActTensor.mulMap_op_smul
      phi_smul := ActTensor.mulMap_smul
      phi_op_smul := ActTensor.mulMap_op_smul
      theta_smul_eq_smul_phi := fun p q p' ↦ mul_assoc p q p'
      op_smul_theta_eq_phi_smul := fun q' p q ↦ (mul_assoc q' p q).symm }
  have hsurj : Function.Surjective (ActTensor.mulMap S) := fun s ↦ by
    obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
    exact ⟨s₁ ⊗ₛ s₂, rfl⟩
  exact of_context C ⟨hS.isBiunitary_self, hS.isBiunitary_self⟩ ⟨hsurj, hsurj⟩

/-- Strong Morita equivalence is symmetric. -/
theorem symm {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (h : StronglyMoritaEquiv S T) : StronglyMoritaEquiv T S := by
  rcases h with ⟨P, Q, _, _, _, _, _, _, C, hu, hs⟩
  exact of_context C.symm ((C.isUnitary_symm_iff).mpr hu) ((C.isSurjective_symm_iff).mpr hs)

/-- Strong Morita equivalence is transitive. -/
theorem trans {S : Type u} {T : Type v} {R : Type w} [Semigroup S] [Semigroup T] [Semigroup R]
    (h₁ : StronglyMoritaEquiv S T) (h₂ : StronglyMoritaEquiv T R) : StronglyMoritaEquiv S R := by
  rcases h₁ with ⟨P₁, Q₁, _, _, _, _, _, _, C₁, hu₁, hs₁⟩
  rcases h₂ with ⟨P₂, Q₂, _, _, _, _, _, _, C₂, hu₂, hs₂⟩
  -- Composite biacts P = P₁ ⊗_T P₂ and Q = Q₂ ⊗_T Q₁.
  let P := ActTensor T P₁ P₂
  let Q := ActTensor T Q₂ Q₁
  -- Build theta : (P₁ ⊗_T P₂) ⊗_R (Q₂ ⊗_T Q₁) → S via
  -- C₁.theta (p₁ ⊗_T (C₂.theta (p₂ ⊗_R q₂) • q₁)).
  let thetaAux : P₁ → P₂ → Q₂ → Q₁ → S :=
    fun p₁ p₂ q₂ q₁ ↦ C₁.theta (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁))
  have hthetaAux_balP : ∀ (p₁ : P₁) (t : T) (p₂ : P₂) (q₂ : Q₂) (q₁ : Q₁),
      thetaAux (p₁ <• t) p₂ q₂ q₁ = thetaAux p₁ (t • p₂) q₂ q₁ := fun p₁ t p₂ q₂ q₁ ↦ by
    dsimp only [thetaAux]
    rw [ActTensor.tmul_smul, ← ActTensor.smul_tmul t p₂ q₂, C₂.theta_smul, mul_smul]
  have hthetaAux_balQ : ∀ (p₁ : P₁) (p₂ : P₂) (q₂ : Q₂) (t : T) (q₁ : Q₁),
      thetaAux p₁ p₂ (q₂ <• t) q₁ = thetaAux p₁ p₂ q₂ (t • q₁) := fun p₁ p₂ q₂ t q₁ ↦ by
    dsimp only [thetaAux]
    rw [← ActTensor.tmul_op_smul p₂ q₂ t, C₂.theta_op_smul, mul_smul]
  let thetaMid : P → Q → S := ActTensor.lift₂ thetaAux hthetaAux_balP hthetaAux_balQ
  have hthetaMid_balR : ∀ (x : P) (r : R) (y : Q), thetaMid (x <• r) y = thetaMid x (r • y) :=
    fun x r y ↦ ActTensor.inductionOn x fun p₁ p₂ ↦ ActTensor.inductionOn y fun q₂ q₁ ↦ by
      change C₁.theta (p₁ ⊗ₛ (C₂.theta ((p₂ <• r) ⊗ₛ q₂) • q₁)) =
        C₁.theta (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ (r • q₂)) • q₁))
      rw [ActTensor.tmul_smul]
  let theta : ActTensor R P Q → S := ActTensor.lift thetaMid hthetaMid_balR
  -- Build phi : (Q₂ ⊗_T Q₁) ⊗_S (P₁ ⊗_T P₂) → R via C₂.phi (q₂ ⊗_T (C₁.phi (q₁ ⊗_S p₁) • p₂)).
  let phiAux : Q₂ → Q₁ → P₁ → P₂ → R :=
    fun q₂ q₁ p₁ p₂ ↦ C₂.phi (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁) • p₂))
  have hphiAux_balQ : ∀ (q₂ : Q₂) (t : T) (q₁ : Q₁) (p₁ : P₁) (p₂ : P₂),
      phiAux (q₂ <• t) q₁ p₁ p₂ = phiAux q₂ (t • q₁) p₁ p₂ := fun q₂ t q₁ p₁ p₂ ↦ by
    dsimp only [phiAux]
    rw [ActTensor.tmul_smul, ← ActTensor.smul_tmul t q₁ p₁, C₁.phi_smul, mul_smul]
  have hphiAux_balP : ∀ (q₂ : Q₂) (q₁ : Q₁) (p₁ : P₁) (t : T) (p₂ : P₂),
      phiAux q₂ q₁ (p₁ <• t) p₂ = phiAux q₂ q₁ p₁ (t • p₂) := fun q₂ q₁ p₁ t p₂ ↦ by
    dsimp only [phiAux]
    rw [← ActTensor.tmul_op_smul q₁ p₁ t, C₁.phi_op_smul, mul_smul]
  let phiMid : Q → P → R := ActTensor.lift₂ phiAux hphiAux_balQ hphiAux_balP
  have hphiMid_balS : ∀ (y : Q) (s : S) (x : P), phiMid (y <• s) x = phiMid y (s • x) :=
    fun y s x ↦ ActTensor.inductionOn y fun q₂ q₁ ↦ ActTensor.inductionOn x fun p₁ p₂ ↦ by
      change C₂.phi (q₂ ⊗ₛ (C₁.phi ((q₁ <• s) ⊗ₛ p₁) • p₂)) =
        C₂.phi (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ (s • p₁)) • p₂))
      rw [ActTensor.tmul_smul]
  let phi : ActTensor S Q P → R := ActTensor.lift phiMid hphiMid_balS
  let C : MoritaPairing S R P Q :=
    { theta := theta
      phi := phi
      theta_smul := fun s z ↦ ActTensor.inductionOn z fun x y ↦
        ActTensor.inductionOn x fun p₁ p₂ ↦ ActTensor.inductionOn y fun q₂ q₁ ↦ by
          change C₁.theta ((s • p₁) ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁)) =
            s * C₁.theta (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁))
          exact C₁.theta_smul s (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁))
      theta_op_smul := fun z s ↦ ActTensor.inductionOn z fun x y ↦
        ActTensor.inductionOn x fun p₁ p₂ ↦ ActTensor.inductionOn y fun q₂ q₁ ↦ by
          change C₁.theta (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • (q₁ <• s))) =
            C₁.theta (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁)) * s
          rw [smul_comm (C₂.theta (p₂ ⊗ₛ q₂)) (MulOpposite.op s) q₁]
          exact C₁.theta_op_smul (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁)) s
      phi_smul := fun r z ↦ ActTensor.inductionOn z fun y x ↦
        ActTensor.inductionOn y fun q₂ q₁ ↦ ActTensor.inductionOn x fun p₁ p₂ ↦ by
          change C₂.phi ((r • q₂) ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁) • p₂)) =
            r * C₂.phi (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁) • p₂))
          exact C₂.phi_smul r (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁) • p₂))
      phi_op_smul := fun z r ↦ ActTensor.inductionOn z fun y x ↦
        ActTensor.inductionOn y fun q₂ q₁ ↦ ActTensor.inductionOn x fun p₁ p₂ ↦ by
          change C₂.phi (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁) • (p₂ <• r))) =
            C₂.phi (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁) • p₂)) * r
          rw [smul_comm (C₁.phi (q₁ ⊗ₛ p₁)) (MulOpposite.op r) p₂]
          exact C₂.phi_op_smul (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁) • p₂)) r
      theta_smul_eq_smul_phi := fun x y x' ↦
        ActTensor.inductionOn x fun p₁ p₂ ↦ ActTensor.inductionOn y fun q₂ q₁ ↦
        ActTensor.inductionOn x' fun p₁' p₂' ↦ by
          change (C₁.theta (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁)) • p₁') ⊗ₛ p₂' =
            p₁ ⊗ₛ (p₂ <• C₂.phi (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁') • p₂')))
          rw [C₁.theta_smul_eq_smul_phi, ActTensor.tmul_smul,
            ← ActTensor.smul_tmul, C₁.phi_smul, mul_smul,
            C₂.theta_smul_eq_smul_phi]
      op_smul_theta_eq_phi_smul := fun y' x y ↦
        ActTensor.inductionOn y' fun q₂' q₁' ↦ ActTensor.inductionOn x fun p₁ p₂ ↦
        ActTensor.inductionOn y fun q₂ q₁ ↦ by
          change q₂' ⊗ₛ (q₁' <• C₁.theta (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁))) =
            (C₂.phi (q₂' ⊗ₛ (C₁.phi (q₁' ⊗ₛ p₁) • p₂)) • q₂) ⊗ₛ q₁
          rw [C₁.op_smul_theta_eq_phi_smul, ← ActTensor.tmul_smul,
            ← ActTensor.tmul_smul (q₂' <• C₁.phi (q₁' ⊗ₛ p₁)) (C₂.theta (p₂ ⊗ₛ q₂)) q₁,
            show ((q₂' <• C₁.phi (q₁' ⊗ₛ p₁)) <• C₂.theta (p₂ ⊗ₛ q₂)) =
              q₂' <• (C₁.phi (q₁' ⊗ₛ p₁) * C₂.theta (p₂ ⊗ₛ q₂)) by
                rw [← mul_smul, ← MulOpposite.op_mul],
            ← C₂.theta_smul, ActTensor.smul_tmul, C₂.op_smul_theta_eq_phi_smul] }
  have huP : IsBiunitary S R P :=
    ActTensor.isBiunitary hu₁.isBiunitary_left.1 hu₂.isBiunitary_left.2
  have huQ : IsBiunitary R S Q :=
    ActTensor.isBiunitary hu₂.isBiunitary_right.1 hu₁.isBiunitary_right.2
  have hθ_surj : Function.Surjective C.theta := by
    intro s
    obtain ⟨p₁, q₁, hpq₁⟩ := (C₁.isSurjective_rightPairing_iff).mpr hs₁.1 s
    obtain ⟨t, q₁', hq₁⟩ := isLeftUnitary_iff.mp hu₁.isBiunitary_right.1 q₁
    obtain ⟨p₂, q₂, hpq₂⟩ := (C₂.isSurjective_rightPairing_iff).mpr hs₂.1 t
    simp only [MoritaPairing.rightPairing_apply] at hpq₁ hpq₂
    refine ⟨(p₁ ⊗ₛ p₂) ⊗ₛ (q₂ ⊗ₛ q₁'), ?_⟩
    change C₁.theta (p₁ ⊗ₛ (C₂.theta (p₂ ⊗ₛ q₂) • q₁')) = s
    rw [hpq₂, hq₁, hpq₁]
  have hφ_surj : Function.Surjective C.phi := by
    intro r
    obtain ⟨q₂, p₂, hqp₂⟩ := (C₂.isSurjective_leftPairing_iff).mpr hs₂.2 r
    obtain ⟨t, p₂', hp₂⟩ := isLeftUnitary_iff.mp hu₂.isBiunitary_left.1 p₂
    obtain ⟨q₁, p₁, hqp₁⟩ := (C₁.isSurjective_leftPairing_iff).mpr hs₁.2 t
    simp only [MoritaPairing.leftPairing_apply] at hqp₁ hqp₂
    refine ⟨(q₂ ⊗ₛ q₁) ⊗ₛ (p₁ ⊗ₛ p₂'), ?_⟩
    change C₂.phi (q₂ ⊗ₛ (C₁.phi (q₁ ⊗ₛ p₁) • p₂')) = r
    rw [hqp₁, hp₂, hqp₂]
  exact of_context C ⟨huP, huQ⟩ ⟨hθ_surj, hφ_surj⟩

end StronglyMoritaEquiv
end StronglyMoritaEquivDef

end Semigroup

namespace MulEquiv

open Semigroup
open scoped ActTensor

/-- Isomorphic factorizable semigroups are strongly Morita equivalent. -/
theorem stronglyMoritaEquiv {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsFactorizable S) : StronglyMoritaEquiv S T := by
  let _instTP : SemigroupAction Tᵐᵒᵖ S :=
    { smul := fun t s ↦ s * e.symm t.unop
      mul_smul := fun t₁ t₂ s ↦ by
        change s * e.symm (t₂.unop * t₁.unop) = (s * e.symm t₂.unop) * e.symm t₁.unop
        rw [map_mul, mul_assoc] }
  let _instCommP : SMulCommClass S Tᵐᵒᵖ S :=
    { smul_comm := fun s₁ t s₂ ↦ (mul_assoc s₁ s₂ (e.symm t.unop)).symm }
  let _instTQ : SemigroupAction T S :=
    { smul := fun t s ↦ e.symm t * s
      mul_smul := fun t₁ t₂ s ↦ by
        change e.symm (t₁ * t₂) * s = e.symm t₁ * (e.symm t₂ * s)
        rw [map_mul, mul_assoc] }
  let _instCommQ : SMulCommClass T Sᵐᵒᵖ S :=
    { smul_comm := fun t s₁ s₂ ↦ (mul_assoc (e.symm t) s₂ s₁.unop).symm }
  let C : MoritaPairing S T S S :=
    { theta := ActTensor.lift (· * ·) (fun p t q ↦ by
        change (p * e.symm t) * q = p * (e.symm t * q)
        exact mul_assoc p (e.symm t) q)
      phi := ActTensor.lift (fun q p ↦ e (q * p)) (fun q s p ↦ by
        change e ((q * s) * p) = e (q * (s * p))
        rw [mul_assoc])
      theta_smul := fun s x ↦ ActTensor.inductionOn x fun p q ↦ mul_assoc s p q
      theta_op_smul := fun x s ↦ ActTensor.inductionOn x fun p q ↦ (mul_assoc p q s).symm
      phi_smul := fun t y ↦ ActTensor.inductionOn y fun q p ↦ by
        change e (e.symm t * q * p) = t * e (q * p)
        rw [mul_assoc, map_mul, e.apply_symm_apply]
      phi_op_smul := fun y t ↦ ActTensor.inductionOn y fun q p ↦ by
        change e (q * (p * e.symm t)) = e (q * p) * t
        rw [← mul_assoc, map_mul, e.apply_symm_apply]
      theta_smul_eq_smul_phi := fun p q p' ↦ by
        change (p * q) * p' = p * e.symm (e (q * p'))
        rw [e.symm_apply_apply, mul_assoc]
      op_smul_theta_eq_phi_smul := fun q' p q ↦ by
        change q' * (p * q) = e.symm (e (q' * p)) * q
        rw [e.symm_apply_apply, mul_assoc] }
  have huP : IsBiunitary S T S := by
    refine ⟨hS.isLeftUnitary_self, ⟨?_⟩⟩
    intro s
    obtain ⟨s₁, s₂, rfl⟩ := Semigroup.isFactorizable_iff.mp hS s
    exact ⟨s₁, e s₂, by change s₁ * e.symm (e s₂) = s₁ * s₂; rw [e.symm_apply_apply]⟩
  have huQ : IsBiunitary T S S := by
    refine ⟨⟨?_⟩, hS.isRightUnitary_self⟩
    intro s
    obtain ⟨s₁, s₂, rfl⟩ := Semigroup.isFactorizable_iff.mp hS s
    exact ⟨e s₁, s₂, by change e.symm (e s₁) * s₂ = s₁ * s₂; rw [e.symm_apply_apply]⟩
  have hθ : Function.Surjective C.theta := fun s ↦ by
    obtain ⟨s₁, s₂, rfl⟩ := Semigroup.isFactorizable_iff.mp hS s
    exact ⟨s₁ ⊗ₛ s₂, rfl⟩
  have hφ : Function.Surjective C.phi := fun t ↦ by
    obtain ⟨s₁, s₂, hs⟩ := Semigroup.isFactorizable_iff.mp hS (e.symm t)
    refine ⟨s₁ ⊗ₛ s₂, ?_⟩
    change e (s₁ * s₂) = t
    rw [← hs, e.apply_symm_apply]
  exact StronglyMoritaEquiv.of_context C ⟨huP, huQ⟩ ⟨hθ, hφ⟩

/-- Strong Morita equivalence is invariant under isomorphism on the left. -/
theorem stronglyMoritaEquiv_iff_left {S : Type u} {S' : Type u'} {T : Type v}
    [Semigroup S] [Semigroup S'] [Semigroup T] (e : S ≃* S') :
    StronglyMoritaEquiv S T ↔ StronglyMoritaEquiv S' T :=
  ⟨fun h ↦ (stronglyMoritaEquiv e.symm
      ((MulEquiv.isFactorizable_iff e).mp h.isFactorizable_left)).trans h,
   fun h ↦ (stronglyMoritaEquiv e
      ((MulEquiv.isFactorizable_iff e).mpr h.isFactorizable_left)).trans h⟩

/-- Strong Morita equivalence is invariant under isomorphism on the right. -/
theorem stronglyMoritaEquiv_iff_right {S : Type u} {T : Type v} {T' : Type v'}
    [Semigroup S] [Semigroup T] [Semigroup T'] (e : T ≃* T') :
    StronglyMoritaEquiv S T ↔ StronglyMoritaEquiv S T' :=
  ⟨fun h ↦ h.trans (stronglyMoritaEquiv e h.isFactorizable_right),
   fun h ↦ h.trans (stronglyMoritaEquiv e.symm h.isFactorizable_right)⟩

end MulEquiv

/-! ### 5. Rees Matrix Semigroups and Concrete Separation Witnesses -/

namespace Semigroup

open scoped ActTensor

namespace ReesMatrix

/-- **Laan–Márki Proposition 2**: for nonempty index sets $U, V$, if the Rees matrix semigroup
$\mathcal{M}(S, U, V, p)$ is factorizable, then $S$ and $\mathcal{M}(S, U, V, p)$ are strongly
Morita equivalent via the biacts $P = S \times V$ and $Q = U \times S$. -/
theorem stronglyMoritaEquiv_of_isFactorizable {S : Type u} {U : Type w₁} {V : Type w₂}
    [Semigroup S] {p : V → U → S} [Nonempty U] [Nonempty V]
    (hM : IsFactorizable (_root_.Semigroup.ReesMatrix S U V p)) :
    StronglyMoritaEquiv S (_root_.Semigroup.ReesMatrix S U V p) := by
  let T := _root_.Semigroup.ReesMatrix S U V p
  let P := S × V
  let Q := U × S
  have hS : IsFactorizable S := isFactorizable_coeff_of_isFactorizable hM
  have hSand : ∀ s : S, ∃ s₁ s₂ : S, ∃ v : V, ∃ u : U, s₁ * p v u * s₂ = s :=
    isFactorizable_reesMatrix_iff.mp hM
  -- Biact instances on P = S × V: s • (a, v) = (s * a, v),
  -- (a, v) <• (u', b, v') = (a * p v u' * b, v').
  let _instSP : SemigroupAction S P :=
    { smul := fun s x ↦ (s * x.1, x.2)
      mul_smul := fun s₁ s₂ x ↦ Prod.ext (mul_assoc s₁ s₂ x.1) rfl }
  let _instTP : SemigroupAction Tᵐᵒᵖ P :=
    { smul := fun t x ↦ (x.1 * p x.2 t.unop.row * t.unop.val, t.unop.col)
      mul_smul := fun t₁ t₂ x ↦ by
        apply Prod.ext
        · change x.1 * p x.2 t₂.unop.row * (t₂.unop.val * p t₂.unop.col t₁.unop.row * t₁.unop.val) =
            (x.1 * p x.2 t₂.unop.row * t₂.unop.val) * p t₂.unop.col t₁.unop.row * t₁.unop.val
          simp only [mul_assoc]
        · rfl }
  let _instCommP : SMulCommClass S Tᵐᵒᵖ P :=
    { smul_comm := fun s t x ↦ by
        apply Prod.ext
        · change s * (x.1 * p x.2 t.unop.row * t.unop.val) =
            (s * x.1) * p x.2 t.unop.row * t.unop.val
          simp only [mul_assoc]
        · rfl }
  -- Biact instances on Q = U × S: (u, a, v) • (u', b) = (u, a * p v u' * b),
  -- (u, a) <• s = (u, a * s).
  let _instTQ : SemigroupAction T Q :=
    { smul := fun t y ↦ (t.row, t.val * p t.col y.1 * y.2)
      mul_smul := fun t₁ t₂ y ↦ by
        apply Prod.ext
        · rfl
        · change (t₁.val * p t₁.col t₂.row * t₂.val) * p t₂.col y.1 * y.2 =
            t₁.val * p t₁.col t₂.row * (t₂.val * p t₂.col y.1 * y.2)
          simp only [mul_assoc] }
  let _instSQ : SemigroupAction Sᵐᵒᵖ Q :=
    { smul := fun s y ↦ (y.1, y.2 * s.unop)
      mul_smul := fun s₁ s₂ y ↦ Prod.ext rfl (mul_assoc y.2 s₂.unop s₁.unop).symm }
  let _instCommQ : SMulCommClass T Sᵐᵒᵖ Q :=
    { smul_comm := fun t s y ↦ by
        apply Prod.ext
        · rfl
        · change t.val * p t.col y.1 * (y.2 * s.unop) = (t.val * p t.col y.1 * y.2) * s.unop
          simp only [mul_assoc] }
  let C : MoritaPairing S T P Q :=
    { theta := ActTensor.lift (fun x y ↦ x.1 * p x.2 y.1 * y.2) fun x t y ↦ by
        change (x.1 * p x.2 t.row * t.val) * p t.col y.1 * y.2 =
          x.1 * p x.2 t.row * (t.val * p t.col y.1 * y.2)
        simp only [mul_assoc]
      phi := ActTensor.lift (fun y x ↦ (⟨y.1, y.2 * x.1, x.2⟩ : T)) fun y s x ↦ by
        apply _root_.Semigroup.ReesMatrix.ext
        · rfl
        · change (y.2 * s) * x.1 = y.2 * (s * x.1); exact mul_assoc y.2 s x.1
        · rfl
      theta_smul := fun s z ↦ ActTensor.inductionOn z fun x y ↦ by
        change (s * x.1) * p x.2 y.1 * y.2 = s * (x.1 * p x.2 y.1 * y.2)
        simp only [mul_assoc]
      theta_op_smul := fun z s ↦ ActTensor.inductionOn z fun x y ↦ by
        change x.1 * p x.2 y.1 * (y.2 * s) = (x.1 * p x.2 y.1 * y.2) * s
        simp only [mul_assoc]
      phi_smul := fun t z ↦ ActTensor.inductionOn z fun y x ↦ by
        apply _root_.Semigroup.ReesMatrix.ext
        · rfl
        · change (t.val * p t.col y.1 * y.2) * x.1 = t.val * p t.col y.1 * (y.2 * x.1)
          simp only [mul_assoc]
        · rfl
      phi_op_smul := fun z t ↦ ActTensor.inductionOn z fun y x ↦ by
        apply _root_.Semigroup.ReesMatrix.ext
        · rfl
        · change y.2 * (x.1 * p x.2 t.row * t.val) = (y.2 * x.1) * p x.2 t.row * t.val
          simp only [mul_assoc]
        · rfl
      theta_smul_eq_smul_phi := fun x y x' ↦ by
        apply Prod.ext
        · change (x.1 * p x.2 y.1 * y.2) * x'.1 = x.1 * p x.2 y.1 * (y.2 * x'.1)
          simp only [mul_assoc]
        · rfl
      op_smul_theta_eq_phi_smul := fun y' x y ↦ by
        apply Prod.ext
        · rfl
        · change y'.2 * (x.1 * p x.2 y.1 * y.2) = (y'.2 * x.1) * p x.2 y.1 * y.2
          simp only [mul_assoc] }
  have huP : IsBiunitary S T P := by
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · intro ⟨s, v⟩
      obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
      exact ⟨s₁, (s₂, v), rfl⟩
    · intro ⟨s, v⟩
      obtain ⟨s₁, s₂, v₀, u₀, hs⟩ := hSand s
      exact ⟨(s₁, v₀), ⟨u₀, s₂, v⟩, Prod.ext hs rfl⟩
  have huQ : IsBiunitary T S Q := by
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · intro ⟨u, s⟩
      obtain ⟨s₁, s₂, v₀, u₀, hs⟩ := hSand s
      exact ⟨⟨u, s₁, v₀⟩, (u₀, s₂), Prod.ext rfl hs⟩
    · intro ⟨u, s⟩
      obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
      exact ⟨(u, s₁), s₂, rfl⟩
  have hθ : Function.Surjective C.theta := fun s ↦ by
    obtain ⟨s₁, s₂, v₀, u₀, hs⟩ := hSand s
    exact ⟨(s₁, v₀) ⊗ₛ (u₀, s₂), hs⟩
  have hφ : Function.Surjective C.phi := fun ⟨u, s, v⟩ ↦ by
    obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
    exact ⟨(u, s₁) ⊗ₛ (s₂, v), rfl⟩
  exact StronglyMoritaEquiv.of_context C ⟨huP, huQ⟩ ⟨hθ, hφ⟩

/-- Characterization of strong Morita equivalence between a semigroup $S$ and a Rees matrix
semigroup $\mathcal{M}(S, U, V, p)$ with nonempty index sets: they are strongly Morita equivalent
if and only if $\mathcal{M}(S, U, V, p)$ is factorizable. -/
theorem stronglyMoritaEquiv_iff_isFactorizable {S : Type u} {U : Type w₁} {V : Type w₂}
    [Semigroup S] {p : V → U → S} [Nonempty U] [Nonempty V] :
    StronglyMoritaEquiv S (_root_.Semigroup.ReesMatrix S U V p) ↔
      IsFactorizable (_root_.Semigroup.ReesMatrix S U V p) :=
  ⟨StronglyMoritaEquiv.isFactorizable_right, stronglyMoritaEquiv_of_isFactorizable⟩

end ReesMatrix

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witness: $\mathbb{Z}/2\mathbb{Z}$ is strongly Morita equivalent to the
8-element Rees matrix semigroup $\mathcal{M}(\mathbb{Z}/2\mathbb{Z}, \mathrm{Bool}, \mathrm{Bool},
\delta)$. -/
theorem stronglyMoritaEquiv_zmod2_reesMatrix_bool :
    StronglyMoritaEquiv (ZMod 2)
      (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool (fun v u ↦ if v = u then 1 else 0)) :=
  ReesMatrix.stronglyMoritaEquiv_of_isFactorizable
    (ReesMatrix.isFactorizable_of_monoid_one_mem_range ⟨(false, false), by simp⟩)

/-- $\mathbb{Z}/2\mathbb{Z}$ (cardinality 2) is not isomorphic to
$\mathcal{M}(\mathbb{Z}/2\mathbb{Z}, \mathrm{Bool}, \mathrm{Bool}, \delta)$ (cardinality 8),
showing that strong Morita equivalence strictly generalizes semigroup isomorphism. -/
theorem isEmpty_mulEquiv_zmod2_reesMatrix_bool :
    IsEmpty (ZMod 2 ≃*
      _root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool (fun v u ↦ if v = u then 1 else 0)) := by
  let p : Bool → Bool → ZMod 2 := fun v u ↦ if v = u then 1 else 0
  let _instFintype : Fintype (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) :=
    Fintype.ofEquiv (Bool × ZMod 2 × Bool)
      (_root_.Semigroup.ReesMatrix.equivProd (ZMod 2) Bool Bool p).symm
  refine ⟨fun e ↦ ?_⟩
  have hcard :
      Fintype.card (ZMod 2) = Fintype.card (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) :=
    Fintype.card_congr e.toEquiv
  have hR : Fintype.card (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) = 8 := by
    rw [Fintype.card_congr (_root_.Semigroup.ReesMatrix.equivProd (ZMod 2) Bool Bool p)]
    simp [Fintype.card_prod, ZMod.card]
  have hL : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  omega

end NontrivialWitnesses

end Semigroup

end PaperLib
