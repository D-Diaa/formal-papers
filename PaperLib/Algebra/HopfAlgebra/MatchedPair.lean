module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Matched Pairs of Bialgebras

Over a commutative semiring $R$ and $R$-bialgebras $A$ and $H$, this module develops matched pairs
$(A, H, \triangleright, \triangleleft)$ in the sense of Takeuchi and Majid:

- **Matched-pair maps and predicate**: `Bialgebra.mp1Map`, `Bialgebra.mp2Map`,
  `Bialgebra.mp3Map`, and the predicate `Bialgebra.IsMatchedPair`.
- **Bundled matched pairs (`Bialgebra.MatchedPair`)**: left action
  $\triangleright : H \to_R A \to_R A$ (`leftAct`) and right action $\triangleleft : H \to_R A
  \to_R H$ (`rightAct`) making $A$ a left $H$-module coalgebra and $H$ a right $A$-module coalgebra
  subject to unit compatibilities and the Takeuchi–Majid axioms (MP1)–(MP3), together with
  `@[ext]`, Sweedler sum identities (`comul_leftAct_eq_sum`, `comul_rightAct_eq_sum`,
  `mp1_eq_sum`, `mp2_eq_sum`, `mp3_eq_sum`), and `MatchedPair.ofRepr`.
- **Canonical constructions and witnesses**: the trivial matched pair `MatchedPair.trivial`, the
  semidirect matched pair `MatchedPair.ofMonoidHomAction` induced by a monoid action
  $N \to^* \mathrm{End}_{\mathrm{Mon}}(M)$ on group/monoid bialgebras, and negative witness
  `Bialgebra.not_isMatchedPair_zero`.

## Main declarations

- `Bialgebra.mp1Map`, `Bialgebra.mp2Map`, `Bialgebra.mp3Map`, `Bialgebra.IsMatchedPair`,
  `Bialgebra.isMatchedPair_def`, `Bialgebra.isMatchedPair_iff`.
- `Bialgebra.MatchedPair`, `Bialgebra.MatchedPair.ext`, `Bialgebra.MatchedPair.ofIsMatchedPair`,
  `Bialgebra.MatchedPair.isMatchedPair`, `Bialgebra.MatchedPair.ofRepr`.
- `Bialgebra.MatchedPair.comul_leftAct_eq_sum`, `Bialgebra.MatchedPair.comul_rightAct_eq_sum`,
  `Bialgebra.MatchedPair.mp1_eq_sum`, `Bialgebra.MatchedPair.mp2_eq_sum`,
  `Bialgebra.MatchedPair.mp3_eq_sum`.
- `Bialgebra.MatchedPair.trivial`, `Bialgebra.MatchedPair.ofMonoidHomAction`,
  `Bialgebra.not_isMatchedPair_zero`, `Bialgebra.exists_not_isMatchedPair`.
-/

public section

open scoped Coalgebra TensorProduct

namespace Bialgebra

universe u v w

private lemma sum_right_counit_smul {R C ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] {x : C} (r : Coalgebra.Repr R x ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.right i) • r.left i = x := by
  simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
    congrArg (_root_.TensorProduct.rid R C) (Coalgebra.sum_tmul_counit_eq (R := R) r)

private lemma sum_counit_mul_counit {R C ι : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] {x : C} (r : Coalgebra.Repr R x ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.left i) *
      Coalgebra.counit (R := R) (r.right i) = Coalgebra.counit (R := R) x := by
  have h := congrArg (Coalgebra.counit (R := R) (A := C)) (Coalgebra.sum_counit_smul (R := R) r)
  simpa only [map_sum, map_smul, smul_eq_mul] using h

private lemma comul_tmul_repr_eq_sum {R H A ι κ : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Semiring A] [Bialgebra R A]
    {u : H} {a : A} (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) :
    Coalgebra.comul (R := R) (u ⊗ₜ[R] a) =
      ∑ i ∈ ru.index, ∑ j ∈ ra.index,
        (ru.left i ⊗ₜ[R] ra.left j) ⊗ₜ[R] (ru.right i ⊗ₜ[R] ra.right j) := by
  rw [← (ru.tmul ra).eq]
  simp [Finset.sum_product]

/-! ### 1. Matched-pair compatibility maps and predicate -/

section MatchedPairMaps

variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Semiring H]
  [Algebra R A] [Algebra R H]

/-- Underlying $R$-linear map evaluating the right-hand side of axiom (MP1) on `(u₁ ⊗ₜ a₁) ⊗ₜ
(u₂ ⊗ₜ a₂)` as `(l u₁ a₁) * l (r u₂ a₂) b`. -/
@[expose] noncomputable def mp1Map (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) (b : A) :
    (H ⊗[R] A) ⊗[R] (H ⊗[R] A) →ₗ[R] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y ↦ _root_.TensorProduct.lift l x * l (_root_.TensorProduct.lift r y) b)
    (fun _ _ _ ↦ by rw [map_add, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, map_add, LinearMap.add_apply, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, map_smul, LinearMap.smul_apply, Algebra.mul_smul_comm])

/-- Evaluation of `Bialgebra.mp1Map` on pure tensors. -/
@[simp, grind =]
theorem mp1Map_tmul (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) (b : A)
    (u₁ u₂ : H) (a₁ a₂ : A) :
    mp1Map l r b ((u₁ ⊗ₜ[R] a₁) ⊗ₜ[R] (u₂ ⊗ₜ[R] a₂)) = l u₁ a₁ * l (r u₂ a₂) b := rfl

/-- Underlying $R$-linear map evaluating the right-hand side of axiom (MP2) on `(v₁ ⊗ₜ a₁) ⊗ₜ
(v₂ ⊗ₜ a₂)` as `r u (l v₁ a₁) * r v₂ a₂`. -/
@[expose] noncomputable def mp2Map (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) (u : H) :
    (H ⊗[R] A) ⊗[R] (H ⊗[R] A) →ₗ[R] H :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y ↦ r u (_root_.TensorProduct.lift l x) * _root_.TensorProduct.lift r y)
    (fun _ _ _ ↦ by rw [map_add, map_add, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, map_smul, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, Algebra.mul_smul_comm])

/-- Evaluation of `Bialgebra.mp2Map` on pure tensors. -/
@[simp, grind =]
theorem mp2Map_tmul (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) (u : H)
    (v₁ v₂ : H) (a₁ a₂ : A) :
    mp2Map l r u ((v₁ ⊗ₜ[R] a₁) ⊗ₜ[R] (v₂ ⊗ₜ[R] a₂)) = r u (l v₁ a₁) * r v₂ a₂ := rfl

/-- Underlying $R$-linear map evaluating axiom (MP3) on `(u₁ ⊗ₜ a₁) ⊗ₜ (u₂ ⊗ₜ a₂)` as
`(r u₁ a₁) ⊗ₜ (l u₂ a₂)`. -/
@[expose] noncomputable def mp3Map (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) :
    (H ⊗[R] A) ⊗[R] (H ⊗[R] A) →ₗ[R] H ⊗[R] A :=
  _root_.TensorProduct.map (_root_.TensorProduct.lift r) (_root_.TensorProduct.lift l)

/-- Evaluation of `Bialgebra.mp3Map` on pure tensors. -/
@[simp, grind =]
theorem mp3Map_tmul (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) (u₁ u₂ : H) (a₁ a₂ : A) :
    mp3Map l r ((u₁ ⊗ₜ[R] a₁) ⊗ₜ[R] (u₂ ⊗ₜ[R] a₂)) = r u₁ a₁ ⊗ₜ[R] l u₂ a₂ := rfl

end MatchedPairMaps

section MatchedPairPred

variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [Semiring H] [Bialgebra R H]

/-- Predicate characterizing a matched pair of actions `l : H →ₗ[R] A →ₗ[R] A` and
`r : H →ₗ[R] A →ₗ[R] H` on $R$-bialgebras $(A, H)$. -/
@[expose] def IsMatchedPair (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) : Prop :=
  (∀ a : A, l 1 a = a) ∧
  (∀ u v : H, ∀ a : A, l (u * v) a = l u (l v a)) ∧
  (∀ u : H, r u 1 = u) ∧
  (∀ u : H, ∀ a b : A, r u (a * b) = r (r u a) b) ∧
  (∀ u : H, ∀ a : A,
    Coalgebra.counit (R := R) (l u a) = Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a) ∧
  (Coalgebra.comul (R := R) (A := A) ∘ₗ _root_.TensorProduct.lift l =
    _root_.TensorProduct.map (_root_.TensorProduct.lift l) (_root_.TensorProduct.lift l) ∘ₗ
      Coalgebra.comul (R := R) (A := H ⊗[R] A)) ∧
  (∀ u : H, ∀ a : A,
    Coalgebra.counit (R := R) (r u a) = Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a) ∧
  (Coalgebra.comul (R := R) (A := H) ∘ₗ _root_.TensorProduct.lift r =
    _root_.TensorProduct.map (_root_.TensorProduct.lift r) (_root_.TensorProduct.lift r) ∘ₗ
      Coalgebra.comul (R := R) (A := H ⊗[R] A)) ∧
  (∀ u : H, l u 1 = Coalgebra.counit (R := R) u • (1 : A)) ∧
  (∀ a : A, r 1 a = Coalgebra.counit (R := R) a • (1 : H)) ∧
  (∀ (u : H) (a b : A), l u (a * b) = mp1Map l r b (Coalgebra.comul (R := R) (u ⊗ₜ[R] a))) ∧
  (∀ (u v : H) (a : A), r (u * v) a = mp2Map l r u (Coalgebra.comul (R := R) (v ⊗ₜ[R] a))) ∧
  (∀ (u : H) (a : A),
    mp3Map l r (Coalgebra.comul (R := R) (u ⊗ₜ[R] a)) =
      mp3Map l r ((_root_.TensorProduct.comm R (H ⊗[R] A) (H ⊗[R] A))
        (Coalgebra.comul (R := R) (u ⊗ₜ[R] a))))

/-- Definitional unfolding of `Bialgebra.IsMatchedPair`. -/
theorem isMatchedPair_def (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) :
    IsMatchedPair l r =
      ((∀ a : A, l 1 a = a) ∧
      (∀ u v : H, ∀ a : A, l (u * v) a = l u (l v a)) ∧
      (∀ u : H, r u 1 = u) ∧
      (∀ u : H, ∀ a b : A, r u (a * b) = r (r u a) b) ∧
      (∀ u : H, ∀ a : A, Coalgebra.counit (R := R) (l u a) =
        Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a) ∧
      (Coalgebra.comul (R := R) (A := A) ∘ₗ _root_.TensorProduct.lift l =
        _root_.TensorProduct.map (_root_.TensorProduct.lift l) (_root_.TensorProduct.lift l) ∘ₗ
          Coalgebra.comul (R := R) (A := H ⊗[R] A)) ∧
      (∀ u : H, ∀ a : A, Coalgebra.counit (R := R) (r u a) =
        Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a) ∧
      (Coalgebra.comul (R := R) (A := H) ∘ₗ _root_.TensorProduct.lift r =
        _root_.TensorProduct.map (_root_.TensorProduct.lift r) (_root_.TensorProduct.lift r) ∘ₗ
          Coalgebra.comul (R := R) (A := H ⊗[R] A)) ∧
      (∀ u : H, l u 1 = Coalgebra.counit (R := R) u • (1 : A)) ∧
      (∀ a : A, r 1 a = Coalgebra.counit (R := R) a • (1 : H)) ∧
      (∀ (u : H) (a b : A), l u (a * b) = mp1Map l r b (Coalgebra.comul (R := R) (u ⊗ₜ[R] a))) ∧
      (∀ (u v : H) (a : A),
        r (u * v) a = mp2Map l r u (Coalgebra.comul (R := R) (v ⊗ₜ[R] a))) ∧
      (∀ (u : H) (a : A),
        mp3Map l r (Coalgebra.comul (R := R) (u ⊗ₜ[R] a)) =
          mp3Map l r ((_root_.TensorProduct.comm R (H ⊗[R] A) (H ⊗[R] A))
            (Coalgebra.comul (R := R) (u ⊗ₜ[R] a))))) := rfl

/-- Characterization of `Bialgebra.IsMatchedPair` via its defining axioms. -/
@[grind =]
theorem isMatchedPair_iff (l : H →ₗ[R] A →ₗ[R] A) (r : H →ₗ[R] A →ₗ[R] H) :
    IsMatchedPair l r ↔
      (∀ a : A, l 1 a = a) ∧
      (∀ u v : H, ∀ a : A, l (u * v) a = l u (l v a)) ∧
      (∀ u : H, r u 1 = u) ∧
      (∀ u : H, ∀ a b : A, r u (a * b) = r (r u a) b) ∧
      (∀ u : H, ∀ a : A, Coalgebra.counit (R := R) (l u a) =
        Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a) ∧
      (Coalgebra.comul (R := R) (A := A) ∘ₗ _root_.TensorProduct.lift l =
        _root_.TensorProduct.map (_root_.TensorProduct.lift l) (_root_.TensorProduct.lift l) ∘ₗ
          Coalgebra.comul (R := R) (A := H ⊗[R] A)) ∧
      (∀ u : H, ∀ a : A, Coalgebra.counit (R := R) (r u a) =
        Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a) ∧
      (Coalgebra.comul (R := R) (A := H) ∘ₗ _root_.TensorProduct.lift r =
        _root_.TensorProduct.map (_root_.TensorProduct.lift r) (_root_.TensorProduct.lift r) ∘ₗ
          Coalgebra.comul (R := R) (A := H ⊗[R] A)) ∧
      (∀ u : H, l u 1 = Coalgebra.counit (R := R) u • (1 : A)) ∧
      (∀ a : A, r 1 a = Coalgebra.counit (R := R) a • (1 : H)) ∧
      (∀ (u : H) (a b : A), l u (a * b) = mp1Map l r b (Coalgebra.comul (R := R) (u ⊗ₜ[R] a))) ∧
      (∀ (u v : H) (a : A),
        r (u * v) a = mp2Map l r u (Coalgebra.comul (R := R) (v ⊗ₜ[R] a))) ∧
      (∀ (u : H) (a : A),
        mp3Map l r (Coalgebra.comul (R := R) (u ⊗ₜ[R] a)) =
          mp3Map l r ((_root_.TensorProduct.comm R (H ⊗[R] A) (H ⊗[R] A))
            (Coalgebra.comul (R := R) (u ⊗ₜ[R] a)))) := Iff.rfl

end MatchedPairPred

/-! ### 2. Bundled matched pairs and Sweedler rules -/

/-- A **matched pair of bialgebras** $(A, H, \triangleright, \triangleleft)$ over a commutative
semiring $R$ consists of $R$-bilinear actions $\triangleright : H \to_R A \to_R A$ (`leftAct`)
and $\triangleleft : H \to_R A \to_R H$ (`rightAct`) making $A$ a left $H$-module coalgebra, $H$
a right $A$-module coalgebra, preserving units up to counits, and satisfying the Takeuchi–Majid
matched-pair compatibilities (MP1), (MP2), and (MP3). -/
structure MatchedPair (R : Type u) (A : Type v) (H : Type w) [CommSemiring R] [Semiring A]
    [Bialgebra R A] [Semiring H] [Bialgebra R H] where
  /-- Left action $u \triangleright a$ of $H$ on $A$. -/
  leftAct : H →ₗ[R] A →ₗ[R] A
  /-- Right action $u \triangleleft a$ of $A$ on $H$. -/
  rightAct : H →ₗ[R] A →ₗ[R] H
  /-- Unitality of the left $H$-module action: $1_H \triangleright a = a$. -/
  one_leftAct : ∀ a : A, leftAct 1 a = a
  /-- Multiplicativity of the left $H$-module action:
  $(uv) \triangleright a = u \triangleright (v \triangleright a)$. -/
  mul_leftAct : ∀ (u v : H) (a : A), leftAct (u * v) a = leftAct u (leftAct v a)
  /-- Unitality of the right $A$-module action: $u \triangleleft 1_A = u$. -/
  rightAct_one : ∀ u : H, rightAct u 1 = u
  /-- Multiplicativity of the right $A$-module action:
  $u \triangleleft (ab) = (u \triangleleft a) \triangleleft b$. -/
  rightAct_mul : ∀ (u : H) (a b : A), rightAct u (a * b) = rightAct (rightAct u a) b
  /-- Counit compatibility of the left action: $\varepsilon_A(u \triangleright a) =
  \varepsilon_H(u)\varepsilon_A(a)$. -/
  counit_leftAct : ∀ (u : H) (a : A),
    Coalgebra.counit (R := R) (leftAct u a) =
      Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a
  /-- Comultiplication compatibility making `leftAct` a coalgebra morphism `H ⊗[R] A →ₗc[R] A`. -/
  comul_leftAct :
    Coalgebra.comul (R := R) (A := A) ∘ₗ _root_.TensorProduct.lift leftAct =
      _root_.TensorProduct.map (_root_.TensorProduct.lift leftAct)
          (_root_.TensorProduct.lift leftAct) ∘ₗ
        Coalgebra.comul (R := R) (A := H ⊗[R] A)
  /-- Counit compatibility of the right action: $\varepsilon_H(u \triangleleft a) =
  \varepsilon_H(u)\varepsilon_A(a)$. -/
  counit_rightAct : ∀ (u : H) (a : A),
    Coalgebra.counit (R := R) (rightAct u a) =
      Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a
  /-- Comultiplication compatibility making `rightAct` a coalgebra morphism
  `H ⊗[R] A →ₗc[R] H`. -/
  comul_rightAct :
    Coalgebra.comul (R := R) (A := H) ∘ₗ _root_.TensorProduct.lift rightAct =
      _root_.TensorProduct.map (_root_.TensorProduct.lift rightAct)
          (_root_.TensorProduct.lift rightAct) ∘ₗ
        Coalgebra.comul (R := R) (A := H ⊗[R] A)
  /-- Left unit compatibility: $u \triangleright 1_A = \varepsilon_H(u) \cdot 1_A$. -/
  leftAct_one : ∀ u : H, leftAct u 1 = Coalgebra.counit (R := R) u • (1 : A)
  /-- Right unit compatibility: $1_H \triangleleft a = \varepsilon_A(a) \cdot 1_H$. -/
  one_rightAct : ∀ a : A, rightAct 1 a = Coalgebra.counit (R := R) a • (1 : H)
  /-- First matched-pair identity (MP1):
  $u \triangleright (ab) = \sum (u_{(1)} \triangleright a_{(1)})((u_{(2)} \triangleleft
  a_{(2)}) \triangleright b)$. -/
  mp1 : ∀ (u : H) (a b : A),
    leftAct u (a * b) = mp1Map leftAct rightAct b (Coalgebra.comul (R := R) (u ⊗ₜ[R] a))
  /-- Second matched-pair identity (MP2):
  $(uv) \triangleleft a = \sum (u \triangleleft (v_{(1)} \triangleright a_{(1)}))
  (v_{(2)} \triangleleft a_{(2)})$. -/
  mp2 : ∀ (u v : H) (a : A),
    rightAct (u * v) a = mp2Map leftAct rightAct u (Coalgebra.comul (R := R) (v ⊗ₜ[R] a))
  /-- Third matched-pair identity (MP3):
  $\sum (u_{(1)} \triangleleft a_{(1)}) \otimes (u_{(2)} \triangleright a_{(2)}) =
  \sum (u_{(2)} \triangleleft a_{(2)}) \otimes (u_{(1)} \triangleright a_{(1)})$. -/
  mp3 : ∀ (u : H) (a : A),
    mp3Map leftAct rightAct (Coalgebra.comul (R := R) (u ⊗ₜ[R] a)) =
      mp3Map leftAct rightAct
        (_root_.TensorProduct.comm R (H ⊗[R] A) (H ⊗[R] A)
          (Coalgebra.comul (R := R) (u ⊗ₜ[R] a)))

namespace MatchedPair

section API

variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [Semiring H] [Bialgebra R H]

/-- Two matched pairs on `(A, H)` are equal iff their left and right actions agree everywhere. -/
@[ext]
theorem ext {mp₁ mp₂ : MatchedPair R A H}
    (hl : ∀ (u : H) (a : A), mp₁.leftAct u a = mp₂.leftAct u a)
    (hr : ∀ (u : H) (a : A), mp₁.rightAct u a = mp₂.rightAct u a) : mp₁ = mp₂ := by
  have hl' : mp₁.leftAct = mp₂.leftAct := LinearMap.ext fun u ↦ LinearMap.ext (hl u)
  have hr' : mp₁.rightAct = mp₂.rightAct := LinearMap.ext fun u ↦ LinearMap.ext (hr u)
  cases mp₁; cases mp₂; simp only at hl' hr'; subst hl'; subst hr'; rfl

/-- Every bundled `MatchedPair R A H` satisfies `IsMatchedPair`. -/
theorem isMatchedPair (mp : MatchedPair R A H) : IsMatchedPair mp.leftAct mp.rightAct :=
  ⟨mp.one_leftAct, mp.mul_leftAct, mp.rightAct_one, mp.rightAct_mul, mp.counit_leftAct,
    mp.comul_leftAct, mp.counit_rightAct, mp.comul_rightAct, mp.leftAct_one, mp.one_rightAct,
    mp.mp1, mp.mp2, mp.mp3⟩

/-- Bundle a `MatchedPair R A H` from a proof of `IsMatchedPair l r`. -/
@[expose] def ofIsMatchedPair {l : H →ₗ[R] A →ₗ[R] A} {r : H →ₗ[R] A →ₗ[R] H}
    (h : IsMatchedPair l r) : MatchedPair R A H where
  leftAct := l
  rightAct := r
  one_leftAct := h.1
  mul_leftAct := h.2.1
  rightAct_one := h.2.2.1
  rightAct_mul := h.2.2.2.1
  counit_leftAct := h.2.2.2.2.1
  comul_leftAct := h.2.2.2.2.2.1
  counit_rightAct := h.2.2.2.2.2.2.1
  comul_rightAct := h.2.2.2.2.2.2.2.1
  leftAct_one := h.2.2.2.2.2.2.2.2.1
  one_rightAct := h.2.2.2.2.2.2.2.2.2.1
  mp1 := h.2.2.2.2.2.2.2.2.2.2.1
  mp2 := h.2.2.2.2.2.2.2.2.2.2.2.1
  mp3 := h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Left action of `ofIsMatchedPair h` reduces to `l`. -/
@[simp, grind =]
theorem ofIsMatchedPair_leftAct {l : H →ₗ[R] A →ₗ[R] A} {r : H →ₗ[R] A →ₗ[R] H}
    (h : IsMatchedPair l r) : (ofIsMatchedPair h).leftAct = l := rfl

/-- Right action of `ofIsMatchedPair h` reduces to `r`. -/
@[simp, grind =]
theorem ofIsMatchedPair_rightAct {l : H →ₗ[R] A →ₗ[R] A} {r : H →ₗ[R] A →ₗ[R] H}
    (h : IsMatchedPair l r) : (ofIsMatchedPair h).rightAct = r := rfl

/-- Sweedler sum expansion of `Coalgebra.comul (mp.leftAct u a)` along arbitrary coproduct
representations `ru` of `u` and `ra` of `a`. -/
theorem comul_leftAct_eq_sum {ι κ : Type*} (mp : MatchedPair R A H) {u : H} {a : A}
    (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) :
    Coalgebra.comul (R := R) (mp.leftAct u a) =
      ∑ i ∈ ru.index, ∑ j ∈ ra.index,
        mp.leftAct (ru.left i) (ra.left j) ⊗ₜ[R] mp.leftAct (ru.right i) (ra.right j) := by
  have h := LinearMap.congr_fun mp.comul_leftAct (u ⊗ₜ[R] a)
  simp only [LinearMap.comp_apply, _root_.TensorProduct.lift.tmul,
    comul_tmul_repr_eq_sum ru ra, map_sum, _root_.TensorProduct.map_tmul] at h
  exact h

/-- Sweedler sum expansion of `Coalgebra.comul (mp.rightAct u a)` along arbitrary coproduct
representations `ru` of `u` and `ra` of `a`. -/
theorem comul_rightAct_eq_sum {ι κ : Type*} (mp : MatchedPair R A H) {u : H} {a : A}
    (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) :
    Coalgebra.comul (R := R) (mp.rightAct u a) =
      ∑ i ∈ ru.index, ∑ j ∈ ra.index,
        mp.rightAct (ru.left i) (ra.left j) ⊗ₜ[R] mp.rightAct (ru.right i) (ra.right j) := by
  have h := LinearMap.congr_fun mp.comul_rightAct (u ⊗ₜ[R] a)
  simp only [LinearMap.comp_apply, _root_.TensorProduct.lift.tmul,
    comul_tmul_repr_eq_sum ru ra, map_sum, _root_.TensorProduct.map_tmul] at h
  exact h

/-- Sweedler sum form of (MP1) along arbitrary coproduct representations `ru` and `ra`. -/
theorem mp1_eq_sum {ι κ : Type*} (mp : MatchedPair R A H) {u : H} {a : A}
    (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) (b : A) :
    mp.leftAct u (a * b) =
      ∑ i ∈ ru.index, ∑ j ∈ ra.index,
        mp.leftAct (ru.left i) (ra.left j) *
          mp.leftAct (mp.rightAct (ru.right i) (ra.right j)) b := by
  rw [mp.mp1 u a b, comul_tmul_repr_eq_sum ru ra, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum]; rfl

/-- Sweedler sum form of (MP2) along arbitrary coproduct representations `rv` and `ra`. -/
theorem mp2_eq_sum {ι κ : Type*} (mp : MatchedPair R A H) (u : H) {v : H} {a : A}
    (rv : Coalgebra.Repr R v ι) (ra : Coalgebra.Repr R a κ) :
    mp.rightAct (u * v) a =
      ∑ i ∈ rv.index, ∑ j ∈ ra.index,
        mp.rightAct u (mp.leftAct (rv.left i) (ra.left j)) *
          mp.rightAct (rv.right i) (ra.right j) := by
  rw [mp.mp2 u v a, comul_tmul_repr_eq_sum rv ra, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum]; rfl

/-- Sweedler sum form of (MP3) along arbitrary coproduct representations `ru` and `ra`. -/
theorem mp3_eq_sum {ι κ : Type*} (mp : MatchedPair R A H) {u : H} {a : A}
    (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) :
    ∑ i ∈ ru.index, ∑ j ∈ ra.index,
        mp.rightAct (ru.left i) (ra.left j) ⊗ₜ[R] mp.leftAct (ru.right i) (ra.right j) =
      ∑ i ∈ ru.index, ∑ j ∈ ra.index,
        mp.rightAct (ru.right i) (ra.right j) ⊗ₜ[R] mp.leftAct (ru.left i) (ra.left j) := by
  have h := mp.mp3 u a
  rw [comul_tmul_repr_eq_sum ru ra] at h
  simpa only [map_sum, mp3Map_tmul, LinearEquiv.coe_coe,
    _root_.TensorProduct.comm_tmul] using h

/-- Construct a `MatchedPair R A H` from Sweedler `Coalgebra.Repr` identities. -/
@[expose] noncomputable def ofRepr
    (leftAct : H →ₗ[R] A →ₗ[R] A) (rightAct : H →ₗ[R] A →ₗ[R] H)
    (one_leftAct : ∀ a : A, leftAct 1 a = a)
    (mul_leftAct : ∀ (u v : H) (a : A), leftAct (u * v) a = leftAct u (leftAct v a))
    (rightAct_one : ∀ u : H, rightAct u 1 = u)
    (rightAct_mul : ∀ (u : H) (a b : A), rightAct u (a * b) = rightAct (rightAct u a) b)
    (counit_leftAct : ∀ (u : H) (a : A),
      Coalgebra.counit (R := R) (leftAct u a) =
        Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a)
    (comul_leftAct : ∀ (u : H) (a : A),
      Coalgebra.comul (R := R) (leftAct u a) =
        ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
          leftAct ((ℛ R u).left i) ((ℛ R a).left j) ⊗ₜ[R]
            leftAct ((ℛ R u).right i) ((ℛ R a).right j))
    (counit_rightAct : ∀ (u : H) (a : A),
      Coalgebra.counit (R := R) (rightAct u a) =
        Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) a)
    (comul_rightAct : ∀ (u : H) (a : A),
      Coalgebra.comul (R := R) (rightAct u a) =
        ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
          rightAct ((ℛ R u).left i) ((ℛ R a).left j) ⊗ₜ[R]
            rightAct ((ℛ R u).right i) ((ℛ R a).right j))
    (leftAct_one : ∀ u : H, leftAct u 1 = Coalgebra.counit (R := R) u • (1 : A))
    (one_rightAct : ∀ a : A, rightAct 1 a = Coalgebra.counit (R := R) a • (1 : H))
    (mp1 : ∀ (u : H) (a b : A),
      leftAct u (a * b) = ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
        leftAct ((ℛ R u).left i) ((ℛ R a).left j) *
          leftAct (rightAct ((ℛ R u).right i) ((ℛ R a).right j)) b)
    (mp2 : ∀ (u v : H) (a : A),
      rightAct (u * v) a = ∑ i ∈ (ℛ R v).index, ∑ j ∈ (ℛ R a).index,
        rightAct u (leftAct ((ℛ R v).left i) ((ℛ R a).left j)) *
          rightAct ((ℛ R v).right i) ((ℛ R a).right j))
    (mp3 : ∀ (u : H) (a : A),
      ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
          rightAct ((ℛ R u).left i) ((ℛ R a).left j) ⊗ₜ[R]
            leftAct ((ℛ R u).right i) ((ℛ R a).right j) =
        ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
          rightAct ((ℛ R u).right i) ((ℛ R a).right j) ⊗ₜ[R]
            leftAct ((ℛ R u).left i) ((ℛ R a).left j)) : MatchedPair R A H where
  leftAct := leftAct
  rightAct := rightAct
  one_leftAct := one_leftAct
  mul_leftAct := mul_leftAct
  rightAct_one := rightAct_one
  rightAct_mul := rightAct_mul
  counit_leftAct := counit_leftAct
  comul_leftAct := _root_.TensorProduct.ext' fun u a ↦ by
    simp only [LinearMap.comp_apply, _root_.TensorProduct.lift.tmul,
      comul_tmul_repr_eq_sum (ℛ R u) (ℛ R a), map_sum, _root_.TensorProduct.map_tmul]
    exact comul_leftAct u a
  counit_rightAct := counit_rightAct
  comul_rightAct := _root_.TensorProduct.ext' fun u a ↦ by
    simp only [LinearMap.comp_apply, _root_.TensorProduct.lift.tmul,
      comul_tmul_repr_eq_sum (ℛ R u) (ℛ R a), map_sum, _root_.TensorProduct.map_tmul]
    exact comul_rightAct u a
  leftAct_one := leftAct_one
  one_rightAct := one_rightAct
  mp1 u a b := by
    rw [comul_tmul_repr_eq_sum (ℛ R u) (ℛ R a), map_sum]
    simpa only [map_sum, mp1Map_tmul] using mp1 u a b
  mp2 u v a := by
    rw [comul_tmul_repr_eq_sum (ℛ R v) (ℛ R a), map_sum]
    simpa only [map_sum, mp2Map_tmul] using mp2 u v a
  mp3 u a := by
    rw [comul_tmul_repr_eq_sum (ℛ R u) (ℛ R a)]
    simpa only [map_sum, mp3Map_tmul, LinearEquiv.coe_coe,
      _root_.TensorProduct.comm_tmul] using mp3 u a

variable (R A H) in
/-- The **trivial matched pair** on `(A, H)`, given by counit scalar actions
`u ▷ a = ε(u) • a` and `u ◁ a = ε(a) • u`. -/
@[expose] noncomputable def trivial : MatchedPair R A H :=
  let l : H →ₗ[R] A →ₗ[R] A := LinearMap.mk₂ R (fun u a ↦ Coalgebra.counit (R := R) u • a)
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
  let r : H →ₗ[R] A →ₗ[R] H := LinearMap.mk₂ R (fun u a ↦ Coalgebra.counit (R := R) a • u)
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
  ofRepr l r
    (fun a ↦ by simp [l])
    (fun u v a ↦ by
      simp only [l, LinearMap.mk₂_apply, Bialgebra.counit_mul]
      exact mul_smul _ _ _)
    (fun u ↦ by simp [r])
    (fun u a b ↦ by
      simp only [r, LinearMap.mk₂_apply, Bialgebra.counit_mul,
        mul_comm (Coalgebra.counit (R := R) a)]
      exact mul_smul _ _ _)
    (fun u a ↦ by simp [l, smul_eq_mul])
    (fun u a ↦ by
      simp only [l, LinearMap.mk₂_apply, map_smul]
      rw [Finset.sum_comm]
      have hsub : ∀ j ∈ (ℛ R a).index, ∑ i ∈ (ℛ R u).index,
          (Coalgebra.counit (R := R) ((ℛ R u).left i) • (ℛ R a).left j) ⊗ₜ[R]
            (Coalgebra.counit (R := R) ((ℛ R u).right i) • (ℛ R a).right j) =
          Coalgebra.counit (R := R) u • ((ℛ R a).left j ⊗ₜ[R] (ℛ R a).right j) := fun j _ ↦ by
        rw [← sum_counit_mul_counit (ℛ R u), Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul', smul_smul,
          mul_comm]
      rw [Finset.sum_congr rfl hsub, ← Finset.smul_sum, (ℛ R a).eq])
    (fun u a ↦ by simp [r, smul_eq_mul, mul_comm])
    (fun u a ↦ by
      simp only [r, LinearMap.mk₂_apply, map_smul]
      have hsub : ∀ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
          (Coalgebra.counit (R := R) ((ℛ R a).left j) • (ℛ R u).left i) ⊗ₜ[R]
            (Coalgebra.counit (R := R) ((ℛ R a).right j) • (ℛ R u).right i) =
          Coalgebra.counit (R := R) a • ((ℛ R u).left i ⊗ₜ[R] (ℛ R u).right i) := fun i _ ↦ by
        rw [← sum_counit_mul_counit (ℛ R a), Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul', smul_smul,
          mul_comm]
      rw [Finset.sum_congr rfl hsub, ← Finset.smul_sum, (ℛ R u).eq])
    (fun u ↦ by simp [l])
    (fun a ↦ by simp [r])
    (fun u a b ↦ by
      simp only [l, r, LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul,
        Algebra.smul_mul_assoc]
      have h1 : ∀ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
          Coalgebra.counit (R := R) ((ℛ R u).left i) •
            ((ℛ R a).left j *
              (Coalgebra.counit (R := R) ((ℛ R a).right j) •
                (Coalgebra.counit (R := R) ((ℛ R u).right i) • b))) =
          (Coalgebra.counit (R := R) ((ℛ R u).left i) *
            Coalgebra.counit (R := R) ((ℛ R u).right i)) • (a * b) := fun i _ ↦ by
        have hsum : ∑ j ∈ (ℛ R a).index,
            Coalgebra.counit (R := R) ((ℛ R a).right j) • ((ℛ R a).left j * b) = a * b := by
          simp_rw [← Algebra.smul_mul_assoc]
          rw [← Finset.sum_mul, sum_right_counit_smul (ℛ R a)]
        conv_rhs => rw [← hsum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, smul_smul, smul_smul]
        congr 1
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, sum_counit_mul_counit (ℛ R u)])
    (fun u v a ↦ by
      simp only [l, r, LinearMap.mk₂_apply, map_smul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      have h1 : ∀ i ∈ (ℛ R v).index, ∑ j ∈ (ℛ R a).index,
          Coalgebra.counit (R := R) ((ℛ R a).right j) •
            (Coalgebra.counit (R := R) ((ℛ R v).left i) •
              (Coalgebra.counit (R := R) ((ℛ R a).left j) • (u * (ℛ R v).right i))) =
          (Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) ((ℛ R v).left i)) •
            (u * (ℛ R v).right i) := fun i _ ↦ by
        have hstep : ∑ j ∈ (ℛ R a).index,
            Coalgebra.counit (R := R) ((ℛ R a).right j) •
              (Coalgebra.counit (R := R) ((ℛ R v).left i) •
                (Coalgebra.counit (R := R) ((ℛ R a).left j) • (u * (ℛ R v).right i))) =
            (∑ j ∈ (ℛ R a).index,
              Coalgebra.counit (R := R) ((ℛ R a).left j) *
                Coalgebra.counit (R := R) ((ℛ R a).right j)) •
              (Coalgebra.counit (R := R) ((ℛ R v).left i) • (u * (ℛ R v).right i)) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, smul_smul, smul_smul]
          congr 1
          ring
        rw [hstep, sum_counit_mul_counit (ℛ R a), smul_smul]
      rw [Finset.sum_congr rfl h1]
      have h2 : ∑ i ∈ (ℛ R v).index,
          (Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) ((ℛ R v).left i)) •
            (u * (ℛ R v).right i) = Coalgebra.counit (R := R) a • (u * v) := by
        conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R v), Finset.mul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.mul_smul_comm, smul_smul]
      exact h2.symm)
    (fun u a ↦ by
      simp only [l, r, LinearMap.mk₂_apply]
      have hL : ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
          (Coalgebra.counit (R := R) ((ℛ R a).left j) • (ℛ R u).left i) ⊗ₜ[R]
            (Coalgebra.counit (R := R) ((ℛ R u).right i) • (ℛ R a).right j) =
          u ⊗ₜ[R] a := by
        have h1 : ∀ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
            (Coalgebra.counit (R := R) ((ℛ R a).left j) • (ℛ R u).left i) ⊗ₜ[R]
              (Coalgebra.counit (R := R) ((ℛ R u).right i) • (ℛ R a).right j) =
            (Coalgebra.counit (R := R) ((ℛ R u).right i) • (ℛ R u).left i) ⊗ₜ[R] a :=
          fun i _ ↦ by
            conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R a), _root_.TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul', smul_smul]
            conv_rhs =>
              rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul', smul_smul,
                mul_comm]
        rw [Finset.sum_congr rfl h1, ← _root_.TensorProduct.sum_tmul,
          sum_right_counit_smul (ℛ R u)]
      have hR : ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
          (Coalgebra.counit (R := R) ((ℛ R a).right j) • (ℛ R u).right i) ⊗ₜ[R]
            (Coalgebra.counit (R := R) ((ℛ R u).left i) • (ℛ R a).left j) =
          u ⊗ₜ[R] a := by
        have h1 : ∀ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
            (Coalgebra.counit (R := R) ((ℛ R a).right j) • (ℛ R u).right i) ⊗ₜ[R]
              (Coalgebra.counit (R := R) ((ℛ R u).left i) • (ℛ R a).left j) =
            (Coalgebra.counit (R := R) ((ℛ R u).left i) • (ℛ R u).right i) ⊗ₜ[R] a :=
          fun i _ ↦ by
            conv_rhs => rw [← sum_right_counit_smul (ℛ R a), _root_.TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul', smul_smul]
            conv_rhs =>
              rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul', smul_smul,
                mul_comm]
        rw [Finset.sum_congr rfl h1, ← _root_.TensorProduct.sum_tmul,
          Coalgebra.sum_counit_smul (ℛ R u)]
      exact hL.trans hR.symm)

/-- Left action of the trivial matched pair evaluates to `Coalgebra.counit u • a`. -/
@[simp, grind =]
theorem trivial_leftAct (u : H) (a : A) :
    (MatchedPair.trivial R A H).leftAct u a = Coalgebra.counit (R := R) u • a := rfl

/-- Right action of the trivial matched pair evaluates to `Coalgebra.counit a • u`. -/
@[simp, grind =]
theorem trivial_rightAct (u : H) (a : A) :
    (MatchedPair.trivial R A H).rightAct u a = Coalgebra.counit (R := R) a • u := rfl

end API

section MonoidAction

private lemma single_one_comul {R M : Type*} [CommSemiring R] [Monoid M] (m : M) (d : R) :
    Coalgebra.comul (R := R) (MonoidAlgebra.single m d) =
      MonoidAlgebra.single m d ⊗ₜ[R] MonoidAlgebra.single m (1 : R) := by
  have h1 : Coalgebra.comul (R := R) (MonoidAlgebra.single m (1 : R)) =
      MonoidAlgebra.single m (1 : R) ⊗ₜ[R] MonoidAlgebra.single m (1 : R) := by
    simp
  have h2 : MonoidAlgebra.single m d = d • MonoidAlgebra.single m (1 : R) := by
    simp [MonoidAlgebra.smul_single]
  rw [h2, map_smul, h1, _root_.TensorProduct.smul_tmul']

private lemma single_single_comul_tmul {R M N : Type*} [CommSemiring R] [Monoid M] [Monoid N]
    (n : N) (c : R) (m : M) (d : R) :
    Coalgebra.comul (R := R) (MonoidAlgebra.single n c ⊗ₜ[R] MonoidAlgebra.single m d) =
      (MonoidAlgebra.single n c ⊗ₜ[R] MonoidAlgebra.single m d) ⊗ₜ[R]
        (MonoidAlgebra.single n (1 : R) ⊗ₜ[R] MonoidAlgebra.single m (1 : R)) := by
  rw [comul_tmul_repr_eq_sum
    ⟨{()}, fun _ ↦ MonoidAlgebra.single n c, fun _ ↦ MonoidAlgebra.single n 1,
      (single_one_comul n c).symm⟩
    ⟨{()}, fun _ ↦ MonoidAlgebra.single m d, fun _ ↦ MonoidAlgebra.single m 1,
      (single_one_comul m d).symm⟩]
  simp

private lemma monoidActionLift_single {R M N : Type*} [CommSemiring R] [Monoid M] [Monoid N]
    (act : N →* Monoid.End M) (n : N) (c : R) (m : M) (d : R) :
    MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N
      { toFun := fun k ↦ (MonoidAlgebra.mapDomainBialgHom R
          { toFun := act k, map_one' := map_one (act k), map_mul' := map_mul (act k) }).toLinearMap
        map_one' := LinearMap.ext fun x ↦ MonoidAlgebra.induction_linear x (by simp)
          (fun a b ha hb ↦ by simp only [map_add, ha, hb])
          fun x₀ r₀ ↦ by
            rw [map_one]
            change MonoidAlgebra.mapDomainBialgHom R (MonoidHom.id M)
              (MonoidAlgebra.single x₀ r₀) = MonoidAlgebra.single x₀ r₀
            rw [MonoidAlgebra.mapDomainBialgHom_id]
            rfl
        map_mul' := fun n₁ n₂ ↦ LinearMap.ext fun x ↦ MonoidAlgebra.induction_linear x (by simp)
          (fun a b ha hb ↦ by simp only [map_add, ha, hb])
          fun x₀ r₀ ↦ by
            rw [map_mul, mul_apply_eq_comp]
            let f₁ : M →* M :=
              { toFun := act n₁, map_one' := map_one (act n₁), map_mul' := map_mul (act n₁) }
            let f₂ : M →* M :=
              { toFun := act n₂, map_one' := map_one (act n₂), map_mul' := map_mul (act n₂) }
            change MonoidAlgebra.mapDomainBialgHom R (f₁.comp f₂) (MonoidAlgebra.single x₀ r₀) =
              MonoidAlgebra.mapDomainBialgHom R f₁
                (MonoidAlgebra.mapDomainBialgHom R f₂ (MonoidAlgebra.single x₀ r₀))
            rw [MonoidAlgebra.mapDomainBialgHom_comp]
            rfl }
      (MonoidAlgebra.single n c) (MonoidAlgebra.single m d) =
      (c * d) • MonoidAlgebra.single (act n m) (1 : R) := by
  rw [MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply]
  let fn : M →* M :=
    { toFun := act n, map_one' := map_one (act n), map_mul' := map_mul (act n) }
  change c • MonoidAlgebra.mapDomainBialgHom R fn (MonoidAlgebra.single m d) = _
  rw [MonoidAlgebra.mapDomainBialgHom_single]
  have h1 : MonoidAlgebra.single (fn m) d = d • MonoidAlgebra.single (act n m) (1 : R) := by
    change MonoidAlgebra.single (act n m) d = _
    simp [MonoidAlgebra.smul_single]
  rw [h1, smul_smul]

/-- Matched pair on group/monoid bialgebras `(MonoidAlgebra R M, MonoidAlgebra R N)` induced by a
monoid homomorphism action `act : N →* Monoid.End M` (giving a semidirect smash bialgebra with
trivial right action). -/
@[expose] noncomputable def ofMonoidHomAction {R M N : Type*} [CommSemiring R] [Monoid M]
    [Monoid N] (act : N →* Monoid.End M) :
    MatchedPair R (MonoidAlgebra R M) (MonoidAlgebra R N) where
  leftAct := (MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N
    { toFun := fun k ↦ (MonoidAlgebra.mapDomainBialgHom R
        { toFun := act k, map_one' := map_one (act k), map_mul' := map_mul (act k) }).toLinearMap
      map_one' := LinearMap.ext fun x ↦ MonoidAlgebra.induction_linear x (by simp)
        (fun a b ha hb ↦ by simp only [map_add, ha, hb])
        fun x₀ r₀ ↦ by
          rw [map_one]
          change MonoidAlgebra.mapDomainBialgHom R (MonoidHom.id M)
            (MonoidAlgebra.single x₀ r₀) = MonoidAlgebra.single x₀ r₀
          rw [MonoidAlgebra.mapDomainBialgHom_id]
          rfl
      map_mul' := fun n₁ n₂ ↦ LinearMap.ext fun x ↦ MonoidAlgebra.induction_linear x (by simp)
        (fun a b ha hb ↦ by simp only [map_add, ha, hb])
        fun x₀ r₀ ↦ by
          rw [map_mul, mul_apply_eq_comp]
          let f₁ : M →* M :=
            { toFun := act n₁, map_one' := map_one (act n₁), map_mul' := map_mul (act n₁) }
          let f₂ : M →* M :=
            { toFun := act n₂, map_one' := map_one (act n₂), map_mul' := map_mul (act n₂) }
          change MonoidAlgebra.mapDomainBialgHom R (f₁.comp f₂) (MonoidAlgebra.single x₀ r₀) =
            MonoidAlgebra.mapDomainBialgHom R f₁
              (MonoidAlgebra.mapDomainBialgHom R f₂ (MonoidAlgebra.single x₀ r₀))
          rw [MonoidAlgebra.mapDomainBialgHom_comp]
          rfl }).toLinearMap
  rightAct := (MatchedPair.trivial R (MonoidAlgebra R M) (MonoidAlgebra R N)).rightAct
  one_leftAct a := by
    change (MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N _ 1) a = a
    simp
  mul_leftAct u v a := by
    change (MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N _ (u * v)) a =
      (MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N _ u)
        ((MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N _ v) a)
    simp [mul_apply_eq_comp]
  rightAct_one u := (MatchedPair.trivial R _ _).rightAct_one u
  rightAct_mul u a b := (MatchedPair.trivial R _ _).rightAct_mul u a b
  counit_leftAct u a := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
    | single n c =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
      | single m d =>
        change Coalgebra.counit (R := R)
          (MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N _
            (MonoidAlgebra.single n c) (MonoidAlgebra.single m d)) = _
        rw [monoidActionLift_single]
        simp only [map_smul, MonoidAlgebra.counit_single, CommSemiring.counit_apply,
          smul_eq_mul, mul_one]
  comul_leftAct := _root_.TensorProduct.ext' fun u a ↦ by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.comp_apply] at hx hy ⊢
      rw [hx, hy]
    | single n c =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.comp_apply] at hx hy ⊢
        rw [hx, hy]
      | single m d =>
        simp only [LinearMap.comp_apply, _root_.TensorProduct.lift.tmul,
          AlgHom.toLinearMap_apply, monoidActionLift_single, map_smul, single_one_comul,
          single_single_comul_tmul, _root_.TensorProduct.map_tmul, one_mul, one_smul,
          _root_.TensorProduct.smul_tmul']
  counit_rightAct u a := (MatchedPair.trivial R _ _).counit_rightAct u a
  comul_rightAct := (MatchedPair.trivial R _ _).comul_rightAct
  leftAct_one u := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
    | single n c =>
      change MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N _
        (MonoidAlgebra.single n c) (MonoidAlgebra.single 1 1) = _
      rw [monoidActionLift_single, map_one, mul_one, MonoidAlgebra.counit_single,
        CommSemiring.counit_apply, ← MonoidAlgebra.one_def]
  one_rightAct a := (MatchedPair.trivial R _ _).one_rightAct a
  mp1 u a b := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.add_tmul] at hx hy ⊢
      rw [hx, hy]
    | single n c =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [add_mul, map_add, _root_.TensorProduct.tmul_add] at hx hy ⊢
        rw [hx, hy]
      | single m d =>
        rw [single_single_comul_tmul]
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy =>
          simp only [mul_add, map_add, mp1Map_tmul] at hx hy ⊢
          rw [hx, hy]
        | single k e =>
          simp only [AlgHom.toLinearMap_apply, MonoidAlgebra.single_mul_single,
            monoidActionLift_single, mp1Map_tmul, trivial_rightAct, MonoidAlgebra.counit_single,
            CommSemiring.counit_apply, one_mul, map_smul, LinearMap.smul_apply, map_mul,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_one]
          ring_nf
  mp2 u v a := by
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [mul_add, map_add, _root_.TensorProduct.add_tmul]
      have hx' := hx
      have hy' := hy
      simp only [LinearMap.add_apply] at hx' hy' ⊢
      rw [hx', hy']
    | single n c =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, _root_.TensorProduct.tmul_add] at hx hy ⊢
        rw [hx, hy]
      | single m d =>
        simp only [single_single_comul_tmul, mp2Map_tmul, trivial_rightAct,
          AlgHom.toLinearMap_apply, monoidActionLift_single, MonoidAlgebra.counit_single,
          CommSemiring.counit_apply, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_smul, mul_one]
        have hc : MonoidAlgebra.single n c = c • MonoidAlgebra.single n (1 : R) := by
          simp [MonoidAlgebra.smul_single]
        rw [hc, Algebra.mul_smul_comm, smul_smul, mul_comm, one_mul]
  mp3 u a := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [_root_.TensorProduct.add_tmul, map_add] at hx hy ⊢
      rw [hx, hy]
    | single n c =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [_root_.TensorProduct.tmul_add, map_add] at hx hy ⊢
        rw [hx, hy]
      | single m d =>
        simp only [single_single_comul_tmul, _root_.TensorProduct.comm_tmul, mp3Map_tmul,
          trivial_rightAct, MonoidAlgebra.counit_single, CommSemiring.counit_apply,
          AlgHom.toLinearMap_apply, monoidActionLift_single, _root_.TensorProduct.smul_tmul',
          _root_.TensorProduct.tmul_smul, mul_one, one_smul]
        have hc : MonoidAlgebra.single n c = c • MonoidAlgebra.single n (1 : R) := by
          simp [MonoidAlgebra.smul_single]
        rw [hc, smul_smul, mul_comm]

/-- Evaluation of `ofMonoidHomAction act` left action on `single n c` and `single m d`. -/
@[simp, grind =]
theorem ofMonoidHomAction_leftAct_single {R M N : Type*} [CommSemiring R] [Monoid M] [Monoid N]
    (act : N →* Monoid.End M) (n : N) (c : R) (m : M) (d : R) :
    (ofMonoidHomAction act).leftAct (MonoidAlgebra.single n c) (MonoidAlgebra.single m d) =
      (c * d) • MonoidAlgebra.single (act n m) (1 : R) := by
  change (MonoidAlgebra.lift R (Module.End R (MonoidAlgebra R M)) N _
    (MonoidAlgebra.single n c)) (MonoidAlgebra.single m d) = _
  exact monoidActionLift_single act n c m d

/-- Right action of `ofMonoidHomAction act` is trivial (`ε(a) • u`). -/
@[simp, grind =]
theorem ofMonoidHomAction_rightAct {R M N : Type*} [CommSemiring R] [Monoid M] [Monoid N]
    (act : N →* Monoid.End M) (u : MonoidAlgebra R N) (a : MonoidAlgebra R M) :
    (ofMonoidHomAction act).rightAct u a = Coalgebra.counit (R := R) a • u := rfl

end MonoidAction

end MatchedPair

section NegativeWitness

/-- For any nontrivial $R$-bialgebra `A`, the zero bilinear maps `(0, 0)` never form a matched
pair on `(A, H)`. -/
theorem not_isMatchedPair_zero {R : Type u} {A : Type v} {H : Type w} [CommSemiring R]
    [Semiring A] [Nontrivial A] [Bialgebra R A] [Semiring H] [Bialgebra R H] :
    ¬ IsMatchedPair (0 : H →ₗ[R] A →ₗ[R] A) (0 : H →ₗ[R] A →ₗ[R] H) := fun h ↦ by
  have h1 := h.1 (1 : A)
  simp only [LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- Concrete `[Nontrivial]` negative witness: `(0, 0)` on `ℚ` fails `IsMatchedPair`. -/
theorem exists_not_isMatchedPair :
    ∃ (l : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) (r : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ), ¬ IsMatchedPair l r :=
  ⟨0, 0, not_isMatchedPair_zero⟩

end NegativeWitness

end Bialgebra
