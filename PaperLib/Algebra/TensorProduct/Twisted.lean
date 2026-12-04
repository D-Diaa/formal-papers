module

public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Twisted Tensor Products of Associative Algebras

Given associative unital $k$-algebras $A$ and $B$ over a commutative semiring $k$, a $k$-linear map
$R : B \otimes_k A \to A \otimes_k B$ is a **twisting map** (`Algebra.IsTwistingMap`) if it fixes
both units and respects multiplication in both factors. Every twisting map equips $A \otimes_k B$
with an associative unital $k$-algebra structure (`Algebra.TwistedTensorProduct`), denoted
$A \otimes_R B$, with multiplication $(a \otimes b)(a' \otimes b') = a a'_R \otimes b_R b'$.

## Main declarations

- `Algebra.IsTwistingMap`: predicate characterizing twisting maps
  $R : B \otimes_k A \to A \otimes_k B$.
- `Algebra.TwistedTensorProduct.mulMap`: explicit $k$-linear multiplication map on $A \otimes_k B$.
- `Algebra.TwistedTensorProduct`: carrier structure of $A \otimes_R B$ with `Semiring`, `Ring`,
  and `Algebra k` instances.
- `Algebra.TwistedTensorProduct.includeLeft`, `Algebra.TwistedTensorProduct.includeRight`:
  canonical factor algebra homomorphisms into $A \otimes_R B$.
- `Algebra.TwistedTensorProduct.lift`, `Algebra.TwistedTensorProduct.liftEquiv`: universal
  property of $A \otimes_R B$.
- `Algebra.flip_isTwistingMap`, `Algebra.TwistedTensorProduct.flipAlgEquiv`: the tensor flip is a
  twisting map recovering the ordinary tensor product algebra $A \otimes_k B$.
-/

@[expose] public section

open scoped TensorProduct

namespace Algebra

section IsTwistingMap

variable (k A B : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- A $k$-linear map $R : B \otimes_k A \to A \otimes_k B$ is a **twisting map** between
associative unital $k$-algebras $A$ and $B$ if it satisfies the unit laws
$R(1_B \otimes a) = a \otimes 1_B$, $R(b \otimes 1_A) = 1_A \otimes b$ and the multiplication
compatibility laws with $\mu_A$ and $\mu_B$. -/
structure IsTwistingMap (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) : Prop where
  /-- Left unit law: $R(1_B \otimes a) = a \otimes 1_B$. -/
  map_one_tmul : ∀ a : A, R ((1 : B) ⊗ₜ[k] a) = a ⊗ₜ[k] (1 : B)
  /-- Right unit law: $R(b \otimes 1_A) = 1_A \otimes b$. -/
  map_tmul_one : ∀ b : B, R (b ⊗ₜ[k] (1 : A)) = (1 : A) ⊗ₜ[k] b
  /-- Compatibility with multiplication in $A$:
  $R \circ (\mathrm{id}_B \otimes \mu_A) = (\mu_A \otimes \mathrm{id}_B) \circ
  (\mathrm{id}_A \otimes R) \circ (R \otimes \mathrm{id}_A)$. -/
  comp_lTensor_mul :
    R ∘ₗ (LinearMap.mul' k A).lTensor B =
      (LinearMap.mul' k A).rTensor B ∘ₗ
        (_root_.TensorProduct.assoc k A A B).symm.toLinearMap ∘ₗ
        R.lTensor A ∘ₗ
        (_root_.TensorProduct.assoc k A B A).toLinearMap ∘ₗ
        R.rTensor A ∘ₗ
        (_root_.TensorProduct.assoc k B A A).symm.toLinearMap
  /-- Compatibility with multiplication in $B$:
  $R \circ (\mu_B \otimes \mathrm{id}_A) = (\mathrm{id}_A \otimes \mu_B) \circ
  (R \otimes \mathrm{id}_B) \circ (\mathrm{id}_B \otimes R)$. -/
  comp_rTensor_mul :
    R ∘ₗ (LinearMap.mul' k B).rTensor A =
      (LinearMap.mul' k B).lTensor A ∘ₗ
        (_root_.TensorProduct.assoc k A B B).toLinearMap ∘ₗ
        R.rTensor B ∘ₗ
        (_root_.TensorProduct.assoc k B A B).symm.toLinearMap ∘ₗ
        R.lTensor B ∘ₗ
        (_root_.TensorProduct.assoc k B B A).toLinearMap

/-- The canonical tensor flip $b \otimes a \mapsto a \otimes b$ is a twisting map. -/
theorem flip_isTwistingMap :
    IsTwistingMap k A B (_root_.TensorProduct.comm k B A).toLinearMap where
  map_one_tmul _ := rfl
  map_tmul_one _ := rfl
  comp_lTensor_mul := by
    apply _root_.TensorProduct.ext_threefold'
    intro b a a'
    rfl
  comp_rTensor_mul := by
    apply _root_.TensorProduct.ext_threefold
    intro b b' a
    rfl

end IsTwistingMap

section TwistedTensorProduct

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- Carrier type of the **twisted tensor product** $A \otimes_R B$ afforded by a twisting map
$R : B \otimes_k A \to A \otimes_k B$. -/
@[ext]
structure TwistedTensorProduct {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : IsTwistingMap k A B R) where
  /-- The underlying tensor in $A \otimes_k B$. -/
  toTensor : A ⊗[k] B

namespace TwistedTensorProduct

/-- Left multiplication by $a \in A$ on the first factor of $A \otimes_k B$. -/
private def mulLeftA (a : A) : A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  (LinearMap.mulLeft k a).rTensor B

/-- Right multiplication by $b \in B$ on the second factor of $A \otimes_k B$. -/
private def mulRightB (b : B) : A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  (LinearMap.mulRight k b).lTensor A

private lemma mulLeftA_tmul (a a' : A) (b : B) :
    mulLeftA (k := k) (B := B) a (a' ⊗ₜ[k] b) = (a * a') ⊗ₜ[k] b := rfl

private lemma mulRightB_tmul (a : A) (b b' : B) :
    mulRightB (k := k) (A := A) b' (a ⊗ₜ[k] b) = a ⊗ₜ[k] (b * b') := rfl

private lemma mulLeftA_one : mulLeftA (k := k) (B := B) (1 : A) = LinearMap.id := by
  apply _root_.TensorProduct.ext'
  intro a b
  simp [mulLeftA_tmul]

private lemma mulRightB_one : mulRightB (k := k) (A := A) (1 : B) = LinearMap.id := by
  apply _root_.TensorProduct.ext'
  intro a b
  simp [mulRightB_tmul]

private lemma mulLeftA_mul (a₁ a₂ : A) (z : A ⊗[k] B) :
    mulLeftA (k := k) a₁ (mulLeftA (k := k) a₂ z) = mulLeftA (k := k) (a₁ * a₂) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => simp [mulLeftA_tmul, mul_assoc]
  | add x y hx hy => simp [hx, hy]

private lemma mulRightB_mul (b₁ b₂ : B) (z : A ⊗[k] B) :
    mulRightB (k := k) b₂ (mulRightB (k := k) b₁ z) = mulRightB (k := k) (b₁ * b₂) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => simp [mulRightB_tmul, mul_assoc]
  | add x y hx hy => simp [hx, hy]

private lemma mulLeftA_mulRightB_comm (a : A) (b : B) (z : A ⊗[k] B) :
    mulLeftA (k := k) a (mulRightB (k := k) b z) =
      mulRightB (k := k) b (mulLeftA (k := k) a z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a' b' => rfl
  | add x y hx hy => simp [hx, hy]

/-- Auxiliary map $x \otimes y \mapsto (x \cdot -) \otimes \mathrm{id}_B (R(y \otimes a'))$
used to express the twisted multiplication on $(A \otimes_k B) \otimes_k A$. -/
private def twistRight (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (a' : A) : A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  (LinearMap.mul' k A).rTensor B ∘ₗ
    (_root_.TensorProduct.assoc k A A B).symm.toLinearMap ∘ₗ
    R.lTensor A ∘ₗ
    (_root_.TensorProduct.assoc k A B A).toLinearMap ∘ₗ
    (_root_.TensorProduct.mk k (A ⊗[k] B) A).flip a'

/-- Auxiliary map $x \otimes y \mapsto \mathrm{id}_A \otimes (- \cdot y) (R(b \otimes x))$
used to express the twisted multiplication on $B \otimes_k (A \otimes_k B)$. -/
private def twistLeft (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (b : B) : A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  (LinearMap.mul' k B).lTensor A ∘ₗ
    (_root_.TensorProduct.assoc k A B B).toLinearMap ∘ₗ
    R.rTensor B ∘ₗ
    (_root_.TensorProduct.assoc k B A B).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.mk k B (A ⊗[k] B) b

private lemma twistRight_tmul (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (a a' : A) (b : B) :
    twistRight R a' (a ⊗ₜ[k] b) = mulLeftA (k := k) a (R (b ⊗ₜ[k] a')) := by
  change ((LinearMap.mul' k A).rTensor B ∘ₗ
      (_root_.TensorProduct.assoc k A A B).symm.toLinearMap) (a ⊗ₜ[k] R (b ⊗ₜ[k] a')) = _
  induction R (b ⊗ₜ[k] a') using _root_.TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp [_root_.TensorProduct.tmul_add, map_add, hu, hv]

private lemma twistLeft_tmul (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (b : B) (a' : A) (b' : B) :
    twistLeft R b (a' ⊗ₜ[k] b') = mulRightB (k := k) b' (R (b ⊗ₜ[k] a')) := by
  change ((LinearMap.mul' k B).lTensor A ∘ₗ
      (_root_.TensorProduct.assoc k A B B).toLinearMap) (R (b ⊗ₜ[k] a') ⊗ₜ[k] b') = _
  induction R (b ⊗ₜ[k] a') using _root_.TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]

private lemma twistRight_comp_R {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : IsTwistingMap k A B R)
    (b : B) (a a' : A) :
    twistRight R a' (R (b ⊗ₜ[k] a)) = R (b ⊗ₜ[k] (a * a')) :=
  (LinearMap.congr_fun hR.comp_lTensor_mul (b ⊗ₜ[k] (a ⊗ₜ[k] a'))).symm

private lemma twistLeft_comp_R {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : IsTwistingMap k A B R)
    (b b' : B) (a : A) :
    twistLeft R b (R (b' ⊗ₜ[k] a)) = R ((b * b') ⊗ₜ[k] a) :=
  (LinearMap.congr_fun hR.comp_rTensor_mul ((b ⊗ₜ[k] b') ⊗ₜ[k] a)).symm

/-- Explicit $k$-linear multiplication map
$(\mu_A \otimes \mu_B) \circ (\mathrm{id}_A \otimes R \otimes \mathrm{id}_B)$ on $A \otimes_k B$
associated to a linear map $R : B \otimes_k A \to A \otimes_k B$. -/
def mulMap (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) :
    (A ⊗[k] B) ⊗[k] (A ⊗[k] B) →ₗ[k] A ⊗[k] B :=
  _root_.TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k B) ∘ₗ
    (_root_.TensorProduct.assoc k (A ⊗[k] A) B B).toLinearMap ∘ₗ
    ((_root_.TensorProduct.assoc k A A B).symm.toLinearMap).rTensor B ∘ₗ
    (R.lTensor A).rTensor B ∘ₗ
    ((_root_.TensorProduct.assoc k A B A).toLinearMap).rTensor B ∘ₗ
    (_root_.TensorProduct.assoc k (A ⊗[k] B) A B).symm.toLinearMap

/-- Action of `mulMap R` on pure tensors in terms of `R` and factor multiplications. -/
theorem mulMap_tmul_tmul (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (a a' : A) (b b' : B) :
    mulMap R ((a ⊗ₜ[k] b) ⊗ₜ[k] (a' ⊗ₜ[k] b')) =
      ((LinearMap.mulLeft k a).rTensor B)
        (((LinearMap.mulRight k b').lTensor A) (R (b ⊗ₜ[k] a'))) := by
  change (_root_.TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k B) ∘ₗ
      (_root_.TensorProduct.assoc k (A ⊗[k] A) B B).toLinearMap ∘ₗ
      ((_root_.TensorProduct.assoc k A A B).symm.toLinearMap).rTensor B)
    ((a ⊗ₜ[k] R (b ⊗ₜ[k] a')) ⊗ₜ[k] b') = _
  induction R (b ⊗ₜ[k] a') using _root_.TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv =>
    simp [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add, hu, hv]

private lemma mulMap_left_eq_twistRight (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (z : A ⊗[k] B)
    (a' : A) (b' : B) :
    mulMap R (z ⊗ₜ[k] (a' ⊗ₜ[k] b')) = mulRightB (k := k) b' (twistRight R a' z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    rw [mulMap_tmul_tmul, twistRight_tmul]
    exact mulLeftA_mulRightB_comm a b' (R (b ⊗ₜ[k] a'))
  | add x y hx hy => simp [_root_.TensorProduct.add_tmul, map_add, hx, hy]

private lemma mulMap_right_eq_twistLeft (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (a : A) (b : B)
    (z : A ⊗[k] B) :
    mulMap R ((a ⊗ₜ[k] b) ⊗ₜ[k] z) = mulLeftA (k := k) a (twistLeft R b z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a' b' => rw [mulMap_tmul_tmul, twistLeft_tmul]; rfl
  | add x y hx hy => simp [_root_.TensorProduct.tmul_add, map_add, hx, hy]

private def twistMid (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (w : A ⊗[k] B) : A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun x y ↦ mulLeftA (k := k) x (twistLeft R y w))
    (fun x₁ x₂ y ↦ by
      change ((LinearMap.mulLeft k (x₁ + x₂)).rTensor B) _ =
        ((LinearMap.mulLeft k x₁).rTensor B) _ + ((LinearMap.mulLeft k x₂).rTensor B) _
      induction twistLeft R y w using _root_.TensorProduct.inductionOn with
      | tmul u v => simp [add_mul, _root_.TensorProduct.add_tmul]
      | add p q hp hq => simp [map_add, hp, hq]; abel)
    (fun c x y ↦ by
      change ((LinearMap.mulLeft k (c • x)).rTensor B) _ =
        c • ((LinearMap.mulLeft k x).rTensor B) _
      induction twistLeft R y w using _root_.TensorProduct.inductionOn with
      | tmul u v => simp [_root_.TensorProduct.smul_tmul']
      | add p q hp hq => simp [map_add, smul_add, hp, hq])
    (fun x y₁ y₂ ↦ by
      have hadd : twistLeft R (y₁ + y₂) w = twistLeft R y₁ w + twistLeft R y₂ w := by
        induction w using _root_.TensorProduct.inductionOn with
        | tmul u v => simp [twistLeft_tmul, _root_.TensorProduct.add_tmul, map_add]
        | add p q hp hq => simp [map_add, hp, hq]; abel
      rw [hadd, map_add])
    (fun c x y ↦ by
      have hsmul : twistLeft R (c • y) w = c • twistLeft R y w := by
        induction w using _root_.TensorProduct.inductionOn with
        | tmul u v =>
          rw [twistLeft_tmul, twistLeft_tmul, ← _root_.TensorProduct.smul_tmul', map_smul, map_smul]
        | add p q hp hq => simp [map_add, smul_add, hp, hq]
      rw [hsmul, map_smul])

private lemma twistMid_tmul (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) (w : A ⊗[k] B) (x : A) (y : B) :
    twistMid R w (x ⊗ₜ[k] y) = mulLeftA (k := k) x (twistLeft R y w) := rfl

private lemma mulMap_assoc {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : IsTwistingMap k A B R)
    (x y z : A ⊗[k] B) :
    mulMap R (mulMap R (x ⊗ₜ[k] y) ⊗ₜ[k] z) = mulMap R (x ⊗ₜ[k] mulMap R (y ⊗ₜ[k] z)) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp [_root_.TensorProduct.add_tmul, map_add, hx₁, hx₂]
  | tmul a₁ b₁ =>
    induction y using _root_.TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      simp [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add, hy₁, hy₂]
    | tmul a₂ b₂ =>
      induction z using _root_.TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ => simp [_root_.TensorProduct.tmul_add, map_add, hz₁, hz₂]
      | tmul a₃ b₃ =>
        rw [mulMap_left_eq_twistRight, mulMap_tmul_tmul R a₁ a₂ b₁ b₂,
          mulMap_right_eq_twistLeft, mulMap_tmul_tmul R a₂ a₃ b₂ b₃]
        change mulRightB b₃ (twistRight R a₃ (mulLeftA a₁ (mulRightB b₂ (R (b₁ ⊗ₜ[k] a₂))))) =
          mulLeftA a₁ (twistLeft R b₁ (mulLeftA a₂ (mulRightB b₃ (R (b₂ ⊗ₜ[k] a₃)))))
        have hLHS : ∀ w : A ⊗[k] B,
            twistRight R a₃ (mulLeftA (k := k) a₁ (mulRightB (k := k) b₂ w)) =
              mulLeftA (k := k) a₁ (twistMid R (R (b₂ ⊗ₜ[k] a₃)) w) := by
          intro w
          induction w using _root_.TensorProduct.inductionOn with
          | add p q hp hq => simp [map_add, hp, hq]
          | tmul x y =>
            simp only [mulRightB_tmul, mulLeftA_tmul, twistRight_tmul, twistMid_tmul]
            rw [← twistLeft_comp_R hR y b₂ a₃, ← mulLeftA_mul]
        rw [hLHS (R (b₁ ⊗ₜ[k] a₂)), ← mulLeftA_mulRightB_comm]
        congr 1
        have hEq : ∀ w₂ : A ⊗[k] B,
            mulRightB (k := k) b₃ (twistMid R w₂ (R (b₁ ⊗ₜ[k] a₂))) =
              twistLeft R b₁ (mulLeftA (k := k) a₂ (mulRightB (k := k) b₃ w₂)) := by
          intro w₂
          induction w₂ using _root_.TensorProduct.inductionOn with
          | add p q hp hq =>
            simp only [map_add] at hp hq ⊢
            rw [← hp, ← hq, ← map_add]
            congr 1
            induction R (b₁ ⊗ₜ[k] a₂) using _root_.TensorProduct.inductionOn with
            | add u v hu hv => simp [map_add, hu, hv]; abel
            | tmul x y => simp [twistMid_tmul]
          | tmul u v =>
            simp only [mulRightB_tmul, mulLeftA_tmul, twistLeft_tmul]
            rw [← twistRight_comp_R hR b₁ a₂ u]
            induction R (b₁ ⊗ₜ[k] a₂) using _root_.TensorProduct.inductionOn with
            | add p q hp hq => simp [map_add, hp, hq]
            | tmul x y =>
              simp only [twistMid_tmul, twistLeft_tmul, twistRight_tmul]
              rw [← mulLeftA_mulRightB_comm, mulRightB_mul, mulLeftA_mulRightB_comm]
        exact hEq (R (b₂ ⊗ₜ[k] a₃))

private lemma mulMap_one_left {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : IsTwistingMap k A B R)
    (z : A ⊗[k] B) : mulMap R (((1 : A) ⊗ₜ[k] (1 : B)) ⊗ₜ[k] z) = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    rw [mulMap_tmul_tmul, hR.map_one_tmul]
    simp
  | add x y hx hy => simp [_root_.TensorProduct.tmul_add, map_add, hx, hy]

private lemma mulMap_one_right {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : IsTwistingMap k A B R)
    (z : A ⊗[k] B) : mulMap R (z ⊗ₜ[k] ((1 : A) ⊗ₜ[k] (1 : B))) = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    rw [mulMap_tmul_tmul, hR.map_tmul_one]
    simp
  | add x y hx hy => simp [_root_.TensorProduct.add_tmul, map_add, hx, hy]

section Semiring

variable {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} {hR : IsTwistingMap k A B R}

/-- Additive commutative monoid structure on `TwistedTensorProduct hR`. -/
instance instAddCommMonoid : AddCommMonoid (TwistedTensorProduct hR) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toTensor⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  add_comm x y := by ext; exact add_comm _ _

/-- $k$-module structure on `TwistedTensorProduct hR`. -/
instance instModule : Module k (TwistedTensorProduct hR) where
  smul c x := ⟨c • x.toTensor⟩
  one_smul x := by ext; exact one_smul _ _
  mul_smul c d x := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c x y := by ext; exact smul_add _ _ _
  add_smul c d x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

/-- Canonical $k$-linear equivalence `TwistedTensorProduct hR ≃ₗ[k] A ⊗[k] B`. -/
def toTensorLinearEquiv (hR : IsTwistingMap k A B R) :
    TwistedTensorProduct hR ≃ₗ[k] A ⊗[k] B where
  toFun := toTensor
  invFun := TwistedTensorProduct.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding equation for `toTensorLinearEquiv`. -/
theorem toTensorLinearEquiv_apply (x : TwistedTensorProduct hR) :
    toTensorLinearEquiv hR x = x.toTensor := rfl

/-- Inverse evaluation of `toTensorLinearEquiv`. -/
@[simp, grind =]
theorem toTensorLinearEquiv_symm_apply (z : A ⊗[k] B) :
    (toTensorLinearEquiv hR).symm z = ⟨z⟩ := rfl

/-- Pure twisted tensor $a \otimes_R b \in A \otimes_R B$. -/
def tmul (hR : IsTwistingMap k A B R) (a : A) (b : B) : TwistedTensorProduct hR :=
  ⟨a ⊗ₜ[k] b⟩

/-- Underlying tensor of `tmul hR a b`. -/
@[simp, grind =]
theorem toTensor_tmul (a : A) (b : B) : (tmul hR a b).toTensor = a ⊗ₜ[k] b := rfl

/-- Pure-tensor induction principle on `TwistedTensorProduct hR`. -/
@[elab_as_elim]
theorem inductionOn {motive : TwistedTensorProduct hR → Prop} (x : TwistedTensorProduct hR)
    (tmul : ∀ a b, motive (tmul hR a b))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive x := by
  rcases x with ⟨z⟩
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => exact tmul a b
  | add u v hu hv => exact add ⟨u⟩ ⟨v⟩ hu hv

/-- Associative unital semiring structure on `TwistedTensorProduct hR`. -/
instance instSemiring : Semiring (TwistedTensorProduct hR) where
  mul x y := ⟨mulMap R (x.toTensor ⊗ₜ[k] y.toTensor)⟩
  left_distrib x y z := by
    ext
    change mulMap R (x.toTensor ⊗ₜ[k] (y.toTensor + z.toTensor)) =
      mulMap R (x.toTensor ⊗ₜ[k] y.toTensor) + mulMap R (x.toTensor ⊗ₜ[k] z.toTensor)
    rw [_root_.TensorProduct.tmul_add, map_add]
  right_distrib x y z := by
    ext
    change mulMap R ((x.toTensor + y.toTensor) ⊗ₜ[k] z.toTensor) =
      mulMap R (x.toTensor ⊗ₜ[k] z.toTensor) + mulMap R (y.toTensor ⊗ₜ[k] z.toTensor)
    rw [_root_.TensorProduct.add_tmul, map_add]
  zero_mul x := by
    ext
    change mulMap R ((0 : A ⊗[k] B) ⊗ₜ[k] x.toTensor) = 0
    simp
  mul_zero x := by
    ext
    change mulMap R (x.toTensor ⊗ₜ[k] (0 : A ⊗[k] B)) = 0
    simp
  mul_assoc x y z := by
    ext
    exact mulMap_assoc hR x.toTensor y.toTensor z.toTensor
  one := ⟨(1 : A) ⊗ₜ[k] (1 : B)⟩
  one_mul x := by
    ext
    exact mulMap_one_left hR x.toTensor
  mul_one x := by
    ext
    exact mulMap_one_right hR x.toTensor

/-- Underlying tensor of a product in `TwistedTensorProduct hR`. -/
@[simp, grind =]
theorem toTensor_mul (x y : TwistedTensorProduct hR) :
    (x * y).toTensor = mulMap R (x.toTensor ⊗ₜ[k] y.toTensor) := rfl

/-- Underlying tensor of `1` in `TwistedTensorProduct hR`. -/
@[simp, grind =]
theorem toTensor_one : (1 : TwistedTensorProduct hR).toTensor = (1 : A) ⊗ₜ[k] (1 : B) := rfl

/-- Underlying tensor of `0` in `TwistedTensorProduct hR`. -/
@[simp, grind =]
theorem toTensor_zero : (0 : TwistedTensorProduct hR).toTensor = 0 := rfl

/-- Underlying tensor of a sum in `TwistedTensorProduct hR`. -/
@[simp, grind =]
theorem toTensor_add (x y : TwistedTensorProduct hR) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

/-- Underlying tensor of a scalar multiple in `TwistedTensorProduct hR`. -/
@[simp, grind =]
theorem toTensor_smul (c : k) (x : TwistedTensorProduct hR) :
    (c • x).toTensor = c • x.toTensor := rfl

/-- $k$-algebra structure on `TwistedTensorProduct hR`. -/
instance instAlgebra : Algebra k (TwistedTensorProduct hR) :=
  Algebra.ofModule
    (fun c x y ↦ by
      ext
      change mulMap R ((c • x.toTensor) ⊗ₜ[k] y.toTensor) =
        c • mulMap R (x.toTensor ⊗ₜ[k] y.toTensor)
      rw [← _root_.TensorProduct.smul_tmul', map_smul])
    (fun c x y ↦ by
      ext
      change mulMap R (x.toTensor ⊗ₜ[k] (c • y.toTensor)) =
        c • mulMap R (x.toTensor ⊗ₜ[k] y.toTensor)
      rw [_root_.TensorProduct.tmul_smul, map_smul])

/-- Underlying tensor of `algebraMap k (TwistedTensorProduct hR) c`. -/
@[simp, grind =]
theorem toTensor_algebraMap (c : k) :
    (algebraMap k (TwistedTensorProduct hR) c).toTensor = c • ((1 : A) ⊗ₜ[k] (1 : B)) := by
  rw [Algebra.algebraMap_eq_smul_one, toTensor_smul, toTensor_one]

/-- Multiplication of pure tensors in `TwistedTensorProduct hR`. -/
theorem tmul_mul_tmul (a a' : A) (b b' : B) :
    (tmul hR a b * tmul hR a' b').toTensor =
      ((LinearMap.mulLeft k a).rTensor B)
        (((LinearMap.mulRight k b').lTensor A) (R (b ⊗ₜ[k] a'))) :=
  mulMap_tmul_tmul R a a' b b'

/-- Pure tensor `tmul hR a b` factors as `(tmul hR a 1) * (tmul hR 1 b)`. -/
theorem tmul_eq_mul (a : A) (b : B) :
    tmul hR a b = tmul hR a 1 * tmul hR 1 b := by
  ext
  rw [toTensor_tmul, tmul_mul_tmul, hR.map_one_tmul]
  simp

/-- Canonical $k$-algebra inclusion $A \to A \otimes_R B$, $a \mapsto a \otimes_R 1_B$. -/
def includeLeft (hR : IsTwistingMap k A B R) : A →ₐ[k] TwistedTensorProduct hR where
  toFun a := tmul hR a 1
  map_one' := rfl
  map_mul' a a' := by
    ext
    rw [toTensor_tmul, tmul_mul_tmul, hR.map_one_tmul]
    simp
  map_zero' := by ext; simp
  map_add' a a' := by ext; simp [_root_.TensorProduct.add_tmul]
  commutes' c := by
    ext
    rw [toTensor_tmul, toTensor_algebraMap, Algebra.algebraMap_eq_smul_one,
      _root_.TensorProduct.smul_tmul']

/-- Canonical $k$-algebra inclusion $B \to A \otimes_R B$, $b \mapsto 1_A \otimes_R b$. -/
def includeRight (hR : IsTwistingMap k A B R) : B →ₐ[k] TwistedTensorProduct hR where
  toFun b := tmul hR 1 b
  map_one' := rfl
  map_mul' b b' := by
    ext
    rw [toTensor_tmul, tmul_mul_tmul, hR.map_tmul_one]
    simp
  map_zero' := by ext; simp
  map_add' b b' := by ext; simp [_root_.TensorProduct.tmul_add]
  commutes' c := by
    ext
    rw [toTensor_tmul, toTensor_algebraMap, Algebra.algebraMap_eq_smul_one,
      _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']

@[simp, grind =]
theorem includeLeft_apply (a : A) : includeLeft hR a = tmul hR a 1 := rfl

@[simp, grind =]
theorem includeRight_apply (b : B) : includeRight hR b = tmul hR 1 b := rfl

/-- Twisting commutation relation between `includeRight` and `includeLeft`. -/
theorem includeRight_mul_includeLeft (b : B) (a : A) :
    (includeRight hR b * includeLeft hR a).toTensor = R (b ⊗ₜ[k] a) := by
  rw [includeRight_apply, includeLeft_apply, tmul_mul_tmul]
  change mulLeftA (k := k) (1 : A) (mulRightB (k := k) (1 : B) (R (b ⊗ₜ[k] a))) = R (b ⊗ₜ[k] a)
  rw [mulRightB_one, mulLeftA_one]
  rfl

/-- Two $k$-algebra homomorphisms out of `TwistedTensorProduct hR` agree iff they agree on
`includeLeft hR` and `includeRight hR`. -/
theorem algHom_ext {X : Type*} [Semiring X] [Algebra k X]
    {f g : TwistedTensorProduct hR →ₐ[k] X}
    (hA : f.comp (includeLeft hR) = g.comp (includeLeft hR))
    (hB : f.comp (includeRight hR) = g.comp (includeRight hR)) : f = g := by
  ext x
  induction x using inductionOn with
  | add u v hu hv => simp [map_add, hu, hv]
  | tmul a b =>
    rw [tmul_eq_mul, map_mul, map_mul]
    have ha : f (includeLeft hR a) = g (includeLeft hR a) := AlgHom.congr_fun hA a
    have hb : f (includeRight hR b) = g (includeRight hR b) := AlgHom.congr_fun hB b
    simpa [includeLeft_apply, includeRight_apply] using congrArg₂ (· * ·) ha hb

/-- Universal property of `TwistedTensorProduct hR`: compatible algebra maps $f_A : A \to X$ and
$f_B : B \to X$ with $\mu_X \circ (f_B \otimes f_A) = \mu_X \circ (f_A \otimes f_B) \circ R$
lift uniquely to an algebra map $A \otimes_R B \to X$. -/
def lift {X : Type*} [Semiring X] [Algebra k X]
    (fA : A →ₐ[k] X) (fB : B →ₐ[k] X)
    (hcompat : LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fB.toLinearMap fA.toLinearMap =
      LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap ∘ₗ R) :
    TwistedTensorProduct hR →ₐ[k] X :=
  let φ : A ⊗[k] B →ₗ[k] X :=
    LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap
  { toFun := fun x ↦ φ x.toTensor
    map_one' := by simp [φ]
    map_zero' := by simp [φ]
    map_add' := fun x y ↦ by simp [φ]
    commutes' := fun c ↦ by
      rw [toTensor_algebraMap, map_smul]
      simp [φ, Algebra.algebraMap_eq_smul_one]
    map_mul' := fun x y ↦ by
      induction x using inductionOn with
      | add u v hu hv =>
        simp only [add_mul, toTensor_add, map_add] at hu hv ⊢
        rw [hu, hv]
      | tmul a b =>
        induction y using inductionOn with
        | add u v hu hv =>
          simp only [mul_add, toTensor_add, map_add] at hu hv ⊢
          rw [hu, hv]
        | tmul a' b' =>
          have hcomp : fB b * fA a' = φ (R (b ⊗ₜ[k] a')) :=
            LinearMap.congr_fun hcompat (b ⊗ₜ[k] a')
          change φ (tmul hR a b * tmul hR a' b').toTensor =
            (fA a * fB b) * (fA a' * fB b')
          rw [tmul_mul_tmul, mul_assoc, ← mul_assoc (fB b), hcomp]
          induction R (b ⊗ₜ[k] a') using _root_.TensorProduct.inductionOn with
          | add u v hu hv => simp only [map_add, mul_add, add_mul] at hu hv ⊢; rw [hu, hv]
          | tmul u v =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
              LinearMap.mulRight_apply, φ, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
              AlgHom.toLinearMap_apply, LinearMap.mul'_apply, map_mul]
            simp [mul_assoc] }

@[simp, grind =]
theorem lift_tmul {X : Type*} [Semiring X] [Algebra k X]
    (fA : A →ₐ[k] X) (fB : B →ₐ[k] X)
    (hcompat : LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fB.toLinearMap fA.toLinearMap =
      LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap ∘ₗ R)
    (a : A) (b : B) :
    lift (hR := hR) fA fB hcompat (tmul hR a b) = fA a * fB b := rfl

@[simp, grind =]
theorem lift_comp_includeLeft {X : Type*} [Semiring X] [Algebra k X]
    (fA : A →ₐ[k] X) (fB : B →ₐ[k] X)
    (hcompat : LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fB.toLinearMap fA.toLinearMap =
      LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap ∘ₗ R) :
    (lift (hR := hR) fA fB hcompat).comp (includeLeft hR) = fA := by
  ext a
  simp

@[simp, grind =]
theorem lift_comp_includeRight {X : Type*} [Semiring X] [Algebra k X]
    (fA : A →ₐ[k] X) (fB : B →ₐ[k] X)
    (hcompat : LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fB.toLinearMap fA.toLinearMap =
      LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap ∘ₗ R) :
    (lift (hR := hR) fA fB hcompat).comp (includeRight hR) = fB := by
  ext b
  simp

/-- Equivalence form of the universal property of `TwistedTensorProduct hR`. -/
def liftEquiv {X : Type*} [Semiring X] [Algebra k X] (hR : IsTwistingMap k A B R) :
    (TwistedTensorProduct hR →ₐ[k] X) ≃
      { fg : (A →ₐ[k] X) × (B →ₐ[k] X) //
        LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fg.2.toLinearMap fg.1.toLinearMap =
          LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fg.1.toLinearMap fg.2.toLinearMap ∘ₗ R }
    where
  toFun f :=
    ⟨(f.comp (includeLeft hR), f.comp (includeRight hR)), by
      apply _root_.TensorProduct.ext'
      intro b a
      change f (includeRight hR b) * f (includeLeft hR a) =
        (LinearMap.mul' k X ∘ₗ
          _root_.TensorProduct.map (f.comp (includeLeft hR)).toLinearMap
            (f.comp (includeRight hR)).toLinearMap) (R (b ⊗ₜ[k] a))
      rw [← map_mul]
      have hfactor : ∀ z : A ⊗[k] B,
          f ⟨z⟩ = (LinearMap.mul' k X ∘ₗ
            _root_.TensorProduct.map (f.comp (includeLeft hR)).toLinearMap
              (f.comp (includeRight hR)).toLinearMap) z := by
        intro z
        induction z using _root_.TensorProduct.inductionOn with
        | add u v hu hv =>
          change f (⟨u⟩ + ⟨v⟩) = _
          rw [map_add, map_add, hu, hv]
        | tmul x y =>
          change f (tmul hR x y) = f (includeLeft hR x) * f (includeRight hR y)
          rw [tmul_eq_mul, map_mul]
          rfl
      rw [← hfactor (R (b ⊗ₜ[k] a)), ← includeRight_mul_includeLeft (hR := hR) b a]⟩
  invFun fg := lift (hR := hR) fg.1.1 fg.1.2 fg.2
  left_inv f := algHom_ext (lift_comp_includeLeft _ _ _) (lift_comp_includeRight _ _ _)
  right_inv fg := by
    apply Subtype.ext
    ext x
    · exact AlgHom.congr_fun (lift_comp_includeLeft fg.1.1 fg.1.2 fg.2) x
    · exact AlgHom.congr_fun (lift_comp_includeRight fg.1.1 fg.1.2 fg.2) x

end Semiring

end TwistedTensorProduct

end TwistedTensorProduct

namespace TwistedTensorProduct

section Flip

variable (k A B : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- The twisted tensor product afforded by the tensor flip is canonically isomorphic as a
$k$-algebra to the ordinary tensor product algebra $A \otimes_k B$. -/
def flipAlgEquiv :
    TwistedTensorProduct (flip_isTwistingMap k A B) ≃ₐ[k] A ⊗[k] B :=
  AlgEquiv.ofLinearEquiv (toTensorLinearEquiv (flip_isTwistingMap k A B)) rfl
    fun x y ↦ by
    induction x using inductionOn with
    | add u v hu hv => simp [add_mul, hu, hv]
    | tmul a b =>
      induction y using inductionOn with
      | add u v hu hv => simp [mul_add, hu, hv]
      | tmul a' b' =>
        change (tmul (flip_isTwistingMap k A B) a b *
          tmul (flip_isTwistingMap k A B) a' b').toTensor =
          (a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b')
        rw [tmul_mul_tmul]
        simp [Algebra.TensorProduct.tmul_mul_tmul]

@[simp, grind =]
theorem flipAlgEquiv_tmul (a : A) (b : B) :
    flipAlgEquiv k A B
      (tmul (flip_isTwistingMap k A B) a b) = a ⊗ₜ[k] b := rfl

end Flip

section Ring

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} {hR : IsTwistingMap k A B R}

/-- Additive commutative group structure on `TwistedTensorProduct hR` over a commutative ring. -/
instance instAddCommGroup : AddCommGroup (TwistedTensorProduct hR) where
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.toTensor⟩
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.toTensor
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.toTensor
  neg_add_cancel x := by ext; exact neg_add_cancel _

/-- Associative unital ring structure on `TwistedTensorProduct hR` over a commutative ring. -/
instance instRing : Ring (TwistedTensorProduct hR) :=
  { instSemiring, instAddCommGroup with }

@[simp, grind =]
theorem toTensor_neg (x : TwistedTensorProduct hR) : (-x).toTensor = -x.toTensor := rfl

@[simp, grind =]
theorem toTensor_sub (x y : TwistedTensorProduct hR) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

end Ring

end TwistedTensorProduct

end Algebra
