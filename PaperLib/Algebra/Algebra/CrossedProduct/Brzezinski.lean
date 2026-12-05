module

public import PaperLib.Algebra.TensorProduct.Twisted

/-!
# Brzeziński Crossed Products of Associative Algebras

Given an associative unital $k$-algebra $A$ and a $k$-module $V$ with $1_V \in V$ over a
commutative semiring $k$, a **Brzeziński crossed product datum** $(1_V, R, \sigma)$
(`PaperLib.Algebra.IsBrzezinskiCrossedProduct`) equips $A \otimes_k V$ with an associative unital
$k$-algebra structure (`PaperLib.Algebra.BrzezinskiCrossedProduct`). Conversely, every associative
unital $k$-algebra $S$ equipped with a $k$-linear equivalence $S \simeq_k A \otimes_k V$ preserving
the unit and left $A$-action arises uniquely in this way, and every twisted tensor product
$A \otimes_R B$ is canonically a Brzeziński crossed product.

## Main declarations

- `PaperLib.Algebra.IsBrzezinskiCrossedProduct`,
  `PaperLib.Algebra.BrzezinskiCrossedProduct.mulMap`,
  `PaperLib.Algebra.BrzezinskiCrossedProduct`,
  `PaperLib.Algebra.BrzezinskiCrossedProduct.includeLeft`.
- `PaperLib.Algebra.BrzezinskiCrossedProduct.{extractedR, extractedSigma, equivOfLinearEquiv}`,
  `PaperLib.Algebra.BrzezinskiCrossedProduct.{extracted_isBrzezinskiCrossedProduct,
  extractedR_eq_of_mulMap, extractedSigma_eq_of_mulMap}`.
- `PaperLib.Algebra.TwistedTensorProduct.{brzezinskiSigma, toBrzezinskiAlgEquiv}`,
  `PaperLib.Algebra.IsTwistingMap.isBrzezinskiCrossedProduct`.
-/

public section

open scoped TensorProduct

namespace PaperLib.Algebra

section IsBrzezinskiCrossedProduct

variable (k A V : Type*) [CommSemiring k] [Semiring A] [_root_.Algebra k A]
  [AddCommMonoid V] [Module k V]

/-- A pair of $k$-linear maps $R : V \otimes_k A \to A \otimes_k V$ and
$\sigma : V \otimes_k V \to A \otimes_k V$ with $1_V \in V$ is a **Brzeziński crossed product
datum** if it satisfies the unit laws, $A$-multiplication compatibility, cocycle associativity,
and the twisted-cocycle condition. -/
structure IsBrzezinskiCrossedProduct (oneV : V)
    (R : V ⊗[k] A →ₗ[k] A ⊗[k] V) (σ : V ⊗[k] V →ₗ[k] A ⊗[k] V) : Prop where
  /-- Left unit law for $R$: $R(1_V \otimes a) = a \otimes 1_V$. -/
  map_one_tmul_left : ∀ a : A, R (oneV ⊗ₜ[k] a) = a ⊗ₜ[k] oneV
  /-- Right unit law for $R$: $R(v \otimes 1_A) = 1_A \otimes v$. -/
  map_tmul_one_right : ∀ v : V, R (v ⊗ₜ[k] (1 : A)) = (1 : A) ⊗ₜ[k] v
  /-- Left unit law for $\sigma$: $\sigma(1_V \otimes v) = 1_A \otimes v$. -/
  sigma_one_tmul : ∀ v : V, σ (oneV ⊗ₜ[k] v) = (1 : A) ⊗ₜ[k] v
  /-- Right unit law for $\sigma$: $\sigma(v \otimes 1_V) = 1_A \otimes v$. -/
  sigma_tmul_one : ∀ v : V, σ (v ⊗ₜ[k] oneV) = (1 : A) ⊗ₜ[k] v
  /-- Compatibility of $R$ with multiplication in $A$. -/
  comp_lTensor_mul :
    R ∘ₗ (LinearMap.mul' k A).lTensor V =
      (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
        R.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V A).toLinearMap ∘ₗ
        R.rTensor A ∘ₗ (_root_.TensorProduct.assoc k V A A).symm.toLinearMap
  /-- Cocycle associativity condition on $V \otimes_k (V \otimes_k V)$. -/
  cocycle_assoc :
    (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
      σ.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V V).toLinearMap ∘ₗ
      R.rTensor V ∘ₗ (_root_.TensorProduct.assoc k V A V).symm.toLinearMap ∘ₗ σ.lTensor V =
    (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
      σ.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V V).toLinearMap ∘ₗ
      σ.rTensor V ∘ₗ (_root_.TensorProduct.assoc k V V V).symm.toLinearMap
  /-- Twisted-cocycle compatibility condition on $V \otimes_k (V \otimes_k A)$. -/
  cocycle_twist :
    (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
      σ.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V V).toLinearMap ∘ₗ
      R.rTensor V ∘ₗ (_root_.TensorProduct.assoc k V A V).symm.toLinearMap ∘ₗ R.lTensor V =
    (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
      R.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V A).toLinearMap ∘ₗ
      σ.rTensor A ∘ₗ (_root_.TensorProduct.assoc k V V A).symm.toLinearMap

end IsBrzezinskiCrossedProduct

section BrzezinskiCrossedProduct

variable {k A V : Type*} [CommSemiring k] [Semiring A] [_root_.Algebra k A]
  [AddCommMonoid V] [Module k V]

/-- Carrier type of the **Brzeziński crossed product** $A \otimes_{R, \sigma} V$ afforded by a
crossed product datum $(1_V, R, \sigma)$. -/
@[ext]
structure BrzezinskiCrossedProduct {oneV : V} {R : V ⊗[k] A →ₗ[k] A ⊗[k] V}
    {σ : V ⊗[k] V →ₗ[k] A ⊗[k] V}
    (h : IsBrzezinskiCrossedProduct k A V oneV R σ) where
  /-- The underlying tensor in $A \otimes_k V$. -/
  toTensor : A ⊗[k] V

namespace BrzezinskiCrossedProduct

section Helpers
private def mulLeftA (a : A) : A ⊗[k] V →ₗ[k] A ⊗[k] V := (LinearMap.mulLeft k a).rTensor V

private lemma mulLeftA_tmul (a a' : A) (v : V) :
    mulLeftA (k := k) (V := V) a (a' ⊗ₜ[k] v) = (a * a') ⊗ₜ[k] v := rfl

private lemma mulLeftA_one : mulLeftA (k := k) (V := V) (1 : A) = LinearMap.id := by
  apply _root_.TensorProduct.ext'; intro a v; simp [mulLeftA_tmul]

private lemma mulLeftA_mul (a₁ a₂ : A) (z : A ⊗[k] V) :
    mulLeftA (k := k) a₁ (mulLeftA (k := k) a₂ z) = mulLeftA (k := k) (a₁ * a₂) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a v => simp [mulLeftA_tmul, mul_assoc]
  | add x y hx hy => simp [hx, hy]

private lemma mul'_rTensor_assoc_symm_tmul (a : A) (z : A ⊗[k] V) :
    ((LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap)
      (a ⊗ₜ[k] z) = mulLeftA (k := k) a z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x v => rfl
  | add u w hu hw => simp [_root_.TensorProduct.tmul_add, map_add, hu, hw]

private def twistRight (R : V ⊗[k] A →ₗ[k] A ⊗[k] V) (a' : A) : A ⊗[k] V →ₗ[k] A ⊗[k] V :=
  (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
    R.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V A).toLinearMap ∘ₗ
    (_root_.TensorProduct.mk k (A ⊗[k] V) A).flip a'

private def sigmaRight (σ : V ⊗[k] V →ₗ[k] A ⊗[k] V) (v' : V) : A ⊗[k] V →ₗ[k] A ⊗[k] V :=
  (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
    σ.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V V).toLinearMap ∘ₗ
    (_root_.TensorProduct.mk k (A ⊗[k] V) V).flip v'

private def leftActV (R : V ⊗[k] A →ₗ[k] A ⊗[k] V) (σ : V ⊗[k] V →ₗ[k] A ⊗[k] V) (v : V) :
    A ⊗[k] V →ₗ[k] A ⊗[k] V :=
  (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
    σ.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V V).toLinearMap ∘ₗ R.rTensor V ∘ₗ
    (_root_.TensorProduct.assoc k V A V).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.mk k V (A ⊗[k] V) v

private lemma twistRight_tmul (R : V ⊗[k] A →ₗ[k] A ⊗[k] V) (a a' : A) (v : V) :
    twistRight R a' (a ⊗ₜ[k] v) = mulLeftA (k := k) a (R (v ⊗ₜ[k] a')) :=
  mul'_rTensor_assoc_symm_tmul a (R (v ⊗ₜ[k] a'))

private lemma sigmaRight_tmul (σ : V ⊗[k] V →ₗ[k] A ⊗[k] V) (a : A) (v v' : V) :
    sigmaRight σ v' (a ⊗ₜ[k] v) = mulLeftA (k := k) a (σ (v ⊗ₜ[k] v')) :=
  mul'_rTensor_assoc_symm_tmul a (σ (v ⊗ₜ[k] v'))

private lemma leftActV_tmul (R : V ⊗[k] A →ₗ[k] A ⊗[k] V) (σ : V ⊗[k] V →ₗ[k] A ⊗[k] V)
    (v : V) (a' : A) (v' : V) :
    leftActV R σ v (a' ⊗ₜ[k] v') = sigmaRight σ v' (R (v ⊗ₜ[k] a')) := rfl

private lemma twistRight_mulLeftA (R : V ⊗[k] A →ₗ[k] A ⊗[k] V) (a a' : A) (z : A ⊗[k] V) :
    twistRight R a' (mulLeftA (k := k) a z) = mulLeftA (k := k) a (twistRight R a' z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x v => simp [mulLeftA_tmul, twistRight_tmul, mulLeftA_mul]
  | add u w hu hw => simp [map_add, hu, hw]

private lemma sigmaRight_mulLeftA (σ : V ⊗[k] V →ₗ[k] A ⊗[k] V) (a : A) (v' : V) (z : A ⊗[k] V) :
    sigmaRight σ v' (mulLeftA (k := k) a z) = mulLeftA (k := k) a (sigmaRight σ v' z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x v => simp [mulLeftA_tmul, sigmaRight_tmul, mulLeftA_mul]
  | add u w hu hw => simp [map_add, hu, hw]
end Helpers

/-- Explicit $k$-linear multiplication map
$(\mu_2 \otimes \mathrm{id}_V) \circ (\mathrm{id}_A \otimes \mathrm{id}_A \otimes \sigma) \circ
(\mathrm{id}_A \otimes R \otimes \mathrm{id}_V)$ on $A \otimes_k V$. -/
def mulMap (R : V ⊗[k] A →ₗ[k] A ⊗[k] V) (σ : V ⊗[k] V →ₗ[k] A ⊗[k] V) :
    (A ⊗[k] V) ⊗[k] (A ⊗[k] V) →ₗ[k] A ⊗[k] V :=
  (LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
    ((LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
      σ.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V V).toLinearMap).lTensor A ∘ₗ
    (_root_.TensorProduct.assoc k A (A ⊗[k] V) V).toLinearMap ∘ₗ
    (R.lTensor A).rTensor V ∘ₗ ((_root_.TensorProduct.assoc k A V A).toLinearMap).rTensor V ∘ₗ
    (_root_.TensorProduct.assoc k (A ⊗[k] V) A V).symm.toLinearMap

/-- Action of `mulMap R σ` on pure tensors in terms of `R`, `σ`, and multiplication in $A$. -/
theorem mulMap_tmul_tmul (R : V ⊗[k] A →ₗ[k] A ⊗[k] V) (σ : V ⊗[k] V →ₗ[k] A ⊗[k] V)
    (a a' : A) (v v' : V) :
    mulMap R σ ((a ⊗ₜ[k] v) ⊗ₜ[k] (a' ⊗ₜ[k] v')) =
      ((LinearMap.mulLeft k a).rTensor V)
        (((LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
          σ.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V V).toLinearMap)
          (R (v ⊗ₜ[k] a') ⊗ₜ[k] v')) :=
  mul'_rTensor_assoc_symm_tmul a (sigmaRight σ v' (R (v ⊗ₜ[k] a')))

section Assoc
variable {oneV : V} {R : V ⊗[k] A →ₗ[k] A ⊗[k] V} {σ : V ⊗[k] V →ₗ[k] A ⊗[k] V}
private lemma mulMap_left_eq (z : A ⊗[k] V) (a' : A) (v' : V) :
    mulMap R σ (z ⊗ₜ[k] (a' ⊗ₜ[k] v')) = sigmaRight σ v' (twistRight R a' z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a v => rw [mulMap_tmul_tmul, twistRight_tmul, sigmaRight_mulLeftA]; rfl
  | add x y hx hy => simp [_root_.TensorProduct.add_tmul, map_add, hx, hy]

private lemma mulMap_right_eq (a : A) (v : V) (z : A ⊗[k] V) :
    mulMap R σ ((a ⊗ₜ[k] v) ⊗ₜ[k] z) = mulLeftA (k := k) a (leftActV R σ v z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a' v' => rw [mulMap_tmul_tmul, leftActV_tmul]; rfl
  | add x y hx hy => simp [_root_.TensorProduct.tmul_add, map_add, hx, hy]

private lemma leftActV_mulLeftA (h : IsBrzezinskiCrossedProduct k A V oneV R σ)
    (v : V) (a : A) (z : A ⊗[k] V) :
    leftActV R σ v (mulLeftA (k := k) a z) = mulMap R σ (R (v ⊗ₜ[k] a) ⊗ₜ[k] z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul d e =>
    have hc : twistRight R d (R (v ⊗ₜ[k] a)) = R (v ⊗ₜ[k] (a * d)) :=
      (LinearMap.congr_fun h.comp_lTensor_mul (v ⊗ₜ[k] (a ⊗ₜ[k] d))).symm
    rw [mulLeftA_tmul, leftActV_tmul, mulMap_left_eq, hc]
  | add x y hx hy => simp [_root_.TensorProduct.tmul_add, map_add, hx, hy]

private lemma sigmaRight_leftActV (h : IsBrzezinskiCrossedProduct k A V oneV R σ)
    (v v' : V) (u : A ⊗[k] V) :
    sigmaRight σ v' (leftActV R σ v u) = leftActV R σ v (sigmaRight σ v' u) := by
  induction u using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul b w =>
    rw [leftActV_tmul, sigmaRight_tmul, leftActV_mulLeftA h]
    induction R (v ⊗ₜ[k] b) using _root_.TensorProduct.inductionOn with
    | add p q hp hq => simp [_root_.TensorProduct.add_tmul, map_add, hp, hq]
    | tmul c t =>
      have hca : leftActV R σ t (σ (w ⊗ₜ[k] v')) = sigmaRight σ v' (σ (t ⊗ₜ[k] w)) :=
        LinearMap.congr_fun h.cocycle_assoc (t ⊗ₜ[k] (w ⊗ₜ[k] v'))
      rw [sigmaRight_tmul, sigmaRight_mulLeftA, mulMap_right_eq, hca]

private lemma twistRight_sigmaRight (h : IsBrzezinskiCrossedProduct k A V oneV R σ)
    (a : A) (v : V) (w : A ⊗[k] V) :
    twistRight R a (sigmaRight σ v w) = mulMap R σ (w ⊗ₜ[k] R (v ⊗ₜ[k] a)) := by
  induction w using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp [_root_.TensorProduct.add_tmul, map_add, hx, hy]
  | tmul c t =>
    have hct : leftActV R σ t (R (v ⊗ₜ[k] a)) = twistRight R a (σ (t ⊗ₜ[k] v)) :=
      LinearMap.congr_fun h.cocycle_twist (t ⊗ₜ[k] (v ⊗ₜ[k] a))
    rw [sigmaRight_tmul, twistRight_mulLeftA, mulMap_right_eq, hct]

private lemma sigmaRight_mulMap (h : IsBrzezinskiCrossedProduct k A V oneV R σ)
    (v' : V) (w₁ w₂ : A ⊗[k] V) :
    sigmaRight σ v' (mulMap R σ (w₁ ⊗ₜ[k] w₂)) = mulMap R σ (w₁ ⊗ₜ[k] sigmaRight σ v' w₂) := by
  induction w₁ using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp [_root_.TensorProduct.add_tmul, map_add, hx, hy]
  | tmul c t => rw [mulMap_right_eq, mulMap_right_eq, sigmaRight_mulLeftA, sigmaRight_leftActV h]

private lemma mulMap_assoc (h : IsBrzezinskiCrossedProduct k A V oneV R σ) (x y z : A ⊗[k] V) :
    mulMap R σ (mulMap R σ (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      mulMap R σ (x ⊗ₜ[k] mulMap R σ (y ⊗ₜ[k] z)) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp [_root_.TensorProduct.add_tmul, map_add, hx₁, hx₂]
  | tmul a₁ v₁ =>
    induction y using _root_.TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      simp [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add, hy₁, hy₂]
    | tmul a₂ v₂ =>
      induction z using _root_.TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ => simp [_root_.TensorProduct.tmul_add, map_add, hz₁, hz₂]
      | tmul a₃ v₃ =>
        rw [mulMap_left_eq, mulMap_tmul_tmul, mulMap_right_eq, mulMap_tmul_tmul]
        change sigmaRight σ v₃ (twistRight R a₃ (mulLeftA a₁ (sigmaRight σ v₂ (R (v₁ ⊗ₜ[k] a₂)))))
          = mulLeftA a₁ (leftActV R σ v₁ (mulLeftA a₂ (sigmaRight σ v₃ (R (v₂ ⊗ₜ[k] a₃)))))
        rw [twistRight_mulLeftA, sigmaRight_mulLeftA, twistRight_sigmaRight h,
          leftActV_mulLeftA h, sigmaRight_mulMap h]

private lemma sigmaRight_oneV (h : IsBrzezinskiCrossedProduct k A V oneV R σ) (z : A ⊗[k] V) :
    sigmaRight σ oneV z = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a v => rw [sigmaRight_tmul, h.sigma_tmul_one, mulLeftA_tmul, mul_one]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma mulMap_one_left (h : IsBrzezinskiCrossedProduct k A V oneV R σ) (z : A ⊗[k] V) :
    mulMap R σ (((1 : A) ⊗ₜ[k] oneV) ⊗ₜ[k] z) = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a v =>
    rw [mulMap_tmul_tmul, h.map_one_tmul_left]
    change mulLeftA (1 : A) (sigmaRight σ v (a ⊗ₜ[k] oneV)) = a ⊗ₜ[k] v
    rw [sigmaRight_tmul, h.sigma_one_tmul, mulLeftA_tmul, mulLeftA_tmul, one_mul, mul_one]
  | add x y hx hy => simp [_root_.TensorProduct.tmul_add, map_add, hx, hy]

private lemma mulMap_one_right (h : IsBrzezinskiCrossedProduct k A V oneV R σ) (z : A ⊗[k] V) :
    mulMap R σ (z ⊗ₜ[k] ((1 : A) ⊗ₜ[k] oneV)) = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a v =>
    rw [mulMap_tmul_tmul, h.map_tmul_one_right]
    change mulLeftA a (sigmaRight σ oneV ((1 : A) ⊗ₜ[k] v)) = a ⊗ₜ[k] v
    rw [sigmaRight_oneV h, mulLeftA_tmul, mul_one]
  | add x y hx hy => simp [_root_.TensorProduct.add_tmul, map_add, hx, hy]
end Assoc

section Semiring

variable {oneV : V} {R : V ⊗[k] A →ₗ[k] A ⊗[k] V} {σ : V ⊗[k] V →ₗ[k] A ⊗[k] V}
  {h : IsBrzezinskiCrossedProduct k A V oneV R σ}

/-- Additive commutative monoid structure on `BrzezinskiCrossedProduct h`. -/
instance instAddCommMonoid : AddCommMonoid (BrzezinskiCrossedProduct h) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toTensor⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  add_comm x y := by ext; exact add_comm _ _

/-- $k$-module structure on `BrzezinskiCrossedProduct h`. -/
instance instModule : Module k (BrzezinskiCrossedProduct h) where
  smul c x := ⟨c • x.toTensor⟩
  one_smul x := by ext; exact one_smul _ _
  mul_smul c d x := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c x y := by ext; exact smul_add _ _ _
  add_smul c d x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

/-- Canonical $k$-linear equivalence `BrzezinskiCrossedProduct h ≃ₗ[k] A ⊗[k] V`. -/
@[expose] def toTensorLinearEquiv (h : IsBrzezinskiCrossedProduct k A V oneV R σ) :
    BrzezinskiCrossedProduct h ≃ₗ[k] A ⊗[k] V where
  toFun := toTensor; invFun := BrzezinskiCrossedProduct.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `toTensorLinearEquiv`. -/
@[simp, grind =] theorem toTensorLinearEquiv_apply (x : BrzezinskiCrossedProduct h) :
    toTensorLinearEquiv h x = x.toTensor := rfl

/-- Inverse evaluation of `toTensorLinearEquiv`. -/
@[simp, grind =] theorem toTensorLinearEquiv_symm_apply (z : A ⊗[k] V) :
    (toTensorLinearEquiv h).symm z = ⟨z⟩ := rfl

/-- Pure tensor $a \otimes_{R, \sigma} v \in A \otimes_{R, \sigma} V$. -/
@[expose] def tmul (h : IsBrzezinskiCrossedProduct k A V oneV R σ) (a : A) (v : V) :
    BrzezinskiCrossedProduct h := ⟨a ⊗ₜ[k] v⟩

/-- Underlying tensor of `tmul h a v`. -/
@[simp, grind =] theorem toTensor_tmul (a : A) (v : V) : (tmul h a v).toTensor = a ⊗ₜ[k] v := rfl

/-- Pure-tensor induction principle on `BrzezinskiCrossedProduct h`. -/
@[elab_as_elim]
theorem inductionOn {motive : BrzezinskiCrossedProduct h → Prop} (x : BrzezinskiCrossedProduct h)
    (tmul : ∀ a v, motive (tmul h a v)) (add : ∀ u w, motive u → motive w → motive (u + w)) :
    motive x := by
  rcases x with ⟨z⟩
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a v => exact tmul a v
  | add u w hu hw => exact add ⟨u⟩ ⟨w⟩ hu hw

/-- Associative unital semiring structure on `BrzezinskiCrossedProduct h`. -/
instance instSemiring : Semiring (BrzezinskiCrossedProduct h) where
  mul x y := ⟨mulMap R σ (x.toTensor ⊗ₜ[k] y.toTensor)⟩
  left_distrib x y z := by ext; exact (by
    change mulMap R σ (x.toTensor ⊗ₜ[k] (y.toTensor + z.toTensor)) =
      mulMap R σ (x.toTensor ⊗ₜ[k] y.toTensor) + mulMap R σ (x.toTensor ⊗ₜ[k] z.toTensor)
    rw [_root_.TensorProduct.tmul_add, map_add])
  right_distrib x y z := by ext; exact (by
    change mulMap R σ ((x.toTensor + y.toTensor) ⊗ₜ[k] z.toTensor) =
      mulMap R σ (x.toTensor ⊗ₜ[k] z.toTensor) + mulMap R σ (y.toTensor ⊗ₜ[k] z.toTensor)
    rw [_root_.TensorProduct.add_tmul, map_add])
  zero_mul x := by ext; change mulMap R σ ((0 : A ⊗[k] V) ⊗ₜ[k] x.toTensor) = 0; simp
  mul_zero x := by ext; change mulMap R σ (x.toTensor ⊗ₜ[k] (0 : A ⊗[k] V)) = 0; simp
  mul_assoc x y z := by ext; exact mulMap_assoc h x.toTensor y.toTensor z.toTensor
  one := ⟨(1 : A) ⊗ₜ[k] oneV⟩
  one_mul x := by ext; exact mulMap_one_left h x.toTensor
  mul_one x := by ext; exact mulMap_one_right h x.toTensor

/-- Underlying tensor of a product in `BrzezinskiCrossedProduct h`. -/
@[simp, grind =] theorem toTensor_mul (x y : BrzezinskiCrossedProduct h) :
    (x * y).toTensor = mulMap R σ (x.toTensor ⊗ₜ[k] y.toTensor) := rfl

/-- Underlying tensor of `1` in `BrzezinskiCrossedProduct h`. -/
@[simp, grind =] theorem toTensor_one :
    (1 : BrzezinskiCrossedProduct h).toTensor = (1 : A) ⊗ₜ[k] oneV := rfl

/-- Underlying tensor of `0` in `BrzezinskiCrossedProduct h`. -/
@[simp, grind =] theorem toTensor_zero : (0 : BrzezinskiCrossedProduct h).toTensor = 0 := rfl

/-- Underlying tensor of a sum in `BrzezinskiCrossedProduct h`. -/
@[simp, grind =] theorem toTensor_add (x y : BrzezinskiCrossedProduct h) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

/-- Underlying tensor of a scalar multiple in `BrzezinskiCrossedProduct h`. -/
@[simp, grind =] theorem toTensor_smul (c : k) (x : BrzezinskiCrossedProduct h) :
    (c • x).toTensor = c • x.toTensor := rfl

/-- $k$-algebra structure on `BrzezinskiCrossedProduct h`. -/
instance instAlgebra : _root_.Algebra k (BrzezinskiCrossedProduct h) :=
  _root_.Algebra.ofModule
    (fun c x y ↦ by ext; simp [← _root_.TensorProduct.smul_tmul'])
    (fun c x y ↦ by ext; simp [_root_.TensorProduct.tmul_smul])

/-- Underlying tensor of `algebraMap k (BrzezinskiCrossedProduct h) c`. -/
@[simp, grind =] theorem toTensor_algebraMap (c : k) :
    (algebraMap k (BrzezinskiCrossedProduct h) c).toTensor = c • ((1 : A) ⊗ₜ[k] oneV) := by
  rw [_root_.Algebra.algebraMap_eq_smul_one, toTensor_smul, toTensor_one]

/-- Multiplication of pure tensors in `BrzezinskiCrossedProduct h`. -/
theorem tmul_mul_tmul (a a' : A) (v v' : V) :
    (tmul h a v * tmul h a' v').toTensor =
      ((LinearMap.mulLeft k a).rTensor V)
        (((LinearMap.mul' k A).rTensor V ∘ₗ (_root_.TensorProduct.assoc k A A V).symm.toLinearMap ∘ₗ
          σ.lTensor A ∘ₗ (_root_.TensorProduct.assoc k A V V).toLinearMap)
          (R (v ⊗ₜ[k] a') ⊗ₜ[k] v')) :=
  mulMap_tmul_tmul R σ a a' v v'

/-- Left $A$-module multiplication law `(a ⊗ 1_V) * (b ⊗ v) = (a * b) ⊗ v`. -/
theorem tmul_one_mul_tmul (a b : A) (v : V) : tmul h a oneV * tmul h b v = tmul h (a * b) v := by
  ext; rw [tmul_mul_tmul, h.map_one_tmul_left]
  change mulLeftA a (sigmaRight σ v (b ⊗ₜ[k] oneV)) = (a * b) ⊗ₜ[k] v
  rw [sigmaRight_tmul, h.sigma_one_tmul, mulLeftA_tmul, mulLeftA_tmul, mul_one]

/-- Pure tensor factorization `(a ⊗ 1_V) * (1 ⊗ v) = a ⊗ v`. -/
theorem tmul_one_mul_one_tmul (a : A) (v : V) : tmul h a oneV * tmul h 1 v = tmul h a v := by
  rw [tmul_one_mul_tmul, mul_one]

/-- Canonical $k$-algebra inclusion $A \to A \otimes_{R, \sigma} V$, $a \mapsto a \otimes 1_V$. -/
@[expose] def includeLeft (h : IsBrzezinskiCrossedProduct k A V oneV R σ) :
    A →ₐ[k] BrzezinskiCrossedProduct h where
  toFun a := tmul h a oneV
  map_one' := rfl
  map_mul' a b := (tmul_one_mul_tmul a b oneV).symm
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [_root_.TensorProduct.add_tmul]
  commutes' c := by
    ext; rw [toTensor_tmul, toTensor_algebraMap, _root_.Algebra.algebraMap_eq_smul_one,
      _root_.TensorProduct.smul_tmul']

/-- Evaluation of `includeLeft`. -/
@[simp, grind =] theorem includeLeft_apply (a : A) : includeLeft h a = tmul h a oneV := rfl

/-- Twisting relation `(1 ⊗ v) * (a ⊗ 1_V) = R(v ⊗ a)`. -/
theorem one_tmul_mul_tmul_one (v : V) (a : A) :
    (tmul h 1 v * tmul h a oneV).toTensor = R (v ⊗ₜ[k] a) := by
  rw [tmul_mul_tmul]
  change mulLeftA (1 : A) (sigmaRight σ oneV (R (v ⊗ₜ[k] a))) = R (v ⊗ₜ[k] a)
  rw [sigmaRight_oneV h, mulLeftA_one]; rfl

/-- Cocycle relation `(1 ⊗ v) * (1 ⊗ v') = σ(v ⊗ v')`. -/
theorem one_tmul_mul_one_tmul (v v' : V) :
    (tmul h 1 v * tmul h 1 v').toTensor = σ (v ⊗ₜ[k] v') := by
  rw [tmul_mul_tmul, h.map_tmul_one_right]
  change mulLeftA (1 : A) (sigmaRight σ v' ((1 : A) ⊗ₜ[k] v)) = σ (v ⊗ₜ[k] v')
  rw [sigmaRight_tmul, mulLeftA_one]; rfl

end Semiring

section Converse

variable {S : Type*} [Semiring S] [_root_.Algebra k S]

/-- The twisting map $R : V \otimes_k A \to A \otimes_k V$ extracted from $e$. -/
@[expose] def extractedR (oneV : V) (e : S ≃ₗ[k] A ⊗[k] V) : V ⊗[k] A →ₗ[k] A ⊗[k] V :=
  e.toLinearMap ∘ₗ LinearMap.mul' k S ∘ₗ
    _root_.TensorProduct.map (e.symm.toLinearMap ∘ₗ _root_.TensorProduct.mk k A V (1 : A))
      (e.symm.toLinearMap ∘ₗ (_root_.TensorProduct.mk k A V).flip oneV)

/-- The cocycle map $\sigma : V \otimes_k V \to A \otimes_k V$ extracted from $e$. -/
@[expose] def extractedSigma (e : S ≃ₗ[k] A ⊗[k] V) : V ⊗[k] V →ₗ[k] A ⊗[k] V :=
  e.toLinearMap ∘ₗ LinearMap.mul' k S ∘ₗ
    _root_.TensorProduct.map (e.symm.toLinearMap ∘ₗ _root_.TensorProduct.mk k A V (1 : A))
      (e.symm.toLinearMap ∘ₗ _root_.TensorProduct.mk k A V (1 : A))

/-- Evaluation of `extractedR` on a pure tensor. -/
@[simp, grind =] theorem extractedR_tmul (oneV : V) (e : S ≃ₗ[k] A ⊗[k] V) (v : V) (a : A) :
    extractedR oneV e (v ⊗ₜ[k] a) = e (e.symm ((1 : A) ⊗ₜ[k] v) * e.symm (a ⊗ₜ[k] oneV)) := rfl

/-- Evaluation of `extractedSigma` on a pure tensor. -/
@[simp, grind =] theorem extractedSigma_tmul (e : S ≃ₗ[k] A ⊗[k] V) (v v' : V) :
    extractedSigma e (v ⊗ₜ[k] v') = e (e.symm ((1 : A) ⊗ₜ[k] v) * e.symm ((1 : A) ⊗ₜ[k] v')) := rfl

section ConverseHelpers
variable {oneV : V} (e : S ≃ₗ[k] A ⊗[k] V)
  (he_left : ∀ (a b : A) (v : V),
    e (e.symm (a ⊗ₜ[k] oneV) * e.symm (b ⊗ₜ[k] v)) = (a * b) ⊗ₜ[k] v)
include he_left
private lemma e_mul_left_eq (a : A) (z : A ⊗[k] V) :
    e (e.symm (a ⊗ₜ[k] oneV) * e.symm z) = mulLeftA (k := k) a z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul b v => exact he_left a b v
  | add x y hx hy => simp [map_add, mul_add, hx, hy]

private lemma symm_tmul_eq_mul (a : A) (v : V) :
    e.symm (a ⊗ₜ[k] oneV) * e.symm ((1 : A) ⊗ₜ[k] v) = e.symm (a ⊗ₜ[k] v) :=
  e.injective (by rw [he_left a 1 v, mul_one, e.apply_symm_apply])

private lemma twistRight_extractedR (a' : A) (z : A ⊗[k] V) :
    twistRight (extractedR oneV e) a' z = e (e.symm z * e.symm (a' ⊗ₜ[k] oneV)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, add_mul, hx, hy]
  | tmul a v =>
    rw [twistRight_tmul, ← e_mul_left_eq e he_left, extractedR_tmul, e.symm_apply_apply,
      ← mul_assoc, symm_tmul_eq_mul e he_left]

private lemma sigmaRight_extractedSigma (v' : V) (z : A ⊗[k] V) :
    sigmaRight (extractedSigma e) v' z = e (e.symm z * e.symm ((1 : A) ⊗ₜ[k] v')) := by
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, add_mul, hx, hy]
  | tmul a v =>
    rw [sigmaRight_tmul, ← e_mul_left_eq e he_left, extractedSigma_tmul, e.symm_apply_apply,
      ← mul_assoc, symm_tmul_eq_mul e he_left]

private lemma leftActV_extracted (v : V) (z : A ⊗[k] V) :
    leftActV (extractedR oneV e) (extractedSigma e) v z =
      e (e.symm ((1 : A) ⊗ₜ[k] v) * e.symm z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, mul_add, hx, hy]
  | tmul a w =>
    rw [leftActV_tmul, sigmaRight_extractedSigma e he_left, extractedR_tmul,
      e.symm_apply_apply, mul_assoc, symm_tmul_eq_mul e he_left]
end ConverseHelpers

/-- **Brzeziński's converse characterization**: an associative unital $k$-algebra $S$ with
$e : S \simeq_k A \otimes_k V$ preserving $1$ and left $A$-action yields a crossed product datum. -/
theorem extracted_isBrzezinskiCrossedProduct (oneV : V) (e : S ≃ₗ[k] A ⊗[k] V)
    (he_one : e 1 = (1 : A) ⊗ₜ[k] oneV)
    (he_left : ∀ (a b : A) (v : V),
      e (e.symm (a ⊗ₜ[k] oneV) * e.symm (b ⊗ₜ[k] v)) = (a * b) ⊗ₜ[k] v) :
    IsBrzezinskiCrossedProduct k A V oneV (extractedR oneV e) (extractedSigma e) := by
  have h1 : e.symm ((1 : A) ⊗ₜ[k] oneV) = 1 := e.symm_apply_eq.mpr he_one.symm
  refine ⟨fun a ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, ?_, ?_, ?_⟩
  · rw [extractedR_tmul, h1, one_mul, e.apply_symm_apply]
  · rw [extractedR_tmul, h1, mul_one, e.apply_symm_apply]
  · rw [extractedSigma_tmul, h1, one_mul, e.apply_symm_apply]
  · rw [extractedSigma_tmul, h1, mul_one, e.apply_symm_apply]
  · apply _root_.TensorProduct.ext_threefold'; intro v a a'
    change extractedR oneV e (v ⊗ₜ[k] (a * a')) =
      twistRight (extractedR oneV e) a' (extractedR oneV e (v ⊗ₜ[k] a))
    have haa' : e.symm ((a * a') ⊗ₜ[k] oneV) = e.symm (a ⊗ₜ[k] oneV) * e.symm (a' ⊗ₜ[k] oneV) :=
      e.injective (by rw [he_left a a' oneV, e.apply_symm_apply])
    rw [twistRight_extractedR e he_left, extractedR_tmul, extractedR_tmul, e.symm_apply_apply,
      mul_assoc, haa']
  · apply _root_.TensorProduct.ext_threefold'; intro v₁ v₂ v₃
    change leftActV (extractedR oneV e) (extractedSigma e) v₁ (extractedSigma e (v₂ ⊗ₜ[k] v₃)) =
      sigmaRight (extractedSigma e) v₃ (extractedSigma e (v₁ ⊗ₜ[k] v₂))
    rw [leftActV_extracted e he_left, sigmaRight_extractedSigma e he_left, extractedSigma_tmul,
      extractedSigma_tmul, e.symm_apply_apply, e.symm_apply_apply, mul_assoc]
  · apply _root_.TensorProduct.ext_threefold'; intro v₁ v₂ a
    change leftActV (extractedR oneV e) (extractedSigma e) v₁ (extractedR oneV e (v₂ ⊗ₜ[k] a)) =
      twistRight (extractedR oneV e) a (extractedSigma e (v₁ ⊗ₜ[k] v₂))
    rw [leftActV_extracted e he_left, twistRight_extractedR e he_left, extractedR_tmul,
      extractedSigma_tmul, e.symm_apply_apply, e.symm_apply_apply, mul_assoc]

/-- The $k$-algebra isomorphism $S \simeq_k A \otimes_{R, \sigma} V$ extending $e$. -/
@[expose]
def equivOfLinearEquiv (oneV : V) (e : S ≃ₗ[k] A ⊗[k] V) (he_one : e 1 = (1 : A) ⊗ₜ[k] oneV)
    (he_left : ∀ (a b : A) (v : V),
      e (e.symm (a ⊗ₜ[k] oneV) * e.symm (b ⊗ₜ[k] v)) = (a * b) ⊗ₜ[k] v) :
    S ≃ₐ[k] BrzezinskiCrossedProduct (extracted_isBrzezinskiCrossedProduct oneV e he_one he_left) :=
  AlgEquiv.ofLinearEquiv
    (e.trans (toTensorLinearEquiv
      (extracted_isBrzezinskiCrossedProduct oneV e he_one he_left)).symm)
    (by ext; exact he_one)
    fun x y ↦ by
      ext; change e (x * y) = mulMap (extractedR oneV e) (extractedSigma e) (e x ⊗ₜ[k] e y)
      have hmul : ∀ u w : A ⊗[k] V,
          e (e.symm u * e.symm w) = mulMap (extractedR oneV e) (extractedSigma e) (u ⊗ₜ[k] w) := by
        intro u w
        induction u using _root_.TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ => simp [_root_.TensorProduct.add_tmul, map_add, add_mul, hu₁, hu₂]
        | tmul a v =>
          rw [mulMap_right_eq, leftActV_extracted e he_left, ← e_mul_left_eq e he_left,
            e.symm_apply_apply, ← mul_assoc, symm_tmul_eq_mul e he_left]
      simpa using hmul (e x) (e y)

/-- Underlying tensor of `equivOfLinearEquiv`. -/
@[simp, grind =]
theorem equivOfLinearEquiv_toTensor (oneV : V) (e : S ≃ₗ[k] A ⊗[k] V)
    (he_one : e 1 = (1 : A) ⊗ₜ[k] oneV)
    (he_left : ∀ (a b : A) (v : V),
      e (e.symm (a ⊗ₜ[k] oneV) * e.symm (b ⊗ₜ[k] v)) = (a * b) ⊗ₜ[k] v) (x : S) :
    (equivOfLinearEquiv oneV e he_one he_left x).toTensor = e x := rfl

/-- Uniqueness of the twisting map $R$ when $e$ transports multiplication to `mulMap R σ`. -/
theorem extractedR_eq_of_mulMap {oneV : V} {R : V ⊗[k] A →ₗ[k] A ⊗[k] V}
    {σ : V ⊗[k] V →ₗ[k] A ⊗[k] V} (h : IsBrzezinskiCrossedProduct k A V oneV R σ)
    (e : S ≃ₗ[k] A ⊗[k] V) (he_mul : ∀ x y : S, e (x * y) = mulMap R σ (e x ⊗ₜ[k] e y)) :
    extractedR oneV e = R := by
  apply _root_.TensorProduct.ext'; intro v a
  rw [extractedR_tmul, he_mul, e.apply_symm_apply, e.apply_symm_apply, mulMap_tmul_tmul]
  change mulLeftA (1 : A) (sigmaRight σ oneV (R (v ⊗ₜ[k] a))) = R (v ⊗ₜ[k] a)
  rw [sigmaRight_oneV h, mulLeftA_one]; rfl

/-- Uniqueness of the cocycle map $\sigma$ when $e$ transports multiplication to `mulMap R σ`. -/
theorem extractedSigma_eq_of_mulMap {oneV : V} {R : V ⊗[k] A →ₗ[k] A ⊗[k] V}
    {σ : V ⊗[k] V →ₗ[k] A ⊗[k] V} (h : IsBrzezinskiCrossedProduct k A V oneV R σ)
    (e : S ≃ₗ[k] A ⊗[k] V) (he_mul : ∀ x y : S, e (x * y) = mulMap R σ (e x ⊗ₜ[k] e y)) :
    extractedSigma e = σ := by
  apply _root_.TensorProduct.ext'; intro v v'
  rw [extractedSigma_tmul, he_mul, e.apply_symm_apply, e.apply_symm_apply, mulMap_tmul_tmul,
    h.map_tmul_one_right]
  change mulLeftA (1 : A) (sigmaRight σ v' ((1 : A) ⊗ₜ[k] v)) = σ (v ⊗ₜ[k] v')
  rw [sigmaRight_tmul, mulLeftA_one]; rfl

end Converse

section Ring

variable {k A V : Type*} [CommRing k] [Ring A] [_root_.Algebra k A] [AddCommGroup V] [Module k V]
variable {oneV : V} {R : V ⊗[k] A →ₗ[k] A ⊗[k] V} {σ : V ⊗[k] V →ₗ[k] A ⊗[k] V}
variable {h : IsBrzezinskiCrossedProduct k A V oneV R σ}

/-- Additive commutative group structure on `BrzezinskiCrossedProduct h`. -/
instance instAddCommGroup : AddCommGroup (BrzezinskiCrossedProduct h) where
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.toTensor⟩
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.toTensor
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.toTensor
  neg_add_cancel x := by ext; exact neg_add_cancel _

/-- Associative unital ring structure on `BrzezinskiCrossedProduct h`. -/
instance instRing : Ring (BrzezinskiCrossedProduct h) :=
  { instSemiring, instAddCommGroup with }

/-- Underlying tensor of `-x` in `BrzezinskiCrossedProduct h`. -/
@[simp, grind =] theorem toTensor_neg (x : BrzezinskiCrossedProduct h) :
    (-x).toTensor = -x.toTensor := rfl

/-- Underlying tensor of `x - y` in `BrzezinskiCrossedProduct h`. -/
@[simp, grind =] theorem toTensor_sub (x y : BrzezinskiCrossedProduct h) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

end Ring
end BrzezinskiCrossedProduct
end BrzezinskiCrossedProduct

section TwistedAsBrzezinski

/-- The trivial cocycle $\sigma(b \otimes b') = 1_A \otimes (b b')$ realizing a twisted tensor
product $A \otimes_R B$ as a Brzeziński crossed product. -/
@[expose]
def TwistedTensorProduct.brzezinskiSigma (k A B : Type*) [CommSemiring k] [Semiring A]
    [_root_.Algebra k A] [Semiring B] [_root_.Algebra k B] : B ⊗[k] B →ₗ[k] A ⊗[k] B :=
  _root_.TensorProduct.mk k A B (1 : A) ∘ₗ LinearMap.mul' k B

variable {k A B : Type*} [CommSemiring k] [Semiring A] [_root_.Algebra k A] [Semiring B]
  [_root_.Algebra k B]

/-- Evaluation of `TwistedTensorProduct.brzezinskiSigma` on a pure tensor. -/
@[simp, grind =] theorem TwistedTensorProduct.brzezinskiSigma_tmul (b b' : B) :
    TwistedTensorProduct.brzezinskiSigma k A B (b ⊗ₜ[k] b') = (1 : A) ⊗ₜ[k] (b * b') := rfl

private lemma brzezinskiSigma_sigmaRight (z : A ⊗[k] B) (b' : B) :
    BrzezinskiCrossedProduct.sigmaRight (TwistedTensorProduct.brzezinskiSigma k A B) b' z =
      ((LinearMap.mulRight k b').lTensor A) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    rw [BrzezinskiCrossedProduct.sigmaRight_tmul, TwistedTensorProduct.brzezinskiSigma_tmul]
    change (a * (1 : A)) ⊗ₜ[k] (b * b') = a ⊗ₜ[k] (b * b'); rw [mul_one]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Every twisting map $R : B \otimes_k A \to A \otimes_k B$ yields a Brzeziński crossed product
datum with $1_V = 1_B$ and $\sigma(b \otimes b') = 1_A \otimes (b b')$. -/
theorem IsTwistingMap.isBrzezinskiCrossedProduct {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : _root_.Algebra.IsTwistingMap k A B R) :
    IsBrzezinskiCrossedProduct k A B (1 : B) R (TwistedTensorProduct.brzezinskiSigma k A B) where
  map_one_tmul_left := hR.map_one_tmul
  map_tmul_one_right := hR.map_tmul_one
  sigma_one_tmul b := by simp
  sigma_tmul_one b := by simp
  comp_lTensor_mul := hR.comp_lTensor_mul
  cocycle_assoc := by
    apply _root_.TensorProduct.ext_threefold'; intro b₁ b₂ b₃
    change BrzezinskiCrossedProduct.sigmaRight (TwistedTensorProduct.brzezinskiSigma k A B)
        (b₂ * b₃) (R (b₁ ⊗ₜ[k] (1 : A))) =
      BrzezinskiCrossedProduct.sigmaRight (TwistedTensorProduct.brzezinskiSigma k A B) b₃
        ((1 : A) ⊗ₜ[k] (b₁ * b₂))
    rw [brzezinskiSigma_sigmaRight, brzezinskiSigma_sigmaRight, hR.map_tmul_one]; simp [mul_assoc]
  cocycle_twist := by
    apply _root_.TensorProduct.ext_threefold'; intro b₁ b₂ a
    have hcomp := LinearMap.congr_fun hR.comp_rTensor_mul ((b₁ ⊗ₜ[k] b₂) ⊗ₜ[k] a)
    change R ((b₁ * b₂) ⊗ₜ[k] a) =
      ((LinearMap.mul' k B).lTensor A ∘ₗ (_root_.TensorProduct.assoc k A B B).toLinearMap ∘ₗ
        R.rTensor B ∘ₗ (_root_.TensorProduct.assoc k B A B).symm.toLinearMap)
        (b₁ ⊗ₜ[k] R (b₂ ⊗ₜ[k] a)) at hcomp
    change BrzezinskiCrossedProduct.leftActV R (TwistedTensorProduct.brzezinskiSigma k A B) b₁
        (R (b₂ ⊗ₜ[k] a)) = BrzezinskiCrossedProduct.twistRight R a ((1 : A) ⊗ₜ[k] (b₁ * b₂))
    rw [BrzezinskiCrossedProduct.twistRight_tmul, BrzezinskiCrossedProduct.mulLeftA_one]
    change _ = R ((b₁ * b₂) ⊗ₜ[k] a); rw [hcomp]
    induction R (b₂ ⊗ₜ[k] a) using _root_.TensorProduct.inductionOn with
    | add u w hu hw => simp [_root_.TensorProduct.tmul_add, map_add, hu, hw]
    | tmul x y =>
      rw [BrzezinskiCrossedProduct.leftActV_tmul, brzezinskiSigma_sigmaRight]
      change _ = ((LinearMap.mul' k B).lTensor A ∘ₗ
        (_root_.TensorProduct.assoc k A B B).toLinearMap) (R (b₁ ⊗ₜ[k] x) ⊗ₜ[k] y)
      induction R (b₁ ⊗ₜ[k] x) using _root_.TensorProduct.inductionOn with
      | tmul u w => rfl
      | add p q hp hq => simp [_root_.TensorProduct.add_tmul, map_add, hp, hq]

/-- Canonical $k$-algebra isomorphism identifying a twisted tensor product $A \otimes_R B$ with
the corresponding Brzeziński crossed product. -/
@[expose]
def TwistedTensorProduct.toBrzezinskiAlgEquiv {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : _root_.Algebra.IsTwistingMap k A B R) :
    _root_.Algebra.TwistedTensorProduct hR ≃ₐ[k]
      BrzezinskiCrossedProduct (IsTwistingMap.isBrzezinskiCrossedProduct hR) :=
  AlgEquiv.ofLinearEquiv
    ((_root_.Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).trans
      (BrzezinskiCrossedProduct.toTensorLinearEquiv
        (IsTwistingMap.isBrzezinskiCrossedProduct hR)).symm)
    rfl fun x y ↦ by
      induction x using _root_.Algebra.TwistedTensorProduct.inductionOn with
      | add u w hu hw => rw [add_mul, map_add, map_add, add_mul, hu, hw]
      | tmul a b =>
        induction y using _root_.Algebra.TwistedTensorProduct.inductionOn with
        | add u w hu hw => rw [mul_add, map_add, map_add, mul_add, hu, hw]
        | tmul a' b' =>
          ext
          change (_root_.Algebra.TwistedTensorProduct.tmul hR a b *
              _root_.Algebra.TwistedTensorProduct.tmul hR a' b').toTensor =
            (BrzezinskiCrossedProduct.tmul (IsTwistingMap.isBrzezinskiCrossedProduct hR) a b *
              BrzezinskiCrossedProduct.tmul (IsTwistingMap.isBrzezinskiCrossedProduct hR)
                a' b').toTensor
          rw [_root_.Algebra.TwistedTensorProduct.tmul_mul_tmul,
            BrzezinskiCrossedProduct.tmul_mul_tmul]
          exact congrArg ((LinearMap.mulLeft k a).rTensor B)
            (brzezinskiSigma_sigmaRight (R (b ⊗ₜ[k] a')) b').symm

/-- Evaluation of `TwistedTensorProduct.toBrzezinskiAlgEquiv` on a pure tensor. -/
@[simp, grind =] theorem TwistedTensorProduct.toBrzezinskiAlgEquiv_tmul
    {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : _root_.Algebra.IsTwistingMap k A B R) (a : A) (b : B) :
    TwistedTensorProduct.toBrzezinskiAlgEquiv hR (_root_.Algebra.TwistedTensorProduct.tmul hR a b) =
      BrzezinskiCrossedProduct.tmul (IsTwistingMap.isBrzezinskiCrossedProduct hR) a b := rfl

/-- Inverse evaluation of `TwistedTensorProduct.toBrzezinskiAlgEquiv` on a pure tensor. -/
@[simp, grind =] theorem TwistedTensorProduct.toBrzezinskiAlgEquiv_symm_tmul
    {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : _root_.Algebra.IsTwistingMap k A B R) (a : A) (b : B) :
    (TwistedTensorProduct.toBrzezinskiAlgEquiv hR).symm
        (BrzezinskiCrossedProduct.tmul (IsTwistingMap.isBrzezinskiCrossedProduct hR) a b) =
      _root_.Algebra.TwistedTensorProduct.tmul hR a b := rfl

end TwistedAsBrzezinski
end PaperLib.Algebra
