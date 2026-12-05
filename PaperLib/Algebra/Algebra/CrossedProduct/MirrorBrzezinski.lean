module

public import PaperLib.Algebra.TensorProduct.Twisted

/-!
# Mirror Brzeziński Crossed Products of Associative Algebras

Given a commutative semiring $k$, a $k$-module $W$ with $1_W \in W$, and an associative unital
$k$-algebra $B$, $k$-linear maps $P : B \otimes_k W \to W \otimes_k B$ and
$\nu : W \otimes_k W \to W \otimes_k B$ satisfying `PaperLib.Algebra.IsMirrorCrossedProduct` equip
$W \otimes_k B$ with an associative unital $k$-algebra structure
(`PaperLib.Algebra.MirrorCrossedProduct`), generalizing `Algebra.TwistedTensorProduct`. Conversely,
any associative unital $k$-algebra $S$ linearly isomorphic to $W \otimes_k B$ compatibly with the
unit and right $B$-action is canonically isomorphic to a mirror Brzeziński crossed product. All
results hold under standard Lean axioms.

## Main declarations
- `PaperLib.Algebra.IsMirrorCrossedProduct`, `PaperLib.Algebra.MirrorCrossedProduct.mulMap`,
  `PaperLib.Algebra.MirrorCrossedProduct`, `PaperLib.Algebra.MirrorCrossedProduct.includeRight`:
  crossed product axioms, algebra, and inclusion.
- `PaperLib.Algebra.MirrorCrossedProduct.extractedP`, `extractedNu`,
  `extracted_isMirrorCrossedProduct`, `equivOfLinearEquiv`, `extractedP_eq`, `extractedNu_eq`:
  converse characterization & uniqueness.
- `PaperLib.Algebra.TwistedTensorProduct.mirrorNu`,
  `PaperLib.Algebra.IsTwistingMap.isMirrorCrossedProduct`,
  `PaperLib.Algebra.TwistedTensorProduct.toMirrorAlgEquiv`: twisted tensor products as mirror
  crossed products.
-/

public section

open scoped TensorProduct

namespace PaperLib.Algebra

section IsMirrorCrossedProduct

variable (k W B : Type*) [CommSemiring k] [AddCommMonoid W] [Module k W] [Semiring B]
  [_root_.Algebra k B]

/-- A triple $(1_W, P, \nu)$ with $1_W \in W$, $P : B \otimes_k W \to W \otimes_k B$, and
$\nu : W \otimes_k W \to W \otimes_k B$ defines a **mirror Brzeziński crossed product** on
$W \otimes_k B$ if $P$ and $\nu$ satisfy the unit laws with $1_W$ and $1_B$, compatibility of $P$
with $\mu_B$, cocycle associativity, and cocycle-twist compatibility. -/
structure IsMirrorCrossedProduct (oneW : W) (P : B ⊗[k] W →ₗ[k] W ⊗[k] B)
    (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B) : Prop where
  /-- Right unit law for $P$: $P(b \otimes 1_W) = 1_W \otimes b$. -/
  map_tmul_one_right : ∀ b : B, P (b ⊗ₜ[k] oneW) = oneW ⊗ₜ[k] b
  /-- Left unit law for $P$: $P(1_B \otimes w) = w \otimes 1_B$. -/
  map_one_tmul_left : ∀ w : W, P ((1 : B) ⊗ₜ[k] w) = w ⊗ₜ[k] (1 : B)
  /-- Right unit law for $\nu$: $\nu(w \otimes 1_W) = w \otimes 1_B$. -/
  nu_tmul_one : ∀ w : W, ν (w ⊗ₜ[k] oneW) = w ⊗ₜ[k] (1 : B)
  /-- Left unit law for $\nu$: $\nu(1_W \otimes w) = w \otimes 1_B$. -/
  nu_one_tmul : ∀ w : W, ν (oneW ⊗ₜ[k] w) = w ⊗ₜ[k] (1 : B)
  /-- Compatibility of $P$ with multiplication in $B$. -/
  comp_rTensor_mul :
    P ∘ₗ (LinearMap.mul' k B).rTensor W =
      (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
        P.rTensor B ∘ₗ (_root_.TensorProduct.assoc k B W B).symm.toLinearMap ∘ₗ
        P.lTensor B ∘ₗ (_root_.TensorProduct.assoc k B B W).toLinearMap
  /-- Cocycle associativity condition on $W^{\otimes 3}$. -/
  cocycle_assoc :
    (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
      ν.rTensor B ∘ₗ (_root_.TensorProduct.assoc k W W B).symm.toLinearMap ∘ₗ
      P.lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B W).toLinearMap ∘ₗ ν.rTensor W =
    (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
      ν.rTensor B ∘ₗ (_root_.TensorProduct.assoc k W W B).symm.toLinearMap ∘ₗ
      ν.lTensor W ∘ₗ (_root_.TensorProduct.assoc k W W W).toLinearMap
  /-- Compatibility between $\nu$ and $P$ on $B \otimes W \otimes W$. -/
  cocycle_twist :
    (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
      ν.rTensor B ∘ₗ (_root_.TensorProduct.assoc k W W B).symm.toLinearMap ∘ₗ
      P.lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B W).toLinearMap ∘ₗ P.rTensor W =
    (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
      P.rTensor B ∘ₗ (_root_.TensorProduct.assoc k B W B).symm.toLinearMap ∘ₗ
      ν.lTensor B ∘ₗ (_root_.TensorProduct.assoc k B W W).toLinearMap

end IsMirrorCrossedProduct

section MirrorCrossedProduct

variable {k W B : Type*} [CommSemiring k] [AddCommMonoid W] [Module k W] [Semiring B]
  [_root_.Algebra k B]

/-- Carrier type of the **mirror Brzeziński crossed product** $W \natural B$ afforded by
$(1_W, P, \nu)$ satisfying `IsMirrorCrossedProduct`. -/
@[ext]
structure MirrorCrossedProduct {oneW : W} {P : B ⊗[k] W →ₗ[k] W ⊗[k] B}
    {ν : W ⊗[k] W →ₗ[k] W ⊗[k] B} (h : IsMirrorCrossedProduct k W B oneW P ν) where
  /-- The underlying tensor in $W \otimes_k B$. -/
  toTensor : W ⊗[k] B

namespace MirrorCrossedProduct

private def mulRightB (b : B) : W ⊗[k] B →ₗ[k] W ⊗[k] B := (LinearMap.mulRight k b).lTensor W

private lemma mulRightB_tmul (w : W) (b b' : B) :
    mulRightB (k := k) (W := W) b' (w ⊗ₜ[k] b) = w ⊗ₜ[k] (b * b') := rfl

private lemma mulRightB_one : mulRightB (k := k) (W := W) (1 : B) = LinearMap.id := by
  apply _root_.TensorProduct.ext'; intro w b; simp [mulRightB_tmul]

private lemma mulRightB_mul (b₁ b₂ : B) (z : W ⊗[k] B) :
    mulRightB (k := k) b₂ (mulRightB (k := k) b₁ z) = mulRightB (k := k) (b₁ * b₂) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul w b => simp [mulRightB_tmul, mul_assoc]
  | add x y hx hy => simp [hx, hy]

private lemma mulRightB_eq_comp (b' : B) (z : W ⊗[k] B) :
    ((LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap)
      (z ⊗ₜ[k] b') = mulRightB (k := k) b' z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]

private def nuLeft (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B) (w : W) : W ⊗[k] B →ₗ[k] W ⊗[k] B :=
  (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
    ν.rTensor B ∘ₗ (_root_.TensorProduct.assoc k W W B).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.mk k W (W ⊗[k] B) w

private def twistLeft (P : B ⊗[k] W →ₗ[k] W ⊗[k] B) (b : B) : W ⊗[k] B →ₗ[k] W ⊗[k] B :=
  (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
    P.rTensor B ∘ₗ (_root_.TensorProduct.assoc k B W B).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.mk k B (W ⊗[k] B) b

private def mulRightW (P : B ⊗[k] W →ₗ[k] W ⊗[k] B) (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B) (w' : W) :
    W ⊗[k] B →ₗ[k] W ⊗[k] B :=
  (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
    ν.rTensor B ∘ₗ (_root_.TensorProduct.assoc k W W B).symm.toLinearMap ∘ₗ
    P.lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B W).toLinearMap ∘ₗ
    (_root_.TensorProduct.mk k (W ⊗[k] B) W).flip w'

private lemma nuLeft_tmul (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B) (w x : W) (c : B) :
    nuLeft ν w (x ⊗ₜ[k] c) = mulRightB (k := k) c (ν (w ⊗ₜ[k] x)) := mulRightB_eq_comp c _

private lemma twistLeft_tmul (P : B ⊗[k] W →ₗ[k] W ⊗[k] B) (b : B) (x : W) (c : B) :
    twistLeft P b (x ⊗ₜ[k] c) = mulRightB (k := k) c (P (b ⊗ₜ[k] x)) := mulRightB_eq_comp c _

private lemma mulRightW_tmul (P : B ⊗[k] W →ₗ[k] W ⊗[k] B) (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B)
    (w w' : W) (b : B) : mulRightW P ν w' (w ⊗ₜ[k] b) = nuLeft ν w (P (b ⊗ₜ[k] w')) := rfl

private lemma nuLeft_mulRightB_comm (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B) (w : W) (b' : B)
    (z : W ⊗[k] B) :
    nuLeft ν w (mulRightB (k := k) b' z) = mulRightB (k := k) b' (nuLeft ν w z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x c => simp [mulRightB_tmul, nuLeft_tmul, mulRightB_mul]
  | add p q hp hq => simp [map_add, hp, hq]

private lemma twistLeft_mulRightB_comm (P : B ⊗[k] W →ₗ[k] W ⊗[k] B) (b b' : B) (z : W ⊗[k] B) :
    twistLeft P b (mulRightB (k := k) b' z) = mulRightB (k := k) b' (twistLeft P b z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x c => simp [mulRightB_tmul, twistLeft_tmul, mulRightB_mul]
  | add p q hp hq => simp [map_add, hp, hq]

/-- Explicit $k$-linear multiplication map
$(\mathrm{id}_W \otimes \mu_2) \circ (\nu \otimes \mathrm{id}_B \otimes \mathrm{id}_B) \circ
(\mathrm{id}_W \otimes P \otimes \mathrm{id}_B)$ on $W \otimes_k B$ associated to
$P : B \otimes_k W \to W \otimes_k B$ and $\nu : W \otimes_k W \to W \otimes_k B$. -/
def mulMap (P : B ⊗[k] W →ₗ[k] W ⊗[k] B) (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B) :
    (W ⊗[k] B) ⊗[k] (W ⊗[k] B) →ₗ[k] W ⊗[k] B :=
  (LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
    ((LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
      ν.rTensor B ∘ₗ (_root_.TensorProduct.assoc k W W B).symm.toLinearMap ∘ₗ
      P.lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B W).toLinearMap).rTensor B ∘ₗ
    (_root_.TensorProduct.assoc k (W ⊗[k] B) W B).symm.toLinearMap

/-- Action of `mulMap P ν` on pure tensors in terms of `P`, `ν`, and multiplication in `B`. -/
theorem mulMap_tmul_tmul (P : B ⊗[k] W →ₗ[k] W ⊗[k] B) (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B)
    (w w' : W) (b b' : B) :
    mulMap P ν ((w ⊗ₜ[k] b) ⊗ₜ[k] (w' ⊗ₜ[k] b')) =
      ((LinearMap.mulRight k b').lTensor W)
        (((LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
          ν.rTensor B ∘ₗ (_root_.TensorProduct.assoc k W W B).symm.toLinearMap)
          (w ⊗ₜ[k] P (b ⊗ₜ[k] w'))) :=
  mulRightB_eq_comp b' (nuLeft ν w (P (b ⊗ₜ[k] w')))

private lemma mulMap_left_eq_mulRightW (P : B ⊗[k] W →ₗ[k] W ⊗[k] B)
    (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B) (z : W ⊗[k] B) (w' : W) (b' : B) :
    mulMap P ν (z ⊗ₜ[k] (w' ⊗ₜ[k] b')) = mulRightB (k := k) b' (mulRightW P ν w' z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul w b => exact mulMap_tmul_tmul P ν w w' b b'
  | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]

private lemma mulMap_right_eq_nuLeft_twistLeft (P : B ⊗[k] W →ₗ[k] W ⊗[k] B)
    (ν : W ⊗[k] W →ₗ[k] W ⊗[k] B) (w : W) (b : B) (z : W ⊗[k] B) :
    mulMap P ν ((w ⊗ₜ[k] b) ⊗ₜ[k] z) = nuLeft ν w (twistLeft P b z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul w' b' => rw [mulMap_tmul_tmul, twistLeft_tmul, nuLeft_mulRightB_comm]; rfl
  | add u v hu hv => simp [_root_.TensorProduct.tmul_add, map_add, hu, hv]

section Semiring

variable {oneW : W} {P : B ⊗[k] W →ₗ[k] W ⊗[k] B} {ν : W ⊗[k] W →ₗ[k] W ⊗[k] B}
variable {h : IsMirrorCrossedProduct k W B oneW P ν}

private lemma nuLeft_one (h : IsMirrorCrossedProduct k W B oneW P ν) (z : W ⊗[k] B) :
    nuLeft ν oneW z = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x c => simp [nuLeft_tmul, h.nu_one_tmul, mulRightB_tmul]
  | add p q hp hq => simp [map_add, hp, hq]

private lemma twistLeft_one (h : IsMirrorCrossedProduct k W B oneW P ν) (z : W ⊗[k] B) :
    twistLeft P (1 : B) z = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x c => simp [twistLeft_tmul, h.map_one_tmul_left, mulRightB_tmul]
  | add p q hp hq => simp [map_add, hp, hq]

private lemma mulRightW_mulRightB (h : IsMirrorCrossedProduct k W B oneW P ν)
    (w' : W) (b : B) (y : W ⊗[k] B) :
    mulRightW P ν w' (mulRightB (k := k) b y) = mulMap P ν (y ⊗ₜ[k] P (b ⊗ₜ[k] w')) := by
  induction y using _root_.TensorProduct.inductionOn with
  | tmul w c =>
    rw [mulRightB_tmul, mulRightW_tmul,
      show P ((c * b) ⊗ₜ[k] w') = twistLeft P c (P (b ⊗ₜ[k] w')) from
        LinearMap.congr_fun h.comp_rTensor_mul ((c ⊗ₜ[k] b) ⊗ₜ[k] w'),
      mulMap_right_eq_nuLeft_twistLeft]
  | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]

private lemma mulRightW_twistLeft (h : IsMirrorCrossedProduct k W B oneW P ν)
    (b₁ : B) (w₃ : W) (z : W ⊗[k] B) :
    mulRightW P ν w₃ (twistLeft P b₁ z) = twistLeft P b₁ (mulRightW P ν w₃ z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | add p q hp hq => simp [map_add, hp, hq]
  | tmul w₂ b₂ =>
    rw [twistLeft_tmul, mulRightW_mulRightB h, mulRightW_tmul]
    induction P (b₂ ⊗ₜ[k] w₃) using _root_.TensorProduct.inductionOn with
    | add u v hu hv => simp [_root_.TensorProduct.tmul_add, map_add, hu, hv]
    | tmul x c =>
      rw [mulMap_left_eq_mulRightW,
        show mulRightW P ν x (P (b₁ ⊗ₜ[k] w₂)) = twistLeft P b₁ (ν (w₂ ⊗ₜ[k] x)) from
          LinearMap.congr_fun h.cocycle_twist ((b₁ ⊗ₜ[k] w₂) ⊗ₜ[k] x),
        ← twistLeft_mulRightB_comm, nuLeft_tmul]

private lemma mulRightW_nuLeft (h : IsMirrorCrossedProduct k W B oneW P ν)
    (w₁ w₃ : W) (z : W ⊗[k] B) :
    mulRightW P ν w₃ (nuLeft ν w₁ z) = nuLeft ν w₁ (mulRightW P ν w₃ z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | add p q hp hq => simp [map_add, hp, hq]
  | tmul w₂ b₂ =>
    rw [nuLeft_tmul, mulRightW_mulRightB h, mulRightW_tmul]
    induction P (b₂ ⊗ₜ[k] w₃) using _root_.TensorProduct.inductionOn with
    | add u v hu hv => simp [_root_.TensorProduct.tmul_add, map_add, hu, hv]
    | tmul x c =>
      rw [mulMap_left_eq_mulRightW,
        show mulRightW P ν x (ν (w₁ ⊗ₜ[k] w₂)) = nuLeft ν w₁ (ν (w₂ ⊗ₜ[k] x)) from
          LinearMap.congr_fun h.cocycle_assoc ((w₁ ⊗ₜ[k] w₂) ⊗ₜ[k] x),
        ← nuLeft_mulRightB_comm, nuLeft_tmul]

private lemma mulMap_assoc (h : IsMirrorCrossedProduct k W B oneW P ν) (x y z : W ⊗[k] B) :
    mulMap P ν (mulMap P ν (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      mulMap P ν (x ⊗ₜ[k] mulMap P ν (y ⊗ₜ[k] z)) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp [_root_.TensorProduct.add_tmul, map_add, hx₁, hx₂]
  | tmul w₁ b₁ =>
    induction z using _root_.TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => simp [_root_.TensorProduct.tmul_add, map_add, hz₁, hz₂]
    | tmul w₃ b₃ =>
      rw [mulMap_left_eq_mulRightW, mulMap_right_eq_nuLeft_twistLeft,
        mulMap_left_eq_mulRightW, mulMap_right_eq_nuLeft_twistLeft,
        mulRightW_nuLeft h, mulRightW_twistLeft h,
        ← nuLeft_mulRightB_comm, ← twistLeft_mulRightB_comm]

private lemma mulMap_one_left (h : IsMirrorCrossedProduct k W B oneW P ν) (z : W ⊗[k] B) :
    mulMap P ν ((oneW ⊗ₜ[k] (1 : B)) ⊗ₜ[k] z) = z := by
  rw [mulMap_right_eq_nuLeft_twistLeft, twistLeft_one h, nuLeft_one h]

private lemma mulMap_one_right (h : IsMirrorCrossedProduct k W B oneW P ν) (z : W ⊗[k] B) :
    mulMap P ν (z ⊗ₜ[k] (oneW ⊗ₜ[k] (1 : B))) = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul w b =>
    rw [mulMap_left_eq_mulRightW, mulRightW_tmul, h.map_tmul_one_right, nuLeft_tmul,
      h.nu_tmul_one, mulRightB_tmul, mulRightB_tmul, one_mul, mul_one]
  | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]

/-- Additive commutative monoid structure on `MirrorCrossedProduct h`. -/
instance instAddCommMonoid : AddCommMonoid (MirrorCrossedProduct h) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toTensor⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  add_comm x y := by ext; exact add_comm _ _

/-- $k$-module structure on `MirrorCrossedProduct h`. -/
instance instModule : Module k (MirrorCrossedProduct h) where
  smul c x := ⟨c • x.toTensor⟩
  one_smul x := by ext; exact one_smul _ _
  mul_smul c d x := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c x y := by ext; exact smul_add _ _ _
  add_smul c d x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

/-- Canonical $k$-linear equivalence `MirrorCrossedProduct h ≃ₗ[k] W ⊗[k] B`. -/
@[expose] def toTensorLinearEquiv (h : IsMirrorCrossedProduct k W B oneW P ν) :
    MirrorCrossedProduct h ≃ₗ[k] W ⊗[k] B where
  toFun := toTensor
  invFun := MirrorCrossedProduct.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toTensorLinearEquiv_apply (x : MirrorCrossedProduct h) :
    toTensorLinearEquiv h x = x.toTensor := rfl

@[simp, grind =] theorem toTensorLinearEquiv_symm_apply (z : W ⊗[k] B) :
    (toTensorLinearEquiv h).symm z = ⟨z⟩ := rfl

/-- Pure tensor $w \natural b \in W \natural B$. -/
@[expose] def tmul (h : IsMirrorCrossedProduct k W B oneW P ν) (w : W) (b : B) :
    MirrorCrossedProduct h := ⟨w ⊗ₜ[k] b⟩

@[simp, grind =] theorem toTensor_tmul (w : W) (b : B) : (tmul h w b).toTensor = w ⊗ₜ[k] b := rfl

/-- Pure-tensor induction principle on `MirrorCrossedProduct h`. -/
@[elab_as_elim]
theorem inductionOn {motive : MirrorCrossedProduct h → Prop} (x : MirrorCrossedProduct h)
    (tmul : ∀ w b, motive (tmul h w b))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive x := by
  rcases x with ⟨z⟩
  induction z using _root_.TensorProduct.inductionOn with
  | tmul w b => exact tmul w b
  | add u v hu hv => exact add ⟨u⟩ ⟨v⟩ hu hv

/-- Associative unital semiring structure on `MirrorCrossedProduct h`. -/
instance instSemiring : Semiring (MirrorCrossedProduct h) where
  mul x y := ⟨mulMap P ν (x.toTensor ⊗ₜ[k] y.toTensor)⟩
  left_distrib x y z := by
    ext; exact (congrArg (mulMap P ν) (_root_.TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _)
  right_distrib x y z := by
    ext; exact (congrArg (mulMap P ν) (_root_.TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _)
  zero_mul x := by
    ext; exact (congrArg (mulMap P ν) (_root_.TensorProduct.zero_tmul _ _)).trans (map_zero _)
  mul_zero x := by
    ext; exact (congrArg (mulMap P ν) (_root_.TensorProduct.tmul_zero _ _)).trans (map_zero _)
  mul_assoc x y z := by ext; exact mulMap_assoc h x.toTensor y.toTensor z.toTensor
  one := ⟨oneW ⊗ₜ[k] (1 : B)⟩
  one_mul x := by ext; exact mulMap_one_left h x.toTensor
  mul_one x := by ext; exact mulMap_one_right h x.toTensor

@[simp, grind =] theorem toTensor_mul (x y : MirrorCrossedProduct h) :
    (x * y).toTensor = mulMap P ν (x.toTensor ⊗ₜ[k] y.toTensor) := rfl

@[simp, grind =] theorem toTensor_one :
    (1 : MirrorCrossedProduct h).toTensor = oneW ⊗ₜ[k] (1 : B) := rfl

@[simp, grind =] theorem toTensor_zero : (0 : MirrorCrossedProduct h).toTensor = 0 := rfl

@[simp, grind =] theorem toTensor_add (x y : MirrorCrossedProduct h) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp, grind =] theorem toTensor_smul (c : k) (x : MirrorCrossedProduct h) :
    (c • x).toTensor = c • x.toTensor := rfl

/-- $k$-algebra structure on `MirrorCrossedProduct h`. -/
instance instAlgebra : _root_.Algebra k (MirrorCrossedProduct h) :=
  _root_.Algebra.ofModule
    (fun c x y ↦ by
      ext
      exact (congrArg (mulMap P ν) (_root_.TensorProduct.smul_tmul' _ _ _).symm).trans
        (map_smul _ _ _))
    (fun c x y ↦ by
      ext
      exact (congrArg (mulMap P ν) (_root_.TensorProduct.tmul_smul _ _ _)).trans (map_smul _ _ _))

@[simp, grind =] theorem toTensor_algebraMap (c : k) :
    (algebraMap k (MirrorCrossedProduct h) c).toTensor = c • (oneW ⊗ₜ[k] (1 : B)) := by
  rw [_root_.Algebra.algebraMap_eq_smul_one, toTensor_smul, toTensor_one]

/-- Multiplication of pure tensors in `MirrorCrossedProduct h`. -/
theorem tmul_mul_tmul (w w' : W) (b b' : B) :
    (tmul h w b * tmul h w' b').toTensor =
      ((LinearMap.mulRight k b').lTensor W)
        (((LinearMap.mul' k B).lTensor W ∘ₗ (_root_.TensorProduct.assoc k W B B).toLinearMap ∘ₗ
          ν.rTensor B ∘ₗ (_root_.TensorProduct.assoc k W W B).symm.toLinearMap)
          (w ⊗ₜ[k] P (b ⊗ₜ[k] w'))) :=
  mulMap_tmul_tmul P ν w w' b b'

/-- Right multiplication by $1_W \natural b'$ acts directly on the second factor. -/
theorem tmul_mul_one_tmul (w : W) (b b' : B) :
    tmul h w b * tmul h oneW b' = tmul h w (b * b') := by
  ext
  rw [toTensor_mul, toTensor_tmul, toTensor_tmul, toTensor_tmul,
    mulMap_left_eq_mulRightW, mulRightW_tmul, h.map_tmul_one_right, nuLeft_tmul,
    h.nu_tmul_one, mulRightB_tmul, mulRightB_tmul, one_mul]

/-- Canonical $k$-algebra inclusion $B \to W \natural B$, $b \mapsto 1_W \natural b$. -/
@[expose] def includeRight (h : IsMirrorCrossedProduct k W B oneW P ν) :
    B →ₐ[k] MirrorCrossedProduct h where
  toFun b := tmul h oneW b
  map_one' := rfl
  map_mul' b b' := (tmul_mul_one_tmul (h := h) oneW b b').symm
  map_zero' := by ext; simp
  map_add' b b' := by ext; simp [_root_.TensorProduct.tmul_add]
  commutes' c := by
    ext
    rw [toTensor_tmul, toTensor_algebraMap, _root_.Algebra.algebraMap_eq_smul_one,
      _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']

@[simp, grind =] theorem includeRight_apply (b : B) : includeRight h b = tmul h oneW b := rfl

/-- Pure tensor $w \natural b$ factors as $(w \natural 1_B)(1_W \natural b)$. -/
theorem tmul_one_mul_one_tmul (w : W) (b : B) : tmul h w 1 * tmul h oneW b = tmul h w b := by
  rw [tmul_mul_one_tmul, one_mul]

/-- Multiplication of $1_W \natural b$ and $w \natural 1_B$ recovers $P(b \otimes w)$. -/
theorem one_tmul_mul_tmul_one (b : B) (w : W) :
    (tmul h oneW b * tmul h w 1).toTensor = P (b ⊗ₜ[k] w) := by
  rw [toTensor_mul, toTensor_tmul, toTensor_tmul, mulMap_left_eq_mulRightW,
    mulRightB_one, LinearMap.id_apply, mulRightW_tmul, nuLeft_one h]

/-- Multiplication of $w \natural 1_B$ and $w' \natural 1_B$ recovers $\nu(w \otimes w')$. -/
theorem tmul_one_mul_tmul_one (w w' : W) :
    (tmul h w 1 * tmul h w' 1).toTensor = ν (w ⊗ₜ[k] w') := by
  rw [toTensor_mul, toTensor_tmul, toTensor_tmul, mulMap_left_eq_mulRightW,
    mulRightB_one, LinearMap.id_apply, mulRightW_tmul, h.map_one_tmul_left,
    nuLeft_tmul, mulRightB_one, LinearMap.id_apply]

end Semiring

section Ring

variable {k W B : Type*} [CommRing k] [AddCommGroup W] [Module k W] [Ring B] [_root_.Algebra k B]
variable {oneW : W} {P : B ⊗[k] W →ₗ[k] W ⊗[k] B} {ν : W ⊗[k] W →ₗ[k] W ⊗[k] B}
variable {h : IsMirrorCrossedProduct k W B oneW P ν}

/-- Additive commutative group structure on `MirrorCrossedProduct h` over a commutative ring. -/
instance instAddCommGroup : AddCommGroup (MirrorCrossedProduct h) where
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.toTensor⟩
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.toTensor
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.toTensor
  neg_add_cancel x := by ext; exact neg_add_cancel _

/-- Associative unital ring structure on `MirrorCrossedProduct h` over a commutative ring. -/
instance instRing : Ring (MirrorCrossedProduct h) :=
  { instSemiring, instAddCommGroup with }

@[simp, grind =] theorem toTensor_neg (x : MirrorCrossedProduct h) :
    (-x).toTensor = -x.toTensor := rfl

@[simp, grind =] theorem toTensor_sub (x y : MirrorCrossedProduct h) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

end Ring

section Converse

variable {S : Type*} [Semiring S] [_root_.Algebra k S]

/-- The map $P : B \otimes_k W \to W \otimes_k B$ extracted from $e : S \simeq_k W \otimes_k B$
via $b \otimes w \mapsto e(e^{-1}(1_W \otimes b)\, e^{-1}(w \otimes 1_B))$. -/
@[expose] def extractedP (oneW : W) (e : S ≃ₗ[k] W ⊗[k] B) : B ⊗[k] W →ₗ[k] W ⊗[k] B :=
  e.toLinearMap ∘ₗ LinearMap.mul' k S ∘ₗ
    _root_.TensorProduct.map
      (e.symm.toLinearMap ∘ₗ _root_.TensorProduct.mk k W B oneW)
      (e.symm.toLinearMap ∘ₗ (_root_.TensorProduct.mk k W B).flip (1 : B))

@[simp, grind =] theorem extractedP_tmul (oneW : W) (e : S ≃ₗ[k] W ⊗[k] B) (b : B) (w : W) :
    extractedP oneW e (b ⊗ₜ[k] w) = e (e.symm (oneW ⊗ₜ[k] b) * e.symm (w ⊗ₜ[k] (1 : B))) := rfl

/-- The cocycle map $\nu : W \otimes_k W \to W \otimes_k B$ extracted from
$e : S \simeq_k W \otimes_k B$ via
$w \otimes w' \mapsto e(e^{-1}(w \otimes 1_B)\, e^{-1}(w' \otimes 1_B))$. -/
@[expose] def extractedNu (e : S ≃ₗ[k] W ⊗[k] B) : W ⊗[k] W →ₗ[k] W ⊗[k] B :=
  e.toLinearMap ∘ₗ LinearMap.mul' k S ∘ₗ
    _root_.TensorProduct.map
      (e.symm.toLinearMap ∘ₗ (_root_.TensorProduct.mk k W B).flip (1 : B))
      (e.symm.toLinearMap ∘ₗ (_root_.TensorProduct.mk k W B).flip (1 : B))

@[simp, grind =] theorem extractedNu_tmul (e : S ≃ₗ[k] W ⊗[k] B) (w w' : W) :
    extractedNu e (w ⊗ₜ[k] w') = e (e.symm (w ⊗ₜ[k] (1 : B)) * e.symm (w' ⊗ₜ[k] (1 : B))) := rfl

section Helpers

variable {oneW : W} {e : S ≃ₗ[k] W ⊗[k] B}
variable (he_right : ∀ (w : W) (b b' : B),
  e (e.symm (w ⊗ₜ[k] b) * e.symm (oneW ⊗ₜ[k] b')) = w ⊗ₜ[k] (b * b'))
include he_right

private lemma e_mul_right (z : W ⊗[k] B) (b' : B) :
    e (e.symm z * e.symm (oneW ⊗ₜ[k] b')) = mulRightB (k := k) b' z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul w b => exact he_right w b b'
  | add u v hu hv => simp [map_add, add_mul, hu, hv]

private lemma e_symm_tmul_eq_mul (w : W) (b : B) :
    e.symm (w ⊗ₜ[k] b) = e.symm (w ⊗ₜ[k] (1 : B)) * e.symm (oneW ⊗ₜ[k] b) := by
  apply e.injective; rw [e.apply_symm_apply, he_right, one_mul]

private lemma e_mul_left_w (w : W) (z : W ⊗[k] B) :
    e (e.symm (w ⊗ₜ[k] (1 : B)) * e.symm z) = nuLeft (extractedNu e) w z := by
  induction z using _root_.TensorProduct.inductionOn with
  | add u v hu hv => simp [map_add, mul_add, hu, hv]
  | tmul x c =>
    rw [e_symm_tmul_eq_mul he_right x c, ← mul_assoc,
      ← e.symm_apply_apply (e.symm (w ⊗ₜ[k] (1 : B)) * e.symm (x ⊗ₜ[k] (1 : B))),
      e_mul_right he_right, nuLeft_tmul, extractedNu_tmul]

private lemma e_mul_left_b (b : B) (z : W ⊗[k] B) :
    e (e.symm (oneW ⊗ₜ[k] b) * e.symm z) = twistLeft (extractedP oneW e) b z := by
  induction z using _root_.TensorProduct.inductionOn with
  | add u v hu hv => simp [map_add, mul_add, hu, hv]
  | tmul x c =>
    rw [e_symm_tmul_eq_mul he_right x c, ← mul_assoc,
      ← e.symm_apply_apply (e.symm (oneW ⊗ₜ[k] b) * e.symm (x ⊗ₜ[k] (1 : B))),
      e_mul_right he_right, twistLeft_tmul, extractedP_tmul]

private lemma e_mul_right_w (z : W ⊗[k] B) (w' : W) :
    e (e.symm z * e.symm (w' ⊗ₜ[k] (1 : B))) =
      mulRightW (extractedP oneW e) (extractedNu e) w' z := by
  induction z using _root_.TensorProduct.inductionOn with
  | add u v hu hv => simp [map_add, add_mul, hu, hv]
  | tmul w b =>
    rw [e_symm_tmul_eq_mul he_right w b, mul_assoc,
      ← e.symm_apply_apply (e.symm (oneW ⊗ₜ[k] b) * e.symm (w' ⊗ₜ[k] (1 : B))),
      e_mul_left_w he_right, mulRightW_tmul, extractedP_tmul]

private lemma e_mul_eq_mulMap (z₁ z₂ : W ⊗[k] B) :
    e (e.symm z₁ * e.symm z₂) = mulMap (extractedP oneW e) (extractedNu e) (z₁ ⊗ₜ[k] z₂) := by
  induction z₂ using _root_.TensorProduct.inductionOn with
  | add u v hu hv => simp [_root_.TensorProduct.tmul_add, map_add, mul_add, hu, hv]
  | tmul w' b' =>
    rw [e_symm_tmul_eq_mul he_right w' b', ← mul_assoc,
      ← e.symm_apply_apply (e.symm z₁ * e.symm (w' ⊗ₜ[k] (1 : B))),
      e_mul_right he_right, e_mul_right_w he_right, mulMap_left_eq_mulRightW]

end Helpers

section Characterization

variable (oneW : W) (e : S ≃ₗ[k] W ⊗[k] B) (he_one : e 1 = oneW ⊗ₜ[k] (1 : B))
variable (he_right : ∀ (w : W) (b b' : B),
  e (e.symm (w ⊗ₜ[k] b) * e.symm (oneW ⊗ₜ[k] b')) = w ⊗ₜ[k] (b * b'))
include he_one he_right

/-- Characterization theorem (Panaite): if $e : S \simeq_k W \otimes_k B$ preserves the unit
$1_S \mapsto 1_W \otimes 1_B$ and respects right multiplication by $1_W \otimes b'$, then
$(1_W, \mathrm{extractedP}\,1_W\,e, \mathrm{extractedNu}\,e)$ satisfies the mirror Brzeziński
crossed product axioms. -/
theorem extracted_isMirrorCrossedProduct :
    IsMirrorCrossedProduct k W B oneW (extractedP oneW e) (extractedNu e) where
  map_tmul_one_right b := by simp [← he_one]
  map_one_tmul_left w := by simp [← he_one]
  nu_tmul_one w := by simp [← he_one]
  nu_one_tmul w := by simp [← he_one]
  comp_rTensor_mul := by
    apply _root_.TensorProduct.ext_threefold; intro b b' w
    change extractedP oneW e ((b * b') ⊗ₜ[k] w) =
      twistLeft (extractedP oneW e) b (extractedP oneW e (b' ⊗ₜ[k] w))
    rw [← e_mul_left_b he_right, extractedP_tmul, extractedP_tmul, e.symm_apply_apply,
      ← mul_assoc, ← e.symm_apply_apply (e.symm (oneW ⊗ₜ[k] b) * e.symm (oneW ⊗ₜ[k] b')),
      he_right]
  cocycle_assoc := by
    apply _root_.TensorProduct.ext_threefold; intro w₁ w₂ w₃
    change mulRightW (extractedP oneW e) (extractedNu e) w₃ (extractedNu e (w₁ ⊗ₜ[k] w₂)) =
      nuLeft (extractedNu e) w₁ (extractedNu e (w₂ ⊗ₜ[k] w₃))
    rw [← e_mul_right_w he_right, ← e_mul_left_w he_right, extractedNu_tmul, extractedNu_tmul,
      e.symm_apply_apply, e.symm_apply_apply, mul_assoc]
  cocycle_twist := by
    apply _root_.TensorProduct.ext_threefold; intro b w₁ w₂
    change mulRightW (extractedP oneW e) (extractedNu e) w₂ (extractedP oneW e (b ⊗ₜ[k] w₁)) =
      twistLeft (extractedP oneW e) b (extractedNu e (w₁ ⊗ₜ[k] w₂))
    rw [← e_mul_right_w he_right, ← e_mul_left_b he_right, extractedP_tmul, extractedNu_tmul,
      e.symm_apply_apply, e.symm_apply_apply, mul_assoc]

/-- Canonical $k$-algebra isomorphism between $S$ and the mirror Brzeziński crossed product
constructed from `extractedP` and `extractedNu`, with underlying linear equivalence $e$. -/
@[expose] def equivOfLinearEquiv :
    S ≃ₐ[k] MirrorCrossedProduct (extracted_isMirrorCrossedProduct oneW e he_one he_right) :=
  AlgEquiv.ofLinearEquiv
    (e.trans (toTensorLinearEquiv (extracted_isMirrorCrossedProduct oneW e he_one he_right)).symm)
    (by ext; exact he_one)
    (fun x y ↦ by
      ext
      change e (x * y) = mulMap (extractedP oneW e) (extractedNu e) (e x ⊗ₜ[k] e y)
      rw [← e_mul_eq_mulMap he_right, e.symm_apply_apply, e.symm_apply_apply])

@[simp, grind =] theorem equivOfLinearEquiv_toTensor (x : S) :
    (equivOfLinearEquiv oneW e he_one he_right x).toTensor = e x := rfl

@[simp, grind =] theorem equivOfLinearEquiv_symm_apply
    (x : MirrorCrossedProduct (extracted_isMirrorCrossedProduct oneW e he_one he_right)) :
    (equivOfLinearEquiv oneW e he_one he_right).symm x = e.symm x.toTensor := rfl

end Characterization

/-- Uniqueness of $P$: if $e$ intertwines multiplication in $S$ with `mulMap P ν`, then
`extractedP oneW e = P`. -/
theorem extractedP_eq {oneW : W} {P : B ⊗[k] W →ₗ[k] W ⊗[k] B}
    {ν : W ⊗[k] W →ₗ[k] W ⊗[k] B} (h : IsMirrorCrossedProduct k W B oneW P ν)
    (e : S ≃ₗ[k] W ⊗[k] B) (hmul : ∀ x y : S, e (x * y) = mulMap P ν (e x ⊗ₜ[k] e y)) :
    extractedP oneW e = P := by
  apply _root_.TensorProduct.ext'; intro b w
  rw [extractedP_tmul, hmul, e.apply_symm_apply, e.apply_symm_apply]
  exact one_tmul_mul_tmul_one (h := h) b w

/-- Uniqueness of $\nu$: if $e$ intertwines multiplication in $S$ with `mulMap P ν`, then
`extractedNu e = ν`. -/
theorem extractedNu_eq {oneW : W} {P : B ⊗[k] W →ₗ[k] W ⊗[k] B}
    {ν : W ⊗[k] W →ₗ[k] W ⊗[k] B} (h : IsMirrorCrossedProduct k W B oneW P ν)
    (e : S ≃ₗ[k] W ⊗[k] B) (hmul : ∀ x y : S, e (x * y) = mulMap P ν (e x ⊗ₜ[k] e y)) :
    extractedNu e = ν := by
  apply _root_.TensorProduct.ext'; intro w w'
  rw [extractedNu_tmul, hmul, e.apply_symm_apply, e.apply_symm_apply]
  exact tmul_one_mul_tmul_one (h := h) w w'

end Converse

end MirrorCrossedProduct

end MirrorCrossedProduct

section TwistedAsMirror

variable (k A B : Type*) [CommSemiring k] [Semiring A] [_root_.Algebra k A] [Semiring B]
  [_root_.Algebra k B]

/-- The trivial cocycle $\nu(a \otimes a') = (a a') \otimes 1_B$ realizing a twisted tensor product
$A \otimes_R B$ as a mirror Brzeziński crossed product. -/
@[expose] def TwistedTensorProduct.mirrorNu : A ⊗[k] A →ₗ[k] A ⊗[k] B :=
  (_root_.TensorProduct.mk k A B).flip (1 : B) ∘ₗ LinearMap.mul' k A

@[simp, grind =] theorem TwistedTensorProduct.mirrorNu_tmul (a a' : A) :
    TwistedTensorProduct.mirrorNu k A B (a ⊗ₜ[k] a') = (a * a') ⊗ₜ[k] (1 : B) := rfl

variable {k A B}

private lemma mirrorNu_nuLeft (a : A) (z : A ⊗[k] B) :
    ((LinearMap.mul' k B).lTensor A ∘ₗ (_root_.TensorProduct.assoc k A B B).toLinearMap ∘ₗ
      (TwistedTensorProduct.mirrorNu k A B).rTensor B ∘ₗ
      (_root_.TensorProduct.assoc k A A B).symm.toLinearMap) (a ⊗ₜ[k] z) =
      ((LinearMap.mulLeft k a).rTensor B) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x c => change (a * x) ⊗ₜ[k] ((1 : B) * c) = (a * x) ⊗ₜ[k] c; rw [one_mul]
  | add u v hu hv => simp [_root_.TensorProduct.tmul_add, map_add, hu, hv]

private lemma mirrorNu_comp_mul :
    (LinearMap.mul' k B).lTensor A ∘ₗ (_root_.TensorProduct.assoc k A B B).toLinearMap ∘ₗ
      (TwistedTensorProduct.mirrorNu k A B).rTensor B = (LinearMap.mul' k A).rTensor B := by
  apply _root_.TensorProduct.ext_threefold; intro x y c
  change (x * y) ⊗ₜ[k] ((1 : B) * c) = (x * y) ⊗ₜ[k] c; rw [one_mul]

variable {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}

/-- Every twisting map $R : B \otimes_k A \to A \otimes_k B$ together with $1_A$ and
`TwistedTensorProduct.mirrorNu` satisfies the mirror Brzeziński crossed product axioms. -/
theorem IsTwistingMap.isMirrorCrossedProduct (hR : _root_.Algebra.IsTwistingMap k A B R) :
    IsMirrorCrossedProduct k A B 1 R (TwistedTensorProduct.mirrorNu k A B) where
  map_tmul_one_right := hR.map_tmul_one
  map_one_tmul_left := hR.map_one_tmul
  nu_tmul_one a := by simp
  nu_one_tmul a := by simp
  comp_rTensor_mul := hR.comp_rTensor_mul
  cocycle_assoc := by
    apply _root_.TensorProduct.ext_threefold; intro a₁ a₂ a₃
    let f := (LinearMap.mul' k B).lTensor A ∘ₗ (_root_.TensorProduct.assoc k A B B).toLinearMap ∘ₗ
      (TwistedTensorProduct.mirrorNu k A B).rTensor B ∘ₗ
      (_root_.TensorProduct.assoc k A A B).symm.toLinearMap
    change f ((a₁ * a₂) ⊗ₜ[k] R ((1 : B) ⊗ₜ[k] a₃)) = f (a₁ ⊗ₜ[k] ((a₂ * a₃) ⊗ₜ[k] (1 : B)))
    rw [hR.map_one_tmul, mirrorNu_nuLeft, mirrorNu_nuLeft]
    change ((a₁ * a₂) * a₃) ⊗ₜ[k] (1 : B) = (a₁ * (a₂ * a₃)) ⊗ₜ[k] (1 : B); rw [mul_assoc]
  cocycle_twist := by
    apply _root_.TensorProduct.ext_threefold; intro b a₁ a₂
    have hlhs := LinearMap.congr_fun (mirrorNu_comp_mul (k := k) (A := A) (B := B))
      (((_root_.TensorProduct.assoc k A A B).symm.toLinearMap ∘ₗ R.lTensor A ∘ₗ
        (_root_.TensorProduct.assoc k A B A).toLinearMap ∘ₗ R.rTensor A) ((b ⊗ₜ[k] a₁) ⊗ₜ[k] a₂))
    have hrhs : ((LinearMap.mul' k B).lTensor A ∘ₗ (_root_.TensorProduct.assoc k A B B).toLinearMap)
        (R (b ⊗ₜ[k] (a₁ * a₂)) ⊗ₜ[k] (1 : B)) = R (b ⊗ₜ[k] (a₁ * a₂)) := by
      induction R (b ⊗ₜ[k] (a₁ * a₂)) using _root_.TensorProduct.inductionOn with
      | tmul x y => change x ⊗ₜ[k] (y * (1 : B)) = x ⊗ₜ[k] y; rw [mul_one]
      | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]
    exact hlhs.trans
      ((LinearMap.congr_fun hR.comp_lTensor_mul (b ⊗ₜ[k] (a₁ ⊗ₜ[k] a₂))).symm.trans hrhs.symm)

namespace TwistedTensorProduct

/-- Canonical $k$-algebra isomorphism identifying a twisted tensor product $A \otimes_R B$ with
the corresponding mirror Brzeziński crossed product. -/
@[expose] def toMirrorAlgEquiv (hR : _root_.Algebra.IsTwistingMap k A B R) :
    _root_.Algebra.TwistedTensorProduct hR ≃ₐ[k]
      MirrorCrossedProduct (IsTwistingMap.isMirrorCrossedProduct hR) :=
  AlgEquiv.ofLinearEquiv
    ((_root_.Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).trans
      (MirrorCrossedProduct.toTensorLinearEquiv
        (IsTwistingMap.isMirrorCrossedProduct hR)).symm)
    rfl
    (fun x y ↦ by
      induction x using _root_.Algebra.TwistedTensorProduct.inductionOn with
      | add u v hu hv => simp only [add_mul, map_add] at hu hv ⊢; rw [hu, hv]
      | tmul a b =>
        induction y using _root_.Algebra.TwistedTensorProduct.inductionOn with
        | add u v hu hv => simp only [mul_add, map_add] at hu hv ⊢; rw [hu, hv]
        | tmul a' b' =>
          ext
          change (_root_.Algebra.TwistedTensorProduct.tmul hR a b *
              _root_.Algebra.TwistedTensorProduct.tmul hR a' b').toTensor =
            (MirrorCrossedProduct.tmul (IsTwistingMap.isMirrorCrossedProduct hR) a b *
              MirrorCrossedProduct.tmul (IsTwistingMap.isMirrorCrossedProduct hR) a' b').toTensor
          rw [_root_.Algebra.TwistedTensorProduct.tmul_mul_tmul,
            MirrorCrossedProduct.tmul_mul_tmul, mirrorNu_nuLeft]
          induction R (b ⊗ₜ[k] a') using _root_.TensorProduct.inductionOn with
          | tmul u v => rfl
          | add p q hp hq => simp [map_add, hp, hq])

@[simp, grind =] theorem toMirrorAlgEquiv_toTensor (hR : _root_.Algebra.IsTwistingMap k A B R)
    (x : _root_.Algebra.TwistedTensorProduct hR) :
    (toMirrorAlgEquiv hR x).toTensor = x.toTensor := rfl

@[simp, grind =] theorem toMirrorAlgEquiv_tmul (hR : _root_.Algebra.IsTwistingMap k A B R)
    (a : A) (b : B) :
    toMirrorAlgEquiv hR (_root_.Algebra.TwistedTensorProduct.tmul hR a b) =
      MirrorCrossedProduct.tmul (IsTwistingMap.isMirrorCrossedProduct hR) a b :=
  rfl

@[simp, grind =] theorem toMirrorAlgEquiv_symm_tmul (hR : _root_.Algebra.IsTwistingMap k A B R)
    (a : A) (b : B) :
    (toMirrorAlgEquiv hR).symm
        (MirrorCrossedProduct.tmul (IsTwistingMap.isMirrorCrossedProduct hR) a b) =
      _root_.Algebra.TwistedTensorProduct.tmul hR a b := rfl

end TwistedTensorProduct

end TwistedAsMirror

end PaperLib.Algebra
