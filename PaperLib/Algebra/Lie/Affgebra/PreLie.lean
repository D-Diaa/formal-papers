module

public import PaperLib.Algebra.Lie.Affgebra.Basic
public import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Tactic.Abel

/-!
# Bi-Affine Maps, Affgebras, Associative Affgebras, and Pre-Lie Affgebras

This module develops bi-affine maps on `AbelianHeap.HeapAffineSpace`, together with general
affgebras (`LieAlgebra.HeapAffgebra`), associative affgebras (`LieAlgebra.HeapAssocAffgebra`),
left and right pre-Lie affgebras (`LieAlgebra.LeftPreLieAffgebra`,
`LieAlgebra.RightPreLieAffgebra`), their morphisms, commutator `LieAlgebra.LieAffgebra` functors,
and canonical lifts from `LieAlgebra`, `LeftPreLieAlgebra`, and `RightPreLieAlgebra` over
`AddTorsor.toHeapAffineSpace`, under standard Lean axioms.

## Main declarations

- `AbelianHeap.IsHeapAffineBiaffine`: bi-affinity predicate on `HeapAffineSpace`.
- `LieAlgebra.HeapAffgebra`, `LieAlgebra.HeapAssocAffgebra`, `LieAlgebra.HeapAffgebraHom`:
  heap-affine affgebras, associative affgebras, and homomorphisms.
- `LieAlgebra.LeftPreLieAffgebra`, `LieAlgebra.RightPreLieAffgebra`,
  `LieAlgebra.LeftPreLieAffgebraHom`, `LieAlgebra.RightPreLieAffgebraHom`: untwisted left and
  right pre-Lie affgebras and homomorphisms.
- `LieAlgebra.LieAffgebra.ofLieAlgebra`, `LieAlgebra.LeftPreLieAffgebra.ofLeftPreLieAlgebra`,
  `LieAlgebra.RightPreLieAffgebra.ofRightPreLieAlgebra`: canonical module lifts.
- `LieAlgebra.HeapAssocAffgebra.toLeftPreLieAffgebra`,
  `LieAlgebra.HeapAssocAffgebra.toRightPreLieAffgebra`,
  `LieAlgebra.RightPreLieAffgebra.toLieAffgebra`, `LieAlgebra.LeftPreLieAffgebra.toLieAffgebra`,
  `LieAlgebra.HeapAssocAffgebra.toLieAffgebra`: commutator functors.
-/

public section

open AbelianHeap PaperLib.AbelianHeap

namespace AbelianHeap

/-- A binary map `μ : α → β → γ` between `HeapAffineSpace`s over `k` is *bi-affine* if it
preserves both `heapOp` and `HeapAffineSpace.affAct` in each argument separately. -/
@[expose]
def IsHeapAffineBiaffine (k : Type*) {α β γ : Type*} [Ring k]
    [HeapAffineSpace k α] [HeapAffineSpace k β] [HeapAffineSpace k γ] (μ : α → β → γ) : Prop :=
  (∀ b : β,
    (∀ a₁ a₂ a₃ : α, μ (heapOp a₁ a₂ a₃) b = heapOp (μ a₁ b) (μ a₂ b) (μ a₃ b)) ∧
    (∀ (c : k) (a₁ a₂ : α),
      μ (HeapAffineSpace.affAct c a₁ a₂) b = HeapAffineSpace.affAct c (μ a₁ b) (μ a₂ b))) ∧
  (∀ a : α,
    (∀ b₁ b₂ b₃ : β, μ a (heapOp b₁ b₂ b₃) = heapOp (μ a b₁) (μ a b₂) (μ a b₃)) ∧
    (∀ (c : k) (b₁ b₂ : β),
      μ a (HeapAffineSpace.affAct c b₁ b₂) = HeapAffineSpace.affAct c (μ a b₁) (μ a b₂)))

/-- Definitional unfolding of `IsHeapAffineBiaffine`. -/
theorem isHeapAffineBiaffine_def (k : Type*) {α β γ : Type*} [Ring k]
    [HeapAffineSpace k α] [HeapAffineSpace k β] [HeapAffineSpace k γ] (μ : α → β → γ) :
    IsHeapAffineBiaffine k μ =
      ((∀ b : β,
        (∀ a₁ a₂ a₃ : α, μ (heapOp a₁ a₂ a₃) b = heapOp (μ a₁ b) (μ a₂ b) (μ a₃ b)) ∧
        (∀ (c : k) (a₁ a₂ : α),
          μ (HeapAffineSpace.affAct c a₁ a₂) b =
            HeapAffineSpace.affAct c (μ a₁ b) (μ a₂ b))) ∧
      (∀ a : α,
        (∀ b₁ b₂ b₃ : β, μ a (heapOp b₁ b₂ b₃) = heapOp (μ a b₁) (μ a b₂) (μ a b₃)) ∧
        (∀ (c : k) (b₁ b₂ : β),
          μ a (HeapAffineSpace.affAct c b₁ b₂) =
            HeapAffineSpace.affAct c (μ a b₁) (μ a b₂)))) := rfl

/-- Characterization of `IsHeapAffineBiaffine`. -/
@[simp, grind =]
theorem isHeapAffineBiaffine_iff (k : Type*) {α β γ : Type*} [Ring k]
    [HeapAffineSpace k α] [HeapAffineSpace k β] [HeapAffineSpace k γ] (μ : α → β → γ) :
    IsHeapAffineBiaffine k μ ↔
      (∀ b : β,
        (∀ a₁ a₂ a₃ : α, μ (heapOp a₁ a₂ a₃) b = heapOp (μ a₁ b) (μ a₂ b) (μ a₃ b)) ∧
        (∀ (c : k) (a₁ a₂ : α),
          μ (HeapAffineSpace.affAct c a₁ a₂) b =
            HeapAffineSpace.affAct c (μ a₁ b) (μ a₂ b))) ∧
      (∀ a : α,
        (∀ b₁ b₂ b₃ : β, μ a (heapOp b₁ b₂ b₃) = heapOp (μ a b₁) (μ a b₂) (μ a b₃)) ∧
        (∀ (c : k) (b₁ b₂ : β),
          μ a (HeapAffineSpace.affAct c b₁ b₂) =
            HeapAffineSpace.affAct c (μ a b₁) (μ a b₂))) := by
  rw [isHeapAffineBiaffine_def]

section BiaffineLemmas

variable {k α β γ : Type*} [Ring k]
  [HeapAffineSpace k α] [HeapAffineSpace k β] [HeapAffineSpace k γ]

/-- Left `heapOp` preservation of a bi-affine map. -/
theorem IsHeapAffineBiaffine.map_heapOp_left {μ : α → β → γ} (hμ : IsHeapAffineBiaffine k μ)
    (a₁ a₂ a₃ : α) (b : β) :
    μ (heapOp a₁ a₂ a₃) b = heapOp (μ a₁ b) (μ a₂ b) (μ a₃ b) :=
  (hμ.1 b).1 a₁ a₂ a₃

/-- Right `heapOp` preservation of a bi-affine map. -/
theorem IsHeapAffineBiaffine.map_heapOp_right {μ : α → β → γ} (hμ : IsHeapAffineBiaffine k μ)
    (a : α) (b₁ b₂ b₃ : β) :
    μ a (heapOp b₁ b₂ b₃) = heapOp (μ a b₁) (μ a b₂) (μ a b₃) :=
  (hμ.2 a).1 b₁ b₂ b₃

/-- Left `affAct` preservation of a bi-affine map. -/
theorem IsHeapAffineBiaffine.map_affAct_left {μ : α → β → γ} (hμ : IsHeapAffineBiaffine k μ)
    (c : k) (a₁ a₂ : α) (b : β) :
    μ (HeapAffineSpace.affAct c a₁ a₂) b = HeapAffineSpace.affAct c (μ a₁ b) (μ a₂ b) :=
  (hμ.1 b).2 c a₁ a₂

/-- Right `affAct` preservation of a bi-affine map. -/
theorem IsHeapAffineBiaffine.map_affAct_right {μ : α → β → γ} (hμ : IsHeapAffineBiaffine k μ)
    (c : k) (a : α) (b₁ b₂ : β) :
    μ a (HeapAffineSpace.affAct c b₁ b₂) = HeapAffineSpace.affAct c (μ a b₁) (μ a b₂) :=
  (hμ.2 a).2 c b₁ b₂

/-- Left curried `HeapAffineMap` of a bi-affine map. -/
def IsHeapAffineBiaffine.rightMap {μ : α → β → γ} (hμ : IsHeapAffineBiaffine k μ) (a : α) :
    HeapAffineMap k β γ :=
  ⟨μ a, (hμ.2 a).1, (hμ.2 a).2⟩

/-- Right curried `HeapAffineMap` of a bi-affine map. -/
def IsHeapAffineBiaffine.leftMap {μ : α → β → γ} (hμ : IsHeapAffineBiaffine k μ) (b : β) :
    HeapAffineMap k α γ :=
  ⟨fun a ↦ μ a b, (hμ.1 b).1, (hμ.1 b).2⟩

/-- Bi-affinity of the affine commutator `(a, b) ↦ ⟨m a b, m b a, α b⟩` for any bi-affine map
`m` and affine endomorphism `α`. -/
theorem isHeapAffineBiaffine_commutator
    (m : α → α → α) (hm : IsHeapAffineBiaffine k m) (f : HeapAffineMap k α α) :
    IsHeapAffineBiaffine k (fun a b ↦ heapOp (m a b) (m b a) (f b)) := by
  refine ⟨fun b ↦ ⟨fun a₁ a₂ a₃ ↦ ?_, fun c a₁ a₂ ↦ ?_⟩,
    fun a ↦ ⟨fun b₁ b₂ b₃ ↦ ?_, fun c b₁ b₂ ↦ ?_⟩⟩
  · dsimp only
    apply (toRetract (f b)).injective
    rw [hm.map_heapOp_left, hm.map_heapOp_right]
    simp only [toRetract_heapOp]
    abel
  · dsimp only
    apply (toRetract (f b)).injective
    rw [hm.map_affAct_left, hm.map_affAct_right]
    simp only [HeapAffineSpace.toRetract_affAct_general, toRetract_heapOp, smul_add, smul_sub,
      sub_smul, one_smul]
    abel
  · dsimp only
    apply (toRetract (f b₁)).injective
    rw [hm.map_heapOp_right, hm.map_heapOp_left, f.map_heapOp]
    simp only [toRetract_heapOp]
    abel
  · dsimp only
    apply (toRetract (f b₁)).injective
    rw [hm.map_affAct_right, hm.map_affAct_left, f.map_affAct]
    simp only [HeapAffineSpace.toRetract_affAct_general, toRetract_heapOp, smul_add, smul_sub,
      sub_smul, one_smul]
    abel

end BiaffineLemmas

section ModuleHelpers

/-- Explicit heap formula `x - y + z` on `AddTorsor.toHeapAffineSpace k M M`. -/
@[simp]
theorem module_toHeapAffineSpace_heapOp {k M : Type*} [Ring k] [AddCommGroup M] [Module k M]
    (x y z : M) :
    @PaperLib.AbelianHeap.heapOp M (@HeapAffineSpace.toAbelianHeap k M _
      (AddTorsor.toHeapAffineSpace k M M)) x y z = x - y + z := rfl

/-- Explicit affine action formula `c • y + (1 - c) • x` on `AddTorsor.toHeapAffineSpace k M M`. -/
theorem module_toHeapAffineSpace_affAct {k M : Type*} [Ring k] [AddCommGroup M] [Module k M]
    (c : k) (x y : M) :
    @HeapAffineSpace.affAct k M _ (AddTorsor.toHeapAffineSpace k M M) c x y =
      c • y + (1 - c) • x := by
  rw [AddTorsor.toHeapAffineSpace_affAct, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
  abel

/-- Every `k`-linear map plus a constant on `k`-modules is a `HeapAffineMap` with respect to
`AddTorsor.toHeapAffineSpace`. -/
@[expose]
def heapAffineMapOfLinearAddConst {k M N : Type*} [Ring k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (L : M →ₗ[k] N) (c : N) :
    @HeapAffineMap k M N _ (AddTorsor.toHeapAffineSpace k M M)
      (AddTorsor.toHeapAffineSpace k N N) :=
  let _ := AddTorsor.toHeapAffineSpace k M M
  let _ := AddTorsor.toHeapAffineSpace k N N
  { toFun := fun a ↦ L a + c
    map_heapOp' := fun a₁ a₂ a₃ ↦ by
      simp only [module_toHeapAffineSpace_heapOp, map_add, map_sub]; abel
    map_affAct' := fun ξ a₁ a₂ ↦ by
      simp only [module_toHeapAffineSpace_affAct, map_add, map_sub, map_smul, smul_add, sub_smul,
        one_smul]
      abel }

/-- Evaluation of `heapAffineMapOfLinearAddConst`. -/
@[simp, grind =]
theorem heapAffineMapOfLinearAddConst_apply {k M N : Type*} [Ring k] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] (L : M →ₗ[k] N) (c : N) (a : M) :
    heapAffineMapOfLinearAddConst L c a = L a + c := rfl

/-- A `K`-bilinear map plus two `K`-linear maps and a constant on a `K`-module `M` is bi-affine
with respect to `AddTorsor.toHeapAffineSpace K M M`. -/
theorem isHeapAffineBiaffine_of_bilinear_add {K M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] (B : M →ₗ[K] M →ₗ[K] M) (u v : M →ₗ[K] M) (c : M) :
    @IsHeapAffineBiaffine K M M M _ (AddTorsor.toHeapAffineSpace K M M)
      (AddTorsor.toHeapAffineSpace K M M) (AddTorsor.toHeapAffineSpace K M M)
      (fun a b ↦ B a b + u a + v b + c) := by
  let _ := AddTorsor.toHeapAffineSpace K M M
  refine ⟨fun b ↦ ⟨fun a₁ a₂ a₃ ↦ ?_, fun ξ a₁ a₂ ↦ ?_⟩,
    fun a ↦ ⟨fun b₁ b₂ b₃ ↦ ?_, fun ξ b₁ b₂ ↦ ?_⟩⟩
  · simp only [module_toHeapAffineSpace_heapOp, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply]
    abel
  · simp only [module_toHeapAffineSpace_affAct, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_add, sub_smul, one_smul]
    abel
  · simp only [module_toHeapAffineSpace_heapOp, map_add, map_sub]
    abel
  · simp only [module_toHeapAffineSpace_affAct, map_add, map_sub, map_smul, smul_add, sub_smul,
      one_smul]
    abel

end ModuleHelpers

end AbelianHeap

namespace LieAlgebra

/-! ### 1. Affgebras and Associative Affgebras on `HeapAffineSpace` -/

/-- A *heap-affine affgebra* (`k`-affgebra) is a `HeapAffineSpace k α` equipped with a bi-affine
multiplication `mul : α → α → α`. -/
class HeapAffgebra (k : Type*) (α : Type*) [Ring k] extends HeapAffineSpace k α where
  /-- Bi-affine multiplication `μ(a, b)`. -/
  mul : α → α → α
  /-- `mul` is bi-affine in both arguments. -/
  mul_biaffine : IsHeapAffineBiaffine k mul

/-- A *heap-affine associative affgebra* is a `HeapAffgebra` whose multiplication is associative.
-/
class HeapAssocAffgebra (k : Type*) (α : Type*) [Ring k] extends HeapAffgebra k α where
  /-- Associativity of the bi-affine multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)

/-- Bundled homomorphism of `HeapAffgebra`s. -/
@[ext]
structure HeapAffgebraHom (k α β : Type*) [Ring k] [HeapAffgebra k α] [HeapAffgebra k β]
    extends HeapAffineMap k α β where
  /-- Preservation of the bi-affine multiplication. -/
  map_mul' : ∀ a b : α,
    toHeapAffineMap (HeapAffgebra.mul k a b) =
      HeapAffgebra.mul k (toHeapAffineMap a) (toHeapAffineMap b)

namespace HeapAffgebraHom

variable {k α β γ : Type*} [Ring k] [HeapAffgebra k α] [HeapAffgebra k β] [HeapAffgebra k γ]

/-- Coercion to a function `α → β`. -/
instance instFunLike : FunLike (HeapAffgebraHom k α β) α β where
  coe f := f.toHeapAffineMap
  coe_injective f g h := by
    cases f; cases g; simp only [mk.injEq]; exact DFunLike.coe_injective h

/-- Evaluation of `toHeapAffineMap`. -/
@[simp, grind =]
theorem coe_toHeapAffineMap (f : HeapAffgebraHom k α β) : ⇑f.toHeapAffineMap = f := rfl

/-- Preservation of `heapOp`. -/
@[simp, grind =]
theorem map_heapOp (f : HeapAffgebraHom k α β) (a b c : α) :
    f (heapOp a b c) = heapOp (f a) (f b) (f c) := f.toHeapAffineMap.map_heapOp a b c

/-- Preservation of `affAct`. -/
@[simp, grind =]
theorem map_affAct (f : HeapAffgebraHom k α β) (c : k) (a b : α) :
    f (HeapAffineSpace.affAct c a b) = HeapAffineSpace.affAct c (f a) (f b) :=
  f.toHeapAffineMap.map_affAct c a b

/-- Preservation of `HeapAffgebra.mul`. -/
@[simp, grind =]
theorem map_mul (f : HeapAffgebraHom k α β) (a b : α) :
    f (HeapAffgebra.mul k a b) = HeapAffgebra.mul k (f a) (f b) := f.map_mul' a b

variable (k α) in
/-- Identity `HeapAffgebraHom`. -/
@[expose]
def id : HeapAffgebraHom k α α := ⟨HeapAffineMap.id k α, fun _ _ ↦ rfl⟩

/-- Evaluation of `HeapAffgebraHom.id`. -/
@[simp, grind =]
theorem id_apply (a : α) : HeapAffgebraHom.id k α a = a := rfl

/-- Composition of `HeapAffgebraHom`s. -/
@[expose]
def comp (g : HeapAffgebraHom k β γ) (f : HeapAffgebraHom k α β) : HeapAffgebraHom k α γ where
  toHeapAffineMap := g.toHeapAffineMap.comp f.toHeapAffineMap
  map_mul' a b := by
    change g (f (HeapAffgebra.mul k a b)) = HeapAffgebra.mul k (g (f a)) (g (f b))
    rw [f.map_mul, g.map_mul]

/-- Evaluation of `HeapAffgebraHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : HeapAffgebraHom k β γ) (f : HeapAffgebraHom k α β) (a : α) :
    g.comp f a = g (f a) := rfl

end HeapAffgebraHom

/-! ### 2. Canonical Lift from `LieAlgebra` and Untwisted Pre-Lie Affgebras -/

/-- Every `LieAlgebra K L` is canonically a `LieAffgebra K L` on `AddTorsor.toHeapAffineSpace K L L`
with bracket `{a, b} = ⁅a, b⁆ + b`. -/
@[expose, instance_reducible]
def LieAffgebra.ofLieAlgebra (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    LieAffgebra K L :=
  let _ := AddTorsor.toHeapAffineSpace K L L
  let B : L →ₗ[K] L →ₗ[K] L :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⁅a, b⁆
          map_add' := fun b₁ b₂ ↦ lie_add a b₁ b₂
          map_smul' := fun r b ↦ lie_smul r a b }
      map_add' := fun a₁ a₂ ↦ by ext b; simp [add_lie]
      map_smul' := fun r a ↦ by ext b; simp [smul_lie] }
  have hbi : IsHeapAffineBiaffine K (fun a b : L ↦ ⁅a, b⁆ + b) := by
    simpa [B] using isHeapAffineBiaffine_of_bilinear_add B 0 LinearMap.id 0
  { AddTorsor.toHeapAffineSpace K L L with
    affBracket := fun a b ↦ ⁅a, b⁆ + b
    affBracket_heapOp_left := fun a₁ a₂ a₃ b ↦ hbi.map_heapOp_left a₁ a₂ a₃ b
    affBracket_heapOp_right := fun a b₁ b₂ b₃ ↦ hbi.map_heapOp_right a b₁ b₂ b₃
    affBracket_affAct_left := fun c a₁ a₂ b ↦ hbi.map_affAct_left c a₁ a₂ b
    affBracket_affAct_right := fun c a b₁ b₂ ↦ hbi.map_affAct_right c a b₁ b₂
    affBracket_antisymm := fun a b ↦ by
      simp only [module_toHeapAffineSpace_heapOp, lie_self, zero_add, ← lie_skew a b]
      abel
    affBracket_jacobi := fun a b c ↦ by
      simp only [module_toHeapAffineSpace_heapOp, lie_self, zero_add, lie_add]
      have hj : ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ = 0 := by
        calc ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆
            = (⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆) + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ := by
                rw [leibniz_lie a b c]
          _ = -⁅c, ⁅a, b⁆⁆ + -⁅b, ⁅c, a⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ := by
                rw [← lie_skew ⁅a, b⁆ c, ← lie_skew a c, lie_neg]
          _ = 0 := by abel
      have hzero : ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ +
          (⁅a, c⁆ + ⁅c, a⁆) + (⁅b, a⁆ + ⁅a, b⁆) + (⁅c, b⁆ + ⁅b, c⁆) = 0 := by
        rw [hj, ← lie_skew a c, ← lie_skew b a, ← lie_skew c b]
        abel
      calc (⁅a, ⁅b, c⁆⁆ + ⁅a, c⁆ + (⁅b, c⁆ + c)) - a +
            (⁅b, ⁅c, a⁆⁆ + ⁅b, a⁆ + (⁅c, a⁆ + a)) - b +
            (⁅c, ⁅a, b⁆⁆ + ⁅c, b⁆ + (⁅a, b⁆ + b))
          = (⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ +
              (⁅a, c⁆ + ⁅c, a⁆) + (⁅b, a⁆ + ⁅a, b⁆) + (⁅c, b⁆ + ⁅b, c⁆)) + c := by abel
        _ = 0 + c := by rw [hzero]
        _ = c := zero_add c }

/-- Untwisted *left pre-Lie affgebra* over `k`. -/
class LeftPreLieAffgebra (k : Type*) (α : Type*) [Ring k] extends HeapAffineSpace k α where
  /-- Bi-affine product `a • b`. -/
  preMul : α → α → α
  /-- Bi-affinity of `preMul`. -/
  preMul_biaffine : IsHeapAffineBiaffine k preMul
  /-- Untwisted left pre-Lie identity:
  `(a • b) • c = ⟨a • (b • c), b • (a • c), (b • a) • c⟩`. -/
  left_preLie : ∀ a b c : α,
    preMul (preMul a b) c =
      heapOp (preMul a (preMul b c)) (preMul b (preMul a c)) (preMul (preMul b a) c)

/-- Bundled homomorphism of `LeftPreLieAffgebra`s. -/
@[ext]
structure LeftPreLieAffgebraHom (k α β : Type*) [Ring k]
    [LeftPreLieAffgebra k α] [LeftPreLieAffgebra k β] extends HeapAffineMap k α β where
  /-- Preservation of `preMul`. -/
  map_preMul' : ∀ a b : α,
    toHeapAffineMap (LeftPreLieAffgebra.preMul k a b) =
      LeftPreLieAffgebra.preMul k (toHeapAffineMap a) (toHeapAffineMap b)

namespace LeftPreLieAffgebraHom

variable {k α β γ : Type*} [Ring k]
  [LeftPreLieAffgebra k α] [LeftPreLieAffgebra k β] [LeftPreLieAffgebra k γ]

/-- Coercion to a function `α → β`. -/
instance instFunLike : FunLike (LeftPreLieAffgebraHom k α β) α β where
  coe f := f.toHeapAffineMap
  coe_injective f g h := by
    cases f; cases g; simp only [mk.injEq]; exact DFunLike.coe_injective h

/-- Evaluation of `toHeapAffineMap`. -/
@[simp, grind =]
theorem coe_toHeapAffineMap (f : LeftPreLieAffgebraHom k α β) : ⇑f.toHeapAffineMap = f := rfl

/-- Preservation of `heapOp`. -/
@[simp, grind =]
theorem map_heapOp (f : LeftPreLieAffgebraHom k α β) (a b c : α) :
    f (heapOp a b c) = heapOp (f a) (f b) (f c) := f.toHeapAffineMap.map_heapOp a b c

/-- Preservation of `affAct`. -/
@[simp, grind =]
theorem map_affAct (f : LeftPreLieAffgebraHom k α β) (c : k) (a b : α) :
    f (HeapAffineSpace.affAct c a b) = HeapAffineSpace.affAct c (f a) (f b) :=
  f.toHeapAffineMap.map_affAct c a b

/-- Preservation of `LeftPreLieAffgebra.preMul`. -/
@[simp, grind =]
theorem map_preMul (f : LeftPreLieAffgebraHom k α β) (a b : α) :
    f (LeftPreLieAffgebra.preMul k a b) = LeftPreLieAffgebra.preMul k (f a) (f b) :=
  f.map_preMul' a b

variable (k α) in
/-- Identity `LeftPreLieAffgebraHom`. -/
def id : LeftPreLieAffgebraHom k α α := ⟨HeapAffineMap.id k α, fun _ _ ↦ rfl⟩

/-- Composition of `LeftPreLieAffgebraHom`s. -/
def comp (g : LeftPreLieAffgebraHom k β γ) (f : LeftPreLieAffgebraHom k α β) :
    LeftPreLieAffgebraHom k α γ where
  toHeapAffineMap := g.toHeapAffineMap.comp f.toHeapAffineMap
  map_preMul' a b := by
    change g (f (LeftPreLieAffgebra.preMul k a b)) =
      LeftPreLieAffgebra.preMul k (g (f a)) (g (f b))
    rw [f.map_preMul, g.map_preMul]

end LeftPreLieAffgebraHom

/-- Untwisted *right pre-Lie affgebra* over `k`. -/
class RightPreLieAffgebra (k : Type*) (α : Type*) [Ring k] extends HeapAffineSpace k α where
  /-- Bi-affine product `a • b`. -/
  preMul : α → α → α
  /-- Bi-affinity of `preMul`. -/
  preMul_biaffine : IsHeapAffineBiaffine k preMul
  /-- Untwisted right pre-Lie identity:
  `a • (b • c) = ⟨(a • b) • c, (a • c) • b, a • (c • b)⟩`. -/
  right_preLie : ∀ a b c : α,
    preMul a (preMul b c) =
      heapOp (preMul (preMul a b) c) (preMul (preMul a c) b) (preMul a (preMul c b))

/-- Bundled homomorphism of `RightPreLieAffgebra`s. -/
@[ext]
structure RightPreLieAffgebraHom (k α β : Type*) [Ring k]
    [RightPreLieAffgebra k α] [RightPreLieAffgebra k β] extends HeapAffineMap k α β where
  /-- Preservation of `preMul`. -/
  map_preMul' : ∀ a b : α,
    toHeapAffineMap (RightPreLieAffgebra.preMul k a b) =
      RightPreLieAffgebra.preMul k (toHeapAffineMap a) (toHeapAffineMap b)

namespace RightPreLieAffgebraHom

variable {k α β γ : Type*} [Ring k]
  [RightPreLieAffgebra k α] [RightPreLieAffgebra k β] [RightPreLieAffgebra k γ]

/-- Coercion to a function `α → β`. -/
instance instFunLike : FunLike (RightPreLieAffgebraHom k α β) α β where
  coe f := f.toHeapAffineMap
  coe_injective f g h := by
    cases f; cases g; simp only [mk.injEq]; exact DFunLike.coe_injective h

/-- Evaluation of `toHeapAffineMap`. -/
@[simp, grind =]
theorem coe_toHeapAffineMap (f : RightPreLieAffgebraHom k α β) : ⇑f.toHeapAffineMap = f := rfl

/-- Preservation of `heapOp`. -/
@[simp, grind =]
theorem map_heapOp (f : RightPreLieAffgebraHom k α β) (a b c : α) :
    f (heapOp a b c) = heapOp (f a) (f b) (f c) := f.toHeapAffineMap.map_heapOp a b c

/-- Preservation of `affAct`. -/
@[simp, grind =]
theorem map_affAct (f : RightPreLieAffgebraHom k α β) (c : k) (a b : α) :
    f (HeapAffineSpace.affAct c a b) = HeapAffineSpace.affAct c (f a) (f b) :=
  f.toHeapAffineMap.map_affAct c a b

/-- Preservation of `RightPreLieAffgebra.preMul`. -/
@[simp, grind =]
theorem map_preMul (f : RightPreLieAffgebraHom k α β) (a b : α) :
    f (RightPreLieAffgebra.preMul k a b) = RightPreLieAffgebra.preMul k (f a) (f b) :=
  f.map_preMul' a b

variable (k α) in
/-- Identity `RightPreLieAffgebraHom`. -/
def id : RightPreLieAffgebraHom k α α := ⟨HeapAffineMap.id k α, fun _ _ ↦ rfl⟩

/-- Composition of `RightPreLieAffgebraHom`s. -/
def comp (g : RightPreLieAffgebraHom k β γ) (f : RightPreLieAffgebraHom k α β) :
    RightPreLieAffgebraHom k α γ where
  toHeapAffineMap := g.toHeapAffineMap.comp f.toHeapAffineMap
  map_preMul' a b := by
    change g (f (RightPreLieAffgebra.preMul k a b)) =
      RightPreLieAffgebra.preMul k (g (f a)) (g (f b))
    rw [f.map_preMul, g.map_preMul]

end RightPreLieAffgebraHom

/-- Every `LeftPreLieAlgebra K L` is canonically a `LeftPreLieAffgebra K L` on
`AddTorsor.toHeapAffineSpace K L L`. -/
@[expose, instance_reducible]
def LeftPreLieAffgebra.ofLeftPreLieAlgebra (K L : Type*) [CommRing K] [LeftPreLieRing L]
    [LeftPreLieAlgebra K L] : LeftPreLieAffgebra K L :=
  let _ := AddTorsor.toHeapAffineSpace K L L
  { AddTorsor.toHeapAffineSpace K L L with
    preMul := (· * ·)
    preMul_biaffine := by
      let B : L →ₗ[K] L →ₗ[K] L :=
        { toFun := fun a ↦
            { toFun := fun b ↦ a * b
              map_add' := mul_add a
              map_smul' := fun r b ↦ mul_smul_comm r a b }
          map_add' := fun a₁ a₂ ↦ by ext b; exact add_mul a₁ a₂ b
          map_smul' := fun r a ↦ by ext b; exact smul_mul_assoc r a b }
      simpa [B] using isHeapAffineBiaffine_of_bilinear_add B 0 0 0
    left_preLie := fun a b c ↦ by
      have h := LeftPreLieRing.assoc_symm a b c
      simp only [associator] at h
      simp only [module_toHeapAffineSpace_heapOp]
      calc (a * b) * c = (a * b) * c - a * (b * c) + a * (b * c) := by abel
        _ = ((b * a) * c - b * (a * c)) + a * (b * c) := by rw [h]
        _ = a * (b * c) - b * (a * c) + (b * a) * c := by abel }

/-- Every `RightPreLieAlgebra K L` is canonically a `RightPreLieAffgebra K L` on
`AddTorsor.toHeapAffineSpace K L L`. -/
@[expose, instance_reducible]
def RightPreLieAffgebra.ofRightPreLieAlgebra (K L : Type*) [CommRing K] [RightPreLieRing L]
    [RightPreLieAlgebra K L] : RightPreLieAffgebra K L :=
  let _ := AddTorsor.toHeapAffineSpace K L L
  { AddTorsor.toHeapAffineSpace K L L with
    preMul := (· * ·)
    preMul_biaffine := by
      let B : L →ₗ[K] L →ₗ[K] L :=
        { toFun := fun a ↦
            { toFun := fun b ↦ a * b
              map_add' := mul_add a
              map_smul' := fun r b ↦ mul_smul_comm r a b }
          map_add' := fun a₁ a₂ ↦ by ext b; exact add_mul a₁ a₂ b
          map_smul' := fun r a ↦ by ext b; exact smul_mul_assoc r a b }
      simpa [B] using isHeapAffineBiaffine_of_bilinear_add B 0 0 0
    right_preLie := fun a b c ↦ by
      have h := RightPreLieRing.assoc_symm a b c
      simp only [associator] at h
      simp only [module_toHeapAffineSpace_heapOp]
      calc a * (b * c) = (a * b) * c - ((a * b) * c - a * (b * c)) := by abel
        _ = (a * b) * c - ((a * c) * b - a * (c * b)) := by rw [h]
        _ = (a * b) * c - (a * c) * b + a * (c * b) := by abel }

/-! ### 3. Commutator Functors Between Associative, Pre-Lie, and Lie Affgebras -/

/-- Every `HeapAssocAffgebra` is canonically a `RightPreLieAffgebra`. -/
@[expose, instance_reducible]
def HeapAssocAffgebra.toRightPreLieAffgebra (k α : Type*) [Ring k] [HeapAssocAffgebra k α] :
    RightPreLieAffgebra k α where
  preMul := HeapAffgebra.mul k
  preMul_biaffine := HeapAffgebra.mul_biaffine (k := k)
  right_preLie a b c := by
    rw [HeapAssocAffgebra.mul_assoc a b c, HeapAssocAffgebra.mul_assoc a c b]
    apply (toRetract (HeapAffgebra.mul k (HeapAffgebra.mul k a b) c)).injective
    simp only [toRetract_heapOp]
    abel

/-- Every `HeapAssocAffgebra` is canonically a `LeftPreLieAffgebra`. -/
@[expose, instance_reducible]
def HeapAssocAffgebra.toLeftPreLieAffgebra (k α : Type*) [Ring k] [HeapAssocAffgebra k α] :
    LeftPreLieAffgebra k α where
  preMul := HeapAffgebra.mul k
  preMul_biaffine := HeapAffgebra.mul_biaffine (k := k)
  left_preLie a b c := by
    rw [HeapAssocAffgebra.mul_assoc a b c, HeapAssocAffgebra.mul_assoc b a c]
    exact (heapOp_self_right _ _).symm

/-- Commutator `LieAffgebra` associated with a `RightPreLieAffgebra`: `{a, b} = ⟨a • b, b • a, b⟩`.
-/
@[expose, instance_reducible]
def RightPreLieAffgebra.toLieAffgebra (k α : Type*) [Ring k] [RightPreLieAffgebra k α] :
    LieAffgebra k α :=
  let m : α → α → α := RightPreLieAffgebra.preMul k
  let hbi := isHeapAffineBiaffine_commutator m (RightPreLieAffgebra.preMul_biaffine (k := k))
    (HeapAffineMap.id k α)
  { affBracket := fun a b ↦ heapOp (m a b) (m b a) b
    affBracket_heapOp_left := hbi.map_heapOp_left
    affBracket_heapOp_right := hbi.map_heapOp_right
    affBracket_affAct_left := hbi.map_affAct_left
    affBracket_affAct_right := hbi.map_affAct_right
    affBracket_antisymm := fun a b ↦ by
      apply (toRetract b).injective
      simp only [toRetract_heapOp]
      abel
    affBracket_jacobi := fun a b c ↦ by
      have hm : IsHeapAffineBiaffine k m := RightPreLieAffgebra.preMul_biaffine (k := k) (α := α)
      have hpre : ∀ x y z : α,
          m x (m y z) = heapOp (m (m x y) z) (m (m x z) y) (m x (m z y)) :=
        RightPreLieAffgebra.right_preLie (k := k)
      have hexpand : ∀ x y z : α,
          heapOp (m x (heapOp (m y z) (m z y) z)) (m (heapOp (m y z) (m z y) z) x)
              (heapOp (m y z) (m z y) z) =
            heapOp (m (m x y) z) (m (m x z) y)
              (heapOp (m x z) (m (m y z) x)
                (heapOp (m (m z y) x) (m z x) (heapOp (m y z) (m z y) z))) := by
        intro x y z
        rw [hm.map_heapOp_right, hm.map_heapOp_left, hpre x y z]
        apply (toRetract z).injective
        simp only [toRetract_heapOp]
        abel
      have hdiag : ∀ x : α,
          heapOp (m x (heapOp (m x x) (m x x) x)) (m (heapOp (m x x) (m x x) x) x)
              (heapOp (m x x) (m x x) x) = x := fun x ↦ by simp
      change heapOp
        (heapOp
          (heapOp (m a (heapOp (m b c) (m c b) c)) (m (heapOp (m b c) (m c b) c) a)
            (heapOp (m b c) (m c b) c))
          (heapOp (m a (heapOp (m a a) (m a a) a)) (m (heapOp (m a a) (m a a) a) a)
            (heapOp (m a a) (m a a) a))
          (heapOp (m b (heapOp (m c a) (m a c) a)) (m (heapOp (m c a) (m a c) a) b)
            (heapOp (m c a) (m a c) a)))
        (heapOp (m b (heapOp (m b b) (m b b) b)) (m (heapOp (m b b) (m b b) b) b)
          (heapOp (m b b) (m b b) b))
        (heapOp (m c (heapOp (m a b) (m b a) b)) (m (heapOp (m a b) (m b a) b) c)
          (heapOp (m a b) (m b a) b)) =
        heapOp (m c (heapOp (m c c) (m c c) c)) (m (heapOp (m c c) (m c c) c) c)
          (heapOp (m c c) (m c c) c)
      rw [hexpand a b c, hexpand b c a, hexpand c a b, hdiag a, hdiag b, hdiag c]
      apply (toRetract c).injective
      simp only [toRetract_heapOp]
      abel }

/-- Commutator `LieAffgebra` associated with a `LeftPreLieAffgebra`: `{a, b} = ⟨a • b, b • a, b⟩`.
-/
@[expose, instance_reducible]
def LeftPreLieAffgebra.toLieAffgebra (k α : Type*) [Ring k] [LeftPreLieAffgebra k α] :
    LieAffgebra k α :=
  let m : α → α → α := LeftPreLieAffgebra.preMul k
  let hbi := isHeapAffineBiaffine_commutator m (LeftPreLieAffgebra.preMul_biaffine (k := k))
    (HeapAffineMap.id k α)
  { affBracket := fun a b ↦ heapOp (m a b) (m b a) b
    affBracket_heapOp_left := hbi.map_heapOp_left
    affBracket_heapOp_right := hbi.map_heapOp_right
    affBracket_affAct_left := hbi.map_affAct_left
    affBracket_affAct_right := hbi.map_affAct_right
    affBracket_antisymm := fun a b ↦ by
      apply (toRetract b).injective
      simp only [toRetract_heapOp]
      abel
    affBracket_jacobi := fun a b c ↦ by
      have hm : IsHeapAffineBiaffine k m := LeftPreLieAffgebra.preMul_biaffine (k := k) (α := α)
      have hpre : ∀ x y z : α,
          m (m x y) z = heapOp (m x (m y z)) (m y (m x z)) (m (m y x) z) :=
        LeftPreLieAffgebra.left_preLie (k := k)
      have hexpand : ∀ x y z : α,
          heapOp (m x (heapOp (m y z) (m z y) z)) (m (heapOp (m y z) (m z y) z) x)
              (heapOp (m y z) (m z y) z) =
            heapOp (m x (m y z)) (m x (m z y))
              (heapOp (m x z) (m (m y z) x)
                (heapOp (m (m z y) x) (m z x) (heapOp (m y z) (m z y) z))) := by
        intro x y z
        rw [hm.map_heapOp_right, hm.map_heapOp_left]
        apply (toRetract z).injective
        simp only [toRetract_heapOp]
        abel
      have hdiag : ∀ x : α,
          heapOp (m x (heapOp (m x x) (m x x) x)) (m (heapOp (m x x) (m x x) x) x)
              (heapOp (m x x) (m x x) x) = x := fun x ↦ by simp
      change heapOp
        (heapOp
          (heapOp (m a (heapOp (m b c) (m c b) c)) (m (heapOp (m b c) (m c b) c) a)
            (heapOp (m b c) (m c b) c))
          (heapOp (m a (heapOp (m a a) (m a a) a)) (m (heapOp (m a a) (m a a) a) a)
            (heapOp (m a a) (m a a) a))
          (heapOp (m b (heapOp (m c a) (m a c) a)) (m (heapOp (m c a) (m a c) a) b)
            (heapOp (m c a) (m a c) a)))
        (heapOp (m b (heapOp (m b b) (m b b) b)) (m (heapOp (m b b) (m b b) b) b)
          (heapOp (m b b) (m b b) b))
        (heapOp (m c (heapOp (m a b) (m b a) b)) (m (heapOp (m a b) (m b a) b) c)
          (heapOp (m a b) (m b a) b)) =
        heapOp (m c (heapOp (m c c) (m c c) c)) (m (heapOp (m c c) (m c c) c) c)
          (heapOp (m c c) (m c c) c)
      rw [hexpand a b c, hexpand b c a, hexpand c a b, hdiag a, hdiag b, hdiag c]
      apply (toRetract c).injective
      have hL1 := congrArg (toRetract c) (hpre a b c)
      have hL2 := congrArg (toRetract c) (hpre b c a)
      have hL3 := congrArg (toRetract c) (hpre c a b)
      simp only [toRetract_heapOp] at hL1 hL2 hL3 ⊢
      rw [hL1, hL2, hL3]
      abel }

/-- Commutator `LieAffgebra` associated with a `HeapAssocAffgebra`. -/
@[expose, instance_reducible]
def HeapAssocAffgebra.toLieAffgebra (k α : Type*) [Ring k] [HeapAssocAffgebra k α] :
    LieAffgebra k α :=
  let _ := HeapAssocAffgebra.toRightPreLieAffgebra k α
  RightPreLieAffgebra.toLieAffgebra k α

/-- Lift of a `HeapAffgebraHom` between `HeapAssocAffgebra`s to `LeftPreLieAffgebraHom`. -/
@[expose]
def HeapAffgebraHom.toLeftPreLieAffgebraHom {k α β : Type*} [Ring k]
    [HeapAssocAffgebra k α] [HeapAssocAffgebra k β] (f : HeapAffgebraHom k α β) :
    @LeftPreLieAffgebraHom k α β _ (HeapAssocAffgebra.toLeftPreLieAffgebra k α)
      (HeapAssocAffgebra.toLeftPreLieAffgebra k β) :=
  let _ := HeapAssocAffgebra.toLeftPreLieAffgebra k α
  let _ := HeapAssocAffgebra.toLeftPreLieAffgebra k β
  ⟨f.toHeapAffineMap, f.map_mul⟩

/-- Evaluation of `HeapAffgebraHom.toLeftPreLieAffgebraHom`. -/
@[simp, grind =]
theorem HeapAffgebraHom.toLeftPreLieAffgebraHom_apply {k α β : Type*} [Ring k]
    [HeapAssocAffgebra k α] [HeapAssocAffgebra k β] (f : HeapAffgebraHom k α β) (a : α) :
    f.toLeftPreLieAffgebraHom a = f a := rfl

/-- Lift of a `HeapAffgebraHom` between `HeapAssocAffgebra`s to `RightPreLieAffgebraHom`. -/
@[expose]
def HeapAffgebraHom.toRightPreLieAffgebraHom {k α β : Type*} [Ring k]
    [HeapAssocAffgebra k α] [HeapAssocAffgebra k β] (f : HeapAffgebraHom k α β) :
    @RightPreLieAffgebraHom k α β _ (HeapAssocAffgebra.toRightPreLieAffgebra k α)
      (HeapAssocAffgebra.toRightPreLieAffgebra k β) :=
  let _ := HeapAssocAffgebra.toRightPreLieAffgebra k α
  let _ := HeapAssocAffgebra.toRightPreLieAffgebra k β
  ⟨f.toHeapAffineMap, f.map_mul⟩

/-- Evaluation of `HeapAffgebraHom.toRightPreLieAffgebraHom`. -/
@[simp, grind =]
theorem HeapAffgebraHom.toRightPreLieAffgebraHom_apply {k α β : Type*} [Ring k]
    [HeapAssocAffgebra k α] [HeapAssocAffgebra k β] (f : HeapAffgebraHom k α β) (a : α) :
    f.toRightPreLieAffgebraHom a = f a := rfl

/-- Lift of a `LeftPreLieAffgebraHom` to `LieAffgebraHom`. -/
@[expose]
def LeftPreLieAffgebraHom.toLieAffgebraHom {k α β : Type*} [Ring k]
    [LeftPreLieAffgebra k α] [LeftPreLieAffgebra k β] (f : LeftPreLieAffgebraHom k α β) :
    @LieAffgebraHom k α β _ (LeftPreLieAffgebra.toLieAffgebra k α)
      (LeftPreLieAffgebra.toLieAffgebra k β) :=
  let _ := LeftPreLieAffgebra.toLieAffgebra k α
  let _ := LeftPreLieAffgebra.toLieAffgebra k β
  ⟨f.toHeapAffineMap, fun a b ↦ by
    change f (heapOp (LeftPreLieAffgebra.preMul k a b) (LeftPreLieAffgebra.preMul k b a) b) =
      heapOp (LeftPreLieAffgebra.preMul k (f a) (f b))
        (LeftPreLieAffgebra.preMul k (f b) (f a)) (f b)
    rw [f.map_heapOp, f.map_preMul, f.map_preMul]⟩

/-- Evaluation of `LeftPreLieAffgebraHom.toLieAffgebraHom`. -/
@[simp, grind =]
theorem LeftPreLieAffgebraHom.toLieAffgebraHom_apply {k α β : Type*} [Ring k]
    [LeftPreLieAffgebra k α] [LeftPreLieAffgebra k β]
    (f : LeftPreLieAffgebraHom k α β) (a : α) :
    f.toLieAffgebraHom a = f a := rfl

/-- Lift of a `RightPreLieAffgebraHom` to `LieAffgebraHom`. -/
@[expose]
def RightPreLieAffgebraHom.toLieAffgebraHom {k α β : Type*} [Ring k]
    [RightPreLieAffgebra k α] [RightPreLieAffgebra k β] (f : RightPreLieAffgebraHom k α β) :
    @LieAffgebraHom k α β _ (RightPreLieAffgebra.toLieAffgebra k α)
      (RightPreLieAffgebra.toLieAffgebra k β) :=
  let _ := RightPreLieAffgebra.toLieAffgebra k α
  let _ := RightPreLieAffgebra.toLieAffgebra k β
  ⟨f.toHeapAffineMap, fun a b ↦ by
    change f (heapOp (RightPreLieAffgebra.preMul k a b) (RightPreLieAffgebra.preMul k b a) b) =
      heapOp (RightPreLieAffgebra.preMul k (f a) (f b))
        (RightPreLieAffgebra.preMul k (f b) (f a)) (f b)
    rw [f.map_heapOp, f.map_preMul, f.map_preMul]⟩

/-- Evaluation of `RightPreLieAffgebraHom.toLieAffgebraHom`. -/
@[simp, grind =]
theorem RightPreLieAffgebraHom.toLieAffgebraHom_apply {k α β : Type*} [Ring k]
    [RightPreLieAffgebra k α] [RightPreLieAffgebra k β]
    (f : RightPreLieAffgebraHom k α β) (a : α) :
    f.toLieAffgebraHom a = f a := rfl

/-- Lift of a `HeapAffgebraHom` between `HeapAssocAffgebra`s to `LieAffgebraHom`. -/
@[expose]
def HeapAffgebraHom.toLieAffgebraHom {k α β : Type*} [Ring k]
    [HeapAssocAffgebra k α] [HeapAssocAffgebra k β] (f : HeapAffgebraHom k α β) :
    @LieAffgebraHom k α β _ (HeapAssocAffgebra.toLieAffgebra k α)
      (HeapAssocAffgebra.toLieAffgebra k β) :=
  let _ := HeapAssocAffgebra.toRightPreLieAffgebra k α
  let _ := HeapAssocAffgebra.toRightPreLieAffgebra k β
  f.toRightPreLieAffgebraHom.toLieAffgebraHom

/-- Evaluation of `HeapAffgebraHom.toLieAffgebraHom`. -/
@[simp, grind =]
theorem HeapAffgebraHom.toLieAffgebraHom_apply {k α β : Type*} [Ring k]
    [HeapAssocAffgebra k α] [HeapAssocAffgebra k β] (f : HeapAffgebraHom k α β) (a : α) :
    f.toLieAffgebraHom a = f a := rfl

end LieAlgebra
