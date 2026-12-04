module

public import PaperLib.GroupTheory.Braid.HurwitzAction.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Tactic.Abel

/-!
# Parabolic Cohomology Cocycle Modules and Right Hurwitz Action

This module establishes the foundational algebraic structures for Dettweiler--Wewers parabolic
cohomology cocycle modules attached to tuples of linear automorphisms:

1. **Right Hurwitz braid action (`hurwitzRightHom`, `hurwitzRightAction`)**: packages the right
   action of `TauCeti.BraidGroup n` on `Fin n → G` sending each elementary braid `sigma i` to
   `t ↦ (..., t_{i+1}, t_{i+1}⁻¹ * t_i * t_{i+1}, ...)`, together with invariance of
   `monodromyProd`, `conjClassMultiset`, and equivariance under `conjTuple`.
2. **Right linear actions and matrix embedding (`rightAct`,
   `Matrix.GeneralLinearGroup.toRightGL`)**: packages the right action of `(V ≃ₗ[k] V)ᵐᵒᵖ` on `V`
   and embeds `Matrix.GeneralLinearGroup n k` into `((n → k) ≃ₗ[k] (n → k))ᵐᵒᵖ` via row-vector
   multiplication `Matrix.vecMulLinear`.
3. **Parabolic cocycle submodules (`parabolicHSubmodule`, `parabolicESubmodule`,
   `ParabolicQuotient`)**: defines the ordered suffix product `suffixProd`, the cocycle-sum linear
   map `cocycleSumLinear`, the local-image submodule `parabolicImageSubmodule`, the cocycle module
   `parabolicHSubmodule` (`H_g`), the coboundary submodule `parabolicESubmodule` (`E_g`), the
   inclusion `parabolicESubmodule_le_parabolicHSubmodule` when `monodromyProd g = 1`, and the
   parabolic quotient `ParabolicQuotient g` (`W_g = H_g / E_g`).
4. **Diagonal conjugation equivalence (`parabolicPsiEquiv`)**: constructs the canonical linear
   equivalence `ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (conjTuple h g)` induced by
   `v ↦ (i ↦ rightAct h⁻¹ (v i))`.

## Main declarations

* `TauCeti.BraidGroup.hurwitzRightHom`, `TauCeti.BraidGroup.hurwitzRightAction`: right Hurwitz
  braid action on `Fin n → G`.
* `TauCeti.BraidGroup.rightAct`, `Matrix.GeneralLinearGroup.toRightGL`: right linear action of
  `(V ≃ₗ[k] V)ᵐᵒᵖ` and right-action embedding of `Matrix.GeneralLinearGroup n k`.
* `TauCeti.BraidGroup.suffixProd`, `TauCeti.BraidGroup.cocycleSum`,
  `TauCeti.BraidGroup.cocycleSumLinear`, `TauCeti.BraidGroup.coboundaryMap`,
  `TauCeti.BraidGroup.parabolicImageSubmodule`, `TauCeti.BraidGroup.parabolicHSubmodule`,
  `TauCeti.BraidGroup.parabolicESubmodule`, `TauCeti.BraidGroup.ParabolicQuotient`: parabolic
  cocycle modules and quotient `W_g = H_g / E_g`.
* `TauCeti.BraidGroup.parabolicESubmodule_le_parabolicHSubmodule`: inclusion `E_g ≤ H_g` when
  `monodromyProd g = 1`.
* `TauCeti.BraidGroup.ambientPsiEquiv`, `TauCeti.BraidGroup.parabolicPsiEquiv`: diagonal
  conjugation equivalence on `Fin r → V` and `ParabolicQuotient`.
-/

@[expose] public section

namespace TauCeti.BraidGroup

open PaperLib.GroupTheory.Braid.HurwitzAction

/-! ### 1. Right Hurwitz Action on Group Tuples -/

section RightHurwitz

variable (n : ℕ) (G : Type*) [Group G]

/-- The right Hurwitz action homomorphism `BraidGroup n →* (Equiv.Perm (Fin n → G))ᵐᵒᵖ`,
sending `b` to `MulOpposite.op (hurwitzHom n G b⁻¹)`. -/
def hurwitzRightHom : BraidGroup n →* (Equiv.Perm (Fin n → G))ᵐᵒᵖ where
  toFun b := MulOpposite.op (hurwitzHom n G b⁻¹)
  map_one' := by simp
  map_mul' b₁ b₂ := by
    rw [mul_inv_rev, map_mul, MulOpposite.op_mul]

/-- Definitional formula for `hurwitzRightHom`. -/
theorem hurwitzRightHom_def :
    hurwitzRightHom n G =
      { toFun := fun b ↦ MulOpposite.op (hurwitzHom n G b⁻¹)
        map_one' := by simp
        map_mul' := fun b₁ b₂ ↦ by rw [mul_inv_rev, map_mul, MulOpposite.op_mul] } :=
  (rfl)

/-- Evaluating `hurwitzRightHom` at a braid `b` gives `MulOpposite.op (hurwitzHom n G b⁻¹)`. -/
@[simp, grind =]
theorem hurwitzRightHom_apply (b : BraidGroup n) :
    hurwitzRightHom n G b = MulOpposite.op (hurwitzHom n G b⁻¹) := rfl

variable {n G}

/-- The right Hurwitz action of `b : BraidGroup n` on a tuple `t : Fin n → G`, defined as
`hurwitzHom n G b⁻¹ t`. -/
def hurwitzRightAction (t : Fin n → G) (b : BraidGroup n) : Fin n → G :=
  hurwitzHom n G b⁻¹ t

/-- Definitional formula for `hurwitzRightAction`. -/
theorem hurwitzRightAction_def (t : Fin n → G) (b : BraidGroup n) :
    hurwitzRightAction t b = hurwitzHom n G b⁻¹ t := rfl

/-- `hurwitzRightAction t b` agrees with `(hurwitzRightHom n G b).unop t`. -/
theorem hurwitzRightAction_eq_unop (t : Fin n → G) (b : BraidGroup n) :
    hurwitzRightAction t b = (hurwitzRightHom n G b).unop t := rfl

/-- Acting by the identity braid `1` fixes every tuple. -/
@[simp, grind =]
theorem hurwitzRightAction_one (t : Fin n → G) :
    hurwitzRightAction t (1 : BraidGroup n) = t := by
  simp [hurwitzRightAction_def]

/-- Right-action composition law for `hurwitzRightAction`. -/
@[simp, grind =]
theorem hurwitzRightAction_mul (t : Fin n → G) (b₁ b₂ : BraidGroup n) :
    hurwitzRightAction (hurwitzRightAction t b₁) b₂ = hurwitzRightAction t (b₁ * b₂) := by
  simp only [hurwitzRightAction_def, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

/-- Right cancellation by `b⁻¹` after `b`. -/
@[grind =]
theorem hurwitzRightAction_inv_cancel (t : Fin n → G) (b : BraidGroup n) :
    hurwitzRightAction (hurwitzRightAction t b) b⁻¹ = t := by
  rw [hurwitzRightAction_mul, mul_inv_cancel, hurwitzRightAction_one]

/-- Right cancellation by `b` after `b⁻¹`. -/
@[grind =]
theorem hurwitzRightAction_cancel_inv (t : Fin n → G) (b : BraidGroup n) :
    hurwitzRightAction (hurwitzRightAction t b⁻¹) b = t := by
  rw [hurwitzRightAction_mul, inv_mul_cancel, hurwitzRightAction_one]

/-- Acting on the right by `sigma i` evaluates to `hurwitzGenInvFun i t`. -/
@[simp, grind =]
theorem hurwitzRightAction_sigma (i : Fin (n - 1)) (t : Fin n → G) :
    hurwitzRightAction t (sigma i) = hurwitzGenInvFun i t := by
  rw [hurwitzRightAction_def, hurwitzHom_inv_sigma_apply]

/-- Evaluation of `hurwitzRightAction t (sigma i)` at `strand i`. -/
@[simp, grind =]
theorem hurwitzRightAction_sigma_strand (i : Fin (n - 1)) (t : Fin n → G) :
    hurwitzRightAction t (sigma i) (strand i) = t (strandSucc i) := by
  rw [hurwitzRightAction_sigma, hurwitzGenInvFun_strand]

/-- Evaluation of `hurwitzRightAction t (sigma i)` at `strandSucc i`. -/
@[simp, grind =]
theorem hurwitzRightAction_sigma_strandSucc (i : Fin (n - 1)) (t : Fin n → G) :
    hurwitzRightAction t (sigma i) (strandSucc i) =
      (t (strandSucc i))⁻¹ * t (strand i) * t (strandSucc i) := by
  rw [hurwitzRightAction_sigma, hurwitzGenInvFun_strandSucc]

/-- `hurwitzRightAction t (sigma i)` fixes coordinates distinct from `strand i` and
`strandSucc i`. -/
theorem hurwitzRightAction_sigma_of_ne (i : Fin (n - 1)) (t : Fin n → G) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    hurwitzRightAction t (sigma i) k = t k := by
  rw [hurwitzRightAction_sigma, hurwitzGenInvFun_of_ne i t hk₁ hk₂]

/-- Acting on the right by `(sigma i)⁻¹` evaluates to `hurwitzGenFun i t`. -/
@[simp, grind =]
theorem hurwitzRightAction_sigma_inv (i : Fin (n - 1)) (t : Fin n → G) :
    hurwitzRightAction t (sigma i)⁻¹ = hurwitzGenFun i t := by
  rw [hurwitzRightAction_def, inv_inv, hurwitzHom_sigma_apply]

/-- On at most one strand ($n \le 1$), the right Hurwitz braid action is trivial. -/
theorem hurwitzRightAction_eq_self_of_le_one (hn : n ≤ 1) (b : BraidGroup n) (t : Fin n → G) :
    hurwitzRightAction t b = t := by
  rw [hurwitzRightAction_def, hurwitzHom_eq_self_of_le_one hn]

/-- The right Hurwitz braid action preserves the ordered monodromy product `monodromyProd`. -/
@[simp, grind =]
theorem monodromyProd_hurwitzRightAction (t : Fin n → G) (b : BraidGroup n) :
    monodromyProd (hurwitzRightAction t b) = monodromyProd t := by
  rw [hurwitzRightAction_def, monodromyProd_hurwitzHom]

/-- Simultaneous diagonal conjugation commutes with the right Hurwitz braid action. -/
@[simp, grind =]
theorem conjTuple_hurwitzRightAction (c : G) (t : Fin n → G) (b : BraidGroup n) :
    conjTuple c (hurwitzRightAction t b) = hurwitzRightAction (conjTuple c t) b := by
  rw [hurwitzRightAction_def, hurwitzRightAction_def, conjTuple_hurwitzHom]

/-- The right Hurwitz braid action preserves the subgroup generated by tuple coordinates. -/
@[simp, grind =]
theorem closure_range_hurwitzRightAction (t : Fin n → G) (b : BraidGroup n) :
    Subgroup.closure (Set.range (hurwitzRightAction t b)) = Subgroup.closure (Set.range t) := by
  rw [hurwitzRightAction_def, closure_range_hurwitzHom]

/-- The right Hurwitz braid action preserves the multiset of coordinate conjugacy classes. -/
@[simp, grind =]
theorem conjClassMultiset_hurwitzRightAction (t : Fin n → G) (b : BraidGroup n) :
    conjClassMultiset (hurwitzRightAction t b) = conjClassMultiset t := by
  rw [hurwitzRightAction_def, conjClassMultiset_hurwitzHom]

/-- Coordinate `k` of `hurwitzRightAction t b` is conjugate in `G` to `t (permHom n b k)`. -/
theorem isConj_hurwitzRightAction_apply (t : Fin n → G) (b : BraidGroup n) (k : Fin n) :
    IsConj (hurwitzRightAction t b k) (t (permHom n b k)) := by
  have h := isConj_hurwitzHom_apply b⁻¹ t k
  rwa [map_inv (permHom n), inv_inv] at h

/-- Post-composition with a group homomorphism `φ : G →* H` is equivariant with respect to
`hurwitzRightAction`. -/
theorem comp_hurwitzRightAction {H : Type*} [Group H] (φ : G →* H) (t : Fin n → G)
    (b : BraidGroup n) :
    φ ∘ hurwitzRightAction t b = hurwitzRightAction (φ ∘ t) b := by
  rw [hurwitzRightAction_def, hurwitzRightAction_def, comp_hurwitzHom]

end RightHurwitz

/-! ### 2. Right Linear Actions and Matrix General Linear Group Embedding -/

section RightAct

section Semiring

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Right action of `g : (V ≃ₗ[k] V)ᵐᵒᵖ` on `v : V`, defined as `g.unop v`. -/
def rightAct (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : V) : V :=
  g.unop v

/-- Definitional formula for `rightAct`. -/
theorem rightAct_def (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : V) : rightAct g v = g.unop v := rfl

/-- The identity element of `(V ≃ₗ[k] V)ᵐᵒᵖ` acts trivially under `rightAct`. -/
@[simp, grind =]
theorem rightAct_one (v : V) : rightAct (1 : (V ≃ₗ[k] V)ᵐᵒᵖ) v = v := rfl

/-- Right-action multiplicativity: `rightAct (g₁ * g₂) v = rightAct g₂ (rightAct g₁ v)`. -/
@[simp, grind =]
theorem rightAct_mul (g₁ g₂ : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : V) :
    rightAct (g₁ * g₂) v = rightAct g₂ (rightAct g₁ v) := rfl

/-- Evaluating `rightAct` on `MulOpposite.op e`. -/
@[simp, grind =]
theorem rightAct_op (e : V ≃ₗ[k] V) (v : V) : rightAct (MulOpposite.op e) v = e v := rfl

/-- Cancellation of `rightAct g` followed by `rightAct g⁻¹`. -/
@[simp, grind =]
theorem rightAct_inv_self (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : V) :
    rightAct g⁻¹ (rightAct g v) = v := by
  rw [← rightAct_mul, mul_inv_cancel, rightAct_one]

/-- Cancellation of `rightAct g⁻¹` followed by `rightAct g`. -/
@[simp, grind =]
theorem rightAct_self_inv (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : V) :
    rightAct g (rightAct g⁻¹ v) = v := by
  rw [← rightAct_mul, inv_mul_cancel, rightAct_one]

/-- `rightAct g` preserves `0`. -/
@[simp]
theorem rightAct_zero (g : (V ≃ₗ[k] V)ᵐᵒᵖ) : rightAct g (0 : V) = 0 :=
  g.unop.map_zero

/-- `rightAct g` preserves addition. -/
@[simp]
theorem rightAct_add (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (u v : V) :
    rightAct g (u + v) = rightAct g u + rightAct g v :=
  g.unop.map_add u v

/-- `rightAct g` preserves scalar multiplication. -/
@[simp]
theorem rightAct_smul (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (c : k) (v : V) :
    rightAct g (c • v) = c • rightAct g v :=
  g.unop.map_smul c v

/-- Bundled `k`-linear endomorphism `V →ₗ[k] V` attached to `g : (V ≃ₗ[k] V)ᵐᵒᵖ`. -/
def rightActLinear (g : (V ≃ₗ[k] V)ᵐᵒᵖ) : V →ₗ[k] V :=
  g.unop.toLinearMap

/-- Definitional formula for `rightActLinear`. -/
theorem rightActLinear_def (g : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    rightActLinear g = g.unop.toLinearMap := rfl

/-- Applying `rightActLinear g` evaluates `rightAct g`. -/
@[simp, grind =]
theorem rightActLinear_apply (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : V) :
    rightActLinear g v = rightAct g v := rfl

/-- `rightActLinear 1` is `LinearMap.id`. -/
@[simp]
theorem rightActLinear_one :
    rightActLinear (1 : (V ≃ₗ[k] V)ᵐᵒᵖ) = LinearMap.id := rfl

/-- `rightActLinear` reverses composition order on products in `(V ≃ₗ[k] V)ᵐᵒᵖ`. -/
@[simp]
theorem rightActLinear_mul (g₁ g₂ : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    rightActLinear (g₁ * g₂) = (rightActLinear g₂).comp (rightActLinear g₁) := rfl

end Semiring

section Ring

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- `rightAct g` preserves negation. -/
@[simp]
theorem rightAct_neg (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : V) : rightAct g (-v) = -rightAct g v :=
  g.unop.map_neg v

/-- `rightAct g` preserves subtraction. -/
@[simp]
theorem rightAct_sub (g : (V ≃ₗ[k] V)ᵐᵒᵖ) (u v : V) :
    rightAct g (u - v) = rightAct g u - rightAct g v :=
  g.unop.map_sub u v

end Ring

end RightAct

end TauCeti.BraidGroup

namespace Matrix.GeneralLinearGroup

section ToRightGL

variable {n : Type*} [DecidableEq n] [Fintype n] {k : Type*} [Semiring k]

/-- Group homomorphism embedding `Matrix.GeneralLinearGroup n k` into `((n → k) ≃ₗ[k] (n → k))ᵐᵒᵖ`
via row-vector multiplication `v ↦ v ᵥ* M`. -/
def toRightGL : Matrix.GeneralLinearGroup n k →* ((n → k) ≃ₗ[k] (n → k))ᵐᵒᵖ where
  toFun M := MulOpposite.op
    { toLinearMap := M.val.vecMulLinear
      invFun := M⁻¹.val.vecMulLinear
      left_inv := fun v ↦ by
        change (v ᵥ* M.val) ᵥ* M⁻¹.val = v
        rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
      right_inv := fun v ↦ by
        change (v ᵥ* M⁻¹.val) ᵥ* M.val = v
        rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.vecMul_one] }
  map_one' := by
    apply MulOpposite.unop_injective
    ext v j
    change (v ᵥ* (1 : Matrix n n k)) j = v j
    rw [Matrix.vecMul_one]
  map_mul' M₁ M₂ := by
    apply MulOpposite.unop_injective
    ext v j
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, LinearEquiv.mul_eq_trans,
      LinearEquiv.trans_apply]
    change (v ᵥ* (M₁ * M₂ : Matrix.GeneralLinearGroup n k).val) j =
      ((v ᵥ* M₁.val) ᵥ* M₂.val) j
    rw [Units.val_mul, Matrix.vecMul_vecMul]

/-- Definitional formula for `toRightGL` evaluated on `M`. -/
theorem toRightGL_def (M : Matrix.GeneralLinearGroup n k) :
    M.toRightGL =
      MulOpposite.op
        { toLinearMap := M.val.vecMulLinear
          invFun := M⁻¹.val.vecMulLinear
          left_inv := fun v ↦ by
            change (v ᵥ* M.val) ᵥ* M⁻¹.val = v
            rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              Matrix.vecMul_one]
          right_inv := fun v ↦ by
            change (v ᵥ* M⁻¹.val) ᵥ* M.val = v
            rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              Matrix.vecMul_one] } := rfl

/-- Applying `(M.toRightGL).unop` computes row-vector multiplication `v ᵥ* (M : Matrix n n k)`. -/
@[simp, grind =]
theorem toRightGL_unop_apply (M : Matrix.GeneralLinearGroup n k) (v : n → k) :
    M.toRightGL.unop v = v ᵥ* (M : Matrix n n k) := rfl

/-- `toRightGL` is injective. -/
theorem toRightGL_injective :
    Function.Injective (toRightGL (n := n) (k := k)) := by
  intro M₁ M₂ h
  apply Units.ext
  ext i j
  have hrow := congrArg (fun g : ((n → k) ≃ₗ[k] (n → k))ᵐᵒᵖ ↦ g.unop (Pi.single i 1) j) h
  simpa [toRightGL_unop_apply, Matrix.single_vecMul] using hrow

end ToRightGL

end Matrix.GeneralLinearGroup

namespace TauCeti.BraidGroup

open PaperLib.GroupTheory.Braid.HurwitzAction

section RightGLAct

variable {n : Type*} [DecidableEq n] [Fintype n] {k : Type*} [Semiring k]

/-- Evaluating `rightAct` at `M.toRightGL` gives row-vector multiplication `v ᵥ* M`. -/
@[simp, grind =]
theorem rightAct_toRightGL (M : Matrix.GeneralLinearGroup n k) (v : n → k) :
    rightAct M.toRightGL v = Matrix.vecMul v (M : Matrix n n k) := by
  rw [rightAct_def, Matrix.GeneralLinearGroup.toRightGL_unop_apply]

end RightGLAct

/-! ### 3. Ordered Suffix Products and Parabolic Cocycle Submodules -/

section SuffixProd

variable {r : ℕ} {G : Type*}

section Monoid

variable [Monoid G]

/-- Ordered suffix product `g (i + 1) * ⋯ * g (r - 1)` in `G` for `i : Fin r`. -/
def suffixProd (g : Fin r → G) (i : Fin r) : G :=
  ((List.ofFn g).drop (i.1 + 1)).prod

/-- Definitional formula for `suffixProd`. -/
theorem suffixProd_def (g : Fin r → G) (i : Fin r) :
    suffixProd g i = ((List.ofFn g).drop (i.1 + 1)).prod := rfl

/-- The suffix product after the last coordinate `Fin.last m` is `1`. -/
@[simp, grind =]
theorem suffixProd_last {m : ℕ} (g : Fin (m + 1) → G) :
    suffixProd g (Fin.last m) = 1 := by
  rw [suffixProd_def, Fin.val_last, List.drop_of_length_le (by simp)]
  rfl

/-- Prepending `g 0` to `suffixProd g 0` yields `monodromyProd g`. -/
theorem mul_suffixProd_zero {m : ℕ} (g : Fin (m + 1) → G) :
    g 0 * suffixProd g 0 = monodromyProd g := by
  rw [suffixProd_def, monodromyProd_def, Fin.val_zero, zero_add]
  have hcons : g 0 :: (List.ofFn g).drop 1 = List.ofFn g := by
    simp [List.ofFn_succ]
  rw [← hcons, List.prod_cons]
  rfl

/-- Recurrence relating `suffixProd g i` and `suffixProd g ⟨i.1 + 1, hi⟩`. -/
theorem mul_suffixProd_succ (g : Fin r → G) (i : Fin r) (hi : i.1 + 1 < r) :
    g ⟨i.1 + 1, hi⟩ * suffixProd g ⟨i.1 + 1, hi⟩ = suffixProd g i := by
  rw [suffixProd_def, suffixProd_def]
  have hlen : i.1 + 1 < (List.ofFn g).length := by simpa using hi
  have hdrop := List.drop_eq_getElem_cons hlen
  rw [hdrop, List.prod_cons]
  simp

/-- Every monoid homomorphism preserves `suffixProd`. -/
theorem map_suffixProd {H : Type*} [Monoid H] (φ : G →* H) (g : Fin r → G) (i : Fin r) :
    φ (suffixProd g i) = suffixProd (φ ∘ g) i := by
  rw [suffixProd_def, suffixProd_def, map_list_prod, List.map_drop, List.map_ofFn]

/-- `suffixProd g i` lies in `Subgroup.closure (Set.range g)` when `G` is a group. -/
theorem suffixProd_mem_closure {H : Type*} [Group H] (g : Fin r → H) (i : Fin r) :
    suffixProd g i ∈ Subgroup.closure (Set.range g) := by
  rw [suffixProd_def]
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  have hmem : x ∈ List.ofFn g := List.mem_of_mem_drop hx
  rw [List.mem_ofFn] at hmem
  rcases hmem with ⟨j, rfl⟩
  exact Subgroup.subset_closure (Set.mem_range_self j)

end Monoid

section Group

variable [Group G]

/-- Simultaneous diagonal conjugation conjugates `suffixProd` by `c`. -/
@[simp, grind =]
theorem suffixProd_conjTuple (c : G) (g : Fin r → G) (i : Fin r) :
    suffixProd (conjTuple c g) i = c * suffixProd g i * c⁻¹ := by
  rw [conjTuple_eq_comp_conj, ← map_suffixProd]
  rfl

end Group

end SuffixProd

section ParabolicSubmodules

variable {r : ℕ} {k V : Type*}

section CocycleSum

variable [Semiring k] [AddCommMonoid V] [Module k V]

/-- Parabolic cocycle sum `∑ i : Fin r, rightAct (suffixProd g i) (v i)` associated to
`g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ` and `v : Fin r → V`. -/
def cocycleSum (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) : V :=
  ∑ i : Fin r, rightAct (suffixProd g i) (v i)

/-- Definitional formula for `cocycleSum`. -/
theorem cocycleSum_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) :
    cocycleSum g v = ∑ i : Fin r, rightAct (suffixProd g i) (v i) := rfl

/-- `cocycleSum g` bundled as a `k`-linear map `(Fin r → V) →ₗ[k] V`. -/
def cocycleSumLinear (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) : (Fin r → V) →ₗ[k] V where
  toFun := cocycleSum g
  map_add' u v := by
    simp [cocycleSum_def, Finset.sum_add_distrib]
  map_smul' c v := by
    simp [cocycleSum_def, Finset.smul_sum]

/-- Applying `cocycleSumLinear g` evaluates `cocycleSum g`. -/
@[simp, grind =]
theorem cocycleSumLinear_apply (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) :
    cocycleSumLinear g v = cocycleSum g v := rfl

end CocycleSum

section Modules

variable [Ring k] [AddCommGroup V] [Module k V]

/-- Coboundary map `V →ₗ[k] (Fin r → V)` sending `w ↦ (i ↦ rightAct (g i) w - w)`. -/
def coboundaryMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) : V →ₗ[k] (Fin r → V) where
  toFun w i := rightAct (g i) w - w
  map_add' u v := by
    ext i
    simp [add_sub_add_comm]
  map_smul' c v := by
    ext i
    simp [smul_sub]

/-- Definitional formula for `coboundaryMap`. -/
theorem coboundaryMap_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : V) (i : Fin r) :
    coboundaryMap g w i = rightAct (g i) w - w := rfl

/-- Coordinatewise evaluation of `coboundaryMap g w`. -/
@[simp, grind =]
theorem coboundaryMap_apply (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : V) (i : Fin r) :
    coboundaryMap g w i = rightAct (g i) w - w := rfl

private theorem sum_telescoping_suffixProd :
    ∀ {r : ℕ} (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : V),
      (∑ i : Fin r,
        (rightAct (g i * suffixProd g i) w - rightAct (suffixProd g i) w)) =
        rightAct (monodromyProd g) w - w
  | 0, _, w => by simp
  | m + 1, g, w => by
    rw [Fin.sum_univ_succ]
    have htail :
        (fun i : Fin m ↦
          rightAct (g i.succ * suffixProd g i.succ) w - rightAct (suffixProd g i.succ) w) =
          fun i : Fin m ↦
            rightAct (g i.succ * suffixProd (fun j : Fin m ↦ g j.succ) i) w -
              rightAct (suffixProd (fun j : Fin m ↦ g j.succ) i) w := by
      ext i
      have hs : suffixProd g i.succ = suffixProd (fun j : Fin m ↦ g j.succ) i := by
        simp [suffixProd_def, List.ofFn_succ]
      rw [hs]
    rw [htail, sum_telescoping_suffixProd (fun j : Fin m ↦ g j.succ) w]
    have h0 : g 0 * suffixProd g 0 = monodromyProd g := mul_suffixProd_zero g
    have h1 : suffixProd g 0 = monodromyProd (fun j : Fin m ↦ g j.succ) := by
      simp [suffixProd_def, monodromyProd_def, List.ofFn_succ]
    rw [h0, h1]
    abel

/-- Telescoping evaluation of `cocycleSum g` on coboundary vectors `coboundaryMap g w`. -/
@[simp, grind =]
theorem cocycleSum_coboundaryMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : V) :
    cocycleSum g (coboundaryMap g w) = rightAct (monodromyProd g) w - w := by
  have hterm :
      (fun i : Fin r ↦ rightAct (suffixProd g i) (coboundaryMap g w i)) =
        fun i : Fin r ↦ rightAct (g i * suffixProd g i) w - rightAct (suffixProd g i) w := by
    ext i
    simp [coboundaryMap_apply, rightAct_sub, rightAct_mul]
  rw [cocycleSum_def, hterm]
  exact sum_telescoping_suffixProd g w

/-- Submodule of `Fin r → V` whose `i`-th coordinate lies in the range of `(g i).unop - id`. -/
def parabolicImageSubmodule (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) : Submodule k (Fin r → V) :=
  Submodule.pi Set.univ fun i ↦ LinearMap.range (rightActLinear (g i) - LinearMap.id)

/-- Definitional characterization of `parabolicImageSubmodule`. -/
theorem parabolicImageSubmodule_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicImageSubmodule g =
      Submodule.pi Set.univ fun i ↦ LinearMap.range (rightActLinear (g i) - LinearMap.id) :=
  (rfl)

/-- Membership criterion for `parabolicImageSubmodule g`. -/
@[simp, grind =]
theorem mem_parabolicImageSubmodule {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} {v : Fin r → V} :
    v ∈ parabolicImageSubmodule g ↔
      ∀ i : Fin r, v i ∈ LinearMap.range ((g i).unop.toLinearMap - LinearMap.id) := by
  simp [parabolicImageSubmodule_def, Submodule.mem_pi, rightActLinear_def]

/-- The Dettweiler--Wewers parabolic cocycle module `H_g` inside `Fin r → V`: tuples in
`parabolicImageSubmodule g` satisfying `cocycleSum g v = 0`. -/
def parabolicHSubmodule (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) : Submodule k (Fin r → V) :=
  parabolicImageSubmodule g ⊓ LinearMap.ker (cocycleSumLinear g)

/-- Definitional formula for `parabolicHSubmodule`. -/
theorem parabolicHSubmodule_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicHSubmodule g = parabolicImageSubmodule g ⊓ LinearMap.ker (cocycleSumLinear g) :=
  (rfl)

/-- Membership criterion for `parabolicHSubmodule g`. -/
@[simp, grind =]
theorem mem_parabolicHSubmodule {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} {v : Fin r → V} :
    v ∈ parabolicHSubmodule g ↔ v ∈ parabolicImageSubmodule g ∧ cocycleSum g v = 0 := by
  simp [parabolicHSubmodule_def]

/-- The Dettweiler--Wewers coboundary submodule `E_g` inside `Fin r → V`, defined as the range
of `coboundaryMap g`. -/
def parabolicESubmodule (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) : Submodule k (Fin r → V) :=
  LinearMap.range (coboundaryMap g)

/-- Definitional formula for `parabolicESubmodule`. -/
theorem parabolicESubmodule_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicESubmodule g = LinearMap.range (coboundaryMap g) := (rfl)

/-- Membership criterion for `parabolicESubmodule g`. -/
@[simp, grind =]
theorem mem_parabolicESubmodule {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} {v : Fin r → V} :
    v ∈ parabolicESubmodule g ↔ ∃ w : V, ∀ i : Fin r, rightAct (g i) w - w = v i := by
  simp [parabolicESubmodule_def, LinearMap.mem_range, funext_iff]

/-- `parabolicESubmodule g` is always contained in `parabolicImageSubmodule g`. -/
theorem parabolicESubmodule_le_parabolicImageSubmodule (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicESubmodule g ≤ parabolicImageSubmodule g := by
  rintro v hv
  rw [mem_parabolicESubmodule] at hv
  rcases hv with ⟨w, hw⟩
  rw [mem_parabolicImageSubmodule]
  intro i
  exact ⟨w, hw i⟩

/-- Whenever `monodromyProd g = 1`, the coboundary submodule `E_g` is contained in `H_g`. -/
theorem parabolicESubmodule_le_parabolicHSubmodule {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) : parabolicESubmodule g ≤ parabolicHSubmodule g := by
  rintro v hv
  rw [mem_parabolicHSubmodule]
  refine ⟨parabolicESubmodule_le_parabolicImageSubmodule g hv, ?_⟩
  rw [mem_parabolicESubmodule] at hv
  rcases hv with ⟨w, hw⟩
  have hveq : v = coboundaryMap g w := funext fun i ↦ (hw i).symm
  rw [hveq, cocycleSum_coboundaryMap, hg, rightAct_one, sub_self]

/-- The parabolic quotient module `W_g = H_g / E_g` (defined unconditionally as the quotient of
`parabolicHSubmodule g` by the comap of `parabolicESubmodule g`). -/
abbrev ParabolicQuotient (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :=
  parabolicHSubmodule g ⧸ (parabolicESubmodule g).comap (parabolicHSubmodule g).subtype

/-- Canonical congruence isomorphism `ParabolicQuotient g₁ ≃ₗ[k] ParabolicQuotient g₂` induced
by an equality `g₁ = g₂`. -/
def parabolicQuotientCongr {g₁ g₂ : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (h : g₁ = g₂) :
    ParabolicQuotient g₁ ≃ₗ[k] ParabolicQuotient g₂ := by
  subst h
  exact LinearEquiv.refl k _

/-- Congruence along `rfl` is the identity equivalence. -/
@[simp]
theorem parabolicQuotientCongr_rfl (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicQuotientCongr (rfl : g = g) = LinearEquiv.refl k (ParabolicQuotient g) := rfl

/-- Applying `parabolicQuotientCongr` to a quotient class transports the representative. -/
@[simp, grind =]
theorem parabolicQuotientCongr_mk {g₁ g₂ : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (h : g₁ = g₂)
    (v : parabolicHSubmodule g₁) :
    parabolicQuotientCongr h (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨v.1, h ▸ v.2⟩ := by
  subst h
  rfl

/-- Composition law for `parabolicQuotientCongr`. -/
@[simp]
theorem parabolicQuotientCongr_trans {g₁ g₂ g₃ : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (h₁₂ : g₁ = g₂) (h₂₃ : g₂ = g₃) :
    (parabolicQuotientCongr h₁₂).trans (parabolicQuotientCongr h₂₃) =
      parabolicQuotientCongr (h₁₂.trans h₂₃) := by
  subst h₁₂
  subst h₂₃
  rfl

end Modules

end ParabolicSubmodules

/-! ### 4. Diagonal Conjugation Equivalence `parabolicPsiEquiv` -/

section PsiEquiv

variable {r : ℕ} {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- Ambient diagonal-conjugation linear equivalence on `Fin r → V` attached to
`h : (V ≃ₗ[k] V)ᵐᵒᵖ`, sending `v ↦ (i ↦ rightAct h⁻¹ (v i))`. -/
def ambientPsiEquiv (h : (V ≃ₗ[k] V)ᵐᵒᵖ) : (Fin r → V) ≃ₗ[k] (Fin r → V) where
  toFun v i := rightAct h⁻¹ (v i)
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp
  invFun v i := rightAct h (v i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

/-- Definitional formula for `ambientPsiEquiv`. -/
theorem ambientPsiEquiv_def (h : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) (i : Fin r) :
    ambientPsiEquiv h v i = rightAct h⁻¹ (v i) := rfl

/-- Applying `ambientPsiEquiv h` evaluates `rightAct h⁻¹` coordinatewise. -/
@[simp, grind =]
theorem ambientPsiEquiv_apply (h : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) (i : Fin r) :
    ambientPsiEquiv h v i = rightAct h⁻¹ (v i) := rfl

/-- Applying `(ambientPsiEquiv h).symm` evaluates `rightAct h` coordinatewise. -/
@[simp, grind =]
theorem ambientPsiEquiv_symm_apply (h : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) (i : Fin r) :
    (ambientPsiEquiv h).symm v i = rightAct h (v i) := rfl

/-- `ambientPsiEquiv 1` is the identity equivalence. -/
@[simp]
theorem ambientPsiEquiv_one :
    ambientPsiEquiv (r := r) (k := k) (V := V) 1 = LinearEquiv.refl k (Fin r → V) := by
  ext v i
  simp

/-- Multiplicativity of `ambientPsiEquiv` on products `h₁ * h₂`. -/
theorem ambientPsiEquiv_mul (h₁ h₂ : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    ambientPsiEquiv (r := r) (k := k) (V := V) (h₁ * h₂) =
      (ambientPsiEquiv h₂).trans (ambientPsiEquiv h₁) := by
  ext v i
  simp [mul_inv_rev]

/-- `ambientPsiEquiv h` conjugates `cocycleSum` by `rightAct h⁻¹`. -/
@[simp, grind =]
theorem cocycleSum_ambientPsiEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h : (V ≃ₗ[k] V)ᵐᵒᵖ)
    (v : Fin r → V) :
    cocycleSum (conjTuple h g) (ambientPsiEquiv h v) = rightAct h⁻¹ (cocycleSum g v) := by
  rw [cocycleSum_def, cocycleSum_def, rightAct_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [suffixProd_conjTuple, ambientPsiEquiv_apply, ← rightAct_def, ← rightAct_mul, mul_assoc,
    inv_mul_cancel_left, rightAct_mul]

/-- `ambientPsiEquiv h` preserves membership in `parabolicImageSubmodule` under `conjTuple h`. -/
@[grind =]
theorem ambientPsiEquiv_mem_parabolicImageSubmodule_iff (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (h : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) :
    ambientPsiEquiv h v ∈ parabolicImageSubmodule (conjTuple h g) ↔
      v ∈ parabolicImageSubmodule g := by
  simp only [mem_parabolicImageSubmodule, LinearMap.mem_range, LinearMap.sub_apply,
    LinearEquiv.coe_coe, LinearMap.id_apply, ambientPsiEquiv_apply, conjTuple_apply]
  refine ⟨fun hw i ↦ ?_, fun hw i ↦ ?_⟩
  · rcases hw i with ⟨u, hu⟩
    change rightAct (h * g i * h⁻¹) u - u = rightAct h⁻¹ (v i) at hu
    refine ⟨rightAct h u, ?_⟩
    have hu' := congrArg (rightAct h) hu
    rw [rightAct_sub, ← rightAct_mul, ← rightAct_mul, mul_assoc, mul_assoc, inv_mul_cancel,
      mul_one, rightAct_mul, rightAct_one] at hu'
    exact hu'
  · rcases hw i with ⟨u, hu⟩
    change rightAct (g i) u - u = v i at hu
    refine ⟨rightAct h⁻¹ u, ?_⟩
    have hu' := congrArg (rightAct h⁻¹) hu
    rw [rightAct_sub, ← rightAct_mul] at hu'
    change rightAct (h * g i * h⁻¹) (rightAct h⁻¹ u) - rightAct h⁻¹ u = rightAct h⁻¹ (v i)
    rw [← rightAct_mul, mul_assoc, inv_mul_cancel_left, rightAct_mul]
    exact hu'

/-- `ambientPsiEquiv h` preserves membership in `parabolicHSubmodule` under `conjTuple h`. -/
@[grind =]
theorem ambientPsiEquiv_mem_parabolicHSubmodule_iff (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (h : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) :
    ambientPsiEquiv h v ∈ parabolicHSubmodule (conjTuple h g) ↔ v ∈ parabolicHSubmodule g := by
  simp only [mem_parabolicHSubmodule, ambientPsiEquiv_mem_parabolicImageSubmodule_iff,
    cocycleSum_ambientPsiEquiv]
  refine and_congr_right fun _ ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · simpa using congrArg (rightAct h) hz
  · rw [hz, rightAct_zero]

/-- `ambientPsiEquiv h` preserves membership in `parabolicESubmodule` under `conjTuple h`. -/
@[grind =]
theorem ambientPsiEquiv_mem_parabolicESubmodule_iff (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (h : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : Fin r → V) :
    ambientPsiEquiv h v ∈ parabolicESubmodule (conjTuple h g) ↔ v ∈ parabolicESubmodule g := by
  simp only [mem_parabolicESubmodule, ambientPsiEquiv_apply, conjTuple_apply]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨rightAct h w, fun i ↦ ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨rightAct h⁻¹ w, fun i ↦ ?_⟩⟩
  · have hi := congrArg (rightAct h) (hw i)
    simpa [rightAct_sub, ← rightAct_mul, mul_assoc] using hi
  · have hi := congrArg (rightAct h⁻¹) (hw i)
    simpa [rightAct_sub, ← rightAct_mul, mul_assoc] using hi

/-- Induced linear equivalence `parabolicHSubmodule g ≃ₗ[k] parabolicHSubmodule (conjTuple h g)`
from `ambientPsiEquiv h`. -/
def parabolicHSubmodulePsiEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicHSubmodule g ≃ₗ[k] parabolicHSubmodule (conjTuple h g) where
  toFun v := ⟨ambientPsiEquiv h v.1,
    (ambientPsiEquiv_mem_parabolicHSubmodule_iff g h v.1).mpr v.2⟩
  map_add' u v := Subtype.ext (map_add (ambientPsiEquiv h) u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul (ambientPsiEquiv h) c v.1)
  invFun v := ⟨(ambientPsiEquiv h).symm v.1, by
    refine (ambientPsiEquiv_mem_parabolicHSubmodule_iff g h _).mp ?_
    simp⟩
  left_inv v := Subtype.ext ((ambientPsiEquiv h).symm_apply_apply v.1)
  right_inv v := Subtype.ext ((ambientPsiEquiv h).apply_symm_apply v.1)

/-- Applying `parabolicHSubmodulePsiEquiv g h` acts on the underlying vector via
`ambientPsiEquiv h`. -/
@[simp, grind =]
theorem parabolicHSubmodulePsiEquiv_apply_val (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (h : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : parabolicHSubmodule g) :
    (parabolicHSubmodulePsiEquiv g h v).1 = ambientPsiEquiv h v.1 := rfl

/-- Applying `(parabolicHSubmodulePsiEquiv g h).symm` acts on the underlying vector via
`(ambientPsiEquiv h).symm`. -/
@[simp, grind =]
theorem parabolicHSubmodulePsiEquiv_symm_apply_val (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (h : (V ≃ₗ[k] V)ᵐᵒᵖ) (v : parabolicHSubmodule (conjTuple h g)) :
    ((parabolicHSubmodulePsiEquiv g h).symm v).1 = (ambientPsiEquiv h).symm v.1 := rfl

/-- Conjugation `ambientPsiEquiv h` maps the coboundary submodule inside `H_g` onto the
coboundary submodule inside `H_{conjTuple h g}`. -/
theorem comap_parabolicESubmodule_map_psi (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (h : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    ((parabolicESubmodule g).comap (parabolicHSubmodule g).subtype).map
      (parabolicHSubmodulePsiEquiv g h).toLinearMap =
      (parabolicESubmodule (conjTuple h g)).comap
        (parabolicHSubmodule (conjTuple h g)).subtype := by
  ext ⟨v, hv⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨u, hu⟩, hue, heq⟩
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    rw [parabolicHSubmodulePsiEquiv_apply_val] at hval
    rw [← hval]
    exact (ambientPsiEquiv_mem_parabolicESubmodule_iff g h u).mpr hue
  · intro hve
    refine ⟨(parabolicHSubmodulePsiEquiv g h).symm ⟨v, hv⟩, ?_,
      (parabolicHSubmodulePsiEquiv g h).apply_symm_apply ⟨v, hv⟩⟩
    rw [parabolicHSubmodulePsiEquiv_symm_apply_val]
    refine (ambientPsiEquiv_mem_parabolicESubmodule_iff g h _).mp ?_
    simpa using hve

/-- The canonical diagonal conjugation isomorphism
`\bar{\Psi}(g, h) : ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (conjTuple h g)`. -/
def parabolicPsiEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (conjTuple h g) :=
  Submodule.Quotient.equiv _ _ (parabolicHSubmodulePsiEquiv g h)
    (comap_parabolicESubmodule_map_psi g h)

/-- Definitional formula for `parabolicPsiEquiv g h`. -/
theorem parabolicPsiEquiv_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicPsiEquiv g h =
      Submodule.Quotient.equiv _ _ (parabolicHSubmodulePsiEquiv g h)
        (comap_parabolicESubmodule_map_psi g h) := (rfl)

/-- Applying `parabolicPsiEquiv g h` on a quotient class `Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem parabolicPsiEquiv_mk (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h : (V ≃ₗ[k] V)ᵐᵒᵖ)
    (v : parabolicHSubmodule g) :
    parabolicPsiEquiv g h (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (parabolicHSubmodulePsiEquiv g h v) := (rfl)

/-- Applying `(parabolicPsiEquiv g h).symm` on a quotient class `Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem parabolicPsiEquiv_symm_mk (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h : (V ≃ₗ[k] V)ᵐᵒᵖ)
    (v : parabolicHSubmodule (conjTuple h g)) :
    (parabolicPsiEquiv g h).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((parabolicHSubmodulePsiEquiv g h).symm v) := (rfl)

/-- Conjugation by `h = 1` acts trivially on `ParabolicQuotient g`. -/
theorem parabolicPsiEquiv_one (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    (parabolicPsiEquiv g 1).trans (parabolicQuotientCongr (conjTuple_one g)) =
      LinearEquiv.refl k (ParabolicQuotient g) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearEquiv.trans_apply, parabolicPsiEquiv_mk, parabolicQuotientCongr_mk,
    LinearEquiv.refl_apply, Submodule.Quotient.eq]
  have hval : (parabolicHSubmodulePsiEquiv g 1 v).1 = v.1 := by
    simp [ambientPsiEquiv_one]
  change (⟨(parabolicHSubmodulePsiEquiv g 1 v).1, _⟩ : parabolicHSubmodule g) - v ∈ _
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hval, sub_self]
  exact zero_mem _

/-- Composition law for `parabolicPsiEquiv` under multiplication `h₁ * h₂`. -/
theorem parabolicPsiEquiv_mul (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h₁ h₂ : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    (parabolicPsiEquiv g (h₁ * h₂)).trans (parabolicQuotientCongr (conjTuple_mul h₁ h₂ g)) =
      (parabolicPsiEquiv g h₂).trans (parabolicPsiEquiv (conjTuple h₂ g) h₁) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearEquiv.trans_apply, parabolicPsiEquiv_mk, parabolicQuotientCongr_mk,
    Submodule.Quotient.eq]
  have hval :
      (parabolicHSubmodulePsiEquiv g (h₁ * h₂) v).1 =
        (parabolicHSubmodulePsiEquiv (conjTuple h₂ g) h₁ (parabolicHSubmodulePsiEquiv g h₂ v)).1 :=
    congrArg (fun e : (Fin r → V) ≃ₗ[k] (Fin r → V) ↦ e v.1) (ambientPsiEquiv_mul h₁ h₂)
  change (⟨(parabolicHSubmodulePsiEquiv g (h₁ * h₂) v).1, _⟩ :
      parabolicHSubmodule (conjTuple h₁ (conjTuple h₂ g))) -
    parabolicHSubmodulePsiEquiv (conjTuple h₂ g) h₁ (parabolicHSubmodulePsiEquiv g h₂ v) ∈ _
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hval, sub_self]
  exact zero_mem _

end PsiEquiv

end TauCeti.BraidGroup
