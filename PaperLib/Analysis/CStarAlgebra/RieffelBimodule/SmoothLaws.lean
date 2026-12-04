/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.RieffelBimodule.RieffelAssoc

import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Rieffel–Li Heisenberg Bimodules: Smooth Bimodule Laws and Dense Embedding

Part 5 of the Rieffel–Li Heisenberg bimodule construction on
$\mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q, \mathbb{C})$:

1. **Smooth bimodule algebraic laws**: `rightSmoothAct` and `leftSmoothAct` satisfy unit,
   zero, additivity, linearity, multiplicativity, and bimodule commutativity on `Space p q`,
   and `rightSmoothInner` / `leftSmoothInner` satisfy additivity, linearity, star-symmetry,
   and equivariance.
2. **Dense smooth embedding into $C^*_r(\mathbb{Z}^n, \omega_\theta)$**:
   `smoothToTwistedGroupCStar hθ : SmoothTorus n θ →⋆ₐ[ℂ] TwistedGroupCStar _ (torusCocycle θ)`
   sending $a \mapsto \sum_k a_k \lambda^{\omega_\theta}_k$, injective with dense range and
   intertwining `twistedGroupTrace` with the constant coefficient $a_0$.
3. **Faithful-trace positivity criterion**: in any unital $C^*$-algebra $A$ with a faithful
   tracial state $\tau$ and dense $*$-subalgebra $A_0$, a self-adjoint element $x \in A$ satisfies
   $0 \le x$ whenever $0 \le \tau(a^* x a)$ for all $a \in A_0$.

## Main declarations

- `CStarAlgebra.RieffelHeisenberg.rightSmoothAct_mul`, `leftSmoothAct_mul`,
  `leftSmoothAct_rightSmoothAct_comm`: smooth bimodule action axioms on `Space p q`.
- `CStarAlgebra.RieffelHeisenberg.rightSmoothInner_rightSmoothAct`,
  `leftSmoothInner_leftSmoothAct`, `star_rightSmoothInner`, `star_leftSmoothInner`: smooth inner
  product algebraic laws.
- `CStarAlgebra.RieffelHeisenberg.smoothToTwistedGroupCStar`: injective dense $*$-embedding of
  `SmoothTorus n θ` into `TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)`.
- `CStarAlgebra.RieffelHeisenberg.nonneg_of_faithful_tracial_quad_nonneg`: faithful-trace
  positivity criterion on dense $*$-subalgebras.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Real SchwartzMap Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 1: Smooth Bimodule Algebraic Laws on `Space p q` -/

section SmoothBimoduleLaws

private lemma summable_rightSmoothAct_eval {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (f : Space p q) (a : SmoothTorus n (D.γFin h))
    (x : RealSpace p) (m : DiscSpace q) :
    Summable fun k : Fin n → ℤ ↦ a.coeff k * (rightWeyl D (ofFinLat h k) f).eval x m := by
  obtain ⟨r, K, _, hbd⟩ := rightWeyl_seminorm_poly_growth h D f 0 0 0
  refine (a.summable_weight r |>.mul_right K).of_norm_bounded fun k ↦ ?_
  rw [norm_mul]
  have h1 : ‖(rightWeyl D (ofFinLat h k) f).eval x m‖ ≤ K * (1 + (latLen k : ℝ)) ^ r := by
    have hsem : ‖(rightWeyl D (ofFinLat h k) f).eval x m‖ ≤
        SchwartzMap.seminorm ℝ 0 0 ((rightWeyl D (ofFinLat h k) f).slice m) := by
      simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 0 0 ((rightWeyl D (ofFinLat h k) f).slice m) x
    have hb := hbd k m
    simp only [pow_zero, one_mul] at hb
    exact hsem.trans hb
  calc ‖a.coeff k‖ * ‖(rightWeyl D (ofFinLat h k) f).eval x m‖
      ≤ ‖a.coeff k‖ * (K * (1 + (latLen k : ℝ)) ^ r) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (1 + (latLen k : ℝ)) ^ r * ‖a.coeff k‖ * K := by ring

private lemma summable_leftSmoothAct_eval {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (b : SmoothTorus n (D.γDualFin h)) (f : Space p q)
    (x : RealSpace p) (m : DiscSpace q) :
    Summable fun k : Fin n → ℤ ↦ b.coeff k * (leftWeyl D (ofFinLat h k) f).eval x m := by
  obtain ⟨r, K, _, hbd⟩ := leftWeyl_seminorm_poly_growth h D f 0 0 0
  refine (b.summable_weight r |>.mul_right K).of_norm_bounded fun k ↦ ?_
  rw [norm_mul]
  have h1 : ‖(leftWeyl D (ofFinLat h k) f).eval x m‖ ≤ K * (1 + (latLen k : ℝ)) ^ r := by
    have hsem : ‖(leftWeyl D (ofFinLat h k) f).eval x m‖ ≤
        SchwartzMap.seminorm ℝ 0 0 ((leftWeyl D (ofFinLat h k) f).slice m) := by
      simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 0 0 ((leftWeyl D (ofFinLat h k) f).slice m) x
    have hb := hbd k m
    simp only [pow_zero, one_mul] at hb
    exact hsem.trans hb
  calc ‖b.coeff k‖ * ‖(leftWeyl D (ofFinLat h k) f).eval x m‖
      ≤ ‖b.coeff k‖ * (K * (1 + (latLen k : ℝ)) ^ r) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (1 + (latLen k : ℝ)) ^ r * ‖b.coeff k‖ * K := by ring

/-- `rightSmoothAct` by `1` is the identity. -/
@[simp] lemma rightSmoothAct_one {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) : rightSmoothAct h D f 1 = f := by
  ext m x
  change (rightSmoothAct h D f 1).eval x m = f.eval x m
  rw [rightSmoothAct_eval, tsum_eq_single (0 : Fin n → ℤ)]
  · simp [SmoothTorus.one_coeff]
  · intro k hk; simp [SmoothTorus.one_coeff, hk]

/-- `leftSmoothAct` by `1` is the identity. -/
@[simp] lemma leftSmoothAct_one {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) : leftSmoothAct h D 1 f = f := by
  ext m x
  change (leftSmoothAct h D 1 f).eval x m = f.eval x m
  rw [leftSmoothAct_eval, tsum_eq_single (0 : Fin n → ℤ)]
  · simp [SmoothTorus.one_coeff]
  · intro k hk; simp [SmoothTorus.one_coeff, hk]

/-- `rightSmoothAct` by `0` is `0`. -/
@[simp] lemma rightSmoothAct_zero_right {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (f : Space p q) : rightSmoothAct h D f 0 = 0 := by
  ext m x
  change (rightSmoothAct h D f 0).eval x m = 0
  rw [rightSmoothAct_eval]; simp

/-- `leftSmoothAct` by `0` is `0`. -/
@[simp] lemma leftSmoothAct_zero_left {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (f : Space p q) : leftSmoothAct h D 0 f = 0 := by
  ext m x
  change (leftSmoothAct h D 0 f).eval x m = 0
  rw [leftSmoothAct_eval]; simp

/-- `rightSmoothAct` on `0` is `0`. -/
@[simp] lemma rightSmoothAct_zero_left {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (a : SmoothTorus n (D.γFin h)) :
    rightSmoothAct h D 0 a = 0 := by
  ext m x
  change (rightSmoothAct h D 0 a).eval x m = 0
  rw [rightSmoothAct_eval]
  have hzero : ∀ k : Fin n → ℤ,
      a.coeff k * (rightWeyl D (ofFinLat h k) 0).eval x m = 0 := fun k ↦ by
    have h0 : (rightWeyl D (ofFinLat h k) 0).eval x m = 0 := by
      have := rightWeyl_smul D (ofFinLat h k) (0 : ℂ) (0 : Space p q)
      simp only [zero_smul] at this
      exact congrArg (fun g : Space p q ↦ g.eval x m) this
    rw [h0, mul_zero]
  simp_rw [hzero]; exact tsum_zero

/-- `leftSmoothAct` on `0` is `0`. -/
@[simp] lemma leftSmoothAct_zero_right {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (b : SmoothTorus n (D.γDualFin h)) :
    leftSmoothAct h D b 0 = 0 := by
  ext m x
  change (leftSmoothAct h D b 0).eval x m = 0
  rw [leftSmoothAct_eval]
  have hzero : ∀ k : Fin n → ℤ, b.coeff k * (leftWeyl D (ofFinLat h k) 0).eval x m = 0 := fun k ↦ by
    have h0 : (leftWeyl D (ofFinLat h k) 0).eval x m = 0 := by
      have := leftWeyl_smul D (ofFinLat h k) (0 : ℂ) (0 : Space p q)
      simp only [zero_smul] at this
      exact congrArg (fun g : Space p q ↦ g.eval x m) this
    rw [h0, mul_zero]
  simp_rw [hzero]; exact tsum_zero

/-- `rightSmoothAct` is additive in the module element. -/
lemma rightSmoothAct_add_left {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) (a : SmoothTorus n (D.γFin h)) :
    rightSmoothAct h D (f + g) a = rightSmoothAct h D f a + rightSmoothAct h D g a := by
  ext m x
  change (rightSmoothAct h D (f + g) a).eval x m =
    (rightSmoothAct h D f a).eval x m + (rightSmoothAct h D g a).eval x m
  rw [rightSmoothAct_eval, rightSmoothAct_eval, rightSmoothAct_eval,
    ← (summable_rightSmoothAct_eval h D f a x m).tsum_add
      (summable_rightSmoothAct_eval h D g a x m)]
  refine tsum_congr fun k ↦ ?_
  rw [rightWeyl_add]
  change a.coeff k * ((rightWeyl D _ f).eval x m + (rightWeyl D _ g).eval x m) = _
  ring

/-- `rightSmoothAct` is additive in the algebra element. -/
lemma rightSmoothAct_add_right {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (a b : SmoothTorus n (D.γFin h)) :
    rightSmoothAct h D f (a + b) = rightSmoothAct h D f a + rightSmoothAct h D f b := by
  ext m x
  change (rightSmoothAct h D f (a + b)).eval x m =
    (rightSmoothAct h D f a).eval x m + (rightSmoothAct h D f b).eval x m
  rw [rightSmoothAct_eval, rightSmoothAct_eval, rightSmoothAct_eval,
    ← (summable_rightSmoothAct_eval h D f a x m).tsum_add
      (summable_rightSmoothAct_eval h D f b x m)]
  refine tsum_congr fun k ↦ ?_
  simp only [SmoothTorus.add_coeff]; ring

/-- `rightSmoothAct` is `ℂ`-linear in the module element. -/
lemma rightSmoothAct_smul_left {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (c : ℂ) (f : Space p q) (a : SmoothTorus n (D.γFin h)) :
    rightSmoothAct h D (c • f) a = c • rightSmoothAct h D f a := by
  ext m x
  change (rightSmoothAct h D (c • f) a).eval x m = c * (rightSmoothAct h D f a).eval x m
  rw [rightSmoothAct_eval, rightSmoothAct_eval, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [rightWeyl_smul]; change a.coeff k * (c * (rightWeyl D _ f).eval x m) = _; ring

/-- `rightSmoothAct` is `ℂ`-linear in the algebra element. -/
lemma rightSmoothAct_smul_right {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (c : ℂ) (f : Space p q) (a : SmoothTorus n (D.γFin h)) :
    rightSmoothAct h D f (c • a) = c • rightSmoothAct h D f a := by
  ext m x
  change (rightSmoothAct h D f (c • a)).eval x m = c * (rightSmoothAct h D f a).eval x m
  rw [rightSmoothAct_eval, rightSmoothAct_eval, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [SmoothTorus.smul_coeff]; ring

/-- `leftSmoothAct` is additive in the algebra element. -/
lemma leftSmoothAct_add_left {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b₁ b₂ : SmoothTorus n (D.γDualFin h)) (f : Space p q) :
    leftSmoothAct h D (b₁ + b₂) f = leftSmoothAct h D b₁ f + leftSmoothAct h D b₂ f := by
  ext m x
  change (leftSmoothAct h D (b₁ + b₂) f).eval x m =
    (leftSmoothAct h D b₁ f).eval x m + (leftSmoothAct h D b₂ f).eval x m
  rw [leftSmoothAct_eval, leftSmoothAct_eval, leftSmoothAct_eval,
    ← (summable_leftSmoothAct_eval h D b₁ f x m).tsum_add
      (summable_leftSmoothAct_eval h D b₂ f x m)]
  refine tsum_congr fun k ↦ ?_
  simp only [SmoothTorus.add_coeff]; ring

/-- `leftSmoothAct` is additive in the module element. -/
lemma leftSmoothAct_add_right {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f g : Space p q) :
    leftSmoothAct h D b (f + g) = leftSmoothAct h D b f + leftSmoothAct h D b g := by
  ext m x
  change (leftSmoothAct h D b (f + g)).eval x m =
    (leftSmoothAct h D b f).eval x m + (leftSmoothAct h D b g).eval x m
  rw [leftSmoothAct_eval, leftSmoothAct_eval, leftSmoothAct_eval,
    ← (summable_leftSmoothAct_eval h D b f x m).tsum_add
      (summable_leftSmoothAct_eval h D b g x m)]
  refine tsum_congr fun k ↦ ?_
  rw [leftWeyl_add]
  change b.coeff k * ((leftWeyl D _ f).eval x m + (leftWeyl D _ g).eval x m) = _
  ring

/-- `leftSmoothAct` is `ℂ`-linear in the algebra element. -/
lemma leftSmoothAct_smul_left {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (c : ℂ) (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) :
    leftSmoothAct h D (c • b) f = c • leftSmoothAct h D b f := by
  ext m x
  change (leftSmoothAct h D (c • b) f).eval x m = c * (leftSmoothAct h D b f).eval x m
  rw [leftSmoothAct_eval, leftSmoothAct_eval, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [SmoothTorus.smul_coeff]; ring

/-- `leftSmoothAct` is `ℂ`-linear in the module element. -/
lemma leftSmoothAct_smul_right {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (c : ℂ) (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) :
    leftSmoothAct h D b (c • f) = c • leftSmoothAct h D b f := by
  ext m x
  change (leftSmoothAct h D b (c • f)).eval x m = c * (leftSmoothAct h D b f).eval x m
  rw [leftSmoothAct_eval, leftSmoothAct_eval, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [leftWeyl_smul]; change b.coeff k * (c * (leftWeyl D _ f).eval x m) = _; ring

/-- `rightSmoothAct` on a Fourier basis mode `SmoothTorus.basis k` equals `rightWeyl`. -/
@[simp] lemma rightSmoothAct_basis {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (k : Fin n → ℤ) :
    rightSmoothAct h D f (SmoothTorus.basis k) = rightWeyl D (ofFinLat h k) f := by
  ext m x
  change (rightSmoothAct h D f (SmoothTorus.basis k)).eval x m =
    (rightWeyl D (ofFinLat h k) f).eval x m
  rw [rightSmoothAct_eval, tsum_eq_single k]
  · simp [SmoothTorus.basis_coeff]
  · intro j hj; simp [SmoothTorus.basis_coeff, hj]

/-- `leftSmoothAct` on a Fourier basis mode `SmoothTorus.basis k` equals `leftWeyl`. -/
@[simp] lemma leftSmoothAct_basis {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (k : Fin n → ℤ) (f : Space p q) :
    leftSmoothAct h D (SmoothTorus.basis k) f = leftWeyl D (ofFinLat h k) f := by
  ext m x
  change (leftSmoothAct h D (SmoothTorus.basis k) f).eval x m =
    (leftWeyl D (ofFinLat h k) f).eval x m
  rw [leftSmoothAct_eval, tsum_eq_single k]
  · simp [SmoothTorus.basis_coeff]
  · intro j hj; simp [SmoothTorus.basis_coeff, hj]

/-- Action of a single `rightWeyl D (ofFinLat h k₂)` on `rightSmoothAct h D f a`. -/
lemma rightWeyl_rightSmoothAct_eval {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (a : SmoothTorus n (D.γFin h)) (k₂ : Fin n → ℤ)
    (x : RealSpace p) (m : DiscSpace q) :
    (rightWeyl D (ofFinLat h k₂) (rightSmoothAct h D f a)).eval x m =
      ∑' k₁ : Fin n → ℤ,
        a.coeff k₁ * (rightWeyl D (ofFinLat h k₂) (rightWeyl D (ofFinLat h k₁) f)).eval x m := by
  set v := D.embedT *ᵥ SymplecticFrame.castLat (ofFinLat h k₂)
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  set c : ℂ := ePhase (-dotProduct v (J' *ᵥ v) / 2) *
    ePhase (⟪x, projDualReal v⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * projDualDisc v j)
  have heval : ∀ g : Space p q, (rightWeyl D (ofFinLat h k₂) g).eval x m =
      c * g.eval (x - projReal v) (m - fun j ↦ (ofFinLat h k₂) (Sum.inr j)) := fun g ↦ by
    change ePhase (-dotProduct v (J' *ᵥ v) / 2) *
      (heisenbergOp (projReal v) (projDualReal v) (fun j ↦ (ofFinLat h k₂) (Sum.inr j))
        (projDualDisc v) g).eval x m = _
    rw [heisenbergOp_eval, mul_assoc]
  rw [heval, rightSmoothAct_eval, ← tsum_mul_left]
  refine tsum_congr fun k₁ ↦ ?_
  rw [heval]; ring

/-- Action of a single `leftWeyl D (ofFinLat h k₁)` on `leftSmoothAct h D b f`. -/
lemma leftWeyl_leftSmoothAct_eval {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) (k₁ : Fin n → ℤ)
    (x : RealSpace p) (m : DiscSpace q) :
    (leftWeyl D (ofFinLat h k₁) (leftSmoothAct h D b f)).eval x m =
      ∑' k₂ : Fin n → ℤ,
        b.coeff k₂ * (leftWeyl D (ofFinLat h k₁) (leftWeyl D (ofFinLat h k₂) f)).eval x m := by
  set w := D.embedS *ᵥ SymplecticFrame.castLat (ofFinLat h k₁)
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  set c : ℂ := ePhase (-dotProduct w (J' *ᵥ w) / 2) *
    ePhase (⟪x, -projDualReal w⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * (-projDualDisc w) j)
  have heval : ∀ g : Space p q, (leftWeyl D (ofFinLat h k₁) g).eval x m =
      c * g.eval (x - -projReal w) (m - fun j ↦ -(ofFinLat h k₁) (Sum.inr j)) := fun g ↦ by
    change ePhase (-dotProduct w (J' *ᵥ w) / 2) *
      (heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -(ofFinLat h k₁) (Sum.inr j))
        (-projDualDisc w) g).eval x m = _
    rw [heisenbergOp_eval, mul_assoc]
  rw [heval, leftSmoothAct_eval, ← tsum_mul_left]
  refine tsum_congr fun k₂ ↦ ?_
  rw [heval]; ring

/-- Action of a single `leftWeyl D (ofFinLat h k₁)` on `rightSmoothAct h D f a`. -/
lemma leftWeyl_rightSmoothAct_eval {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (a : SmoothTorus n (D.γFin h)) (k₁ : Fin n → ℤ)
    (x : RealSpace p) (m : DiscSpace q) :
    (leftWeyl D (ofFinLat h k₁) (rightSmoothAct h D f a)).eval x m =
      ∑' k₂ : Fin n → ℤ,
        a.coeff k₂ * (leftWeyl D (ofFinLat h k₁) (rightWeyl D (ofFinLat h k₂) f)).eval x m := by
  set w := D.embedS *ᵥ SymplecticFrame.castLat (ofFinLat h k₁)
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  set c : ℂ := ePhase (-dotProduct w (J' *ᵥ w) / 2) *
    ePhase (⟪x, -projDualReal w⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * (-projDualDisc w) j)
  have heval : ∀ g : Space p q, (leftWeyl D (ofFinLat h k₁) g).eval x m =
      c * g.eval (x - -projReal w) (m - fun j ↦ -(ofFinLat h k₁) (Sum.inr j)) := fun g ↦ by
    change ePhase (-dotProduct w (J' *ᵥ w) / 2) *
      (heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -(ofFinLat h k₁) (Sum.inr j))
        (-projDualDisc w) g).eval x m = _
    rw [heisenbergOp_eval, mul_assoc]
  rw [heval, rightSmoothAct_eval, ← tsum_mul_left]
  refine tsum_congr fun k₂ ↦ ?_
  rw [heval]; ring

/-- Action of a single `rightWeyl D (ofFinLat h k₂)` on `leftSmoothAct h D b f`. -/
lemma rightWeyl_leftSmoothAct_eval {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) (k₂ : Fin n → ℤ)
    (x : RealSpace p) (m : DiscSpace q) :
    (rightWeyl D (ofFinLat h k₂) (leftSmoothAct h D b f)).eval x m =
      ∑' k₁ : Fin n → ℤ,
        b.coeff k₁ * (rightWeyl D (ofFinLat h k₂) (leftWeyl D (ofFinLat h k₁) f)).eval x m := by
  set v := D.embedT *ᵥ SymplecticFrame.castLat (ofFinLat h k₂)
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  set c : ℂ := ePhase (-dotProduct v (J' *ᵥ v) / 2) *
    ePhase (⟪x, projDualReal v⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * projDualDisc v j)
  have heval : ∀ g : Space p q, (rightWeyl D (ofFinLat h k₂) g).eval x m =
      c * g.eval (x - projReal v) (m - fun j ↦ (ofFinLat h k₂) (Sum.inr j)) := fun g ↦ by
    change ePhase (-dotProduct v (J' *ᵥ v) / 2) *
      (heisenbergOp (projReal v) (projDualReal v) (fun j ↦ (ofFinLat h k₂) (Sum.inr j))
        (projDualDisc v) g).eval x m = _
    rw [heisenbergOp_eval, mul_assoc]
  rw [heval, leftSmoothAct_eval, ← tsum_mul_left]
  refine tsum_congr fun k₁ ↦ ?_
  rw [heval]; ring

/-- Right module multiplicativity: `(f · a) · b = f · (a * b)`. -/
theorem rightSmoothAct_mul {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (a b : SmoothTorus n (D.γFin h)) :
    rightSmoothAct h D (rightSmoothAct h D f a) b = rightSmoothAct h D f (a * b) := by
  ext m x
  change (rightSmoothAct h D (rightSmoothAct h D f a) b).eval x m =
    (rightSmoothAct h D f (a * b)).eval x m
  rw [rightSmoothAct_eval, rightSmoothAct_eval]
  obtain ⟨r, K, _, hbd⟩ := rightWeyl_seminorm_poly_growth h D f 0 0 0
  have hval : ∀ k : Fin n → ℤ,
      ‖(rightWeyl D (ofFinLat h k) f).eval x m‖ ≤ K * (1 + (latLen k : ℝ)) ^ r := fun k ↦ by
    have hsem : ‖(rightWeyl D (ofFinLat h k) f).eval x m‖ ≤
        SchwartzMap.seminorm ℝ 0 0 ((rightWeyl D (ofFinLat h k) f).slice m) := by
      simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 0 0 ((rightWeyl D (ofFinLat h k) f).slice m) x
    have hb := hbd k m; simp only [pow_zero, one_mul] at hb
    exact hsem.trans hb
  let G : (Fin n → ℤ) × (Fin n → ℤ) → ℂ := fun pr ↦
    moyalPhase (D.γFin h) pr.2 (pr.1 - pr.2) * a.coeff pr.2 * b.coeff (pr.1 - pr.2) *
      (rightWeyl D (ofFinLat h pr.1) f).eval x m
  have hG_sum : Summable G := by
    refine ((SmoothTorus.summable_moyalTerm_weight r a b).mul_right K).of_norm_bounded fun pr ↦ ?_
    simp only [G, norm_mul, norm_moyalPhase, one_mul]
    calc ‖a.coeff pr.2‖ * ‖b.coeff (pr.1 - pr.2)‖ * ‖(rightWeyl D (ofFinLat h pr.1) f).eval x m‖
        ≤ ‖a.coeff pr.2‖ * ‖b.coeff (pr.1 - pr.2)‖ * (K * (1 + (latLen pr.1 : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left (hval pr.1) (by positivity)
      _ = (1 + (latLen pr.1 : ℝ)) ^ r * (‖a.coeff pr.2‖ * ‖b.coeff (pr.1 - pr.2)‖) * K := by ring
  let e : (Fin n → ℤ) × (Fin n → ℤ) ≃ (Fin n → ℤ) × (Fin n → ℤ) :=
    { toFun := fun pr ↦ (pr.2 + pr.1, pr.2)
      invFun := fun pr ↦ (pr.1 - pr.2, pr.2)
      left_inv := fun ⟨k₂, k₁⟩ ↦ Prod.ext (add_sub_cancel_left k₁ k₂) rfl
      right_inv := fun ⟨k, j⟩ ↦ Prod.ext (add_sub_cancel j k) rfl }
  have hL : (∑' k₂ : Fin n → ℤ, b.coeff k₂ *
        (rightWeyl D (ofFinLat h k₂) (rightSmoothAct h D f a)).eval x m) =
      ∑' pr : (Fin n → ℤ) × (Fin n → ℤ), G (e pr) := by
    have hGe : Summable fun pr ↦ G (e pr) := e.summable_iff.mpr hG_sum
    rw [hGe.tsum_prod]
    refine tsum_congr fun k₂ ↦ ?_
    rw [rightWeyl_rightSmoothAct_eval, ← tsum_mul_left]
    refine tsum_congr fun k₁ ↦ ?_
    simp only [G, e, Equiv.coe_fn_mk, add_sub_cancel_left]
    rw [rightWeyl_comp, ← ofFinLat_add h k₁ k₂, ← moyalPhase_γFin h D k₁ k₂]
    change b.coeff k₂ * (a.coeff k₁ * (moyalPhase (D.γFin h) k₁ k₂ *
      (rightWeyl D (ofFinLat h (k₁ + k₂)) f).eval x m)) = _
    ring
  rw [hL, e.tsum_eq G, hG_sum.tsum_prod]
  refine tsum_congr fun k ↦ ?_
  rw [SmoothTorus.mul_coeff, ← tsum_mul_right]

/-- Left module multiplicativity: `b₁ · (b₂ · f) = (b₁ * b₂) · f`. -/
theorem leftSmoothAct_mul {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b₁ b₂ : SmoothTorus n (D.γDualFin h)) (f : Space p q) :
    leftSmoothAct h D b₁ (leftSmoothAct h D b₂ f) = leftSmoothAct h D (b₁ * b₂) f := by
  ext m x
  change (leftSmoothAct h D b₁ (leftSmoothAct h D b₂ f)).eval x m =
    (leftSmoothAct h D (b₁ * b₂) f).eval x m
  rw [leftSmoothAct_eval, leftSmoothAct_eval]
  obtain ⟨r, K, _, hbd⟩ := leftWeyl_seminorm_poly_growth h D f 0 0 0
  have hval : ∀ k : Fin n → ℤ,
      ‖(leftWeyl D (ofFinLat h k) f).eval x m‖ ≤ K * (1 + (latLen k : ℝ)) ^ r := fun k ↦ by
    have hsem : ‖(leftWeyl D (ofFinLat h k) f).eval x m‖ ≤
        SchwartzMap.seminorm ℝ 0 0 ((leftWeyl D (ofFinLat h k) f).slice m) := by
      simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 0 0 ((leftWeyl D (ofFinLat h k) f).slice m) x
    have hb := hbd k m; simp only [pow_zero, one_mul] at hb
    exact hsem.trans hb
  let G : (Fin n → ℤ) × (Fin n → ℤ) → ℂ := fun pr ↦
    moyalPhase (D.γDualFin h) pr.2 (pr.1 - pr.2) * b₁.coeff pr.2 * b₂.coeff (pr.1 - pr.2) *
      (leftWeyl D (ofFinLat h pr.1) f).eval x m
  have hG_sum : Summable G := by
    refine ((SmoothTorus.summable_moyalTerm_weight r b₁ b₂).mul_right K).of_norm_bounded fun pr ↦ ?_
    simp only [G, norm_mul, norm_moyalPhase, one_mul]
    calc ‖b₁.coeff pr.2‖ * ‖b₂.coeff (pr.1 - pr.2)‖ * ‖(leftWeyl D (ofFinLat h pr.1) f).eval x m‖
        ≤ ‖b₁.coeff pr.2‖ * ‖b₂.coeff (pr.1 - pr.2)‖ * (K * (1 + (latLen pr.1 : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left (hval pr.1) (by positivity)
      _ = (1 + (latLen pr.1 : ℝ)) ^ r * (‖b₁.coeff pr.2‖ * ‖b₂.coeff (pr.1 - pr.2)‖) * K := by ring
  let e : (Fin n → ℤ) × (Fin n → ℤ) ≃ (Fin n → ℤ) × (Fin n → ℤ) :=
    { toFun := fun pr ↦ (pr.1 + pr.2, pr.1)
      invFun := fun pr ↦ (pr.2, pr.1 - pr.2)
      left_inv := fun ⟨k₁, k₂⟩ ↦ Prod.ext rfl (add_sub_cancel_left k₁ k₂)
      right_inv := fun ⟨k, j⟩ ↦ Prod.ext (add_sub_cancel j k) rfl }
  have hL : (∑' k₁ : Fin n → ℤ, b₁.coeff k₁ *
        (leftWeyl D (ofFinLat h k₁) (leftSmoothAct h D b₂ f)).eval x m) =
      ∑' pr : (Fin n → ℤ) × (Fin n → ℤ), G (e pr) := by
    have hGe : Summable fun pr ↦ G (e pr) := e.summable_iff.mpr hG_sum
    rw [hGe.tsum_prod]
    refine tsum_congr fun k₁ ↦ ?_
    rw [leftWeyl_leftSmoothAct_eval, ← tsum_mul_left]
    refine tsum_congr fun k₂ ↦ ?_
    simp only [G, e, Equiv.coe_fn_mk, add_sub_cancel_left]
    rw [leftWeyl_comp, ← ofFinLat_add h k₁ k₂, ← moyalPhase_γDualFin h D k₁ k₂]
    change b₁.coeff k₁ * (b₂.coeff k₂ * (moyalPhase (D.γDualFin h) k₁ k₂ *
      (leftWeyl D (ofFinLat h (k₁ + k₂)) f).eval x m)) = _
    ring
  rw [hL, e.tsum_eq G, hG_sum.tsum_prod]
  refine tsum_congr fun k ↦ ?_
  rw [SmoothTorus.mul_coeff, ← tsum_mul_right]

/-- Bimodule commutativity: `b · (f · a) = (b · f) · a`. -/
theorem leftSmoothAct_rightSmoothAct_comm {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) (a : SmoothTorus n (D.γFin h)) :
    leftSmoothAct h D b (rightSmoothAct h D f a) =
      rightSmoothAct h D (leftSmoothAct h D b f) a := by
  ext m x
  change (leftSmoothAct h D b (rightSmoothAct h D f a)).eval x m =
    (rightSmoothAct h D (leftSmoothAct h D b f) a).eval x m
  rw [leftSmoothAct_eval, rightSmoothAct_eval]
  let F : (Fin n → ℤ) × (Fin n → ℤ) → ℂ := fun pr ↦
    b.coeff pr.1 * a.coeff pr.2 *
      (leftWeyl D (ofFinLat h pr.1) (rightWeyl D (ofFinLat h pr.2) f)).eval x m
  have hF_sum : Summable F := by
    obtain ⟨C0, hC0⟩ := f.rapid 0 0 0
    have hbd_eval : ∀ k₁ k₂ : Fin n → ℤ,
        ‖(leftWeyl D (ofFinLat h k₁) (rightWeyl D (ofFinLat h k₂) f)).eval x m‖ ≤ max 0 C0 := by
      intro k₁ k₂
      set w := D.embedS *ᵥ SymplecticFrame.castLat (ofFinLat h k₁)
      set v := D.embedT *ᵥ SymplecticFrame.castLat (ofFinLat h k₂)
      set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
      change ‖ePhase (-dotProduct w (J' *ᵥ w) / 2) *
        (heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -(ofFinLat h k₁) (Sum.inr j))
          (-projDualDisc w) (rightWeyl D (ofFinLat h k₂) f)).eval x m‖ ≤ _
      rw [heisenbergOp_eval, norm_mul, norm_ePhase, one_mul, norm_mul, norm_ePhase, one_mul]
      set x' := x - -projReal w
      set m' := m - fun j ↦ -(ofFinLat h k₁) (Sum.inr j)
      change ‖ePhase (-dotProduct v (J' *ᵥ v) / 2) *
        (heisenbergOp (projReal v) (projDualReal v) (fun j ↦ (ofFinLat h k₂) (Sum.inr j))
          (projDualDisc v) f).eval x' m'‖ ≤ _
      rw [heisenbergOp_eval, norm_mul, norm_ePhase, one_mul, norm_mul, norm_ePhase, one_mul]
      set x'' := x' - projReal v
      set m'' := m' - fun j ↦ (ofFinLat h k₂) (Sum.inr j)
      have hsem : ‖f.eval x'' m''‖ ≤ SchwartzMap.seminorm ℝ 0 0 (f.slice m'') := by
        simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 (f.slice m'') x''
      have h0 := hC0 m''; simp only [pow_zero, one_mul] at h0
      exact (hsem.trans h0).trans (le_max_right _ _)
    refine ((b.summable_norm_coeff.mul_of_nonneg a.summable_norm_coeff
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right (max 0 C0)).of_norm_bounded
      fun pr ↦ ?_
    simp only [F, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd_eval pr.1 pr.2) (by positivity)
  have hL : (∑' k₁ : Fin n → ℤ, b.coeff k₁ *
        (leftWeyl D (ofFinLat h k₁) (rightSmoothAct h D f a)).eval x m) =
      ∑' pr : (Fin n → ℤ) × (Fin n → ℤ), F pr := by
    rw [hF_sum.tsum_prod]
    refine tsum_congr fun k₁ ↦ ?_
    rw [leftWeyl_rightSmoothAct_eval, ← tsum_mul_left]
    refine tsum_congr fun k₂ ↦ ?_
    simp only [F]; ring
  have hR : (∑' k₂ : Fin n → ℤ, a.coeff k₂ *
        (rightWeyl D (ofFinLat h k₂) (leftSmoothAct h D b f)).eval x m) =
      ∑' pr : (Fin n → ℤ) × (Fin n → ℤ), F pr := by
    rw [← (Equiv.prodComm (Fin n → ℤ) (Fin n → ℤ)).tsum_eq F]
    have hF_swap : Summable fun pr ↦ F (Equiv.prodComm _ _ pr) :=
      (Equiv.prodComm _ _).summable_iff.mpr hF_sum
    rw [hF_swap.tsum_prod]
    refine tsum_congr fun k₂ ↦ ?_
    rw [rightWeyl_leftSmoothAct_eval, ← tsum_mul_left]
    refine tsum_congr fun k₁ ↦ ?_
    simp only [F, Equiv.prodComm_apply, Prod.swap]
    rw [leftWeyl_rightWeyl_comm D (ofFinLat h k₂) (ofFinLat h k₁) f]; ring
  rw [hL, hR]

/-! #### Inner product algebraic laws -/

lemma l2Inner_add_right {p q : ℕ} (f g₁ g₂ : Space p q) :
    l2Inner f (g₁ + g₂) = l2Inner f g₁ + l2Inner f g₂ := by
  have hint : ∀ g : Space p q, ∀ k : DiscSpace q,
      Integrable (fun x : RealSpace p ↦ star (f.eval x k) * g.eval x k) := fun g k ↦ by
    have hmul : (fun x : RealSpace p ↦ star (f.eval x k) * g.eval x k) =
        mulSchwartz (conjSchwartz (f.slice k)) (g.slice k) := funext fun x ↦ by
      simp [mulSchwartz_apply, conjSchwartz_apply, Space.eval_def]
    rw [hmul]; exact (mulSchwartz _ _).integrable
  have hsum : ∀ g : Space p q,
      Summable (fun k : DiscSpace q ↦ ∫ x : RealSpace p, star (f.eval x k) * g.eval x k) := by
    intro g
    obtain ⟨Cf, hCf⟩ := f.rapid (2 * q) 0 0
    obtain ⟨Cg0, hCg0⟩ := g.rapid 0 0 0
    obtain ⟨Cgp, hCgp⟩ := g.rapid 0 (p + 1) 0
    set I_p : ℝ := ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹
    set M := (2 : ℝ) ^ (p + 1) * I_p * (max 0 Cf) * (max 0 Cg0 + max 0 Cgp)
    refine ((summable_inv_one_add_latLen_pow q).mul_left M).of_norm_bounded fun k ↦ ?_
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * q) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    have h1 : ‖∫ x : RealSpace p, star (f.eval x k) * g.eval x k‖ ≤
        ∫ x : RealSpace p, ‖star (f.eval x k) * g.eval x k‖ := norm_integral_le_integral_norm _
    have h2 : ∫ x : RealSpace p, ‖star (f.eval x k) * g.eval x k‖ ≤
        SchwartzMap.seminorm ℝ 0 0 (f.slice k) *
          ∫ x : RealSpace p, ‖(g.slice k) x‖ := by
      rw [← integral_const_mul]
      refine integral_mono ((hint g k).norm) ((g.slice k).integrable.norm.const_mul _) fun x ↦ ?_
      rw [norm_mul, norm_star]
      have hsem : ‖f.eval x k‖ ≤ SchwartzMap.seminorm ℝ 0 0 (f.slice k) := by
        simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 (f.slice k) x
      exact mul_le_mul_of_nonneg_right hsem (norm_nonneg _)
    have h3 := integral_norm_schwartz_le (g.slice k)
    have hf_le : (1 + (latLen k : ℝ)) ^ (2 * q) * SchwartzMap.seminorm ℝ 0 0 (f.slice k) ≤
        max 0 Cf := (hCf k).trans (le_max_right _ _)
    have hg0_le : SchwartzMap.seminorm ℝ 0 0 (g.slice k) ≤ max 0 Cg0 := by
      have := hCg0 k; simp only [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
    have hgp_le : SchwartzMap.seminorm ℝ (p + 1) 0 (g.slice k) ≤ max 0 Cgp := by
      have := hCgp k; simp only [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
    have hIp_nn : 0 ≤ I_p := integral_nonneg fun _ ↦ by positivity
    calc (1 + (latLen k : ℝ)) ^ (2 * q) * ‖∫ x : RealSpace p, star (f.eval x k) * g.eval x k‖
        ≤ (1 + (latLen k : ℝ)) ^ (2 * q) *
            (SchwartzMap.seminorm ℝ 0 0 (f.slice k) * ∫ x : RealSpace p, ‖(g.slice k) x‖) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hpos.le
      _ = ((1 + (latLen k : ℝ)) ^ (2 * q) * SchwartzMap.seminorm ℝ 0 0 (f.slice k)) *
            ∫ x : RealSpace p, ‖(g.slice k) x‖ := by ring
      _ ≤ (max 0 Cf) * ((2 : ℝ) ^ (p + 1) * I_p * (max 0 Cg0 + max 0 Cgp)) :=
          mul_le_mul hf_le (h3.trans (mul_le_mul_of_nonneg_left (add_le_add hg0_le hgp_le)
            (by positivity))) (integral_nonneg fun _ ↦ norm_nonneg _) (le_max_left _ _)
      _ = M := by simp only [M]; ring
  change (∑' k : DiscSpace q, ∫ x : RealSpace p, star (f.eval x k) * (g₁ + g₂).eval x k) =
    (∑' k : DiscSpace q, ∫ x : RealSpace p, star (f.eval x k) * g₁.eval x k) +
      ∑' k : DiscSpace q, ∫ x : RealSpace p, star (f.eval x k) * g₂.eval x k
  rw [← (hsum g₁).tsum_add (hsum g₂)]
  refine tsum_congr fun k ↦ ?_
  rw [← integral_add (hint g₁ k) (hint g₂ k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change star (f.eval x k) * (g₁.eval x k + g₂.eval x k) = _; ring

lemma l2Inner_add_left {p q : ℕ} (f₁ f₂ g : Space p q) :
    l2Inner (f₁ + f₂) g = l2Inner f₁ g + l2Inner f₂ g := by
  rw [← star_star (l2Inner (f₁ + f₂) g), star_l2Inner, l2Inner_add_right, star_add,
    star_l2Inner, star_l2Inner]

/-- `rightSmoothInner` is additive in the second argument. -/
lemma rightSmoothInner_add_right {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g₁ g₂ : Space p q) :
    rightSmoothInner h D f (g₁ + g₂) =
      rightSmoothInner h D f g₁ + rightSmoothInner h D f g₂ := by
  ext k
  simp only [rightSmoothInner_coeff, SmoothTorus.add_coeff, rightInnerCoeff_def, rightWeyl_add,
    l2Inner_add_right]

/-- `rightSmoothInner` is `ℂ`-linear in the second argument. -/
lemma rightSmoothInner_smul_right_complex {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (c : ℂ) (f g : Space p q) :
    rightSmoothInner h D f (c • g) = c • rightSmoothInner h D f g := by
  ext k
  simp only [rightSmoothInner_coeff, SmoothTorus.smul_coeff, rightInnerCoeff_def, rightWeyl_smul,
    l2Inner_smul_right]

/-- Adjoint symmetry of `rightSmoothInner`. -/
lemma star_rightSmoothInner {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) :
    star (rightSmoothInner h D f g) = rightSmoothInner h D g f := by
  ext k
  simp only [SmoothTorus.star_coeff, rightSmoothInner_coeff, star_rightInnerCoeff, ofFinLat_neg,
    neg_neg]

/-- `leftSmoothInner` is additive in the first argument. -/
lemma leftSmoothInner_add_left {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f₁ f₂ g : Space p q) :
    leftSmoothInner h D (f₁ + f₂) g =
      leftSmoothInner h D f₁ g + leftSmoothInner h D f₂ g := by
  ext k
  simp only [leftSmoothInner_coeff, SmoothTorus.add_coeff, leftInnerCoeff_def, leftWeyl_add,
    l2Inner_add_right, smul_add]

/-- `leftSmoothInner` is `ℂ`-linear in the first argument. -/
lemma leftSmoothInner_smul_left_complex {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (c : ℂ) (f g : Space p q) :
    leftSmoothInner h D (c • f) g = c • leftSmoothInner h D f g := by
  ext k
  simp only [leftSmoothInner_coeff, SmoothTorus.smul_coeff, leftInnerCoeff_def, leftWeyl_smul,
    l2Inner_smul_right, Complex.real_smul]
  ring

/-- Adjoint symmetry of `leftSmoothInner`. -/
lemma star_leftSmoothInner {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) :
    star (leftSmoothInner h D f g) = leftSmoothInner h D g f := by
  ext k
  simp only [SmoothTorus.star_coeff, leftSmoothInner_coeff, star_leftInnerCoeff, ofFinLat_neg,
    neg_neg]

/-- Helper for commuting `l2Inner` with a rapidly decaying sum of `Space p q` elements. -/
private lemma l2Inner_series_comm {p q n : ℕ} (f : Space p q)
    (coeff : (Fin n → ℤ) → ℂ) (act : (Fin n → ℤ) → Space p q) (target : Space p q)
    (hcoeff : ∀ r : ℕ, Summable fun k : Fin n → ℤ ↦ (1 + (latLen k : ℝ)) ^ r * ‖coeff k‖)
    (hpoly : ∀ a : ℕ, ∃ (r : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (k : Fin n → ℤ) (m : DiscSpace q),
      SchwartzMap.seminorm ℝ a 0 ((act k).slice m) ≤ K * (1 + (latLen k : ℝ)) ^ r)
    (htarget : ∀ (x : RealSpace p) (m : DiscSpace q),
      target.eval x m = ∑' k : Fin n → ℤ, coeff k * (act k).eval x m) :
    l2Inner f target = ∑' k : Fin n → ℤ, coeff k * l2Inner f (act k) := by
  obtain ⟨r, K, _, hbd⟩ := hpoly 0
  obtain ⟨r_p, K_p, _, hbd_p⟩ := hpoly (p + 1)
  obtain ⟨Cf, hCf⟩ := f.rapid (2 * q) 0 0
  set I_p : ℝ := ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹
  have hIp_nn : 0 ≤ I_p := integral_nonneg fun _ ↦ by positivity
  set R : ℕ := max r r_p
  set M_k : ℝ := (2 : ℝ) ^ (p + 1) * I_p * max 0 Cf * (max 0 K + max 0 K_p)
  have hint_fn : ∀ (m : DiscSpace q) (k : Fin n → ℤ),
      Integrable (fun x : RealSpace p ↦ star (f.eval x m) * (coeff k * (act k).eval x m)) :=
    fun m k ↦ ((mulSchwartz (conjSchwartz (f.slice m)) ((act k).slice m)).integrable.const_mul
      (coeff k)).congr (Filter.Eventually.of_forall fun x ↦ by
        simp only [mulSchwartz_apply, conjSchwartz_apply, Space.eval_def]; ring)
  have hbd_int : ∀ (m : DiscSpace q) (k : Fin n → ℤ),
      ∫ x : RealSpace p, ‖star (f.eval x m) * (coeff k * (act k).eval x m)‖ ≤
        M_k * (((1 + (latLen m : ℝ)) ^ (2 * q))⁻¹ * ((1 + (latLen k : ℝ)) ^ R * ‖coeff k‖)) := by
    intro m k
    have h1 : ∫ x : RealSpace p, ‖star (f.eval x m) * (coeff k * (act k).eval x m)‖ ≤
        ‖coeff k‖ * SchwartzMap.seminorm ℝ 0 0 (f.slice m) *
          ∫ x : RealSpace p, ‖((act k).slice m) x‖ := by
      rw [← integral_const_mul]
      refine integral_mono (hint_fn m k).norm (((act k).slice m).integrable.norm.const_mul _)
        fun x ↦ ?_
      rw [norm_mul, norm_star, norm_mul, Space.eval_def (act k)]
      have hsem : ‖f.eval x m‖ ≤ SchwartzMap.seminorm ℝ 0 0 (f.slice m) := by
        simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 (f.slice m) x
      calc ‖f.eval x m‖ * (‖coeff k‖ * ‖((act k).slice m) x‖)
          = ‖coeff k‖ * ‖f.eval x m‖ * ‖((act k).slice m) x‖ := by ring
        _ ≤ ‖coeff k‖ * SchwartzMap.seminorm ℝ 0 0 (f.slice m) * ‖((act k).slice m) x‖ := by
            gcongr
    have hpos : (0 : ℝ) < (1 + (latLen m : ℝ)) ^ (2 * q) := by positivity
    have h2 := integral_norm_schwartz_le ((act k).slice m)
    have hge1 : (1 : ℝ) ≤ 1 + (latLen k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (latLen k)]
    have h0_le : SchwartzMap.seminorm ℝ 0 0 ((act k).slice m) ≤
        max 0 K * (1 + (latLen k : ℝ)) ^ R :=
      (hbd k m).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ hge1 (le_max_left r r_p)) (by positivity) (le_max_left _ _))
    have hp_le : SchwartzMap.seminorm ℝ (p + 1) 0 ((act k).slice m) ≤
        max 0 K_p * (1 + (latLen k : ℝ)) ^ R :=
      (hbd_p k m).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ hge1 (le_max_right r r_p)) (by positivity) (le_max_left _ _))
    have hf_le : SchwartzMap.seminorm ℝ 0 0 (f.slice m) ≤
        max 0 Cf * ((1 + (latLen m : ℝ)) ^ (2 * q))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact (hCf m).trans (le_max_right _ _)
    have hsum_sem : SchwartzMap.seminorm ℝ 0 0 ((act k).slice m) +
        SchwartzMap.seminorm ℝ (p + 1) 0 ((act k).slice m) ≤
        (max 0 K + max 0 K_p) * (1 + (latLen k : ℝ)) ^ R := by linarith
    have hint_le : ∫ x : RealSpace p, ‖((act k).slice m) x‖ ≤
        (2 : ℝ) ^ (p + 1) * I_p * ((max 0 K + max 0 K_p) * (1 + (latLen k : ℝ)) ^ R) :=
      h2.trans (mul_le_mul_of_nonneg_left hsum_sem (by positivity))
    calc ∫ x : RealSpace p, ‖star (f.eval x m) * (coeff k * (act k).eval x m)‖
        ≤ ‖coeff k‖ * (max 0 Cf * ((1 + (latLen m : ℝ)) ^ (2 * q))⁻¹) *
            ((2 : ℝ) ^ (p + 1) * I_p * ((max 0 K + max 0 K_p) * (1 + (latLen k : ℝ)) ^ R)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf_le (norm_nonneg _)) hint_le
            (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity))
      _ = M_k * (((1 + (latLen m : ℝ)) ^ (2 * q))⁻¹ *
            ((1 + (latLen k : ℝ)) ^ R * ‖coeff k‖)) := by simp only [M_k]; ring
  have hF_sum : Summable fun pr : DiscSpace q × (Fin n → ℤ) ↦
      ∫ x : RealSpace p, star (f.eval x pr.1) * (coeff pr.2 * (act pr.2).eval x pr.1) :=
    (((summable_inv_one_add_latLen_pow q).mul_of_nonneg (hcoeff R)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left M_k).of_norm_bounded
      fun ⟨m, k⟩ ↦ (norm_integral_le_integral_norm _).trans (hbd_int m k)
  have hslice : ∀ m : DiscSpace q,
      (∫ x : RealSpace p, star (f.eval x m) * target.eval x m) =
      ∑' k : Fin n → ℤ, ∫ x : RealSpace p, star (f.eval x m) * (coeff k * (act k).eval x m) := by
    intro m
    have hpoint : (fun x : RealSpace p ↦ star (f.eval x m) * target.eval x m) =
        fun x ↦ ∑' k : Fin n → ℤ, star (f.eval x m) * (coeff k * (act k).eval x m) :=
      funext fun x ↦ by rw [htarget x m, ← tsum_mul_left]
    rw [hpoint]
    exact integral_tsum (μ := volume)
      (f := fun k x ↦ star (f.eval x m) * (coeff k * (act k).eval x m))
      (fun k ↦ (hint_fn m k).aestronglyMeasurable)
      (by
        refine ne_of_lt <| lt_of_le_of_lt (tsum_le_tsum (f := fun k ↦ ∫⁻ x : RealSpace p,
              ‖star (f.eval x m) * (coeff k * (act k).eval x m)‖ₑ)
            (g := fun k ↦ ENNReal.ofReal (M_k * (((1 + (latLen m : ℝ)) ^ (2 * q))⁻¹ *
              ((1 + (latLen k : ℝ)) ^ R * ‖coeff k‖))))
            (Pi.le_def.mpr fun k ↦ ?_)) ?_
        · rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_fn m k)]
          exact ENNReal.ofReal_le_ofReal (hbd_int m k)
        · have hs : Summable fun k : Fin n → ℤ ↦
              M_k * (((1 + (latLen m : ℝ)) ^ (2 * q))⁻¹ * ((1 + (latLen k : ℝ)) ^ R * ‖coeff k‖)) :=
            ((hcoeff R).mul_left _).mul_left M_k
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
          exact ENNReal.ofReal_lt_top)
  change (∑' m : DiscSpace q, ∫ x : RealSpace p, star (f.eval x m) * target.eval x m) =
    ∑' k : Fin n → ℤ, coeff k * ∑' m : DiscSpace q, ∫ x : RealSpace p,
      star (f.eval x m) * (act k).eval x m
  simp_rw [hslice]
  rw [← hF_sum.tsum_comm]
  refine tsum_congr fun k ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- `l2Inner` commutes with a convergent `rightSmoothAct` sum. -/
lemma l2Inner_rightSmoothAct {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) (a : SmoothTorus n (D.γFin h)) :
    l2Inner f (rightSmoothAct h D g a) =
      ∑' k : Fin n → ℤ, a.coeff k * l2Inner f (rightWeyl D (ofFinLat h k) g) :=
  l2Inner_series_comm f a.coeff (fun k ↦ rightWeyl D (ofFinLat h k) g) (rightSmoothAct h D g a)
    (fun r ↦ a.summable_weight r)
    (fun deg ↦ by
      obtain ⟨r, K, hK, hbd⟩ := rightWeyl_seminorm_poly_growth h D g 0 deg 0
      exact ⟨r, K, hK, fun k m ↦ by simpa only [pow_zero, one_mul] using hbd k m⟩)
    (fun x m ↦ rightSmoothAct_eval h D g a x m)

/-- `l2Inner` commutes with a convergent `leftSmoothAct` sum. -/
lemma l2Inner_leftSmoothAct {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (g f : Space p q) (b : SmoothTorus n (D.γDualFin h)) :
    l2Inner g (leftSmoothAct h D b f) =
      ∑' k : Fin n → ℤ, b.coeff k * l2Inner g (leftWeyl D (ofFinLat h k) f) :=
  l2Inner_series_comm g b.coeff (fun k ↦ leftWeyl D (ofFinLat h k) f) (leftSmoothAct h D b f)
    (fun r ↦ b.summable_weight r)
    (fun deg ↦ by
      obtain ⟨r, K, hK, hbd⟩ := leftWeyl_seminorm_poly_growth h D f 0 deg 0
      exact ⟨r, K, hK, fun k m ↦ by simpa only [pow_zero, one_mul] using hbd k m⟩)
    (fun x m ↦ leftSmoothAct_eval h D b f x m)

/-- Right equivariance of `rightSmoothInner`:
`⟨f, g · a⟩_{A^∞} = ⟨f, g⟩_{A^∞} * a`. -/
theorem rightSmoothInner_rightSmoothAct {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g : Space p q) (a : SmoothTorus n (D.γFin h)) :
    rightSmoothInner h D f (rightSmoothAct h D g a) = rightSmoothInner h D f g * a := by
  ext k
  rw [rightSmoothInner_coeff, SmoothTorus.mul_coeff, rightInnerCoeff_def]
  have hact : rightWeyl D (ofFinLat h (-k)) (rightSmoothAct h D g a) =
      rightSmoothAct h D g (a * SmoothTorus.basis (-k)) := by
    rw [← rightSmoothAct_basis h D _ (-k), rightSmoothAct_mul]
  rw [← ofFinLat_neg h k, hact, l2Inner_rightSmoothAct]
  have h1 : ∀ j : Fin n → ℤ,
      (a * SmoothTorus.basis (-k)).coeff j =
        moyalPhase (D.γFin h) (j + k) (-k) * a.coeff (j + k) := fun j ↦ by
    rw [SmoothTorus.mul_coeff, tsum_eq_single (j + k)]
    · simp [SmoothTorus.basis_coeff]
    · intro l hl
      have hne : j - l ≠ -k := fun heq ↦ hl (by
        ext i; have hi := congrFun heq i
        simp only [Pi.sub_apply, Pi.neg_apply] at hi
        simp only [Pi.add_apply]; omega)
      simp [SmoothTorus.basis_coeff, hne]
  simp_rw [h1]
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := fun j ↦ -j
      invFun := fun j ↦ -j
      left_inv := fun j ↦ neg_neg j
      right_inv := fun j ↦ neg_neg j }
  rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [e, Equiv.coe_fn_mk, rightSmoothInner_coeff, rightInnerCoeff_def]
  have hkj : -j + k = k - j := by ext i; simp [sub_eq_add_neg]; ring
  rw [hkj, ofFinLat_neg]
  have hph : moyalPhase (D.γFin h) (k - j) (-k) = moyalPhase (D.γFin h) j (k - j) := by
    rw [moyalPhase_γFin, moyalPhase_γFin]
    congr 1
    have hsub : SymplecticFrame.castLat (ofFinLat h (k - j)) =
        SymplecticFrame.castLat (ofFinLat h k) - SymplecticFrame.castLat (ofFinLat h j) :=
      funext fun i ↦ by simp [SymplecticFrame.castLat_apply, ofFinLat_apply]
    have hnk : SymplecticFrame.castLat (ofFinLat h (-k)) =
        -SymplecticFrame.castLat (ofFinLat h k) :=
      funext fun i ↦ by simp [SymplecticFrame.castLat_apply, ofFinLat_apply]
    rw [hsub, hnk, Matrix.mulVec_neg, dotProduct_neg, sub_dotProduct,
      dotProduct_mulVec_self_of_isAlternating D.isAlt, zero_sub, neg_neg,
      Matrix.mulVec_sub, dotProduct_sub, dotProduct_mulVec_self_of_isAlternating D.isAlt,
      sub_zero]
  rw [hph]; ring

/-- Left equivariance of `leftSmoothInner`:
`{}_{B^∞}⟨b · f, g⟩ = b * {}_{B^∞}⟨f, g⟩`. -/
theorem leftSmoothInner_leftSmoothAct {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f g : Space p q) :
    leftSmoothInner h D (leftSmoothAct h D b f) g = b * leftSmoothInner h D f g := by
  ext k
  rw [leftSmoothInner_coeff, SmoothTorus.mul_coeff, leftInnerCoeff_def]
  have hact : leftWeyl D (ofFinLat h (-k)) (leftSmoothAct h D b f) =
      leftSmoothAct h D (SmoothTorus.basis (-k) * b) f := by
    rw [← leftSmoothAct_basis h D (-k), leftSmoothAct_mul]
  rw [← ofFinLat_neg h k, hact, l2Inner_leftSmoothAct, Complex.real_smul, ← tsum_mul_left]
  have h1 : ∀ j : Fin n → ℤ,
      (SmoothTorus.basis (-k) * b).coeff j =
        moyalPhase (D.γDualFin h) (-k) (j + k) * b.coeff (j + k) := fun j ↦ by
    rw [SmoothTorus.mul_coeff, tsum_eq_single (-k)]
    · simp [SmoothTorus.basis_coeff, sub_neg_eq_add]
    · intro l hl; simp [SmoothTorus.basis_coeff, hl]
  simp_rw [h1]
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := fun j ↦ j - k
      invFun := fun j ↦ j + k
      left_inv := fun j ↦ sub_add_cancel j k
      right_inv := fun j ↦ add_sub_cancel_right j k }
  rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [e, Equiv.coe_fn_mk, leftSmoothInner_coeff, leftInnerCoeff_def, Complex.real_smul,
    sub_add_cancel]
  have hneg : ofFinLat h (j - k) = -ofFinLat h (k - j) := by
    ext i; simp [ofFinLat_apply]
  rw [hneg]
  have hph : moyalPhase (D.γDualFin h) (-k) j = moyalPhase (D.γDualFin h) j (k - j) := by
    rw [moyalPhase_γDualFin, moyalPhase_γDualFin]
    congr 1
    have hkj : SymplecticFrame.castLat (ofFinLat h (k - j)) =
        SymplecticFrame.castLat (ofFinLat h k) - SymplecticFrame.castLat (ofFinLat h j) :=
      funext fun i ↦ by simp [SymplecticFrame.castLat_apply, ofFinLat_apply]
    have hnk : SymplecticFrame.castLat (ofFinLat h (-k)) =
        -SymplecticFrame.castLat (ofFinLat h k) :=
      funext fun i ↦ by simp [SymplecticFrame.castLat_apply, ofFinLat_apply]
    rw [hkj, hnk, neg_dotProduct, Matrix.mulVec_sub, dotProduct_sub,
      dotProduct_mulVec_self_of_isAlternating D.isAlt_γDual, sub_zero,
      dotProduct_mulVec_comm_of_isAlternating D.isAlt_γDual, neg_neg]
  rw [hph]; ring

end SmoothBimoduleLaws

/-! ### Section 2: Dense Smooth Embedding `SmoothTorus n θ →⋆ₐ[ℂ] TwistedGroupCStar` -/

section SmoothEmbedding

/-- Every twisted left-regular unitary has norm `≤ 1`. -/
private lemma norm_twistedLeftRegular_le_one {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (g : Multiplicative (Fin n → ℤ)) :
    ‖(twistedLeftRegular (torusCocycle θ) g :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ))‖ ≤ 1 := by
  by_cases h : Nontrivial (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ))
  · exact le_of_eq (CStarRing.norm_coe_unitary _)
  · rw [not_nontrivial_iff_subsingleton] at h
    have h0 : (twistedLeftRegular (torusCocycle θ) g :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]; exact zero_le_one

/-- Summability of the norm-convergent Fourier series `∑' k, a.coeff k • λ_k` in
`TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)`. -/
lemma summable_smoothToTwistedGroupCStar {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (a : SmoothTorus n θ) :
    Summable fun k : Fin n → ℤ ↦
      a.coeff k • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)) := by
  refine Summable.of_norm_bounded a.summable_norm_coeff fun k ↦ ?_
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_twistedLeftRegular_le_one θ _)

/-- Underlying function of the dense $*$-embedding `SmoothTorus n θ → TwistedGroupCStar`. -/
noncomputable def smoothToTwistedGroupCStarFun {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (a : SmoothTorus n θ) :
    TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ) :=
  ∑' k : Fin n → ℤ,
    a.coeff k • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ))

lemma smoothToTwistedGroupCStarFun_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (a : SmoothTorus n θ) :
    smoothToTwistedGroupCStarFun θ a =
      ∑' k : Fin n → ℤ,
        a.coeff k • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)) := rfl

/-- The canonical unital $*$-algebra embedding
`SmoothTorus n θ →⋆ₐ[ℂ] TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)`. -/
noncomputable def smoothToTwistedGroupCStar {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (_hθ : θ.IsAlternating) :
    SmoothTorus n θ →⋆ₐ[ℂ] TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ) where
  toFun := smoothToTwistedGroupCStarFun θ
  map_one' := by
    rw [smoothToTwistedGroupCStarFun_def, tsum_eq_single (0 : Fin n → ℤ)]
    · simp [SmoothTorus.one_coeff, ofAdd_zero]
    · intro k hk; simp [SmoothTorus.one_coeff, hk]
  map_mul' a b := by
    rw [smoothToTwistedGroupCStarFun_def, smoothToTwistedGroupCStarFun_def,
      smoothToTwistedGroupCStarFun_def]
    let ω := torusCocycle θ
    let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) ω
    let U : (Fin n → ℤ) → A := fun k ↦ (twistedLeftRegular ω (Multiplicative.ofAdd k) : A)
    have hU_mul : ∀ k₁ k₂ : Fin n → ℤ, U k₁ * U k₂ = moyalPhase θ k₁ k₂ • U (k₁ + k₂) :=
      fun k₁ k₂ ↦ by
        change (twistedLeftRegular ω (Multiplicative.ofAdd k₁) : A) *
            (twistedLeftRegular ω (Multiplicative.ofAdd k₂) : A) = _
        rw [twistedLeftRegular_mul, ← ofAdd_add, coe_torusCocycle_eq_moyalPhase θ]
        simp [U]
    let F : (Fin n → ℤ) × (Fin n → ℤ) → A :=
      fun pr ↦ (a.coeff pr.1 * b.coeff pr.2 * moyalPhase θ pr.1 pr.2) • U (pr.1 + pr.2)
    have hF_sum : Summable F := by
      refine (a.summable_norm_coeff.mul_of_nonneg b.summable_norm_coeff
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded fun pr ↦ ?_
      simp only [F, norm_smul, norm_mul, norm_moyalPhase, mul_one, U]
      exact mul_le_of_le_one_right (by positivity) (norm_twistedLeftRegular_le_one θ _)
    have hL : (∑' k₁ : Fin n → ℤ, a.coeff k₁ • U k₁) * (∑' k₂ : Fin n → ℤ, b.coeff k₂ • U k₂) =
        ∑' pr : (Fin n → ℤ) × (Fin n → ℤ), F pr := by
      rw [hF_sum.tsum_prod]
      have hmul_r : ∀ x : A, x * (∑' k₂ : Fin n → ℤ, b.coeff k₂ • U k₂) =
          ∑' k₂ : Fin n → ℤ, x * (b.coeff k₂ • U k₂) := fun x ↦
        (ContinuousLinearMap.mul ℂ A x).map_tsum (summable_smoothToTwistedGroupCStar θ b)
      have hmul_l : ∀ y : A, (∑' k₁ : Fin n → ℤ, a.coeff k₁ • U k₁) * y =
          ∑' k₁ : Fin n → ℤ, (a.coeff k₁ • U k₁) * y := fun y ↦
        ((ContinuousLinearMap.mul ℂ A).flip y).map_tsum (summable_smoothToTwistedGroupCStar θ a)
      rw [hmul_l]
      refine tsum_congr fun k₁ ↦ ?_
      rw [hmul_r]
      refine tsum_congr fun k₂ ↦ ?_
      simp only [F, smul_mul_smul_comm, hU_mul, smul_smul]
    let e : (Fin n → ℤ) × (Fin n → ℤ) ≃ (Fin n → ℤ) × (Fin n → ℤ) :=
      { toFun := fun pr ↦ (pr.2, pr.1 - pr.2)
        invFun := fun pr ↦ (pr.1 + pr.2, pr.1)
        left_inv := fun ⟨k, j⟩ ↦ Prod.ext (add_sub_cancel j k) rfl
        right_inv := fun ⟨k₁, k₂⟩ ↦ Prod.ext rfl (add_sub_cancel_left k₁ k₂) }
    rw [hL, ← e.tsum_eq F]
    have hFe : Summable fun pr ↦ F (e pr) := e.summable_iff.mpr hF_sum
    rw [hFe.tsum_prod]
    refine tsum_congr fun k ↦ ?_
    rw [SmoothTorus.mul_coeff]
    have hclm : (∑' j : Fin n → ℤ, moyalPhase θ j (k - j) * a.coeff j * b.coeff (k - j)) • U k =
        ∑' j : Fin n → ℤ, (moyalPhase θ j (k - j) * a.coeff j * b.coeff (k - j)) • U k :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (U k)).map_tsum
        (SmoothTorus.summable_moyalTerm a b k).of_norm
    rw [hclm]
    refine tsum_congr fun j ↦ ?_
    simp only [F, e, Equiv.coe_fn_mk, add_sub_cancel]; congr 1; ring
  map_zero' := by
    rw [smoothToTwistedGroupCStarFun_def]; simp
  map_add' a b := by
    rw [smoothToTwistedGroupCStarFun_def, smoothToTwistedGroupCStarFun_def,
      smoothToTwistedGroupCStarFun_def,
      ← (summable_smoothToTwistedGroupCStar θ a).tsum_add
        (summable_smoothToTwistedGroupCStar θ b)]
    refine tsum_congr fun k ↦ ?_
    rw [SmoothTorus.add_coeff, add_smul]
  commutes' c := by
    rw [smoothToTwistedGroupCStarFun_def, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, tsum_eq_single (0 : Fin n → ℤ)]
    · simp [SmoothTorus.smul_coeff, SmoothTorus.one_coeff, ofAdd_zero]
    · intro k hk; simp [SmoothTorus.smul_coeff, SmoothTorus.one_coeff, hk]
  map_star' a := by
    rw [smoothToTwistedGroupCStarFun_def, smoothToTwistedGroupCStarFun_def]
    let ω := torusCocycle θ
    let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) ω
    have hstar_tsum : star (∑' k : Fin n → ℤ,
          a.coeff k • (twistedLeftRegular ω (Multiplicative.ofAdd k) : A)) =
        ∑' k : Fin n → ℤ,
          star (a.coeff k • (twistedLeftRegular ω (Multiplicative.ofAdd k) : A)) :=
      HasSum.tsum_eq ((summable_smoothToTwistedGroupCStar θ a).hasSum.map
        (starAddEquiv : A ≃+ A) continuous_star) |>.symm
    rw [hstar_tsum]
    let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.neg (Fin n → ℤ)
    rw [← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [e, Equiv.neg_apply, SmoothTorus.star_coeff, star_smul, star_twistedLeftRegular,
      neg_neg, ← ofAdd_neg, smul_smul]
    have hcoc :
        (((ω (Multiplicative.ofAdd k) (Multiplicative.ofAdd (-k)))⁻¹ : Circle) : ℂ) = 1 := by
      rw [Circle.coe_inv_eq_conj, coe_torusCocycle_eq_moyalPhase θ]
      simp [moyalPhase_neg_right_self]
    rw [hcoc, mul_one]

lemma smoothToTwistedGroupCStar_apply {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : SmoothTorus n θ) :
    smoothToTwistedGroupCStar hθ a =
      ∑' k : Fin n → ℤ,
        a.coeff k • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)) := rfl

@[simp] lemma smoothToTwistedGroupCStar_basis {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (k : Fin n → ℤ) :
    smoothToTwistedGroupCStar hθ (SmoothTorus.basis k) =
      (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)) := by
  rw [smoothToTwistedGroupCStar_apply, tsum_eq_single k]
  · simp [SmoothTorus.basis_coeff]
  · intro j hj; simp [SmoothTorus.basis_coeff, hj]

/-- Norm bound `‖smoothToTwistedGroupCStar hθ a‖ ≤ a.l1Norm`. -/
lemma norm_smoothToTwistedGroupCStar_le {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : SmoothTorus n θ) :
    ‖smoothToTwistedGroupCStar hθ a‖ ≤ a.l1Norm := by
  rw [smoothToTwistedGroupCStar_apply, a.l1Norm_eq_tsum]
  have hterm : ∀ k : Fin n → ℤ,
      ‖a.coeff k • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ))‖ ≤ ‖a.coeff k‖ := by
    intro k
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_twistedLeftRegular_le_one θ _)
  have hnorm_sum : Summable fun k : Fin n → ℤ ↦
      ‖a.coeff k • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ))‖ :=
    a.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum hterm a.summable_norm_coeff)

/-- `twistedGroupTrace` on `smoothToTwistedGroupCStar hθ a` equals the constant term `a.coeff 0`. -/
@[simp] theorem twistedGroupTrace_smoothToTwistedGroupCStar {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : SmoothTorus n θ) :
    twistedGroupTrace (torusCocycle θ) (smoothToTwistedGroupCStar hθ a) = a.coeff 0 := by
  rw [smoothToTwistedGroupCStar_apply]
  have hsum := ((summable_smoothToTwistedGroupCStar θ a).hasSum.map
    (twistedGroupTrace (torusCocycle θ)).toLinearMap.toAddMonoidHom
    (map_continuous (twistedGroupTrace (torusCocycle θ)))).tsum_eq
  change (twistedGroupTrace (torusCocycle θ)).toLinearMap.toAddMonoidHom _ = _
  rw [← hsum, tsum_eq_single (0 : Fin n → ℤ)]
  · change twistedGroupTrace (torusCocycle θ)
      (a.coeff 0 • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd 0) : _)) = a.coeff 0
    simp [map_smul]
  · intro k hk
    change twistedGroupTrace (torusCocycle θ)
      (a.coeff k • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) : _)) = 0
    rw [map_smul, twistedGroupTrace_leftRegular]
    simp [hk]

/-- `smoothToTwistedGroupCStar hθ` is injective. -/
theorem smoothToTwistedGroupCStar_injective {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) : Function.Injective (smoothToTwistedGroupCStar hθ) := by
  intro a b hab
  have hsub : smoothToTwistedGroupCStar hθ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  ext k
  have hk0 : ((SmoothTorus.basis (-k)) * (a - b)).coeff 0 = 0 := by
    rw [← twistedGroupTrace_smoothToTwistedGroupCStar hθ, map_mul, hsub, mul_zero, map_zero]
  have hcoeff : ((SmoothTorus.basis (-k)) * (a - b)).coeff 0 = (a - b).coeff k := by
    rw [SmoothTorus.mul_coeff, tsum_eq_single (-k)]
    · simp only [SmoothTorus.basis_coeff, ↓reduceIte, sub_neg_eq_add, zero_add, mul_one]
      have hm : moyalPhase θ (-k) k = 1 := by
        rw [moyalPhase_def, skewForm_neg_left, skewForm_self, neg_zero]
        simp
      rw [hm, one_mul]
    · intro j hj; simp [SmoothTorus.basis_coeff, hj]
  rw [hcoeff, SmoothTorus.sub_coeff, sub_eq_zero] at hk0
  exact hk0

/-- The range of `smoothToTwistedGroupCStar hθ` is dense in
`TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)`. -/
theorem denseRange_smoothToTwistedGroupCStar {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    Dense ((smoothToTwistedGroupCStar hθ).range :
      Set (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ))) := by
  let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)
  let R : StarSubalgebra ℂ A := (smoothToTwistedGroupCStar hθ).range
  let e := twistedGroupCStarTorusEquiv hθ
  have hgen_e : ∀ j : Fin n, (e (torusGen n θ j : _) : A) =
      (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) : A) :=
    fun j ↦ twistedGroupCStarTorusEquiv_gen hθ j
  have hmem_gen : ∀ j : Fin n,
      (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) : A) ∈ R := fun j ↦
    ⟨SmoothTorus.basis (Multiplicative.toAdd (torusLatticeGen j)), by
      change smoothToTwistedGroupCStar hθ _ = _
      rw [smoothToTwistedGroupCStar_basis, ofAdd_toAdd]⟩
  have hmem_zpow : ∀ (j : Fin n) (m : ℤ),
      e ((torusGen n θ j ^ m : unitary _) : _) ∈ R := fun j m ↦ by
    induction m using Int.induction_on with
    | zero => simp
    | succ a ih =>
      rw [zpow_add, zpow_one, Submonoid.coe_mul, map_mul]
      exact R.mul_mem ih (by rw [hgen_e]; exact hmem_gen j)
    | pred a ih =>
      rw [zpow_sub, zpow_one, Submonoid.coe_mul, map_mul]
      refine R.mul_mem ih ?_
      change e (star (torusGen n θ j : _)) ∈ R
      rw [map_star, hgen_e]; exact star_mem (hmem_gen j)
  have hmon : ∀ k : Fin n → ℤ, e (torusMonomial n θ k) ∈ R := fun k ↦ by
    rw [torusMonomial_def]
    have hlist : ∀ l : List (unitary (TorusModel n θ)),
        (∀ u ∈ l, e (u : _) ∈ R) → e (l.prod : _) ∈ R := by
      intro l hl
      induction l with
      | nil => simp
      | cons u t ih =>
        rw [List.prod_cons, Submonoid.coe_mul, map_mul]
        exact R.mul_mem (hl u (by simp)) (ih fun v hv ↦ hl v (by simp [hv]))
    exact hlist _ fun u hu ↦ by
      rw [List.mem_ofFn] at hu
      rcases hu with ⟨j, rfl⟩
      exact hmem_zpow j (k j)
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨c, hc⟩ := torusMonomial_dense θ (e.symm x) hε
  let y : A := e (c.sum fun k z ↦ z • torusMonomial n θ k)
  have hy_mem : y ∈ R := by
    change e (∑ k ∈ c.support, c k • torusMonomial n θ k) ∈ R
    rw [map_sum]
    exact R.sum_mem fun k _ ↦ by
      rw [map_smul]; exact R.smul_mem (hmon k) (c k)
  refine ⟨y, ?_, hy_mem⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hnorm_e : ‖x - y‖ = ‖e.symm x - c.sum fun k z ↦ z • torusMonomial n θ k‖ := by
    have h1 : x - y = e (e.symm x - c.sum fun k z ↦ z • torusMonomial n θ k) := by
      rw [map_sub, e.apply_symm_apply]
    rw [h1]
    exact StarAlgEquiv.norm_map e _
  rw [hnorm_e]; exact hc

/-- The canonical dense smooth $*$-subalgebra `smoothSubalgebra hθ` inside
`TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)`. -/
noncomputable def smoothSubalgebra {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    StarSubalgebra ℂ (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)) :=
  (smoothToTwistedGroupCStar hθ).range

/-- Canonical $*$-algebra equivalence `SmoothTorus n θ ≃⋆ₐ[ℂ] smoothSubalgebra hθ`. -/
noncomputable def smoothSubalgebraEquiv {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    SmoothTorus n θ ≃⋆ₐ[ℂ] smoothSubalgebra hθ :=
  StarAlgEquiv.ofBijective (smoothToTwistedGroupCStar hθ).rangeRestrict
    ⟨fun _ _ hab ↦ smoothToTwistedGroupCStar_injective hθ (congrArg Subtype.val hab),
      (smoothToTwistedGroupCStar hθ).rangeRestrict_surjective⟩

@[simp] lemma coe_smoothSubalgebraEquiv {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : SmoothTorus n θ) :
    ((smoothSubalgebraEquiv hθ a : smoothSubalgebra hθ) :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)) =
    smoothToTwistedGroupCStar hθ a := rfl

end SmoothEmbedding

/-! ### Section 3: Faithful-Trace Positivity Criterion -/

section FaithfulTracePositivity

/-- **Faithful-trace positivity criterion**: in a unital $C^*$-algebra `A` with a faithful
positive linear functional `τ : A →ₚ[ℂ] ℂ` and a dense $*$-subalgebra `A₀`, a self-adjoint
element `x : A` is nonnegative (`0 ≤ x`) whenever `0 ≤ τ (star a * x * a)` for all `a ∈ A₀`. -/
theorem nonneg_of_faithful_quad_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ}
    (hfaith : ∀ y : A, 0 ≤ y → τ y = 0 → y = 0)
    {A₀ : StarSubalgebra ℂ A} (hdense : Dense (A₀ : Set A))
    {x : A} (hx : IsSelfAdjoint x)
    (hquad : ∀ a : A₀, (0 : ℂ) ≤ τ (star (a : A) * x * (a : A))) :
    (0 : A) ≤ x := by
  have hall : ∀ b : A, (0 : ℂ) ≤ τ (star b * x * b) := fun b ↦ by
    have hcont : Continuous fun y : A ↦ τ (star y * x * y) :=
      (map_continuous τ).comp ((continuous_star.mul continuous_const).mul continuous_id)
    have hcl : IsClosed {y : A | (0 : ℂ) ≤ τ (star y * x * y)} :=
      isClosed_Ici.preimage hcont
    exact hdense.induction (fun y hy ↦ hquad ⟨y, hy⟩) hcl b
  have hxneg_nn : (0 : A) ≤ x⁻ := CFC.negPart_nonneg x
  have hxneg_sa : IsSelfAdjoint x⁻ := IsSelfAdjoint.of_nonneg hxneg_nn
  have hcube_nn : (0 : A) ≤ x⁻ * x⁻ * x⁻ := by
    simpa [hxneg_sa.star_eq] using star_left_conjugate_nonneg hxneg_nn x⁻
  have hmul : star x⁻ * x * x⁻ = -(x⁻ * x⁻ * x⁻) := by
    have hdec : x = x⁺ - x⁻ := (CFC.posPart_sub_negPart x hx).symm
    have horth : x⁺ * x⁻ = 0 := CFC.posPart_mul_negPart x
    calc star x⁻ * x * x⁻ = x⁻ * (x⁺ - x⁻) * x⁻ := by rw [hxneg_sa.star_eq, ← hdec]
      _ = x⁻ * (x⁺ * x⁻) - x⁻ * x⁻ * x⁻ := by rw [mul_sub, sub_mul, mul_assoc]
      _ = -(x⁻ * x⁻ * x⁻) := by rw [horth, mul_zero, zero_sub]
  have heq0 : τ (x⁻ * x⁻ * x⁻) = 0 := by
    have hge0 := hall x⁻
    rw [hmul, map_neg] at hge0
    exact le_antisymm (neg_nonneg.mp hge0) (map_nonneg τ hcube_nn)
  have hcube0 : x⁻ * x⁻ * x⁻ = 0 := hfaith _ hcube_nn heq0
  have hxneg0 : x⁻ = 0 := by
    have hsq0 : x⁻ * x⁻ = 0 := by
      have h4 : (x⁻ * x⁻) * (x⁻ * x⁻) = 0 := by rw [← mul_assoc, hcube0, zero_mul]
      have hnorm : ‖x⁻ * x⁻‖ ^ 2 = 0 := by
        have hsa : star (x⁻ * x⁻) = x⁻ * x⁻ := by rw [star_mul, hxneg_sa.star_eq]
        have := CStarRing.norm_star_mul_self (x := x⁻ * x⁻)
        rw [hsa, h4, norm_zero, ← sq] at this
        exact this.symm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hnorm : ‖x⁻‖ ^ 2 = 0 := by
      have := CStarRing.norm_star_mul_self (x := x⁻)
      rw [hxneg_sa.star_eq, hsq0, norm_zero, ← sq] at this
      exact this.symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hdec : x = x⁺ - x⁻ := (CFC.posPart_sub_negPart x hx).symm
  rw [hdec, hxneg0, sub_zero]
  exact CFC.posPart_nonneg x

end FaithfulTracePositivity

end RieffelHeisenberg

end CStarAlgebra
