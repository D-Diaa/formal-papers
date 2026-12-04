/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.VectorHardy
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Pairing

/-!
# Operator-Valued Circle Symbols, Block Toeplitz Operators, and Riesz Projection

This module develops bounded and $L^2$ operator-valued circle multiplication on
`UnitAddCircle` with normalized Haar measure `VectorHardy.circleMeasure`:

1. **Bounded and unbounded symbol actions (`opMulL2`, `opMulInfty`, `opMulUnbounded`)**:
   Every bounded symbol $F \in L^\infty(\mathbb{T}; \mathcal{L}(H))$ induces bounded
   multiplication operators on $L^2(\mathbb{T}; H)$ and $L^\infty(\mathbb{T}; H)$ without
   finite-dimensionality assumptions, while every $L^2$ symbol
   $\Phi \in L^2(\mathbb{T}; \mathcal{L}(H))$ acts from $L^\infty(\mathbb{T}; H)$ into
   $L^2(\mathbb{T}; H)$ via Hölder multiplication. Left and right symbol products
   `opSymMulLeft` and `opSymMulRight` combine $L^\infty$ and $L^2$ symbols cleanly.
2. **Block Toeplitz operators and analytic operator multipliers (`opToeplitz`, `opDiskEval`)**:
   A symbol $F \in L^\infty(\mathbb{T}; \mathcal{L}(H))$ belongs to
   $H^\infty(\mathbb{T}; \mathcal{L}(H))$ iff `opMulL2 F` preserves `hardySubmodule H`. On the
   open unit disk, analytic Toeplitz operators satisfy $(T_F f)(w) = F(w) f(w)$ and
   $(T_F)^* (k_w y) = k_w (F(w)^* y)$, giving $\|F(w)\| \le \|F\|_\infty$. Unbounded analytic
   symbols $\Psi \in H^2(\mathbb{T}; \mathcal{L}(H))$ map $H^\infty(\mathbb{T}; H)$ into
   $H^2(\mathbb{T}; H)$ with Cauchy convolution of Fourier coefficients.
3. **Neumann inversion in $H^\infty(\mathbb{T}; \mathcal{L}(H))$**: If
   $X \in H^\infty(\mathbb{T}; \mathcal{L}(H))$ satisfies $\|X\|_\infty < 1$, then $1 - X$ is a
   unit in $L^\infty(\mathbb{T}; \mathcal{L}(H))$ whose inverse belongs to
   $H^\infty(\mathbb{T}; \mathcal{L}(H))$.
4. **Finite-dimensional Riesz projection and $L^2$ symbol splitting**: When
   `FiniteDimensional ℂ H`, column decomposition against an orthonormal basis transfers
   `VectorHardy.hardyProj` to a bounded Riesz projection `opHardyProj` on
   $L^2(\mathbb{T}; \mathcal{L}(H))$ and yields $\Phi = \Psi + \Xi^*$ with
   $\Psi, \Xi \in H^2(\mathbb{T}; \mathcal{L}(H))$, together with the representation of
   bounded linear maps $H \to H^2(\mathbb{T}; H)$ as symbols in $H^2(\mathbb{T}; \mathcal{L}(H))$.

All results are proved under standard Lean axioms.

## Main declarations

* `VectorHardy.opMulL2`, `VectorHardy.opMulInfty`, `VectorHardy.opMulUnbounded`: $L^\infty$ and
  $L^2$ operator-valued circle multiplication operators.
* `VectorHardy.opSymMulLeft`, `VectorHardy.opSymMulRight`: left and right $L^\infty$–$L^2$
  operator symbol multiplication.
* `VectorHardy.opToeplitz`, `VectorHardy.opDiskEval`: block Toeplitz operators and disk
  evaluation of bounded analytic operator symbols.
* `VectorHardy.mem_hardyInfty_inv_one_sub`: closure of $H^\infty(\mathbb{T}; \mathcal{L}(H))$
  under Neumann inversion.
* `VectorHardy.opHardyProj`, `VectorHardy.opHardyAmbientProj`,
  `VectorHardy.exists_hardy_add_star_hardy`, `VectorHardy.clmToSymbol`: finite-dimensional Riesz
  projection, $\Phi = \Psi + \Xi^*$ splitting, and $H \to H^2(\mathbb{T}; H)$ symbol realization.
-/

public section

noncomputable section

open Filter MeasureTheory Submodule Topology
open scoped ENNReal InnerProductSpace ComplexConjugate InnerProduct

namespace VectorHardy

private theorem hasSum_int_iff_nat' {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℤ → α} (hf : ∀ n : ℤ, n < 0 → f n = 0) {a : α} :
    HasSum f a ↔ HasSum (fun n : ℕ ↦ f (n : ℤ)) a := by
  refine (Function.Injective.hasSum_iff Nat.cast_injective ?_).symm
  intro n hn
  apply hf n
  by_contra h
  exact hn ⟨n.toNat, by omega⟩

section NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Bounded pointwise multiplication of $L^2(\mathbb{T}; H)$ by an operator symbol
$F \in L^\infty(\mathbb{T}; \mathcal{L}(H))$. -/
def opMulL2 (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    Lp H 2 circleMeasure →L[ℂ] Lp H 2 circleMeasure :=
  (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).holderL circleMeasure ∞ 2 2 F

/-- Definitional characterization of `opMulL2`. -/
theorem opMulL2_def (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opMulL2 F = (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).holderL circleMeasure ∞ 2 2 F :=
  (rfl)

/-- Almost-everywhere action of `opMulL2 F` on `L²`. -/
theorem coeFn_opMulL2 (F : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : Lp H 2 circleMeasure) :
    (opMulL2 F f : UnitAddCircle → H) =ᵐ[circleMeasure] fun t ↦ F t (f t) := by
  simpa only [opMulL2_def, ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.id_apply]
    using (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).coeFn_holder (r := 2) F f

/-- Norm bound `‖opMulL2 F f‖ ≤ ‖F‖ * ‖f‖`. -/
theorem norm_opMulL2_apply_le (F : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (f : Lp H 2 circleMeasure) : ‖opMulL2 F f‖ ≤ ‖F‖ * ‖f‖ := by
  have h := (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).norm_holder_apply_apply_le (r := 2) F f
  have hid : ‖ContinuousLinearMap.id ℂ (H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1 : ‖ContinuousLinearMap.id ℂ (H →L[ℂ] H)‖ * ‖F‖ * ‖f‖ ≤ 1 * ‖F‖ * ‖f‖ := by gcongr
  simpa only [opMulL2_def, ContinuousLinearMap.holderL_apply_apply, one_mul] using h.trans h1

/-- Operator norm bound `‖opMulL2 F‖ ≤ ‖F‖`. -/
theorem norm_opMulL2_le (F : Lp (H →L[ℂ] H) ∞ circleMeasure) : ‖opMulL2 F‖ ≤ ‖F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) (norm_opMulL2_apply_le F)

/-- `opMulL2 0 = 0`. -/
@[simp]
theorem opMulL2_zero : opMulL2 (0 : Lp (H →L[ℂ] H) ∞ circleMeasure) = 0 := by
  simp [opMulL2]

/-- `opMulL2 1 = id`. -/
@[simp]
theorem opMulL2_one :
    opMulL2 (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) =
      ContinuousLinearMap.id ℂ (Lp H 2 circleMeasure) := by
  ext f
  filter_upwards [coeFn_opMulL2 1 f, Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure)] with
    t ht h1
  simp [ht, h1]

/-- `opMulL2` is additive in the symbol. -/
@[simp]
theorem opMulL2_add (F G : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opMulL2 (F + G) = opMulL2 F + opMulL2 G := by
  simp [opMulL2]

/-- `opMulL2` is complex-linear in the symbol. -/
@[simp]
theorem opMulL2_smul (c : ℂ) (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opMulL2 (c • F) = c • opMulL2 F := by
  simp [opMulL2]

/-- `opMulL2` respects symbol multiplication as operator composition. -/
theorem opMulL2_mul (F G : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opMulL2 (F * G) = opMulL2 F ∘L opMulL2 G := by
  ext f
  filter_upwards [coeFn_opMulL2 (F * G) f, coeFn_opMulL2 F (opMulL2 G f), coeFn_opMulL2 G f,
    Lp.coeFn_mul F G] with t hFG hF hG hmul
  simp [hFG, hF, hG, hmul]

/-- `opMulL2` on a constant operator symbol applies the operator almost everywhere. -/
theorem opMulL2_const (A : H →L[ℂ] H) (f : Lp H 2 circleMeasure) :
    opMulL2 (Lp.const ∞ circleMeasure A) f = A.compLpL 2 circleMeasure f := by
  apply Lp.ext
  filter_upwards [coeFn_opMulL2 (Lp.const ∞ circleMeasure A) f,
    Lp.coeFn_const ∞ circleMeasure A, A.coeFn_compLpL f] with t ht hc hcomp
  rw [ht, hc, Function.const_apply, hcomp]

/-- `opMulL2` on the scalar embedding acts by scalar multiplication. -/
@[simp]
theorem opMulL2_algebraMap (c : ℂ) :
    opMulL2 (algebraMap ℂ (Lp (H →L[ℂ] H) ∞ circleMeasure) c) =
      c • ContinuousLinearMap.id ℂ (Lp H 2 circleMeasure) := by
  ext f
  filter_upwards [coeFn_opMulL2 (algebraMap ℂ (Lp (H →L[ℂ] H) ∞ circleMeasure) c) f,
    Lp.coeFn_algebraMap (R := H →L[ℂ] H) (μ := circleMeasure) c,
    Lp.coeFn_smul c f] with t ht ha hs
  simp [ht, ha, hs]

/-- Multiplying the identity operator symbol by a scalar `Lp ℂ ∞` function gives
`Lp.multiplicationOperator`. -/
theorem opMulL2_smul_one (a : Lp ℂ ∞ circleMeasure) :
    opMulL2 (a • (1 : Lp (H →L[ℂ] H) ∞ circleMeasure)) = Lp.multiplicationOperator a := by
  ext f
  filter_upwards [coeFn_opMulL2 (a • (1 : Lp (H →L[ℂ] H) ∞ circleMeasure)) f,
    Lp.coeFn_lpSMul (r := ∞) a (1 : Lp (H →L[ℂ] H) ∞ circleMeasure),
    Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure),
    Lp.multiplicationOperator_ae a f] with t h1 h2 h3 h4
  simp [h1, h2, h3, h4]

/-- Bounded pointwise multiplication of $L^\infty(\mathbb{T}; H)$ by
$F \in L^\infty(\mathbb{T}; \mathcal{L}(H))$. -/
def opMulInfty (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    Lp H ∞ circleMeasure →L[ℂ] Lp H ∞ circleMeasure :=
  (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).holderL circleMeasure ∞ ∞ ∞ F

/-- Definitional characterization of `opMulInfty`. -/
theorem opMulInfty_def (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opMulInfty F = (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).holderL circleMeasure ∞ ∞ ∞ F :=
  (rfl)

/-- Almost-everywhere action of `opMulInfty F` on `L∞`. -/
theorem coeFn_opMulInfty (F : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : Lp H ∞ circleMeasure) :
    (opMulInfty F f : UnitAddCircle → H) =ᵐ[circleMeasure] fun t ↦ F t (f t) := by
  simpa only [opMulInfty_def, ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.id_apply]
    using (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).coeFn_holder (r := ∞) F f

/-- `opMulInfty 1` is the identity. -/
@[simp]
theorem opMulInfty_one :
    opMulInfty (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) =
      ContinuousLinearMap.id ℂ (Lp H ∞ circleMeasure) := by
  ext f
  filter_upwards [coeFn_opMulInfty 1 f, Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure)] with
    t ht h1
  simp [ht, h1]

/-- `opMulInfty` respects symbol multiplication as composition. -/
theorem opMulInfty_mul (F G : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opMulInfty (F * G) = opMulInfty F ∘L opMulInfty G := by
  ext f
  filter_upwards [coeFn_opMulInfty (F * G) f, coeFn_opMulInfty F (opMulInfty G f),
    coeFn_opMulInfty G f, Lp.coeFn_mul F G] with t hFG hF hG hmul
  simp [hFG, hF, hG, hmul]

/-- `linftyToL2` intertwines `opMulInfty` and `opMulL2`. -/
@[simp]
theorem linftyToL2_opMulInfty (F : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : Lp H ∞ circleMeasure) :
    linftyToL2 (opMulInfty F f) = opMulL2 F (linftyToL2 f) := by
  apply Lp.ext
  filter_upwards [coeFn_linftyToL2 (opMulInfty F f), coeFn_opMulInfty F f,
    coeFn_opMulL2 F (linftyToL2 f), coeFn_linftyToL2 f] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Pointwise multiplication of bounded functions $f \in L^\infty(\mathbb{T}; H)$ by an
unbounded operator symbol $\Phi \in L^2(\mathbb{T}; \mathcal{L}(H))$, landing in
$L^2(\mathbb{T}; H)$. -/
def opMulUnbounded (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    Lp H ∞ circleMeasure →L[ℂ] Lp H 2 circleMeasure :=
  (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).holderL circleMeasure 2 ∞ 2 Φ

/-- Definitional characterization of `opMulUnbounded`. -/
theorem opMulUnbounded_def (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    opMulUnbounded Φ =
      (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).holderL circleMeasure 2 ∞ 2 Φ :=
  (rfl)

/-- Almost-everywhere action of `opMulUnbounded Φ`. -/
theorem coeFn_opMulUnbounded (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) (f : Lp H ∞ circleMeasure) :
    (opMulUnbounded Φ f : UnitAddCircle → H) =ᵐ[circleMeasure] fun t ↦ Φ t (f t) := by
  simpa only [opMulUnbounded_def, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.id_apply] using
    (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).coeFn_holder (r := 2) Φ f

/-- Norm bound `‖opMulUnbounded Φ f‖ ≤ ‖Φ‖ * ‖f‖`. -/
theorem norm_opMulUnbounded_apply_le (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (f : Lp H ∞ circleMeasure) : ‖opMulUnbounded Φ f‖ ≤ ‖Φ‖ * ‖f‖ := by
  have h := (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).norm_holder_apply_apply_le (r := 2) Φ f
  have hid : ‖ContinuousLinearMap.id ℂ (H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1 : ‖ContinuousLinearMap.id ℂ (H →L[ℂ] H)‖ * ‖Φ‖ * ‖f‖ ≤ 1 * ‖Φ‖ * ‖f‖ := by gcongr
  simpa only [opMulUnbounded_def, ContinuousLinearMap.holderL_apply_apply, one_mul] using
    h.trans h1

/-- `opMulUnbounded 0 = 0`. -/
@[simp]
theorem opMulUnbounded_zero : opMulUnbounded (0 : Lp (H →L[ℂ] H) 2 circleMeasure) = 0 := by
  simp [opMulUnbounded]

/-- `opMulUnbounded` is additive in the symbol. -/
@[simp]
theorem opMulUnbounded_add_left (Φ Ψ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    opMulUnbounded (Φ + Ψ) = opMulUnbounded Φ + opMulUnbounded Ψ := by
  simp [opMulUnbounded]

/-- `opMulUnbounded` is complex-linear in the symbol. -/
@[simp]
theorem opMulUnbounded_smul_left (c : ℂ) (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    opMulUnbounded (c • Φ) = c • opMulUnbounded Φ := by
  simp [opMulUnbounded]

/-- On `linftyToL2 F`, `opMulUnbounded` agrees with `opMulL2 F` via `linftyToL2`. -/
@[simp]
theorem opMulUnbounded_linftyToL2 (F : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (f : Lp H ∞ circleMeasure) :
    opMulUnbounded (linftyToL2 F) f = opMulL2 F (linftyToL2 f) := by
  apply Lp.ext
  filter_upwards [coeFn_opMulUnbounded (linftyToL2 F) f, coeFn_linftyToL2 F,
    coeFn_opMulL2 F (linftyToL2 f), coeFn_linftyToL2 f] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Left multiplication of an $L^2$ operator symbol by an $L^\infty$ operator symbol. -/
def opSymMulLeft (A : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) : Lp (H →L[ℂ] H) 2 circleMeasure :=
  (ContinuousLinearMap.compL ℂ H H H).holderL circleMeasure ∞ 2 2 A Φ

/-- Right multiplication of an $L^2$ operator symbol by an $L^\infty$ operator symbol. -/
def opSymMulRight (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (B : Lp (H →L[ℂ] H) ∞ circleMeasure) : Lp (H →L[ℂ] H) 2 circleMeasure :=
  (ContinuousLinearMap.compL ℂ H H H).holderL circleMeasure 2 ∞ 2 Φ B

/-- Definitional characterization of `opSymMulLeft`. -/
theorem opSymMulLeft_def (A : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    opSymMulLeft A Φ =
      (ContinuousLinearMap.compL ℂ H H H).holderL circleMeasure ∞ 2 2 A Φ :=
  (rfl)

/-- Definitional characterization of `opSymMulRight`. -/
theorem opSymMulRight_def (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (B : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opSymMulRight Φ B =
      (ContinuousLinearMap.compL ℂ H H H).holderL circleMeasure 2 ∞ 2 Φ B :=
  (rfl)

/-- Almost-everywhere action of `opSymMulLeft`. -/
theorem coeFn_opSymMulLeft (A : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    (opSymMulLeft A Φ : UnitAddCircle → (H →L[ℂ] H)) =ᵐ[circleMeasure] fun t ↦ A t ∘L Φ t := by
  simpa only [opSymMulLeft_def, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.compL_apply] using
    (ContinuousLinearMap.compL ℂ H H H).coeFn_holder (r := 2) A Φ

/-- Almost-everywhere action of `opSymMulRight`. -/
theorem coeFn_opSymMulRight (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (B : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    (opSymMulRight Φ B : UnitAddCircle → (H →L[ℂ] H)) =ᵐ[circleMeasure] fun t ↦ Φ t ∘L B t := by
  simpa only [opSymMulRight_def, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.compL_apply] using
    (ContinuousLinearMap.compL ℂ H H H).coeFn_holder (r := 2) Φ B

/-- `opSymMulLeft 1 Φ = Φ`. -/
@[simp]
theorem opSymMulLeft_one (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    opSymMulLeft 1 Φ = Φ := by
  apply Lp.ext
  filter_upwards [coeFn_opSymMulLeft 1 Φ,
    Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure)] with t ht h1
  ext x
  simp [ht, h1]

/-- `opSymMulRight Φ 1 = Φ`. -/
@[simp]
theorem opSymMulRight_one (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    opSymMulRight Φ 1 = Φ := by
  apply Lp.ext
  filter_upwards [coeFn_opSymMulRight Φ 1,
    Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure)] with t ht h1
  ext x
  simp [ht, h1]

/-- Associativity of `opSymMulLeft` with `L∞` multiplication. -/
theorem opSymMulLeft_assoc (A₁ A₂ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    opSymMulLeft (A₁ * A₂) Φ = opSymMulLeft A₁ (opSymMulLeft A₂ Φ) := by
  apply Lp.ext
  filter_upwards [coeFn_opSymMulLeft (A₁ * A₂) Φ, coeFn_opSymMulLeft A₁ (opSymMulLeft A₂ Φ),
    coeFn_opSymMulLeft A₂ Φ, Lp.coeFn_mul A₁ A₂] with t h1 h2 h3 hmul
  simp [h1, h2, h3, hmul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- Associativity of `opSymMulRight` with `L∞` multiplication. -/
theorem opSymMulRight_assoc (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (B₁ B₂ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opSymMulRight Φ (B₁ * B₂) = opSymMulRight (opSymMulRight Φ B₁) B₂ := by
  apply Lp.ext
  filter_upwards [coeFn_opSymMulRight Φ (B₁ * B₂), coeFn_opSymMulRight (opSymMulRight Φ B₁) B₂,
    coeFn_opSymMulRight Φ B₁, Lp.coeFn_mul B₁ B₂] with t h1 h2 h3 hmul
  simp [h1, h2, h3, hmul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- Left and right symbol multiplications associate with each other. -/
theorem opSymMulLeft_opSymMulRight (A : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) (B : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opSymMulLeft A (opSymMulRight Φ B) = opSymMulRight (opSymMulLeft A Φ) B := by
  apply Lp.ext
  filter_upwards [coeFn_opSymMulLeft A (opSymMulRight Φ B), coeFn_opSymMulRight Φ B,
    coeFn_opSymMulRight (opSymMulLeft A Φ) B, coeFn_opSymMulLeft A Φ] with t h1 h2 h3 h4
  simp [h1, h2, h3, h4, ContinuousLinearMap.comp_assoc]

/-- On `linftyToL2`, `opSymMulLeft` agrees with `L∞` multiplication. -/
theorem opSymMulLeft_linftyToL2 (A B : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opSymMulLeft A (linftyToL2 B) = linftyToL2 (A * B) := by
  apply Lp.ext
  filter_upwards [coeFn_opSymMulLeft A (linftyToL2 B), coeFn_linftyToL2 B,
    coeFn_linftyToL2 (A * B), Lp.coeFn_mul A B] with t h1 h2 h3 hmul
  simp [h1, h2, h3, hmul, ContinuousLinearMap.mul_def]

/-- On `linftyToL2`, `opSymMulRight` agrees with `L∞` multiplication. -/
theorem opSymMulRight_linftyToL2 (A B : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opSymMulRight (linftyToL2 A) B = linftyToL2 (A * B) := by
  apply Lp.ext
  filter_upwards [coeFn_opSymMulRight (linftyToL2 A) B, coeFn_linftyToL2 A,
    coeFn_linftyToL2 (A * B), Lp.coeFn_mul A B] with t h1 h2 h3 hmul
  simp [h1, h2, h3, hmul, ContinuousLinearMap.mul_def]

/-- `opMulUnbounded` pulls `opSymMulLeft` out as `opMulL2`. -/
@[simp]
theorem opMulUnbounded_opSymMulLeft (A : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) (f : Lp H ∞ circleMeasure) :
    opMulUnbounded (opSymMulLeft A Φ) f = opMulL2 A (opMulUnbounded Φ f) := by
  apply Lp.ext
  filter_upwards [coeFn_opMulUnbounded (opSymMulLeft A Φ) f, coeFn_opSymMulLeft A Φ,
    coeFn_opMulL2 A (opMulUnbounded Φ f), coeFn_opMulUnbounded Φ f] with t h1 h2 h3 h4
  rw [h1, h2, ContinuousLinearMap.comp_apply, h3, h4]

/-- `opMulUnbounded` pushes `opSymMulRight` onto `opMulInfty`. -/
@[simp]
theorem opMulUnbounded_opSymMulRight (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (B : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : Lp H ∞ circleMeasure) :
    opMulUnbounded (opSymMulRight Φ B) f = opMulUnbounded Φ (opMulInfty B f) := by
  apply Lp.ext
  filter_upwards [coeFn_opMulUnbounded (opSymMulRight Φ B) f, coeFn_opSymMulRight Φ B,
    coeFn_opMulUnbounded Φ (opMulInfty B f), coeFn_opMulInfty B f] with t h1 h2 h3 h4
  rw [h1, h2, ContinuousLinearMap.comp_apply, h3, h4]

/-- Bounded Fourier mode $t \mapsto e^{2\pi i n t} x$ in $L^\infty(\mathbb{T}; H)$. -/
def fourierModeInfty (n : ℤ) (x : H) : Lp H ∞ circleMeasure :=
  fourierLp (T := 1) ∞ n • Lp.const ∞ circleMeasure x

/-- Almost-everywhere representative of `fourierModeInfty`. -/
theorem coeFn_fourierModeInfty (n : ℤ) (x : H) :
    (fourierModeInfty n x : UnitAddCircle → H) =ᵐ[circleMeasure] fun t ↦ fourier n t • x := by
  rw [fourierModeInfty]
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (fourierLp (T := 1) ∞ n) (Lp.const ∞ circleMeasure x),
    coeFn_fourierLp (T := 1) ∞ n, Lp.coeFn_const ∞ circleMeasure x] with t h1 h2 h3
  rw [h1]
  change (fourierLp (T := 1) ∞ n : UnitAddCircle → ℂ) t •
      (Lp.const ∞ circleMeasure x : UnitAddCircle → H) t = _
  rw [h2, h3, Function.const_apply]

/-- `linftyToL2` sends `fourierModeInfty n x` to `fourierMode n x`. -/
@[simp]
theorem linftyToL2_fourierModeInfty (n : ℤ) (x : H) :
    linftyToL2 (fourierModeInfty n x) = fourierMode n x := by
  apply Lp.ext
  exact (coeFn_linftyToL2 _).trans ((coeFn_fourierModeInfty n x).trans (coeFn_fourierMode n x).symm)

/-- Nonnegative bounded Fourier modes lie in `hardyInfty H`. -/
theorem fourierModeInfty_mem_hardyInfty [CompleteSpace H] (n : ℕ) (x : H) :
    fourierModeInfty (n : ℤ) x ∈ hardyInfty H := by
  rw [← linftyToL2_mem_hardySubmodule_iff, linftyToL2_fourierModeInfty]
  exact fourierMode_mem_hardySubmodule n x

end NormedSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma integrable_lpOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : Lp (H →L[ℂ] H) p circleMeasure) :
    Integrable (Φ : UnitAddCircle → (H →L[ℂ] H)) circleMeasure :=
  (Lp.memLp Φ).integrable Fact.out

/-- Taking pointwise adjoint of an operator symbol flips the sign of Fourier indices and takes
the adjoint of each Fourier coefficient. -/
theorem fourierCoeff_star_op {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Φ : Lp (H →L[ℂ] H) p circleMeasure) (n : ℤ) :
    fourierCoeff ((star Φ : Lp (H →L[ℂ] H) p circleMeasure) :
      UnitAddCircle → (H →L[ℂ] H)) n =
      (fourierCoeff (Φ : UnitAddCircle → (H →L[ℂ] H)) (-n))† := by
  ext y
  apply ext_inner_left ℂ
  intro x
  have hint_star : Integrable
      (fun t : UnitAddCircle ↦ fourier (-n) t • ((star Φ : Lp (H →L[ℂ] H) p circleMeasure) t))
      circleMeasure := (integrable_lpOp (star Φ)).fourier_smul (-n)
  have hint_phi : Integrable (fun t : UnitAddCircle ↦ fourier n t • Φ t) circleMeasure :=
    (integrable_lpOp Φ).fourier_smul n
  have hL : ⟪x, fourierCoeff ((star Φ : Lp (H →L[ℂ] H) p circleMeasure) :
      UnitAddCircle → (H →L[ℂ] H)) n y⟫_ℂ =
      ∫ t : UnitAddCircle, fourier (-n) t * ⟪Φ t x, y⟫_ℂ ∂circleMeasure := by
    rw [fourierCoeff]
    change ⟪x, (ContinuousLinearMap.apply ℂ H y)
      (∫ t : UnitAddCircle, fourier (-n) t • (star Φ : Lp (H →L[ℂ] H) p circleMeasure) t
        ∂circleMeasure)⟫_ℂ = _
    rw [← (ContinuousLinearMap.apply ℂ H y).integral_comp_comm hint_star]
    change (innerSL ℂ x) (∫ t : UnitAddCircle,
      (ContinuousLinearMap.apply ℂ H y) (fourier (-n) t •
        (star Φ : Lp (H →L[ℂ] H) p circleMeasure) t) ∂circleMeasure) = _
    rw [← (innerSL ℂ x).integral_comp_comm
      ((ContinuousLinearMap.apply ℂ H y).integrable_comp hint_star)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star Φ] with t hstar
    simp only [ContinuousLinearMap.apply_apply, smul_apply, Pi.star_apply,
      innerSL_apply_apply, hstar, inner_smul_right, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hR : ⟪x, ((fourierCoeff (Φ : UnitAddCircle → (H →L[ℂ] H)) (-n))†) y⟫_ℂ =
      ∫ t : UnitAddCircle, fourier (-n) t * ⟪Φ t x, y⟫_ℂ ∂circleMeasure := by
    rw [ContinuousLinearMap.adjoint_inner_right, fourierCoeff, neg_neg]
    change ⟪(ContinuousLinearMap.apply ℂ H x)
      (∫ t : UnitAddCircle, fourier n t • Φ t ∂circleMeasure), y⟫_ℂ = _
    rw [← (ContinuousLinearMap.apply ℂ H x).integral_comp_comm hint_phi, ← inner_conj_symm]
    change starRingEnd ℂ ((innerSL ℂ y) (∫ t : UnitAddCircle,
      (ContinuousLinearMap.apply ℂ H x) (fourier n t • Φ t) ∂circleMeasure)) = _
    rw [← (innerSL ℂ y).integral_comp_comm
      ((ContinuousLinearMap.apply ℂ H x).integrable_comp hint_phi), ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [ContinuousLinearMap.apply_apply, smul_apply,
      innerSL_apply_apply, inner_smul_right, map_mul, inner_conj_symm, ← fourier_neg]
  exact hL.trans hR.symm

/-- `star` anti-commutes with `opSymMulLeft` and `opSymMulRight`. -/
@[simp]
theorem star_opSymMulLeft (A : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    star (opSymMulLeft A Φ) = opSymMulRight (star Φ) (star A) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (opSymMulLeft A Φ), coeFn_opSymMulLeft A Φ,
    coeFn_opSymMulRight (star Φ) (star A), Lp.coeFn_star Φ, Lp.coeFn_star A] with
    t h1 h2 h3 h4 h5
  simp [h1, h2, h3, h4, h5, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp]

/-- `star` anti-commutes with `opSymMulRight` and `opSymMulLeft`. -/
@[simp]
theorem star_opSymMulRight (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (B : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    star (opSymMulRight Φ B) = opSymMulLeft (star B) (star Φ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (opSymMulRight Φ B), coeFn_opSymMulRight Φ B,
    coeFn_opSymMulLeft (star B) (star Φ), Lp.coeFn_star Φ, Lp.coeFn_star B] with
    t h1 h2 h3 h4 h5
  simp [h1, h2, h3, h4, h5, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp]

/-- The Hilbert-space adjoint of `opMulL2 F` is `opMulL2 (star F)`. -/
@[simp]
theorem adjoint_opMulL2 (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    ContinuousLinearMap.adjoint (opMulL2 F) = opMulL2 (star F) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_opMulL2 (star F) f, coeFn_opMulL2 F g, Lp.coeFn_star F] with t hf hg hs
  simp [hf, hg, hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Adjoint pairing for unbounded $L^2$ operator symbols against bounded functions:
`⟪opMulUnbounded Φ f, linftyToL2 g⟫ = ⟪linftyToL2 f, opMulUnbounded (star Φ) g⟫`. -/
theorem opMulUnbounded_inner_left (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (f g : Lp H ∞ circleMeasure) :
    ⟪opMulUnbounded Φ f, linftyToL2 g⟫_ℂ = ⟪linftyToL2 f, opMulUnbounded (star Φ) g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_opMulUnbounded Φ f, coeFn_linftyToL2 g, coeFn_linftyToL2 f,
    coeFn_opMulUnbounded (star Φ) g, Lp.coeFn_star Φ] with t h1 h2 h3 h4 h5
  simp [h1, h2, h3, h4, h5, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- The block Toeplitz operator $T_F = P_+ M_F|_{H^2(H)}$ associated with
$F \in L^\infty(\mathbb{T}; \mathcal{L}(H))$. -/
def opToeplitz (F : Lp (H →L[ℂ] H) ∞ circleMeasure) : HardySpace H →L[ℂ] HardySpace H :=
  hardyProj ∘L opMulL2 F ∘L (hardySubmodule H).subtypeL

/-- Definitional characterization of `opToeplitz`. -/
theorem opToeplitz_def (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    opToeplitz F = hardyProj ∘L opMulL2 F ∘L (hardySubmodule H).subtypeL :=
  (rfl)

/-- Ambient $L^2$ coercion of `opToeplitz F f`. -/
theorem coe_opToeplitz_apply (F : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : HardySpace H) :
    (opToeplitz F f : Lp H 2 circleMeasure) =
      hardyAmbientProj (opMulL2 F (f : Lp H 2 circleMeasure)) := by
  rw [opToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    coe_hardyProj_apply, Submodule.subtypeL_apply]

/-- Inner product identity for `opToeplitz`. -/
theorem inner_opToeplitz_apply (F : Lp (H →L[ℂ] H) ∞ circleMeasure) (f g : HardySpace H) :
    ⟪f, opToeplitz F g⟫_ℂ =
      ⟪(f : Lp H 2 circleMeasure), opMulL2 F (g : Lp H 2 circleMeasure)⟫_ℂ := by
  rw [opToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hardyProj_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.subtypeL_apply]

/-- Adjoint of `opToeplitz F` is `opToeplitz (star F)`. -/
@[simp]
theorem adjoint_opToeplitz (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    ContinuousLinearMap.adjoint (opToeplitz F) = opToeplitz (star F) := by
  rw [opToeplitz_def, opToeplitz_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL, hardyProj_def,
    Submodule.adjoint_orthogonalProjectionOnto, adjoint_opMulL2, ContinuousLinearMap.comp_assoc]

/-- `opToeplitz 1 = id`. -/
@[simp]
theorem opToeplitz_one :
    opToeplitz (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) = ContinuousLinearMap.id ℂ (HardySpace H) := by
  ext f : 1
  apply Subtype.ext
  rw [coe_opToeplitz_apply, opMulL2_one, ContinuousLinearMap.id_apply, hardyAmbientProj_coe]
  rfl

/-- Norm bound `‖opToeplitz F‖ ≤ ‖F‖`. -/
theorem norm_opToeplitz_le (F : Lp (H →L[ℂ] H) ∞ circleMeasure) : ‖opToeplitz F‖ ≤ ‖F‖ := by
  calc ‖opToeplitz F‖
      ≤ ‖hardyProj (E := H)‖ * ‖opMulL2 F ∘L (hardySubmodule H).subtypeL‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖hardyProj (E := H)‖ * (‖opMulL2 F‖ * ‖(hardySubmodule H).subtypeL‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖F‖ * 1) := by
        gcongr
        · rw [hardyProj_def]; exact (hardySubmodule H).orthogonalProjectionOnto_norm_le
        · exact norm_opMulL2_le F
        · exact (hardySubmodule H).norm_subtypeL_le
    _ = ‖F‖ := by ring

/-- Fourier coefficients of `opMulL2 F (fourierMode m x)` shift by `m`. -/
@[simp]
theorem fourierCoeff_opMulL2_fourierMode (F : Lp (H →L[ℂ] H) ∞ circleMeasure) (m : ℤ)
    (x : H) (n : ℤ) :
    fourierCoeff (opMulL2 F (fourierMode m x) : UnitAddCircle → H) n =
      fourierCoeff (F : UnitAddCircle → (H →L[ℂ] H)) (n - m) x := by
  have hae : (opMulL2 F (fourierMode m x) : UnitAddCircle → H) =ᵐ[circleMeasure]
      fun t ↦ fourier m t • F t x := by
    filter_upwards [coeFn_opMulL2 F (fourierMode m x), coeFn_fourierMode m x] with t h1 h2
    rw [h1, h2, map_smul]
  rw [congrFun (fourierCoeff_congr_ae hae) n, fourierCoeff, fourierCoeff]
  have hint : Integrable (fun t : UnitAddCircle ↦ fourier (-(n - m)) t • F t) circleMeasure :=
    ((Lp.memLp F).integrable le_top).fourier_smul (-(n - m))
  change ∫ t, fourier (-n) t • (fourier m t • F t x) ∂circleMeasure =
    (ContinuousLinearMap.apply ℂ H x) (∫ t, fourier (-(n - m)) t • F t ∂circleMeasure)
  rw [← (ContinuousLinearMap.apply ℂ H x).integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_smul,
    ← fourier_add]
  congr 3
  ring

/-- Fourier coefficients of `opMulUnbounded Φ (fourierModeInfty m x)` shift by `m`. -/
@[simp]
theorem fourierCoeff_opMulUnbounded_fourierModeInfty (Φ : Lp (H →L[ℂ] H) 2 circleMeasure)
    (m : ℤ) (x : H) (n : ℤ) :
    fourierCoeff (opMulUnbounded Φ (fourierModeInfty m x) : UnitAddCircle → H) n =
      fourierCoeff (Φ : UnitAddCircle → (H →L[ℂ] H)) (n - m) x := by
  have hae : (opMulUnbounded Φ (fourierModeInfty m x) : UnitAddCircle → H) =ᵐ[circleMeasure]
      fun t ↦ fourier m t • Φ t x := by
    filter_upwards [coeFn_opMulUnbounded Φ (fourierModeInfty m x),
      coeFn_fourierModeInfty m x] with t h1 h2
    rw [h1, h2, map_smul]
  rw [congrFun (fourierCoeff_congr_ae hae) n, fourierCoeff, fourierCoeff]
  have hint : Integrable (fun t : UnitAddCircle ↦ fourier (-(n - m)) t • Φ t) circleMeasure :=
    (integrable_lpOp Φ).fourier_smul (-(n - m))
  change ∫ t, fourier (-n) t • (fourier m t • Φ t x) ∂circleMeasure =
    (ContinuousLinearMap.apply ℂ H x) (∫ t, fourier (-(n - m)) t • Φ t ∂circleMeasure)
  rw [← (ContinuousLinearMap.apply ℂ H x).integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_smul,
    ← fourier_add]
  congr 3
  ring

/-- `F ∈ hardyInfty (H →L[ℂ] H)` iff `opMulL2 F` leaves `hardySubmodule H` invariant. -/
theorem opMulL2_mem_hardySubmodule_iff (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    F ∈ hardyInfty (H →L[ℂ] H) ↔ ∀ f ∈ hardySubmodule H, opMulL2 F f ∈ hardySubmodule H := by
  rw [mem_hardyInfty_iff]
  constructor
  · intro hF f hf
    have hsum : HasSum
        (fun n : ℕ ↦ opMulL2 F (fourierMode (n : ℤ) (fourierCoeff (f : UnitAddCircle → H) n)))
        (opMulL2 F f) := by
      have h0 := (hasSum_fourierMode_fourierCoeff f).map (opMulL2 F) (opMulL2 F).continuous
      exact (hasSum_int_iff_nat' fun n hn ↦ by
        dsimp only [Function.comp_def]
        rw [(mem_hardySubmodule_iff _).mp hf n hn, fourierMode_def, map_zero, map_zero,
          map_zero]).mp h0
    refine isClosed_hardySubmodule.mem_of_tendsto hsum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Submodule.sum_mem _ fun n _ ↦ ?_)
    rw [mem_hardySubmodule_iff]
    intro k hk
    rw [fourierCoeff_opMulL2_fourierMode, hF (k - (n : ℤ)) (by omega), zero_apply]
  · intro hinv n hn
    ext x
    have hconst : fourierMode 0 x ∈ hardySubmodule H := fourierMode_mem_hardySubmodule 0 x
    have h0 := (mem_hardySubmodule_iff _).mp (hinv (fourierMode 0 x) hconst) n hn
    simpa only [fourierCoeff_opMulL2_fourierMode, sub_zero, zero_apply] using h0

/-- For `F ∈ hardyInfty (H →L[ℂ] H)`, `opToeplitz F` acts by plain multiplication on `H²(H)`. -/
theorem coe_opToeplitz_of_mem_hardyInfty {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (f : HardySpace H) :
    (opToeplitz F f : Lp H 2 circleMeasure) = opMulL2 F (f : Lp H 2 circleMeasure) := by
  rw [coe_opToeplitz_apply, hardyAmbientProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr
    ((opMulL2_mem_hardySubmodule_iff F).mp hF (f : Lp H 2 circleMeasure) f.2)

/-- `hardyInfty (H →L[ℂ] H)` is closed under multiplication. -/
theorem mem_hardyInfty_mul {F G : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (hG : G ∈ hardyInfty (H →L[ℂ] H)) :
    F * G ∈ hardyInfty (H →L[ℂ] H) := by
  rw [opMulL2_mem_hardySubmodule_iff]
  intro f hf
  rw [opMulL2_mul, ContinuousLinearMap.comp_apply]
  exact (opMulL2_mem_hardySubmodule_iff F).mp hF _ ((opMulL2_mem_hardySubmodule_iff G).mp hG f hf)

/-- `1` belongs to `hardyInfty (H →L[ℂ] H)`. -/
theorem one_mem_hardyInfty : (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) ∈ hardyInfty (H →L[ℂ] H) := by
  rw [opMulL2_mem_hardySubmodule_iff, opMulL2_one]
  intro f hf
  simpa using hf

/-- Constants belong to `hardyInfty (H →L[ℂ] H)`. -/
theorem const_mem_hardyInfty (A : H →L[ℂ] H) :
    Lp.const ∞ circleMeasure A ∈ hardyInfty (H →L[ℂ] H) := by
  rw [mem_hardyInfty_iff]
  intro n hn
  rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_const ∞ circleMeasure A)) n]
  change fourierCoeff (fun _ : UnitAddCircle ↦ A) n = 0
  rw [fourierCoeff_const, Pi.single_eq_of_ne (ne_of_lt hn)]

/-- Powers of `F ∈ hardyInfty (H →L[ℂ] H)` remain in `hardyInfty (H →L[ℂ] H)`. -/
theorem pow_mem_hardyInfty {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (n : ℕ) : F ^ n ∈ hardyInfty (H →L[ℂ] H) := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_hardyInfty
  | succ k ih => rw [pow_succ]; exact mem_hardyInfty_mul ih hF

/-- For `F, G ∈ hardyInfty (H →L[ℂ] H)`, `opToeplitz (F * G) = opToeplitz F ∘L opToeplitz G`. -/
theorem opToeplitz_mul_of_mem_hardyInfty {F G : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (hG : G ∈ hardyInfty (H →L[ℂ] H)) :
    opToeplitz (F * G) = opToeplitz F ∘L opToeplitz G := by
  ext f : 1
  apply Subtype.ext
  rw [coe_opToeplitz_of_mem_hardyInfty (mem_hardyInfty_mul hF hG), opMulL2_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    coe_opToeplitz_of_mem_hardyInfty hF, coe_opToeplitz_of_mem_hardyInfty hG]

/-- Holomorphic disk evaluation $F(w) \in \mathcal{L}(H)$ of a bounded analytic operator symbol
$F \in H^\infty(\mathbb{T}; \mathcal{L}(H))$. -/
def opDiskEval (F : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (w : ℂ) : H →L[ℂ] H :=
  diskEval ⟨linftyToL2 F, (linftyToL2_mem_hardySubmodule_iff F).mpr hF⟩ w

omit [CompleteSpace H] in
/-- Definitional formula for `opDiskEval`. -/
theorem opDiskEval_def (F : Lp (H →L[ℂ] H) ∞ circleMeasure) (hF : F ∈ hardyInfty (H →L[ℂ] H))
    (w : ℂ) :
    opDiskEval F hF w =
      diskEval ⟨linftyToL2 F, (linftyToL2_mem_hardySubmodule_iff F).mpr hF⟩ w :=
  (rfl)

omit [CompleteSpace H] in
/-- `opDiskEval` at `w = 0` equals the zeroth Fourier coefficient of `F`. -/
@[simp]
theorem opDiskEval_zero_arg (F : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) :
    opDiskEval F hF 0 = fourierCoeff (F : UnitAddCircle → (H →L[ℂ] H)) 0 := by
  rw [opDiskEval_def, diskEval_zero_arg, fourierCoeff_linftyToL2]

/-- `opDiskEval` of `1` is the identity operator at every disk point. -/
@[simp]
theorem opDiskEval_one {w : ℂ} (hw : ‖w‖ < 1) :
    opDiskEval (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) one_mem_hardyInfty w =
      (1 : H →L[ℂ] H) := by
  rw [opDiskEval_def]
  have h0 : HasSum
      (fun n : ℕ ↦ w ^ n • fourierCoeff (linftyToL2 (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) :
        UnitAddCircle → (H →L[ℂ] H)) (n : ℤ))
      (1 : H →L[ℂ] H) := by
    convert hasSum_single (0 : ℕ) fun n hn ↦ ?_
    · simp only [Nat.cast_zero, pow_zero, one_smul, fourierCoeff_linftyToL2]
      rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_one (E := H →L[ℂ] H)
        (μ := circleMeasure))) 0]
      change _ = fourierCoeff (fun _ : UnitAddCircle ↦ (1 : H →L[ℂ] H)) 0
      rw [fourierCoeff_const, Pi.single_eq_same]
    · simp only [fourierCoeff_linftyToL2]
      rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_one (E := H →L[ℂ] H)
        (μ := circleMeasure))) (n : ℤ)]
      change w ^ n • fourierCoeff (fun _ : UnitAddCircle ↦ (1 : H →L[ℂ] H)) (n : ℤ) = 0
      rw [fourierCoeff_const, Pi.single_eq_of_ne (by omega), smul_zero]
  exact (hasSum_diskEval ⟨linftyToL2 1, _⟩ hw).unique h0

/-- `opDiskEval` of a constant symbol `Lp.const ∞ circleMeasure A` is `A` on `𝔻`. -/
@[simp]
theorem opDiskEval_const (A : H →L[ℂ] H) {w : ℂ} (hw : ‖w‖ < 1) :
    opDiskEval (Lp.const ∞ circleMeasure A) (const_mem_hardyInfty A) w = A := by
  rw [opDiskEval_def]
  have h0 : HasSum
      (fun n : ℕ ↦ w ^ n • fourierCoeff (linftyToL2 (Lp.const ∞ circleMeasure A) :
        UnitAddCircle → (H →L[ℂ] H)) (n : ℤ))
      A := by
    convert hasSum_single (0 : ℕ) fun n hn ↦ ?_
    · simp only [Nat.cast_zero, pow_zero, one_smul, fourierCoeff_linftyToL2]
      rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_const ∞ circleMeasure A)) 0]
      change _ = fourierCoeff (fun _ : UnitAddCircle ↦ A) 0
      rw [fourierCoeff_const, Pi.single_eq_same]
    · simp only [fourierCoeff_linftyToL2]
      rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_const ∞ circleMeasure A)) (n : ℤ)]
      change w ^ n • fourierCoeff (fun _ : UnitAddCircle ↦ A) (n : ℤ) = 0
      rw [fourierCoeff_const, Pi.single_eq_of_ne (by omega), smul_zero]
  exact (hasSum_diskEval ⟨linftyToL2 (Lp.const ∞ circleMeasure A), _⟩ hw).unique h0

/-- `opDiskEval` is additive on `𝔻`. -/
theorem opDiskEval_add {F G : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (hG : G ∈ hardyInfty (H →L[ℂ] H))
    {w : ℂ} (hw : ‖w‖ < 1) :
    opDiskEval (F + G) ((hardyInfty (H →L[ℂ] H)).add_mem hF hG) w =
      opDiskEval F hF w + opDiskEval G hG w := by
  rw [opDiskEval_def, opDiskEval_def, opDiskEval_def, ← diskEval_add _ _ hw]
  congr 1
  exact Subtype.ext (map_add linftyToL2 F G)

omit [CompleteSpace H] in
/-- `opDiskEval` is complex-linear on `𝔻`. -/
theorem opDiskEval_smul (c : ℂ) {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (w : ℂ) :
    opDiskEval (c • F) ((hardyInfty (H →L[ℂ] H)).smul_mem c hF) w =
      c • opDiskEval F hF w := by
  rw [opDiskEval_def, opDiskEval_def, ← diskEval_smul c _ w]
  congr 1
  exact Subtype.ext (map_smul linftyToL2 c F)

/-- Evaluation on `𝔻` of `opToeplitz F f` for an analytic symbol `F ∈ hardyInfty`:
`(opToeplitz F f)(w) = F(w) (f(w))`. -/
theorem diskEval_opToeplitz {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (f : HardySpace H) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (opToeplitz F f) w = opDiskEval F hF w (diskEval f w) := by
  have hmode : ∀ (m : ℕ) (x : H),
      diskEval (opToeplitz F ⟨fourierMode (m : ℤ) x, fourierMode_mem_hardySubmodule m x⟩) w =
        opDiskEval F hF w (diskEval ⟨fourierMode (m : ℤ) x,
          fourierMode_mem_hardySubmodule m x⟩ w) := by
    intro m x
    have hleft : HasSum
        (fun n : ℕ ↦ w ^ n • fourierCoeff (opToeplitz F ⟨fourierMode (m : ℤ) x,
          fourierMode_mem_hardySubmodule m x⟩ : Lp H 2 circleMeasure) (n : ℤ))
        (w ^ m • (opDiskEval F hF w x)) := by
      rw [← hasSum_nat_add_iff' m]
      have hpre : ∑ k ∈ Finset.range m, w ^ k • fourierCoeff
          (opToeplitz F ⟨fourierMode (m : ℤ) x, fourierMode_mem_hardySubmodule m x⟩ :
            Lp H 2 circleMeasure) (k : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt : k < m := Finset.mem_range.mp hk
        have hcoe : ((⟨fourierMode (m : ℤ) x, fourierMode_mem_hardySubmodule m x⟩ :
            HardySpace H) : Lp H 2 circleMeasure) = fourierMode (m : ℤ) x := rfl
        rw [coe_opToeplitz_of_mem_hardyInfty hF, hcoe,
          fourierCoeff_opMulL2_fourierMode, (mem_hardyInfty_iff _).mp hF ((k : ℤ) - m) (by omega),
          zero_apply, smul_zero]
      rw [hpre, sub_zero]
      have hFsum := hasSum_diskEval ⟨linftyToL2 F, (linftyToL2_mem_hardySubmodule_iff F).mpr hF⟩ hw
      have hFsum_eval := hFsum.map ((ContinuousLinearMap.apply ℂ H x).comp
        (w ^ m • ContinuousLinearMap.id ℂ (H →L[ℂ] H))) (by fun_prop)
      have hfun : (fun k : ℕ ↦ w ^ (k + m) • fourierCoeff
          (opToeplitz F ⟨fourierMode (m : ℤ) x, fourierMode_mem_hardySubmodule m x⟩ :
            Lp H 2 circleMeasure) ((k + m : ℕ) : ℤ)) =
          ⇑((ContinuousLinearMap.apply ℂ H x).comp
            (w ^ m • ContinuousLinearMap.id ℂ (H →L[ℂ] H))) ∘
            fun n : ℕ ↦ w ^ n • fourierCoeff (linftyToL2 F : UnitAddCircle → (H →L[ℂ] H))
              (n : ℤ) := by
        funext k
        have hcoe : ((⟨fourierMode (m : ℤ) x, fourierMode_mem_hardySubmodule m x⟩ :
            HardySpace H) : Lp H 2 circleMeasure) = fourierMode (m : ℤ) x := rfl
        rw [coe_opToeplitz_of_mem_hardyInfty hF, hcoe, fourierCoeff_opMulL2_fourierMode]
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.apply_apply, Nat.cast_add, add_sub_cancel_right,
          fourierCoeff_linftyToL2, map_smul, smul_smul, pow_add, mul_comm (w ^ k) (w ^ m)]
      have hval : w ^ m • opDiskEval F hF w x =
          ((ContinuousLinearMap.apply ℂ H x).comp (w ^ m • ContinuousLinearMap.id ℂ (H →L[ℂ] H)))
            (diskEval ⟨linftyToL2 F, (linftyToL2_mem_hardySubmodule_iff F).mpr hF⟩ w) := by
        simp only [opDiskEval_def, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.apply_apply]
      rw [hfun, hval]
      exact hFsum_eval
    have hm_eval : diskEval ⟨fourierMode (m : ℤ) x, fourierMode_mem_hardySubmodule m x⟩ w =
        w ^ m • x := by
      refine (hasSum_diskEval _ hw).unique ?_
      convert hasSum_single m fun k hk ↦ ?_
      · simp [fourierCoeff_fourierMode]
      · simp [fourierCoeff_fourierMode, hk]
    rw [hm_eval, map_smul]
    exact (hasSum_diskEval _ hw).unique hleft
  let evalW : HardySpace H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ diskEval g w
        map_add' := fun g₁ g₂ ↦ diskEval_add g₁ g₂ hw
        map_smul' := fun c g ↦ diskEval_smul c g w }
      (1 / √(1 - ‖w‖ ^ 2)) fun g ↦ by
        rw [one_div_mul_eq_div]
        exact norm_diskEval_le g hw
  have hf_sum : HasSum
      (fun n : ℕ ↦ (⟨fourierMode (n : ℤ) (fourierCoeff (f : UnitAddCircle → H) n),
        fourierMode_mem_hardySubmodule n _⟩ : HardySpace H)) f := by
    have h0 := hasSum_fourierMode_fourierCoeff (f : Lp H 2 circleMeasure)
    have hnat : HasSum
        (fun n : ℕ ↦ fourierMode (n : ℤ) (fourierCoeff (f : UnitAddCircle → H) n))
        (f : Lp H 2 circleMeasure) :=
      (hasSum_int_iff_nat' fun n hn ↦ by
        rw [(mem_hardySubmodule_iff _).mp f.2 n hn, fourierMode_def, map_zero, map_zero]).mp h0
    exact (Topology.IsInducing.hasSum_iff (g := (hardySubmodule H).subtype)
      Topology.IsInducing.subtypeVal
      (fun n : ℕ ↦ (⟨fourierMode (n : ℤ) (fourierCoeff (f : UnitAddCircle → H) n),
        fourierMode_mem_hardySubmodule n _⟩ : HardySpace H)) f).mp hnat
  have hL : HasSum (fun n : ℕ ↦ evalW (opToeplitz F
      ⟨fourierMode (n : ℤ) (fourierCoeff (f : UnitAddCircle → H) n),
        fourierMode_mem_hardySubmodule n _⟩))
      (diskEval (opToeplitz F f) w) :=
    hf_sum.map (evalW.comp (opToeplitz F)) (evalW.comp (opToeplitz F)).continuous
  have hR : HasSum (fun n : ℕ ↦ opDiskEval F hF w (evalW
      ⟨fourierMode (n : ℤ) (fourierCoeff (f : UnitAddCircle → H) n),
        fourierMode_mem_hardySubmodule n _⟩))
      (opDiskEval F hF w (diskEval f w)) :=
    hf_sum.map ((opDiskEval F hF w).comp evalW) ((opDiskEval F hF w).comp evalW).continuous
  have hterm : (fun n : ℕ ↦ evalW (opToeplitz F
      ⟨fourierMode (n : ℤ) (fourierCoeff (f : UnitAddCircle → H) n),
        fourierMode_mem_hardySubmodule n _⟩)) =
      fun n : ℕ ↦ opDiskEval F hF w (evalW
        ⟨fourierMode (n : ℤ) (fourierCoeff (f : UnitAddCircle → H) n),
          fourierMode_mem_hardySubmodule n _⟩) :=
    funext fun n ↦ hmode n (fourierCoeff (f : UnitAddCircle → H) n)
  rw [hterm] at hL
  exact hL.unique hR

/-- Adjoint of an analytic block Toeplitz operator on vector Szegő kernels:
`(opToeplitz F)† (szegoKernel w y) = szegoKernel w ((opDiskEval F hF w)† y)`. -/
theorem opToeplitz_adjoint_szegoKernel {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (w : Metric.ball (0 : ℂ) 1) (y : H) :
    ((opToeplitz F)†) (szegoKernel w y) = szegoKernel w (((opDiskEval F hF (w : ℂ))†) y) := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.2
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left, inner_szegoKernel, diskEval_opToeplitz hF f hw,
    ← ContinuousLinearMap.adjoint_inner_left, ← inner_szegoKernel]

/-- Operator maximum principle on `𝔻`: `‖F(w)‖ ≤ ‖F‖` for every `F ∈ hardyInfty` and `w ∈ 𝔻`. -/
theorem norm_opDiskEval_le {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖opDiskEval F hF w‖ ≤ ‖F‖ := by
  set wb : Metric.ball (0 : ℂ) 1 := ⟨w, by simpa only [Metric.mem_ball, dist_zero_right] using hw⟩
  have hpos : 0 < √(1 - ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg w])
  have hadj : ‖(opDiskEval F hF w)†‖ ≤ ‖F‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun y ↦ ?_
    have hnorm : ‖szegoKernel wb (((opDiskEval F hF w)†) y)‖ ≤ ‖F‖ * ‖szegoKernel wb y‖ := by
      rw [← opToeplitz_adjoint_szegoKernel hF wb y]
      have h1 : ‖((opToeplitz F)†) (szegoKernel wb y)‖ ≤ ‖(opToeplitz F)†‖ * ‖szegoKernel wb y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖(opToeplitz F)†‖ ≤ ‖F‖ := by
        rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (opToeplitz F)]
        exact norm_opToeplitz_le F
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    rw [norm_szegoKernel, norm_szegoKernel, div_eq_mul_inv, div_eq_mul_inv] at hnorm
    have hinv_pos : 0 < (√(1 - ‖w‖ ^ 2))⁻¹ := inv_pos.mpr hpos
    have hnorm' : ‖((opDiskEval F hF w)†) y‖ * (√(1 - ‖w‖ ^ 2))⁻¹ ≤
        (‖F‖ * ‖y‖) * (√(1 - ‖w‖ ^ 2))⁻¹ := by
      simpa only [mul_assoc] using hnorm
    exact le_of_mul_le_mul_right hnorm' hinv_pos
  rwa [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (opDiskEval F hF w)]

/-- `opDiskEval` is multiplicative on `𝔻`: `(F * G)(w) = F(w) ∘L G(w)`. -/
theorem opDiskEval_mul {F G : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (hG : G ∈ hardyInfty (H →L[ℂ] H))
    {w : ℂ} (hw : ‖w‖ < 1) :
    opDiskEval (F * G) (mem_hardyInfty_mul hF hG) w =
      opDiskEval F hF w ∘L opDiskEval G hG w := by
  ext x
  let f₀ : HardySpace H := szegoKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ x
  have hf₀ : diskEval f₀ w = x := by
    rw [diskEval_szegoKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ x hw]
    simp
  calc opDiskEval (F * G) (mem_hardyInfty_mul hF hG) w x
      = opDiskEval (F * G) (mem_hardyInfty_mul hF hG) w (diskEval f₀ w) := by rw [hf₀]
    _ = diskEval (opToeplitz (F * G) f₀) w := (diskEval_opToeplitz _ f₀ hw).symm
    _ = diskEval (opToeplitz F (opToeplitz G f₀)) w := by
        rw [opToeplitz_mul_of_mem_hardyInfty hF hG, ContinuousLinearMap.comp_apply]
    _ = opDiskEval F hF w (diskEval (opToeplitz G f₀) w) := diskEval_opToeplitz hF _ hw
    _ = opDiskEval F hF w (opDiskEval G hG w (diskEval f₀ w)) := by
        rw [diskEval_opToeplitz hG f₀ hw]
    _ = (opDiskEval F hF w ∘L opDiskEval G hG w) x := by rw [hf₀, ContinuousLinearMap.comp_apply]

/-- For `‖X‖ < 1` with `X ∈ hardyInfty (H →L[ℂ] H)`, the Neumann inverse `(1 - X)⁻¹` belongs to
`hardyInfty (H →L[ℂ] H)`. -/
theorem mem_hardyInfty_inv_one_sub {X : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hX_mem : X ∈ hardyInfty (H →L[ℂ] H)) (hX_norm : ‖X‖ < 1) :
    ((Units.oneSub X hX_norm)⁻¹.1 : Lp (H →L[ℂ] H) ∞ circleMeasure) ∈
      hardyInfty (H →L[ℂ] H) := by
  have hsum : HasSum (fun n : ℕ ↦ X ^ n)
      ((Units.oneSub X hX_norm)⁻¹.1 : Lp (H →L[ℂ] H) ∞ circleMeasure) := by
    have hs := hasSum_geom_series_inverse X hX_norm
    rwa [← Units.val_oneSub X hX_norm, Ring.inverse_unit] at hs
  refine isClosed_hardyInfty.mem_of_tendsto hsum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  exact Submodule.sum_mem _ fun n _ ↦ pow_mem_hardyInfty hX_mem n

/-- On `𝔻`, the disk evaluation of `(1 - X)⁻¹` is a two-sided inverse of `1 - X(w)`. -/
theorem opDiskEval_inv_one_sub {X : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hX_mem : X ∈ hardyInfty (H →L[ℂ] H)) (hX_norm : ‖X‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - opDiskEval X hX_mem w) ∘L
        opDiskEval ((Units.oneSub X hX_norm)⁻¹.1 : Lp (H →L[ℂ] H) ∞ circleMeasure)
          (mem_hardyInfty_inv_one_sub hX_mem hX_norm) w = 1 ∧
      opDiskEval ((Units.oneSub X hX_norm)⁻¹.1 : Lp (H →L[ℂ] H) ∞ circleMeasure)
          (mem_hardyInfty_inv_one_sub hX_mem hX_norm) w ∘L
        (1 - opDiskEval X hX_mem w) = 1 := by
  set U : (Lp (H →L[ℂ] H) ∞ circleMeasure)ˣ := Units.oneSub X hX_norm
  have hU_mem : (U : Lp (H →L[ℂ] H) ∞ circleMeasure) ∈ hardyInfty (H →L[ℂ] H) :=
    (hardyInfty (H →L[ℂ] H)).sub_mem one_mem_hardyInfty hX_mem
  have hU_eval : opDiskEval (U : Lp (H →L[ℂ] H) ∞ circleMeasure) hU_mem w =
      1 - opDiskEval X hX_mem w := by
    rw [opDiskEval_def, opDiskEval_def]
    have hdiff : (⟨linftyToL2 (U : Lp (H →L[ℂ] H) ∞ circleMeasure),
        (linftyToL2_mem_hardySubmodule_iff _).mpr hU_mem⟩ : HardySpace (H →L[ℂ] H)) =
        ⟨linftyToL2 1, (linftyToL2_mem_hardySubmodule_iff _).mpr one_mem_hardyInfty⟩ -
        ⟨linftyToL2 X, (linftyToL2_mem_hardySubmodule_iff _).mpr hX_mem⟩ :=
      Subtype.ext (map_sub linftyToL2 1 X)
    rw [hdiff, diskEval_sub _ _ hw, ← opDiskEval_def 1 one_mem_hardyInfty w, opDiskEval_one hw]
  have hmul1 := opDiskEval_mul hU_mem (mem_hardyInfty_inv_one_sub hX_mem hX_norm) hw
  have hmul2 := opDiskEval_mul (mem_hardyInfty_inv_one_sub hX_mem hX_norm) hU_mem hw
  have h1 : (U : Lp (H →L[ℂ] H) ∞ circleMeasure) *
      (U⁻¹.1 : Lp (H →L[ℂ] H) ∞ circleMeasure) = 1 := U.mul_inv
  have h2 : (U⁻¹.1 : Lp (H →L[ℂ] H) ∞ circleMeasure) *
      (U : Lp (H →L[ℂ] H) ∞ circleMeasure) = 1 := U.inv_mul
  refine ⟨?_, ?_⟩
  · rw [← hU_eval, ← hmul1]
    have heq : opDiskEval ((U : Lp (H →L[ℂ] H) ∞ circleMeasure) *
          (U⁻¹.1 : Lp (H →L[ℂ] H) ∞ circleMeasure))
          (mem_hardyInfty_mul hU_mem (mem_hardyInfty_inv_one_sub hX_mem hX_norm)) w =
        opDiskEval (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) one_mem_hardyInfty w := by
      rw [opDiskEval_def, opDiskEval_def]
      congr 1
      exact Subtype.ext (congrArg linftyToL2 h1)
    exact heq.trans (opDiskEval_one hw)
  · rw [← hU_eval, ← hmul2]
    have heq : opDiskEval ((U⁻¹.1 : Lp (H →L[ℂ] H) ∞ circleMeasure) *
          (U : Lp (H →L[ℂ] H) ∞ circleMeasure))
          (mem_hardyInfty_mul (mem_hardyInfty_inv_one_sub hX_mem hX_norm) hU_mem) w =
        opDiskEval (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) one_mem_hardyInfty w := by
      rw [opDiskEval_def, opDiskEval_def]
      congr 1
      exact Subtype.ext (congrArg linftyToL2 h2)
    exact heq.trans (opDiskEval_one hw)

/-- If `Ψ ∈ hardySubmodule (H →L[ℂ] H)` and `f ∈ hardyInfty H`, then `opMulUnbounded Ψ f`
belongs to `hardySubmodule H`. -/
theorem opMulUnbounded_mem_hardySubmodule {Ψ : Lp (H →L[ℂ] H) 2 circleMeasure}
    (hΨ : Ψ ∈ hardySubmodule (H →L[ℂ] H)) {f : Lp H ∞ circleMeasure}
    (hf : f ∈ hardyInfty H) : opMulUnbounded Ψ f ∈ hardySubmodule H := by
  rw [mem_hardySubmodule_iff]
  intro n hn
  set x : H := fourierCoeff (opMulUnbounded Ψ f : UnitAddCircle → H) n
  have horth : opMulUnbounded (star Ψ) (fourierModeInfty n x) ∈ (hardySubmodule H)ᗮ := by
    rw [mem_hardySubmodule_orthogonal_iff]
    intro m
    rw [fourierCoeff_opMulUnbounded_fourierModeInfty, fourierCoeff_star_op]
    have hneg : -((m : ℤ) - n) < 0 := by omega
    rw [(mem_hardySubmodule_iff _).mp hΨ (-((m : ℤ) - n)) hneg, map_zero, zero_apply]
  have hinner0 : ⟪linftyToL2 f, opMulUnbounded (star Ψ) (fourierModeInfty n x)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth (linftyToL2 f)
      ((linftyToL2_mem_hardySubmodule_iff f).mpr hf)
  have hnorm0 : ⟪x, x⟫_ℂ = 0 := by
    calc ⟪x, x⟫_ℂ = ⟪fourierMode n x, opMulUnbounded Ψ f⟫_ℂ := (inner_fourierMode n x _).symm
      _ = ⟪linftyToL2 (fourierModeInfty n x), opMulUnbounded Ψ f⟫_ℂ := by
          rw [linftyToL2_fourierModeInfty]
      _ = starRingEnd ℂ ⟪opMulUnbounded Ψ f, linftyToL2 (fourierModeInfty n x)⟫_ℂ :=
          (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪linftyToL2 f, opMulUnbounded (star Ψ) (fourierModeInfty n x)⟫_ℂ := by
          rw [opMulUnbounded_inner_left]
      _ = 0 := by rw [hinner0, map_zero]
  exact inner_self_eq_zero.mp hnorm0

/-- Cauchy convolution formula for the Fourier coefficients of `opMulUnbounded Ψ f` with
`Ψ ∈ hardySubmodule (H →L[ℂ] H)` and `f ∈ hardyInfty H`. -/
theorem fourierCoeff_opMulUnbounded_hardy {Ψ : Lp (H →L[ℂ] H) 2 circleMeasure}
    (hΨ : Ψ ∈ hardySubmodule (H →L[ℂ] H)) {f : Lp H ∞ circleMeasure}
    (hf : f ∈ hardyInfty H) (n : ℕ) :
    fourierCoeff (opMulUnbounded Ψ f : UnitAddCircle → H) (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) (k : ℤ)
          (fourierCoeff (f : UnitAddCircle → H) ((n - k : ℕ) : ℤ)) := by
  apply ext_inner_right ℂ
  intro y
  have hinner : ⟪opMulUnbounded Ψ f, linftyToL2 (fourierModeInfty (n : ℤ) y)⟫_ℂ =
      ⟪linftyToL2 f, opMulUnbounded (star Ψ) (fourierModeInfty (n : ℤ) y)⟫_ℂ :=
    opMulUnbounded_inner_left Ψ f (fourierModeInfty (n : ℤ) y)
  have hpair : ⟪linftyToL2 f, opMulUnbounded (star Ψ) (fourierModeInfty (n : ℤ) y)⟫_ℂ =
      ∑ k ∈ Finset.range (n + 1),
        ⟪fourierCoeff (f : UnitAddCircle → H) (k : ℤ),
          ((fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) ((n - k : ℕ) : ℤ))†) y⟫_ℂ := by
    rw [parseval_inner]
    have hhas : HasSum (fun k : ℤ ↦
        ⟪fourierCoeff (linftyToL2 f : UnitAddCircle → H) k,
          fourierCoeff (opMulUnbounded (star Ψ) (fourierModeInfty (n : ℤ) y) :
            UnitAddCircle → H) k⟫_ℂ)
        (∑ k ∈ Finset.range (n + 1),
          ⟪fourierCoeff (f : UnitAddCircle → H) (k : ℤ),
            ((fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) ((n - k : ℕ) : ℤ))†) y⟫_ℂ) := by
      have hfin : ∑ k ∈ Finset.range (n + 1),
          ⟪fourierCoeff (f : UnitAddCircle → H) (k : ℤ),
            ((fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) ((n - k : ℕ) : ℤ))†) y⟫_ℂ =
          ∑ k ∈ Finset.image ((↑) : ℕ → ℤ) (Finset.range (n + 1)),
            ⟪fourierCoeff (linftyToL2 f : UnitAddCircle → H) k,
              fourierCoeff (opMulUnbounded (star Ψ) (fourierModeInfty (n : ℤ) y) :
                UnitAddCircle → H) k⟫_ℂ := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective hab)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [fourierCoeff_linftyToL2, fourierCoeff_opMulUnbounded_fourierModeInfty,
          fourierCoeff_star_op, show -((k : ℤ) - (n : ℤ)) = ((n - k : ℕ) : ℤ) by omega]
      rw [hfin]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      by_cases hk0 : k < 0
      · rw [fourierCoeff_linftyToL2, (mem_hardyInfty_iff _).mp hf k hk0, inner_zero_left]
      · have hkn : (n : ℤ) < k := by
          by_contra hle
          apply hk
          rw [Finset.mem_image]
          exact ⟨k.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg (not_lt.mp hk0)⟩
        rw [fourierCoeff_opMulUnbounded_fourierModeInfty, fourierCoeff_star_op]
        have hneg : -(k - (n : ℤ)) < 0 := by omega
        rw [(mem_hardySubmodule_iff _).mp hΨ (-(k - (n : ℤ))) hneg, map_zero,
          zero_apply, inner_zero_right]
    exact hhas.tsum_eq
  calc ⟪fourierCoeff (opMulUnbounded Ψ f : UnitAddCircle → H) (n : ℤ), y⟫_ℂ
      = ⟪opMulUnbounded Ψ f, fourierMode (n : ℤ) y⟫_ℂ := (inner_fourierMode_right _ (n : ℤ) y).symm
    _ = ⟪opMulUnbounded Ψ f, linftyToL2 (fourierModeInfty (n : ℤ) y)⟫_ℂ := by
        rw [linftyToL2_fourierModeInfty]
    _ = ∑ k ∈ Finset.range (n + 1),
          ⟪fourierCoeff (f : UnitAddCircle → H) (k : ℤ),
            ((fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) ((n - k : ℕ) : ℤ))†) y⟫_ℂ :=
        hinner.trans hpair
    _ = ∑ k ∈ Finset.range (n + 1),
          ⟪fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) ((n - k : ℕ) : ℤ)
            (fourierCoeff (f : UnitAddCircle → H) (k : ℤ)), y⟫_ℂ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right]
    _ = ∑ j ∈ Finset.range (n + 1),
          ⟪fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) (j : ℤ)
            (fourierCoeff (f : UnitAddCircle → H) ((n - j : ℕ) : ℤ)), y⟫_ℂ := by
        refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (Finset.sum_range_reflect (fun j ↦
          ⟪fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) (j : ℤ)
            (fourierCoeff (f : UnitAddCircle → H) ((n - j : ℕ) : ℤ)), y⟫_ℂ) (n + 1))
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        simp only [Nat.add_sub_cancel]
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp hklt)]
    _ = ⟪∑ j ∈ Finset.range (n + 1),
          fourierCoeff (Ψ : UnitAddCircle → (H →L[ℂ] H)) (j : ℤ)
            (fourierCoeff (f : UnitAddCircle → H) ((n - j : ℕ) : ℤ)), y⟫_ℂ :=
        (sum_inner _ _ _).symm

/-- Disk evaluation of `opMulUnbounded Ψ f` for `Ψ ∈ H²(L(H))` and `f ∈ H∞(H)` equals
`Ψ(w)(f(w))` on `𝔻`. -/
theorem diskEval_opMulUnbounded (Ψ : HardySpace (H →L[ℂ] H))
    {f : Lp H ∞ circleMeasure} (hf : f ∈ hardyInfty H) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval ⟨opMulUnbounded (Ψ : Lp (H →L[ℂ] H) 2 circleMeasure) f,
        opMulUnbounded_mem_hardySubmodule Ψ.2 hf⟩ w =
      diskEval Ψ w (diskEval ⟨linftyToL2 f, (linftyToL2_mem_hardySubmodule_iff f).mpr hf⟩ w) := by
  let fH : HardySpace H := ⟨linftyToL2 f, (linftyToL2_mem_hardySubmodule_iff f).mpr hf⟩
  let g : ℕ → H →L[ℂ] H :=
    fun k ↦ w ^ k • fourierCoeff (Ψ : Lp (H →L[ℂ] H) 2 circleMeasure) (k : ℤ)
  let v : ℕ → H := fun m ↦ w ^ m • fourierCoeff (fH : Lp H 2 circleMeasure) (m : ℤ)
  let φ : ℕ × ℕ → H := fun p ↦ g p.1 (v p.2)
  have hg_sum : HasSum g (diskEval Ψ w) := hasSum_diskEval Ψ hw
  have hv_sum : HasSum v (diskEval fH w) := hasSum_diskEval fH hw
  have hnorm_g : Summable fun k : ℕ ↦ ‖g k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_right ‖Ψ‖)
    dsimp only [g]
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le Ψ k) (by positivity)
  have hnorm_v : Summable fun m : ℕ ↦ ‖v m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_right ‖fH‖)
    dsimp only [v]
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le fH m) (by positivity)
  have hφ_sum : Summable φ := by
    refine Summable.of_norm_bounded (hnorm_g.mul_of_nonneg hnorm_v (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)) fun p ↦ ?_
    exact ContinuousLinearMap.le_opNorm (g p.1) (v p.2)
  have hprod : ∑' p : ℕ × ℕ, φ p = diskEval Ψ w (diskEval fH w) := by
    have hfib : HasSum (fun k : ℕ ↦ g k (diskEval fH w)) (∑' p : ℕ × ℕ, φ p) :=
      hφ_sum.hasSum.prod_fiberwise fun k ↦ hv_sum.map (g k) (g k).continuous
    have happ : HasSum (fun k : ℕ ↦ g k (diskEval fH w)) (diskEval Ψ w (diskEval fH w)) :=
      hg_sum.map (ContinuousLinearMap.apply ℂ H (diskEval fH w))
        (ContinuousLinearMap.apply ℂ H (diskEval fH w)).continuous
    exact (happ.unique hfib).symm
  have hanti : ∑' p : ℕ × ℕ, φ p =
      ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, φ kl := by
    have hsigma := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hφ_sum.hasSum
    exact (hsigma.sigma fun n ↦
      Finset.hasSum (Finset.antidiagonal n) fun kl ↦ φ kl).tsum_eq.symm
  rw [← hprod, hanti]
  rw [diskEval_def]
  refine tsum_congr fun n ↦ ?_
  have hcoe : ((⟨opMulUnbounded (Ψ : Lp (H →L[ℂ] H) 2 circleMeasure) f,
      opMulUnbounded_mem_hardySubmodule Ψ.2 hf⟩ : HardySpace H) : Lp H 2 circleMeasure) =
      opMulUnbounded (Ψ : Lp (H →L[ℂ] H) 2 circleMeasure) f := rfl
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ g k (v m)), hcoe,
    fourierCoeff_opMulUnbounded_hardy Ψ.2 hf n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [g, v, fH]
  rw [smul_apply, map_smul, smul_smul, ← pow_add,
    Nat.add_sub_of_le hkn, fourierCoeff_linftyToL2]

end HilbertSpace

section FiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private noncomputable def opColEquiv :
    (H →L[ℂ] H) ≃L[ℂ] WithLp 2 (Fin (Module.finrank ℂ H) → H) :=
  let b := stdOrthonormalBasis ℂ H
  let d : ℝ := Fintype.card (Fin (Module.finrank ℂ H))
  let toL : (H →L[ℂ] H) →L[ℂ] WithLp 2 (Fin (Module.finrank ℂ H) → H) :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ WithLp.toLp 2 (fun i ↦ A (b i))
        map_add' := fun A B ↦ by ext i; simp
        map_smul' := fun c A ↦ by ext i; simp }
      d fun A ↦ by
        have hsum : ‖WithLp.toLp 2 (fun i ↦ A (b i))‖ ^ 2 =
            ∑ i : Fin (Module.finrank ℂ H), ‖A (b i)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
        have hle : ∑ i : Fin (Module.finrank ℂ H), ‖A (b i)‖ ^ 2 ≤ d * ‖A‖ ^ 2 := by
          calc ∑ i : Fin (Module.finrank ℂ H), ‖A (b i)‖ ^ 2
              ≤ ∑ _i : Fin (Module.finrank ℂ H), ‖A‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h1 : ‖A (b i)‖ ≤ ‖A‖ := by
                  simpa [b.orthonormal.norm_eq_one i] using ContinuousLinearMap.le_opNorm A (b i)
                exact sq_le_sq' (by linarith [norm_nonneg (A (b i)), norm_nonneg A]) h1
            _ = d * ‖A‖ ^ 2 := by simp [d]
        have hd1 : d ≤ d ^ 2 := by
          rcases Nat.eq_zero_or_pos (Fintype.card (Fin (Module.finrank ℂ H))) with hc | hc
          · simp [d, hc]
          · have h1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hc
            nlinarith
        have hsq : ‖WithLp.toLp 2 (fun i ↦ A (b i))‖ ^ 2 ≤ (d * ‖A‖) ^ 2 := by
          calc ‖WithLp.toLp 2 (fun i ↦ A (b i))‖ ^ 2 ≤ d * ‖A‖ ^ 2 := hsum ▸ hle
            _ ≤ d ^ 2 * ‖A‖ ^ 2 := mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
            _ = (d * ‖A‖) ^ 2 := by ring
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp hsq
  let invL : WithLp 2 (Fin (Module.finrank ℂ H) → H) →L[ℂ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∑ i, (innerSL ℂ (b i)).smulRight (v.ofLp i)
        map_add' := fun u v ↦ by
          ext x
          simp only [WithLp.ofLp_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_add,
            add_apply, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext x
          simp only [WithLp.ofLp_smul, Pi.smul_apply, FunLike.coe_sum,
            Finset.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
            smul_comm _ c _, smul_apply, Finset.smul_sum, RingHom.id_apply] }
      d fun v ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg v))
        fun x ↦ by
          calc ‖(∑ i, (innerSL ℂ (b i)).smulRight (v.ofLp i)) x‖
              = ‖∑ i, ((innerSL ℂ (b i)).smulRight (v.ofLp i)) x‖ := by
                  simp only [FunLike.coe_sum, Finset.sum_apply]
            _ ≤ ∑ i, ‖((innerSL ℂ (b i)).smulRight (v.ofLp i)) x‖ := norm_sum_le Finset.univ _
            _ ≤ ∑ _i : Fin (Module.finrank ℂ H), ‖v‖ * ‖x‖ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul]
                have h1 : ‖⟪b i, x⟫_ℂ‖ ≤ ‖x‖ := by
                  simpa [b.orthonormal.norm_eq_one i] using norm_inner_le_norm (b i) x
                have h2 : ‖v.ofLp i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
                rw [mul_comm]
                exact mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _)
            _ = d * ‖v‖ * ‖x‖ := by simp [d, mul_assoc]
  { toFun := toL
    map_add' := toL.map_add'
    map_smul' := toL.map_smul'
    invFun := invL
    continuous_toFun := toL.continuous
    continuous_invFun := invL.continuous
    left_inv := fun A ↦ by
      ext x
      simp only [toL, invL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      have hrepr : ∑ i, ⟪b i, x⟫_ℂ • b i = x := by
        simpa [OrthonormalBasis.repr_apply_apply] using b.sum_repr' x
      conv_rhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (map_smul A _ _).symm
    right_inv := fun v ↦ by
      ext j
      simp only [toL, invL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, b.inner_eq_ite, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] }

/-- Ambient orthogonal Riesz projection onto $H^2(\mathbb{T}; \mathcal{L}(H))$ inside
$L^2(\mathbb{T}; \mathcal{L}(H))$ for finite-dimensional $H$. -/
def opHardyAmbientProj :
    Lp (H →L[ℂ] H) 2 circleMeasure →L[ℂ] Lp (H →L[ℂ] H) 2 circleMeasure :=
  (opColEquiv (H := H)).symm.toContinuousLinearMap.compLpL 2 circleMeasure ∘L
    hardyAmbientProj ∘L
    (opColEquiv (H := H)).toContinuousLinearMap.compLpL 2 circleMeasure

omit [FiniteDimensional ℂ H] in
private lemma fourierCoeff_compLpL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (f : Lp E 2 circleMeasure) (n : ℤ) :
    fourierCoeff (L.compLpL 2 circleMeasure f : UnitAddCircle → F) n =
      L (fourierCoeff (f : UnitAddCircle → E) n) := by
  rw [congrFun (fourierCoeff_congr_ae (L.coeFn_compLpL f)) n,
    fourierCoeff, fourierCoeff]
  have hint : Integrable (fun t : UnitAddCircle ↦ fourier (-n) t • f t) circleMeasure :=
    ((Lp.memLp f).integrable (by norm_num)).fourier_smul (-n)
  rw [← L.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  exact (L.map_smul _ _).symm

/-- `opHardyAmbientProj` retains nonnegative Fourier coefficients and kills negative ones. -/
@[simp]
theorem fourierCoeff_opHardyAmbientProj (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) (n : ℤ) :
    fourierCoeff (opHardyAmbientProj Φ : UnitAddCircle → (H →L[ℂ] H)) n =
      if 0 ≤ n then fourierCoeff (Φ : UnitAddCircle → (H →L[ℂ] H)) n else 0 := by
  rw [opHardyAmbientProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fourierCoeff_compLpL, fourierCoeff_hardyAmbientProj, fourierCoeff_compLpL]
  split_ifs with hn
  · simp
  · simp

/-- `opHardyAmbientProj Φ` always belongs to `hardySubmodule (H →L[ℂ] H)`. -/
theorem opHardyAmbientProj_mem_hardySubmodule (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    opHardyAmbientProj Φ ∈ hardySubmodule (H →L[ℂ] H) := by
  rw [mem_hardySubmodule_iff]
  intro n hn
  rw [fourierCoeff_opHardyAmbientProj, ite_eq_right (by omega)]

/-- `opHardyAmbientProj` fixes elements of `hardySubmodule (H →L[ℂ] H)`. -/
@[simp]
theorem opHardyAmbientProj_coe (Ψ : HardySpace (H →L[ℂ] H)) :
    opHardyAmbientProj (Ψ : Lp (H →L[ℂ] H) 2 circleMeasure) = Ψ := by
  apply Lp.ext
  refine (integrable_lpOp (opHardyAmbientProj
      (Ψ : Lp (H →L[ℂ] H) 2 circleMeasure))).ae_eq_of_forall_fourierCoeff_eq
    (integrable_lpOp (Ψ : Lp (H →L[ℂ] H) 2 circleMeasure)) fun n ↦ ?_
  rw [fourierCoeff_opHardyAmbientProj]
  split_ifs with hn
  · rfl
  · exact ((mem_hardySubmodule_iff _).mp Ψ.2 n (by omega)).symm

/-- Bounded Riesz projection $L^2(\mathbb{T}; \mathcal{L}(H)) \to H^2(\mathbb{T}; \mathcal{L}(H))$
for finite-dimensional $H$. -/
def opHardyProj : Lp (H →L[ℂ] H) 2 circleMeasure →L[ℂ] HardySpace (H →L[ℂ] H) :=
  (opHardyAmbientProj (H := H)).codRestrict (hardySubmodule (H →L[ℂ] H))
    opHardyAmbientProj_mem_hardySubmodule

/-- Ambient $L^2$ coercion of `opHardyProj Φ`. -/
@[simp]
theorem coe_opHardyProj (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    (opHardyProj Φ : Lp (H →L[ℂ] H) 2 circleMeasure) = opHardyAmbientProj Φ :=
  (rfl)

/-- Every `Φ ∈ L²(T; L(H))` decomposes as `Φ = Ψ + star Ξ` with `Ψ, Ξ ∈ H²(T; L(H))`. -/
theorem exists_hardy_add_star_hardy (Φ : Lp (H →L[ℂ] H) 2 circleMeasure) :
    ∃ (Ψ Ξ : Lp (H →L[ℂ] H) 2 circleMeasure),
      Ψ ∈ hardySubmodule (H →L[ℂ] H) ∧
      Ξ ∈ hardySubmodule (H →L[ℂ] H) ∧
      Φ = Ψ + star Ξ := by
  refine ⟨opHardyAmbientProj Φ, star (Φ - opHardyAmbientProj Φ),
    opHardyAmbientProj_mem_hardySubmodule Φ, ?_, ?_⟩
  · rw [mem_hardySubmodule_iff]
    intro n hn
    rw [fourierCoeff_star_op]
    have heq : fourierCoeff ((Φ - opHardyAmbientProj Φ :
          Lp (H →L[ℂ] H) 2 circleMeasure) : UnitAddCircle → (H →L[ℂ] H)) (-n) =
        fourierCoeff (Φ : UnitAddCircle → (H →L[ℂ] H)) (-n) -
          fourierCoeff (opHardyAmbientProj Φ : UnitAddCircle → (H →L[ℂ] H)) (-n) := by
      rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_sub Φ (opHardyAmbientProj Φ))) (-n),
        fourierCoeff, fourierCoeff, fourierCoeff, ← integral_sub
          ((integrable_lpOp Φ).fourier_smul (-(-n)))
          ((integrable_lpOp (opHardyAmbientProj Φ)).fourier_smul (-(-n)))]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp [smul_sub]
    have hadd := fourierCoeff_opHardyAmbientProj Φ (-n)
    rw [ite_eq_left (by omega : 0 ≤ -n)] at hadd
    rw [heq, hadd, sub_self, map_zero]
  · rw [star_star, add_sub_cancel]

private noncomputable def rankOneCLM (u : H) : H →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (innerSL ℂ u).smulRight v
      map_add' := fun v₁ v₂ ↦ by ext x; simp [smul_add]
      map_smul' := fun c v ↦ by
        ext x
        simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_apply,
          RingHom.id_apply]
        exact smul_comm _ c _ }
    ‖u‖ fun v ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun x ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul]
        exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) u x)
          (norm_nonneg v)).trans_eq (by ring)

omit [FiniteDimensional ℂ H] in
@[simp]
private lemma rankOneCLM_apply (u v x : H) : rankOneCLM u v x = ⟪u, x⟫_ℂ • v :=
  rfl

omit [FiniteDimensional ℂ H] in
private lemma coeFn_finset_sum_lp {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (S : Finset ι) (g : ι → Lp E 2 circleMeasure) :
    ((∑ i ∈ S, g i : Lp E 2 circleMeasure) : UnitAddCircle → E) =ᵐ[circleMeasure]
      fun t ↦ ∑ i ∈ S, (g i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 circleMeasure] with t ht
    simp only [Finset.sum_empty, ht]
    rfl
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ S, g i), ih] with t hadd hrest
    rw [hadd, Pi.add_apply, hrest]

/-- Realize any bounded linear map $T \colon H \to H^2(\mathbb{T}; H)$ as an analytic operator
symbol in $L^2(\mathbb{T}; \mathcal{L}(H))$ via $((\mathrm{clmToSymbol}\, T)(t)) x = (T x)(t)$. -/
def clmToSymbol (T : H →L[ℂ] HardySpace H) : Lp (H →L[ℂ] H) 2 circleMeasure :=
  ∑ i : Fin (Module.finrank ℂ H),
    (rankOneCLM (stdOrthonormalBasis ℂ H i)).compLpL 2 circleMeasure
      (T (stdOrthonormalBasis ℂ H i) : Lp H 2 circleMeasure)

/-- `clmToSymbol T` acts pointwise almost everywhere on constant vectors by applying `T x`. -/
theorem opMulUnbounded_clmToSymbol_const (T : H →L[ℂ] HardySpace H) (x : H) :
    opMulUnbounded (clmToSymbol T) (Lp.const ∞ circleMeasure x) = (T x : Lp H 2 circleMeasure) := by
  let b := stdOrthonormalBasis ℂ H
  have hTx : (T x : Lp H 2 circleMeasure) =
      ∑ i : Fin (Module.finrank ℂ H),
        ⟪b i, x⟫_ℂ • (T (b i) : Lp H 2 circleMeasure) := by
    have hrepr : ∑ i, ⟪b i, x⟫_ℂ • b i = x := by
      simpa [OrthonormalBasis.repr_apply_apply] using b.sum_repr' x
    conv_lhs => rw [← hrepr, map_sum]
    simp only [map_smul]
    exact map_sum (hardySubmodule H).subtype (fun i ↦ ⟪b i, x⟫_ℂ • T (b i)) Finset.univ
  rw [hTx]
  apply Lp.ext
  have h1 := coeFn_opMulUnbounded (clmToSymbol T) (Lp.const ∞ circleMeasure x)
  have h2 := Lp.coeFn_const ∞ circleMeasure x
  have h3 := coeFn_finset_sum_lp Finset.univ fun i ↦
    (rankOneCLM (b i)).compLpL 2 circleMeasure (T (b i) : Lp H 2 circleMeasure)
  have h4all : ∀ᵐ t ∂circleMeasure, ∀ i : Fin (Module.finrank ℂ H),
      ((rankOneCLM (b i)).compLpL 2 circleMeasure (T (b i) : Lp H 2 circleMeasure)) t =
        rankOneCLM (b i) ((T (b i) : Lp H 2 circleMeasure) t) :=
    ae_all_iff.mpr fun i ↦
      (rankOneCLM (b i)).coeFn_compLpL (T (b i) : Lp H 2 circleMeasure)
  have h5 := coeFn_finset_sum_lp Finset.univ fun i ↦ ⟪b i, x⟫_ℂ • (T (b i) : Lp H 2 circleMeasure)
  have h6 : ∀ᵐ t ∂circleMeasure, ∀ i : Fin (Module.finrank ℂ H),
      (⟪b i, x⟫_ℂ • (T (b i) : Lp H 2 circleMeasure)) t =
        ⟪b i, x⟫_ℂ • ((T (b i) : Lp H 2 circleMeasure) t) :=
    ae_all_iff.mpr fun i ↦ Lp.coeFn_smul ⟪b i, x⟫_ℂ (T (b i) : Lp H 2 circleMeasure)
  filter_upwards [h1, h2, h3, h4all, h5, h6] with t ht1 ht2 ht3 ht4 ht5 ht6
  rw [ht1, ht2, Function.const_apply, clmToSymbol, ht3, ht5]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ht4 i, rankOneCLM_apply, ht6 i]

/-- Fourier coefficients of `clmToSymbol T` evaluated on `x` match those of `T x`. -/
@[simp]
theorem fourierCoeff_clmToSymbol (T : H →L[ℂ] HardySpace H) (n : ℤ) (x : H) :
    fourierCoeff (clmToSymbol T : UnitAddCircle → (H →L[ℂ] H)) n x =
      fourierCoeff (T x : Lp H 2 circleMeasure) n := by
  have hae : (opMulUnbounded (clmToSymbol T) (Lp.const ∞ circleMeasure x) :
      UnitAddCircle → H) =ᵐ[circleMeasure] fun t ↦ clmToSymbol T t x := by
    filter_upwards [coeFn_opMulUnbounded (clmToSymbol T) (Lp.const ∞ circleMeasure x),
      Lp.coeFn_const ∞ circleMeasure x] with t h1 h2
    rw [h1, h2, Function.const_apply]
  have hfc := congrFun (fourierCoeff_congr_ae hae) n
  rw [opMulUnbounded_clmToSymbol_const] at hfc
  rw [hfc, fourierCoeff, fourierCoeff]
  have hint := (integrable_lpOp (clmToSymbol T)).fourier_smul (-n)
  change (ContinuousLinearMap.apply ℂ H x)
    (∫ t, fourier (-n) t • clmToSymbol T t ∂circleMeasure) = _
  rw [← (ContinuousLinearMap.apply ℂ H x).integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [ContinuousLinearMap.apply_apply]

/-- `clmToSymbol T` always belongs to `hardySubmodule (H →L[ℂ] H)`. -/
theorem clmToSymbol_mem_hardySubmodule (T : H →L[ℂ] HardySpace H) :
    clmToSymbol T ∈ hardySubmodule (H →L[ℂ] H) := by
  rw [mem_hardySubmodule_iff]
  intro n hn
  ext x
  rw [fourierCoeff_clmToSymbol, (mem_hardySubmodule_iff _).mp (T x).2 n hn, zero_apply]

end FiniteDimensional

end VectorHardy

