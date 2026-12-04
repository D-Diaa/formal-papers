/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Lieb--Robinson Bound for Quantum Spin Systems

Unconditional finite-volume Lieb--Robinson bounds for quantum spin systems with exponentially
decaying interactions on arbitrary finite graphs. Using `G.edist : ℕ∞` with `expWeight μ ⊤ = 0`
ensures interactions across distinct connected components vanish automatically.

## Main declarations

* `QuantumSpin.expWeight`, `QuantumSpin.setEDist`: exponential weights on `ℕ∞` and extended graph
  distance between finite vertex subsets.
* `QuantumSpin.pairInteractionNormSum`, `QuantumSpin.siteDecaySum`, `QuantumSpin.decayConstant`:
  pair interaction norm sums, site-weighted exponential sums, and their supremum over `Λ`.
* `QuantumSpin.HasExpDecay`, `QuantumSpin.HasPolynomialGrowthOn`, `QuantumSpin.expDecaySiteBound`:
  exponential interaction decay and polynomial shell growth on `Λ`.
* `QuantumSpin.l2_opNorm_inclusion_le`, `QuantumSpin.l2_opNorm_inclusion_eq`,
  `QuantumSpin.l2_opNorm_localDynamics`: `ℓ²` operator-norm properties of local inclusions and
  dynamics.
* `QuantumSpin.LiebRobinsonBound`,
  `QuantumSpin.commutator_l2_opNorm_localDynamics_le_of_decayConstant`,
  `QuantumSpin.commutator_l2_opNorm_localDynamics_le`,
  `QuantumSpin.commutator_l2_opNorm_localDynamics_le_of_polynomialGrowth`: unconditional
  Lieb--Robinson bounds under standard Lean axioms.
-/

public section

noncomputable section

open Complex MeasureTheory NormedSpace
open TauCeti.QuantumSpin
open scoped Matrix.Norms.L2Operator Nat

namespace QuantumSpin

section ExpWeight

/-- Exponential weight `exp (-μ * n)` at finite extended natural distance `d = (n : ℕ∞)`, and
`0` at `d = ⊤`. -/
def expWeight (μ : ℝ) : ℕ∞ → ℝ
  | ⊤ => 0
  | (n : ℕ) => Real.exp (-μ * (n : ℝ))

theorem expWeight_def (μ : ℝ) :
    expWeight μ = fun d : ℕ∞ => match d with | ⊤ => 0 | (n : ℕ) => Real.exp (-μ * (n : ℝ)) := by
  rfl

@[simp] theorem expWeight_top (μ : ℝ) : expWeight μ ⊤ = 0 := by rfl

@[simp]
theorem expWeight_coe (μ : ℝ) (n : ℕ) : expWeight μ (n : ℕ∞) = Real.exp (-μ * (n : ℝ)) := by
  rfl

@[simp] theorem expWeight_zero (μ : ℝ) : expWeight μ 0 = 1 := by simpa using expWeight_coe μ 0

theorem expWeight_nonneg (μ : ℝ) (d : ℕ∞) : 0 ≤ expWeight μ d := by
  cases d with | top => simp | coe n => exact (Real.exp_pos _).le

theorem expWeight_le_one {μ : ℝ} (hμ : 0 ≤ μ) (d : ℕ∞) : expWeight μ d ≤ 1 := by
  cases d with
  | top => simp
  | coe n => simpa [expWeight_coe] using mul_nonneg hμ (Nat.cast_nonneg n)

theorem expWeight_antitone {μ : ℝ} (hμ : 0 ≤ μ) : Antitone (expWeight μ) := by
  intro d₁ d₂ hd
  cases d₂ with
  | top => exact expWeight_nonneg μ d₁
  | coe n₂ =>
    cases d₁ with
    | top => simp at hd
    | coe n₁ =>
      have hn : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.2 (ENat.natCast_le_natCast.1 hd)
      simp only [expWeight_coe, Real.exp_le_exp]; nlinarith

theorem expWeight_add (μ : ℝ) (d₁ d₂ : ℕ∞) :
    expWeight μ (d₁ + d₂) = expWeight μ d₁ * expWeight μ d₂ := by
  cases d₁ with
  | top => simp
  | coe n₁ =>
    cases d₂ with
    | top => simp
    | coe n₂ =>
      rw [← Nat.cast_add, expWeight_coe, expWeight_coe, expWeight_coe, Nat.cast_add, mul_add,
        Real.exp_add]

theorem expWeight_mul_neg (μ : ℝ) (d : ℕ∞) :
    expWeight μ d * expWeight (-μ) d = if d = ⊤ then 0 else 1 := by
  cases d with | top => simp | coe n => simp [← Real.exp_add]

theorem expWeight_edist_eq {L : Type*} {G : SimpleGraph L} (μ : ℝ) {u v : L}
    (h : G.Reachable u v) :
    expWeight μ (G.edist u v) = Real.exp (-μ * (G.dist u v : ℝ)) := by
  rw [← h.coe_dist_eq_edist, expWeight_coe]

theorem expWeight_edist_eq_of_not_reachable {L : Type*} {G : SimpleGraph L} (μ : ℝ) {u v : L}
    (h : ¬G.Reachable u v) : expWeight μ (G.edist u v) = 0 := by
  rw [SimpleGraph.edist_eq_top_of_not_reachable h, expWeight_top]

theorem expWeight_neg_edist_triangle {L : Type*} {G : SimpleGraph L} {μ : ℝ} (hμ : 0 ≤ μ)
    {x y z : L} (hxz : G.Reachable x z) (hyz : G.Reachable y z) :
    expWeight (-μ) (G.edist x y) ≤
      expWeight (-μ) (G.edist x z) * expWeight (-μ) (G.edist y z) := by
  have hxy : G.Reachable x y := hxz.trans hyz.symm
  rw [expWeight_edist_eq (-μ) hxy, expWeight_edist_eq (-μ) hxz, expWeight_edist_eq (-μ) hyz,
    ← Real.exp_add, Real.exp_le_exp]
  have h1 := G.edist_triangle (u := x) (v := z) (w := y)
  rw [← hxy.coe_dist_eq_edist, ← hxz.coe_dist_eq_edist, SimpleGraph.edist_comm (u := z) (v := y),
    ← hyz.coe_dist_eq_edist, ← Nat.cast_add, ENat.natCast_le_natCast] at h1
  have : (G.dist x y : ℝ) ≤ (G.dist x z : ℝ) + (G.dist y z : ℝ) := by exact_mod_cast h1
  nlinarith

end ExpWeight

section SetEDist

variable {L : Type*} (G : SimpleGraph L)

/-- The extended graph distance between two finite vertex subsets `X` and `Y`, equal to
`⨅ x ∈ X, ⨅ y ∈ Y, G.edist x y`, or `⊤` when `X = ∅`, `Y = ∅`, or no pair is connected. -/
def setEDist (X Y : Finset L) : ℕ∞ := X.inf fun x => Y.inf fun y => G.edist x y

theorem setEDist_def (X Y : Finset L) :
    setEDist G X Y = X.inf fun x => Y.inf fun y => G.edist x y := by rfl

@[simp] theorem setEDist_empty_left (Y : Finset L) : setEDist G ∅ Y = ⊤ := by simp [setEDist_def]

@[simp] theorem setEDist_empty_right (X : Finset L) : setEDist G X ∅ = ⊤ := by simp [setEDist_def]

theorem setEDist_comm (X Y : Finset L) : setEDist G X Y = setEDist G Y X := by
  rw [setEDist_def, setEDist_def, Finset.inf_comm]
  exact Finset.inf_congr rfl fun _ _ => Finset.inf_congr rfl fun _ _ => SimpleGraph.edist_comm

theorem setEDist_le {X Y : Finset L} {x y : L} (hx : x ∈ X) (hy : y ∈ Y) :
    setEDist G X Y ≤ G.edist x y :=
  (Finset.inf_le hx).trans (Finset.inf_le hy)

theorem setEDist_mono {X₁ X₂ Y₁ Y₂ : Finset L} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    setEDist G X₂ Y₂ ≤ setEDist G X₁ Y₁ :=
  Finset.le_inf fun _ hx => Finset.le_inf fun _ hy => setEDist_le G (hX hx) (hY hy)

theorem setEDist_eq_zero_of_not_disjoint {X Y : Finset L} (h : ¬Disjoint X Y) :
    setEDist G X Y = 0 := by
  obtain ⟨x, hxX, hxY⟩ := Finset.not_disjoint_iff.1 h
  exact le_antisymm ((setEDist_le G hxX hxY).trans_eq SimpleGraph.edist_self) bot_le

theorem one_le_setEDist_of_disjoint {X Y : Finset L} (h : Disjoint X Y) :
    1 ≤ setEDist G X Y :=
  Finset.le_inf fun _ hx => Finset.le_inf fun _ hy => Order.one_le_iff_pos.2
    (SimpleGraph.edist_pos_of_ne fun hxy => Finset.disjoint_left.1 h hx (hxy ▸ hy))

theorem expWeight_edist_le_expWeight_setEDist {μ : ℝ} (hμ : 0 ≤ μ) {X Y : Finset L} {x y : L}
    (hx : x ∈ X) (hy : y ∈ Y) :
    expWeight μ (G.edist x y) ≤ expWeight μ (setEDist G X Y) :=
  expWeight_antitone hμ (setEDist_le G hx hy)

/-- Polynomial shell growth of radius-`r` spheres inside `Λ` around every site `i ∈ Λ`, with
prefactor `γ ≥ 0` and degree `d : ℕ`. -/
def HasPolynomialGrowthOn (Λ : Finset L) (γ : ℝ) (d : ℕ) : Prop :=
  0 ≤ γ ∧ ∀ i ∈ Λ, ∀ r : ℕ, 1 ≤ r →
    ((Λ.filter fun j => G.edist i j = (r : ℕ∞)).card : ℝ) ≤ γ * (r : ℝ) ^ d

theorem hasPolynomialGrowthOn_def (Λ : Finset L) (γ : ℝ) (d : ℕ) :
    HasPolynomialGrowthOn G Λ γ d ↔
      0 ≤ γ ∧ ∀ i ∈ Λ, ∀ r : ℕ, 1 ≤ r →
        ((Λ.filter fun j => G.edist i j = (r : ℕ∞)).card : ℝ) ≤ γ * (r : ℝ) ^ d := by rfl

/-- Explicit `Λ`-independent upper bound on `decayConstant G Λ Φ μ'` under `HasExpDecay G Λ Φ J₀ μ`
and `HasPolynomialGrowthOn G Λ γ d` for `μ' < μ`. -/
def expDecaySiteBound (J₀ μ μ' γ : ℝ) (d : ℕ) : ℝ :=
  J₀ * (1 + γ * ((d ! : ℝ) / ((μ - μ') / 2) ^ d) * (Real.exp ((μ - μ') / 2) - 1)⁻¹)

theorem expDecaySiteBound_def (J₀ μ μ' γ : ℝ) (d : ℕ) :
    expDecaySiteBound J₀ μ μ' γ d =
      J₀ * (1 + γ * ((d ! : ℝ) / ((μ - μ') / 2) ^ d) *
        (Real.exp ((μ - μ') / 2) - 1)⁻¹) := by rfl

theorem expDecaySiteBound_nonneg {J₀ μ μ' γ : ℝ} {d : ℕ} (hJ : 0 ≤ J₀) (hμ : μ' < μ)
    (hγ : 0 ≤ γ) : 0 ≤ expDecaySiteBound J₀ μ μ' γ d := by
  have hexp : 0 < Real.exp ((μ - μ') / 2) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  rw [expDecaySiteBound_def]; positivity

end SetEDist

section InteractionDecay

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Total `ℓ²` operator norm of interaction terms supported inside `Λ` containing both `i` and
`j`: `∑_{Z ⊆ Λ, i ∈ Z ∧ j ∈ Z} ‖Φ Z‖`. -/
def pairInteractionNormSum (Φ : Interaction ℂ L S) (Λ : Finset L) (i j : L) : ℝ :=
  ∑ Z ∈ Λ.powerset.filter fun Z => i ∈ Z ∧ j ∈ Z, ‖Φ Z‖

theorem pairInteractionNormSum_def (Φ : Interaction ℂ L S) (Λ : Finset L) (i j : L) :
    pairInteractionNormSum Φ Λ i j =
      ∑ Z ∈ Λ.powerset.filter fun Z => i ∈ Z ∧ j ∈ Z, ‖Φ Z‖ := by rfl

theorem pairInteractionNormSum_nonneg (Φ : Interaction ℂ L S) (Λ : Finset L) (i j : L) :
    0 ≤ pairInteractionNormSum Φ Λ i j :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem pairInteractionNormSum_comm (Φ : Interaction ℂ L S) (Λ : Finset L) (i j : L) :
    pairInteractionNormSum Φ Λ i j = pairInteractionNormSum Φ Λ j i := by
  simp only [pairInteractionNormSum_def, and_comm]

/-- Site-centered exponential interaction sum at site `i` in `Λ`:
`∑_{j ∈ Λ} pairInteractionNormSum Φ Λ i j * expWeight (-μ) (G.edist i j)`. -/
def siteDecaySum (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S) (μ : ℝ)
    (i : L) : ℝ :=
  ∑ j ∈ Λ, pairInteractionNormSum Φ Λ i j * expWeight (-μ) (G.edist i j)

theorem siteDecaySum_def (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S) (μ : ℝ)
    (i : L) :
    siteDecaySum G Λ Φ μ i =
      ∑ j ∈ Λ, pairInteractionNormSum Φ Λ i j * expWeight (-μ) (G.edist i j) := by rfl

theorem siteDecaySum_nonneg (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S) (μ : ℝ)
    (i : L) : 0 ≤ siteDecaySum G Λ Φ μ i :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pairInteractionNormSum_nonneg _ _ _ _) (expWeight_nonneg _ _)

/-- The maximum over sites `i ∈ Λ` of `siteDecaySum G Λ Φ μ i`, or `0` when `Λ = ∅`. -/
def decayConstant (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S) (μ : ℝ) : ℝ :=
  if h : Λ.Nonempty then Λ.sup' h (siteDecaySum G Λ Φ μ) else 0

theorem decayConstant_def (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S) (μ : ℝ) :
    decayConstant G Λ Φ μ =
      if h : Λ.Nonempty then Λ.sup' h (siteDecaySum G Λ Φ μ) else 0 := by rfl

theorem decayConstant_nonneg (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S)
    (μ : ℝ) : 0 ≤ decayConstant G Λ Φ μ := by
  rw [decayConstant_def]; split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (siteDecaySum_nonneg G Λ Φ μ i).trans (Finset.le_sup' (siteDecaySum G Λ Φ μ) hi)
  · exact le_rfl

theorem siteDecaySum_le_decayConstant (G : SimpleGraph L) {Λ : Finset L} (Φ : Interaction ℂ L S)
    (μ : ℝ) {i : L} (hi : i ∈ Λ) : siteDecaySum G Λ Φ μ i ≤ decayConstant G Λ Φ μ := by
  rw [decayConstant_def, dite_eq_left_of_eq_true (eq_true ⟨i, hi⟩)]
  exact Finset.le_sup' (siteDecaySum G Λ Φ μ) hi

/-- Exponential interaction decay predicate on a finite region `Λ` with amplitude `J₀ ≥ 0` and
rate `μ ≥ 0`. -/
def HasExpDecay (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S)
    (J₀ μ : ℝ) : Prop :=
  0 ≤ J₀ ∧ 0 ≤ μ ∧ ∀ i ∈ Λ, ∀ j ∈ Λ,
    pairInteractionNormSum Φ Λ i j ≤ J₀ * expWeight μ (G.edist i j)

theorem hasExpDecay_def (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S)
    (J₀ μ : ℝ) :
    HasExpDecay G Λ Φ J₀ μ ↔
      0 ≤ J₀ ∧ 0 ≤ μ ∧ ∀ i ∈ Λ, ∀ j ∈ Λ,
        pairInteractionNormSum Φ Λ i j ≤ J₀ * expWeight μ (G.edist i j) := by rfl

theorem HasExpDecay.nonneg_J₀ {G : SimpleGraph L} {Λ : Finset L} {Φ : Interaction ℂ L S}
    {J₀ μ : ℝ} (h : HasExpDecay G Λ Φ J₀ μ) : 0 ≤ J₀ := h.1

theorem HasExpDecay.nonneg_μ {G : SimpleGraph L} {Λ : Finset L} {Φ : Interaction ℂ L S}
    {J₀ μ : ℝ} (h : HasExpDecay G Λ Φ J₀ μ) : 0 ≤ μ := h.2.1

theorem HasExpDecay.pairInteractionNormSum_le {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {J₀ μ : ℝ} (h : HasExpDecay G Λ Φ J₀ μ) {i j : L}
    (hi : i ∈ Λ) (hj : j ∈ Λ) :
    pairInteractionNormSum Φ Λ i j ≤ J₀ * expWeight μ (G.edist i j) := h.2.2 i hi j hj

theorem HasExpDecay.pairInteractionNormSum_eq_zero_of_not_reachable {G : SimpleGraph L}
    {Λ : Finset L} {Φ : Interaction ℂ L S} {J₀ μ : ℝ} (h : HasExpDecay G Λ Φ J₀ μ)
    {i j : L} (hi : i ∈ Λ) (hj : j ∈ Λ) (hnr : ¬G.Reachable i j) :
    pairInteractionNormSum Φ Λ i j = 0 := by
  have hle := h.pairInteractionNormSum_le hi hj
  rw [expWeight_edist_eq_of_not_reachable μ hnr, mul_zero] at hle
  exact le_antisymm hle (pairInteractionNormSum_nonneg Φ Λ i j)

theorem HasExpDecay.mono_rate {G : SimpleGraph L} {Λ : Finset L} {Φ : Interaction ℂ L S}
    {J₀ μ μ' : ℝ} (h : HasExpDecay G Λ Φ J₀ μ) (hμ'0 : 0 ≤ μ') (hμ' : μ' ≤ μ) :
    HasExpDecay G Λ Φ J₀ μ' := by
  refine ⟨h.nonneg_J₀, hμ'0, fun i hi j hj => (h.pairInteractionNormSum_le hi hj).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ h.nonneg_J₀
  cases G.edist i j with
  | top => simp
  | coe n =>
    simp only [expWeight_coe, Real.exp_le_exp]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith

theorem decayConstant_le_of_hasExpDecay {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {J₀ μ μ' : ℝ} (h : HasExpDecay G Λ Φ J₀ μ)
    (hμ' : μ' ≤ μ) : decayConstant G Λ Φ μ' ≤ J₀ * (Λ.card : ℝ) := by
  rw [decayConstant_def]; split_ifs with hne
  · refine Finset.sup'_le hne _ fun i hi => ?_
    calc siteDecaySum G Λ Φ μ' i ≤ ∑ _j ∈ Λ, J₀ := Finset.sum_le_sum fun j hj => by
          refine (mul_le_mul_of_nonneg_right (h.pairInteractionNormSum_le hi hj)
            (expWeight_nonneg (-μ') (G.edist i j))).trans ?_
          rw [mul_assoc]
          refine mul_le_of_le_one_right h.nonneg_J₀ ?_
          cases G.edist i j with
          | top => simp
          | coe n =>
            simp only [expWeight_coe, ← Real.exp_add, Real.exp_le_one_iff]
            have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      _ = J₀ * (Λ.card : ℝ) := by simp [mul_comm]
  · exact mul_nonneg h.nonneg_J₀ (Nat.cast_nonneg _)

private theorem rpow_nat_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (d r : ℕ) :
    (r : ℝ) ^ d * Real.exp (-δ * (r : ℝ)) ≤
      ((d ! : ℝ) / (δ / 2) ^ d) * Real.exp (-(δ / 2) * (r : ℝ)) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hpow := Real.pow_div_factorial_le_exp ((δ / 2) * (r : ℝ)) (by positivity) d
  rw [mul_pow] at hpow
  have h1 : (r : ℝ) ^ d ≤ ((d ! : ℝ) / (δ / 2) ^ d) * Real.exp ((δ / 2) * (r : ℝ)) :=
    (by field_simp : (r : ℝ) ^ d = ((d ! : ℝ) / (δ / 2) ^ d) *
      (((δ / 2) ^ d * (r : ℝ) ^ d) / (d ! : ℝ))).trans_le
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  calc _ ≤ (((d ! : ℝ) / (δ / 2) ^ d) * Real.exp ((δ / 2) * (r : ℝ))) *
          Real.exp (-δ * (r : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ((d ! : ℝ) / (δ / 2) ^ d) * Real.exp (-(δ / 2) * (r : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem sum_Ico_exp_neg_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ r ∈ Finset.Ico 1 (N + 1), Real.exp (-α * (r : ℝ)) ≤ (Real.exp α - 1)⁻¹ := by
  set p := Real.exp (-α)
  have hp1 : p < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hα)
  have heq : ∑ r ∈ Finset.Ico 1 (N + 1), Real.exp (-α * (r : ℝ)) =
      p * ∑ k ∈ Finset.range N, p ^ k := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm (-α), Real.exp_nat_mul]
  rw [heq, geom_sum_eq hp1.ne]
  have hpow : 0 ≤ p ^ N := pow_nonneg (Real.exp_pos _).le N
  have hrew : p * ((p ^ N - 1) / (p - 1)) = p * (1 - p ^ N) / (1 - p) := by
    have : p - 1 ≠ 0 := sub_ne_zero.2 hp1.ne; field_simp; ring
  have hle : p * ((p ^ N - 1) / (p - 1)) ≤ p / (1 - p) :=
    hrew.le.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_pos _).le (by linarith)) (sub_pos.2 hp1).le)
  refine hle.trans_eq ?_
  have : Real.exp α - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 hα)).ne'
  simp only [p, Real.exp_neg]; field_simp

theorem decayConstant_le_expDecaySiteBound {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {J₀ μ μ' γ : ℝ} {d : ℕ} (hdec : HasExpDecay G Λ Φ J₀ μ)
    (hgrow : HasPolynomialGrowthOn G Λ γ d) (hμ' : μ' < μ) :
    decayConstant G Λ Φ μ' ≤ expDecaySiteBound J₀ μ μ' γ d := by
  classical
  have hδ : 0 < μ - μ' := sub_pos.2 hμ'
  rw [decayConstant_def]; split_ifs with hne
  · refine Finset.sup'_le hne _ fun i hi => ?_
    let w : L → ℝ := fun j => pairInteractionNormSum Φ Λ i j * expWeight (-μ') (G.edist i j)
    let ΛR := Λ.filter fun j => G.Reachable i j
    have hw_nn : ∀ j, 0 ≤ w j := fun j =>
      mul_nonneg (pairInteractionNormSum_nonneg _ _ _ _) (expWeight_nonneg _ _)
    have hsite_eq : siteDecaySum G Λ Φ μ' i = ∑ j ∈ ΛR, w j := by
      rw [siteDecaySum_def, ← Finset.sum_filter_add_sum_filter_not Λ (fun j => G.Reachable i j)]
      have hzero : ∑ j ∈ Λ.filter (fun j => ¬G.Reachable i j), w j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          simp [w, expWeight_edist_eq_of_not_reachable (-μ') (Finset.mem_filter.1 hj).2]
      rw [hzero, add_zero]
    set N := ΛR.sup fun j => G.dist i j
    have hmaps : ∀ j ∈ ΛR, G.dist i j ∈ Finset.range (N + 1) := fun j hj =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => G.dist i j) hj))
    rw [hsite_eq, ← Finset.sum_fiberwise_of_maps_to hmaps,
      show Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) from by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    have h0 : ∑ j ∈ ΛR.filter (fun j => G.dist i j = 0), w j ≤ J₀ := by
      have hsub : ΛR.filter (fun j => G.dist i j = 0) ⊆ {i} := fun j hj => by
        simp only [Finset.mem_filter, ΛR, Finset.mem_singleton] at hj ⊢
        exact ((hj.1.2.dist_eq_zero_iff).1 hj.2).symm
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw_nn _).trans
        (by simpa [w] using hdec.pairInteractionNormSum_le hi hi)
    have hterm : ∀ r ∈ Finset.Ico 1 (N + 1),
        ∑ j ∈ ΛR.filter (fun j => G.dist i j = r), w j ≤
          J₀ * γ * ((d ! : ℝ) / ((μ - μ') / 2) ^ d) * Real.exp (-((μ - μ') / 2) * (r : ℝ)) := by
      intro r hr
      have hsub : ΛR.filter (fun j => G.dist i j = r) ⊆
          Λ.filter (fun j => G.edist i j = (r : ℕ∞)) := fun j hj => by
        simp only [Finset.mem_filter, ΛR] at hj ⊢
        exact ⟨hj.1.1, by rw [← hj.1.2.coe_dist_eq_edist, hj.2]⟩
      have hcard : ((ΛR.filter (fun j => G.dist i j = r)).card : ℝ) ≤ γ * (r : ℝ) ^ d :=
        (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hgrow.2 i hi r (Finset.mem_Ico.1 hr).1)
      have hj_le : ∀ j ∈ ΛR.filter (fun j => G.dist i j = r),
          w j ≤ J₀ * Real.exp (-(μ - μ') * (r : ℝ)) := fun j hj => by
        simp only [Finset.mem_filter, ΛR] at hj
        have hdj := hdec.pairInteractionNormSum_le hi hj.1.1
        rw [expWeight_edist_eq μ hj.1.2, hj.2] at hdj
        calc w j = pairInteractionNormSum Φ Λ i j * Real.exp (-(-μ') * (r : ℝ)) := by
              simp [w, expWeight_edist_eq (-μ') hj.1.2, hj.2]
          _ ≤ (J₀ * Real.exp (-μ * (r : ℝ))) * Real.exp (-(-μ') * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right hdj (Real.exp_pos _).le
          _ = J₀ * Real.exp (-(μ - μ') * (r : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      calc _ ≤ ((ΛR.filter (fun j => G.dist i j = r)).card : ℝ) *
              (J₀ * Real.exp (-(μ - μ') * (r : ℝ))) :=
            (Finset.sum_le_sum hj_le).trans_eq (by simp [nsmul_eq_mul])
        _ ≤ (γ * (r : ℝ) ^ d) * (J₀ * Real.exp (-(μ - μ') * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg hdec.nonneg_J₀ (Real.exp_pos _).le)
        _ = J₀ * γ * ((r : ℝ) ^ d * Real.exp (-(μ - μ') * (r : ℝ))) := by ring
        _ ≤ _ := by
            refine (mul_le_mul_of_nonneg_left (rpow_nat_mul_exp_neg_le hδ d r)
              (mul_nonneg hdec.nonneg_J₀ hgrow.1)).trans_eq (by ring)
    have hpos : ∑ r ∈ Finset.Ico 1 (N + 1), ∑ j ∈ ΛR.filter (fun j => G.dist i j = r), w j ≤
        J₀ * (γ * ((d ! : ℝ) / ((μ - μ') / 2) ^ d) * (Real.exp ((μ - μ') / 2) - 1)⁻¹) := by
      calc _ ≤ J₀ * γ * ((d ! : ℝ) / ((μ - μ') / 2) ^ d) *
              ∑ r ∈ Finset.Ico 1 (N + 1), Real.exp (-((μ - μ') / 2) * (r : ℝ)) :=
            (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.mul_sum])
        _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_Ico_exp_neg_le (half_pos hδ) N)
              (mul_nonneg (mul_nonneg hdec.nonneg_J₀ hgrow.1) (by positivity))).trans_eq (by ring)
    exact (add_le_add h0 hpos).trans_eq (by rw [expDecaySiteBound_def]; ring)
  · exact expDecaySiteBound_nonneg hdec.nonneg_J₀ hμ' hgrow.1

end InteractionDecay

section LocalAlgebraNorms

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- In the `ℓ²` operator norm, the local algebra inclusion `A_Λ → A_Λ'` is non-expansive. -/
theorem l2_opNorm_inclusion_le {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) : ‖inclusion h x‖ ≤ ‖x‖ := by
  by_cases hS : Nonempty S
  · exact (NonUnitalStarAlgHom.norm_map (inclusion h) (inclusion_injective h) x).le
  · have : IsEmpty S := not_nonempty_iff.1 hS
    by_cases hΛ' : Λ'.Nonempty
    · obtain ⟨i, hi⟩ := hΛ'
      have : IsEmpty (Λ' → S) := ⟨fun f => IsEmpty.false (f ⟨i, hi⟩)⟩
      rw [Subsingleton.elim (inclusion h x) 0, norm_zero]; exact norm_nonneg _
    · rw [Finset.not_nonempty_iff_eq_empty] at hΛ'; subst hΛ'
      obtain rfl : Λ = ∅ := Finset.subset_empty.1 h
      rw [Subsingleton.elim h (subset_refl ∅), inclusion_self]; simp

/-- When `S` is nonempty, the local algebra inclusion `A_Λ → A_Λ'` is an `ℓ²`-operator-norm
isometry. -/
theorem l2_opNorm_inclusion_eq [Nonempty S] {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) : ‖inclusion h x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (inclusion h) (inclusion_injective h) x

/-- The local dynamics preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_localDynamics (Φ : Interaction ℂ L S) (Λ : Finset L)
    (t : Multiplicative ℝ) (A : Matrix (Λ → S) (Λ → S) ℂ) : ‖Φ.localDynamics Λ t A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map _ A

end LocalAlgebraNorms

section LiebRobinson

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Abstract Lieb--Robinson bound predicate on a finite region `Λ` of a graph `G`. -/
def LiebRobinsonBound (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S)
    (C v μ : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ v ∧ 0 ≤ μ ∧
    ∀ {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (_hd : Disjoint X Y) (t : ℝ)
      (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ),
      ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
        inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
        C * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
          (Real.exp (v * |t|) - 1) * expWeight μ (setEDist G X Y)

theorem liebRobinsonBound_def (G : SimpleGraph L) (Λ : Finset L) (Φ : Interaction ℂ L S)
    (C v μ : ℝ) :
    LiebRobinsonBound G Λ Φ C v μ ↔
      0 ≤ C ∧ 0 ≤ v ∧ 0 ≤ μ ∧
        ∀ {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (_hd : Disjoint X Y) (t : ℝ)
          (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ),
          ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
            inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
            C * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
              (Real.exp (v * |t|) - 1) * expWeight μ (setEDist G X Y) := Iff.rfl

theorem LiebRobinsonBound.commutator_l2_opNorm_le {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {C v μ : ℝ} (hLR : LiebRobinsonBound G Λ Φ C v μ)
    {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hd : Disjoint X Y) (t : ℝ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
      inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
      C * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (v * |t|) - 1) * expWeight μ (setEDist G X Y) := hLR.2.2.2 hX hY hd t O_X O_Y

private theorem norm_commutator_le {α : Type*} [SeminormedRing α] (a b : α) :
    ‖a * b - b * a‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖a‖ * ‖b‖ := by ring

theorem LiebRobinsonBound.commutator_l2_opNorm_le_exp {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {C v μ : ℝ} (hLR : LiebRobinsonBound G Λ Φ C v μ)
    (hC : 2 ≤ C) {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (t : ℝ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
      inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
      C * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        Real.exp (v * |t|) * expWeight μ (setEDist G X Y) := by
  by_cases hd : Disjoint X Y
  · refine (hLR.commutator_l2_opNorm_le hX hY hd t O_X O_Y).trans ?_
    have hcoeff : 0 ≤ C * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ := by
      have := hLR.1; positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hcoeff) (expWeight_nonneg _ _)
  · obtain ⟨x, hxX, hxY⟩ := Finset.not_disjoint_iff.1 hd
    have hmin : 1 ≤ min (X.card : ℝ) (Y.card : ℝ) :=
      le_min (by exact_mod_cast Finset.card_pos.2 ⟨x, hxX⟩)
        (by exact_mod_cast Finset.card_pos.2 ⟨x, hxY⟩)
    have hexp : 1 ≤ Real.exp (v * |t|) := Real.one_le_exp (mul_nonneg hLR.2.1 (abs_nonneg t))
    have htriv :
        ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
          inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
          2 * ‖O_X‖ * ‖O_Y‖ := by
      refine (norm_commutator_le _ _).trans ?_
      rw [l2_opNorm_localDynamics, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (l2_opNorm_inclusion_le hX O_X) (l2_opNorm_inclusion_le hY O_Y)
          (norm_nonneg _) (norm_nonneg _)) zero_le_two
    refine htriv.trans ?_
    rw [setEDist_eq_zero_of_not_disjoint G hd, expWeight_zero, mul_one]
    have hmul : 2 ≤ C * min (X.card : ℝ) (Y.card : ℝ) * Real.exp (v * |t|) := by
      have := mul_le_mul (mul_le_mul hC hmin zero_le_one (by linarith)) hexp zero_le_one
        (by positivity)
      linarith
    calc 2 * ‖O_X‖ * ‖O_Y‖ = 2 * (‖O_X‖ * ‖O_Y‖) := by ring
      _ ≤ (C * min (X.card : ℝ) (Y.card : ℝ) * Real.exp (v * |t|)) * (‖O_X‖ * ‖O_Y‖) :=
          mul_le_mul_of_nonneg_right hmul (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring

private def negInteraction (Φ : Interaction ℂ L S) : Interaction ℂ L S where
  toFun Z := -(Φ Z)
  isHermitian' Z := (Φ.isHermitian Z).neg
  apply_empty' := by simp

private theorem localDynamics_negInteraction (Φ : Interaction ℂ L S) (Λ : Finset L) (t : ℝ)
    (A : Matrix (Λ → S) (Λ → S) ℂ) :
    (negInteraction Φ).localDynamics Λ (Multiplicative.ofAdd (-t)) A =
      Φ.localDynamics Λ (Multiplicative.ofAdd t) A := by
  have hH : (negInteraction Φ).localHamiltonian Λ = -(Φ.localHamiltonian Λ) := by
    simp [Interaction.localHamiltonian_def, negInteraction]
  simp [Interaction.localDynamics_apply, hH]

private theorem pairInteractionNormSum_negInteraction (Φ : Interaction ℂ L S) (Λ : Finset L)
    (i j : L) :
    pairInteractionNormSum (negInteraction Φ) Λ i j = pairInteractionNormSum Φ Λ i j := by
  simp [pairInteractionNormSum_def, negInteraction]

private theorem decayConstant_negInteraction (G : SimpleGraph L) (Λ : Finset L)
    (Φ : Interaction ℂ L S) (μ : ℝ) :
    decayConstant G Λ (negInteraction Φ) μ = decayConstant G Λ Φ μ := by
  simp [decayConstant_def, siteDecaySum_def, pairInteractionNormSum_negInteraction]

private theorem cstarAction_ofAdd_eq {n : Type*} [Fintype n] [DecidableEq n]
    (H : selfAdjoint (Matrix n n ℂ)) (s : ℝ) (A : Matrix n n ℂ) :
    selfAdjoint.cstarAction H (Multiplicative.ofAdd s) A =
      NormedSpace.exp (s • (I • (H : Matrix n n ℂ))) * A *
        NormedSpace.exp (s • -(I • (H : Matrix n n ℂ))) := by
  simp only [selfAdjoint.cstarAction_apply, toAdd_ofAdd, neg_smul, smul_neg, ← Complex.coe_smul,
    smul_smul, mul_comm I]

private theorem hasDerivAt_cstarAction_apply {Λ : Finset L}
    (H : selfAdjoint (Matrix (Λ → S) (Λ → S) ℂ)) (A₀ : Matrix (Λ → S) (Λ → S) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => selfAdjoint.cstarAction H (Multiplicative.ofAdd s) A₀)
      (I • ((H : Matrix (Λ → S) (Λ → S) ℂ) *
        selfAdjoint.cstarAction H (Multiplicative.ofAdd t) A₀ -
        selfAdjoint.cstarAction H (Multiplicative.ofAdd t) A₀ * H)) t := by
  let _ : NormedAlgebra ℝ (Matrix (Λ → S) (Λ → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  simp_rw [cstarAction_ofAdd_eq]
  have h := ((hasDerivAt_exp_smul_const' (I • (H : Matrix (Λ → S) (Λ → S) ℂ)) t).mul_const A₀).mul
    (hasDerivAt_exp_smul_const (-(I • (H : Matrix (Λ → S) (Λ → S) ℂ))) t)
  refine h.congr_deriv ?_
  simp only [Matrix.mul_assoc, Matrix.mul_neg, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    ← sub_eq_add_neg]

private theorem hasDerivAt_cstarAction_neg_comp {Λ : Finset L}
    (H : selfAdjoint (Matrix (Λ → S) (Λ → S) ℂ))
    {f : ℝ → Matrix (Λ → S) (Λ → S) ℂ} {df : Matrix (Λ → S) (Λ → S) ℂ} {s : ℝ}
    (hf : HasDerivAt f df s) :
    HasDerivAt (fun r : ℝ => selfAdjoint.cstarAction H (Multiplicative.ofAdd (-r)) (f r))
      (selfAdjoint.cstarAction H (Multiplicative.ofAdd (-s))
        (df - I • ((H : Matrix (Λ → S) (Λ → S) ℂ) * f s - f s * H))) s := by
  let _ : NormedAlgebra ℝ (Matrix (Λ → S) (Λ → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hfn : (fun r : ℝ => selfAdjoint.cstarAction H (Multiplicative.ofAdd (-r)) (f r)) =
      fun r : ℝ => NormedSpace.exp (r • -(I • (H : Matrix (Λ → S) (Λ → S) ℂ))) * f r *
        NormedSpace.exp (r • (I • (H : Matrix (Λ → S) (Λ → S) ℂ))) := by
    funext r
    simp only [cstarAction_ofAdd_eq, neg_smul, smul_neg, neg_neg]
  rw [hfn]
  have h := ((hasDerivAt_exp_smul_const (-(I • (H : Matrix (Λ → S) (Λ → S) ℂ))) s).mul hf).mul
    (hasDerivAt_exp_smul_const' (I • (H : Matrix (Λ → S) (Λ → S) ℂ)) s)
  refine h.congr_deriv ?_
  simp only [cstarAction_ofAdd_eq, Pi.mul_apply, neg_smul, smul_neg, neg_neg, Matrix.mul_assoc,
    add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

private theorem commutator_split_sub {R : Type*} [Ring R] (H₁ H₂ A C : R)
    (hcomm : H₁ * C = C * H₁) :
    ((H₁ + H₂) * A - A * (H₁ + H₂)) * C - C * ((H₁ + H₂) * A - A * (H₁ + H₂)) -
      (H₁ * (A * C - C * A) - (A * C - C * A) * H₁) =
      (H₂ * A - A * H₂) * C - C * (H₂ * A - A * H₂) := by
  have h1 : C * (H₁ * A) = H₁ * (C * A) := by rw [← mul_assoc, ← hcomm, mul_assoc]
  have h2 : A * (H₁ * C) = A * (C * H₁) := by rw [hcomm]
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, h1, h2]
  abel

private def localTerm (Φ : Interaction ℂ L S) (Λ W : Finset L) : Matrix (Λ → S) (Λ → S) ℂ :=
  if hW : W ⊆ Λ then inclusion hW (Φ W) else 0

private def termCommNorm (Φ : Interaction ℂ L S) (Λ : Finset L)
    (A₀ : Matrix (Λ → S) (Λ → S) ℂ) (W : Finset L) (s : ℝ) : ℝ :=
  ‖Φ.localDynamics Λ (Multiplicative.ofAdd s) A₀ * localTerm Φ Λ W -
    localTerm Φ Λ W * Φ.localDynamics Λ (Multiplicative.ofAdd s) A₀‖

private theorem continuous_termCommNorm (Φ : Interaction ℂ L S) (Λ : Finset L)
    (A₀ : Matrix (Λ → S) (Λ → S) ℂ) (W : Finset L) : Continuous (termCommNorm Φ Λ A₀ W) :=
  let hτ : Continuous fun s : ℝ => Φ.localDynamics Λ (Multiplicative.ofAdd s) A₀ :=
    ((Φ.localDynamics Λ).continuous_orbit A₀).comp continuous_ofAdd
  ((hτ.mul continuous_const).sub (continuous_const.mul hτ)).norm

private theorem commutator_localDynamics_integral_ineq (Φ : Interaction ℂ L S) (Λ : Finset L)
    (A₀ : Matrix (Λ → S) (Λ → S) ℂ) {Z : Finset L} (hZ : Z ⊆ Λ)
    (B : Matrix (Z → S) (Z → S) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) A₀ * inclusion hZ B -
        inclusion hZ B * Φ.localDynamics Λ (Multiplicative.ofAdd t) A₀‖ ≤
      ‖A₀ * inclusion hZ B - inclusion hZ B * A₀‖ +
        2 * ‖B‖ * ∑ W ∈ Λ.powerset.filter (fun W => ¬Disjoint W Z),
          ∫ s in (0 : ℝ)..t, termCommNorm Φ Λ A₀ W s := by
  let H_self : selfAdjoint (Matrix (Λ → S) (Λ → S) ℂ) :=
    ⟨Φ.localHamiltonian Λ, (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint⟩
  let τ : ℝ → Matrix (Λ → S) (Λ → S) ℂ :=
    fun s => selfAdjoint.cstarAction H_self (Multiplicative.ofAdd s) A₀
  have hτ_eq : ∀ s : ℝ, Φ.localDynamics Λ (Multiplicative.ofAdd s) A₀ = τ s := fun s => by
    rw [Interaction.localDynamics_def]
  let C : Matrix (Λ → S) (Λ → S) ℂ := inclusion hZ B
  let S_ext := Λ.powerset.filter fun W => Disjoint W Z
  let S_bd := Λ.powerset.filter fun W => ¬Disjoint W Z
  let H_ext : Matrix (Λ → S) (Λ → S) ℂ := ∑ W ∈ S_ext, localTerm Φ Λ W
  let H_bd : Matrix (Λ → S) (Λ → S) ℂ := ∑ W ∈ S_bd, localTerm Φ Λ W
  have hH_split : Φ.localHamiltonian Λ = H_ext + H_bd := by
    rw [Interaction.localHamiltonian_def]
    trans ∑ W ∈ Λ.powerset.attach, localTerm Φ Λ W
    · exact Finset.sum_congr rfl fun W _ => by simp [localTerm, Finset.mem_powerset.1 W.2]
    · rw [Finset.sum_attach Λ.powerset (localTerm Φ Λ),
        ← Finset.sum_filter_add_sum_filter_not _ (fun W => Disjoint W Z)]
  have hH_ext_herm : IsSelfAdjoint H_ext := isSelfAdjoint_sum _ fun W _ => by
    by_cases hW : W ⊆ Λ <;> simp [localTerm, hW, (Φ.isHermitian W).isSelfAdjoint.map]
  have hcomm_ext : H_ext * C = C * H_ext := by
    simp only [H_ext, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hWΛ : W ⊆ Λ := Finset.mem_powerset.1 (Finset.mem_filter.1 hW).1
    simp only [localTerm, dite_eq_left_of_eq_true (eq_true hWΛ)]
    exact (commute_inclusion_inclusion hWΛ hZ (Finset.mem_filter.1 hW).2 (Φ W) B).eq
  let act := selfAdjoint.cstarAction ⟨H_ext, hH_ext_herm⟩
  let f : ℝ → Matrix (Λ → S) (Λ → S) ℂ := fun s => τ s * C - C * τ s
  let mid : ℝ → Matrix (Λ → S) (Λ → S) ℂ := fun s =>
    I • ∑ W ∈ S_bd, ((localTerm Φ Λ W * τ s - τ s * localTerm Φ Λ W) * C -
      C * (localTerm Φ Λ W * τ s - τ s * localTerm Φ Λ W))
  let g : ℝ → Matrix (Λ → S) (Λ → S) ℂ := fun s => act (Multiplicative.ofAdd (-s)) (f s)
  let g' : ℝ → Matrix (Λ → S) (Λ → S) ℂ := fun s => act (Multiplicative.ofAdd (-s)) (mid s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
    have hτs : HasDerivAt τ (I • ((H_self : Matrix (Λ → S) (Λ → S) ℂ) * τ s - τ s * H_self)) s :=
      hasDerivAt_cstarAction_apply H_self A₀ s
    have hf : HasDerivAt f (I • (((H_self : Matrix (Λ → S) (Λ → S) ℂ) * τ s - τ s * H_self) * C -
        C * ((H_self : Matrix (Λ → S) (Λ → S) ℂ) * τ s - τ s * H_self))) s :=
      ((hτs.mul_const C).sub (hτs.const_mul C)).congr_deriv
        (by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub])
    refine (hasDerivAt_cstarAction_neg_comp ⟨H_ext, hH_ext_herm⟩ hf).congr_deriv ?_
    congr 1
    have hsub : ((Φ.localHamiltonian Λ * τ s - τ s * Φ.localHamiltonian Λ) * C -
        C * (Φ.localHamiltonian Λ * τ s - τ s * Φ.localHamiltonian Λ)) -
        (H_ext * f s - f s * H_ext) =
        ∑ W ∈ S_bd, ((localTerm Φ Λ W * τ s - τ s * localTerm Φ Λ W) * C -
          C * (localTerm Φ Λ W * τ s - τ s * localTerm Φ Λ W)) := by
      rw [hH_split, commutator_split_sub H_ext H_bd (τ s) C hcomm_ext]
      simp only [H_bd, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    change I • ((Φ.localHamiltonian Λ * τ s - τ s * Φ.localHamiltonian Λ) * C -
        C * (Φ.localHamiltonian Λ * τ s - τ s * Φ.localHamiltonian Λ)) -
        I • (H_ext * f s - f s * H_ext) = mid s
    rw [← smul_sub, hsub]
  have hg'_cont : Continuous g' := by
    have hτ : Continuous τ := ((selfAdjoint.cstarAction H_self).continuous_orbit A₀).comp
      continuous_ofAdd
    have hmid : Continuous mid := (continuous_finsetSum S_bd fun W _ =>
      (((continuous_const.mul hτ).sub (hτ.mul continuous_const)).mul continuous_const).sub
        (continuous_const.mul ((continuous_const.mul hτ).sub (hτ.mul continuous_const)))).const_smul
      I
    exact act.continuous_apply (continuous_ofAdd.comp continuous_neg) hmid
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hg_deriv s) (hg'_cont.intervalIntegrable 0 t)
  have hgt_eq : g t = f 0 + ∫ s in (0 : ℝ)..t, g' s := by
    rw [show f 0 = g 0 by simp [g]]; exact eq_add_of_sub_eq' hFTC.symm
  have hbound : ‖f t‖ ≤ ‖f 0‖ + ∫ s in (0 : ℝ)..t, ‖g' s‖ := by
    rw [show ‖f t‖ = ‖g t‖ from (StarAlgEquiv.norm_map _ (f t)).symm, hgt_eq]
    exact (norm_add_le _ _).trans
      (add_le_add_right (intervalIntegral.norm_integral_le_integral_norm ht) _)
  have hg'_norm : ∀ s : ℝ, ‖g' s‖ ≤ 2 * ‖B‖ * ∑ W ∈ S_bd, termCommNorm Φ Λ A₀ W s := fun s => by
    rw [show ‖g' s‖ = ‖mid s‖ from StarAlgEquiv.norm_map _ (mid s)]
    simp only [mid, norm_smul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun W _ => ?_
    have hC : ‖C‖ ≤ ‖B‖ := l2_opNorm_inclusion_le hZ B
    have hsym : ‖localTerm Φ Λ W * τ s - τ s * localTerm Φ Λ W‖ = termCommNorm Φ Λ A₀ W s := by
      rw [← norm_neg, neg_sub, termCommNorm, hτ_eq]
    have hnn : 0 ≤ termCommNorm Φ Λ A₀ W s := by dsimp [termCommNorm]; exact norm_nonneg _
    refine (norm_commutator_le _ C).trans ?_
    rw [hsym]
    calc 2 * termCommNorm Φ Λ A₀ W s * ‖C‖ ≤ 2 * termCommNorm Φ Λ A₀ W s * ‖B‖ :=
          mul_le_mul_of_nonneg_left hC (mul_nonneg zero_le_two hnn)
      _ = 2 * ‖B‖ * termCommNorm Φ Λ A₀ W s := by ring
  have hint_le : ∫ s in (0 : ℝ)..t, ‖g' s‖ ≤
      2 * ‖B‖ * ∑ W ∈ S_bd, ∫ s in (0 : ℝ)..t, termCommNorm Φ Λ A₀ W s := by
    have hcont : Continuous fun s : ℝ => 2 * ‖B‖ * ∑ W ∈ S_bd, termCommNorm Φ Λ A₀ W s :=
      continuous_const.mul (continuous_finsetSum S_bd fun W _ => continuous_termCommNorm Φ Λ A₀ W)
    refine (intervalIntegral.integral_mono_on ht (hg'_cont.norm.intervalIntegrable 0 t)
      (hcont.intervalIntegrable 0 t) fun s _ => hg'_norm s).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (f := fun W s => termCommNorm Φ Λ A₀ W s)
      fun W _ => (continuous_termCommNorm Φ Λ A₀ W).intervalIntegrable 0 t]
  have hf0 : ‖f 0‖ = ‖A₀ * C - C * A₀‖ := by simp [f, τ]
  rw [hτ_eq t, show ‖τ t * C - C * τ t‖ = ‖f t‖ from rfl, ← hf0]
  exact hbound.trans (add_le_add_right hint_le _)

private def picardStep {α : Type*} (S₀ : Finset α) (K : α → α → ℝ) (f : α → ℝ) (w : α) : ℝ :=
  ∑ w' ∈ S₀, K w w' * f w'

private theorem picardStep_iterate_nonneg {α : Type*} (S₀ : Finset α) (K : α → α → ℝ)
    (hK : ∀ w ∈ S₀, ∀ w' ∈ S₀, 0 ≤ K w w') {f : α → ℝ} (hf : ∀ w ∈ S₀, 0 ≤ f w) (n : ℕ) :
    ∀ w ∈ S₀, 0 ≤ (picardStep S₀ K)^[n] f w := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro w hw; rw [Function.iterate_succ_apply']
    exact Finset.sum_nonneg fun w' hw' => mul_nonneg (hK w hw w' hw') (ih w' hw')

private theorem picardStep_iterate_mono {α : Type*} (S₀ : Finset α) (K : α → α → ℝ)
    (hK : ∀ w ∈ S₀, ∀ w' ∈ S₀, 0 ≤ K w w') {f g : α → ℝ} (hfg : ∀ w ∈ S₀, f w ≤ g w) (n : ℕ) :
    ∀ w ∈ S₀, (picardStep S₀ K)^[n] f w ≤ (picardStep S₀ K)^[n] g w := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro w hw; simp only [Function.iterate_succ_apply', picardStep]
    exact Finset.sum_le_sum fun w' hw' => mul_le_mul_of_nonneg_left (ih w' hw') (hK w hw w' hw')

private theorem picardStep_iterate_smul_sum {α β : Type*} (S₀ : Finset α) (K : α → α → ℝ)
    (c : ℝ) (s : Finset β) (g : β → α → ℝ) (n : ℕ) (w : α) :
    (picardStep S₀ K)^[n] (fun x => c * ∑ b ∈ s, g b x) w =
      c * ∑ b ∈ s, (picardStep S₀ K)^[n] (g b) w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', picardStep, ih]
    calc ∑ w' ∈ S₀, K w w' * (c * ∑ b ∈ s, (picardStep S₀ K)^[n] (g b) w')
        = ∑ w' ∈ S₀, ∑ b ∈ s, c * (K w w' * (picardStep S₀ K)^[n] (g b) w') :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = c * ∑ b ∈ s, ∑ w' ∈ S₀, K w w' * (picardStep S₀ K)^[n] (g b) w' := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm

private theorem picardStep_iterate_bound {α : Type*} (S₀ : Finset α) (K : α → α → ℝ)
    (hK : ∀ w ∈ S₀, ∀ w' ∈ S₀, 0 ≤ K w w') {f : α → ℝ} (hf : ∀ w ∈ S₀, 0 ≤ f w) (n : ℕ) :
    ∑ w ∈ S₀, (picardStep S₀ K)^[n] f w ≤ (∑ x ∈ S₀, ∑ x' ∈ S₀, K x x') ^ n * ∑ w ∈ S₀, f w := by
  set B : ℝ := ∑ x ∈ S₀, ∑ x' ∈ S₀, K x x'
  have hB : 0 ≤ B := Finset.sum_nonneg fun w hw => Finset.sum_nonneg fun w' hw' => hK w hw w' hw'
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', picardStep]
    calc ∑ w ∈ S₀, ∑ w' ∈ S₀, K w w' * (picardStep S₀ K)^[n] f w'
        = ∑ w' ∈ S₀, (∑ w ∈ S₀, K w w') * (picardStep S₀ K)^[n] f w' := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
      _ ≤ ∑ w' ∈ S₀, B * (picardStep S₀ K)^[n] f w' :=
          Finset.sum_le_sum fun w' hw' => mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun w hw => Finset.single_le_sum (fun x' hx' => hK w hw x' hx') hw')
            (picardStep_iterate_nonneg S₀ K hK hf n w' hw')
      _ = B * ∑ w' ∈ S₀, (picardStep S₀ K)^[n] f w' := (Finset.mul_sum ..).symm
      _ ≤ B * (B ^ n * ∑ w ∈ S₀, f w) := mul_le_mul_of_nonneg_left ih hB
      _ = B ^ (n + 1) * ∑ w ∈ S₀, f w := by rw [pow_succ']; ring

private theorem intervalIntegral_poly_sum (N : ℕ) (a : ℕ → ℝ) (m s : ℝ) :
    ∫ r in (0 : ℝ)..s, (∑ n ∈ Finset.range N, (r ^ n / (n ! : ℝ)) * a n) +
        (r ^ N / (N ! : ℝ)) * m =
      (∑ n ∈ Finset.range N, (s ^ (n + 1) / ((n + 1)! : ℝ)) * a n) +
        (s ^ (N + 1) / ((N + 1)! : ℝ)) * m := by
  have hterm (k : ℕ) (c : ℝ) :
      ∫ r in (0 : ℝ)..s, (r ^ k / (k ! : ℝ)) * c = (s ^ (k + 1) / ((k + 1)! : ℝ)) * c := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
    push_cast; field_simp
  have hc1 : IntervalIntegrable
      (fun r : ℝ => ∑ n ∈ Finset.range N, (r ^ n / (n ! : ℝ)) * a n) volume 0 s :=
    (continuous_finsetSum _ fun n _ =>
      ((continuous_pow n).div_const _).mul continuous_const).intervalIntegrable 0 s
  have hc2 : IntervalIntegrable (fun r : ℝ => (r ^ N / (N ! : ℝ)) * m) volume 0 s :=
    (((continuous_pow N).div_const _).mul continuous_const).intervalIntegrable 0 s
  rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_finsetSum
    (f := fun n r => (r ^ n / (n ! : ℝ)) * a n)
    fun n _ => (((continuous_pow n).div_const _).mul continuous_const).intervalIntegrable 0 s]
  congr 1
  · exact Finset.sum_congr rfl fun n _ => hterm n (a n)
  · exact hterm N m

private theorem picard_integral_series_le {α : Type*} (S₀ : Finset α)
    (u : α → ℝ → ℝ) (a₀ M : α → ℝ) (K : α → α → ℝ)
    (hu_cont : ∀ w ∈ S₀, Continuous (u w)) (ha₀ : ∀ w ∈ S₀, 0 ≤ a₀ w)
    (hM_nonneg : ∀ w ∈ S₀, 0 ≤ M w) (hM_bound : ∀ w ∈ S₀, ∀ t ≥ 0, u w t ≤ M w)
    (hK : ∀ w ∈ S₀, ∀ w' ∈ S₀, 0 ≤ K w w')
    (hineq : ∀ w ∈ S₀, ∀ t ≥ 0, u w t ≤ a₀ w + ∑ w' ∈ S₀, K w w' * ∫ s in (0 : ℝ)..t, u w' s)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ w ∈ S₀, Summable fun n : ℕ =>
      (t ^ (n + 1) / ((n + 1)! : ℝ)) * ((picardStep S₀ K)^[n] a₀ w)) ∧
    (∀ w ∈ S₀, ∫ s in (0 : ℝ)..t, u w s ≤
      ∑' n : ℕ, (t ^ (n + 1) / ((n + 1)! : ℝ)) * ((picardStep S₀ K)^[n] a₀ w)) := by
  set T := picardStep S₀ K
  set B : ℝ := ∑ w ∈ S₀, ∑ w' ∈ S₀, K w w'
  set aMax : ℝ := ∑ w ∈ S₀, a₀ w
  set MMax : ℝ := ∑ w ∈ S₀, M w
  have hT_a₀ := picardStep_iterate_nonneg S₀ K hK ha₀
  have hT_M := picardStep_iterate_nonneg S₀ K hK hM_nonneg
  have hTa_le : ∀ n, ∀ w ∈ S₀, T^[n] a₀ w ≤ B ^ n * aMax := fun n w hw =>
    (Finset.single_le_sum (fun w' hw' => hT_a₀ n w' hw') hw).trans
      (picardStep_iterate_bound S₀ K hK ha₀ n)
  have hTM_le : ∀ n, ∀ w ∈ S₀, T^[n] M w ≤ B ^ n * MMax := fun n w hw =>
    (Finset.single_le_sum (fun w' hw' => hT_M n w' hw') hw).trans
      (picardStep_iterate_bound S₀ K hK hM_nonneg n)
  have hcont_poly : ∀ (N : ℕ) (a : ℕ → ℝ) (m : ℝ), Continuous fun r : ℝ =>
      (∑ n ∈ Finset.range N, (r ^ n / (n ! : ℝ)) * a n) + (r ^ N / (N ! : ℝ)) * m := fun _ _ _ =>
    (continuous_finsetSum _ fun n _ =>
      ((continuous_pow n).div_const _).mul continuous_const).add
      (((continuous_pow _).div_const _).mul continuous_const)
  have hiter : ∀ N : ℕ, ∀ w ∈ S₀, ∀ s ≥ 0,
      u w s ≤ (∑ n ∈ Finset.range N, (s ^ n / (n ! : ℝ)) * T^[n] a₀ w) +
        (s ^ N / (N ! : ℝ)) * T^[N] M w := by
    intro N; induction N with
    | zero => intro w hw s hs; simpa using hM_bound w hw s hs
    | succ N ih =>
      intro w hw s hs
      have hint_w : ∀ w' ∈ S₀, ∫ r in (0 : ℝ)..s, u w' r ≤
          (∑ n ∈ Finset.range N, (s ^ (n + 1) / ((n + 1)! : ℝ)) * T^[n] a₀ w') +
            (s ^ (N + 1) / ((N + 1)! : ℝ)) * T^[N] M w' := fun w' hw' =>
        (intervalIntegral.integral_mono_on hs ((hu_cont w' hw').intervalIntegrable 0 s)
          ((hcont_poly N (fun n => T^[n] a₀ w') (T^[N] M w')).intervalIntegrable 0 s)
          fun r hr => ih w' hw' r hr.1).trans_eq
          (intervalIntegral_poly_sum N (fun n => T^[n] a₀ w') (T^[N] M w') s)
      have hsum_le : ∑ w' ∈ S₀, K w w' * ∫ r in (0 : ℝ)..s, u w' r ≤
          (∑ n ∈ Finset.range N, (s ^ (n + 1) / ((n + 1)! : ℝ)) * T^[n + 1] a₀ w) +
            (s ^ (N + 1) / ((N + 1)! : ℝ)) * T^[N + 1] M w := by
        calc _ ≤ ∑ w' ∈ S₀, K w w' *
                ((∑ n ∈ Finset.range N, (s ^ (n + 1) / ((n + 1)! : ℝ)) * T^[n] a₀ w') +
                  (s ^ (N + 1) / ((N + 1)! : ℝ)) * T^[N] M w') :=
              Finset.sum_le_sum fun w' hw' =>
                mul_le_mul_of_nonneg_left (hint_w w' hw') (hK w hw w' hw')
          _ = (∑ n ∈ Finset.range N, (s ^ (n + 1) / ((n + 1)! : ℝ)) *
                ∑ w' ∈ S₀, K w w' * T^[n] a₀ w') +
                (s ^ (N + 1) / ((N + 1)! : ℝ)) * ∑ w' ∈ S₀, K w w' * T^[N] M w' := by
              simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              · exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ n ∈ Finset.range N, (s ^ (n + 1) / ((n + 1)! : ℝ)) * T^[n + 1] a₀ w) +
                (s ^ (N + 1) / ((N + 1)! : ℝ)) * T^[N + 1] M w := by
              simp only [Function.iterate_succ_apply', picardStep, T]
      refine (hineq w hw s hs).trans ((add_le_add_right hsum_le (a₀ w)).trans_eq ?_)
      rw [Finset.sum_range_succ']; simp [Function.iterate_zero_apply]; ring
  have hdiv : ∀ n : ℕ, t ^ (n + 1) / ((n + 1)! : ℝ) ≤ t * (t ^ n / (n ! : ℝ)) := fun n => by
    have hfact : (n ! : ℝ) ≤ ((n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    rw [pow_succ']
    calc (t * t ^ n) / ((n + 1)! : ℝ) ≤ (t * t ^ n) / (n ! : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
      _ = t * (t ^ n / (n ! : ℝ)) := by ring
  have hsum_int : ∀ w ∈ S₀, Summable fun n : ℕ => (t ^ (n + 1) / ((n + 1)! : ℝ)) * T^[n] a₀ w :=
    fun w hw => Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hT_a₀ n w hw))
      (fun n => by
        calc (t ^ (n + 1) / ((n + 1)! : ℝ)) * T^[n] a₀ w
            ≤ (t * (t ^ n / (n ! : ℝ))) * (B ^ n * aMax) :=
              mul_le_mul (hdiv n) (hTa_le n w hw) (hT_a₀ n w hw) (by positivity)
          _ = (t * aMax) * ((B * t) ^ n / (n ! : ℝ)) := by rw [mul_pow]; ring)
      ((Real.summable_pow_div_factorial (B * t)).mul_left (t * aMax))
  refine ⟨hsum_int, fun w hw => ?_⟩
  have hstep : ∀ N : ℕ, ∫ s in (0 : ℝ)..t, u w s ≤
      (∑ n ∈ Finset.range N, (t ^ (n + 1) / ((n + 1)! : ℝ)) * T^[n] a₀ w) +
        (t ^ (N + 1) / ((N + 1)! : ℝ)) * T^[N] M w := fun N =>
    (intervalIntegral.integral_mono_on ht ((hu_cont w hw).intervalIntegrable 0 t)
      ((hcont_poly N (fun n => T^[n] a₀ w) (T^[N] M w)).intervalIntegrable 0 t)
      fun r hr => hiter N w hw r hr.1).trans_eq
      (intervalIntegral_poly_sum N (fun n => T^[n] a₀ w) (T^[N] M w) t)
  have htend_rem : Filter.Tendsto (fun N : ℕ => (t ^ (N + 1) / ((N + 1)! : ℝ)) * T^[N] M w)
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun N : ℕ => (t * MMax) * ((B * t) ^ N / (N ! : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (Real.summable_pow_div_factorial (B * t)).tendsto_atTop_zero.const_mul (t * MMax)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun N => mul_nonneg (by positivity) (hT_M N w hw)) fun N => ?_
    calc (t ^ (N + 1) / ((N + 1)! : ℝ)) * T^[N] M w
        ≤ (t * (t ^ N / (N ! : ℝ))) * (B ^ N * MMax) :=
          mul_le_mul (hdiv N) (hTM_le N w hw) (hT_M N w hw) (by positivity)
      _ = (t * MMax) * ((B * t) ^ N / (N ! : ℝ)) := by rw [mul_pow]; ring
  have htend_rhs := (hsum_int w hw).hasSum.tendsto_sum_nat.add htend_rem
  rw [add_zero] at htend_rhs
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hstep)

private theorem sum_disjoint_filter_le {α : Type*} [DecidableEq α]
    (S₀ : Finset (Finset α)) (B : Finset α) {f : Finset α → ℝ} (hf : ∀ W ∈ S₀, 0 ≤ f W) :
    ∑ W ∈ S₀.filter (fun W => ¬Disjoint W B), f W ≤
      ∑ b ∈ B, ∑ W ∈ S₀.filter (fun W => b ∈ W), f W := by
  calc _ ≤ ∑ W ∈ S₀.filter (fun W => ¬Disjoint W B), ∑ b ∈ B, (if b ∈ W then f W else 0) := by
        refine Finset.sum_le_sum fun W hW => ?_
        obtain ⟨b₀, hb₀W, hb₀B⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hW).2
        have hW0 := hf W (Finset.mem_filter.1 hW).1
        have hnn : ∀ b ∈ B, 0 ≤ (if b ∈ W then f W else 0) := fun b _ => by
          split_ifs <;> [exact hW0; exact le_rfl]
        calc f W = if b₀ ∈ W then f W else 0 := by simp [hb₀W]
          _ ≤ ∑ b ∈ B, (if b ∈ W then f W else 0) := Finset.single_le_sum hnn hb₀B
    _ = ∑ b ∈ B, ∑ W ∈ S₀.filter (fun W => ¬Disjoint W B), (if b ∈ W then f W else 0) :=
        Finset.sum_comm
    _ = ∑ b ∈ B, ∑ W ∈ S₀.filter (fun W => b ∈ W), f W := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.sum_filter (p := fun W => b ∈ W)]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext W; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.not_disjoint_iff.2 ⟨b, h.2, hb⟩⟩, h.2⟩⟩

private def siteChainKernel (Ψ : Interaction ℂ L S) (W W' : Finset L) : ℝ :=
  if ¬Disjoint W' W then 2 * ‖Ψ W‖ else 0

private theorem sum_siteChainKernel_mul (S₀ : Finset (Finset L)) (Ψ : Interaction ℂ L S)
    (W : Finset L) (f : Finset L → ℝ) :
    ∑ W' ∈ S₀, siteChainKernel Ψ W W' * f W' =
      2 * ‖Ψ W‖ * ∑ W' ∈ S₀.filter (fun W' => ¬Disjoint W' W), f W' := by
  simp only [siteChainKernel, ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]

private def siteChain (Λ : Finset L) (Ψ : Interaction ℂ L S) (n : ℕ) (x y : L) : ℝ :=
  ∑ W ∈ Λ.powerset.filter (fun W => y ∈ W),
    (picardStep Λ.powerset (siteChainKernel Ψ))^[n] (fun W => if x ∈ W then ‖Ψ W‖ else 0) W

private theorem siteChain_nonneg (Λ : Finset L) (Ψ : Interaction ℂ L S) (n : ℕ) (x y : L) :
    0 ≤ siteChain Λ Ψ n x y :=
  Finset.sum_nonneg fun W hW =>
    picardStep_iterate_nonneg Λ.powerset (siteChainKernel Ψ)
      (fun _ _ _ _ => by dsimp [siteChainKernel]; split_ifs <;> positivity)
      (fun _ _ => by split_ifs <;> positivity) n W (Finset.mem_filter.1 hW).1

private theorem siteChain_zero (Λ : Finset L) (Ψ : Interaction ℂ L S) (x y : L) :
    siteChain Λ Ψ 0 x y = pairInteractionNormSum Ψ Λ x y := by
  simp only [siteChain, Function.iterate_zero_apply, pairInteractionNormSum_def]
  rw [← Finset.sum_filter (p := fun W => x ∈ W)]
  congr 1; ext W; simp [and_comm, and_left_comm]

private theorem siteChain_succ (Λ : Finset L) (Ψ : Interaction ℂ L S) (n : ℕ) (x y : L) :
    siteChain Λ Ψ (n + 1) x y ≤
      ∑ z ∈ Λ, 2 * pairInteractionNormSum Ψ Λ y z * siteChain Λ Ψ n x z := by
  set S₀ := Λ.powerset
  set bx : Finset L → ℝ := fun W => if x ∈ W then ‖Ψ W‖ else 0
  have hK : ∀ w ∈ S₀, ∀ w' ∈ S₀, 0 ≤ siteChainKernel Ψ w w' := fun _ _ _ _ => by
    dsimp [siteChainKernel]; split_ifs <;> positivity
  have hbx : ∀ w ∈ S₀, 0 ≤ bx w := fun _ _ => by dsimp [bx]; split_ifs <;> positivity
  have hTnn := picardStep_iterate_nonneg S₀ (siteChainKernel Ψ) hK hbx n
  have hTn : ∀ W ∈ S₀, (picardStep S₀ (siteChainKernel Ψ))^[n + 1] bx W ≤
      2 * ‖Ψ W‖ * ∑ z ∈ W, siteChain Λ Ψ n x z := fun W _ => by
    rw [Function.iterate_succ_apply', picardStep, sum_siteChainKernel_mul]
    exact mul_le_mul_of_nonneg_left (sum_disjoint_filter_le S₀ W hTnn) (by positivity)
  calc siteChain Λ Ψ (n + 1) x y
      ≤ ∑ W ∈ S₀.filter (fun W => y ∈ W), 2 * ‖Ψ W‖ * ∑ z ∈ W, siteChain Λ Ψ n x z :=
        Finset.sum_le_sum fun W hW => hTn W (Finset.mem_filter.1 hW).1
    _ = ∑ W ∈ S₀.filter (fun W => y ∈ W),
          ∑ z ∈ Λ, (if z ∈ W then 2 * ‖Ψ W‖ * siteChain Λ Ψ n x z else 0) := by
        refine Finset.sum_congr rfl fun W hW => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter (p := fun z => z ∈ W), Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (Finset.mem_powerset.1 (Finset.mem_filter.1 hW).1)]
    _ = ∑ z ∈ Λ, ∑ W ∈ S₀.filter (fun W => y ∈ W),
          (if z ∈ W then 2 * ‖Ψ W‖ * siteChain Λ Ψ n x z else 0) := Finset.sum_comm
    _ = ∑ z ∈ Λ, 2 * pairInteractionNormSum Ψ Λ y z * siteChain Λ Ψ n x z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_filter (p := fun W => z ∈ W), Finset.filter_filter,
          pairInteractionNormSum_def, Finset.mul_sum, Finset.sum_mul]

private theorem siteChain_eq_zero_of_not_reachable {G : SimpleGraph L} {Λ : Finset L}
    {Ψ : Interaction ℂ L S}
    (hreach : ∀ i ∈ Λ, ∀ j ∈ Λ, ¬G.Reachable i j → pairInteractionNormSum Ψ Λ i j = 0)
    (n : ℕ) {x y : L} (hx : x ∈ Λ) (hy : y ∈ Λ) (hnr : ¬G.Reachable x y) :
    siteChain Λ Ψ n x y = 0 := by
  induction n generalizing y with
  | zero => rw [siteChain_zero, hreach x hx y hy hnr]
  | succ n ih =>
    refine le_antisymm ((siteChain_succ Λ Ψ n x y).trans ?_) (siteChain_nonneg Λ Ψ (n + 1) x y)
    refine (Finset.sum_eq_zero fun z hz => ?_).le
    by_cases hxz : G.Reachable x z
    · rw [hreach y hy z hz (fun hyz => hnr (hxz.trans hyz.symm)), mul_zero, zero_mul]
    · rw [ih hz hxz, mul_zero]

private theorem siteChain_decay_bound {G : SimpleGraph L} {Λ : Finset L} {Ψ : Interaction ℂ L S}
    {μ' : ℝ} (hμ' : 0 ≤ μ')
    (hreach : ∀ i ∈ Λ, ∀ j ∈ Λ, ¬G.Reachable i j → pairInteractionNormSum Ψ Λ i j = 0)
    (n : ℕ) {x : L} (hx : x ∈ Λ) :
    ∑ y ∈ Λ, expWeight (-μ') (G.edist x y) * siteChain Λ Ψ n x y ≤
      decayConstant G Λ Ψ μ' * (2 * decayConstant G Λ Ψ μ') ^ n := by
  set K₀ := decayConstant G Λ Ψ μ'
  have hK₀ : 0 ≤ K₀ := decayConstant_nonneg G Λ Ψ μ'
  induction n with
  | zero =>
    calc _ = siteDecaySum G Λ Ψ μ' x :=
          Finset.sum_congr rfl fun y _ => by rw [siteChain_zero, mul_comm]
      _ ≤ K₀ * (2 * K₀) ^ 0 := by simpa using siteDecaySum_le_decayConstant G Ψ μ' hx
  | succ n ih =>
    calc _ ≤ ∑ y ∈ Λ, expWeight (-μ') (G.edist x y) *
            ∑ z ∈ Λ, 2 * pairInteractionNormSum Ψ Λ y z * siteChain Λ Ψ n x z :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (siteChain_succ Λ Ψ n x y) (expWeight_nonneg _ _)
      _ = ∑ y ∈ Λ, ∑ z ∈ Λ, 2 * (expWeight (-μ') (G.edist x y) *
            pairInteractionNormSum Ψ Λ y z * siteChain Λ Ψ n x z) :=
          Finset.sum_congr rfl fun y _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ y ∈ Λ, ∑ z ∈ Λ, 2 * (expWeight (-μ') (G.edist y z) * pairInteractionNormSum Ψ Λ y z) *
              (expWeight (-μ') (G.edist x z) * siteChain Λ Ψ n x z) := by
          refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => ?_
          by_cases hxz : G.Reachable x z
          · by_cases hyz : G.Reachable y z
            · have htri := expWeight_neg_edist_triangle hμ' hxz hyz
              have hcoeff : 0 ≤ 2 * (pairInteractionNormSum Ψ Λ y z * siteChain Λ Ψ n x z) :=
                mul_nonneg zero_le_two
                  (mul_nonneg (pairInteractionNormSum_nonneg _ _ _ _) (siteChain_nonneg _ _ _ _ _))
              calc _ = expWeight (-μ') (G.edist x y) *
                      (2 * (pairInteractionNormSum Ψ Λ y z * siteChain Λ Ψ n x z)) := by ring
                _ ≤ (expWeight (-μ') (G.edist x z) * expWeight (-μ') (G.edist y z)) *
                      (2 * (pairInteractionNormSum Ψ Λ y z * siteChain Λ Ψ n x z)) :=
                    mul_le_mul_of_nonneg_right htri hcoeff
                _ = _ := by ring
            · rw [hreach y hy z hz hyz]; simp
          · rw [siteChain_eq_zero_of_not_reachable hreach n hx hz hxz]; simp
      _ = ∑ z ∈ Λ, (expWeight (-μ') (G.edist x z) * siteChain Λ Ψ n x z) *
            (2 * siteDecaySum G Λ Ψ μ' z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [siteDecaySum_def, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [pairInteractionNormSum_comm Ψ Λ z y, SimpleGraph.edist_comm]; ring
      _ ≤ (∑ z ∈ Λ, expWeight (-μ') (G.edist x z) * siteChain Λ Ψ n x z) * (2 * K₀) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (siteDecaySum_le_decayConstant G Ψ μ' hz) zero_le_two)
            (mul_nonneg (expWeight_nonneg _ _) (siteChain_nonneg _ _ _ _ _))
      _ ≤ (K₀ * (2 * K₀) ^ n) * (2 * K₀) :=
          mul_le_mul_of_nonneg_right ih (mul_nonneg zero_le_two hK₀)
      _ = K₀ * (2 * K₀) ^ (n + 1) := by rw [pow_succ]; ring

private theorem siteChain_boundary_sum_le {G : SimpleGraph L} {Λ : Finset L}
    {Ψ : Interaction ℂ L S} {μ' : ℝ} (hμ' : 0 ≤ μ')
    (hreach : ∀ i ∈ Λ, ∀ j ∈ Λ, ¬G.Reachable i j → pairInteractionNormSum Ψ Λ i j = 0)
    {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ∑ W ∈ Λ.powerset.filter (fun W => ¬Disjoint W Y),
        (picardStep Λ.powerset (siteChainKernel Ψ))^[n]
          (fun W => if Disjoint X W then 0 else c * ‖Ψ W‖) W ≤
      c * (X.card : ℝ) * expWeight μ' (setEDist G X Y) *
        (decayConstant G Λ Ψ μ' * (2 * decayConstant G Λ Ψ μ') ^ n) := by
  set S₀ := Λ.powerset
  set bx : L → Finset L → ℝ := fun x W => if x ∈ W then ‖Ψ W‖ else 0
  have hK : ∀ W ∈ S₀, ∀ W' ∈ S₀, 0 ≤ siteChainKernel Ψ W W' := fun _ _ _ _ => by
    dsimp [siteChainKernel]; split_ifs <;> positivity
  have ha₀_le : ∀ W ∈ S₀, (if Disjoint X W then 0 else c * ‖Ψ W‖) ≤ c * ∑ x ∈ X, bx x W := by
    intro W _
    by_cases hXW : Disjoint X W
    · simp only [hXW, ↓reduceIte]
      exact mul_nonneg hc (Finset.sum_nonneg fun x _ => by dsimp [bx]; split_ifs <;> positivity)
    · obtain ⟨x₀, hx₀X, hx₀W⟩ := Finset.not_disjoint_iff.1 hXW
      simp only [hXW, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ hc
      have hnn : ∀ x ∈ X, 0 ≤ bx x W := fun x _ => by dsimp [bx]; split_ifs <;> positivity
      calc ‖Ψ W‖ = bx x₀ W := by simp [bx, hx₀W]
        _ ≤ ∑ x ∈ X, bx x W := Finset.single_le_sum hnn hx₀X
  have hTnn : ∀ x, ∀ W ∈ S₀, 0 ≤ (picardStep S₀ (siteChainKernel Ψ))^[n] (bx x) W := fun x =>
    picardStep_iterate_nonneg S₀ (siteChainKernel Ψ) hK
      (fun _ _ => by dsimp [bx]; split_ifs <;> positivity) n
  calc _ ≤ ∑ W ∈ S₀.filter (fun W => ¬Disjoint W Y),
          c * ∑ x ∈ X, (picardStep S₀ (siteChainKernel Ψ))^[n] (bx x) W :=
        Finset.sum_le_sum fun W hW =>
          (picardStep_iterate_mono S₀ (siteChainKernel Ψ) hK ha₀_le n W
            (Finset.mem_filter.1 hW).1).trans_eq
            (picardStep_iterate_smul_sum S₀ (siteChainKernel Ψ) c X bx n W)
    _ = c * ∑ x ∈ X, ∑ W ∈ S₀.filter (fun W => ¬Disjoint W Y),
          (picardStep S₀ (siteChainKernel Ψ))^[n] (bx x) W := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ c * ∑ x ∈ X, ∑ y ∈ Y, siteChain Λ Ψ n x y :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => sum_disjoint_filter_le S₀ Y (hTnn x)) hc
    _ ≤ c * ∑ x ∈ X, (expWeight μ' (setEDist G X Y) *
          (decayConstant G Λ Ψ μ' * (2 * decayConstant G Λ Ψ μ') ^ n)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) hc
        calc ∑ y ∈ Y, siteChain Λ Ψ n x y
            = ∑ y ∈ Y, expWeight μ' (G.edist x y) *
                (expWeight (-μ') (G.edist x y) * siteChain Λ Ψ n x y) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              by_cases hxy : G.Reachable x y
              · rw [← mul_assoc, expWeight_mul_neg,
                  ite_eq_right (SimpleGraph.edist_ne_top_iff_reachable.2 hxy), one_mul]
              · rw [siteChain_eq_zero_of_not_reachable hreach n (hX hx) (hY hy) hxy]; simp
          _ ≤ ∑ y ∈ Y, expWeight μ' (setEDist G X Y) *
                (expWeight (-μ') (G.edist x y) * siteChain Λ Ψ n x y) :=
              Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
                (expWeight_edist_le_expWeight_setEDist G hμ' hx hy)
                (mul_nonneg (expWeight_nonneg _ _) (siteChain_nonneg _ _ _ _ _))
          _ = expWeight μ' (setEDist G X Y) *
                ∑ y ∈ Y, expWeight (-μ') (G.edist x y) * siteChain Λ Ψ n x y :=
              (Finset.mul_sum ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg hY fun _ _ _ =>
                mul_nonneg (expWeight_nonneg _ _) (siteChain_nonneg _ _ _ _ _)).trans
                (siteChain_decay_bound hμ' hreach n (hX hx)))
              (expWeight_nonneg _ _)
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem tsum_siteChain_exp_bound (c d K₀ s : ℝ) (hs : 0 ≤ s) (a : ℕ → ℝ)
    (ha_le : ∀ n, a n ≤ c * d * (K₀ * (2 * K₀) ^ n))
    (hs_sum : Summable fun n : ℕ => (s ^ (n + 1) / ((n + 1)! : ℝ)) * a n) :
    ∑' n : ℕ, (s ^ (n + 1) / ((n + 1)! : ℝ)) * a n ≤
      (c / 2) * d * (Real.exp (2 * K₀ * s) - 1) := by
  have hsum_final : Summable fun n : ℕ => (s ^ (n + 1) / ((n + 1)! : ℝ)) * (K₀ * (2 * K₀) ^ n) :=
    (((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (2 * K₀ * s))).mul_left
      (1 / 2 : ℝ)).congr fun n => by rw [pow_succ']; ring
  have hsum_rhs : Summable fun n : ℕ =>
      (s ^ (n + 1) / ((n + 1)! : ℝ)) * (c * d * (K₀ * (2 * K₀) ^ n)) :=
    (hsum_final.mul_left (c * d)).congr fun n => by ring
  have hexp_tail : ∑' n : ℕ, (2 * K₀ * s) ^ (n + 1) / ((n + 1)! : ℝ) =
      Real.exp (2 * K₀ * s) - 1 := by
    have h1 := (Real.summable_pow_div_factorial (2 * K₀ * s)).tsum_eq_zero_add
    have h2 : Real.exp (2 * K₀ * s) = 1 + ∑' n : ℕ, (2 * K₀ * s) ^ (n + 1) / ((n + 1)! : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; exact h1.trans (by simp)
    linarith
  calc _ ≤ ∑' n : ℕ, (s ^ (n + 1) / ((n + 1)! : ℝ)) * (c * d * (K₀ * (2 * K₀) ^ n)) :=
        Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (ha_le n) (by positivity))
          hs_sum hsum_rhs
    _ = ((c / 2) * d) * ∑' n : ℕ, (2 * K₀ * s) ^ (n + 1) / ((n + 1)! : ℝ) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun n => by rw [pow_succ']; ring
    _ = (c / 2) * d * (Real.exp (2 * K₀ * s) - 1) := by rw [hexp_tail]

private theorem commutator_l2_opNorm_localDynamics_le_left_nonneg {G : SimpleGraph L}
    {Λ : Finset L} (Ψ : Interaction ℂ L S) {μ' : ℝ} (hμ' : 0 ≤ μ')
    (hreachΨ : ∀ i ∈ Λ, ∀ j ∈ Λ, ¬G.Reachable i j → pairInteractionNormSum Ψ Λ i j = 0)
    {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hd : Disjoint X Y) {s : ℝ} (hs : 0 ≤ s)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ) :
    ‖Ψ.localDynamics Λ (Multiplicative.ofAdd s) (inclusion hX O_X) * inclusion hY O_Y -
      inclusion hY O_Y * Ψ.localDynamics Λ (Multiplicative.ofAdd s) (inclusion hX O_X)‖ ≤
      2 * (X.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (2 * decayConstant G Λ Ψ μ' * s) - 1) * expWeight μ' (setEDist G X Y) := by
  let S₀ := Λ.powerset
  let A₀ := inclusion hX O_X
  let a₀ : Finset L → ℝ := fun W => if Disjoint X W then 0 else 2 * ‖O_X‖ * ‖Ψ W‖
  have ha₀ : ∀ W ∈ S₀, 0 ≤ a₀ W := fun W _ => by dsimp [a₀]; split_ifs <;> positivity
  have hK : ∀ W ∈ S₀, ∀ W' ∈ S₀, 0 ≤ siteChainKernel Ψ W W' := fun _ _ _ _ => by
    dsimp [siteChainKernel]; split_ifs <;> positivity
  have hM : ∀ W ∈ S₀, ∀ r ≥ 0, termCommNorm Ψ Λ A₀ W r ≤ 2 * ‖O_X‖ * ‖Ψ W‖ := fun W hW r _ => by
    have hWΛ : W ⊆ Λ := Finset.mem_powerset.1 hW
    simp only [termCommNorm, localTerm, dite_eq_left_of_eq_true (eq_true hWΛ)]
    refine (norm_commutator_le _ _).trans ?_
    rw [l2_opNorm_localDynamics, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (l2_opNorm_inclusion_le hX O_X) (l2_opNorm_inclusion_le hWΛ (Ψ W))
        (norm_nonneg _) (norm_nonneg _)) zero_le_two
  have hineq : ∀ W ∈ S₀, ∀ r ≥ 0, termCommNorm Ψ Λ A₀ W r ≤
      a₀ W + ∑ W' ∈ S₀, siteChainKernel Ψ W W' * ∫ q in (0 : ℝ)..r, termCommNorm Ψ Λ A₀ W' q :=
    fun W hW r hr => by
      have hWΛ : W ⊆ Λ := Finset.mem_powerset.1 hW
      have hcomm := commutator_localDynamics_integral_ineq Ψ Λ A₀ hWΛ (Ψ W) hr
      have hbase : ‖A₀ * inclusion hWΛ (Ψ W) - inclusion hWΛ (Ψ W) * A₀‖ ≤ a₀ W := by
        by_cases hXW : Disjoint X W
        · simp [a₀, hXW, A₀, sub_eq_zero.2 (commute_inclusion_inclusion hX hWΛ hXW O_X (Ψ W)).eq]
        · simp only [a₀, hXW, ↓reduceIte]
          refine (norm_commutator_le _ _).trans ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (l2_opNorm_inclusion_le hX O_X) (l2_opNorm_inclusion_le hWΛ (Ψ W))
              (norm_nonneg _) (norm_nonneg _)) zero_le_two
      have hueq : termCommNorm Ψ Λ A₀ W r = ‖Ψ.localDynamics Λ (Multiplicative.ofAdd r) A₀ *
          inclusion hWΛ (Ψ W) - inclusion hWΛ (Ψ W) *
          Ψ.localDynamics Λ (Multiplicative.ofAdd r) A₀‖ := by
        simp [termCommNorm, localTerm, hWΛ]
      rw [hueq, sum_siteChainKernel_mul]
      exact hcomm.trans (add_le_add_left hbase _)
  have hpic := picard_integral_series_le S₀ (termCommNorm Ψ Λ A₀) a₀
    (fun W => 2 * ‖O_X‖ * ‖Ψ W‖) (siteChainKernel Ψ)
    (fun W _ => continuous_termCommNorm Ψ Λ A₀ W) ha₀ (fun _ _ => by positivity) hM hK hineq s hs
  have hY_ineq := commutator_localDynamics_integral_ineq Ψ Λ A₀ hY O_Y hs
  rw [sub_eq_zero.2 (commute_inclusion_inclusion hX hY hd O_X O_Y).eq, norm_zero, zero_add]
    at hY_ineq
  let b_n : ℕ → ℝ := fun n => ∑ W ∈ S₀.filter (fun W => ¬Disjoint W Y),
    (picardStep S₀ (siteChainKernel Ψ))^[n] a₀ W
  have hb_le : ∀ n, b_n n ≤ (2 * ‖O_X‖ * (X.card : ℝ)) * expWeight μ' (setEDist G X Y) *
      (decayConstant G Λ Ψ μ' * (2 * decayConstant G Λ Ψ μ') ^ n) :=
    siteChain_boundary_sum_le hμ' hreachΨ hX hY (2 * ‖O_X‖) (by positivity)
  have hsum_lhs : Summable fun n : ℕ => (s ^ (n + 1) / ((n + 1)! : ℝ)) * b_n n := by
    have heq : (fun n : ℕ => (s ^ (n + 1) / ((n + 1)! : ℝ)) * b_n n) =
        fun n : ℕ => ∑ W ∈ S₀.filter (fun W => ¬Disjoint W Y),
          (s ^ (n + 1) / ((n + 1)! : ℝ)) * (picardStep S₀ (siteChainKernel Ψ))^[n] a₀ W := by
      ext n; rw [Finset.mul_sum]
    rw [heq]
    exact summable_sum fun W hW => hpic.1 W (Finset.mem_filter.1 hW).1
  have htsum_bound := tsum_siteChain_exp_bound (2 * ‖O_X‖ * (X.card : ℝ))
    (expWeight μ' (setEDist G X Y)) (decayConstant G Λ Ψ μ') s hs b_n hb_le hsum_lhs
  calc _ ≤ 2 * ‖O_Y‖ * ∑ W ∈ S₀.filter (fun W => ¬Disjoint W Y),
          ∫ q in (0 : ℝ)..s, termCommNorm Ψ Λ A₀ W q := hY_ineq
    _ ≤ 2 * ‖O_Y‖ * ∑ W ∈ S₀.filter (fun W => ¬Disjoint W Y),
          ∑' n : ℕ, (s ^ (n + 1) / ((n + 1)! : ℝ)) *
            (picardStep S₀ (siteChainKernel Ψ))^[n] a₀ W :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun W hW => hpic.2 W (Finset.mem_filter.1 hW).1) (by positivity)
    _ = 2 * ‖O_Y‖ * ∑' n : ℕ, (s ^ (n + 1) / ((n + 1)! : ℝ)) * b_n n := by
        rw [(Summable.tsum_finsetSum fun W hW => hpic.1 W (Finset.mem_filter.1 hW).1).symm]
        congr 1; exact tsum_congr fun n => (Finset.mul_sum ..).symm
    _ ≤ 2 * ‖O_Y‖ * ((2 * ‖O_X‖ * (X.card : ℝ)) / 2 * expWeight μ' (setEDist G X Y) *
          (Real.exp (2 * decayConstant G Λ Ψ μ' * s) - 1)) :=
        mul_le_mul_of_nonneg_left htsum_bound (by positivity)
    _ = 2 * (X.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
          (Real.exp (2 * decayConstant G Λ Ψ μ' * s) - 1) * expWeight μ' (setEDist G X Y) := by
        ring

private theorem commutator_l2_opNorm_localDynamics_le_left {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {μ' : ℝ} (hμ' : 0 ≤ μ')
    (hreach : ∀ i ∈ Λ, ∀ j ∈ Λ, ¬G.Reachable i j → pairInteractionNormSum Φ Λ i j = 0)
    {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hd : Disjoint X Y) (t : ℝ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
      inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
      2 * (X.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (2 * decayConstant G Λ Φ μ' * |t|) - 1) * expWeight μ' (setEDist G X Y) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact commutator_l2_opNorm_localDynamics_le_left_nonneg Φ hμ' hreach hX hY hd ht O_X O_Y
  · rw [abs_of_neg (lt_of_not_ge ht), ← localDynamics_negInteraction Φ Λ t (inclusion hX O_X)]
    have hr : ∀ i ∈ Λ, ∀ j ∈ Λ, ¬G.Reachable i j →
        pairInteractionNormSum (negInteraction Φ) Λ i j = 0 := fun i hi j hj hnr => by
      rw [pairInteractionNormSum_negInteraction]; exact hreach i hi j hj hnr
    simpa only [decayConstant_negInteraction] using
      commutator_l2_opNorm_localDynamics_le_left_nonneg (negInteraction Φ) hμ' hr hX hY hd
        (neg_nonneg.2 (le_of_not_ge ht)) O_X O_Y

/-- **Unconditional Lieb--Robinson bound in terms of `decayConstant`.** For any finite region `Λ`
of a graph `G`, rate `μ' ≥ 0` such that interactions in `Λ` vanish across disconnected components,
and disjoint `X, Y ⊆ Λ`, `[τ_t(O_X), O_Y]` is bounded with velocity `2 * decayConstant G Λ Φ μ'`. -/
theorem commutator_l2_opNorm_localDynamics_le_of_decayConstant {G : SimpleGraph L}
    {Λ : Finset L} {Φ : Interaction ℂ L S} {μ' : ℝ} (hμ' : 0 ≤ μ')
    (hreach : ∀ i ∈ Λ, ∀ j ∈ Λ, ¬G.Reachable i j → pairInteractionNormSum Φ Λ i j = 0)
    {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hd : Disjoint X Y) (t : ℝ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
      inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
      2 * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (2 * decayConstant G Λ Φ μ' * |t|) - 1) * expWeight μ' (setEDist G X Y) := by
  have hL := commutator_l2_opNorm_localDynamics_le_left hμ' hreach hX hY hd t O_X O_Y
  have hR_raw := commutator_l2_opNorm_localDynamics_le_left hμ' hreach hY hX hd.symm (-t) O_Y O_X
  have hR_eq :
      ‖Φ.localDynamics Λ (Multiplicative.ofAdd (-t)) (inclusion hY O_Y) * inclusion hX O_X -
        inclusion hX O_X * Φ.localDynamics Λ (Multiplicative.ofAdd (-t)) (inclusion hY O_Y)‖ =
      ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
        inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ := by
    have hact := (StarAlgEquiv.norm_map ((Φ.localDynamics Λ) (Multiplicative.ofAdd t))
      (Φ.localDynamics Λ (Multiplicative.ofAdd (-t)) (inclusion hY O_Y) * inclusion hX O_X -
        inclusion hX O_X * Φ.localDynamics Λ (Multiplicative.ofAdd (-t)) (inclusion hY O_Y))).symm
    have hinv : (Φ.localDynamics Λ) (Multiplicative.ofAdd t)
        (Φ.localDynamics Λ (Multiplicative.ofAdd (-t)) (inclusion hY O_Y) * inclusion hX O_X -
          inclusion hX O_X * Φ.localDynamics Λ (Multiplicative.ofAdd (-t)) (inclusion hY O_Y)) =
        -(Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
          inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)) := by
      simp only [map_sub, map_mul, ← TauCeti.CStarAction.mul_apply, ← ofAdd_add, add_neg_cancel,
        ofAdd_zero, TauCeti.CStarAction.one_apply, neg_sub]
    rw [hact, hinv, norm_neg]
  rw [hR_eq, abs_neg, setEDist_comm] at hR_raw
  have hR : ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
        inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
      2 * (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (2 * decayConstant G Λ Φ μ' * |t|) - 1) * expWeight μ' (setEDist G X Y) :=
    hR_raw.trans_eq (by ring)
  rcases le_total (X.card : ℝ) (Y.card : ℝ) with hXY | hYX
  · simpa [min_eq_left hXY] using hL
  · simpa [min_eq_right hYX] using hR

theorem liebRobinsonBound_of_decayConstant {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {μ' : ℝ} (hμ' : 0 ≤ μ')
    (hreach : ∀ i ∈ Λ, ∀ j ∈ Λ, ¬G.Reachable i j → pairInteractionNormSum Φ Λ i j = 0) :
    LiebRobinsonBound G Λ Φ 2 (2 * decayConstant G Λ Φ μ') μ' :=
  ⟨by norm_num, mul_nonneg zero_le_two (decayConstant_nonneg G Λ Φ μ'), hμ',
    fun hX hY hd t O_X O_Y =>
      commutator_l2_opNorm_localDynamics_le_of_decayConstant hμ' hreach hX hY hd t O_X O_Y⟩

private theorem commutator_l2_opNorm_localDynamics_mono_vel {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {J₀ μ μ' K : ℝ} (hdec : HasExpDecay G Λ Φ J₀ μ)
    (hμ'0 : 0 ≤ μ') (hK : decayConstant G Λ Φ μ' ≤ K)
    {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hd : Disjoint X Y) (t : ℝ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
      inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
      2 * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (2 * K * |t|) - 1) * expWeight μ' (setEDist G X Y) := by
  refine (commutator_l2_opNorm_localDynamics_le_of_decayConstant hμ'0
    (fun i hi j hj hnr => hdec.pairInteractionNormSum_eq_zero_of_not_reachable hi hj hnr)
    hX hY hd t O_X O_Y).trans ?_
  have hcoeff : 0 ≤ 2 * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ := by positivity
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1) hcoeff) (expWeight_nonneg _ _)
  have habs : 0 ≤ |t| := abs_nonneg t; nlinarith

/-- **Unconditional Lieb--Robinson bound under exponential interaction decay.** Given
`HasExpDecay G Λ Φ J₀ μ` and `0 ≤ μ' ≤ μ`, the local dynamics satisfies a Lieb--Robinson bound
with prefactor `2`, velocity `2 * J₀ * Λ.card`, and spatial decay rate `μ'`. -/
theorem commutator_l2_opNorm_localDynamics_le {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {J₀ μ μ' : ℝ} (hdec : HasExpDecay G Λ Φ J₀ μ)
    (hμ'0 : 0 ≤ μ') (hμ' : μ' ≤ μ) {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hd : Disjoint X Y) (t : ℝ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
      inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
      2 * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (2 * J₀ * (Λ.card : ℝ) * |t|) - 1) * expWeight μ' (setEDist G X Y) := by
  simpa only [mul_assoc] using commutator_l2_opNorm_localDynamics_mono_vel hdec hμ'0
    (decayConstant_le_of_hasExpDecay hdec hμ') hX hY hd t O_X O_Y

theorem liebRobinsonBound_of_hasExpDecay {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {J₀ μ μ' : ℝ} (hdec : HasExpDecay G Λ Φ J₀ μ)
    (hμ'0 : 0 ≤ μ') (hμ' : μ' ≤ μ) :
    LiebRobinsonBound G Λ Φ 2 (2 * J₀ * (Λ.card : ℝ)) μ' :=
  ⟨by norm_num, mul_nonneg (mul_nonneg zero_le_two hdec.nonneg_J₀) (Nat.cast_nonneg _), hμ'0,
    fun hX hY hd t O_X O_Y =>
      commutator_l2_opNorm_localDynamics_le hdec hμ'0 hμ' hX hY hd t O_X O_Y⟩

/-- **Volume-independent Lieb--Robinson bound under polynomial shell growth.** Given
`HasExpDecay G Λ Φ J₀ μ`, polynomial shell growth `HasPolynomialGrowthOn G Λ γ d`, and
`0 ≤ μ' < μ`, the local dynamics satisfies a Lieb--Robinson bound with `Λ`-independent velocity
`2 * expDecaySiteBound J₀ μ μ' γ d`. -/
theorem commutator_l2_opNorm_localDynamics_le_of_polynomialGrowth {G : SimpleGraph L}
    {Λ : Finset L} {Φ : Interaction ℂ L S} {J₀ μ μ' γ : ℝ} {d : ℕ}
    (hdec : HasExpDecay G Λ Φ J₀ μ) (hgrow : HasPolynomialGrowthOn G Λ γ d)
    (hμ'0 : 0 ≤ μ') (hμ' : μ' < μ) {X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hd : Disjoint X Y) (t : ℝ)
    (O_X : Matrix (X → S) (X → S) ℂ) (O_Y : Matrix (Y → S) (Y → S) ℂ) :
    ‖Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X) * inclusion hY O_Y -
      inclusion hY O_Y * Φ.localDynamics Λ (Multiplicative.ofAdd t) (inclusion hX O_X)‖ ≤
      2 * min (X.card : ℝ) (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (2 * expDecaySiteBound J₀ μ μ' γ d * |t|) - 1) *
        expWeight μ' (setEDist G X Y) :=
  commutator_l2_opNorm_localDynamics_mono_vel hdec hμ'0
    (decayConstant_le_expDecaySiteBound hdec hgrow hμ') hX hY hd t O_X O_Y

theorem liebRobinsonBound_of_polynomialGrowth {G : SimpleGraph L} {Λ : Finset L}
    {Φ : Interaction ℂ L S} {J₀ μ μ' γ : ℝ} {d : ℕ}
    (hdec : HasExpDecay G Λ Φ J₀ μ) (hgrow : HasPolynomialGrowthOn G Λ γ d)
    (hμ'0 : 0 ≤ μ') (hμ' : μ' < μ) :
    LiebRobinsonBound G Λ Φ 2 (2 * expDecaySiteBound J₀ μ μ' γ d) μ' :=
  ⟨by norm_num, mul_nonneg zero_le_two (expDecaySiteBound_nonneg hdec.nonneg_J₀ hμ' hgrow.1), hμ'0,
    fun hX hY hd t O_X O_Y =>
      commutator_l2_opNorm_localDynamics_le_of_polynomialGrowth hdec hgrow hμ'0 hμ'
        hX hY hd t O_X O_Y⟩

end LiebRobinson

end QuantumSpin
