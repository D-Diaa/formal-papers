module

public import PaperLib.Computability.Circuit.MultiOutput
public import PaperLib.Optimization.GameTheory.PolymatrixGame

import PaperLib.Optimization.GameTheory.NashEquilibrium
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Circuits, Approximate Polymatrix Equilibria, and Boolean Compilation

Connects `BooleanCircuit.MultiCircuit`, generalized arithmetic/comparator circuits
(`GameTheory.GenCircuit`), and binary polymatrix games (`GameTheory.PolymatrixGame`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Approximate polymatrix Nash & binary clamping**:
   `GameTheory.PolymatrixGame.IsApproxMixedNash`, `GameTheory.binaryMixedProfile`, exact affine
   payoff formulas, and symmetric `ε`-best-response clamping bounds.
2. **Generalized circuits & polymatrix gadget soundness**:
   `GameTheory.clamp01`, `GameTheory.GenGate`, `GameTheory.GenCircuit`,
   `GameTheory.GenGate.SatisfiesApprox`, `GameTheory.IsApproxGenCircuitSolution`,
   `GameTheory.genCircuitBipartiteGraph`, `GameTheory.genCircuitPolymatrixGame`, unconditional
   soundness (`GameTheory.genCircuitPolymatrixGame_sound`), Nash existence
   (`GameTheory.PolymatrixGame.exists_isMixedNash`), and exact circuit solvability
   (`GameTheory.exists_exact_genCircuitSolution`).
3. **Boolean multi-output circuit compilation & witnesses**:
   `GameTheory.boolToReal`, `GameTheory.multiCircuitToGenCircuit`,
   `GameTheory.multiCircuitEvalGenCircuit`, exact compilation soundness and existence
   (`GameTheory.multiCircuitToGenCircuit_exact`), concrete comparator circuit
   `GameTheory.witnessGenCircuit` (with `M = 4` positive and `M = 0`, `M = 1` sharpness witnesses),
   and `GameTheory.twoBitPathSuccCircuit`.

## Main declarations

* `GameTheory.PolymatrixGame.IsApproxMixedNash`, `GameTheory.binaryMixedProfile`,
  `GameTheory.PolymatrixGame.binaryMixedProfile_ge_of_pureActionReward_sub_gt`,
  `GameTheory.PolymatrixGame.binaryMixedProfile_le_of_pureActionReward_sub_lt`.
* `GameTheory.clamp01`, `GameTheory.GenGate`, `GameTheory.GenCircuit`,
  `GameTheory.IsApproxGenCircuitSolution`, `GameTheory.genCircuitPolymatrixGame`,
  `GameTheory.genCircuitPolymatrixGame_sound`, `GameTheory.PolymatrixGame.exists_isMixedNash`,
  `GameTheory.exists_exact_genCircuitSolution`.
* `GameTheory.multiCircuitToGenCircuit`, `GameTheory.multiCircuitEvalGenCircuit`,
  `GameTheory.multiCircuitToGenCircuit_exact`, `GameTheory.witnessGenCircuit`,
  `GameTheory.exists_witnessGenCircuit_polymatrix_nash`,
  `GameTheory.not_genCircuitPolymatrixGame_sound_zero`,
  `GameTheory.exists_approxNash_violating_cmp_of_large_eps`, `GameTheory.twoBitPathSuccCircuit`,
  `GameTheory.twoBitPathSuccCircuit_eval`, `GameTheory.exists_twoBitPath_genCircuit_solution`.
-/

public section

open scoped BigOperators
open Matrix ProbabilityTheory

namespace GameTheory

/-! ### Section 1: Approximate Polymatrix Nash Equilibria and Binary Parameterization -/

namespace PolymatrixGame

section

variable {V : Type*} [Fintype V] {S : V → Type*} [∀ k, Fintype (S k)]

/-- Strategy profile `x` is an `ε`-approximate mixed Nash equilibrium of `Γ`. -/
@[expose] def IsApproxMixedNash (Γ : PolymatrixGame V S) (ε : ℝ) (x : ∀ k, S k → ℝ) : Prop :=
  (∀ k, IsProbDist (x k)) ∧ ∀ k i, Γ.pureActionReward k x i ≤ Γ.mixedPayoff k x + ε

/-- Definitional expansion of `PolymatrixGame.IsApproxMixedNash`. -/
theorem isApproxMixedNash_def (Γ : PolymatrixGame V S) (ε : ℝ) (x : ∀ k, S k → ℝ) :
    Γ.IsApproxMixedNash ε x =
      ((∀ k, IsProbDist (x k)) ∧ ∀ k i, Γ.pureActionReward k x i ≤ Γ.mixedPayoff k x + ε) := rfl

/-- Characterization of `PolymatrixGame.IsApproxMixedNash`. -/
theorem isApproxMixedNash_iff {Γ : PolymatrixGame V S} {ε : ℝ}
    {x : ∀ k, S k → ℝ} : Γ.IsApproxMixedNash ε x ↔
      (∀ k, IsProbDist (x k)) ∧ ∀ k i, Γ.pureActionReward k x i ≤ Γ.mixedPayoff k x + ε := Iff.rfl

/-- Monotonicity of `IsApproxMixedNash` in the approximation tolerance `ε`. -/
theorem IsApproxMixedNash.mono {Γ : PolymatrixGame V S} {ε₁ ε₂ : ℝ} {x : ∀ k, S k → ℝ}
    (h : Γ.IsApproxMixedNash ε₁ x) (hε : ε₁ ≤ ε₂) : Γ.IsApproxMixedNash ε₂ x :=
  ⟨h.1, fun k i ↦ (h.2 k i).trans (add_le_add_right hε _)⟩

/-- `0`-approximate mixed Nash equilibrium coincides with exact `IsMixedNash`. -/
theorem isApproxMixedNash_zero_iff [DecidableEq V] {Γ : PolymatrixGame V S} {x : ∀ k, S k → ℝ} :
    Γ.IsApproxMixedNash 0 x ↔ Γ.IsMixedNash x := by
  rw [isApproxMixedNash_iff, isMixedNash_iff_pure]; simp only [add_zero]

/-- Mixed-deviation characterization of `PolymatrixGame.IsApproxMixedNash`. -/
theorem isApproxMixedNash_iff_mixed [DecidableEq V] {Γ : PolymatrixGame V S} {ε : ℝ}
    {x : ∀ k, S k → ℝ} : Γ.IsApproxMixedNash ε x ↔ (∀ k, IsProbDist (x k)) ∧
      ∀ k (y : S k → ℝ), IsProbDist y →
        Γ.mixedPayoff k (Function.update x k y) ≤ Γ.mixedPayoff k x + ε := by
  classical
  rw [isApproxMixedNash_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k y hy ↦ ?_, fun h k i ↦ ?_⟩
  · rw [mixedPayoff_update_eq_dotProduct]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h k i) (hy.nonneg i)).trans_eq
      (by rw [← Finset.sum_mul, hy.sum_eq_one, one_mul])
  · simpa only [mixedPayoff_update_single] using h k (Pi.single i 1) (isProbDist_pi_single i)

/-- Whenever `V` is nonempty, any `ε`-approximate mixed Nash equilibrium requires `0 ≤ ε`. -/
theorem IsApproxMixedNash.nonneg_of_nonempty [Nonempty V] {Γ : PolymatrixGame V S} {ε : ℝ}
    {x : ∀ k, S k → ℝ} (h : Γ.IsApproxMixedNash ε x) : 0 ≤ ε := by
  obtain ⟨k⟩ := ‹Nonempty V›
  have hmp : Γ.mixedPayoff k x = ∑ i, x k i * Γ.pureActionReward k x i :=
    Γ.mixedPayoff_eq_dotProduct_pureActionReward k x
  have hw : ∑ i, x k i * Γ.pureActionReward k x i ≤ ∑ i, x k i * (Γ.mixedPayoff k x + ε) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h.2 k i) ((h.1 k).nonneg i)
  rw [← hmp, ← Finset.sum_mul, (h.1 k).sum_eq_one, one_mul] at hw; linarith

end
end PolymatrixGame

/-- Binary mixed-strategy profile on `V` parameterized by action-`0` probabilities `p : V → ℝ`. -/
@[expose] def binaryMixedProfile {V : Type*} (p : V → ℝ) : ∀ _ : V, Fin 2 → ℝ :=
  fun v i ↦ if i = 0 then p v else 1 - p v

/-- Definitional expansion of `binaryMixedProfile`. -/
theorem binaryMixedProfile_def {V : Type*} (p : V → ℝ) :
    binaryMixedProfile p = fun v i ↦ if i = 0 then p v else 1 - p v := rfl

/-- Pointwise evaluation of `binaryMixedProfile`. -/
theorem binaryMixedProfile_apply {V : Type*} (p : V → ℝ) (v : V) (i : Fin 2) :
    binaryMixedProfile p v i = if i = 0 then p v else 1 - p v := rfl

/-- Action-`0` probability of `binaryMixedProfile p v`. -/
@[simp, grind =] theorem binaryMixedProfile_zero {V : Type*} (p : V → ℝ) (v : V) :
    binaryMixedProfile p v 0 = p v := rfl

/-- Action-`1` probability of `binaryMixedProfile p v`. -/
@[simp, grind =] theorem binaryMixedProfile_one {V : Type*} (p : V → ℝ) (v : V) :
    binaryMixedProfile p v 1 = 1 - p v := rfl

/-- `binaryMixedProfile p v` equals `ProbabilityTheory.binaryPrior (p v)`. -/
theorem binaryMixedProfile_eq_binaryPrior {V : Type*} (p : V → ℝ) (v : V) :
    binaryMixedProfile p v = binaryPrior (p v) := rfl

/-- `binaryMixedProfile p` is a valid profile of probability distributions iff `0 ≤ p v ≤ 1` for
all `v`. -/
theorem isProbDist_binaryMixedProfile_iff {V : Type*} {p : V → ℝ} :
    (∀ v, IsProbDist (binaryMixedProfile p v)) ↔ ∀ v, 0 ≤ p v ∧ p v ≤ 1 := by
  simp only [binaryMixedProfile_eq_binaryPrior, isProbDist_binaryPrior_iff]

/-- Every valid binary mixed profile equals `binaryMixedProfile` applied to action-`0` weights. -/
theorem eq_binaryMixedProfile_of_isProbDist {V : Type*} {x : ∀ _ : V, Fin 2 → ℝ}
    (hx : ∀ v, IsProbDist (x v)) : x = binaryMixedProfile (fun v ↦ x v 0) := by
  ext v i; fin_cases i
  · rfl
  · have hsum := (hx v).sum_eq_one; rw [Fin.sum_univ_two] at hsum
    rw [Fin.mk_one, binaryMixedProfile_one]; linarith

namespace PolymatrixGame
variable {V : Type*} [Fintype V]

/-- Exact affine formula for `pureActionReward v (binaryMixedProfile p) 0 - ... 1`. -/
theorem pureActionReward_binaryMixedProfile_sub (Γ : PolymatrixGame V (fun _ ↦ Fin 2))
    [DecidableRel Γ.graph.Adj] (p : V → ℝ) (v : V) :
    Γ.pureActionReward v (binaryMixedProfile p) 0 -
        Γ.pureActionReward v (binaryMixedProfile p) 1 =
      ∑ w with Γ.graph.Adj v w,
        ((Γ.payoffMatrix v w 0 0 - Γ.payoffMatrix v w 1 0) * p w +
          (Γ.payoffMatrix v w 0 1 - Γ.payoffMatrix v w 1 1) * (1 - p w)) := by
  rw [pureActionReward_eq_sum, pureActionReward_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Fin.sum_univ_two, Fin.isValue, binaryMixedProfile_zero, binaryMixedProfile_one]; ring

/-- Expected mixed payoff of player `v` at `binaryMixedProfile p`. -/
theorem mixedPayoff_binaryMixedProfile (Γ : PolymatrixGame V (fun _ ↦ Fin 2))
    (p : V → ℝ) (v : V) : Γ.mixedPayoff v (binaryMixedProfile p) =
      p v * Γ.pureActionReward v (binaryMixedProfile p) 0 +
        (1 - p v) * Γ.pureActionReward v (binaryMixedProfile p) 1 := by
  rw [mixedPayoff_eq_dotProduct_pureActionReward, dotProduct, Fin.sum_univ_two]
  simp only [Fin.isValue, binaryMixedProfile_zero, binaryMixedProfile_one]
end PolymatrixGame

private lemma le_of_binary_approx_bestResponse {p R₀ R₁ ε Δ : ℝ} (hp1 : p ≤ 1)
    (hbr : R₀ ≤ p * R₀ + (1 - p) * R₁ + ε) (hΔ_pos : 0 < Δ) (hΔ : Δ ≤ R₀ - R₁) :
    1 - ε / Δ ≤ p := by
  have := mul_le_mul_of_nonneg_left hΔ (sub_nonneg.mpr hp1)
  have : 1 - p ≤ ε / Δ := (le_div_iff₀ hΔ_pos).mpr
    (by linarith [show (1 - p) * (R₀ - R₁) = R₀ - (p * R₀ + (1 - p) * R₁) by ring])
  linarith

private lemma le_of_binary_approx_bestResponse_neg {p R₀ R₁ ε Δ : ℝ} (hp0 : 0 ≤ p)
    (hbr : R₁ ≤ p * R₀ + (1 - p) * R₁ + ε) (hΔ_pos : 0 < Δ) (hΔ : Δ ≤ R₁ - R₀) :
    p ≤ ε / Δ := by
  have := mul_le_mul_of_nonneg_left hΔ hp0
  exact (le_div_iff₀ hΔ_pos).mpr
    (by linarith [show p * (R₁ - R₀) = R₁ - (p * R₀ + (1 - p) * R₁) by ring])

namespace PolymatrixGame

variable {V : Type*} [Fintype V]

/-- **Fundamental `ε`-best-response clamping lemma (upper action favored)**. -/
theorem binaryMixedProfile_ge_of_pureActionReward_sub_gt
    {Γ : PolymatrixGame V (fun _ ↦ Fin 2)} {ε Δ : ℝ} {p : V → ℝ} {v : V}
    (hNash : Γ.IsApproxMixedNash ε (binaryMixedProfile p)) (hΔ_pos : 0 < Δ)
    (hΔ : Δ < Γ.pureActionReward v (binaryMixedProfile p) 0 -
      Γ.pureActionReward v (binaryMixedProfile p) 1) : 1 - ε / Δ ≤ p v :=
  le_of_binary_approx_bestResponse (isProbDist_binaryMixedProfile_iff.mp hNash.1 v).2
    (by simpa [mixedPayoff_binaryMixedProfile] using hNash.2 v 0) hΔ_pos hΔ.le

/-- When `ε < Δ`, clamping forces `0 < p v`. -/
theorem binaryMixedProfile_pos_of_pureActionReward_sub_gt
    {Γ : PolymatrixGame V (fun _ ↦ Fin 2)} {ε Δ : ℝ} {p : V → ℝ} {v : V}
    (hNash : Γ.IsApproxMixedNash ε (binaryMixedProfile p)) (hΔ_pos : 0 < Δ) (hε : ε < Δ)
    (hΔ : Δ < Γ.pureActionReward v (binaryMixedProfile p) 0 -
      Γ.pureActionReward v (binaryMixedProfile p) 1) : 0 < p v := by
  linarith [binaryMixedProfile_ge_of_pureActionReward_sub_gt hNash hΔ_pos hΔ,
    (div_lt_one hΔ_pos).mpr hε]

/-- At `ε = 0`, strict reward advantage for action `0` forces `p v = 1`. -/
theorem binaryMixedProfile_eq_one_of_pureActionReward_sub_gt
    {Γ : PolymatrixGame V (fun _ ↦ Fin 2)} {Δ : ℝ} {p : V → ℝ} {v : V}
    (hNash : Γ.IsApproxMixedNash 0 (binaryMixedProfile p)) (hΔ_pos : 0 < Δ)
    (hΔ : Δ < Γ.pureActionReward v (binaryMixedProfile p) 0 -
      Γ.pureActionReward v (binaryMixedProfile p) 1) : p v = 1 :=
  le_antisymm (isProbDist_binaryMixedProfile_iff.mp hNash.1 v).2
    (by simpa using binaryMixedProfile_ge_of_pureActionReward_sub_gt hNash hΔ_pos hΔ)

/-- **Symmetric `ε`-best-response clamping lemma (lower action favored)**. -/
theorem binaryMixedProfile_le_of_pureActionReward_sub_lt
    {Γ : PolymatrixGame V (fun _ ↦ Fin 2)} {ε Δ : ℝ} {p : V → ℝ} {v : V}
    (hNash : Γ.IsApproxMixedNash ε (binaryMixedProfile p)) (hΔ_pos : 0 < Δ)
    (hΔ : Γ.pureActionReward v (binaryMixedProfile p) 0 -
      Γ.pureActionReward v (binaryMixedProfile p) 1 < -Δ) : p v ≤ ε / Δ :=
  le_of_binary_approx_bestResponse_neg (isProbDist_binaryMixedProfile_iff.mp hNash.1 v).1
    (by simpa [mixedPayoff_binaryMixedProfile] using hNash.2 v 1) hΔ_pos (by linarith)

/-- When `ε < Δ`, symmetric clamping forces `p v < 1`. -/
theorem binaryMixedProfile_lt_one_of_pureActionReward_sub_lt
    {Γ : PolymatrixGame V (fun _ ↦ Fin 2)} {ε Δ : ℝ} {p : V → ℝ} {v : V}
    (hNash : Γ.IsApproxMixedNash ε (binaryMixedProfile p)) (hΔ_pos : 0 < Δ) (hε : ε < Δ)
    (hΔ : Γ.pureActionReward v (binaryMixedProfile p) 0 -
      Γ.pureActionReward v (binaryMixedProfile p) 1 < -Δ) : p v < 1 := by
  linarith [binaryMixedProfile_le_of_pureActionReward_sub_lt hNash hΔ_pos hΔ,
    (div_lt_one hΔ_pos).mpr hε]

/-- At `ε = 0`, strict reward advantage for action `1` forces `p v = 0`. -/
theorem binaryMixedProfile_eq_zero_of_pureActionReward_sub_lt
    {Γ : PolymatrixGame V (fun _ ↦ Fin 2)} {Δ : ℝ} {p : V → ℝ} {v : V}
    (hNash : Γ.IsApproxMixedNash 0 (binaryMixedProfile p)) (hΔ_pos : 0 < Δ)
    (hΔ : Γ.pureActionReward v (binaryMixedProfile p) 0 -
      Γ.pureActionReward v (binaryMixedProfile p) 1 < -Δ) : p v = 0 :=
  le_antisymm (by simpa using binaryMixedProfile_le_of_pureActionReward_sub_lt hNash hΔ_pos hΔ)
    (isProbDist_binaryMixedProfile_iff.mp hNash.1 v).1

end PolymatrixGame

/-! ### Section 2: Generalized Circuits and Polymatrix Gadget Soundness -/

/-- Clamps a real number `x` to `[0, 1]`. -/
@[expose] def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Definitional expansion of `clamp01`. -/
theorem clamp01_def (x : ℝ) : clamp01 x = max 0 (min 1 x) := rfl

/-- Evaluation equation for `clamp01`. -/
@[simp, grind =] theorem clamp01_apply (x : ℝ) : clamp01 x = max 0 (min 1 x) := rfl

/-- `clamp01 x` is always nonnegative. -/
theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left 0 _

/-- `clamp01 x` never exceeds `1`. -/
theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left 1 x)

/-- `clamp01` acts as the identity on `[0, 1]`. -/
theorem clamp01_of_nonneg_of_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  simp only [clamp01_apply, min_eq_right h1, max_eq_right h0]

/-- Strictly positive clamped value implies `clamp01 x ≤ x`. -/
theorem clamp01_le_of_pos {x : ℝ} (h : 0 < clamp01 x) : clamp01 x ≤ x := by
  rw [clamp01_apply] at h ⊢
  have hm : 0 < min 1 x := lt_of_not_ge fun hle ↦ lt_irrefl (0 : ℝ) (by rwa [max_eq_left hle] at h)
  rw [max_eq_right hm.le]; exact min_le_right 1 x

/-- Clamped value strictly below `1` implies `x ≤ clamp01 x`. -/
theorem le_clamp01_of_lt_one {x : ℝ} (h : clamp01 x < 1) : x ≤ clamp01 x := by
  rw [clamp01_apply] at h ⊢
  have hm := lt_of_le_of_lt (le_max_right 0 _) h
  have hx : x < 1 := lt_of_not_ge fun hge ↦ lt_irrefl (1 : ℝ) (by rwa [min_eq_left hge] at hm)
  rw [min_eq_right hx.le]; exact le_max_right 0 x

/-- Generalized arithmetic/comparator circuit gate over `Fin n`. -/
inductive GenGate (n : ℕ) : Type where
  /-- Constant rational gate `q`. -/
  | const (q : ℚ) : GenGate n
  /-- Clamped addition gate `p a + p b`. -/
  | add (a b : Fin n) : GenGate n
  /-- Clamped subtraction gate `p a - p b`. -/
  | sub (a b : Fin n) : GenGate n
  /-- Clamped rational scaling gate `c * p a`. -/
  | scale (c : ℚ) (a : Fin n) : GenGate n
  /-- Approximate threshold comparator gate comparing `p a` against `p b`. -/
  | cmp (a b : Fin n) : GenGate n
  deriving DecidableEq

/-- A generalized arithmetic/comparator circuit on `n` nodes. -/
abbrev GenCircuit (n : ℕ) : Type := Fin n → GenGate n

/-- Gatewise `ε`-approximate satisfaction predicate for `g : GenGate n` at node `v`. -/
@[expose] def GenGate.SatisfiesApprox {n : ℕ} (g : GenGate n) (ε : ℝ) (p : Fin n → ℝ)
    (v : Fin n) : Prop := match g with
  | .const q => |p v - clamp01 (q : ℝ)| ≤ ε | .add a b => |p v - clamp01 (p a + p b)| ≤ ε
  | .sub a b => |p v - clamp01 (p a - p b)| ≤ ε
  | .scale c a => |p v - clamp01 ((c : ℝ) * p a)| ≤ ε
  | .cmp a b => (p a - p b > ε → p v ≥ 1 - ε) ∧ (p b - p a > ε → p v ≤ ε)

/-- Definitional expansion of `GenGate.SatisfiesApprox`. -/
theorem GenGate.satisfiesApprox_def {n : ℕ} (g : GenGate n) (ε : ℝ) (p : Fin n → ℝ) (v : Fin n) :
    g.SatisfiesApprox ε p v = (match g with
      | .const q => |p v - clamp01 (q : ℝ)| ≤ ε | .add a b => |p v - clamp01 (p a + p b)| ≤ ε
      | .sub a b => |p v - clamp01 (p a - p b)| ≤ ε
      | .scale c a => |p v - clamp01 ((c : ℝ) * p a)| ≤ ε
      | .cmp a b => (p a - p b > ε → p v ≥ 1 - ε) ∧ (p b - p a > ε → p v ≤ ε)) := rfl

/-- Specialization of `GenGate.SatisfiesApprox` to `.const`. -/
@[simp, grind =] theorem GenGate.satisfiesApprox_const {n : ℕ} (q : ℚ) (ε : ℝ) (p : Fin n → ℝ)
    (v : Fin n) : (GenGate.const q).SatisfiesApprox ε p v ↔ |p v - clamp01 (q : ℝ)| ≤ ε := Iff.rfl

/-- Specialization of `GenGate.SatisfiesApprox` to `.add`. -/
@[simp, grind =] theorem GenGate.satisfiesApprox_add {n : ℕ} (a b : Fin n) (ε : ℝ) (p : Fin n → ℝ)
    (v : Fin n) : (GenGate.add a b).SatisfiesApprox ε p v ↔ |p v - clamp01 (p a + p b)| ≤ ε :=
  Iff.rfl

/-- Specialization of `GenGate.SatisfiesApprox` to `.sub`. -/
@[simp, grind =] theorem GenGate.satisfiesApprox_sub {n : ℕ} (a b : Fin n) (ε : ℝ) (p : Fin n → ℝ)
    (v : Fin n) : (GenGate.sub a b).SatisfiesApprox ε p v ↔ |p v - clamp01 (p a - p b)| ≤ ε :=
  Iff.rfl

/-- Specialization of `GenGate.SatisfiesApprox` to `.scale`. -/
@[simp, grind =] theorem GenGate.satisfiesApprox_scale {n : ℕ} (c : ℚ) (a : Fin n) (ε : ℝ)
    (p : Fin n → ℝ) (v : Fin n) :
    (GenGate.scale c a).SatisfiesApprox ε p v ↔ |p v - clamp01 ((c : ℝ) * p a)| ≤ ε := Iff.rfl

/-- Specialization of `GenGate.SatisfiesApprox` to `.cmp`. -/
@[simp, grind =] theorem GenGate.satisfiesApprox_cmp {n : ℕ} (a b : Fin n) (ε : ℝ) (p : Fin n → ℝ)
    (v : Fin n) : (GenGate.cmp a b).SatisfiesApprox ε p v ↔
      (p a - p b > ε → p v ≥ 1 - ε) ∧ (p b - p a > ε → p v ≤ ε) := Iff.rfl

/-- Monotonicity of gate satisfaction in tolerance `ε`. -/
theorem GenGate.SatisfiesApprox.mono {n : ℕ} {g : GenGate n} {ε₁ ε₂ : ℝ} {p : Fin n → ℝ}
    {v : Fin n} (h : g.SatisfiesApprox ε₁ p v) (hε : ε₁ ≤ ε₂) : g.SatisfiesApprox ε₂ p v := by
  cases g with
  | const _ | add _ _ | sub _ _ | scale _ _ => exact h.trans hε
  | cmp _ _ => exact ⟨fun hgt ↦ by linarith [h.1 (lt_of_le_of_lt hε hgt)],
      fun hgt ↦ by linarith [h.2 (lt_of_le_of_lt hε hgt)]⟩

/-- `p : Fin n → ℝ` is an `ε`-approximate solution of `C`. -/
@[expose] def IsApproxGenCircuitSolution {n : ℕ} (C : GenCircuit n) (ε : ℝ)
    (p : Fin n → ℝ) : Prop := (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧ ∀ v, (C v).SatisfiesApprox ε p v

/-- Definitional expansion of `IsApproxGenCircuitSolution`. -/
theorem isApproxGenCircuitSolution_def {n : ℕ} (C : GenCircuit n) (ε : ℝ) (p : Fin n → ℝ) :
    IsApproxGenCircuitSolution C ε p =
      ((∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧ ∀ v, (C v).SatisfiesApprox ε p v) := rfl

/-- Characterization of `IsApproxGenCircuitSolution`. -/
theorem isApproxGenCircuitSolution_iff {n : ℕ} {C : GenCircuit n} {ε : ℝ}
    {p : Fin n → ℝ} : IsApproxGenCircuitSolution C ε p ↔
      (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧ ∀ v, (C v).SatisfiesApprox ε p v := Iff.rfl

/-- Monotonicity of `IsApproxGenCircuitSolution` in tolerance `ε`. -/
theorem IsApproxGenCircuitSolution.mono {n : ℕ} {C : GenCircuit n} {ε₁ ε₂ : ℝ} {p : Fin n → ℝ}
    (h : IsApproxGenCircuitSolution C ε₁ p) (hε : ε₁ ≤ ε₂) :
    IsApproxGenCircuitSolution C ε₂ p := ⟨h.1, fun v ↦ (h.2 v).mono hε⟩

/-- Complete bipartite interaction graph on `Fin n ⊕ Fin n`. -/
@[expose] def genCircuitBipartiteGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj k l := match k, l with | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => True | _, _ => False
  symm := ⟨fun k l h ↦ by rcases k with k | k <;> rcases l with l | l <;> exact h⟩
  loopless := ⟨fun k h ↦ by rcases k with k | k <;> exact h⟩

/-- Definitional expansion of `genCircuitBipartiteGraph`. -/
theorem genCircuitBipartiteGraph_def (n : ℕ) :
    genCircuitBipartiteGraph n = {
      Adj := fun k l ↦ match k, l with
        | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => True
        | _, _ => False
      symm := ⟨fun k l h ↦ by rcases k with k | k <;> rcases l with l | l <;> exact h⟩
      loopless := ⟨fun k h ↦ by rcases k with k | k <;> exact h⟩ } := rfl

/-- Decidable adjacency instance for `genCircuitBipartiteGraph n`. -/
instance instDecidableRelGenCircuitBipartiteGraphAdj (n : ℕ) :
    DecidableRel (genCircuitBipartiteGraph n).Adj
  | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => isTrue trivial
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => isFalse id

/-- Primary and auxiliary nodes are adjacent in `genCircuitBipartiteGraph`. -/
@[simp] theorem genCircuitBipartiteGraph_adj_inl_inr (n : ℕ) (v w : Fin n) :
    (genCircuitBipartiteGraph n).Adj (Sum.inl v) (Sum.inr w) := trivial

/-- Auxiliary and primary nodes are adjacent in `genCircuitBipartiteGraph`. -/
@[simp] theorem genCircuitBipartiteGraph_adj_inr_inl (n : ℕ) (v w : Fin n) :
    (genCircuitBipartiteGraph n).Adj (Sum.inr v) (Sum.inl w) := trivial

/-- Distinct or identical primary nodes are non-adjacent in `genCircuitBipartiteGraph`. -/
@[simp] theorem not_genCircuitBipartiteGraph_adj_inl_inl (n : ℕ) (v w : Fin n) :
    ¬ (genCircuitBipartiteGraph n).Adj (Sum.inl v) (Sum.inl w) := id

/-- Distinct or identical auxiliary nodes are non-adjacent in `genCircuitBipartiteGraph`. -/
@[simp] theorem not_genCircuitBipartiteGraph_adj_inr_inr (n : ℕ) (v w : Fin n) :
    ¬ (genCircuitBipartiteGraph n).Adj (Sum.inr v) (Sum.inr w) := id

private def genGateEntry {n : ℕ} (g : GenGate n) (v u : Fin n) (j : Fin 2) : ℝ :=
  match g with
  | .const q => if u = v then (if j = 0 then (q : ℝ) - 1 else (q : ℝ)) else 0
  | .add a b =>
    if j = 0 then (if u = v then -1 else 0) + (if u = a then 1 else 0) + (if u = b then 1 else 0)
    else 0
  | .sub a b => if j = 0 then
      (if u = v then -1 else 0) + (if u = a then 1 else 0) + (if u = b then -1 else 0) else 0
  | .scale c a => if j = 0 then (if u = v then -1 else 0) + (if u = a then (c : ℝ) else 0) else 0
  | .cmp a b => if j = 0 then (if u = a then 1 else 0) + (if u = b then -1 else 0) else 0

private def genGateResidual {n : ℕ} (g : GenGate n) (p : Fin n → ℝ) (v : Fin n) : ℝ :=
  match g with
  | .const q => (q : ℝ) - p v | .add a b => p a + p b - p v
  | .sub a b => p a - p b - p v | .scale c a => (c : ℝ) * p a - p v | .cmp a b => p a - p b

/-- Explicit DGP/CDT binary polymatrix gadget game for generalized circuit `C : GenCircuit n`. -/
noncomputable def genCircuitPolymatrixGame {n : ℕ} (C : GenCircuit n) (M : ℝ) :
    PolymatrixGame (Fin n ⊕ Fin n) (fun _ ↦ Fin 2) where
  graph := genCircuitBipartiteGraph n
  payoffMatrix k l :=
    match k, l with
    | Sum.inl v, Sum.inr w =>
      Matrix.of fun i j ↦ if v = w ∧ i = 0 then (if j = 0 then M / 2 else -(M / 2)) else 0
    | Sum.inr v, Sum.inl u =>
      Matrix.of fun i j ↦ if i = 0 then M * genGateEntry (C v) v u j else 0
    | _, _ => 0

/-- Definitional expansion of `genCircuitPolymatrixGame`. -/
theorem genCircuitPolymatrixGame_def {n : ℕ} (C : GenCircuit n) (M : ℝ) :
    genCircuitPolymatrixGame C M = {
      graph := genCircuitBipartiteGraph n
      payoffMatrix := fun k l ↦ match k, l with
        | Sum.inl v, Sum.inr w =>
          Matrix.of fun i j ↦ if v = w ∧ i = 0 then (if j = 0 then M / 2 else -(M / 2)) else 0
        | Sum.inr v, Sum.inl u =>
          Matrix.of fun i j ↦ if i = 0 then M * (match C v with
            | .const q => if u = v then (if j = 0 then (q : ℝ) - 1 else (q : ℝ)) else 0
            | .add a b => if j = 0 then (if u = v then -1 else 0) +
                (if u = a then 1 else 0) + (if u = b then 1 else 0) else 0
            | .sub a b => if j = 0 then (if u = v then -1 else 0) +
                (if u = a then 1 else 0) + (if u = b then -1 else 0) else 0
            | .scale c a => if j = 0 then (if u = v then -1 else 0) +
                (if u = a then (c : ℝ) else 0) else 0
            | .cmp a b => if j = 0 then
                (if u = a then 1 else 0) + (if u = b then -1 else 0) else 0) else 0
        | _, _ => 0 } := by
  refine PolymatrixGame.ext rfl (funext fun k ↦ funext fun l ↦ ?_)
  rcases k with v | v <;> rcases l with u | u <;> rfl

/-- Interaction graph of `genCircuitPolymatrixGame C M` is `genCircuitBipartiteGraph n`. -/
@[simp, grind =] theorem genCircuitPolymatrixGame_graph {n : ℕ} (C : GenCircuit n) (M : ℝ) :
    (genCircuitPolymatrixGame C M).graph = genCircuitBipartiteGraph n := by rfl

/-- Zero payoff matrix between primary players in `genCircuitPolymatrixGame`. -/
@[simp, grind =] theorem genCircuitPolymatrixGame_payoffMatrix_inl_inl {n : ℕ} (C : GenCircuit n)
    (M : ℝ) (v w : Fin n) :
    (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inl v) (Sum.inl w) = 0 := by rfl

/-- Zero payoff matrix between auxiliary players in `genCircuitPolymatrixGame`. -/
@[simp, grind =] theorem genCircuitPolymatrixGame_payoffMatrix_inr_inr {n : ℕ} (C : GenCircuit n)
    (M : ℝ) (v w : Fin n) :
    (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inr w) = 0 := by rfl

/-- Payoff matrix of primary player `Sum.inl v` against auxiliary player `Sum.inr w`. -/
@[simp, grind =] theorem genCircuitPolymatrixGame_payoffMatrix_inl_inr {n : ℕ} (C : GenCircuit n)
    (M : ℝ) (v w : Fin n) :
    (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inl v) (Sum.inr w) = Matrix.of fun i j ↦
      if v = w ∧ i = 0 then (if j = 0 then M / 2 else -(M / 2)) else 0 := by rfl

/-- Auxiliary-player payoff matrix at a constant gate `C v = .const q`. -/
theorem genCircuitPolymatrixGame_payoffMatrix_inr_inl_const {n : ℕ} (C : GenCircuit n) (M : ℝ)
    {v : Fin n} {q : ℚ} (hC : C v = .const q) (u : Fin n) :
    (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) = Matrix.of fun i j ↦
      if i = 0 then M * (if u = v then (if j = 0 then (q : ℝ) - 1 else (q : ℝ)) else 0) else 0 := by
  ext i j; simp [genCircuitPolymatrixGame, genGateEntry, hC]

/-- Auxiliary-player payoff matrix at an addition gate `C v = .add a b`. -/
theorem genCircuitPolymatrixGame_payoffMatrix_inr_inl_add {n : ℕ} (C : GenCircuit n) (M : ℝ)
    {v a b : Fin n} (hC : C v = .add a b) (u : Fin n) :
    (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) = Matrix.of fun i j ↦
      if i = 0 then M * (if j = 0 then (if u = v then -1 else 0) +
        (if u = a then 1 else 0) + (if u = b then 1 else 0) else 0) else 0 := by
  ext i j; simp [genCircuitPolymatrixGame, genGateEntry, hC]

/-- Auxiliary-player payoff matrix at a subtraction gate `C v = .sub a b`. -/
theorem genCircuitPolymatrixGame_payoffMatrix_inr_inl_sub {n : ℕ} (C : GenCircuit n) (M : ℝ)
    {v a b : Fin n} (hC : C v = .sub a b) (u : Fin n) :
    (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) = Matrix.of fun i j ↦
      if i = 0 then M * (if j = 0 then (if u = v then -1 else 0) +
        (if u = a then 1 else 0) + (if u = b then -1 else 0) else 0) else 0 := by
  ext i j; simp [genCircuitPolymatrixGame, genGateEntry, hC]

/-- Auxiliary-player payoff matrix at a scaling gate `C v = .scale c a`. -/
theorem genCircuitPolymatrixGame_payoffMatrix_inr_inl_scale {n : ℕ} (C : GenCircuit n) (M : ℝ)
    {v a : Fin n} {c : ℚ} (hC : C v = .scale c a) (u : Fin n) :
    (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) = Matrix.of fun i j ↦
      if i = 0 then M * (if j = 0 then (if u = v then -1 else 0) +
        (if u = a then (c : ℝ) else 0) else 0) else 0 := by
  ext i j; simp [genCircuitPolymatrixGame, genGateEntry, hC]

/-- Auxiliary-player payoff matrix at a comparator gate `C v = .cmp a b`. -/
theorem genCircuitPolymatrixGame_payoffMatrix_inr_inl_cmp {n : ℕ} (C : GenCircuit n) (M : ℝ)
    {v a b : Fin n} (hC : C v = .cmp a b) (u : Fin n) :
    (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) = Matrix.of fun i j ↦
      if i = 0 then M * (if j = 0 then
        (if u = a then 1 else 0) + (if u = b then -1 else 0) else 0) else 0 := by
  ext i j; simp [genCircuitPolymatrixGame, genGateEntry, hC]

/-- Exact action-reward difference for primary player `Sum.inl v` in
`genCircuitPolymatrixGame C M`. -/
theorem genCircuitPolymatrixGame_pureActionReward_inl_sub {n : ℕ} (C : GenCircuit n) (M : ℝ)
    (p q : Fin n → ℝ) (v : Fin n) :
    (genCircuitPolymatrixGame C M).pureActionReward (Sum.inl v)
        (binaryMixedProfile (Sum.elim p q)) 0 -
      (genCircuitPolymatrixGame C M).pureActionReward (Sum.inl v)
        (binaryMixedProfile (Sum.elim p q)) 1 = M * (q v - 1 / 2) := by
  classical
  rw [PolymatrixGame.pureActionReward_binaryMixedProfile_sub, Finset.sum_filter,
    Fintype.sum_sum_type]
  simp only [genCircuitPolymatrixGame, not_genCircuitBipartiteGraph_adj_inl_inl, ↓reduceIte,
    Finset.sum_const_zero, zero_add, genCircuitBipartiteGraph_adj_inl_inr]
  rw [Finset.sum_eq_single v (fun w _ hwv ↦ by simp [hwv.symm])
    (fun hv ↦ (hv (Finset.mem_univ v)).elim)]
  simp [Sum.elim_inr]; ring

private lemma genCircuitPolymatrixGame_pureActionReward_inr_sub_aux {n : ℕ} (C : GenCircuit n)
    (M : ℝ) (p q : Fin n → ℝ) (v : Fin n) :
    (genCircuitPolymatrixGame C M).pureActionReward (Sum.inr v)
        (binaryMixedProfile (Sum.elim p q)) 0 -
      (genCircuitPolymatrixGame C M).pureActionReward (Sum.inr v)
        (binaryMixedProfile (Sum.elim p q)) 1 = M * genGateResidual (C v) p v := by
  classical
  rw [PolymatrixGame.pureActionReward_binaryMixedProfile_sub, Finset.sum_filter,
    Fintype.sum_sum_type]
  simp only [show ∀ l, (genCircuitPolymatrixGame C M).graph.Adj (Sum.inr v) l ↔
      (genCircuitBipartiteGraph n).Adj (Sum.inr v) l from fun _ ↦ Iff.rfl,
    genCircuitBipartiteGraph_adj_inr_inl, not_genCircuitBipartiteGraph_adj_inr_inr, ↓reduceIte,
    Finset.sum_const_zero, add_zero]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hterm (u : Fin n) :
      (((genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) 0 0 -
          (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) 1 0) *
          Sum.elim p q (Sum.inl u) +
        ((genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) 0 1 -
          (genCircuitPolymatrixGame C M).payoffMatrix (Sum.inr v) (Sum.inl u) 1 1) *
          (1 - Sum.elim p q (Sum.inl u))) =
      M * (genGateEntry (C v) v u 0 * p u + genGateEntry (C v) v u 1 * (1 - p u)) := by
    simp only [genCircuitPolymatrixGame, Matrix.of_apply, ↓reduceIte, h10, Sum.elim_inl]; ring
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  cases hCv : C v with
  | const r =>
    simp only [genGateEntry, genGateResidual, ↓reduceIte, h10]
    rw [Finset.sum_eq_single v (fun u _ huv ↦ by simp [huv])
      (fun hv ↦ (hv (Finset.mem_univ v)).elim)]
    simp only [↓reduceIte]; ring
  | add _ _ | sub _ _ | cmp _ _ | scale _ _ =>
    simp only [genGateEntry, genGateResidual, ↓reduceIte, h10, zero_mul, add_mul,
      Finset.sum_add_distrib, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
      Finset.sum_const_zero]; ring

private lemma gadget_step_aux {n : ℕ} (C : GenCircuit n) {M ε r : ℝ} (hM : 0 < M)
    {p q : Fin n → ℝ} (v : Fin n) (hr_gt : 4 * ε / M < r)
    (hNash : (genCircuitPolymatrixGame C M).IsApproxMixedNash ε
      (binaryMixedProfile (Sum.elim p q))) :
    4 * ε < M * r ∧ 0 < (M * r + 4 * ε) / 2 ∧ ε / ((M * r + 4 * ε) / 2) < 1 / 4 := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl v⟩
  have hε := hNash.nonneg_of_nonempty; have : M * (4 * ε / M) = 4 * ε := by field_simp
  have h4ε : 4 * ε < M * r := by linarith [mul_lt_mul_of_pos_left hr_gt hM]
  have hΔ : 0 < (M * r + 4 * ε) / 2 := by linarith
  exact ⟨h4ε, hΔ, (div_lt_iff₀ hΔ).mpr (by linarith)⟩

private lemma gadget_step_pos {n : ℕ} (C : GenCircuit n) {M ε r : ℝ} (hM : 0 < M)
    {p q : Fin n → ℝ} {v : Fin n} (hNash : (genCircuitPolymatrixGame C M).IsApproxMixedNash ε
      (binaryMixedProfile (Sum.elim p q))) (hr_gt : 4 * ε / M < r)
    (hrew : M * r ≤ (genCircuitPolymatrixGame C M).pureActionReward (Sum.inr v)
        (binaryMixedProfile (Sum.elim p q)) 0 - (genCircuitPolymatrixGame C M).pureActionReward
        (Sum.inr v) (binaryMixedProfile (Sum.elim p q)) 1) : 1 - 4 * ε / M ≤ p v := by
  obtain ⟨h4ε, hΔ, hdiv⟩ := gadget_step_aux C hM v hr_gt hNash
  have hqv := PolymatrixGame.binaryMixedProfile_ge_of_pureActionReward_sub_gt
    (v := Sum.inr v) hNash hΔ (by linarith)
  have hpv := PolymatrixGame.binaryMixedProfile_ge_of_pureActionReward_sub_gt (v := Sum.inl v)
    hNash (by positivity : 0 < M / 4) (by
      rw [genCircuitPolymatrixGame_pureActionReward_inl_sub]; simp only [Sum.elim_inr] at hqv
      nlinarith)
  simp only [Sum.elim_inl] at hpv; rwa [show ε / (M / 4) = 4 * ε / M by field_simp] at hpv

private lemma gadget_step_neg {n : ℕ} (C : GenCircuit n) {M ε r : ℝ} (hM : 0 < M)
    {p q : Fin n → ℝ} {v : Fin n} (hNash : (genCircuitPolymatrixGame C M).IsApproxMixedNash ε
      (binaryMixedProfile (Sum.elim p q))) (hr_gt : 4 * ε / M < r)
    (hrew : (genCircuitPolymatrixGame C M).pureActionReward (Sum.inr v)
        (binaryMixedProfile (Sum.elim p q)) 0 - (genCircuitPolymatrixGame C M).pureActionReward
        (Sum.inr v) (binaryMixedProfile (Sum.elim p q)) 1 ≤ -(M * r)) : p v ≤ 4 * ε / M := by
  obtain ⟨h4ε, hΔ, hdiv⟩ := gadget_step_aux C hM v hr_gt hNash
  have hqv := PolymatrixGame.binaryMixedProfile_le_of_pureActionReward_sub_lt
    (v := Sum.inr v) hNash hΔ (by linarith)
  have hpv := PolymatrixGame.binaryMixedProfile_le_of_pureActionReward_sub_lt (v := Sum.inl v)
    hNash (by positivity : 0 < M / 4) (by
      rw [genCircuitPolymatrixGame_pureActionReward_inl_sub]; simp only [Sum.elim_inr] at hqv
      nlinarith)
  simp only [Sum.elim_inl] at hpv; rwa [show ε / (M / 4) = 4 * ε / M by field_simp] at hpv

private lemma arith_gate_clamping {n : ℕ} (C : GenCircuit n) {M ε val : ℝ} (hM : 0 < M)
    {p q : Fin n → ℝ} {v : Fin n} (hNash : (genCircuitPolymatrixGame C M).IsApproxMixedNash ε
      (binaryMixedProfile (Sum.elim p q)))
    (hres : (genCircuitPolymatrixGame C M).pureActionReward (Sum.inr v)
        (binaryMixedProfile (Sum.elim p q)) 0 - (genCircuitPolymatrixGame C M).pureActionReward
        (Sum.inr v) (binaryMixedProfile (Sum.elim p q)) 1 = M * (val - p v)) :
    |p v - clamp01 val| ≤ 4 * ε / M := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl v⟩
  have hε := hNash.nonneg_of_nonempty; have h0 : 0 ≤ 4 * ε / M := by positivity
  have hpv : 0 ≤ p v ∧ p v ≤ 1 := by
    simpa [Sum.elim_inl] using isProbDist_binaryMixedProfile_iff.mp hNash.1 (Sum.inl v)
  rw [abs_sub_le_iff]; constructor
  · by_contra hgt; push Not at hgt; have := le_clamp01_of_lt_one (by linarith [hpv.2])
    linarith [gadget_step_neg C hM hNash hgt (by nlinarith), clamp01_nonneg val]
  · by_contra hgt; push Not at hgt; have := clamp01_le_of_pos (by linarith [hpv.1])
    linarith [gadget_step_pos C hM hNash hgt (by nlinarith), clamp01_le_one val]

/-- Every `ε`-approximate mixed Nash equilibrium of `genCircuitPolymatrixGame C M` (`M > 0`) induces
a `(4 * ε / M)`-approximate generalized-circuit solution on primary action-`0` weights. -/
theorem genCircuitPolymatrixGame_sound {n : ℕ} (C : GenCircuit n) {M ε : ℝ} (hM : 0 < M)
    {x : ∀ _ : Fin n ⊕ Fin n, Fin 2 → ℝ}
    (hx : (genCircuitPolymatrixGame C M).IsApproxMixedNash ε x) :
    IsApproxGenCircuitSolution C (4 * ε / M) (fun v ↦ x (Sum.inl v) 0) := by
  let p : Fin n → ℝ := fun v ↦ x (Sum.inl v) 0; let q : Fin n → ℝ := fun v ↦ x (Sum.inr v) 0
  have hx_eq : x = binaryMixedProfile (Sum.elim p q) := by
    rw [eq_binaryMixedProfile_of_isProbDist hx.1]; ext k i
    rcases k with v | v <;> simp [binaryMixedProfile_apply, p, q]
  rw [hx_eq] at hx
  refine ⟨fun v ↦ by
    simpa [Sum.elim_inl] using isProbDist_binaryMixedProfile_iff.mp hx.1 (Sum.inl v), fun v ↦ ?_⟩
  have hres := genCircuitPolymatrixGame_pureActionReward_inr_sub_aux C M p q v
  cases hCv : C v with
  | const _ | add _ _ | sub _ _ | scale _ _ =>
    rw [hCv] at hres; exact arith_gate_clamping C hM hx hres
  | cmp a b =>
    rw [hCv] at hres; rw [GenGate.satisfiesApprox_cmp]
    exact ⟨fun hgt ↦ gadget_step_pos C hM hx hgt (by rw [hres]; rfl),
      fun hgt ↦ gadget_step_neg C hM hx hgt (by rw [hres]; dsimp [genGateResidual]; linarith)⟩

/-- When `4 ≤ M` and `0 ≤ ε`, `genCircuitPolymatrixGame C M` gives `ε`-approximate solutions. -/
theorem genCircuitPolymatrixGame_sound_of_four_le {n : ℕ} (C : GenCircuit n) {M ε : ℝ}
    (hM : 4 ≤ M) (hε : 0 ≤ ε) {x : ∀ _ : Fin n ⊕ Fin n, Fin 2 → ℝ}
    (hx : (genCircuitPolymatrixGame C M).IsApproxMixedNash ε x) :
    IsApproxGenCircuitSolution C ε (fun v ↦ x (Sum.inl v) 0) :=
  (genCircuitPolymatrixGame_sound C (by linarith) hx).mono
    ((div_le_iff₀ (by linarith)).mpr (by nlinarith))

/-- Every finite polymatrix game with nonempty action spaces admits a mixed Nash equilibrium. -/
theorem PolymatrixGame.exists_isMixedNash {V : Type*} [Fintype V] [DecidableEq V]
    {S : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] (Γ : PolymatrixGame V S) :
    ∃ x : ∀ k, S k → ℝ, Γ.IsMixedNash x := by
  classical
  obtain ⟨σ, hσ⟩ := exists_isMixedNashEquilibrium Γ.purePayoff
  let x : ∀ k, S k → ℝ := fun k ↦ ⇑(σ k).weights
  have hx : ∀ k, IsProbDist (x k) := fun k ↦ isProbDist_weights (σ k)
  refine ⟨x, PolymatrixGame.isMixedNash_iff_pure.mpr ⟨hx, fun k i ↦ ?_⟩⟩
  have hbr := isMixedNashEquilibrium_iff_pure.mp hσ k i
  simp_rw [GameTheory.mixedPayoff_eq_multilinearPayoff] at hbr
  change _ ≤ GameTheory.multilinearPayoff Γ.purePayoff k x at hbr
  rw [← PolymatrixGame.mixedPayoff_eq_multilinearPayoff Γ k hx] at hbr
  have hupd_eq : (fun j ↦ (⇑(Function.update σ k (.single i) j).weights : S j → ℝ)) =
      Function.update x k (Pi.single i 1) := by
    ext j a; by_cases hjk : j = k <;> [subst hjk; simp [x, hjk]]
    rw [Function.update_self, Function.update_self, Convexity.StdSimplex.weights_single,
      Finsupp.single_apply, Pi.single_apply]
    by_cases h : a = i <;> simp [h, eq_comm]
  have hx_upd : ∀ j, IsProbDist (Function.update x k (Pi.single i 1) j) := fun j ↦ by
    by_cases hjk : j = k <;> [subst hjk; skip]
    · simpa using isProbDist_pi_single i
    · simpa [hjk] using hx j
  rw [hupd_eq, ← PolymatrixGame.mixedPayoff_eq_multilinearPayoff Γ k hx_upd,
    PolymatrixGame.mixedPayoff_update_single] at hbr
  exact hbr

/-- Every generalized circuit `C : GenCircuit n` admits an exact (`ε = 0`) solution. -/
theorem exists_exact_genCircuitSolution {n : ℕ} (C : GenCircuit n) :
    ∃ p : Fin n → ℝ, IsApproxGenCircuitSolution C 0 p := by
  obtain ⟨x, hx⟩ := (genCircuitPolymatrixGame C 4).exists_isMixedNash
  have hs := genCircuitPolymatrixGame_sound C (by norm_num : (0 : ℝ) < 4)
    (PolymatrixGame.isApproxMixedNash_zero_iff.mpr hx)
  rw [mul_zero, zero_div] at hs; exact ⟨fun v ↦ x (Sum.inl v) 0, hs⟩

/-! ### Section 3: Boolean MultiCircuit Compilation and Non-Degenerate Witnesses -/

/-- Real encoding `{false, true} ↪ {0, 1}` of Boolean values. -/
@[expose] def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Real encoding of `true` is `1`. -/
@[simp, grind =] theorem boolToReal_true : boolToReal true = 1 := rfl

/-- Real encoding of `false` is `0`. -/
@[simp, grind =] theorem boolToReal_false : boolToReal false = 0 := rfl

/-- Real encoding of Boolean negation matches clamped subtraction from `1`. -/
theorem boolToReal_compl (b : Bool) : boolToReal bᶜ = clamp01 (1 - boolToReal b) := by
  cases b <;> simp [boolToReal]

/-- Real encoding of Boolean disjunction matches clamped addition. -/
theorem boolToReal_sup (a b : Bool) :
    boolToReal (a ⊔ b) = clamp01 (boolToReal a + boolToReal b) := by
  cases a <;> cases b <;> simp [boolToReal]

private lemma clamp01_boolToReal (b : Bool) : clamp01 (boolToReal b) = boolToReal b := by
  cases b <;> simp

/-- Total generalized-circuit node count for compiling `BooleanCircuit.MultiCircuit`. -/
abbrev multiCircuitGenSize (n size m : ℕ) : ℕ := 3 + n + 4 * size + m

/-- Generalized-circuit node index representing primary Boolean input `i`. -/
@[expose] def mcInputNode {n size m : ℕ} (i : Fin n) : Fin (multiCircuitGenSize n size m) :=
  ⟨3 + i.1, by dsimp [multiCircuitGenSize]; omega⟩

/-- Generalized-circuit slot `r` (`0..3`) allocated to gate `k`. -/
@[expose] def mcGateSlot {n size m : ℕ} (k : Fin size) (r : Fin 4) :
    Fin (multiCircuitGenSize n size m) :=
  ⟨3 + n + 4 * k.1 + r.1, by dsimp [multiCircuitGenSize]; omega⟩

/-- Generalized-circuit output slot (`r = 3`) for gate `k`. -/
@[expose] def mcGateOutNode {n size m : ℕ} (k : Fin size) :
    Fin (multiCircuitGenSize n size m) := mcGateSlot k 3

/-- Generalized-circuit node index representing circuit output `j`. -/
@[expose] def mcOutNode {n size m : ℕ} (j : Fin m) : Fin (multiCircuitGenSize n size m) :=
  ⟨3 + n + 4 * size + j.1, by dsimp [multiCircuitGenSize]; omega⟩

/-- Generalized-circuit node index associated with a Boolean wire. -/
@[expose] def mcWireNode {n size m : ℕ} :
    BooleanCircuit.Wire (Fin n) size → Fin (multiCircuitGenSize n size m)
  | .const false => ⟨0, by dsimp [multiCircuitGenSize]; omega⟩
  | .const true => ⟨1, by dsimp [multiCircuitGenSize]; omega⟩
  | .input i => mcInputNode i | .gate k => mcGateOutNode k

private def mcGateAux {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m))
    (k : Fin C.base.size) (r : ℕ) : GenGate (multiCircuitGenSize n C.base.size m) :=
  match C.base.gates k with
  | .compl w => if r = 3 then
      .sub ⟨1, by dsimp [multiCircuitGenSize]; omega⟩ (mcWireNode (w.castLE k.isLt.le))
    else .const 0
  | .sup w₁ w₂ => if r = 3 then
      .add (mcWireNode (w₁.castLE k.isLt.le)) (mcWireNode (w₂.castLE k.isLt.le)) else .const 0
  | .inf w₁ w₂ =>
    if r = 0 then .scale (1 / 2) (mcWireNode (w₁.castLE k.isLt.le))
    else if r = 1 then .scale (1 / 2) (mcWireNode (w₂.castLE k.isLt.le))
    else if r = 2 then .add (mcGateSlot k 0) (mcGateSlot k 1)
    else .cmp (mcGateSlot k 2) ⟨2, by dsimp [multiCircuitGenSize]; omega⟩

private lemma mcGateAux_cast {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m))
    {k₁ k₂ : Fin C.base.size} (hk : k₁ = k₂) (r : ℕ) :
    mcGateAux C k₁ r = mcGateAux C k₂ r := by subst hk; rfl

/-- Compiles `BooleanCircuit.MultiCircuit (Fin n) (Fin m)` into `GenCircuit`. -/
def multiCircuitToGenCircuit {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) :
    GenCircuit (multiCircuitGenSize n C.base.size m) := fun v ↦
  if _h0 : v.1 = 0 then .const 0 else if _h1 : v.1 = 1 then .const 1
  else if _h2 : v.1 = 2 then .const (3 / 4)
  else if _h3 : v.1 < 3 + n then .scale 1 ⟨v.1, v.isLt⟩
  else if _h4 : v.1 < 3 + n + 4 * C.base.size then
    mcGateAux C ⟨(v.1 - (3 + n)) / 4, by omega⟩ ((v.1 - (3 + n)) % 4)
  else .scale 1 (mcWireNode (C.outputs ⟨v.1 - (3 + n + 4 * C.base.size), by
    have := v.isLt; dsimp [multiCircuitGenSize] at this; omega⟩))

/-- Definitional expansion of `multiCircuitToGenCircuit`. -/
theorem multiCircuitToGenCircuit_def {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) :
    multiCircuitToGenCircuit C = fun v ↦
      if _h0 : v.1 = 0 then .const 0 else if _h1 : v.1 = 1 then .const 1
      else if _h2 : v.1 = 2 then .const (3 / 4)
      else if _h3 : v.1 < 3 + n then .scale 1 ⟨v.1, v.isLt⟩
      else if h4 : v.1 < 3 + n + 4 * C.base.size then
        let k : Fin C.base.size := ⟨(v.1 - (3 + n)) / 4, by omega⟩
        let r : ℕ := (v.1 - (3 + n)) % 4
        match C.base.gates k with
        | .compl w => if r = 3 then
            .sub ⟨1, by dsimp [multiCircuitGenSize]; omega⟩ (mcWireNode (w.castLE k.isLt.le))
          else .const 0
        | .sup w₁ w₂ => if r = 3 then
            .add (mcWireNode (w₁.castLE k.isLt.le)) (mcWireNode (w₂.castLE k.isLt.le))
          else .const 0
        | .inf w₁ w₂ =>
          if r = 0 then .scale (1 / 2) (mcWireNode (w₁.castLE k.isLt.le))
          else if r = 1 then .scale (1 / 2) (mcWireNode (w₂.castLE k.isLt.le))
          else if r = 2 then .add (mcGateSlot k 0) (mcGateSlot k 1)
          else .cmp (mcGateSlot k 2) ⟨2, by dsimp [multiCircuitGenSize]; omega⟩
      else .scale 1 (mcWireNode (C.outputs ⟨v.1 - (3 + n + 4 * C.base.size), by
        have := v.isLt; dsimp [multiCircuitGenSize] at this; omega⟩)) := by
  funext v; dsimp only [multiCircuitToGenCircuit]
  by_cases h0 : v.1 = 0; · simp [h0]
  by_cases h1 : v.1 = 1; · simp [h1]
  by_cases h2 : v.1 = 2; · simp [h2]
  by_cases h3 : v.1 < 3 + n; · simp [h0, h1, h2, h3]
  by_cases h4 : v.1 < 3 + n + 4 * C.base.size
  · simp only [h0, h1, h2, h3, h4, ↓reduceDIte, mcGateAux]
    cases C.base.gates ⟨(v.1 - (3 + n)) / 4, by omega⟩ <;> rfl
  · simp [h0, h1, h2, h3, h4]

/-- Node `0` of `multiCircuitToGenCircuit C` holds constant `0`. -/
theorem multiCircuitToGenCircuit_zero {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) :
    multiCircuitToGenCircuit C ⟨0, by dsimp [multiCircuitGenSize]; omega⟩ = .const 0 := by rfl

/-- Node `1` of `multiCircuitToGenCircuit C` holds constant `1`. -/
theorem multiCircuitToGenCircuit_one {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) :
    multiCircuitToGenCircuit C ⟨1, by dsimp [multiCircuitGenSize]; omega⟩ = .const 1 := by rfl

/-- Node `2` of `multiCircuitToGenCircuit C` holds constant `3 / 4`. -/
theorem multiCircuitToGenCircuit_two {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) :
    multiCircuitToGenCircuit C ⟨2, by dsimp [multiCircuitGenSize]; omega⟩ = .const (3 / 4) := by
  rfl

/-- Primary input node `mcInputNode i` scales itself by `1`. -/
theorem multiCircuitToGenCircuit_input {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (i : Fin n) :
    multiCircuitToGenCircuit C (mcInputNode i) = .scale 1 (mcInputNode i) := by
  have hi := i.isLt; dsimp only [multiCircuitToGenCircuit]
  repeat rw [dite_eq_right (by dsimp [mcInputNode]; omega)]
  rw [dite_eq_left (by dsimp [mcInputNode]; omega)]

private lemma multiCircuitToGenCircuit_gateSlot_aux {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (k : Fin C.base.size) (r : Fin 4) :
    multiCircuitToGenCircuit C (mcGateSlot k r) = mcGateAux C k r.1 := by
  have hk := k.isLt; have hr := r.isLt; dsimp only [multiCircuitToGenCircuit]
  repeat rw [dite_eq_right (by dsimp [mcGateSlot]; omega)]
  rw [dite_eq_left (by dsimp [mcGateSlot]; omega),
    mcGateAux_cast C (k₂ := k) (Fin.ext (by dsimp [mcGateSlot]; omega))]
  exact congrArg _ (by dsimp [mcGateSlot]; omega)

/-- Compiled gate at slot `mcGateSlot k r` in `multiCircuitToGenCircuit C`. -/
theorem multiCircuitToGenCircuit_gateSlot {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (k : Fin C.base.size) (r : Fin 4) :
    multiCircuitToGenCircuit C (mcGateSlot k r) =
      match C.base.gates k with
      | .compl w => if r.1 = 3 then
          .sub ⟨1, by dsimp [multiCircuitGenSize]; omega⟩ (mcWireNode (w.castLE k.isLt.le))
        else .const 0
      | .sup w₁ w₂ => if r.1 = 3 then
          .add (mcWireNode (w₁.castLE k.isLt.le)) (mcWireNode (w₂.castLE k.isLt.le))
        else .const 0
      | .inf w₁ w₂ =>
        if r.1 = 0 then .scale (1 / 2) (mcWireNode (w₁.castLE k.isLt.le))
        else if r.1 = 1 then .scale (1 / 2) (mcWireNode (w₂.castLE k.isLt.le))
        else if r.1 = 2 then .add (mcGateSlot k 0) (mcGateSlot k 1)
        else .cmp (mcGateSlot k 2) ⟨2, by dsimp [multiCircuitGenSize]; omega⟩ := by
  rw [multiCircuitToGenCircuit_gateSlot_aux, mcGateAux]; cases C.base.gates k <;> rfl

/-- Compiled output node `mcOutNode j` scales the output wire's generalized node by `1`. -/
theorem multiCircuitToGenCircuit_out {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (j : Fin m) :
    multiCircuitToGenCircuit C (mcOutNode j) = .scale 1 (mcWireNode (C.outputs j)) := by
  have hj := j.isLt; dsimp only [multiCircuitToGenCircuit]
  repeat rw [dite_eq_right (by dsimp [mcOutNode]; omega)]
  congr 3; exact Fin.ext (by dsimp [mcOutNode]; omega)

private noncomputable def wireRealVal {n size : ℕ} (x : Fin n → ℝ) (g : Fin size → ℝ) :
    BooleanCircuit.Wire (Fin n) size → ℝ
  | .const false => 0 | .const true => 1 | .input i => clamp01 (x i) | .gate j => g j

private lemma wireRealVal_bd {n size : ℕ} (x : Fin n → ℝ) {g : Fin size → ℝ}
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1) (w : BooleanCircuit.Wire (Fin n) size) :
    0 ≤ wireRealVal x g w ∧ wireRealVal x g w ≤ 1 := by
  cases w with
  | const b => cases b <;> simp [wireRealVal]
  | input _ => exact ⟨clamp01_nonneg _, clamp01_le_one _⟩ | gate j => exact hg j

private noncomputable def evalGateStep {n size : ℕ} (x : Fin n → ℝ) (prev : Fin size → ℝ) :
    BooleanCircuit.Gate (Fin n) size → ℝ
  | .compl w => clamp01 (1 - wireRealVal x prev w)
  | .sup w₁ w₂ => clamp01 (wireRealVal x prev w₁ + wireRealVal x prev w₂)
  | .inf w₁ w₂ => if (3 / 4 : ℝ) < clamp01 (clamp01 ((1 / 2 : ℝ) * wireRealVal x prev w₁) +
      clamp01 ((1 / 2 : ℝ) * wireRealVal x prev w₂)) then 1 else 0

private lemma evalGateStep_bd {n size : ℕ} (x : Fin n → ℝ) (prev : Fin size → ℝ)
    (g : BooleanCircuit.Gate (Fin n) size) :
    0 ≤ evalGateStep x prev g ∧ evalGateStep x prev g ≤ 1 := by
  cases g with
  | compl _ | sup _ _ => exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
  | inf _ _ => dsimp only [evalGateStep]; split_ifs <;> norm_num

private noncomputable def evalGatePrefix {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) : ∀ k : ℕ, Fin k → ℝ
  | 0, j => Fin.elim0 j
  | k + 1, j => if hj : j.1 < k then evalGatePrefix C x k ⟨j.1, hj⟩
    else if hk : k < C.base.size then
      evalGateStep x (evalGatePrefix C x k) (C.base.gates ⟨k, hk⟩) else 0

private lemma evalGatePrefix_bd {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m))
    (x : Fin n → ℝ) : ∀ k (j : Fin k), 0 ≤ evalGatePrefix C x k j ∧ evalGatePrefix C x k j ≤ 1
  | 0, j => Fin.elim0 j
  | k + 1, j => by
    dsimp only [evalGatePrefix]; split_ifs with hj hk
    · exact evalGatePrefix_bd C x k ⟨j.1, hj⟩
    · exact evalGateStep_bd x _ _
    · norm_num

private lemma evalGatePrefix_congr {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m))
    (x : Fin n → ℝ) (k : ℕ) : ∀ k' (h : k ≤ k') (j : Fin k),
    evalGatePrefix C x k' ⟨j.1, j.isLt.trans_le h⟩ = evalGatePrefix C x k j
  | 0, h, j => by have := j.isLt; omega
  | k' + 1, h, j => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · dsimp only [evalGatePrefix]; rw [dite_eq_left (j.isLt.trans_le (Nat.lt_succ_iff.mp hlt))]
      exact evalGatePrefix_congr C x k k' (Nat.lt_succ_iff.mp hlt) j

private lemma evalGatePrefix_succ {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m))
    (x : Fin n → ℝ) (k : Fin C.base.size) : evalGatePrefix C x C.base.size k =
      evalGateStep x (evalGatePrefix C x k.1) (C.base.gates k) := by
  rw [evalGatePrefix_congr C x (k.1 + 1) C.base.size k.isLt ⟨k.1, Nat.lt_succ_self k.1⟩]
  simp only [evalGatePrefix, lt_self_iff_false, ↓reduceDIte, k.isLt]

private noncomputable def mcEvalGateAux {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) (k : Fin C.base.size)
    (r : ℕ) : ℝ :=
  let prev := evalGatePrefix C x k.1
  match C.base.gates k with
  | .compl _ | .sup _ _ => if r = 3 then evalGatePrefix C x C.base.size k else 0
  | .inf w₁ w₂ =>
    if r = 0 then clamp01 ((1 / 2 : ℝ) * wireRealVal x prev w₁)
    else if r = 1 then clamp01 ((1 / 2 : ℝ) * wireRealVal x prev w₂)
    else if r = 2 then clamp01 (clamp01 ((1 / 2 : ℝ) * wireRealVal x prev w₁) +
      clamp01 ((1 / 2 : ℝ) * wireRealVal x prev w₂)) else evalGatePrefix C x C.base.size k

private lemma mcEvalGateAux_cast {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m))
    (x : Fin n → ℝ) {k₁ k₂ : Fin C.base.size} (hk : k₁ = k₂) (r : ℕ) :
    mcEvalGateAux C x k₁ r = mcEvalGateAux C x k₂ r := by subst hk; rfl

private lemma mcEvalGateAux_bd {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m))
    (x : Fin n → ℝ) (k : Fin C.base.size) (r : ℕ) :
    0 ≤ mcEvalGateAux C x k r ∧ mcEvalGateAux C x k r ≤ 1 := by
  dsimp [mcEvalGateAux]; cases C.base.gates k <;> split_ifs <;> first
    | exact evalGatePrefix_bd C x C.base.size k | exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
    | norm_num

/-- Exact evaluation assignment of `multiCircuitToGenCircuit C` on clamped real inputs `x`. -/
noncomputable def multiCircuitEvalGenCircuit {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) :
    Fin (multiCircuitGenSize n C.base.size m) → ℝ := fun v ↦
  if _h0 : v.1 = 0 then 0 else if _h1 : v.1 = 1 then 1 else if _h2 : v.1 = 2 then 3 / 4
  else if _h3 : v.1 < 3 + n then clamp01 (x ⟨v.1 - 3, by omega⟩)
  else if _h4 : v.1 < 3 + n + 4 * C.base.size then
    mcEvalGateAux C x ⟨(v.1 - (3 + n)) / 4, by omega⟩ ((v.1 - (3 + n)) % 4)
  else wireRealVal x (evalGatePrefix C x C.base.size) (C.outputs ⟨v.1 - (3 + n + 4 * C.base.size),
    by have hv := v.isLt; dsimp [multiCircuitGenSize] at hv; omega⟩)

private lemma multiCircuitEvalGenCircuit_gateSlot {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) (k : Fin C.base.size)
    (r : Fin 4) : multiCircuitEvalGenCircuit C x (mcGateSlot k r) = mcEvalGateAux C x k r.1 := by
  have hk := k.isLt; have hr := r.isLt; dsimp only [multiCircuitEvalGenCircuit]
  repeat rw [dite_eq_right (by dsimp [mcGateSlot]; omega)]
  rw [dite_eq_left (by dsimp [mcGateSlot]; omega),
    mcEvalGateAux_cast C x (k₂ := k) (Fin.ext (by dsimp [mcGateSlot]; omega))]
  exact congrArg _ (by dsimp [mcGateSlot]; omega)

private lemma multiCircuitEvalGenCircuit_out_aux {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) (j : Fin m) :
    multiCircuitEvalGenCircuit C x (mcOutNode j) =
      wireRealVal x (evalGatePrefix C x C.base.size) (C.outputs j) := by
  have hj := j.isLt; dsimp only [multiCircuitEvalGenCircuit]
  repeat rw [dite_eq_right (by dsimp [mcOutNode]; omega)]
  congr 2; exact Fin.ext (by dsimp [mcOutNode]; omega)

private lemma multiCircuitEvalGenCircuit_wire_aux {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ)
    (w : BooleanCircuit.Wire (Fin n) C.base.size) : multiCircuitEvalGenCircuit C x (mcWireNode w) =
      wireRealVal x (evalGatePrefix C x C.base.size) w := by
  cases w with
  | const b => cases b <;> simp [mcWireNode, multiCircuitEvalGenCircuit, wireRealVal]
  | input i =>
    have hi := i.isLt; dsimp only [mcWireNode, multiCircuitEvalGenCircuit, wireRealVal]
    repeat rw [dite_eq_right (by dsimp [mcInputNode]; omega)]
    rw [dite_eq_left (by dsimp [mcInputNode]; omega)]
    congr 2; exact Fin.ext (by dsimp [mcInputNode]; omega)
  | gate k =>
    rw [mcWireNode, mcGateOutNode, multiCircuitEvalGenCircuit_gateSlot]
    simp only [mcEvalGateAux, wireRealVal]; cases C.base.gates k <;> simp

private lemma wireRealVal_castLE {n m : ℕ} (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m))
    (x : Fin n → ℝ) (k : Fin C.base.size) (w : BooleanCircuit.Wire (Fin n) k.1) :
    wireRealVal x (evalGatePrefix C x C.base.size) (w.castLE k.isLt.le) =
      wireRealVal x (evalGatePrefix C x k.1) w := by
  cases w with
  | const b => cases b <;> rfl | input _ => rfl
  | gate j => exact evalGatePrefix_congr C x k.1 C.base.size k.isLt.le j

/-- Node `0` of `multiCircuitEvalGenCircuit C x` evaluates to `0`. -/
theorem multiCircuitEvalGenCircuit_zero {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) :
    multiCircuitEvalGenCircuit C x ⟨0, by dsimp [multiCircuitGenSize]; omega⟩ = 0 := by rfl

/-- Node `1` of `multiCircuitEvalGenCircuit C x` evaluates to `1`. -/
theorem multiCircuitEvalGenCircuit_one {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) :
    multiCircuitEvalGenCircuit C x ⟨1, by dsimp [multiCircuitGenSize]; omega⟩ = 1 := by rfl

/-- Node `2` of `multiCircuitEvalGenCircuit C x` evaluates to `3 / 4`. -/
theorem multiCircuitEvalGenCircuit_two {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) :
    multiCircuitEvalGenCircuit C x ⟨2, by dsimp [multiCircuitGenSize]; omega⟩ = 3 / 4 := by rfl

/-- Primary input node `mcInputNode i` evaluates to `clamp01 (x i)`. -/
theorem multiCircuitEvalGenCircuit_input {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) (i : Fin n) :
    multiCircuitEvalGenCircuit C x (mcInputNode i) = clamp01 (x i) := by
  simpa [mcWireNode, wireRealVal] using multiCircuitEvalGenCircuit_wire_aux C x (.input i)

/-- False constant wire evaluates to `0` under `multiCircuitEvalGenCircuit`. -/
theorem multiCircuitEvalGenCircuit_wire_const_false {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) :
    multiCircuitEvalGenCircuit C x (mcWireNode (.const false)) = 0 := by
  simp [multiCircuitEvalGenCircuit_wire_aux, wireRealVal]

/-- True constant wire evaluates to `1` under `multiCircuitEvalGenCircuit`. -/
theorem multiCircuitEvalGenCircuit_wire_const_true {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) :
    multiCircuitEvalGenCircuit C x (mcWireNode (.const true)) = 1 := by
  simp [multiCircuitEvalGenCircuit_wire_aux, wireRealVal]

/-- Input wire `Wire.input i` agrees with `mcInputNode i` under `multiCircuitEvalGenCircuit`. -/
theorem multiCircuitEvalGenCircuit_wire_input {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) (i : Fin n) :
    multiCircuitEvalGenCircuit C x (mcWireNode (.input i)) =
      multiCircuitEvalGenCircuit C x (mcInputNode i) := by rfl

/-- Gate wire `Wire.gate k` agrees with `mcGateOutNode k` under `multiCircuitEvalGenCircuit`. -/
theorem multiCircuitEvalGenCircuit_wire_gate {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) (k : Fin C.base.size) :
    multiCircuitEvalGenCircuit C x (mcWireNode (.gate k)) =
      multiCircuitEvalGenCircuit C x (mcGateOutNode k) := by rfl

/-- Gate-slot equation for complement gates `C.base.gates k = .compl w`. -/
theorem multiCircuitEvalGenCircuit_gateSlot_compl {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) {k : Fin C.base.size}
    {w : BooleanCircuit.Wire (Fin n) k.1} (hg : C.base.gates k = .compl w) (r : Fin 4) :
    multiCircuitEvalGenCircuit C x (mcGateSlot k r) = if r.1 = 3 then
      clamp01 (1 - multiCircuitEvalGenCircuit C x (mcWireNode (w.castLE k.isLt.le)))
    else 0 := by
  rw [multiCircuitEvalGenCircuit_gateSlot, mcEvalGateAux, hg]; dsimp only
  split_ifs with hr
  · rw [evalGatePrefix_succ, hg, evalGateStep, multiCircuitEvalGenCircuit_wire_aux,
    wireRealVal_castLE]
  · rfl

/-- Gate-slot equation for disjunction gates `C.base.gates k = .sup w₁ w₂`. -/
theorem multiCircuitEvalGenCircuit_gateSlot_sup {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) {k : Fin C.base.size}
    {w₁ w₂ : BooleanCircuit.Wire (Fin n) k.1} (hg : C.base.gates k = .sup w₁ w₂) (r : Fin 4) :
    multiCircuitEvalGenCircuit C x (mcGateSlot k r) = if r.1 = 3 then
      clamp01 (multiCircuitEvalGenCircuit C x (mcWireNode (w₁.castLE k.isLt.le)) +
        multiCircuitEvalGenCircuit C x (mcWireNode (w₂.castLE k.isLt.le)))
    else 0 := by
  rw [multiCircuitEvalGenCircuit_gateSlot, mcEvalGateAux, hg]; dsimp only
  split_ifs with hr
  · rw [evalGatePrefix_succ, hg, evalGateStep, multiCircuitEvalGenCircuit_wire_aux,
      multiCircuitEvalGenCircuit_wire_aux, wireRealVal_castLE, wireRealVal_castLE]
  · rfl

/-- Gate-slot equation for conjunction gates `C.base.gates k = .inf w₁ w₂`. -/
theorem multiCircuitEvalGenCircuit_gateSlot_inf {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) {k : Fin C.base.size}
    {w₁ w₂ : BooleanCircuit.Wire (Fin n) k.1} (hg : C.base.gates k = .inf w₁ w₂) (r : Fin 4) :
    multiCircuitEvalGenCircuit C x (mcGateSlot k r) =
      if r.1 = 0 then
        clamp01 ((1 / 2 : ℝ) * multiCircuitEvalGenCircuit C x (mcWireNode (w₁.castLE k.isLt.le)))
      else if r.1 = 1 then
        clamp01 ((1 / 2 : ℝ) * multiCircuitEvalGenCircuit C x (mcWireNode (w₂.castLE k.isLt.le)))
      else if r.1 = 2 then
        clamp01 (multiCircuitEvalGenCircuit C x (mcGateSlot k 0) +
          multiCircuitEvalGenCircuit C x (mcGateSlot k 1))
      else if (3 / 4 : ℝ) < multiCircuitEvalGenCircuit C x (mcGateSlot k 2) then 1 else 0 := by
  have hs0 := multiCircuitEvalGenCircuit_gateSlot C x k 0
  have hs1 := multiCircuitEvalGenCircuit_gateSlot C x k 1
  have hs2 := multiCircuitEvalGenCircuit_gateSlot C x k 2
  simp only [mcEvalGateAux, hg, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hs0 hs1 hs2
  rw [multiCircuitEvalGenCircuit_gateSlot, mcEvalGateAux, hg]; dsimp only
  by_cases hr0 : r.1 = 0
  · simp [hr0, multiCircuitEvalGenCircuit_wire_aux, wireRealVal_castLE]
  by_cases hr1 : r.1 = 1
  · simp [hr1, multiCircuitEvalGenCircuit_wire_aux, wireRealVal_castLE]
  by_cases hr2 : r.1 = 2
  · simp [hr2, hs0, hs1]
  simp [hr0, hr1, hr2, evalGatePrefix_succ, hg, evalGateStep, hs2]

/-- Output node `mcOutNode j` agrees with its target wire under `multiCircuitEvalGenCircuit`. -/
theorem multiCircuitEvalGenCircuit_out_eq {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) (j : Fin m) :
    multiCircuitEvalGenCircuit C x (mcOutNode j) =
      multiCircuitEvalGenCircuit C x (mcWireNode (C.outputs j)) := by
  rw [multiCircuitEvalGenCircuit_out_aux, multiCircuitEvalGenCircuit_wire_aux]

/-- Exact evaluation assignment solves `multiCircuitToGenCircuit C` at `ε = 0`. -/
theorem multiCircuitEvalGenCircuit_isApproxGenCircuitSolution {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (x : Fin n → ℝ) :
    IsApproxGenCircuitSolution (multiCircuitToGenCircuit C) 0 (multiCircuitEvalGenCircuit C x) := by
  have hp_bd (v : Fin (multiCircuitGenSize n C.base.size m)) :
      0 ≤ multiCircuitEvalGenCircuit C x v ∧ multiCircuitEvalGenCircuit C x v ≤ 1 := by
    dsimp [multiCircuitEvalGenCircuit]; split_ifs <;> try norm_num
    · exact mcEvalGateAux_bd C x _ _
    · exact wireRealVal_bd x (evalGatePrefix_bd C x C.base.size) _
  refine ⟨hp_bd, fun v ↦ ?_⟩
  by_cases h0 : v.1 = 0; · simp [multiCircuitToGenCircuit, multiCircuitEvalGenCircuit, h0]
  by_cases h1 : v.1 = 1; · simp [multiCircuitToGenCircuit, multiCircuitEvalGenCircuit, h1]
  by_cases h2 : v.1 = 2; · simp [multiCircuitToGenCircuit, multiCircuitEvalGenCircuit, h2]; norm_num
  by_cases h3 : v.1 < 3 + n
  · have hg : multiCircuitToGenCircuit C v = .scale 1 v := by
      simp only [multiCircuitToGenCircuit, h0, h1, h2, h3, ↓reduceDIte]
    rw [hg, GenGate.satisfiesApprox_scale, Rat.cast_one, one_mul,
      clamp01_of_nonneg_of_le_one (hp_bd v).1 (hp_bd v).2, sub_self, abs_zero]
  by_cases h4 : v.1 < 3 + n + 4 * C.base.size
  · set k : Fin C.base.size := ⟨(v.1 - (3 + n)) / 4, by omega⟩; set r := (v.1 - (3 + n)) % 4
    have hslot (s : Fin 4) := multiCircuitEvalGenCircuit_gateSlot C x k s
    have h1eq : multiCircuitEvalGenCircuit C x ⟨1, by dsimp [multiCircuitGenSize]; omega⟩ =
        1 := by simp [multiCircuitEvalGenCircuit]
    have h2eq : multiCircuitEvalGenCircuit C x ⟨2, by dsimp [multiCircuitGenSize]; omega⟩ =
        3 / 4 := by simp [multiCircuitEvalGenCircuit]
    rw [show v = mcGateSlot k ⟨r, Nat.mod_lt _ (by decide)⟩ from
      Fin.ext (by simp [mcGateSlot, k, r]; omega), multiCircuitToGenCircuit_gateSlot_aux]
    have hsucc := evalGatePrefix_succ C x k
    cases hg : C.base.gates k with
    | compl w =>
      rw [hg] at hsucc; dsimp [evalGateStep] at hsucc; simp only [mcGateAux, hg]; split_ifs with hr3
      · rw [GenGate.satisfiesApprox_sub, hslot ⟨r, _⟩, h1eq, multiCircuitEvalGenCircuit_wire_aux,
          wireRealVal_castLE]; simp [mcEvalGateAux, hg, hr3, hsucc]
      · rw [GenGate.satisfiesApprox_const, hslot ⟨r, _⟩]; simp [mcEvalGateAux, hg, hr3]
    | sup w₁ w₂ =>
      rw [hg] at hsucc; dsimp [evalGateStep] at hsucc; simp only [mcGateAux, hg]; split_ifs with hr3
      · rw [GenGate.satisfiesApprox_add, hslot ⟨r, _⟩, multiCircuitEvalGenCircuit_wire_aux,
          multiCircuitEvalGenCircuit_wire_aux, wireRealVal_castLE, wireRealVal_castLE]
        simp [mcEvalGateAux, hg, hr3, hsucc]
      · rw [GenGate.satisfiesApprox_const, hslot ⟨r, _⟩]; simp [mcEvalGateAux, hg, hr3]
    | inf w₁ w₂ =>
      rw [hg] at hsucc; dsimp only [evalGateStep] at hsucc; simp only [mcGateAux, hg]
      split_ifs with hr0 hr1 hr2
      · rw [GenGate.satisfiesApprox_scale, hslot ⟨r, _⟩]
        simp [mcEvalGateAux, hg, hr0, multiCircuitEvalGenCircuit_wire_aux, wireRealVal_castLE]
      · rw [GenGate.satisfiesApprox_scale, hslot ⟨r, _⟩]
        simp [mcEvalGateAux, hg, hr1, multiCircuitEvalGenCircuit_wire_aux, wireRealVal_castLE]
      · rw [GenGate.satisfiesApprox_add, hslot ⟨r, _⟩, hslot 0, hslot 1]
        simp [mcEvalGateAux, hg, hr2]
      · rw [GenGate.satisfiesApprox_cmp, hslot ⟨r, _⟩, hslot 2, h2eq]
        dsimp only [mcEvalGateAux]; rw [hg]; dsimp only
        simp only [hr0, hr1, hr2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
          hsucc]; constructor <;> intro hgt <;> split_ifs <;> linarith
  · set j : Fin m := ⟨v.1 - (3 + n + 4 * C.base.size),
      by have hv := v.isLt; dsimp [multiCircuitGenSize] at hv; omega⟩
    rw [show v = mcOutNode j from Fin.ext (by simp [mcOutNode, j]; omega),
      multiCircuitToGenCircuit_out, GenGate.satisfiesApprox_scale, Rat.cast_one, one_mul,
      multiCircuitEvalGenCircuit_out_aux, multiCircuitEvalGenCircuit_wire_aux,
      clamp01_of_nonneg_of_le_one (wireRealVal_bd x (evalGatePrefix_bd C x C.base.size) _).1
        (wireRealVal_bd x (evalGatePrefix_bd C x C.base.size) _).2, sub_self, abs_zero]

/-- **Exact Boolean `MultiCircuit` compilation theorem**. -/
theorem multiCircuitToGenCircuit_exact {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (v : Fin n → Bool) :
    (∀ p : Fin (multiCircuitGenSize n C.base.size m) → ℝ,
      IsApproxGenCircuitSolution (multiCircuitToGenCircuit C) 0 p →
      (∀ i, p (mcInputNode i) = boolToReal (v i)) →
      ∀ j, p (mcOutNode j) = boolToReal (C.eval v j)) ∧
    ∃ p : Fin (multiCircuitGenSize n C.base.size m) → ℝ,
      IsApproxGenCircuitSolution (multiCircuitToGenCircuit C) 0 p ∧
      (∀ i, p (mcInputNode i) = boolToReal (v i)) ∧
      ∀ j, p (mcOutNode j) = boolToReal (C.eval v j) := by
  have hsound : ∀ p, IsApproxGenCircuitSolution (multiCircuitToGenCircuit C) 0 p →
      (∀ i, p (mcInputNode i) = boolToReal (v i)) →
      ∀ j, p (mcOutNode j) = boolToReal (C.eval v j) := by
    intro p hp hin
    have h0 : p ⟨0, by dsimp [multiCircuitGenSize]; omega⟩ = 0 := by
      simpa [multiCircuitToGenCircuit] using hp.2 ⟨0, by dsimp [multiCircuitGenSize]; omega⟩
    have h1 : p ⟨1, by dsimp [multiCircuitGenSize]; omega⟩ = 1 := by
      simpa [multiCircuitToGenCircuit, sub_eq_zero] using
        hp.2 ⟨1, by dsimp [multiCircuitGenSize]; omega⟩
    have h2 : p ⟨2, by dsimp [multiCircuitGenSize]; omega⟩ = 3 / 4 := by
      have h := hp.2 ⟨2, by dsimp [multiCircuitGenSize]; omega⟩
      simp [multiCircuitToGenCircuit] at h; norm_num at h; linarith
    have hwire : ∀ (k : ℕ) (hk : k ≤ C.base.size) (hg : ∀ u : Fin C.base.size, u.1 < k →
        p (mcGateOutNode u) = boolToReal (C.base.gateVal v u)) (w : BooleanCircuit.Wire (Fin n) k),
        p (mcWireNode (w.castLE hk)) = boolToReal
          (w.evalVal v fun u ↦ C.base.gateVal v ⟨u.1, Nat.lt_of_lt_of_le u.isLt hk⟩) := by
      intro k hk hg w; cases w with
      | const b => cases b <;> [simpa [mcWireNode, BooleanCircuit.Wire.castLE_def] using h0;
          simpa [mcWireNode, BooleanCircuit.Wire.castLE_def] using h1]
      | input i => simp [mcWireNode, BooleanCircuit.Wire.castLE_def, hin i]
      | gate u => rw [BooleanCircuit.Wire.castLE_gate, mcWireNode, BooleanCircuit.Wire.evalVal_gate]
                  exact hg (u.castLE hk) u.isLt
    have hgates : ∀ (m₀ : ℕ) (hm : m₀ < C.base.size),
        p (mcGateOutNode ⟨m₀, hm⟩) = boolToReal (C.base.gateVal v ⟨m₀, hm⟩) := by
      intro m₀; induction m₀ using Nat.strong_induction_on with
      | ind m₀ ih =>
        intro hm; let k : Fin C.base.size := ⟨m₀, hm⟩
        have hih (u : Fin C.base.size) (hu : u.1 < k.1) := ih u.1 hu u.isLt
        have hsat (s : Fin 4) (t : ℕ) (ht : s.1 = t) :
            (mcGateAux C k t).SatisfiesApprox 0 p (mcGateSlot k s) :=
          ht ▸ multiCircuitToGenCircuit_gateSlot_aux C k s ▸ hp.2 (mcGateSlot k s)
        rw [C.base.gateVal_eq v k, mcGateOutNode]; have hs := hsat 3 3 rfl
        cases hg : C.base.gates k with
        | compl w =>
          simp only [mcGateAux, hg, ↓reduceIte, GenGate.satisfiesApprox_sub] at hs
          rw [h1, hwire k.1 k.isLt.le hih w] at hs
          rw [BooleanCircuit.Gate.evalVal_compl, boolToReal_compl]; linarith [abs_nonpos_iff.mp hs]
        | sup w₁ w₂ =>
          simp only [mcGateAux, hg, ↓reduceIte, GenGate.satisfiesApprox_add] at hs
          rw [hwire k.1 k.isLt.le hih w₁, hwire k.1 k.isLt.le hih w₂] at hs
          rw [BooleanCircuit.Gate.evalVal_sup, boolToReal_sup]; linarith [abs_nonpos_iff.mp hs]
        | inf w₁ w₂ =>
          have hs0 := hsat 0 0 rfl; have hs1 := hsat 1 1 rfl; have hs2 := hsat 2 2 rfl
          simp only [mcGateAux, hg, (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1),
            (by decide : (3 : ℕ) ≠ 2), (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0),
            (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, GenGate.satisfiesApprox_cmp,
            GenGate.satisfiesApprox_scale, GenGate.satisfiesApprox_add] at hs hs0 hs1 hs2
          rw [hwire k.1 k.isLt.le hih w₁] at hs0; rw [hwire k.1 k.isLt.le hih w₂] at hs1
          have hp0 := sub_eq_zero.mp (abs_nonpos_iff.mp hs0)
          have hp1 := sub_eq_zero.mp (abs_nonpos_iff.mp hs1)
          have hp2 := sub_eq_zero.mp (abs_nonpos_iff.mp hs2)
          norm_num at hp0 hp1; rw [hp0, hp1] at hp2; rw [hp2, h2] at hs
          have hbd := hp.1 (mcGateSlot k 3); rw [BooleanCircuit.Gate.evalVal_inf]
          cases b₁ : w₁.evalVal v _ <;> cases b₂ : w₂.evalVal v _ <;>
            simp [b₁, b₂, boolToReal] at hs ⊢ <;> norm_num at hs <;> linarith [hbd.1, hbd.2]
    intro j; have hs := hp.2 (mcOutNode j)
    rw [multiCircuitToGenCircuit_out, GenGate.satisfiesApprox_scale, Rat.cast_one, one_mul] at hs
    have hw := hwire C.base.size le_rfl (fun u _ ↦ hgates u.1 u.isLt) (C.outputs j)
    rw [BooleanCircuit.Wire.castLE_rfl] at hw; rw [hw] at hs
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp hs), clamp01_boolToReal, C.eval_def,
      BooleanCircuit.Circuit.wireVal_def]
  have hin (i : Fin n) : multiCircuitEvalGenCircuit C (fun k ↦ boolToReal (v k))
      (mcInputNode i) = boolToReal (v i) := by
    rw [multiCircuitEvalGenCircuit_input, clamp01_boolToReal]
  exact ⟨hsound, multiCircuitEvalGenCircuit C (fun i ↦ boolToReal (v i)),
    multiCircuitEvalGenCircuit_isApproxGenCircuitSolution C _, hin,
    hsound _ (multiCircuitEvalGenCircuit_isApproxGenCircuitSolution C _) hin⟩

/-- On Boolean inputs `fun i ↦ boolToReal (v i)`, `multiCircuitEvalGenCircuit` computes
`C.eval v`. -/
theorem multiCircuitEvalGenCircuit_out_bool {n m : ℕ}
    (C : BooleanCircuit.MultiCircuit (Fin n) (Fin m)) (v : Fin n → Bool) (j : Fin m) :
    multiCircuitEvalGenCircuit C (fun i ↦ boolToReal (v i)) (mcOutNode j) =
      boolToReal (C.eval v j) :=
  (multiCircuitToGenCircuit_exact C v).1 _
    (multiCircuitEvalGenCircuit_isApproxGenCircuitSolution C _)
    (fun i ↦ by rw [multiCircuitEvalGenCircuit_input, clamp01_boolToReal]) j

/-- Concrete 3-node comparator generalized circuit `const (3/4), const (1/4), cmp 0 1`. -/
@[expose] def witnessGenCircuit : GenCircuit 3 := ![.const (3 / 4), .const (1 / 4), .cmp 0 1]

/-- Definitional expansion of `witnessGenCircuit`. -/
theorem witnessGenCircuit_def :
    witnessGenCircuit = ![.const (3 / 4), .const (1 / 4), .cmp 0 1] := rfl

/-- **Positive gadget witness**: `witnessGenCircuit` solves `(3/4, 1/4, 1)` at `M = 4`. -/
theorem exists_witnessGenCircuit_polymatrix_nash :
    ∃ x : ∀ _ : Fin 3 ⊕ Fin 3, Fin 2 → ℝ,
      (genCircuitPolymatrixGame witnessGenCircuit 4).IsMixedNash x ∧
      IsApproxGenCircuitSolution witnessGenCircuit 0 (fun v ↦ x (Sum.inl v) 0) ∧
      x (Sum.inl 0) 0 = 3 / 4 ∧ x (Sum.inl 1) 0 = 1 / 4 ∧ x (Sum.inl 2) 0 = 1 := by
  obtain ⟨x, hx⟩ := (genCircuitPolymatrixGame witnessGenCircuit 4).exists_isMixedNash
  have hs := genCircuitPolymatrixGame_sound witnessGenCircuit (by norm_num : (0 : ℝ) < 4)
    (PolymatrixGame.isApproxMixedNash_zero_iff.mpr hx)
  rw [mul_zero, zero_div] at hs
  have hx0 : x (Sum.inl 0) 0 = 3 / 4 := by
    have h := hs.2 0; simp [witnessGenCircuit] at h; norm_num at h; linarith
  have hx1 : x (Sum.inl 1) 0 = 1 / 4 := by
    have h := hs.2 1; simp [witnessGenCircuit] at h; norm_num at h; linarith
  refine ⟨x, hx, hs, hx0, hx1, ?_⟩
  have h := hs.2 2; simp only [witnessGenCircuit, Matrix.cons_val, GenGate.satisfiesApprox_cmp] at h
  exact le_antisymm (hs.1 2).2 (by linarith [h.1 (by linarith)])

/-- **Negative sharpness witness (`M = 0`)**: profile with `p_v = q_v = 0` is Nash at `M = 0`
yet fails the circuit. -/
theorem not_genCircuitPolymatrixGame_sound_zero :
    ∃ x : ∀ _ : Fin 3 ⊕ Fin 3, Fin 2 → ℝ,
      (genCircuitPolymatrixGame witnessGenCircuit 0).IsMixedNash x ∧
      ¬ IsApproxGenCircuitSolution witnessGenCircuit 0 (fun v ↦ x (Sum.inl v) 0) := by
  let x := binaryMixedProfile (fun _ : Fin 3 ⊕ Fin 3 ↦ (0 : ℝ))
  have hzero (k l i j) :
      (genCircuitPolymatrixGame witnessGenCircuit 0).payoffMatrix k l i j = 0 := by
    rcases k with k | k <;> rcases l with l | l <;> simp [genCircuitPolymatrixGame]
  refine ⟨x, PolymatrixGame.isMixedNash_iff_pure.mpr ⟨isProbDist_binaryMixedProfile_iff.mpr
    (fun _ ↦ by norm_num), fun k i ↦ ?_⟩, fun hs ↦ by
      have h := hs.2 0; simp [witnessGenCircuit, x] at h; norm_num at h⟩
  classical
  rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward, dotProduct]
  simp [PolymatrixGame.pureActionReward_eq_sum, hzero]

/-- **Negative sharpness witness (large `ε`)**: `(1/4)`-Nash at `M = 1` violating `cmp` at `1/4`. -/
theorem exists_approxNash_violating_cmp_of_large_eps :
    ∃ x : ∀ _ : Fin 3 ⊕ Fin 3, Fin 2 → ℝ,
      (genCircuitPolymatrixGame witnessGenCircuit 1).IsApproxMixedNash (1 / 4) x ∧
      ¬ IsApproxGenCircuitSolution witnessGenCircuit (1 / 4) (fun v ↦ x (Sum.inl v) 0) := by
  let p : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]; let q : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
  refine ⟨binaryMixedProfile (Sum.elim p q), ⟨isProbDist_binaryMixedProfile_iff.mpr ?_,
    fun k i ↦ ?_⟩, fun hs ↦ by have h := hs.2 2; simp [witnessGenCircuit, p] at h; norm_num at h⟩
  · rintro (v | v) <;> fin_cases v <;> norm_num [p, q]
  · rw [PolymatrixGame.mixedPayoff_binaryMixedProfile]; rcases k with v | v
    · have hsub := genCircuitPolymatrixGame_pureActionReward_inl_sub witnessGenCircuit 1 p q v
      fin_cases i <;> fin_cases v <;> norm_num [p, q] at hsub ⊢ <;> linarith
    · have hsub := genCircuitPolymatrixGame_pureActionReward_inr_sub_aux witnessGenCircuit 1 p q v
      fin_cases i <;> fin_cases v <;> simp [witnessGenCircuit, genGateResidual, p, q] at hsub ⊢ <;>
        linarith

/-- Explicit two-bit path successor circuit on `{0, 1}^2`: `00 ↦ 01 ↦ 10 ↦ 11 ↦ 11`. -/
@[expose] def twoBitPathSuccCircuit : BooleanCircuit.MultiCircuit (Fin 2) (Fin 2) where
  base := { size := 4, output := .gate ⟨2, by decide⟩, gates := fun k ↦
    if _ : k.1 = 0 then .inf (.input 0) (.input 1) else if _ : k.1 = 1 then .compl (.input 0)
    else if _ : k.1 = 2 then .sup (.gate ⟨0, by omega⟩) (.gate ⟨1, by omega⟩)
    else .sup (.input 0) (.input 1) }
  outputs := fun j ↦ if j = 0 then .gate ⟨2, by decide⟩ else .gate ⟨3, by decide⟩

/-- Definitional expansion of `twoBitPathSuccCircuit`. -/
theorem twoBitPathSuccCircuit_def : twoBitPathSuccCircuit =
    { base := { size := 4, output := .gate ⟨2, by decide⟩, gates := fun k ↦
        if _ : k.1 = 0 then .inf (.input 0) (.input 1) else if _ : k.1 = 1 then .compl (.input 0)
        else if _ : k.1 = 2 then .sup (.gate ⟨0, by omega⟩) (.gate ⟨1, by omega⟩)
        else .sup (.input 0) (.input 1) }
      outputs := fun j ↦ if j = 0 then .gate ⟨2, by decide⟩ else .gate ⟨3, by decide⟩ } := rfl

/-- The underlying Boolean circuit size of `twoBitPathSuccCircuit` is `4`. -/
@[simp, grind =] theorem twoBitPathSuccCircuit_base_size :
    twoBitPathSuccCircuit.base.size = 4 := rfl

/-- `twoBitPathSuccCircuit` realizes the saturating 2-bit path successor `00 ↦ 01 ↦ 10 ↦ 11`. -/
@[simp] theorem twoBitPathSuccCircuit_eval (v : Fin 2 → Bool) :
    twoBitPathSuccCircuit.eval v 0 = ((v 0 && v 1) || !v 0) ∧
      twoBitPathSuccCircuit.eval v 1 = (v 0 || v 1) := by
  have h01 : twoBitPathSuccCircuit.base.gateVal v ⟨0, by decide⟩ = (v 0 && v 1) ∧
      twoBitPathSuccCircuit.base.gateVal v ⟨1, by decide⟩ = !v 0 :=
    ⟨by rw [BooleanCircuit.Circuit.gateVal_eq]; rfl, by rw [BooleanCircuit.Circuit.gateVal_eq]; rfl⟩
  have h2 : twoBitPathSuccCircuit.base.gateVal v ⟨2, by decide⟩ = ((v 0 && v 1) || !v 0) := by
    rw [BooleanCircuit.Circuit.gateVal_eq, show twoBitPathSuccCircuit.base.gates ⟨2, by decide⟩ =
        .sup (.gate ⟨0, by decide⟩) (.gate ⟨1, by decide⟩) from rfl,
      BooleanCircuit.Gate.evalVal_sup, BooleanCircuit.Wire.evalVal_gate,
      BooleanCircuit.Wire.evalVal_gate]; exact congrArg₂ (· || ·) h01.1 h01.2
  rw [BooleanCircuit.MultiCircuit.eval_def, BooleanCircuit.MultiCircuit.eval_def,
    show twoBitPathSuccCircuit.outputs 0 = .gate ⟨2, by decide⟩ from rfl,
    show twoBitPathSuccCircuit.outputs 1 = .gate ⟨3, by decide⟩ from rfl,
    BooleanCircuit.Circuit.wireVal_gate, BooleanCircuit.Circuit.wireVal_gate]
  exact ⟨h2, by rw [BooleanCircuit.Circuit.gateVal_eq]; rfl⟩

/-- Exact generalized-circuit realization of `twoBitPathSuccCircuit`. -/
theorem exists_twoBitPath_genCircuit_solution (v : Fin 2 → Bool) :
    ∃ p : Fin (multiCircuitGenSize 2 twoBitPathSuccCircuit.base.size 2) → ℝ,
      IsApproxGenCircuitSolution (multiCircuitToGenCircuit twoBitPathSuccCircuit) 0 p ∧
      (∀ i, p (mcInputNode i) = boolToReal (v i)) ∧ ∀ j, p (mcOutNode j) =
        boolToReal (twoBitPathSuccCircuit.eval v j) :=
  (multiCircuitToGenCircuit_exact twoBitPathSuccCircuit v).2

end GameTheory
