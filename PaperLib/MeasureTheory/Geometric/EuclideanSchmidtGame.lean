module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.ProductMeasure

/-! # Schmidt's $(\alpha, \gamma)$-Game on Closed Subsets of $\mathbb{R}^d$
Layer 3 development of W. M. Schmidt's $(\alpha, \gamma)$-game on closed subsets
$K \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), together with a reusable $N$-ary
disjoint ball-tree Mass Distribution Theorem and complete proofs under standard Lean axioms of all
four classical properties of $\alpha$-winning sets from Schmidt (1966).

## Main declarations
- `ClosedBall`, `ClosedBall.toSet`, `ClosedBall.diam_toSet_eq_two_mul_radius`,
  `ClosedBall.toSet_subset_toSet_iff`, `IsPosBall`, `IsLegalMove`.
- `AliceStrategy`, `BobStrategy`, `playAlice`, `prefixAlice`, `playBob`, `prefixBob`,
  `playStrategies`, `IsLegalBobPrefix`, `IsLegalAlicePrefix`, `IsLegalPlay`,
  `IsLegalAliceStrategy`, `IsLegalBobStrategy`, `isLegalPlay_playStrategies`.
- `existsUnique_mem_iInter_of_isLegalPlay`, `IsLegalPlay.limitPoint`,
  `IsLegalPlay.limitPoint_mem_of_isClosed`.
- `IsWinningAliceStrategy`, `IsSchmidtWinningOn`, `IsAlphaWinningOn`, `IsWinningOn`,
  monotonicity, `isAlphaWinningOn_univ`, `not_isAlphaWinningOn_empty`, and nontrivial witnesses.
- `ofReal_le_dimH_of_ballTree`, `ofReal_le_dimH_of_ballTree_separated`: reusable $N$-ary
  ball-tree Mass Distribution Theorem yielding Hausdorff dimension lower bounds via Frostman
  pushforward of the uniform product measure on $\mathbb{N} \to \mathrm{Fin}\,N$.
- Schmidt (1966) structural properties:
  - Full Hausdorff dimension: `IsAlphaWinningOn.dimH_inter_eq`, `IsAlphaWinningOn.dimH_eq`,
    `IsWinningOn.dimH_inter_eq`, `IsWinningOn.dimH_eq`.
  - Monotonicity in $\alpha$: `IsSchmidtWinningOn.of_le_alpha_mul`, `IsAlphaWinningOn.mono_alpha`.
  - Countable intersection: `IsAlphaWinningOn.iInter_nat`, `IsAlphaWinningOn.iInter`,
    `IsAlphaWinningOn.sInter`, `IsAlphaWinningOn.inter`.
  - Upper threshold $\alpha > 1/2$ on $\mathbb{R}^d$: `not_isAlphaWinningOn_univ_of_one_half_lt`. -/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace EuclideanSchmidtGame

/-! ### Closed Euclidean balls and legal moves -/
/-- A closed Euclidean ball in $\mathbb{R}^d$ specified by its center and signed radius,
without `Prop` fields. -/
@[ext] structure ClosedBall (d : ℕ) where
  /-- The center of the ball in $\mathbb{R}^d$. -/
  center : EuclideanSpace ℝ (Fin d)
  /-- The signed radius of the ball. -/
  radius : ℝ
/-- `ClosedBall d` is nontrivial, witnessed by balls of radius `0` and `1` centered at `0`. -/
instance instNontrivialClosedBall (d : ℕ) : Nontrivial (ClosedBall d) :=
  ⟨⟨⟨0, 0⟩, ⟨0, 1⟩, fun h ↦ by have := congrArg ClosedBall.radius h; norm_num at this⟩⟩

namespace ClosedBall
variable {d : ℕ} (B : ClosedBall d)

/-- The underlying closed metric ball `Metric.closedBall B.center B.radius` in $\mathbb{R}^d$. -/
noncomputable def toSet : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall B.center B.radius
theorem toSet_def : B.toSet = Metric.closedBall B.center B.radius := rfl
@[simp, grind =] theorem mem_toSet_iff {B : ClosedBall d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B.toSet ↔ dist x B.center ≤ B.radius := Metric.mem_closedBall
/-- Every `ClosedBall` represents a closed subset of $\mathbb{R}^d$. -/
theorem isClosed_toSet : IsClosed B.toSet := Metric.isClosed_closedBall
/-- Every `ClosedBall` represents a compact subset of $\mathbb{R}^d$. -/
theorem isCompact_toSet : IsCompact B.toSet := isCompact_closedBall B.center B.radius
@[simp, grind =] theorem nonempty_toSet_iff : B.toSet.Nonempty ↔ 0 ≤ B.radius :=
  Metric.nonempty_closedBall
/-- The center of a nonnegative-radius ball belongs to its underlying set. -/
theorem center_mem_toSet {B : ClosedBall d} (hB : 0 ≤ B.radius) : B.center ∈ B.toSet :=
  Metric.mem_closedBall_self hB

/-- For $d > 0$ and $r \ge 0$, the diameter of a closed Euclidean ball of radius $r$ is $2r$. -/
theorem diam_toSet_eq_two_mul_radius (hd : 0 < d) {B : ClosedBall d} (hB : 0 ≤ B.radius) :
    Metric.diam B.toSet = 2 * B.radius := by
  have : NeZero d := ⟨hd.ne'⟩
  exact Metric.diam_closedBall_eq B.center hB

/-- Triangle-inequality sufficient condition for inclusion of closed Euclidean balls. -/
theorem toSet_subset_toSet_of_dist_add_le {P Q : ClosedBall d}
    (h : dist P.center Q.center + P.radius ≤ Q.radius) : P.toSet ⊆ Q.toSet :=
  Metric.closedBall_subset_closedBall' (by linarith)

/-- Exact inclusion characterization of closed Euclidean balls in $\mathbb{R}^d$ for $d > 0$ and
$P.\mathrm{radius} \ge 0$: $\overline{B}(c_1, r_1) \subseteq \overline{B}(c_2, r_2)$ iff
$\mathrm{dist}(c_1, c_2) + r_1 \le r_2$. -/
theorem toSet_subset_toSet_iff (hd : 0 < d) {P Q : ClosedBall d} (hP : 0 ≤ P.radius) :
    P.toSet ⊆ Q.toSet ↔ dist P.center Q.center + P.radius ≤ Q.radius := by
  refine ⟨fun hsub ↦ ?_, toSet_subset_toSet_of_dist_add_le⟩
  by_cases hceq : P.center = Q.center
  · let u : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 0)
    have hu_norm : ‖u‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hd⟩]
      · simp [u]
      · intro b _ hb; have hne : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0); simp [u, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hyQ := mem_toSet_iff.mp (hsub (by
      rw [mem_toSet_iff, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hP,
        hu_norm, mul_one] : P.center + P.radius • u ∈ P.toSet))
    rw [← hceq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hP, hu_norm,
      mul_one] at hyQ
    rwa [hceq, dist_self, zero_add]
  · let v : EuclideanSpace ℝ (Fin d) := P.center - Q.center
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hceq)
    let y : EuclideanSpace ℝ (Fin d) := P.center + (P.radius / ‖v‖) • v
    have hyQ := mem_toSet_iff.mp (hsub (by
      rw [mem_toSet_iff, dist_eq_norm, show y - P.center = (P.radius / ‖v‖) • v by simp [y],
        norm_smul, Real.norm_of_nonneg (div_nonneg hP hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']))
    have hsub_Q : y - Q.center = (1 + P.radius / ‖v‖) • v := by
      dsimp only [y, v]; rw [add_smul, one_smul]; abel
    rw [dist_eq_norm, hsub_Q, norm_smul,
      Real.norm_of_nonneg (add_nonneg zero_le_one (div_nonneg hP hv_pos.le)), add_mul, one_mul,
      div_mul_cancel₀ _ hv_pos.ne'] at hyQ
    rwa [dist_eq_norm]

end ClosedBall

/-- Predicate asserting that a closed ball has strictly positive radius. -/
def IsPosBall {d : ℕ} (B : ClosedBall d) : Prop := 0 < B.radius
theorem isPosBall_def {d : ℕ} (B : ClosedBall d) : IsPosBall B = (0 < B.radius) := rfl
@[simp, grind =] theorem isPosBall_iff {d : ℕ} (B : ClosedBall d) :
    IsPosBall B ↔ 0 < B.radius := .rfl
/-- Strict positivity of the radius extracted from `IsPosBall`. -/
theorem IsPosBall.radius_pos {d : ℕ} {B : ClosedBall d} (h : IsPosBall B) : 0 < B.radius := h
/-- Nonnegativity of the radius extracted from `IsPosBall`. -/
theorem IsPosBall.radius_nonneg {d : ℕ} {B : ClosedBall d} (h : IsPosBall B) : 0 ≤ B.radius := h.le
/-- Nonemptiness of the underlying set of a positive-radius ball. -/
theorem IsPosBall.nonempty_toSet {d : ℕ} {B : ClosedBall d} (h : IsPosBall B) : B.toSet.Nonempty :=
  B.nonempty_toSet_iff.mpr h.radius_nonneg
/-- Witness that positive-radius closed balls exist in every dimension `d`. -/
theorem exists_isPosBall (d : ℕ) : ∃ B : ClosedBall d, IsPosBall B :=
  ⟨⟨0, 1⟩, by rw [isPosBall_iff]; norm_num⟩
/-- Witness that non-positive-radius closed balls exist in every dimension `d`. -/
theorem exists_not_isPosBall (d : ℕ) : ∃ B : ClosedBall d, ¬ IsPosBall B :=
  ⟨⟨0, 0⟩, by rw [isPosBall_iff]; norm_num⟩

/-- One legal shrinking move on `K` with ratio `ρ`: `Q` has positive radius, center in `K`,
`Q.toSet ⊆ P.toSet`, and `Q.radius = ρ * P.radius`. -/
def IsLegalMove {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (P Q : ClosedBall d) : Prop :=
  IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius
theorem isLegalMove_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (P Q : ClosedBall d) :
    IsLegalMove K ρ P Q =
      (IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius) := rfl
@[simp, grind =] theorem isLegalMove_iff {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (P Q : ClosedBall d) :
    IsLegalMove K ρ P Q ↔
      IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius := .rfl

private lemma isLegalMove_concentric {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    {P : ClosedBall d} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hP : IsPosBall P) (hcK : P.center ∈ K) :
    IsLegalMove K ρ P ⟨P.center, ρ * P.radius⟩ :=
  ⟨mul_pos hρ0 hP.radius_pos, hcK,
    Metric.closedBall_subset_closedBall (mul_le_of_le_one_left hP.radius_nonneg hρ1), rfl⟩

/-! ### Full-history strategies, joint plays, and legality predicates -/

/-- Full-history strategy for Alice in $\mathbb{R}^d$: at round `n`, given Bob's moves
`B 0, ..., B n`, returns `A n`. -/
abbrev AliceStrategy (d : ℕ) := ∀ n : ℕ, (Fin (n + 1) → ClosedBall d) → ClosedBall d
/-- Full-history strategy for Bob in $\mathbb{R}^d$: at round `n`, given Alice's moves
`A 0, ..., A (n - 1)`, returns `B n`. -/
abbrev BobStrategy (d : ℕ) := ∀ n : ℕ, (Fin n → ClosedBall d) → ClosedBall d

section StrategyOps
variable {d : ℕ} (τ : AliceStrategy d) (σ : BobStrategy d)
/-- Sequence of Alice's responses under `τ` against Bob's sequence `B`. -/
def playAlice (B : ℕ → ClosedBall d) (n : ℕ) : ClosedBall d := τ n (fun i : Fin (n + 1) ↦ B i.val)
theorem playAlice_def (B : ℕ → ClosedBall d) :
    playAlice τ B = fun n ↦ τ n (fun i : Fin (n + 1) ↦ B i.val) := rfl
@[simp, grind =] theorem playAlice_apply (B : ℕ → ClosedBall d) (n : ℕ) :
    playAlice τ B n = τ n (fun i : Fin (n + 1) ↦ B i.val) := rfl
/-- Finite prefix of Alice's responses under `τ` to Bob's length-`(n + 1)` prefix `B`. -/
def prefixAlice {n : ℕ} (B : Fin (n + 1) → ClosedBall d) (k : Fin n) : ClosedBall d :=
  τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩)
theorem prefixAlice_def {n : ℕ} (B : Fin (n + 1) → ClosedBall d) : prefixAlice τ B =
    fun k : Fin n ↦ τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := rfl
@[simp, grind =] theorem prefixAlice_apply {n : ℕ} (B : Fin (n + 1) → ClosedBall d) (k : Fin n) :
    prefixAlice τ B k = τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := rfl
/-- Sequence of Bob's moves under `σ` against Alice's sequence `A`. -/
def playBob (A : ℕ → ClosedBall d) (n : ℕ) : ClosedBall d := σ n (fun i : Fin n ↦ A i.val)
theorem playBob_def (A : ℕ → ClosedBall d) :
    playBob σ A = fun n ↦ σ n (fun i : Fin n ↦ A i.val) := rfl
@[simp, grind =] theorem playBob_apply (A : ℕ → ClosedBall d) (n : ℕ) :
    playBob σ A n = σ n (fun i : Fin n ↦ A i.val) := rfl
/-- Finite prefix of Bob's moves under `σ` in response to Alice's length-`n` prefix `A`. -/
def prefixBob {n : ℕ} (A : Fin n → ClosedBall d) (k : Fin n) : ClosedBall d :=
  σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩)
theorem prefixBob_def {n : ℕ} (A : Fin n → ClosedBall d) :
    prefixBob σ A = fun k : Fin n ↦ σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩) := rfl
@[simp, grind =] theorem prefixBob_apply {n : ℕ} (A : Fin n → ClosedBall d) (k : Fin n) :
    prefixBob σ A k = σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩) := rfl
end StrategyOps

section JointPlay
variable {d : ℕ} (σ : BobStrategy d) (τ : AliceStrategy d)

/-- Joint infinite play `n ↦ (B n, A n)` produced by Bob's strategy `σ` against Alice's `τ`. -/
def playStrategies (n : ℕ) : ClosedBall d × ClosedBall d :=
  (Nat.rec (motive := fun m ↦ Fin m → ClosedBall d × ClosedBall d) (fun i ↦ Fin.elim0 i)
    (fun m ih i ↦ if h : i.val < m then ih ⟨i.val, h⟩
      else let bn := σ m fun j : Fin m ↦ (ih j).2
        (bn, τ m fun j : Fin (m + 1) ↦ if hj : j.val < m then (ih ⟨j.val, hj⟩).1 else bn))
    (n + 1)) (Fin.last n)

private def playStrategiesRec : (m : ℕ) → Fin m → ClosedBall d × ClosedBall d :=
  Nat.rec (motive := fun m ↦ Fin m → ClosedBall d × ClosedBall d) (fun i ↦ Fin.elim0 i)
    fun m ih i ↦ if h : i.val < m then ih ⟨i.val, h⟩
      else let bn := σ m fun j : Fin m ↦ (ih j).2
        (bn, τ m fun j : Fin (m + 1) ↦ if hj : j.val < m then (ih ⟨j.val, hj⟩).1 else bn)

private lemma playStrategiesRec_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (k : ℕ) (hk : k < m₁) :
    playStrategiesRec σ τ m₂ ⟨k, lt_of_lt_of_le hk hle⟩ = playStrategiesRec σ τ m₁ ⟨k, hk⟩ := by
  induction m₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    change (if h : k < m then playStrategiesRec σ τ m ⟨k, h⟩ else _) = _
    simp only [lt_of_lt_of_le hk hm, ↓reduceDIte]; exact ih

private lemma playStrategies_last (n : ℕ) :
    playStrategies σ τ n = (σ n fun j : Fin n ↦ (playStrategiesRec σ τ n j).2,
      τ n fun j : Fin (n + 1) ↦ if hj : j.val < n then (playStrategiesRec σ τ n ⟨j.val, hj⟩).1
        else σ n fun k : Fin n ↦ (playStrategiesRec σ τ n k).2) := by
  change (if h : n < n then _ else _) = _; simp only [lt_self_iff_false, ↓reduceDIte]; rfl

/-- Bob's move at round `n` in `playStrategies σ τ` equals `playBob σ` applied to Alice's moves. -/
theorem playStrategies_fst_eq_playBob (n : ℕ) :
    (playStrategies σ τ n).1 = playBob σ (fun k ↦ (playStrategies σ τ k).2) n := by
  rw [playStrategies_last, playBob_apply]; dsimp only; congr 1; funext j
  exact congrArg Prod.snd
    (playStrategiesRec_of_le σ τ (Nat.succ_le_of_lt j.isLt) j.val (Nat.lt_succ_self _))

/-- Alice's move at round `n` in `playStrategies σ τ` equals `playAlice τ` on Bob's moves. -/
theorem playStrategies_snd_eq_playAlice (n : ℕ) :
    (playStrategies σ τ n).2 = playAlice τ (fun k ↦ (playStrategies σ τ k).1) n := by
  have hfst := congrArg Prod.fst (playStrategies_last σ τ n)
  rw [playStrategies_last, playAlice_apply]; dsimp only; congr 1; funext j
  by_cases hj : j.val < n
  · simp only [hj, ↓reduceDIte]
    exact congrArg Prod.fst
      (playStrategiesRec_of_le σ τ (Nat.succ_le_of_lt hj) j.val (Nat.lt_succ_self _))
  · simp only [hj, ↓reduceDIte]; rw [show j.val = n by omega, hfst]

/-- Equation characterizing `playStrategies` via `playBob` and `playAlice`. -/
theorem playStrategies_def (n : ℕ) : playStrategies σ τ n =
    (playBob σ (fun k ↦ (playStrategies σ τ k).2) n,
     playAlice τ (fun k ↦ (playStrategies σ τ k).1) n) :=
  Prod.ext (playStrategies_fst_eq_playBob σ τ n) (playStrategies_snd_eq_playAlice σ τ n)

/-- Bob's initial move in `playStrategies σ τ` is `σ 0 Fin.elim0`. -/
@[simp, grind =] theorem playStrategies_zero_fst : (playStrategies σ τ 0).1 = σ 0 Fin.elim0 := by
  rw [playStrategies_fst_eq_playBob, playBob_apply]; congr 1; funext j; exact Fin.elim0 j
end JointPlay

section LegalityDefs
variable {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (α γ : ℝ)

/-- Legality of a finite prefix `(B 0, A 0, ..., A (n - 1), B n)` ending with Bob's move `B n`. -/
def IsLegalBobPrefix (n : ℕ) (B : Fin (n + 1) → ClosedBall d) (A : Fin n → ClosedBall d) : Prop :=
  IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ k : Fin n, IsLegalMove K α (B k.castSucc) (A k)) ∧
    (∀ k : Fin n, IsLegalMove K γ (A k) (B k.succ))
theorem isLegalBobPrefix_def (n : ℕ) (B : Fin (n + 1) → ClosedBall d) (A : Fin n → ClosedBall d) :
    IsLegalBobPrefix K α γ n B A = (IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ k, IsLegalMove K α (B k.castSucc) (A k)) ∧ (∀ k, IsLegalMove K γ (A k) (B k.succ))) := rfl
@[simp, grind =] theorem isLegalBobPrefix_iff (n : ℕ) (B : Fin (n + 1) → ClosedBall d)
    (A : Fin n → ClosedBall d) : IsLegalBobPrefix K α γ n B A ↔ IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ k, IsLegalMove K α (B k.castSucc) (A k)) ∧ (∀ k, IsLegalMove K γ (A k) (B k.succ)) := .rfl
/-- Legality of a finite prefix `(B 0, A 0, ..., B (n - 1), A (n - 1))` ending with Alice. -/
def IsLegalAlicePrefix (n : ℕ) (B A : Fin n → ClosedBall d) : Prop :=
  (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
    (∀ k : Fin n, IsLegalMove K α (B k) (A k)) ∧
    (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove K γ (A k) (B ⟨k.val + 1, hk⟩))
theorem isLegalAlicePrefix_def (n : ℕ) (B A : Fin n → ClosedBall d) :
    IsLegalAlicePrefix K α γ n B A =
      ((∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
        (∀ k, IsLegalMove K α (B k) (A k)) ∧
        (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove K γ (A k) (B ⟨k.val + 1, hk⟩))) := rfl
@[simp, grind =] theorem isLegalAlicePrefix_iff (n : ℕ) (B A : Fin n → ClosedBall d) :
    IsLegalAlicePrefix K α γ n B A ↔
      (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
        (∀ k, IsLegalMove K α (B k) (A k)) ∧
        (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove K γ (A k) (B ⟨k.val + 1, hk⟩)) := .rfl
/-- Legality of an infinite play `(B, A)` in Schmidt's `(α, γ)`-game on `K`. -/
def IsLegalPlay (B A : ℕ → ClosedBall d) : Prop :=
  IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ n, IsLegalMove K α (B n) (A n)) ∧
    (∀ n, IsLegalMove K γ (A n) (B (n + 1)))
theorem isLegalPlay_def (B A : ℕ → ClosedBall d) :
    IsLegalPlay K α γ B A = (IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ n, IsLegalMove K α (B n) (A n)) ∧ (∀ n, IsLegalMove K γ (A n) (B (n + 1)))) := rfl
@[simp, grind =] theorem isLegalPlay_iff (B A : ℕ → ClosedBall d) :
    IsLegalPlay K α γ B A ↔ IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ n, IsLegalMove K α (B n) (A n)) ∧ (∀ n, IsLegalMove K γ (A n) (B (n + 1))) := .rfl
/-- Alice strategy `τ` is legal for `(K, α, γ)` if it answers every legal Bob prefix legally. -/
def IsLegalAliceStrategy (τ : AliceStrategy d) : Prop :=
  ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall d),
    IsLegalBobPrefix K α γ n B (prefixAlice τ B) → IsLegalMove K α (B (Fin.last n)) (τ n B)
theorem isLegalAliceStrategy_def (τ : AliceStrategy d) : IsLegalAliceStrategy K α γ τ =
    (∀ n B, IsLegalBobPrefix K α γ n B (prefixAlice τ B) →
      IsLegalMove K α (B (Fin.last n)) (τ n B)) := rfl
@[simp, grind =] theorem isLegalAliceStrategy_iff (τ : AliceStrategy d) :
    IsLegalAliceStrategy K α γ τ ↔ ∀ n B, IsLegalBobPrefix K α γ n B (prefixAlice τ B) →
      IsLegalMove K α (B (Fin.last n)) (τ n B) := .rfl
/-- Bob strategy `σ` is legal for `(K, α, γ)` if its start is a positive ball centered in `K`
and every subsequent move is a legal `γ`-move on `K`. -/
def IsLegalBobStrategy (σ : BobStrategy d) : Prop :=
  IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧
    ∀ (n : ℕ) (A : Fin (n + 1) → ClosedBall d),
      IsLegalAlicePrefix K α γ (n + 1) (prefixBob σ A) A →
        IsLegalMove K γ (A (Fin.last n)) (σ (n + 1) A)
theorem isLegalBobStrategy_def (σ : BobStrategy d) : IsLegalBobStrategy K α γ σ =
    (IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧ ∀ n A,
      IsLegalAlicePrefix K α γ (n + 1) (prefixBob σ A) A →
        IsLegalMove K γ (A (Fin.last n)) (σ (n + 1) A)) := rfl
@[simp, grind =] theorem isLegalBobStrategy_iff (σ : BobStrategy d) :
    IsLegalBobStrategy K α γ σ ↔ IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧ ∀ n A,
      IsLegalAlicePrefix K α γ (n + 1) (prefixBob σ A) A →
        IsLegalMove K γ (A (Fin.last n)) (σ (n + 1) A) := .rfl
end LegalityDefs

/-- The joint play of a legal Bob strategy `σ` and a legal Alice strategy `τ` is a legal play. -/
theorem isLegalPlay_playStrategies {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ}
    {σ : BobStrategy d} {τ : AliceStrategy d}
    (hσ : IsLegalBobStrategy K α γ σ) (hτ : IsLegalAliceStrategy K α γ τ) :
    IsLegalPlay K α γ (fun n ↦ (playStrategies σ τ n).1) (fun n ↦ (playStrategies σ τ n).2) := by
  set B := fun n ↦ (playStrategies σ τ n).1; set A := fun n ↦ (playStrategies σ τ n).2
  have hB0_eq : B 0 = σ 0 Fin.elim0 := playStrategies_zero_fst σ τ
  have hB0_pos : IsPosBall (B 0) := hB0_eq ▸ hσ.1
  have hB0_mem : (B 0).center ∈ K := hB0_eq ▸ hσ.2.1
  have hstep : ∀ n : ℕ, (∀ k ≤ n, IsLegalMove K α (B k) (A k)) ∧
      (∀ k < n, IsLegalMove K γ (A k) (B (k + 1))) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa [A, B, playStrategies_snd_eq_playAlice] using hτ 0 (fun i ↦ B i.val)
        ⟨by simpa only [Fin.val_zero] using hB0_pos, by simpa only [Fin.val_zero] using hB0_mem,
          fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    | succ n ih =>
      have hprefB : prefixBob σ (fun i : Fin (n + 1) ↦ A i.val) = fun i ↦ B i.val :=
        funext fun i ↦ by
          simpa [B, A, prefixBob_apply, playBob_apply] using
            (playStrategies_fst_eq_playBob σ τ i.val).symm
      have hBn1 : IsLegalMove K γ (A n) (B (n + 1)) := by
        simpa [B, A, playStrategies_fst_eq_playBob] using hσ.2.2 n (fun i ↦ A i.val)
          (hprefB ▸ ⟨fun _ ↦ ⟨hB0_pos, hB0_mem⟩, fun k ↦ ih.1 k.val (Nat.lt_succ_iff.mp k.isLt),
            fun k hk ↦ ih.2 k.val (Nat.lt_of_succ_lt_succ hk)⟩)
      have hB_lt : ∀ k < n + 1, IsLegalMove K γ (A k) (B (k + 1)) := fun k hk ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (ih.2 k) (fun h ↦ h ▸ hBn1)
      have hprefA : prefixAlice τ (fun i : Fin (n + 2) ↦ B i.val) = fun i ↦ A i.val :=
        funext fun i ↦ by
          simpa [A, B, prefixAlice_apply, playAlice_apply] using
            (playStrategies_snd_eq_playAlice σ τ i.val).symm
      have hAn1 : IsLegalMove K α (B (n + 1)) (A (n + 1)) := by
        simpa [A, B, playStrategies_snd_eq_playAlice] using hτ (n + 1) (fun i ↦ B i.val)
          (hprefA ▸ ⟨by simpa only [Fin.val_zero] using hB0_pos,
            by simpa only [Fin.val_zero] using hB0_mem,
            fun k ↦ ih.1 k.val (Nat.lt_succ_iff.mp k.isLt), fun k ↦ hB_lt k.val k.isLt⟩)
      exact ⟨fun k hk ↦ (Nat.eq_or_lt_of_le hk).elim (fun h ↦ h ▸ hAn1)
        (fun h ↦ ih.1 k (Nat.lt_succ_iff.mp h)), hB_lt⟩
  exact ⟨hB0_pos, hB0_mem, fun n ↦ (hstep n).1 n le_rfl,
    fun n ↦ (hstep (n + 1)).2 n (Nat.lt_succ_self n)⟩

/-! ### Properties of legal plays and Cantor intersection -/

section LegalPlayProps
variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ} {B A : ℕ → ClosedBall d}
/-- Every Bob ball in a legal play has positive radius. -/
theorem IsLegalPlay.isPosBall_bob (h : IsLegalPlay K α γ B A) : ∀ n, IsPosBall (B n)
  | 0 => h.1 | n + 1 => (h.2.2.2 n).1
/-- Every Alice ball in a legal play has positive radius. -/
theorem IsLegalPlay.isPosBall_alice (h : IsLegalPlay K α γ B A) (n : ℕ) : IsPosBall (A n) :=
  (h.2.2.1 n).1
/-- Every Bob ball in a legal play is centered in `K`. -/
theorem IsLegalPlay.center_bob_mem (h : IsLegalPlay K α γ B A) : ∀ n, (B n).center ∈ K
  | 0 => h.2.1 | n + 1 => (h.2.2.2 n).2.1
/-- Every Alice ball in a legal play is centered in `K`. -/
theorem IsLegalPlay.center_alice_mem (h : IsLegalPlay K α γ B A) (n : ℕ) : (A n).center ∈ K :=
  (h.2.2.1 n).2.1
/-- Any legal play forces `0 < α`. -/
theorem IsLegalPlay.alpha_pos (h : IsLegalPlay K α γ B A) : 0 < α :=
  pos_of_mul_pos_left ((h.2.2.1 0).2.2.2 ▸ (h.2.2.1 0).1) h.1.radius_nonneg
/-- Any legal play forces `0 < γ`. -/
theorem IsLegalPlay.gamma_pos (h : IsLegalPlay K α γ B A) : 0 < γ :=
  pos_of_mul_pos_left ((h.2.2.2 0).2.2.2 ▸ (h.2.2.2 0).1) (h.2.2.1 0).1.radius_nonneg
/-- Exact geometric formula for the radius of Bob's `n`-th ball in a legal play. -/
theorem IsLegalPlay.radius_bob (h : IsLegalPlay K α γ B A) :
    ∀ n, (B n).radius = (α * γ) ^ n * (B 0).radius
  | 0 => by simp
  | n + 1 => by rw [(h.2.2.2 n).2.2.2, (h.2.2.1 n).2.2.2, h.radius_bob n, pow_succ]; ring
/-- Exact geometric formula for the radius of Alice's `n`-th ball in a legal play. -/
theorem IsLegalPlay.radius_alice (h : IsLegalPlay K α γ B A) (n : ℕ) :
    (A n).radius = α * (α * γ) ^ n * (B 0).radius := by rw [(h.2.2.1 n).2.2.2, h.radius_bob n]; ring
/-- Bob's balls form a decreasing nested sequence. -/
theorem IsLegalPlay.antitone_bob (h : IsLegalPlay K α γ B A) : Antitone (fun n ↦ (B n).toSet) :=
  antitone_nat_of_succ_le fun n ↦ (h.2.2.2 n).2.2.1.trans (h.2.2.1 n).2.2.1
/-- Alice's balls form a decreasing nested sequence. -/
theorem IsLegalPlay.antitone_alice (h : IsLegalPlay K α γ B A) : Antitone (fun n ↦ (A n).toSet) :=
  antitone_nat_of_succ_le fun n ↦ (h.2.2.1 (n + 1)).2.2.1.trans (h.2.2.2 n).2.2.1
/-- Alice's and Bob's balls share the exact same countable intersection. -/
theorem IsLegalPlay.iInter_alice_eq_iInter_bob (h : IsLegalPlay K α γ B A) :
    (⋂ n, (A n).toSet) = ⋂ n, (B n).toSet :=
  Set.Subset.antisymm (Set.iInter_mono fun n ↦ (h.2.2.1 n).2.2.1) (Set.subset_iInter fun n ↦
    (Set.iInter_subset (fun k ↦ (B k).toSet) (n + 1)).trans (h.2.2.2 n).2.2.1)
/-- By Cantor's intersection theorem, the intersection of a legal play is nonempty. -/
theorem IsLegalPlay.nonempty_iInter (h : IsLegalPlay K α γ B A) : (⋂ n, (B n).toSet).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ (B n).toSet)
    (fun n ↦ (h.2.2.2 n).2.2.1.trans (h.2.2.1 n).2.2.1)
    (fun n ↦ (h.isPosBall_bob n).nonempty_toSet)
    (B 0).isCompact_toSet (fun n ↦ (B n).isClosed_toSet)
end LegalPlayProps

/-- When `α * γ < 1`, every legal play determines a unique point in `⋂ n, (B n).toSet`. -/
theorem existsUnique_mem_iInter_of_isLegalPlay {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {α γ : ℝ} {B A : ℕ → ClosedBall d} (hαγ : α * γ < 1) (hplay : IsLegalPlay K α γ B A) :
    ∃! x : EuclideanSpace ℝ (Fin d), x ∈ ⋂ n, (B n).toSet := by
  obtain ⟨x, hx⟩ := hplay.nonempty_iInter; refine ⟨x, hx, fun y hy ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ 2 * ((α * γ) ^ n * (B 0).radius)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hplay.alpha_pos.le hplay.gamma_pos.le) hαγ).mul_const (B 0).radius).const_mul 2
  have hdist : ∀ n, dist y x ≤ 2 * ((α * γ) ^ n * (B 0).radius) := fun n ↦ by
    have hxn := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hx n)
    have hyn := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hy n)
    have htri := dist_triangle y (B n).center x
    rw [dist_comm (B n).center x] at htri; rw [← hplay.radius_bob n]; linarith
  exact dist_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdist) dist_nonneg)

section LimitPoint
variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ} {B A : ℕ → ClosedBall d}
  (hplay : IsLegalPlay K α γ B A) (hαγ : α * γ < 1)
/-- The unique limit point of a legal play when `α * γ < 1`. -/
noncomputable def IsLegalPlay.limitPoint : EuclideanSpace ℝ (Fin d) :=
  (existsUnique_mem_iInter_of_isLegalPlay hαγ hplay).choose
theorem IsLegalPlay.limitPoint_def :
    hplay.limitPoint hαγ = (existsUnique_mem_iInter_of_isLegalPlay hαγ hplay).choose := rfl
/-- The limit point belongs to `⋂ n, (B n).toSet`. -/
theorem IsLegalPlay.limitPoint_mem_iInter_bob : hplay.limitPoint hαγ ∈ ⋂ n, (B n).toSet :=
  (existsUnique_mem_iInter_of_isLegalPlay hαγ hplay).choose_spec.1
/-- The limit point belongs to every Bob ball `B n`. -/
theorem IsLegalPlay.limitPoint_mem_bob (n : ℕ) : hplay.limitPoint hαγ ∈ (B n).toSet :=
  Set.mem_iInter.mp (hplay.limitPoint_mem_iInter_bob hαγ) n
/-- The limit point belongs to every Alice ball `A n`. -/
theorem IsLegalPlay.limitPoint_mem_alice (n : ℕ) : hplay.limitPoint hαγ ∈ (A n).toSet :=
  Set.mem_iInter.mp (hplay.iInter_alice_eq_iInter_bob ▸ hplay.limitPoint_mem_iInter_bob hαγ) n
/-- Uniqueness of the limit point: any element of `⋂ n, (B n).toSet` equals `limitPoint`. -/
theorem IsLegalPlay.limitPoint_unique {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ⋂ n, (B n).toSet) : x = hplay.limitPoint hαγ :=
  (existsUnique_mem_iInter_of_isLegalPlay hαγ hplay).choose_spec.2 x hx
/-- The intersection of Bob's balls equals `{limitPoint}`. -/
theorem IsLegalPlay.iInter_bob_eq_singleton : (⋂ n, (B n).toSet) = {hplay.limitPoint hαγ} := by
  ext x; exact ⟨hplay.limitPoint_unique hαγ, fun hx ↦ hx ▸ hplay.limitPoint_mem_iInter_bob hαγ⟩
/-- The intersection of Alice's balls equals `{limitPoint}`. -/
theorem IsLegalPlay.iInter_alice_eq_singleton : (⋂ n, (A n).toSet) = {hplay.limitPoint hαγ} := by
  rw [hplay.iInter_alice_eq_iInter_bob, hplay.iInter_bob_eq_singleton hαγ]
/-- When `K` is closed, the limit point of every legal play on `K` lies in `K`. -/
theorem IsLegalPlay.limitPoint_mem_of_isClosed (hK : IsClosed K) : hplay.limitPoint hαγ ∈ K := by
  have htend_rad : Tendsto (fun n : ℕ ↦ (α * γ) ^ n * (B 0).radius) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hplay.alpha_pos.le hplay.gamma_pos.le) hαγ).mul_const (B 0).radius
  have htend_dist : Tendsto (fun n : ℕ ↦ dist (B n).center (hplay.limitPoint hαγ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
      rw [dist_comm, ← hplay.radius_bob n]
      exact ClosedBall.mem_toSet_iff.mp (hplay.limitPoint_mem_bob hαγ n)) htend_rad
  exact hK.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.mpr htend_dist)
    (Eventually.of_forall hplay.center_bob_mem)
end LimitPoint

/-! ### Winning predicates, basic closure properties, and witnesses -/

section WinningDefs
variable {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
/-- Alice strategy `τ` is winning for `(K, α, γ, E)` if it is legal on `K` and forces every legal
play's intersection into `E`. -/
def IsWinningAliceStrategy (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (τ : AliceStrategy d) : Prop :=
  IsLegalAliceStrategy K α γ τ ∧
    ∀ B, IsLegalPlay K α γ B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E
theorem isWinningAliceStrategy_def (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (τ : AliceStrategy d) : IsWinningAliceStrategy K α γ E τ = (IsLegalAliceStrategy K α γ τ ∧
      ∀ B, IsLegalPlay K α γ B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E) := rfl
@[simp, grind =] theorem isWinningAliceStrategy_iff (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (τ : AliceStrategy d) : IsWinningAliceStrategy K α γ E τ ↔ IsLegalAliceStrategy K α γ τ ∧
      ∀ B, IsLegalPlay K α γ B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E := .rfl
/-- `E` is `(α, γ)`-winning on `K` if Alice has a winning strategy for `(K, α, γ, E)`. -/
def IsSchmidtWinningOn (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ τ : AliceStrategy d, IsWinningAliceStrategy K α γ E τ
theorem isSchmidtWinningOn_def (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsSchmidtWinningOn K α γ E = ∃ τ : AliceStrategy d, IsWinningAliceStrategy K α γ E τ := rfl
@[simp, grind =] theorem isSchmidtWinningOn_iff (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsSchmidtWinningOn K α γ E ↔ ∃ τ : AliceStrategy d, IsWinningAliceStrategy K α γ E τ := .rfl
/-- `E` is `α`-winning on `K` if it is `(α, γ)`-winning on `K` for every `γ ∈ (0, 1)`. -/
def IsAlphaWinningOn (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → IsSchmidtWinningOn K α γ E
theorem isAlphaWinningOn_def (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsAlphaWinningOn K α E = ∀ γ : ℝ, 0 < γ → γ < 1 → IsSchmidtWinningOn K α γ E := rfl
@[simp, grind =] theorem isAlphaWinningOn_iff (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsAlphaWinningOn K α E ↔ ∀ γ : ℝ, 0 < γ → γ < 1 → IsSchmidtWinningOn K α γ E := .rfl
/-- `E` is winning on `K` if it is `α`-winning on `K` for some `α ∈ (0, 1)`. -/
def IsWinningOn (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E
theorem isWinningOn_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsWinningOn K E = ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E := rfl
@[simp, grind =] theorem isWinningOn_iff (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsWinningOn K E ↔ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E := .rfl
end WinningDefs

section BasicWinningProps
variable {d : ℕ} {K E F : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ}

/-- `(α, γ)`-winning on `K` is upward-closed under set inclusion. -/
theorem IsSchmidtWinningOn.mono_set (hE : IsSchmidtWinningOn K α γ E) (hEF : E ⊆ F) :
    IsSchmidtWinningOn K α γ F :=
  let ⟨τ, hleg, hwin⟩ := hE; ⟨τ, hleg, fun B hplay ↦ (hwin B hplay).trans hEF⟩
/-- `α`-winning on `K` is upward-closed under set inclusion. -/
theorem IsAlphaWinningOn.mono_set (hE : IsAlphaWinningOn K α E) (hEF : E ⊆ F) :
    IsAlphaWinningOn K α F := fun γ hγ0 hγ1 ↦ (hE γ hγ0 hγ1).mono_set hEF
/-- Winning on `K` is upward-closed under set inclusion. -/
theorem IsWinningOn.mono_set (hE : IsWinningOn K E) (hEF : E ⊆ F) : IsWinningOn K F :=
  let ⟨α, hα0, hα1, h⟩ := hE; ⟨α, hα0, hα1, h.mono_set hEF⟩

/-- The whole space `Set.univ` is `(α, γ)`-winning on any `K` for `0 < α ≤ 1`. -/
theorem isSchmidtWinningOn_univ (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsSchmidtWinningOn K α γ Set.univ := by
  refine ⟨fun n B ↦ ⟨(B (Fin.last n)).center, α * (B (Fin.last n)).radius⟩,
    fun n B hpre ↦ ?_, fun _ _ ↦ Set.subset_univ _⟩
  cases n with
  | zero => exact isLegalMove_concentric hα0 hα1 hpre.1 hpre.2.1
  | succ m =>
    exact isLegalMove_concentric hα0 hα1 (hpre.2.2.2 (Fin.last m)).1 (hpre.2.2.2 (Fin.last m)).2.1
/-- The whole space `Set.univ` is `α`-winning on any `K` for `0 < α ≤ 1`. -/
theorem isAlphaWinningOn_univ (hα0 : 0 < α) (hα1 : α ≤ 1) : IsAlphaWinningOn K α Set.univ :=
  fun _ _ _ ↦ isSchmidtWinningOn_univ hα0 hα1
/-- The whole space `Set.univ` is winning on any `K`. -/
theorem isWinningOn_univ : IsWinningOn K Set.univ :=
  ⟨1 / 2, by norm_num, by norm_num, isAlphaWinningOn_univ (by norm_num) (by norm_num)⟩

/-- On any nonempty set `K`, the empty set is never `(α, γ)`-winning when `0 < γ ≤ 1`. -/
theorem not_isSchmidtWinningOn_empty (hK : K.Nonempty) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ¬ IsSchmidtWinningOn K α γ ∅ := by
  rintro ⟨τ, hleg, hwin⟩
  obtain ⟨x₀, hx₀⟩ := hK
  let σ : BobStrategy d := fun n ↦ match n with
    | 0 => fun _ ↦ ⟨x₀, 1⟩
    | m + 1 => fun A ↦ ⟨(A (Fin.last m)).center, γ * (A (Fin.last m)).radius⟩
  have hσ : IsLegalBobStrategy K α γ σ :=
    ⟨by rw [isPosBall_iff]; dsimp [σ]; norm_num, hx₀, fun m A hpre ↦
      isLegalMove_concentric hγ0 hγ1 (hpre.2.1 (Fin.last m)).1 (hpre.2.1 (Fin.last m)).2.1⟩
  have hplay := isLegalPlay_playStrategies hσ hleg
  have hAeq : (fun n ↦ (playStrategies σ τ n).2) =
      playAlice τ (fun n ↦ (playStrategies σ τ n).1) :=
    funext fun n ↦ playStrategies_snd_eq_playAlice σ τ n
  obtain ⟨x, hx⟩ := hplay.nonempty_iInter
  exact hwin _ (hAeq ▸ hplay) hx
/-- On any nonempty set `K`, the empty set is never `α`-winning. -/
theorem not_isAlphaWinningOn_empty (hK : K.Nonempty) : ¬ IsAlphaWinningOn K α ∅ :=
  fun h ↦ not_isSchmidtWinningOn_empty hK (by norm_num) (by norm_num)
    (h (1 / 2) (by norm_num) (by norm_num))
/-- On any nonempty set `K`, the empty set is never winning. -/
theorem not_isWinningOn_empty (hK : K.Nonempty) : ¬ IsWinningOn K ∅ :=
  fun ⟨_, _, _, h⟩ ↦ not_isAlphaWinningOn_empty hK h
/-- Positive witness: on `Set.univ ⊆ ℝ^d`, there exists a winning set. -/
theorem exists_isWinningOn_univ (d : ℕ) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsWinningOn Set.univ E := ⟨Set.univ, isWinningOn_univ⟩
/-- Negative witness: on `Set.univ ⊆ ℝ^d`, there exists a non-winning set. -/
theorem exists_not_isWinningOn_univ (d : ℕ) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), ¬ IsWinningOn Set.univ E :=
  ⟨∅, not_isWinningOn_empty Set.univ_nonempty⟩
end BasicWinningProps

/-! ### Reusable $N$-ary disjoint ball-tree Mass Distribution Theorem -/

section BallTreeMassDistribution

private lemma ballTree_subset_prefix {d N : ℕ} (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    {j k : ℕ} (hjk : j ≤ k) (w : Fin k → Fin N) :
    (B k w).toSet ⊆ (B j (fun i : Fin j ↦ w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩)).toSet := by
  induction k, hjk using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m hm ih =>
    let w' : Fin m → Fin N := fun i ↦ w i.castSucc
    have hsnoc : Fin.snoc w' (w (Fin.last m)) = w := by
      ext i; cases i using Fin.lastCases with | last => simp | cast r => simp [w']
    exact (hsnoc ▸ hnest m w' (w (Fin.last m))).trans (ih w')

private lemma ballTree_pairwise_disjoint {d N : ℕ} (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    (hdisj : ∀ k w (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      Disjoint (B (k + 1) (Fin.snoc w j₁)).toSet (B (k + 1) (Fin.snoc w j₂)).toSet) (k : ℕ) :
    Pairwise (fun w₁ w₂ : Fin k → Fin N ↦ Disjoint (B k w₁).toSet (B k w₂).toSet) := by
  classical
  intro w₁ w₂ hne
  have hex : ∃ m : ℕ, ∃ hm : m < k, w₁ ⟨m, hm⟩ ≠ w₂ ⟨m, hm⟩ := by
    by_contra h; push Not at h; exact hne (funext fun i ↦ h i.val i.isLt)
  let m := Nat.find hex; obtain ⟨hm, hdiff⟩ := Nat.find_spec hex
  have hagree : ∀ i : Fin m, w₁ ⟨i.val, lt_trans i.isLt hm⟩ = w₂ ⟨i.val, lt_trans i.isLt hm⟩ :=
    fun i ↦ by by_contra h; exact Nat.find_min hex i.isLt ⟨lt_trans i.isLt hm, h⟩
  let u : Fin m → Fin N := fun i ↦ w₁ ⟨i.val, lt_trans i.isLt hm⟩
  have h1 : (fun i : Fin (m + 1) ↦ w₁ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
      Fin.snoc u (w₁ ⟨m, hm⟩) := by
    ext i; cases i using Fin.lastCases with | last => simp | cast r => simp [u]
  have h2 : (fun i : Fin (m + 1) ↦ w₂ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
      Fin.snoc u (w₂ ⟨m, hm⟩) := by
    ext i; cases i using Fin.lastCases with | last => simp | cast r => simp [u, hagree r]
  exact (hdisj m u (w₁ ⟨m, hm⟩) (w₂ ⟨m, hm⟩) hdiff).mono
    (h1 ▸ ballTree_subset_prefix B hnest hm w₁) (h2 ▸ ballTree_subset_prefix B hnest hm w₂)

private lemma ballTree_card_inter_closedBall_le {d N : ℕ} {r r₀ : ℝ} (hr0 : 0 < r) (hr₀ : 0 < r₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hdisj_k : ∀ k, Pairwise (fun w₁ w₂ : Fin k → Fin N ↦
      Disjoint (B k w₁).toSet (B k w₂).toSet))
    (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : ρ ≤ r ^ k * r₀)
    (S : Finset (Fin k → Fin N))
    (hS : ∀ w ∈ S, ((B k w).toSet ∩ Metric.closedBall z ρ).Nonempty) : S.card ≤ 3 ^ d := by
  set R : ℝ := r ^ k * r₀; have hR_pos : 0 < R := mul_pos (pow_pos hr0 k) hr₀
  have hsub_big : ∀ w ∈ S, (B k w).toSet ⊆ Metric.closedBall z (3 * R) := fun w hw x hx ↦ by
    obtain ⟨y, hyB, hyz⟩ := hS w hw
    rw [ClosedBall.mem_toSet_iff, hrad] at hx hyB; rw [Metric.mem_closedBall] at hyz ⊢
    have h1 := dist_triangle x (B k w).center y; rw [dist_comm (B k w).center y] at h1
    linarith [dist_triangle x y z]
  set v : ℝ≥0∞ := ENNReal.ofReal (R ^ d) *
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv_ne0 : v ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hR_pos d)).ne'
    (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
  have hv_ne_top : v ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
  have hvol_B : ∀ w : Fin k → Fin N, volume (B k w).toSet = v := fun w ↦ by
    rw [ClosedBall.toSet_def, hrad, Measure.addHaar_closedBall' volume _ hR_pos.le,
      finrank_euclideanSpace_fin]
  have hineq : (S.card : ℝ≥0∞) * v ≤ (3 : ℝ≥0∞) ^ d * v :=
    calc (S.card : ℝ≥0∞) * v = ∑ _w ∈ S, v := by simp
      _ = ∑ w ∈ S, volume (B k w).toSet := Finset.sum_congr rfl fun w _ ↦ (hvol_B w).symm
      _ = volume (⋃ w ∈ S, (B k w).toSet) :=
          (measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisj_k k hne)
            (fun w _ ↦ (B k w).isClosed_toSet.measurableSet)).symm
      _ ≤ volume (Metric.closedBall z (3 * R)) := measure_mono (Set.iUnion₂_subset hsub_big)
      _ = (3 : ℝ≥0∞) ^ d * v := by
          rw [Measure.addHaar_closedBall' volume z (by linarith), finrank_euclideanSpace_fin,
            mul_pow, ENNReal.ofReal_mul (pow_nonneg (by norm_num) d),
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
  exact Nat.cast_le.mp (by
    calc (S.card : ℝ≥0∞)
        = (S.card : ℝ≥0∞) * v * v⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hv_ne0 hv_ne_top, mul_one]
      _ ≤ (3 : ℝ≥0∞) ^ d * v * v⁻¹ := mul_le_mul_left hineq v⁻¹
      _ = ((3 ^ d : ℕ) : ℝ≥0∞) := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hv_ne0 hv_ne_top, mul_one, Nat.cast_pow,
              Nat.cast_ofNat])

private lemma ballTree_branch_existsUnique {d N : ℕ} {r r₀ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hr₀ : 0 < r₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet) (ω : ℕ → Fin N) :
    ∃! x : EuclideanSpace ℝ (Fin d), x ∈ ⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet := by
  have hne : (⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun k ↦ by
        have hsnoc : Fin.snoc (fun i : Fin k ↦ ω i.val) (ω k) =
            fun i : Fin (k + 1) ↦ ω i.val := by
          ext i; cases i using Fin.lastCases with | last => simp | cast j => simp
        exact hsnoc ▸ hnest k (fun i : Fin k ↦ ω i.val) (ω k))
      (fun k ↦ (B k _).nonempty_toSet_iff.mpr
        (by rw [hrad]; exact mul_nonneg (pow_nonneg hr0.le k) hr₀.le))
      (B 0 _).isCompact_toSet (fun k ↦ (B k _).isClosed_toSet)
  obtain ⟨x, hx⟩ := hne; refine ⟨x, hx, fun y hy ↦ ?_⟩
  have htend : Tendsto (fun k : ℕ ↦ 2 * (r ^ k * r₀)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const r₀).const_mul 2
  refine dist_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_) dist_nonneg)
  have hxk := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hx k)
  have hyk := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hy k); rw [hrad] at hxk hyk
  have htri := dist_triangle y (B k (fun i : Fin k ↦ ω i.val)).center x
  rw [dist_comm (B k _).center x] at htri; linarith

private lemma ballTree_continuous_limit {d N : ℕ} {r r₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (π : (ℕ → Fin N) → EuclideanSpace ℝ (Fin d))
    (hπ_mem : ∀ (ω : ℕ → Fin N) (k : ℕ), π ω ∈ (B k (fun i : Fin k ↦ ω i.val)).toSet) :
    Continuous π := by
  rw [continuous_iff_continuousAt]; intro ω₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ 2 * (r ^ k * r₀)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const r₀).const_mul 2
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let U : Set (ℕ → Fin N) := Set.pi (Finset.range k : Set ℕ) fun i ↦ {ω₀ i}
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨U, (isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _).mem_nhds
      (fun _ _ ↦ rfl), fun ω hω ↦ ?_⟩
  have hpref : (fun i : Fin k ↦ ω i.val) = fun i : Fin k ↦ ω₀ i.val :=
    funext fun i ↦ hω i.val (Finset.mem_range.mpr i.isLt)
  have h1 := ClosedBall.mem_toSet_iff.mp (hpref ▸ hπ_mem ω k)
  have h2 := ClosedBall.mem_toSet_iff.mp (hπ_mem ω₀ k); rw [hrad] at h1 h2
  have htri := dist_triangle (π ω) (B k (fun i : Fin k ↦ ω₀ i.val)).center (π ω₀)
  rw [dist_comm (B k _).center (π ω₀)] at htri; linarith

/-- **Reusable $N$-ary Disjoint Ball-Tree Mass Distribution Theorem**: given a nested $N$-ary tree
(`N ≥ 2`) of closed balls in $\mathbb{R}^d$ with radii $r^k r_0$ ($0 < r < 1$, $r_0 > 0$) whose
sibling balls at every node are pairwise disjoint, if every infinite branch intersection lies in
`E`, then $\log N / \log(r^{-1}) \le \dim_{\mathrm{H}} E$. -/
theorem ofReal_le_dimH_of_ballTree {d N : ℕ} (hN : 2 ≤ N)
    {r r₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr₀ : 0 < r₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    (hdisj : ∀ k w (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      Disjoint (B (k + 1) (Fin.snoc w j₁)).toSet (B (k + 1) (Fin.snoc w j₂)).toSet)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hlim : ∀ ω : ℕ → Fin N, (⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet) ⊆ E) :
    ENNReal.ofReal (Real.log N / Real.log r⁻¹) ≤ dimH E := by
  classical
  have hN_pos : (0 : ℕ) < N := lt_of_lt_of_le (by decide) hN
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hN
  have hN_rpos : (0 : ℝ) < N := zero_lt_one.trans hN_gt1
  set s : ℝ := Real.log N / Real.log r⁻¹
  have hs_pos : 0 < s := div_pos (Real.log_pos hN_gt1) (Real.log_pos ((one_lt_inv₀ hr0).mpr hr1))
  have hrs_eq : r ^ s = (N : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hr0]
    have hlogr_ne : Real.log r ≠ 0 := by
      have := Real.log_pos ((one_lt_inv₀ hr0).mpr hr1); rw [Real.log_inv] at this; linarith
    have hexp : Real.log r * s = -Real.log N := by
      dsimp only [s]; rw [Real.log_inv]; field_simp [hlogr_ne]
    rw [hexp, Real.exp_neg, Real.exp_log hN_rpos]
  have hdisj_k := ballTree_pairwise_disjoint B hnest hdisj
  let π : (ℕ → Fin N) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (ballTree_branch_existsUnique hr0 hr1 hr₀ B hrad hnest ω).choose
  have hπ_mem : ∀ (ω : ℕ → Fin N) (k : ℕ), π ω ∈ (B k (fun i : Fin k ↦ ω i.val)).toSet :=
    fun ω k ↦ Set.mem_iInter.mp
      (ballTree_branch_existsUnique hr0 hr1 hr₀ B hrad hnest ω).choose_spec.1 k
  have hπ_cont : Continuous π := ballTree_continuous_limit hr0 hr1 B hrad π hπ_mem
  have hπ_meas : Measurable π := hπ_cont.measurable
  let μ₀ : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N)⟩
  let _ : ∀ _ : ℕ, IsProbabilityMeasure μ₀ := fun _ ↦ hμ₀_prob
  let P : Measure (ℕ → Fin N) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := P.map π
  let cyl : ∀ k : ℕ, (Fin k → Fin N) → Set (ℕ → Fin N) :=
    fun k w ↦ Set.pi (Finset.range k : Set ℕ) fun i ↦ if h : i < k then {w ⟨i, h⟩} else Set.univ
  have hP_cyl : ∀ k w, P (cyl k w) = ((N : ℝ≥0∞)⁻¹) ^ k := fun k w ↦ by
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_congr rfl (g := fun _ ↦ (N : ℝ≥0∞)⁻¹) fun i hi ↦ by
        simp [Finset.mem_range.mp hi, μ₀, smul_apply],
      Finset.prod_const, Finset.card_range]
  set C : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ d * (N : ℝ) / r₀ ^ s)
  have hFrost : IsFrostmanMeasure ν s C (Real.toNNReal r₀) := by
    refine isFrostmanMeasure_of_closedBall_le (Real.toNNReal_pos.mpr hr₀) ENNReal.ofReal_ne_top
      fun z ρ hρ_le ↦ ?_
    have hρ_le_r₀ : (ρ : ℝ) ≤ r₀ := by
      have := NNReal.coe_le_coe.mpr hρ_le; rwa [Real.coe_toNNReal r₀ hr₀.le] at this
    rcases eq_zero_or_pos ρ with rfl | hρ_pos
    · have hle_k : ∀ k : ℕ, ν {z} ≤ ((N : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
        rw [Measure.map_apply hπ_meas (measurableSet_singleton z)]
        by_cases hne : ∃ w : Fin k → Fin N, z ∈ (B k w).toSet
        · obtain ⟨w, hw⟩ := hne
          refine (measure_mono (t := cyl k w) fun ω hω i hi ↦ ?_).trans_eq (hP_cyl k w)
          have hik : i < k := Finset.mem_range.mp hi
          simp only [hik, ↓reduceDIte, Set.mem_singleton_iff]
          have hω_eq : (fun j : Fin k ↦ ω j.val) = w := by
            by_contra hdiff
            exact Set.disjoint_left.mp (hdisj_k k hdiff) (hπ_mem ω k)
              ((Set.mem_singleton_iff.mp hω).symm ▸ hw)
          exact congrFun hω_eq ⟨i, hik⟩
        · push Not at hne
          rw [show π ⁻¹' {z} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
            hne (fun i : Fin k ↦ ω i.val) ((Set.mem_singleton_iff.mp hω) ▸ hπ_mem ω k),
            measure_empty]
          exact zero_le
      have htend_N : Tendsto (fun k : ℕ ↦ ((N : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
          rw [ENNReal.inv_lt_one]; exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hN)
      rw [NNReal.coe_zero, Metric.closedBall_zero,
        le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_N hle_k) zero_le]
      exact zero_le
    · have hρ_rpos : (0 : ℝ) < ρ := hρ_pos
      have hex_n : ∃ n : ℕ, r ^ n * r₀ < (ρ : ℝ) :=
        ((by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const r₀ :
          Tendsto (fun n : ℕ ↦ r ^ n * r₀) atTop (𝓝 0)).eventually (gt_mem_nhds hρ_rpos)).exists
      let n := Nat.find hex_n; have hn_lt : r ^ n * r₀ < (ρ : ℝ) := Nat.find_spec hex_n
      have hn_pos : 0 < n := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero, one_mul] at hn_lt; linarith
      let k := n - 1
      have hρ_gt : r ^ (k + 1) * r₀ < (ρ : ℝ) := (Nat.sub_add_cancel hn_pos) ▸ hn_lt
      have hρ_le_k : (ρ : ℝ) ≤ r ^ k * r₀ := not_lt.mp (Nat.find_min hex_n (by omega))
      set S : Finset (Fin k → Fin N) :=
        Finset.univ.filter fun w ↦ ((B k w).toSet ∩ Metric.closedBall z (ρ : ℝ)).Nonempty
      have hcard_le : S.card ≤ 3 ^ d := ballTree_card_inter_closedBall_le hr0 hr₀ B hrad hdisj_k k z
        hρ_le_k S fun w hw ↦ (Finset.mem_filter.mp hw).2
      have hν_le : ν (Metric.closedBall z (ρ : ℝ)) ≤ (3 : ℝ≥0∞) ^ d * ((N : ℝ≥0∞)⁻¹) ^ k := by
        rw [Measure.map_apply hπ_meas Metric.isClosed_closedBall.measurableSet]
        calc P (π ⁻¹' Metric.closedBall z (ρ : ℝ))
            ≤ P (⋃ w ∈ S, cyl k w) := measure_mono fun ω hω ↦
              Set.mem_iUnion₂.mpr ⟨fun i ↦ ω i.val,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π ω, hπ_mem ω k, hω⟩⟩,
                fun i hi ↦ by simp [Finset.mem_range.mp hi]⟩
          _ ≤ ∑ w ∈ S, P (cyl k w) := measure_biUnion_finset_le S _
          _ = (S.card : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹) ^ k := by simp [hP_cyl]
          _ ≤ (3 : ℝ≥0∞) ^ d * ((N : ℝ≥0∞)⁻¹) ^ k := mul_le_mul_left (by exact_mod_cast hcard_le) _
      have hrpow_bound : ((N : ℝ)⁻¹) ^ k ≤ ((N : ℝ) / r₀ ^ s) * (ρ : ℝ) ^ s := by
        have h1 : (r ^ (k + 1) * r₀) ^ s ≤ (ρ : ℝ) ^ s :=
          Real.rpow_le_rpow (mul_nonneg (pow_nonneg hr0.le _) hr₀.le) hρ_gt.le hs_pos.le
        rw [Real.mul_rpow (pow_nonneg hr0.le _) hr₀.le, ← Real.rpow_natCast r (k + 1),
          ← Real.rpow_mul hr0.le, mul_comm ((k + 1 : ℕ) : ℝ) s, Real.rpow_mul hr0.le, hrs_eq,
          Real.rpow_natCast, pow_succ] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hr₀ s)]
        have h2 := mul_le_mul_of_nonneg_left h1 hN_rpos.le
        have hcancel : (N : ℝ) * (((N : ℝ)⁻¹ ^ k * (N : ℝ)⁻¹) * r₀ ^ s) =
            (N : ℝ)⁻¹ ^ k * r₀ ^ s := by have hne := hN_rpos.ne'; field_simp [hne]
        linarith
      refine hν_le.trans ?_
      rw [show ((N : ℝ≥0∞)⁻¹) ^ k = ENNReal.ofReal (((N : ℝ)⁻¹) ^ k) by
            rw [ENNReal.ofReal_pow (inv_nonneg.mpr hN_rpos.le),
              ENNReal.ofReal_inv_of_pos hN_rpos, ENNReal.ofReal_natCast],
        show (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ d) by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
        show (ρ : ℝ≥0∞) ^ s = ENNReal.ofReal ((ρ : ℝ) ^ s) by
            rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hρ_rpos],
        ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) d),
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (pow_nonneg (by norm_num) d) hN_rpos.le)
          (Real.rpow_nonneg hr₀.le s))]
      exact ENNReal.ofReal_le_ofReal (by
        calc (3 : ℝ) ^ d * (N : ℝ)⁻¹ ^ k
            ≤ (3 : ℝ) ^ d * ((N : ℝ) / r₀ ^ s * (ρ : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_left hrpow_bound (pow_nonneg (by norm_num) d)
          _ = (3 : ℝ) ^ d * (N : ℝ) / r₀ ^ s * (ρ : ℝ) ^ s := by ring)
  have hν_range : ν (Set.range π) ≠ 0 := by
    rw [Measure.map_apply hπ_meas
      (Set.image_univ ▸ (isCompact_univ.image hπ_cont).isClosed.measurableSet),
      Set.preimage_range, measure_univ]
    exact one_ne_zero
  exact (hFrost.ofReal_le_dimH hν_range).trans
    (dimH_mono (Set.range_subset_iff.mpr fun ω ↦
      hlim ω (ballTree_branch_existsUnique hr0 hr1 hr₀ B hrad hnest ω).choose_spec.1))

/-- Separation-distance corollary of `ofReal_le_dimH_of_ballTree`: if sibling centers at level
`k + 1` are separated by at least `c * r ^ k * r₀` with `2 * r < c`, then sibling balls are
pairwise disjoint and $\log N / \log(r^{-1}) \le \dim_{\mathrm{H}} E$. -/
theorem ofReal_le_dimH_of_ballTree_separated {d N : ℕ} (hN : 2 ≤ N)
    {r c r₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 2 * r < c) (hr₀ : 0 < r₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    (hsep : ∀ k w (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      c * r ^ k * r₀ ≤ dist (B (k + 1) (Fin.snoc w j₁)).center
        (B (k + 1) (Fin.snoc w j₂)).center)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hlim : ∀ ω : ℕ → Fin N, (⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet) ⊆ E) :
    ENNReal.ofReal (Real.log N / Real.log r⁻¹) ≤ dimH E := by
  refine ofReal_le_dimH_of_ballTree hN hr0 hr1 hr₀ B hrad hnest (fun k w j₁ j₂ hne ↦ ?_) hlim
  rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [ClosedBall.mem_toSet_iff, hrad] at hx₁ hx₂
  have hdist := hsep k w j₁ j₂ hne
  have htri := dist_triangle (B (k + 1) (Fin.snoc w j₁)).center x
    (B (k + 1) (Fin.snoc w j₂)).center
  rw [dist_comm (B (k + 1) (Fin.snoc w j₁)).center x] at htri
  have hRk_pos : 0 < r ^ k * r₀ := mul_pos (pow_pos hr0 k) hr₀
  have hstrict : 2 * (r ^ (k + 1) * r₀) < c * r ^ k * r₀ := by rw [pow_succ]; nlinarith
  linarith

end BallTreeMassDistribution

/-! ### Part (i): Full Hausdorff dimension of $\alpha$-winning sets -/

section FullHausdorffDimension
private noncomputable def gridSubBall {d : ℕ} (A : ClosedBall d) (m : ℕ)
    (p : Fin d → Fin m) : ClosedBall d :=
  let L : ℝ := A.radius / Real.sqrt d; let h : ℝ := L / m
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ A.center i - L + (2 * (p i : ℝ) + 1) * h),
    (1 / (2 * (m : ℝ) * Real.sqrt d)) * A.radius⟩
private lemma coord_dist_le_dist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dist (x i) (y i) ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  calc dist (x i) (y i) = Real.sqrt (dist (x i) (y i) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (∑ j : Fin d, dist (x j) (y j) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ dist (x j) (y j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
private lemma gridSubBall_subset {d : ℕ} (hd : 0 < d) {A : ClosedBall d} (hA : IsPosBall A)
    {m : ℕ} (hm : 2 ≤ m) (p : Fin d → Fin m) : (gridSubBall A m p).toSet ⊆ A.toSet := by
  intro y hy; rw [ClosedBall.mem_toSet_iff] at hy ⊢
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hm)
  set L : ℝ := A.radius / Real.sqrt d; set h : ℝ := L / m
  have hh_pos : 0 < h := div_pos (div_pos hA.radius_pos hsq_pos) hm_pos
  have hrad_eq : (gridSubBall A m p).radius = h / 2 := by
    dsimp only [gridSubBall, h, L]; field_simp [hm_pos.ne', hsq_pos.ne']
  have hcoord : ∀ i : Fin d, dist (y i) (A.center i) ^ 2 ≤ L ^ 2 := fun i ↦ by
    have hci : |(gridSubBall A m p).center i - A.center i| ≤ L - h := by
      have heq : (gridSubBall A m p).center i - A.center i = (2 * (p i : ℝ) + 1 - m) * h := by
        change (A.center i - L + (2 * (p i : ℝ) + 1) * h) - A.center i = _
        have hmL : (m : ℝ) * h = L := mul_div_cancel₀ L hm_pos.ne'; linarith
      have hp_lo : (0 : ℝ) ≤ p i := Nat.cast_nonneg _
      have hp_hi : (p i : ℝ) + 1 ≤ m := by exact_mod_cast (p i).isLt
      have hLh : L - h = ((m : ℝ) - 1) * h := by dsimp only [h]; field_simp [hm_pos.ne']
      rw [heq, hLh, abs_le]; constructor <;> nlinarith
    have hyi : |y i - (gridSubBall A m p).center i| ≤ h / 2 := by
      rw [← Real.dist_eq]; exact (coord_dist_le_dist y _ i).trans (hy.trans_eq hrad_eq)
    have habs : |y i - A.center i| ≤ L := by
      have htri := abs_add_le (y i - (gridSubBall A m p).center i)
        ((gridSubBall A m p).center i - A.center i)
      rw [sub_add_sub_cancel] at htri; linarith
    rw [Real.dist_eq, sq_abs]
    exact sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2
  rw [EuclideanSpace.dist_eq]
  refine (Real.sqrt_le_sqrt (by
    calc ∑ i : Fin d, dist (y i) (A.center i) ^ 2
        ≤ ∑ _i : Fin d, L ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (d : ℝ) * L ^ 2 := by simp
      _ = A.radius ^ 2 := by
          dsimp only [L]; rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne'])).trans_eq
    (Real.sqrt_sq hA.radius_nonneg)
private lemma gridSubBall_disjoint {d : ℕ} (hd : 0 < d) {A : ClosedBall d} (hA : IsPosBall A)
    {m : ℕ} (hm : 2 ≤ m) {p q : Fin d → Fin m} (hpq : p ≠ q) :
    Disjoint (gridSubBall A m p).toSet (gridSubBall A m q).toSet := by
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hm)
  set L : ℝ := A.radius / Real.sqrt d; set h : ℝ := L / m
  have hh_pos : 0 < h := div_pos (div_pos hA.radius_pos hsq_pos) hm_pos
  have hrad_eq : (1 / (2 * (m : ℝ) * Real.sqrt d)) * A.radius = h / 2 := by
    dsimp only [h, L]; field_simp [hm_pos.ne', hsq_pos.ne']
  obtain ⟨i, hi⟩ : ∃ i : Fin d, p i ≠ q i := by
    by_contra hne; push Not at hne; exact hpq (funext hne)
  have hval_diff : (1 : ℝ) ≤ |(p i : ℝ) - (q i : ℝ)| := by
    rcases lt_or_gt_of_ne (fun hv ↦ hi (Fin.ext hv)) with hlt | hgt
    · have : ((p i).val : ℝ) + 1 ≤ (q i).val := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((q i).val : ℝ) + 1 ≤ (p i).val := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hdist_centers : 2 * h ≤ dist (gridSubBall A m p).center (gridSubBall A m q).center := by
    have hcoord_eq : (gridSubBall A m p).center i - (gridSubBall A m q).center i =
        2 * ((p i : ℝ) - (q i : ℝ)) * h := by
      change (A.center i - L + (2 * (p i : ℝ) + 1) * h) -
        (A.center i - L + (2 * (q i : ℝ) + 1) * h) = _; ring
    have hle := coord_dist_le_dist (gridSubBall A m p).center (gridSubBall A m q).center i
    rw [Real.dist_eq, hcoord_eq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hh_pos] at hle
    nlinarith
  rw [Set.disjoint_left]; intro y hyp hyq; rw [ClosedBall.mem_toSet_iff] at hyp hyq
  change dist y (gridSubBall A m p).center ≤ (1 / (2 * (m : ℝ) * Real.sqrt d)) * A.radius at hyp
  change dist y (gridSubBall A m q).center ≤ (1 / (2 * (m : ℝ) * Real.sqrt d)) * A.radius at hyq
  have htri := dist_triangle (gridSubBall A m p).center y (gridSubBall A m q).center
  rw [dist_comm (gridSubBall A m p).center y] at htri; linarith
private noncomputable def gameBallTreeHist {d : ℕ} (B₀ : ClosedBall d) (m : ℕ)
    (e : Fin (m ^ d) ≃ (Fin d → Fin m)) (τ : AliceStrategy d) :
    ∀ k : ℕ, (Fin k → Fin (m ^ d)) → (Fin (k + 1) → ClosedBall d)
  | 0, _ => fun _ ↦ B₀
  | k + 1, w =>
    let hPrev := gameBallTreeHist B₀ m e τ k (fun i ↦ w i.castSucc)
    Fin.snoc (α := fun _ ↦ ClosedBall d) hPrev (gridSubBall (τ k hPrev) m (e (w (Fin.last k))))
private lemma gameBallTreeHist_snoc {d : ℕ} (B₀ : ClosedBall d) (m : ℕ)
    (e : Fin (m ^ d) ≃ (Fin d → Fin m)) (τ : AliceStrategy d) (k : ℕ)
    (w : Fin k → Fin (m ^ d)) (j : Fin (m ^ d)) :
    gameBallTreeHist B₀ m e τ (k + 1) (Fin.snoc w j) =
      Fin.snoc (α := fun _ ↦ ClosedBall d) (gameBallTreeHist B₀ m e τ k w)
        (gridSubBall (τ k (gameBallTreeHist B₀ m e τ k w)) m (e j)) := by
  dsimp only [gameBallTreeHist]
  rw [show (fun i : Fin k ↦ Fin.snoc (α := fun _ ↦ Fin (m ^ d)) w j i.castSucc) = w from
    funext fun i ↦ by simp, Fin.snoc_last]
private lemma gameBallTreeHist_prefix_agree {d : ℕ} (B₀ : ClosedBall d) (m : ℕ)
    (e : Fin (m ^ d) ≃ (Fin d → Fin m)) (τ : AliceStrategy d) (ω : ℕ → Fin (m ^ d)) :
    ∀ (k : ℕ) (i : Fin (k + 1)),
      gameBallTreeHist B₀ m e τ k (fun r : Fin k ↦ ω r.val) i =
        gameBallTreeHist B₀ m e τ i.val (fun r : Fin i.val ↦ ω r.val) (Fin.last i.val)
  | 0, i => by obtain rfl : i = 0 := Fin.eq_zero i; rfl
  | k + 1, i => by
    cases i using Fin.lastCases with
    | last => rfl
    | cast j =>
      have hsnoc : (fun r : Fin (k + 1) ↦ ω r.val) =
          Fin.snoc (α := fun _ ↦ Fin (m ^ d)) (fun r : Fin k ↦ ω r.val) (ω k) := by
        ext r; cases r using Fin.lastCases with | last => simp | cast s => simp
      rw [hsnoc, gameBallTreeHist_snoc, Fin.snoc_castSucc]
      exact gameBallTreeHist_prefix_agree B₀ m e τ ω k j
private lemma gameBallTreeHist_invariants {d : ℕ} (hd : 0 < d)
    {K : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {B₀ : ClosedBall d}
    (hB₀_pos : IsPosBall B₀) (hB₀_sub : B₀.toSet ⊆ K)
    {m : ℕ} (hm : 2 ≤ m) (e : Fin (m ^ d) ≃ (Fin d → Fin m)) {τ : AliceStrategy d}
    (hτ_leg : IsLegalAliceStrategy K α (1 / (2 * (m : ℝ) * Real.sqrt d)) τ) :
    ∀ (k : ℕ) (w : Fin k → Fin (m ^ d)),
      IsLegalBobPrefix K α (1 / (2 * (m : ℝ) * Real.sqrt d)) k
          (gameBallTreeHist B₀ m e τ k w) (prefixAlice τ (gameBallTreeHist B₀ m e τ k w)) ∧
        (gameBallTreeHist B₀ m e τ k w (Fin.last k)).toSet ⊆ B₀.toSet ∧
        (gameBallTreeHist B₀ m e τ k w (Fin.last k)).radius =
          (α * (1 / (2 * (m : ℝ) * Real.sqrt d))) ^ k * B₀.radius := by
  set γ : ℝ := 1 / (2 * (m : ℝ) * Real.sqrt d)
  have hγ0 : 0 < γ := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hm); positivity
  intro k; induction k with
  | zero =>
    intro w
    exact ⟨⟨hB₀_pos, hB₀_sub (B₀.center_mem_toSet hB₀_pos.radius_nonneg),
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, Set.Subset.rfl, by simp [gameBallTreeHist]⟩
  | succ k ih =>
    intro w
    obtain ⟨hpre_k, hsub_k, hrad_k⟩ := ih (fun i ↦ w i.castSucc)
    let hPrev := gameBallTreeHist B₀ m e τ k (fun i ↦ w i.castSucc)
    have hA_leg := hτ_leg k hPrev hpre_k
    let Bnext := gridSubBall (τ k hPrev) m (e (w (Fin.last k)))
    have hBnext_sub_A := gridSubBall_subset hd hA_leg.1 hm (e (w (Fin.last k)))
    have hBnext_sub_B0 : Bnext.toSet ⊆ B₀.toSet := hBnext_sub_A.trans (hA_leg.2.2.1.trans hsub_k)
    have hBnext_pos : IsPosBall Bnext := mul_pos hγ0 hA_leg.1.radius_pos
    have hBnext_leg : IsLegalMove K γ (τ k hPrev) Bnext :=
      ⟨hBnext_pos, hB₀_sub (hBnext_sub_B0 (Bnext.center_mem_toSet hBnext_pos.radius_nonneg)),
        hBnext_sub_A, rfl⟩
    let hCur : Fin (k + 2) → ClosedBall d := Fin.snoc (α := fun _ ↦ ClosedBall d) hPrev Bnext
    have hCur_cast : ∀ i : Fin (k + 1), hCur i.castSucc = hPrev i := fun i ↦ by simp [hCur]
    have hCur_zero : hCur 0 = hPrev 0 := by simpa only [Fin.castSucc_zero'] using hCur_cast 0
    have hpref_cast : ∀ j : Fin k, prefixAlice τ hCur j.castSucc = prefixAlice τ hPrev j :=
      fun j ↦ by
        rw [prefixAlice_apply, prefixAlice_apply]; congr 1; funext r
        exact hCur_cast ⟨r.val, by have := j.isLt; have := r.isLt; omega⟩
    have hpref_last : prefixAlice τ hCur (Fin.last k) = τ k hPrev := by
      rw [prefixAlice_apply]; congr 1; funext r; exact hCur_cast r
    change IsLegalBobPrefix K α γ (k + 1) hCur (prefixAlice τ hCur) ∧
      (hCur (Fin.last (k + 1))).toSet ⊆ B₀.toSet ∧
      (hCur (Fin.last (k + 1))).radius = (α * γ) ^ (k + 1) * B₀.radius
    refine ⟨⟨hCur_zero ▸ hpre_k.1, hCur_zero ▸ hpre_k.2.1, fun j ↦ ?_, fun j ↦ ?_⟩, ?_, ?_⟩
    · cases j using Fin.lastCases with
      | last => rw [hpref_last, hCur_cast (Fin.last k)]; exact hA_leg
      | cast r => rw [hpref_cast r, hCur_cast r.castSucc]; exact hpre_k.2.2.1 r
    · cases j using Fin.lastCases with
      | last =>
        rw [hpref_last, Fin.succ_last]; dsimp only [hCur]; rw [Fin.snoc_last]; exact hBnext_leg
      | cast r =>
        rw [hpref_cast r, show hCur r.castSucc.succ = hPrev r.succ by
          rw [show r.castSucc.succ = r.succ.castSucc by ext; simp]; exact hCur_cast r.succ]
        exact hpre_k.2.2.2 r
    · dsimp only [hCur]; rw [Fin.snoc_last]; exact hBnext_sub_B0
    · dsimp only [hCur]; rw [Fin.snoc_last]; change γ * (τ k hPrev).radius = _
      rw [hA_leg.2.2.2, hrad_k, pow_succ]; ring

private lemma tendsto_dim_ratio_grid (d : ℕ) (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun m : ℕ ↦
      Real.log ((m ^ d : ℕ) : ℝ) / Real.log (α * (1 / (2 * (m : ℝ) * Real.sqrt d)))⁻¹)
      atTop (𝓝 (d : ℝ)) := by
  set c : ℝ := 2 * Real.sqrt d / α
  have hc_pos : 0 < c := div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))) hα0
  have hden : Tendsto (fun m : ℕ ↦ 1 + Real.log c / Real.log (m : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hlim : Tendsto (fun m : ℕ ↦ (d : ℝ) / (1 + Real.log c / Real.log (m : ℝ)))
      atTop (𝓝 ((d : ℝ) / (1 + 0))) := tendsto_const_nhds.div hden (by norm_num)
  rw [add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hm
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm_gt1
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm_gt1).ne'
  have hinv_eq : (α * (1 / (2 * (m : ℝ) * Real.sqrt d)))⁻¹ = c * (m : ℝ) := by
    dsimp only [c]; field_simp [hα0.ne', hm_pos.ne']
  rw [Nat.cast_pow, Real.log_pow, hinv_eq, Real.log_mul hc_pos.ne' hm_pos.ne']
  field_simp [hlogm_ne]; ring

/-- **Full Hausdorff dimension on intersections**: if $K \subseteq \mathbb{R}^d$ is closed with
nonempty interior, $\alpha \in (0, 1)$, and $E$ is $\alpha$-winning on $K$, then
$\dim_{\mathrm{H}}(E \cap K) = d$. -/
theorem IsAlphaWinningOn.dimH_inter_eq {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hK : IsClosed K) (hint : (interior K).Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hE : IsAlphaWinningOn K α E) : dimH (E ∩ K) = d := by
  have hle : dimH (E ∩ K) ≤ d :=
    (dimH_mono (Set.subset_univ _)).trans_eq
      (by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin])
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact le_antisymm hle (by simp)
  refine le_antisymm hle ?_
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨R₀, hR₀, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let r₀ : ℝ := R₀ / 2; have hr₀_pos : 0 < r₀ := half_pos hR₀
  let B₀ : ClosedBall d := ⟨x₀, r₀⟩
  have hB₀_sub : B₀.toSet ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans (hball_sub.trans interior_subset)
  have hbound : ∀ m : ℕ, 2 ≤ m →
      ENNReal.ofReal (Real.log ((m ^ d : ℕ) : ℝ) /
        Real.log (α * (1 / (2 * (m : ℝ) * Real.sqrt d)))⁻¹) ≤ dimH (E ∩ K) := fun m hm ↦ by
    have hsq_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
    have hsq_pos : 0 < Real.sqrt d := zero_lt_one.trans_le hsq_ge1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hm)
    let γ : ℝ := 1 / (2 * (m : ℝ) * Real.sqrt d); have hγ0 : 0 < γ := by positivity
    have hγ1 : γ < 1 := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      dsimp only [γ]; rw [div_lt_one (by positivity)]; nlinarith
    obtain ⟨τ, hτ_leg, hτ_win⟩ := hE γ hγ0 hγ1
    let e : Fin (m ^ d) ≃ (Fin d → Fin m) := (Fintype.equivFinOfCardEq (by simp)).symm
    let B : ∀ k : ℕ, (Fin k → Fin (m ^ d)) → ClosedBall d :=
      fun k w ↦ gameBallTreeHist B₀ m e τ k w (Fin.last k)
    have hinv := gameBallTreeHist_invariants hd (B₀ := B₀) hr₀_pos hB₀_sub hm e hτ_leg
    have hαγ1 : α * γ < 1 := (mul_lt_of_lt_one_left hγ0 hα1).trans hγ1
    refine ofReal_le_dimH_of_ballTree (le_trans hm (Nat.le_self_pow hd.ne' m)) (mul_pos hα0 hγ0)
      hαγ1 hr₀_pos B (fun k w ↦ (hinv k w).2.2) (fun k w j ↦ ?_) (fun k w j₁ j₂ hne ↦ ?_)
      (fun ω ↦ ?_)
    · dsimp only [B]; rw [gameBallTreeHist_snoc, Fin.snoc_last]
      have hA_leg := hτ_leg k _ (hinv k w).1
      exact (gridSubBall_subset hd hA_leg.1 hm (e j)).trans hA_leg.2.2.1
    · dsimp only [B]
      rw [gameBallTreeHist_snoc, gameBallTreeHist_snoc, Fin.snoc_last, Fin.snoc_last]
      exact gridSubBall_disjoint hd (hτ_leg k _ (hinv k w).1).1 hm (e.injective.ne hne)
    · let Bseq : ℕ → ClosedBall d := fun k ↦ B k (fun i : Fin k ↦ ω i.val)
      have hhist_seq : ∀ k, gameBallTreeHist B₀ m e τ k (fun i : Fin k ↦ ω i.val) =
          fun i : Fin (k + 1) ↦ Bseq i.val := fun k ↦
        funext fun i ↦ gameBallTreeHist_prefix_agree B₀ m e τ ω k i
      have hplay : IsLegalPlay K α γ Bseq (playAlice τ Bseq) :=
        ⟨(hinv 0 Fin.elim0).1.1, (hinv 0 Fin.elim0).1.2.1,
          fun k ↦ by
            have hk := (hinv (k + 1) (fun i : Fin (k + 1) ↦ ω i.val)).1.2.2.1 (Fin.last k)
            rw [hhist_seq (k + 1)] at hk; exact hk,
          fun k ↦ by
            have hk := (hinv (k + 1) (fun i : Fin (k + 1) ↦ ω i.val)).1.2.2.2 (Fin.last k)
            rw [hhist_seq (k + 1)] at hk; exact hk⟩
      intro x hx
      exact ⟨hτ_win Bseq hplay hx,
        (hplay.limitPoint_unique hαγ1 hx) ▸ hplay.limitPoint_mem_of_isClosed hαγ1 hK⟩
  simpa [ENNReal.ofReal_natCast] using le_of_tendsto
    (ENNReal.tendsto_ofReal (tendsto_dim_ratio_grid d hd hα0))
    (Filter.eventually_atTop.mpr ⟨2, hbound⟩)

/-- **Full Hausdorff dimension**: if $K \subseteq \mathbb{R}^d$ is closed with nonempty interior,
$\alpha \in (0, 1)$, and $E$ is $\alpha$-winning on $K$, then $\dim_{\mathrm{H}} E = d$. -/
theorem IsAlphaWinningOn.dimH_eq {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hK : IsClosed K) (hint : (interior K).Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hE : IsAlphaWinningOn K α E) : dimH E = d :=
  le_antisymm ((dimH_mono (Set.subset_univ _)).trans_eq
      (by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]))
    ((hE.dimH_inter_eq hK hint hα0 hα1) ▸ dimH_mono Set.inter_subset_left)

/-- If $K \subseteq \mathbb{R}^d$ is closed with nonempty interior and $E$ is winning on $K$,
then $\dim_{\mathrm{H}}(E \cap K) = d$. -/
theorem IsWinningOn.dimH_inter_eq {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hint : (interior K).Nonempty) (hE : IsWinningOn K E) :
    dimH (E ∩ K) = d := let ⟨_, hα0, hα1, h⟩ := hE; h.dimH_inter_eq hK hint hα0 hα1

/-- If $K \subseteq \mathbb{R}^d$ is closed with nonempty interior and $E$ is winning on $K$,
then $\dim_{\mathrm{H}} E = d$. -/
theorem IsWinningOn.dimH_eq {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hint : (interior K).Nonempty) (hE : IsWinningOn K E) : dimH E = d :=
  let ⟨_, hα0, hα1, h⟩ := hE; h.dimH_eq hK hint hα0 hα1
end FullHausdorffDimension

/-! ### Part (ii): Monotonicity in $\alpha$ -/

section MonotonicityAlpha
private def shrinkStrategy {d : ℕ} (α' : ℝ) (τ : AliceStrategy d) : AliceStrategy d :=
  fun n B ↦ ⟨(τ n B).center, α' * (B (Fin.last n)).radius⟩
private lemma isPosBall_bob_prefix {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall d} {A : Fin n → ClosedBall d}
    (hpre : IsLegalBobPrefix K α γ n B A) (i : Fin (n + 1)) : IsPosBall (B i) := by
  cases i using Fin.cases with | zero => exact hpre.1 | succ k => exact (hpre.2.2.2 k).1
private lemma center_bob_prefix_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall d} {A : Fin n → ClosedBall d}
    (hpre : IsLegalBobPrefix K α γ n B A) (i : Fin (n + 1)) : (B i).center ∈ K := by
  cases i using Fin.cases with | zero => exact hpre.2.1 | succ k => exact (hpre.2.2.2 k).2.1
private lemma shrinkStrategy_subset {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {α' α : ℝ} (hle : α' ≤ α) {τ : AliceStrategy d} {n : ℕ} {B : Fin (n + 1) → ClosedBall d}
    (hpos : IsPosBall (B (Fin.last n))) (hm : IsLegalMove K α (B (Fin.last n)) (τ n B)) :
    (shrinkStrategy α' τ n B).toSet ⊆ (τ n B).toSet :=
  Metric.closedBall_subset_closedBall (hm.2.2.2 ▸ mul_le_mul_of_nonneg_right hle hpos.radius_nonneg)
private lemma isLegalBobPrefix_of_shrinkStrategy {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {α' α γ' : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α) {τ : AliceStrategy d}
    (hτ : IsLegalAliceStrategy K α ((α' / α) * γ') τ) :
    ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall d),
      IsLegalBobPrefix K α' γ' n B (prefixAlice (shrinkStrategy α' τ) B) →
      IsLegalBobPrefix K α ((α' / α) * γ') n B (prefixAlice τ B) := by
  have hα0 : 0 < α := lt_of_lt_of_le hα'0 hle
  intro n; induction n with
  | zero => intro B hpre'; exact ⟨hpre'.1, hpre'.2.1, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    intro B hpre'; let Binit : Fin (n + 1) → ClosedBall d := fun i ↦ B i.castSucc
    have hpre'_init : IsLegalBobPrefix K α' γ' n Binit (prefixAlice (shrinkStrategy α' τ) Binit) :=
      ⟨hpre'.1, hpre'.2.1, fun k ↦ hpre'.2.2.1 k.castSucc, fun k ↦ hpre'.2.2.2 k.castSucc⟩
    have hpre_init := ih Binit hpre'_init
    have hAn : IsLegalMove K α (Binit (Fin.last n)) (τ n Binit) := hτ n Binit hpre_init
    have hsub_n := shrinkStrategy_subset hle (isPosBall_bob_prefix hpre'_init (Fin.last n)) hAn
    have hBn1' := hpre'.2.2.2 (Fin.last n)
    have hBn1 : IsLegalMove K ((α' / α) * γ') (τ n Binit) (B (Fin.last n).succ) := by
      refine ⟨hBn1'.1, hBn1'.2.1, hBn1'.2.2.1.trans hsub_n, ?_⟩
      have hrad_sh : (prefixAlice (shrinkStrategy α' τ) B (Fin.last n)).radius =
          α' * (Binit (Fin.last n)).radius := rfl
      rw [hBn1'.2.2.2, hrad_sh, hAn.2.2.2]; have hαne := hα0.ne'; field_simp [hαne]
    refine ⟨hpre'.1, hpre'.2.1, fun k ↦ ?_, fun k ↦ ?_⟩
    · cases k using Fin.lastCases with | last => exact hAn | cast j => exact hpre_init.2.2.1 j
    · cases k using Fin.lastCases with | last => exact hBn1 | cast j => exact hpre_init.2.2.2 j

/-- If $0 < \alpha' \le \alpha$ and $E$ is $(\alpha, (\alpha'/\alpha)\gamma')$-winning on $K$,
then $E$ is $(\alpha', \gamma')$-winning on $K$. -/
theorem IsSchmidtWinningOn.of_le_alpha_mul {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    {α' α γ' : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α)
    (h : IsSchmidtWinningOn K α ((α' / α) * γ') E) : IsSchmidtWinningOn K α' γ' E := by
  obtain ⟨τ, hleg, hwin⟩ := h
  refine ⟨shrinkStrategy α' τ, fun n B hpre' ↦ ?_, fun B hplay' ↦ ?_⟩
  · have hm := hleg n B (isLegalBobPrefix_of_shrinkStrategy hα'0 hle hleg n B hpre')
    have hpos := isPosBall_bob_prefix hpre' (Fin.last n)
    exact ⟨mul_pos hα'0 hpos.radius_pos, hm.2.1,
      (shrinkStrategy_subset hle hpos hm).trans hm.2.2.1, rfl⟩
  · have hpref : ∀ n : ℕ, IsLegalBobPrefix K α ((α' / α) * γ') n (fun i : Fin (n + 1) ↦ B i.val)
        (prefixAlice τ (fun i : Fin (n + 1) ↦ B i.val)) := fun n ↦
      isLegalBobPrefix_of_shrinkStrategy hα'0 hle hleg n (fun i ↦ B i.val)
        ⟨hplay'.1, hplay'.2.1, fun k ↦ hplay'.2.2.1 k.val, fun k ↦ hplay'.2.2.2 k.val⟩
    exact hwin B ⟨hplay'.1, hplay'.2.1, fun n ↦ (hpref (n + 1)).2.2.1 (Fin.last n),
      fun n ↦ (hpref (n + 1)).2.2.2 (Fin.last n)⟩

/-- **Monotonicity in $\alpha$**: if $0 < \alpha' \le \alpha$ and $E$ is $\alpha$-winning on $K$,
then $E$ is $\alpha'$-winning on $K$. -/
theorem IsAlphaWinningOn.mono_alpha {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    {α' α : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α) (h : IsAlphaWinningOn K α E) :
    IsAlphaWinningOn K α' E := by
  have hα0 : 0 < α := lt_of_lt_of_le hα'0 hle
  intro γ' hγ'0 hγ'1
  exact (h ((α' / α) * γ') (mul_pos (div_pos hα'0 hα0) hγ'0)
    ((mul_le_of_le_one_left hγ'0.le ((div_le_one hα0).mpr hle)).trans_lt hγ'1)).of_le_alpha_mul
    hα'0 hle
end MonotonicityAlpha

/-! ### Part (iii): Countable intersection of $\alpha$-winning sets -/

section CountableIntersection
private lemma radius_bob_prefix {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall d} {A : Fin n → ClosedBall d}
    (hpre : IsLegalBobPrefix K α γ n B A) (i : Fin (n + 1)) :
    (B i).radius = (α * γ) ^ i.val * (B 0).radius := by
  rcases i with ⟨v, hv⟩; induction v with
  | zero => simp
  | succ j ih =>
    have hj : j < n := Nat.lt_of_succ_lt_succ hv
    have hmA := hpre.2.2.1 ⟨j, hj⟩; have hmB := hpre.2.2.2 ⟨j, hj⟩
    have ihj := ih (lt_trans (Nat.lt_succ_self j) hv)
    have hsucc : (⟨j, hj⟩ : Fin n).succ = ⟨j + 1, hv⟩ := rfl
    have hcast : (⟨j, hj⟩ : Fin n).castSucc = ⟨j, lt_trans (Nat.lt_succ_self j) hv⟩ := rfl
    rw [hsucc] at hmB; rw [hcast] at hmA; rw [hmB.2.2.2, hmA.2.2.2, ihj, pow_succ]; ring
private lemma bob_subset_of_le_prefix {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall d} {A : Fin n → ClosedBall d}
    (hpre : IsLegalBobPrefix K α γ n B A) {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    (B j).toSet ⊆ (B i).toSet := by
  rcases i with ⟨u, hu⟩; rcases j with ⟨v, hv⟩; dsimp only at hij
  induction v, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m hm ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hv
    exact ((hpre.2.2.2 ⟨m, hm'⟩).2.2.1.trans (hpre.2.2.1 ⟨m, hm'⟩).2.2.1).trans
      (ih (lt_trans (Nat.lt_succ_self m) hv))
private def scheduleIdx (k m : ℕ) : ℕ := 2 ^ k * (2 * m + 1) - 1
private lemma scheduleIdx_add_one (k m : ℕ) : scheduleIdx k m + 1 = 2 ^ k * (2 * m + 1) := by
  have : 1 ≤ 2 ^ k * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos _)
  dsimp [scheduleIdx]; omega
private lemma scheduleIdx_succ (k m : ℕ) :
    scheduleIdx k (m + 1) = scheduleIdx k m + 2 ^ (k + 1) := by
  have h1 := scheduleIdx_add_one k (m + 1); have h2 := scheduleIdx_add_one k m
  have h3 : 2 ^ k * (2 * (m + 1) + 1) = 2 ^ k * (2 * m + 1) + 2 ^ (k + 1) := by ring
  omega
private lemma scheduleIdx_strictMono (k : ℕ) : StrictMono (scheduleIdx k) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [scheduleIdx_succ]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos (k + 1))
private def twoAdicSplit : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if (n + 1) % 2 = 0 then let p := twoAdicSplit ((n + 1) / 2); (p.1 + 1, p.2)
      else (0, n / 2)
private lemma twoAdicSplit_spec (N : ℕ) (hN : 0 < N) :
    2 ^ (twoAdicSplit N).1 * (2 * (twoAdicSplit N).2 + 1) = N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ n =>
      rw [twoAdicSplit]; by_cases he : (n + 1) % 2 = 0
      · simp only [he, ↓reduceIte]
        have hih := ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by decide)) (by omega)
        rw [pow_succ', mul_assoc, hih]; omega
      · simp only [he, ↓reduceIte, pow_zero, one_mul]; omega
private lemma twoAdicSplit_mul_odd (k m : ℕ) : twoAdicSplit (2 ^ k * (2 * m + 1)) = (k, m) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, twoAdicSplit]
    simp only [show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte]; ext <;> simp
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    have hev : (2 ^ (k + 1) * (2 * m + 1)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : 2 ^ (k + 1) * (2 * m + 1) / 2 = 2 ^ k * (2 * m + 1) := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by decide)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hpos
    have hn' : 2 ^ (k + 1) * (2 * m + 1) = n + 1 := by omega
    rw [hn', twoAdicSplit, ← hn']; simp only [hev, ↓reduceIte, hdiv, ih]
private def sched (n : ℕ) : ℕ × ℕ := twoAdicSplit (n + 1)
private lemma scheduleIdx_sched (n : ℕ) : scheduleIdx (sched n).1 (sched n).2 = n := by
  have h1 := scheduleIdx_add_one (sched n).1 (sched n).2
  have h2 := twoAdicSplit_spec (n + 1) (Nat.succ_pos n); dsimp [sched] at h1 ⊢; omega
private lemma sched_scheduleIdx (k m : ℕ) : sched (scheduleIdx k m) = (k, m) := by
  dsimp [sched]; rw [scheduleIdx_add_one]; exact twoAdicSplit_mul_odd k m
private noncomputable def effGamma (α γ : ℝ) (k : ℕ) : ℝ := γ * (α * γ) ^ (2 ^ (k + 1) - 1)
private lemma effGamma_mul_alpha (α γ : ℝ) (k : ℕ) :
    effGamma α γ k * α = (α * γ) ^ (2 ^ (k + 1)) := by
  dsimp [effGamma]
  calc γ * (α * γ) ^ (2 ^ (k + 1) - 1) * α = (α * γ) * (α * γ) ^ (2 ^ (k + 1) - 1) := by ring
    _ = (α * γ) ^ (2 ^ (k + 1) - 1 + 1) := by rw [← pow_succ']
    _ = (α * γ) ^ (2 ^ (k + 1)) := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
private def interleaveStrategy {d : ℕ} (τ : ℕ → AliceStrategy d) : AliceStrategy d :=
  fun n B ↦ τ (sched n).1 (sched n).2 fun i : Fin ((sched n).2 + 1) ↦
    B ⟨scheduleIdx (sched n).1 i.val, Nat.lt_succ_of_le (((scheduleIdx_strictMono _).monotone
      (Nat.lt_succ_iff.mp i.isLt)).trans_eq (scheduleIdx_sched n))⟩
private lemma aliceStrategy_eval_eq {d : ℕ} (τ : ℕ → AliceStrategy d)
    {k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    {B₁ : Fin (m₁ + 1) → ClosedBall d} {B₂ : Fin (m₂ + 1) → ClosedBall d}
    (hB : ∀ i : ℕ, (h1 : i < m₁ + 1) → (h2 : i < m₂ + 1) → B₁ ⟨i, h1⟩ = B₂ ⟨i, h2⟩) :
    τ k₁ m₁ B₁ = τ k₂ m₂ B₂ := by
  subst hk; subst hm; congr 1; funext i; exact hB i.val i.isLt i.isLt
private lemma interleaveStrategy_at_scheduleIdx {d : ℕ} (τ : ℕ → AliceStrategy d)
    (k m : ℕ) (B : Fin (scheduleIdx k m + 1) → ClosedBall d) :
    interleaveStrategy τ (scheduleIdx k m) B =
      τ k m (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le ((scheduleIdx_strictMono k).monotone (Nat.lt_succ_iff.mp i.isLt))⟩) := by
  dsimp only [interleaveStrategy]
  have hs := sched_scheduleIdx k m
  have hk : (sched (scheduleIdx k m)).1 = k := congrArg Prod.fst hs
  exact aliceStrategy_eval_eq τ hk (congrArg Prod.snd hs) fun i _ _ ↦ by
    congr 1; ext; dsimp only; rw [hk]
private lemma isLegalBobPrefix_subgame {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {α γ : ℝ} {τ : ℕ → AliceStrategy d} {n : ℕ} {B : Fin (n + 1) → ClosedBall d}
    (hpre : IsLegalBobPrefix K α γ n B (prefixAlice (interleaveStrategy τ) B))
    {k m : ℕ} (hkm : scheduleIdx k m = n) :
    IsLegalBobPrefix K α (effGamma α γ k) m
      (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone
          (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩)
      (prefixAlice (τ k) (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone
          (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩)) := by
  let Bsub : Fin (m + 1) → ClosedBall d := fun i ↦ B ⟨scheduleIdx k i.val,
    Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone
      (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩
  have hjlt : ∀ j : Fin m, scheduleIdx k j.val < n := fun j ↦ hkm ▸ scheduleIdx_strictMono k j.isLt
  have hAeq : ∀ j : Fin m, prefixAlice (τ k) Bsub j =
      prefixAlice (interleaveStrategy τ) B ⟨scheduleIdx k j.val, hjlt j⟩ := fun j ↦ by
    rw [prefixAlice_apply, prefixAlice_apply]
    exact (interleaveStrategy_at_scheduleIdx τ k j.val fun i ↦
      B ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ (hjlt j))⟩).symm
  refine ⟨isPosBall_bob_prefix hpre _, center_bob_prefix_mem hpre _, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hAeq j]; exact hpre.2.2.1 ⟨scheduleIdx k j.val, hjlt j⟩
  · rw [hAeq j]
    have hsub_le : scheduleIdx k j.val + 1 ≤ scheduleIdx k (j.val + 1) := by
      rw [scheduleIdx_succ]; exact Nat.add_le_add_left Nat.one_le_two_pow _
    have hmA := hpre.2.2.1 ⟨scheduleIdx k j.val, hjlt j⟩
    have hrad1 := radius_bob_prefix hpre (⟨scheduleIdx k j.val, hjlt j⟩ : Fin n).castSucc
    have hrad2 := radius_bob_prefix hpre ⟨scheduleIdx k (j.val + 1),
      Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone j.isLt).trans_eq hkm)⟩
    refine ⟨isPosBall_bob_prefix hpre _, center_bob_prefix_mem hpre _,
      (bob_subset_of_le_prefix hpre (i := (⟨scheduleIdx k j.val, hjlt j⟩ : Fin n).succ)
        (j := ⟨scheduleIdx k (j.val + 1),
          Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone j.isLt).trans_eq hkm)⟩)
        hsub_le).trans (hpre.2.2.2 ⟨scheduleIdx k j.val, hjlt j⟩).2.2.1, ?_⟩
    dsimp only [Bsub, Fin.val_succ] at hrad2 ⊢
    rw [hrad2, hmA.2.2.2, hrad1, Fin.val_castSucc, scheduleIdx_succ, pow_add, ← effGamma_mul_alpha]
    ring
private lemma isLegalPlay_subgame {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {α γ : ℝ} {τ : ℕ → AliceStrategy d} {B : ℕ → ClosedBall d}
    (hplay : IsLegalPlay K α γ B (playAlice (interleaveStrategy τ) B)) (k : ℕ) :
    IsLegalPlay K α (effGamma α γ k) (fun m ↦ B (scheduleIdx k m))
      (playAlice (τ k) (fun m ↦ B (scheduleIdx k m))) := by
  have hpa : ∀ m, playAlice (interleaveStrategy τ) B (scheduleIdx k m) =
      playAlice (τ k) (fun j ↦ B (scheduleIdx k j)) m := fun m ↦ by
    rw [playAlice_apply, playAlice_apply, interleaveStrategy_at_scheduleIdx]
  refine ⟨hplay.isPosBall_bob (scheduleIdx k 0), hplay.center_bob_mem (scheduleIdx k 0),
    fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [← hpa m]; exact hplay.2.2.1 (scheduleIdx k m)
  · rw [← hpa m]
    have hmA := hplay.2.2.1 (scheduleIdx k m); have hmB := hplay.2.2.2 (scheduleIdx k m)
    have hle : scheduleIdx k m + 1 ≤ scheduleIdx k (m + 1) := by
      rw [scheduleIdx_succ]; exact Nat.add_le_add_left Nat.one_le_two_pow _
    refine ⟨hplay.isPosBall_bob (scheduleIdx k (m + 1)),
      hplay.center_bob_mem (scheduleIdx k (m + 1)), (hplay.antitone_bob hle).trans hmB.2.2.1, ?_⟩
    rw [hplay.radius_bob (scheduleIdx k (m + 1)), hmA.2.2.2, hplay.radius_bob (scheduleIdx k m),
      scheduleIdx_succ, pow_add, ← effGamma_mul_alpha]; ring

/-- **Countable intersection (`ℕ`-indexed)**: for $0 < \alpha \le 1$, the countable
intersection of a sequence of $\alpha$-winning subsets of $\mathbb{R}^d$ on $K$ is
$\alpha$-winning on $K$. -/
theorem IsAlphaWinningOn.iInter_nat {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hE : ∀ n : ℕ, IsAlphaWinningOn K α (E n)) : IsAlphaWinningOn K α (⋂ n, E n) := by
  intro γ hγ0 hγ1
  have hwin_k : ∀ k : ℕ, ∃ σ : AliceStrategy d,
      IsWinningAliceStrategy K α (effGamma α γ k) (E k) σ := fun k ↦
    hE k (effGamma α γ k) (mul_pos hγ0 (pow_pos (mul_pos hα0 hγ0) _))
      ((mul_le_of_le_one_right hγ0.le (pow_le_one₀ (mul_nonneg hα0.le hγ0.le)
        ((mul_le_of_le_one_left hγ0.le hα1).trans hγ1.le))).trans_lt hγ1)
  let τ : ℕ → AliceStrategy d := fun k ↦ (hwin_k k).choose
  have hτ : ∀ k, IsWinningAliceStrategy K α (effGamma α γ k) (E k) (τ k) :=
    fun k ↦ (hwin_k k).choose_spec
  refine ⟨interleaveStrategy τ, fun n B hpre ↦ ?_, fun B hplay x hx ↦ ?_⟩
  · have hres := (hτ (sched n).1).1 (sched n).2 _
      (isLegalBobPrefix_subgame hpre (scheduleIdx_sched n))
    have hlast : (⟨scheduleIdx (sched n).1 (Fin.last (sched n).2).val,
        Nat.lt_succ_of_le (((scheduleIdx_strictMono (sched n).1).monotone
          (Nat.lt_succ_iff.mp (Fin.last (sched n).2).isLt)).trans_eq (scheduleIdx_sched n))⟩ :
        Fin (n + 1)) = Fin.last n := by ext; exact scheduleIdx_sched n
    simpa only [interleaveStrategy, hlast] using hres
  · exact Set.mem_iInter.mpr fun k ↦ (hτ k).2 _ (isLegalPlay_subgame hplay k)
      (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hx (scheduleIdx k m))

/-- **Countable intersection**: for $0 < \alpha \le 1$ and any countable index type `ι`,
the intersection `⋂ i, E i` of $\alpha$-winning sets on $K$ is $\alpha$-winning on $K$. -/
theorem IsAlphaWinningOn.iInter {d : ℕ} {ι : Sort*} [Countable ι]
    {K : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {E : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : ∀ i, IsAlphaWinningOn K α (E i)) :
    IsAlphaWinningOn K α (⋂ i, E i) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [Set.iInter_of_empty]; exact isAlphaWinningOn_univ hα0 hα1
  · have : Nonempty (PLift ι) := h.map PLift.up
    obtain ⟨f, hf⟩ := exists_surjective_nat (PLift ι)
    refine (IsAlphaWinningOn.iInter_nat hα0 hα1 fun n ↦ hE (f n).down).mono_set fun x hx ↦ ?_
    refine Set.mem_iInter.mpr fun i ↦ ?_
    obtain ⟨n, hn⟩ := hf (PLift.up i)
    have hi : (f n).down = i := congrArg PLift.down hn
    exact hi ▸ Set.mem_iInter.mp hx n

/-- For $0 < \alpha \le 1$, the intersection `⋂₀ S` of a countable family `S` of $\alpha$-winning
sets on $K$ is $\alpha$-winning on $K$. -/
theorem IsAlphaWinningOn.sInter {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {S : Set (Set (EuclideanSpace ℝ (Fin d)))} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hSc : S.Countable) (hS : ∀ E ∈ S, IsAlphaWinningOn K α E) :
    IsAlphaWinningOn K α (⋂₀ S) := by
  rw [Set.sInter_eq_iInter]; have := hSc.to_subtype
  exact IsAlphaWinningOn.iInter hα0 hα1 fun s ↦ hS s.1 s.2

/-- For $0 < \alpha \le 1$, the binary intersection of two $\alpha$-winning sets on $K$ is
$\alpha$-winning on $K$. -/
theorem IsAlphaWinningOn.inter {d : ℕ} {K E F : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : IsAlphaWinningOn K α E) (hF : IsAlphaWinningOn K α F) :
    IsAlphaWinningOn K α (E ∩ F) := by
  have heq : E ∩ F = ⋂ b : Bool, cond b E F := by ext x; simp [Bool.forall_bool, and_comm]
  rw [heq]; exact IsAlphaWinningOn.iInter hα0 hα1 fun b ↦ by cases b <;> assumption
end CountableIntersection

/-! ### Part (iv): Upper threshold $\alpha > 1/2$ on $\mathbb{R}^d$ -/

section UpperThreshold
/-- **Upper threshold $\alpha > 1/2$**: on $\mathbb{R}^d$, no proper subset $E \neq \mathbb{R}^d$
is $\alpha$-winning for $\alpha > 1/2$. -/
theorem not_isAlphaWinningOn_univ_of_one_half_lt {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (hα : 1 / 2 < α) (hE : E ≠ Set.univ) :
    ¬ IsAlphaWinningOn (Set.univ : Set (EuclideanSpace ℝ (Fin d))) α E := by
  obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin d), y ∉ E := by
    by_contra h; push Not at h; exact hE (Set.eq_univ_of_forall h)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy (Subsingleton.elim x y ▸ hx)]
    exact not_isAlphaWinningOn_empty Set.univ_nonempty
  intro hwin_all
  let γ : ℝ := (2 * α - 1) / (2 * α)
  obtain ⟨τ, hτ_leg, hτ_win⟩ := hwin_all γ (div_pos (by linarith) (by linarith))
    (by dsimp only [γ]; rw [div_lt_one (by linarith)]; linarith)
  let σ : BobStrategy d := fun n ↦ match n with
    | 0 => fun _ ↦ ⟨y, 1⟩
    | m + 1 => fun A ↦ ⟨y, γ * (A (Fin.last m)).radius⟩
  have hσ_center : ∀ (n : ℕ) (A : Fin n → ClosedBall d), (σ n A).center = y :=
    fun n _ ↦ by cases n <;> rfl
  have hσ_leg : IsLegalBobStrategy Set.univ α γ σ := by
    refine ⟨by rw [isPosBall_iff]; dsimp [σ]; norm_num, Set.mem_univ _, fun m A hpre ↦ ?_⟩
    have hAm := hpre.2.1 (Fin.last m)
    have hBm_pos : IsPosBall (prefixBob σ A (Fin.last m)) := by
      cases m with
      | zero => exact (hpre.1 (Nat.succ_pos 0)).1
      | succ r => exact (hpre.2.2 (Fin.last r).castSucc (Nat.lt_succ_self _)).1
    have hdist_A := (ClosedBall.toSet_subset_toSet_iff hd hAm.1.radius_nonneg).mp hAm.2.2.1
    rw [show (prefixBob σ A (Fin.last m)).center = y from hσ_center m _, hAm.2.2.2] at hdist_A
    refine ⟨mul_pos (div_pos (by linarith) (by linarith)) hAm.1.radius_pos, Set.mem_univ _,
      ClosedBall.toSet_subset_toSet_of_dist_add_le ?_, rfl⟩
    dsimp only [σ]; rw [dist_comm, hAm.2.2.2]
    have hγα : γ * α = α - 1 / 2 := by
      dsimp only [γ]; have hαne : α ≠ 0 := (by linarith); field_simp [hαne]
    have hR_pos := hBm_pos.radius_pos
    have : γ * (α * (prefixBob σ A (Fin.last m)).radius) =
        (α - 1 / 2) * (prefixBob σ A (Fin.last m)).radius := by rw [← mul_assoc, hγα]
    nlinarith
  have hplay := isLegalPlay_playStrategies hσ_leg hτ_leg
  have hAeq : (fun n ↦ (playStrategies σ τ n).2) =
      playAlice τ (fun n ↦ (playStrategies σ τ n).1) :=
    funext fun n ↦ playStrategies_snd_eq_playAlice σ τ n
  refine hy (hτ_win _ (hAeq ▸ hplay) (Set.mem_iInter.mpr fun n ↦ ?_))
  have hc : (playStrategies σ τ n).1.center = y := by
    rw [playStrategies_fst_eq_playBob, playBob_apply]; exact hσ_center n _
  rw [← hc]; exact ClosedBall.center_mem_toSet (hplay.isPosBall_bob n).radius_nonneg
end UpperThreshold

end EuclideanSchmidtGame
