module

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import PaperLib.Combinatorics.Grid.SelfAvoidingWalk
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Basic

/-!
# Self-Avoiding Walks, Connective Constant, Hammersley–Welsh Bridges, and Local Time

Extensions for self-avoiding walks (`Combinatorics.SelfAvoidingWalk`) on $\mathbb{Z}^d$:
nearest-neighbor lattice step equivalences, discrete measurable space instances, exact counts in
dimensions $0$ and $1$, non-backtracking step recursion, Fekete connective constant bounds,
uniform SAW path measures, Hammersley–Welsh bridge supermultiplicativity, and mollified continuum
self-intersection local time, proved under standard Lean axioms.

## Main declarations

- **Lattice steps and SAW extensions**: `IsLatticeStep`, `isLatticeStep_iff_existsUnique`,
  `isLatticeStep_iff_sq_sum_eq_one`, `Combinatorics.SelfAvoidingWalk.isLatticeStep_step`,
  `card_latticeNeighbor`, `instMeasurableSpaceSelfAvoidingWalk`,
  `instMeasurableSingletonClassSelfAvoidingWalk`, `sawCount_zero_dim`,
  `selfAvoidingWalk_one_dim_path`, `sawCount_one_dim`, `sawCount_succ_le`,
  `sawCount_le_nonbacktracking`.
- **Connective constant and bridges**: `sawLogCount`, `sawCount_pos`, `subadditive_sawLogCount`,
  `sawConnectiveConstant` (`tendsto_log_sawCount_div`, `tendsto_sawCount_rpow_inv`,
  `le_sawConnectiveConstant`, `sawConnectiveConstant_le`, `sawConnectiveConstant_one`),
  `sawUniformMeasure`, `isProbabilityMeasure_sawUniform`, `IsSAWBridge`, `sawBridgeCount`,
  `sawBridgeCount_mul_le`.
- **Self-intersection local time and witnesses**: `selfIntersectionTime`
  (`selfIntersectionTime_nonneg`, `selfIntersectionTime_zero`,
  `integrableOn_selfIntersectionTime_of_continuous`, `selfIntersectionTime_mono`,
  `selfIntersectionTime_superadditive`), `straightWalk`, `isSAWBridge_straightWalk`,
  `twoStepRightAngleWitness`, `backtrackingPath_not_injective`, `diagonalStep_not_isLatticeStep`,
  `loopingWalk_not_isSAWBridge`, `selfIntersectionTime_const_witness`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal Finset

namespace ProbabilityTheory

open Combinatorics

/-! ### 1. Nearest-Neighbor Lattice Steps on $\mathbb{Z}^d$ -/

section LatticeSteps

/-- Two vertices $x, y \in \mathbb{Z}^d$ form a nearest-neighbor lattice step if their $\ell^1$
distance equals $1$. -/
def IsLatticeStep {d : ℕ} (x y : Fin d → ℤ) : Prop :=
  (∑ i : Fin d, |y i - x i|) = 1

/-- Definitional expansion of `IsLatticeStep`. -/
theorem isLatticeStep_def (d : ℕ) :
    @IsLatticeStep d = fun x y ↦ (∑ i : Fin d, |y i - x i|) = 1 := by rfl

/-- Unfolding equivalence for `IsLatticeStep`. -/
@[simp, grind =]
theorem isLatticeStep_iff {d : ℕ} {x y : Fin d → ℤ} :
    IsLatticeStep x y ↔ (∑ i : Fin d, |y i - x i|) = 1 := by rfl

private lemma abs_eq_sq_of_sq_le_one {z : ℤ} (hz : z ^ 2 ≤ 1) : |z| = z ^ 2 := by
  have h1 : -1 ≤ z := by nlinarith
  have h2 : z ≤ 1 := by nlinarith
  rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl <;> decide

private lemma abs_eq_sq_of_abs_le_one {z : ℤ} (hz : |z| ≤ 1) : |z| = z ^ 2 := by
  have hbounds := abs_le.mp hz
  rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl <;> decide

/-- A nearest-neighbor lattice step is equivalent to unit Euclidean squared step length. -/
theorem isLatticeStep_iff_sq_sum_eq_one {d : ℕ} {x y : Fin d → ℤ} :
    IsLatticeStep x y ↔ ∑ a : Fin d, (y a - x a) ^ 2 = 1 := by
  rw [isLatticeStep_iff]
  constructor
  · intro h
    have hterm : ∀ a : Fin d, (y a - x a) ^ 2 = |y a - x a| := fun a ↦ by
      have hle : |y a - x a| ≤ 1 :=
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg (y b - x b)) (Finset.mem_univ a)).trans_eq h
      exact (abs_eq_sq_of_abs_le_one hle).symm
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, h]
  · intro h
    have hterm : ∀ a : Fin d, |y a - x a| = (y a - x a) ^ 2 := fun a ↦ by
      have hle : (y a - x a) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun b _ ↦ sq_nonneg (y b - x b)) (Finset.mem_univ a)).trans_eq h
      exact abs_eq_sq_of_sq_le_one hle
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, h]

/-- Symmetry of `IsLatticeStep`. -/
theorem isLatticeStep_symm {d : ℕ} {x y : Fin d → ℤ} (h : IsLatticeStep x y) :
    IsLatticeStep y x := by
  rw [isLatticeStep_iff] at h ⊢; simpa only [abs_sub_comm] using h

/-- Left translation invariance of `IsLatticeStep`. -/
theorem isLatticeStep_add_left {d : ℕ} (a x y : Fin d → ℤ) :
    IsLatticeStep (a + x) (a + y) ↔ IsLatticeStep x y := by
  simp [isLatticeStep_iff, add_sub_add_left_eq_sub]

/-- Right subtraction invariance of `IsLatticeStep`. -/
theorem isLatticeStep_sub_right {d : ℕ} (x y a : Fin d → ℤ) :
    IsLatticeStep (x - a) (y - a) ↔ IsLatticeStep x y := by
  simp [isLatticeStep_iff, sub_sub_sub_cancel_right]

/-- A nearest-neighbor lattice step connects distinct vertices. -/
theorem isLatticeStep_ne {d : ℕ} {x y : Fin d → ℤ} (h : IsLatticeStep x y) : x ≠ y := by
  rintro rfl; simp [isLatticeStep_iff] at h

/-- Adding $s e_i$ with $s \in \{-1, 1\}$ yields a nearest-neighbor lattice step. -/
theorem isLatticeStep_add_smul_single {d : ℕ} (x : Fin d → ℤ) (i : Fin d) {s : ℤ}
    (hs : s ∈ ({-1, 1} : Set ℤ)) :
    IsLatticeStep x (x + s • (Pi.single i (1 : ℤ) : Fin d → ℤ)) := by
  rw [isLatticeStep_iff]
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  simp [add_sub_cancel_left, Pi.single_apply, apply_ite abs, habs]

private theorem signedBasis_injOn {d : ℕ} (x : Fin d → ℤ) :
    Set.InjOn (fun p : Fin d × ℤ ↦ x + p.2 • (Pi.single p.1 (1 : ℤ) : Fin d → ℤ))
      ↑((Finset.univ : Finset (Fin d)) ×ˢ ({-1, 1} : Finset ℤ)) := by
  rintro ⟨i₁, s₁⟩ hp₁ ⟨i₂, s₂⟩ hp₂ hEq
  have hDiff : s₁ • (Pi.single i₁ (1 : ℤ) : Fin d → ℤ) =
      s₂ • (Pi.single i₂ (1 : ℤ) : Fin d → ℤ) := add_left_cancel hEq
  have hs₁ : s₁ = -1 ∨ s₁ = 1 := by simpa using hp₁
  have hEval := congrFun hDiff i₁
  by_cases hij : i₁ = i₂
  · subst hij; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hEval
    exact Prod.ext rfl hEval
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Pi.single_eq_of_ne hij, mul_zero] at hEval
    rcases hs₁ with rfl | rfl <;> simp at hEval

private theorem mem_prod_univ_pmOne {d : ℕ} (i : Fin d) {s : ℤ} (hs : s ∈ ({-1, 1} : Set ℤ)) :
    (i, s) ∈ ↑((Finset.univ : Finset (Fin d)) ×ˢ ({-1, 1} : Finset ℤ)) := by
  rcases hs with rfl | rfl <;> simp

/-- Characterization of `IsLatticeStep x y`: there exists a unique pair
$(i, s) \in \mathrm{Fin}\,d \times \{-1, 1\}$ such that $y = x + s e_i$. -/
theorem isLatticeStep_iff_existsUnique {d : ℕ} {x y : Fin d → ℤ} :
    IsLatticeStep x y ↔
      ∃! p : Fin d × ({-1, 1} : Set ℤ),
        y = x + (p.2 : ℤ) • (Pi.single p.1 (1 : ℤ) : Fin d → ℤ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [isLatticeStep_iff] at h
    obtain ⟨i, hi_ne⟩ : ∃ i : Fin d, |y i - x i| ≠ 0 := by
      by_contra hzero; push Not at hzero
      exact one_ne_zero (h ▸ Finset.sum_eq_zero fun i _ ↦ hzero i)
    have hi0 : 0 ≤ |y i - x i| := abs_nonneg _
    have hi_le : |y i - x i| ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j - x j)) (Finset.mem_univ i)).trans_eq h
    have hi_abs : |y i - x i| = 1 := by omega
    have hj_zero : ∀ j : Fin d, j ≠ i → y j - x j = 0 := by
      intro j hj; have hj0 : 0 ≤ |y j - x j| := abs_nonneg _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
        (fun k _ _ ↦ abs_nonneg (y k - x k))
      rw [Finset.sum_pair hj.symm, h] at hsum; exact abs_eq_zero.mp (by omega)
    set s : ℤ := y i - x i
    have hs_mem : s ∈ ({-1, 1} : Set ℤ) := by
      rcases (abs_eq (zero_le_one' ℤ)).mp hi_abs with hs1 | hs1 <;> simp [hs1]
    have hy_eq : y = x + s • (Pi.single i (1 : ℤ) : Fin d → ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [s]
      · have hj0 := hj_zero j hj; simp [hj]; omega
    refine ⟨⟨i, ⟨s, hs_mem⟩⟩, hy_eq, ?_⟩
    rintro ⟨j, ⟨t, ht⟩⟩ hyt
    rcases Prod.mk.inj (signedBasis_injOn x (mem_prod_univ_pmOne i hs_mem)
      (mem_prod_univ_pmOne j ht) (hy_eq.symm.trans hyt)) with ⟨rfl, rfl⟩; rfl
  · rintro ⟨⟨i, ⟨s, hs⟩⟩, rfl, -⟩; exact isLatticeStep_add_smul_single x i hs

/-- Unique coordinate existence form of `IsLatticeStep`. -/
theorem isLatticeStep_existsUnique_coord {d : ℕ} {x y : Fin d → ℤ} (h : IsLatticeStep x y) :
    ∃! i : Fin d, ∃ s ∈ ({-1, 1} : Set ℤ),
      y = x + s • (Pi.single i (1 : ℤ) : Fin d → ℤ) := by
  obtain ⟨⟨i, ⟨s, hs⟩⟩, hy, huniq⟩ := isLatticeStep_iff_existsUnique.mp h
  exact ⟨i, ⟨s, hs, hy⟩, fun j ⟨t, ht, hjt⟩ ↦ congrArg Prod.fst (huniq ⟨j, ⟨t, ht⟩⟩ hjt)⟩

/-- Finite set of nearest neighbors of $x \in \mathbb{Z}^d$. -/
def sawLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  ((Finset.univ : Finset (Fin d)) ×ˢ ({-1, 1} : Finset ℤ)).image
    (fun p ↦ x + p.2 • (Pi.single p.1 (1 : ℤ) : Fin d → ℤ))

/-- Definitional expansion of `sawLatticeNeighbors`. -/
theorem sawLatticeNeighbors_def (d : ℕ) : @sawLatticeNeighbors d = fun x ↦
    ((Finset.univ : Finset (Fin d)) ×ˢ ({-1, 1} : Finset ℤ)).image
      (fun p ↦ x + p.2 • (Pi.single p.1 (1 : ℤ) : Fin d → ℤ)) := by rfl

/-- Membership in `sawLatticeNeighbors x` characterizes `IsLatticeStep x y`. -/
@[simp, grind =]
theorem mem_sawLatticeNeighbors {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ sawLatticeNeighbors x ↔ IsLatticeStep x y := by
  rw [sawLatticeNeighbors, Finset.mem_image, isLatticeStep_iff_existsUnique]
  constructor
  · rintro ⟨⟨i, s⟩, hp, rfl⟩
    have hs : s ∈ ({-1, 1} : Set ℤ) := by simpa using hp
    refine ⟨⟨i, ⟨s, hs⟩⟩, rfl, ?_⟩
    rintro ⟨j, ⟨t, ht⟩⟩ hjt
    rcases Prod.mk.inj (signedBasis_injOn x hp (mem_prod_univ_pmOne j ht) hjt) with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨⟨i, ⟨s, hs⟩⟩, rfl, -⟩
    exact ⟨⟨i, s⟩, Finset.mem_coe.mp (mem_prod_univ_pmOne i hs), rfl⟩

/-- Every vertex $x \in \mathbb{Z}^d$ has exactly $2d$ nearest neighbors. -/
@[simp]
theorem card_sawLatticeNeighbors {d : ℕ} (x : Fin d →
    ℤ) : (sawLatticeNeighbors x).card = 2 * d := by
  rw [sawLatticeNeighbors, Finset.card_image_of_injOn (signedBasis_injOn x),
    Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have h2 : ({-1, 1} : Finset ℤ).card = 2 := by decide
  rw [h2]; ring

instance instFintypeLatticeNeighbor {d : ℕ} (x : Fin d → ℤ) :
    Fintype {y : Fin d → ℤ // IsLatticeStep x y} :=
  Fintype.ofFinset (p := {y | IsLatticeStep x y}) (sawLatticeNeighbors x)
    (fun _ ↦ mem_sawLatticeNeighbors)

/-- The `Fintype` of nearest neighbors of $x \in \mathbb{Z}^d$ has cardinality $2d$. -/
@[simp]
theorem card_latticeNeighbor {d : ℕ} (x : Fin d → ℤ) :
    Fintype.card {y : Fin d → ℤ // IsLatticeStep x y} = 2 * d := by
  refine (Fintype.card_congr (α := {y : Fin d → ℤ // IsLatticeStep x y})
    (β := sawLatticeNeighbors x)
    ⟨fun y ↦ ⟨y.1, mem_sawLatticeNeighbors.mpr y.2⟩,
      fun y ↦ ⟨y.1, mem_sawLatticeNeighbors.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans ?_
  rw [Fintype.card_coe, card_sawLatticeNeighbors]

end LatticeSteps

end ProbabilityTheory

namespace Combinatorics.SelfAvoidingWalk

/-- Each step of a `Combinatorics.SelfAvoidingWalk` is a nearest-neighbor lattice step. -/
theorem isLatticeStep_step {d n : ℕ} (w : SelfAvoidingWalk d n) (k : Fin n) :
    ProbabilityTheory.IsLatticeStep (w k.castSucc) (w k.succ) :=
  ProbabilityTheory.isLatticeStep_iff_sq_sum_eq_one.mpr (w.step_unit k)

end Combinatorics.SelfAvoidingWalk

namespace ProbabilityTheory

open Combinatorics

/-! ### 2. Self-Avoiding Walk Measurable Structure and Exact / Recursive Bounds -/

section SelfAvoidingWalks

instance instMeasurableSpaceSelfAvoidingWalk (d n : ℕ) :
    MeasurableSpace (SelfAvoidingWalk d n) := ⊤

instance instMeasurableSingletonClassSelfAvoidingWalk (d n : ℕ) :
    MeasurableSingletonClass (SelfAvoidingWalk d n) := ⟨fun _ ↦ trivial⟩

private def prefixStep {d n : ℕ} (w : SelfAvoidingWalk d (n + 1)) : SelfAvoidingWalk d n where
  toFun k := w k.castSucc
  start_eq := w.start_eq
  step_unit k := w.step_unit k.castSucc
  injective := w.injective.comp (Fin.castSucc_injective (n + 1))

/-- In dimension $d = 0$, only the $0$-step walk exists. -/
@[simp]
theorem sawCount_zero_dim (n : ℕ) : sawCount 0 n = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hn)), sawCount_def]
    have hemp : IsEmpty (SelfAvoidingWalk 0 n) := ⟨fun w ↦ by
      have h := w.step_unit ⟨0, hn⟩; simp at h⟩
    exact Fintype.card_eq_zero

private def lineWalk (n : ℕ) (s : ℤ) (hs : s ∈ ({-1, 1} : Set ℤ)) : SelfAvoidingWalk 1 n where
  toFun k _ := (k.1 : ℤ) * s
  start_eq := by ext i; simp
  step_unit k := by
    have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> decide
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.val_succ, Fin.val_castSucc]
    rw [show ((k.1 + 1 : ℕ) : ℤ) * s - (k.1 : ℤ) * s = s by push_cast; ring, hsq]
  injective a b hab := by
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
    exact Fin.ext (Int.ofNat.inj (mul_right_cancel₀ hs0 (congrFun hab 0)))

private theorem walk_one_dim_eq (n : ℕ) (w : SelfAvoidingWalk 1 n) : ∀ k : Fin (n + 1),
    w k 0 = (k.1 : ℤ) * w ⟨1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro k; rw [Fin.eq_zero k]; simp
  · have h1lt : 1 < n + 1 := Nat.succ_lt_succ hn
    set s : ℤ := w ⟨1, h1lt⟩ 0
    have hs_mem : s = 1 ∨ s = -1 := by
      have h0 := (isLatticeStep_iff).mp (w.isLatticeStep_step ⟨0, hn⟩)
      exact (abs_eq (zero_le_one' ℤ)).mp (by simpa [s] using h0)
    have h_ind : ∀ m : ℕ, (hm : m ≤ n) → w ⟨m, Nat.lt_succ_of_le hm⟩ 0 = (m : ℤ) * s := by
      intro m; induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm; rcases m with _ | _ | m
        · have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 := rfl
          rw [h0]; simp
        · simp [s]
        · have hprev1 := ih (m + 1) (by omega) (by omega)
          have hprev0 := ih m (by omega) (by omega)
          have hstep := (isLatticeStep_iff).mp (w.isLatticeStep_step ⟨m + 1, by omega⟩)
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
            Fin.castSucc_mk, Fin.succ_mk] at hstep
          set d : ℤ := w ⟨m + 2, Nat.lt_succ_of_le hm⟩ 0 -
            w ⟨m + 1, Nat.lt_succ_of_le (by omega)⟩ 0
          have hd_mem : d = 1 ∨ d = -1 := (abs_eq (zero_le_one' ℤ)).mp hstep
          have hd_ne : d ≠ -s := by
            intro hds
            have hEq : w ⟨m + 2, Nat.lt_succ_of_le hm⟩ =
                w ⟨m, Nat.lt_succ_of_le (by omega)⟩ := by
              ext i; rw [Fin.eq_zero i]
              have h1 : w ⟨m + 2, Nat.lt_succ_of_le hm⟩ 0 =
                  w ⟨m + 1, Nat.lt_succ_of_le (by omega)⟩ 0 + d := by ring
              rw [h1, hprev1, hds, hprev0]; push_cast; ring
            exact absurd (Fin.mk.inj (w.injective hEq)) (by omega)
          have hds : d = s := by
            rcases hs_mem with hs1 | hs1 <;> rcases hd_mem with hd1 | hd1 <;> omega
          have h1 : w ⟨m + 2, Nat.lt_succ_of_le hm⟩ 0 =
              w ⟨m + 1, Nat.lt_succ_of_le (by omega)⟩ 0 + d := by ring
          rw [h1, hprev1, hds]; push_cast; ring
    intro k
    have hmod : (⟨1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = ⟨1, h1lt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt h1lt)
    rw [hmod]; exact h_ind k.1 (Nat.lt_succ_iff.mp k.2)

/-- Every $n$-step 1D self-avoiding walk moves monotonically in one direction:
$w(k)_0 = k \cdot w(1)_0$ for all $k \le n$ when $n \ge 1$. -/
theorem selfAvoidingWalk_one_dim_path {n : ℕ} (hn : 1 ≤ n) (w : SelfAvoidingWalk 1 n)
    (k : Fin (n + 1)) :
    w k 0 = (k.1 : ℤ) * w ⟨1, Nat.succ_lt_succ hn⟩ 0 := by
  have hmod : (⟨1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
      ⟨1, Nat.succ_lt_succ hn⟩ := Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ hn))
  have hk := walk_one_dim_eq n w k; rwa [hmod] at hk

/-- In dimension $d = 1$, there are exactly $2$ self-avoiding walks of any length $n \ge 1$. -/
theorem sawCount_one_dim {n : ℕ} (hn : 1 ≤ n) : sawCount 1 n = 2 := by
  rw [sawCount_def]
  have hcard2 : Fintype.card ({-1, 1} : Finset ℤ) = 2 := by rw [Fintype.card_coe]; decide
  rw [← hcard2]; have h1lt : 1 < n + 1 := Nat.succ_lt_succ hn
  refine Fintype.card_congr ⟨fun w ↦ ⟨w ⟨1, h1lt⟩ 0, ?_⟩,
    fun s ↦ lineWalk n s.1 (by
      have hs := s.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; exact hs),
    fun w ↦ ?_, fun s ↦ ?_⟩
  · have h0 := (isLatticeStep_iff).mp (w.isLatticeStep_step ⟨0, hn⟩)
    have h0' : |w ⟨1, h1lt⟩ 0| = 1 := by simpa using h0
    rcases (abs_eq (zero_le_one' ℤ)).mp h0' with h1 | h1 <;> simp [h1]
  · refine DFunLike.ext _ w fun k ↦ funext fun i ↦ ?_
    rw [Fin.eq_zero i]
    change (k.1 : ℤ) * w ⟨1, h1lt⟩ 0 = w k 0
    exact (selfAvoidingWalk_one_dim_path hn w k).symm
  · ext
    change (1 : ℤ) * s.1 = s.1
    ring

private def nonBacktrackEmbed {d m : ℕ} (w : SelfAvoidingWalk d (m + 2)) :
    Σ w' : SelfAvoidingWalk d (m + 1),
      ↥((sawLatticeNeighbors (w' (Fin.last (m + 1)))).erase (w' ⟨m, by omega⟩)) :=
  ⟨prefixStep w, ⟨w (Fin.last (m + 2)), Finset.mem_erase.mpr ⟨fun hy ↦ by
    have hidx : (⟨m, by omega⟩ : Fin (m + 3)) = (⟨m, by omega⟩ : Fin (m + 2)).castSucc := rfl
    exact absurd (Fin.mk.inj (w.injective (hy.trans (congrArg w hidx.symm)))) (by omega),
    mem_sawLatticeNeighbors.mpr (w.isLatticeStep_step (Fin.last (m + 1)))⟩⟩⟩

private theorem nonBacktrackEmbed_injective {d m : ℕ} :
    Function.Injective (nonBacktrackEmbed (d := d) (m := m)) := by
  intro w₁ w₂ hEq
  have hp : prefixStep w₁ = prefixStep w₂ := congrArg Sigma.fst hEq
  have hlast : w₁ (Fin.last (m + 2)) = w₂ (Fin.last (m + 2)) :=
    congrArg (fun z : Σ w' : SelfAvoidingWalk d (m + 1),
      ↥((sawLatticeNeighbors (w' (Fin.last (m + 1)))).erase (w' ⟨m, by omega⟩)) ↦
      z.2.1) hEq
  refine DFunLike.ext w₁ w₂ fun i ↦ funext fun x ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
  · exact congrFun (DFunLike.congr_fun hp k) x
  · exact congrFun hlast x

/-- **Non-backtracking step recursion**: $c_d(n + 1) \le (2d - 1) c_d(n)$ for all $n \ge 1$. -/
theorem sawCount_succ_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    sawCount d (n + 1) ≤ (2 * d - 1) * sawCount d n := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  rw [sawCount_def, sawCount_def, mul_comm]
  refine (Fintype.card_le_of_injective (nonBacktrackEmbed (d := d) (m := m))
    nonBacktrackEmbed_injective).trans_eq ?_
  rw [Fintype.card_sigma]
  have hfiber : ∀ w' : SelfAvoidingWalk d (m + 1), Fintype.card ↥((sawLatticeNeighbors
      (w' (Fin.last (m + 1)))).erase (w' ⟨m, by omega⟩)) = 2 * d - 1 := by
    intro w'; rw [Fintype.card_coe]
    have hmem : w' ⟨m, by omega⟩ ∈ sawLatticeNeighbors (w' (Fin.last (m + 1))) := by
      rw [mem_sawLatticeNeighbors]; refine isLatticeStep_symm ?_
      have h1 : (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := by ext; simp
      have h2 : Fin.last (m + 1) = (Fin.last m).succ := by ext; simp
      rw [h1, h2]; exact w'.isLatticeStep_step (Fin.last m)
    rw [Finset.card_erase_of_mem hmem, card_sawLatticeNeighbors]
  simp [hfiber]

/-- **Non-backtracking upper bound**: $c_d(n) \le 2d (2d - 1)^{n - 1}$ for all $n \ge 1$. -/
theorem sawCount_le_nonbacktracking (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    sawCount d n ≤ 2 * d * (2 * d - 1) ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    calc sawCount d (k + 1) ≤ (2 * d - 1) * sawCount d k := sawCount_succ_le d hk
      _ ≤ (2 * d - 1) * (2 * d * (2 * d - 1) ^ (k - 1)) := Nat.mul_le_mul_left _ ih
      _ = 2 * d * ((2 * d - 1) ^ (k - 1) * (2 * d - 1)) := by ring
      _ = 2 * d * (2 * d - 1) ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]

end SelfAvoidingWalks

/-! ### 3. Fekete Connective Constant $\mu_d$, Uniform Measure, and Bridges -/

section ConnectiveConstantAndBridges

/-- Logarithm of the $n$-step self-avoiding walk count $\log c_d(n)$. -/
def sawLogCount (d n : ℕ) : ℝ := Real.log (sawCount d n)

/-- Definitional expansion of `sawLogCount`. -/
theorem sawLogCount_def : sawLogCount = fun d n ↦ Real.log (sawCount d n) := by rfl

/-- Evaluation of `sawLogCount`. -/
@[simp, grind =]
theorem sawLogCount_apply (d n : ℕ) : sawLogCount d n = Real.log (sawCount d n) := by rfl

/-- Positivity of `sawCount d n` for $d \ge 1$. -/
theorem sawCount_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 < sawCount d n :=
  lt_of_lt_of_le (Nat.one_le_pow n d hd) (pow_le_sawCount d n)

/-- For $d \ge 1$, `sawLogCount d` is subadditive on $\mathbb{N}$. -/
theorem subadditive_sawLogCount (d : ℕ) (hd : 1 ≤ d) : Subadditive (sawLogCount d) := by
  intro m n
  have hmn_pos : (0 : ℝ) < sawCount d (m + n) := Nat.cast_pos.mpr (sawCount_pos hd (m + n))
  have hm_pos : (0 : ℝ) < sawCount d m := Nat.cast_pos.mpr (sawCount_pos hd m)
  have hn_pos : (0 : ℝ) < sawCount d n := Nat.cast_pos.mpr (sawCount_pos hd n)
  have hle : (sawCount d (m + n) : ℝ) ≤ (sawCount d m : ℝ) * (sawCount d n : ℝ) := by
    exact_mod_cast sawCount_add_le d m n
  rw [sawLogCount_apply, sawLogCount_apply, sawLogCount_apply, ← Real.log_mul hm_pos.ne' hn_pos.ne']
  exact Real.log_le_log hmn_pos hle

/-- Connective constant $\mu_d = \exp(\lim_{n \to \infty} n^{-1} \log c_d(n))$ for $d \ge 1$. -/
def sawConnectiveConstant (d : ℕ) : ℝ :=
  if hd : 1 ≤ d then Real.exp (subadditive_sawLogCount d hd).lim else 0

/-- Definitional expansion of `sawConnectiveConstant`. -/
theorem sawConnectiveConstant_def : sawConnectiveConstant =
    fun d ↦ if hd : 1 ≤ d then Real.exp (subadditive_sawLogCount d hd).lim else 0 := by rfl

/-- Definitional characterization of `sawConnectiveConstant d` for $d \ge 1$. -/
theorem sawConnectiveConstant_eq_exp_lim {d : ℕ} (hd : 1 ≤ d) :
    sawConnectiveConstant d = Real.exp (subadditive_sawLogCount d hd).lim := by
  rw [sawConnectiveConstant]; split_ifs; rfl

/-- Positivity of the connective constant $\mu_d > 0$ for $d \ge 1$. -/
theorem sawConnectiveConstant_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sawConnectiveConstant d := by
  rw [sawConnectiveConstant_eq_exp_lim hd]; exact Real.exp_pos _

/-- **Hammersley–Morton theorem (logarithmic form)**: $n^{-1} \log c_d(n) \to \log \mu_d$. -/
theorem tendsto_log_sawCount_div (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ Real.log (sawCount d n) / (n : ℝ)) atTop
      (𝓝 (Real.log (sawConnectiveConstant d))) := by
  rw [sawConnectiveConstant_eq_exp_lim hd, Real.log_exp]
  have hbdd : BddBelow (range fun n : ℕ ↦ sawLogCount d n / (n : ℝ)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast sawCount_pos hd n)) (Nat.cast_nonneg n)
  simpa only [sawLogCount_apply] using (subadditive_sawLogCount d hd).tendsto_lim hbdd

/-- **Hammersley–Morton theorem (root form)**: $c_d(n)^{1/n} \to \mu_d$ as $n \to \infty$. -/
theorem tendsto_sawCount_rpow_inv (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (sawCount d n : ℝ) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (sawConnectiveConstant d)) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (sawCount d n) / (n : ℝ))) atTop
      (𝓝 (sawConnectiveConstant d)) := by
    simpa only [Function.comp_def, Real.exp_log (sawConnectiveConstant_pos hd)] using
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_log_sawCount_div d hd)
  refine hexp.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  have hn_pos : (0 : ℝ) < sawCount d n := Nat.cast_pos.mpr (sawCount_pos hd n)
  dsimp only; rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv]

/-- Lower bound $d \le \mu_d$ on the connective constant for $d \ge 1$. -/
theorem le_sawConnectiveConstant {d : ℕ} (hd : 1 ≤ d) : (d : ℝ) ≤ sawConnectiveConstant d := by
  refine ge_of_tendsto (tendsto_sawCount_rpow_inv d hd) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpow := Real.pow_rpow_inv_natCast hd0 (Nat.ne_of_gt hn)
  have hle : (d : ℝ) ^ n ≤ (sawCount d n : ℝ) := by exact_mod_cast pow_le_sawCount d n
  calc (d : ℝ) = ((d : ℝ) ^ n) ^ ((n : ℝ)⁻¹) := hpow.symm
    _ ≤ (sawCount d n : ℝ) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hd0 n) hle (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Upper bound $\mu_d \le 2d - 1$ on the connective constant for $d \ge 1$. -/
theorem sawConnectiveConstant_le {d : ℕ} (hd : 1 ≤ d) :
    sawConnectiveConstant d ≤ 2 * (d : ℝ) - 1 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have h2d1_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  have hlog_le : Real.log (sawConnectiveConstant d) ≤ Real.log (2 * (d : ℝ) - 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsum : Tendsto (fun n : ℕ ↦ Real.log (2 * (d : ℝ)) * ((n : ℝ))⁻¹ +
        (1 - ((n : ℝ))⁻¹) * Real.log (2 * (d : ℝ) - 1)) atTop
        (𝓝 (Real.log (2 * (d : ℝ) - 1))) := by
      simpa using (hinv.const_mul (Real.log (2 * (d : ℝ)))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (Real.log (2 * (d : ℝ) - 1)))
    have hupper : Tendsto (fun n : ℕ ↦
        (Real.log (2 * (d : ℝ)) + ((n : ℝ) - 1) * Real.log (2 * (d : ℝ) - 1)) / (n : ℝ))
        atTop (𝓝 (Real.log (2 * (d : ℝ) - 1))) := by
      refine hsum.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      dsimp only; field_simp [hn_ne]
    refine le_of_tendsto_of_tendsto (tendsto_log_sawCount_div d hd) hupper
      ((eventually_ge_atTop 1).mono fun n hn ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    have hcnt_pos : (0 : ℝ) < sawCount d n := Nat.cast_pos.mpr (sawCount_pos hd n)
    have hnb : (sawCount d n : ℝ) ≤ (2 * (d : ℝ)) * (2 * (d : ℝ) - 1) ^ (n - 1) := by
      have hcast : (sawCount d n : ℝ) ≤ ((2 * d * (2 * d - 1) ^ (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast sawCount_le_nonbacktracking d hn
      have hsub : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at hcast; rwa [hsub] at hcast
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by linarith
    have hpow_pos : (0 : ℝ) < (2 * (d : ℝ) - 1) ^ (n - 1) := pow_pos h2d1_pos _
    calc Real.log (sawCount d n)
        ≤ Real.log ((2 * (d : ℝ)) * (2 * (d : ℝ) - 1) ^ (n - 1)) := Real.log_le_log hcnt_pos hnb
      _ = Real.log (2 * (d : ℝ)) + ((n : ℝ) - 1) * Real.log (2 * (d : ℝ) - 1) := by
          rw [Real.log_mul h2d_pos.ne' hpow_pos.ne', Real.log_pow, Nat.cast_sub hn, Nat.cast_one]
  exact (Real.log_le_log_iff (sawConnectiveConstant_pos hd) h2d1_pos).mp hlog_le

/-- Exact 1D connective constant: $\mu_1 = 1$. -/
@[simp]
theorem sawConnectiveConstant_one : sawConnectiveConstant 1 = 1 := by
  have hlo : (1 : ℝ) ≤ sawConnectiveConstant 1 := by
    simpa using le_sawConnectiveConstant (d := 1) le_rfl
  have hhi : sawConnectiveConstant 1 ≤ 1 := by
    have h := sawConnectiveConstant_le (d := 1) le_rfl; norm_num at h; exact h
  exact le_antisymm hhi hlo

/-- Uniform path measure on $n$-step self-avoiding walks on $\mathbb{Z}^d$. -/
def sawUniformMeasure (d n : ℕ) : Measure (SelfAvoidingWalk d n) :=
  ((sawCount d n : ℝ≥0∞)⁻¹) • Measure.count

/-- Definitional expansion of `sawUniformMeasure`. -/
theorem sawUniformMeasure_def : sawUniformMeasure = fun d n ↦
    ((sawCount d n : ℝ≥0∞)⁻¹) • (Measure.count : Measure (SelfAvoidingWalk d n)) := by rfl

/-- Evaluation of `sawUniformMeasure`. -/
@[simp, grind =]
theorem sawUniformMeasure_apply (d n : ℕ) :
    sawUniformMeasure d n = ((sawCount d n : ℝ≥0∞)⁻¹) • Measure.count := by rfl

/-- When $d \ge 1$ or $n = 0$, `sawUniformMeasure d n` is a probability measure. -/
theorem isProbabilityMeasure_sawUniform {d n : ℕ} (h : 1 ≤ d ∨ n = 0) :
    IsProbabilityMeasure (sawUniformMeasure d n) := by
  refine ⟨?_⟩
  rw [sawUniformMeasure_apply, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, ← sawCount_def]
  have hpos : 0 < sawCount d n := by
    rcases h with hd | rfl
    · exact sawCount_pos hd n
    · simp
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) (ENNReal.natCast_ne_top _)

/-- A self-avoiding walk $w$ on $\mathbb{Z}^d$ ($d \ge 1$) is a *Hammersley–Welsh bridge* if
$x_0(0) < x_0(k) \le x_0(n)$ for all $0 < k \le n$. -/
def IsSAWBridge {d n : ℕ} [NeZero d] (w : SelfAvoidingWalk d n) : Prop :=
  ∀ k : Fin (n + 1), 0 < k → w 0 0 < w k 0 ∧ w k 0 ≤ w (Fin.last n) 0

/-- Definitional expansion of `IsSAWBridge`. -/
theorem isSAWBridge_def {d n : ℕ} [NeZero d] : @IsSAWBridge d n _ = fun w ↦
    ∀ k : Fin (n + 1), 0 < k → w 0 0 < w k 0 ∧ w k 0 ≤ w (Fin.last n) 0 := by
  rfl

/-- Unfolding equivalence for `IsSAWBridge`. -/
@[simp, grind =]
theorem isSAWBridge_iff {d n : ℕ} [NeZero d] {w : SelfAvoidingWalk d n} : IsSAWBridge w ↔
    ∀ k : Fin (n + 1), 0 < k → w 0 0 < w k 0 ∧ w k 0 ≤ w (Fin.last n) 0 := by
  rfl

/-- Number $b_d(n)$ of $n$-step Hammersley–Welsh bridges on $\mathbb{Z}^d$. -/
def sawBridgeCount (d n : ℕ) : ℕ :=
  if hd : 0 < d then
    @Nat.card {w : SelfAvoidingWalk d n // @IsSAWBridge d n ⟨Nat.pos_iff_ne_zero.mp hd⟩ w}
  else 0

/-- Definitional expansion of `sawBridgeCount`. -/
theorem sawBridgeCount_def : sawBridgeCount = fun d n ↦ if hd : 0 < d then
    @Nat.card {w : SelfAvoidingWalk d n // @IsSAWBridge d n ⟨Nat.pos_iff_ne_zero.mp hd⟩ w}
  else 0 := by rfl

private def concatWalk {d m n : ℕ} (w₁ : SelfAvoidingWalk d m) (w₂ : SelfAvoidingWalk d n) :
    Fin (m + n + 1) → (Fin d → ℤ) :=
  fun k ↦ if h : k.1 ≤ m then w₁ ⟨k.1, Nat.lt_succ_of_le h⟩ else
    w₁ (Fin.last m) + w₂ ⟨k.1 - m, by omega⟩

private theorem concatWalk_of_le {d m n : ℕ} (w₁ : SelfAvoidingWalk d m)
    (w₂ : SelfAvoidingWalk d n) {k : Fin (m + n + 1)} (hk : k.1 ≤ m) :
    concatWalk w₁ w₂ k = w₁ ⟨k.1, Nat.lt_succ_of_le hk⟩ := by
  rw [concatWalk]; split_ifs; rfl

private theorem concatWalk_of_gt {d m n : ℕ} (w₁ : SelfAvoidingWalk d m)
    (w₂ : SelfAvoidingWalk d n) {k : Fin (m + n + 1)} (hk : ¬ k.1 ≤ m) :
    concatWalk w₁ w₂ k = w₁ (Fin.last m) + w₂ ⟨k.1 - m, by omega⟩ := by
  rw [concatWalk]; split_ifs; rfl

private theorem concatWalk_last {d m n : ℕ} (w₁ : SelfAvoidingWalk d m)
    (w₂ : SelfAvoidingWalk d n) :
    concatWalk w₁ w₂ (Fin.last (m + n)) = w₁ (Fin.last m) + w₂ (Fin.last n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hle : (Fin.last (m + 0) : Fin (m + 0 + 1)).1 ≤ m := by rw [Fin.val_last]; omega
    rw [concatWalk_of_le w₁ w₂ hle]
    have h0 : (⟨(Fin.last (m + 0)).1, Nat.lt_succ_of_le hle⟩ : Fin (m + 1)) =
        Fin.last m := Fin.ext (by simp [Fin.val_last])
    have h2 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0, h2, w₂.apply_zero, add_zero]
  · have hgt : ¬ (Fin.last (m + n) : Fin (m + n + 1)).1 ≤ m := by rw [Fin.val_last]; omega
    rw [concatWalk_of_gt w₁ w₂ hgt]
    have h2 : (⟨(Fin.last (m + n)).1 - m, by rw [Fin.val_last]; omega⟩ : Fin (n + 1)) =
        Fin.last n := Fin.ext (by simp [Fin.val_last])
    rw [h2]

private theorem isLatticeStep_concatWalk {d m n : ℕ} (w₁ : SelfAvoidingWalk d m)
    (w₂ : SelfAvoidingWalk d n) (k : Fin (m + n)) :
    IsLatticeStep (concatWalk w₁ w₂ k.castSucc) (concatWalk w₁ w₂ k.succ) := by
  have hcs : k.castSucc.1 = k.1 := rfl; have hsc : k.succ.1 = k.1 + 1 := rfl
  by_cases h1 : k.succ.1 ≤ m
  · rw [concatWalk_of_le w₁ w₂ (by omega), concatWalk_of_le w₁ w₂ h1]
    exact w₁.isLatticeStep_step ⟨k.1, by omega⟩
  · by_cases h0 : k.castSucc.1 ≤ m
    · rw [concatWalk_of_le w₁ w₂ h0, concatWalk_of_gt w₁ w₂ h1]
      have hlast : (⟨k.castSucc.1, Nat.lt_succ_of_le h0⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by change k.castSucc.1 = m; omega)
      have h0step := w₂.isLatticeStep_step ⟨0, by omega⟩
      have hcz : (⟨0, by omega⟩ : Fin n).castSucc = 0 := rfl
      rw [hcz, w₂.apply_zero] at h0step
      have hadd := (isLatticeStep_add_left (w₁ (Fin.last m)) 0
        (w₂ (⟨0, by omega⟩ : Fin n).succ)).mpr h0step
      rw [hlast]; rw [add_zero] at hadd
      have hidx : (⟨k.succ.1 - m, by omega⟩ : Fin (n + 1)) =
          (⟨0, by omega⟩ : Fin n).succ := by ext; simp only [Fin.val_succ]; omega
      rwa [hidx]
    · rw [concatWalk_of_gt w₁ w₂ h0, concatWalk_of_gt w₁ w₂ h1, isLatticeStep_add_left]
      have hidx1 : (⟨k.castSucc.1 - m, by omega⟩ : Fin (n + 1)) =
          (⟨k.1 - m, by omega⟩ : Fin n).castSucc := by ext; simp
      have hidx2 : (⟨k.succ.1 - m, by omega⟩ : Fin (n + 1)) =
          (⟨k.1 - m, by omega⟩ : Fin n).succ := by ext; simp only [Fin.val_succ]; omega
      rw [hidx1, hidx2]; exact w₂.isLatticeStep_step ⟨k.1 - m, by omega⟩

private theorem concatWalk_injective {d m n : ℕ} [NeZero d]
    (w₁ : SelfAvoidingWalk d m) (hw₁ : IsSAWBridge w₁)
    (w₂ : SelfAvoidingWalk d n) (hw₂ : IsSAWBridge w₂) :
    Function.Injective (concatWalk w₁ w₂) := by
  have hw₁_le : ∀ j : Fin (m + 1), w₁ j 0 ≤ w₁ (Fin.last m) 0 := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · obtain rfl : j = 0 := Fin.ext hj0
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rfl
      · exact (hw₁ (Fin.last m) (Fin.lt_def.mpr (by simp; omega))).1.le
    · exact (hw₁ j (Fin.lt_def.mpr hjpos)).2
  intro a b hab; by_cases ha : a.1 ≤ m <;> by_cases hb : b.1 ≤ m
  · rw [concatWalk_of_le w₁ w₂ ha, concatWalk_of_le w₁ w₂ hb] at hab
    exact Fin.ext (Fin.mk.inj (w₁.injective hab))
  · rw [concatWalk_of_le w₁ w₂ ha, concatWalk_of_gt w₁ w₂ hb] at hab
    have h0 := congrFun hab 0; simp only [Pi.add_apply] at h0
    have hja := hw₁_le ⟨a.1, Nat.lt_succ_of_le ha⟩
    have h2 := (hw₂ ⟨b.1 - m, by omega⟩
      (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by simp; omega)))).1
    rw [w₂.apply_zero_coord] at h2; omega
  · rw [concatWalk_of_gt w₁ w₂ ha, concatWalk_of_le w₁ w₂ hb] at hab
    have h0 := congrFun hab 0; simp only [Pi.add_apply] at h0
    have hjb := hw₁_le ⟨b.1, Nat.lt_succ_of_le hb⟩
    have h2 := (hw₂ ⟨a.1 - m, by omega⟩
      (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by simp; omega)))).1
    rw [w₂.apply_zero_coord] at h2; omega
  · rw [concatWalk_of_gt w₁ w₂ ha, concatWalk_of_gt w₁ w₂ hb] at hab
    exact Fin.ext (by have := Fin.mk.inj (w₂.injective (add_left_cancel hab)); omega)

private def bridgeConcat {d m n : ℕ} [NeZero d]
    (b₁ : {w : SelfAvoidingWalk d m // IsSAWBridge w})
    (b₂ : {w : SelfAvoidingWalk d n // IsSAWBridge w}) :
    {w : SelfAvoidingWalk d (m + n) // IsSAWBridge w} :=
  ⟨{ toFun := concatWalk b₁.1 b₂.1
     start_eq := by
       have h0le : (0 : Fin (m + n + 1)).1 ≤ m := Nat.zero_le m
       rw [concatWalk_of_le b₁.1 b₂.1 h0le]
       exact b₁.1.start_eq
     step_unit := fun k ↦
       isLatticeStep_iff_sq_sum_eq_one.mp (isLatticeStep_concatWalk b₁.1 b₂.1 k)
     injective := concatWalk_injective b₁.1 b₁.2 b₂.1 b₂.2 }, by
    intro k hk; have hkpos : 0 < k.1 := Fin.lt_def.mp hk
    have hlast_eq : concatWalk b₁.1 b₂.1 (Fin.last (m + n)) 0 =
        b₁.1 (Fin.last m) 0 + b₂.1 (Fin.last n) 0 := by
      simpa only [Pi.add_apply] using congrFun (concatWalk_last b₁.1 b₂.1) 0
    have hb1_last : 0 ≤ b₁.1 (Fin.last m) 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have h0 : (Fin.last 0 : Fin 1) = 0 := rfl; rw [h0, b₁.1.apply_zero_coord]
      · have h1 := (b₁.2 (Fin.last m) (Fin.lt_def.mpr (by simp; omega))).1
        rw [b₁.1.apply_zero_coord] at h1; exact h1.le
    have hb2_last : 0 ≤ b₂.1 (Fin.last n) 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · have h0 : (Fin.last 0 : Fin 1) = 0 := rfl; rw [h0, b₂.1.apply_zero_coord]
      · have h2 := (b₂.2 (Fin.last n) (Fin.lt_def.mpr (by simp; omega))).1
        rw [b₂.1.apply_zero_coord] at h2; exact h2.le
    change concatWalk b₁.1 b₂.1 0 0 < concatWalk b₁.1 b₂.1 k 0 ∧
      concatWalk b₁.1 b₂.1 k 0 ≤ concatWalk b₁.1 b₂.1 (Fin.last (m + n)) 0
    have h0le : (0 : Fin (m + n + 1)).1 ≤ m := Nat.zero_le m
    rw [concatWalk_of_le b₁.1 b₂.1 h0le]
    have h0eq : b₁.1 ⟨(0 : Fin (m + n + 1)).1, Nat.lt_succ_of_le h0le⟩ 0 = 0 := by
      have h0 : (⟨(0 : Fin (m + n + 1)).1, Nat.lt_succ_of_le h0le⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, b₁.1.apply_zero_coord]
    rw [h0eq]; by_cases hkm : k.1 ≤ m
    · have h1 := b₁.2 ⟨k.1, Nat.lt_succ_of_le hkm⟩
        (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by simp; omega)))
      rw [b₁.1.apply_zero_coord] at h1; rw [concatWalk_of_le b₁.1 b₂.1 hkm]; exact ⟨h1.1, by omega⟩
    · have h2 := b₂.2 ⟨k.1 - m, by omega⟩
        (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by simp; omega)))
      rw [b₂.1.apply_zero_coord] at h2; rw [concatWalk_of_gt b₁.1 b₂.1 hkm]
      simp only [Pi.add_apply]; exact ⟨by omega, by omega⟩⟩

private theorem bridgeConcat_injective {d m n : ℕ} [NeZero d] : Function.Injective (fun p :
    {w : SelfAvoidingWalk d m // IsSAWBridge w} × {w : SelfAvoidingWalk d n // IsSAWBridge w} ↦
    bridgeConcat p.1 p.2) := by
  rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ⟨⟨w₁', hw₁'⟩, ⟨w₂', hw₂'⟩⟩ hEq
  have hpath := congrArg (fun b : {w : SelfAvoidingWalk d (m + n) // IsSAWBridge w} ↦ ⇑b.1) hEq
  have hw1 : w₁ = w₁' := by
    refine DFunLike.ext w₁ w₁' fun k ↦ funext fun x ↦ ?_
    have hk := congrFun (congrFun hpath ⟨k.1, by omega⟩) x
    change concatWalk w₁ w₂ ⟨k.1, by omega⟩ x = concatWalk w₁' w₂' ⟨k.1, by omega⟩ x at hk
    rwa [concatWalk_of_le w₁ w₂ (Nat.lt_succ_iff.mp k.2),
      concatWalk_of_le w₁' w₂' (Nat.lt_succ_iff.mp k.2)] at hk
  subst hw1
  have hw2 : w₂ = w₂' := by
    refine DFunLike.ext w₂ w₂' fun k ↦ funext fun x ↦ ?_
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · obtain rfl : k = 0 := Fin.ext hk0; rw [w₂.apply_zero_coord, w₂'.apply_zero_coord]
    · have hk := congrFun (congrFun hpath ⟨m + k.1, by omega⟩) x
      change concatWalk w₁ w₂ ⟨m + k.1, by omega⟩ x =
        concatWalk w₁ w₂' ⟨m + k.1, by omega⟩ x at hk
      have hgt : ¬ (⟨m + k.1, by omega⟩ : Fin (m + n + 1)).1 ≤ m := by dsimp; omega
      rw [concatWalk_of_gt w₁ w₂ hgt, concatWalk_of_gt w₁ w₂' hgt] at hk
      have hidx : (⟨m + k.1 - m, by omega⟩ : Fin (n + 1)) = k := by ext; simp
      rw [hidx] at hk; exact add_left_cancel hk
  subst hw2; rfl

/-- **Hammersley–Welsh bridge supermultiplicativity**: $b_d(m) b_d(n) \le b_d(m + n)$. -/
theorem sawBridgeCount_mul_le (d m n : ℕ) :
    sawBridgeCount d m * sawBridgeCount d n ≤ sawBridgeCount d (m + n) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [sawBridgeCount]
  · have : NeZero d := ⟨Nat.ne_of_gt hd⟩
    rw [sawBridgeCount, sawBridgeCount, sawBridgeCount]
    simp only [hd, ↓reduceDIte, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective _ bridgeConcat_injective

end ConnectiveConstantAndBridges

/-! ### 4. Continuum Self-Intersection Local Time and SAW Witnesses -/

section SelfIntersectionAndWitnesses

/-- Mollified self-intersection local time
$L_T(\omega) = \int_{[0, T]^2} \varphi(X_s(\omega) - X_t(\omega)) \, ds \, dt$. -/
def selfIntersectionTime {Ω E : Type*} [AddCommGroup E]
    (φ : E → ℝ) (X : ℝ → Ω → E) (T : ℝ) (ω : Ω) : ℝ :=
  ∫ p : ℝ × ℝ in Set.Icc 0 T ×ˢ Set.Icc 0 T, φ (X p.1 ω - X p.2 ω)

/-- Definitional expansion of `selfIntersectionTime`. -/
theorem selfIntersectionTime_def {Ω E : Type*} [AddCommGroup E] : @selfIntersectionTime Ω E _ =
    fun φ X T ω ↦ ∫ p : ℝ × ℝ in Set.Icc 0 T ×ˢ Set.Icc 0 T, φ (X p.1 ω - X p.2 ω) := by rfl

/-- Evaluation of `selfIntersectionTime`. -/
theorem selfIntersectionTime_apply {Ω E : Type*} [AddCommGroup E]
    (φ : E → ℝ) (X : ℝ → Ω → E) (T : ℝ) (ω : Ω) : selfIntersectionTime φ X T ω =
    ∫ p : ℝ × ℝ in Set.Icc 0 T ×ˢ Set.Icc 0 T, φ (X p.1 ω - X p.2 ω) := by rfl

/-- Non-negativity of `selfIntersectionTime` when $\varphi \ge 0$. -/
theorem selfIntersectionTime_nonneg {Ω E : Type*} [AddCommGroup E]
    {φ : E → ℝ} (hφ : ∀ x, 0 ≤ φ x) (X : ℝ → Ω → E) (T : ℝ) (ω : Ω) :
    0 ≤ selfIntersectionTime φ X T ω :=
  MeasureTheory.integral_nonneg fun p ↦ hφ (X p.1 ω - X p.2 ω)

/-- Vanishing of `selfIntersectionTime` at $T = 0$. -/
@[simp]
theorem selfIntersectionTime_zero {Ω E : Type*} [AddCommGroup E]
    (φ : E → ℝ) (X : ℝ → Ω → E) (ω : Ω) : selfIntersectionTime φ X 0 ω = 0 := by
  rw [selfIntersectionTime_apply]
  have hvol : (volume : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 0) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  rw [Measure.restrict_eq_zero.mpr hvol, integral_zero_measure]

/-- Integrability of the self-intersection integrand on $[0, T]^2$ for continuous paths and
kernels. -/
theorem integrableOn_selfIntersectionTime_of_continuous {Ω E : Type*}
    [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
    {φ : E → ℝ} (hφ : Continuous φ) {X : ℝ → Ω → E} {ω : Ω}
    (hX : Continuous (fun t ↦ X t ω)) (T : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ φ (X p.1 ω - X p.2 ω)) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
  (hφ.comp ((hX.comp continuous_fst).sub
    (hX.comp continuous_snd))).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- Monotonicity of `selfIntersectionTime` in $T$ for non-negative kernels. -/
theorem selfIntersectionTime_mono {Ω E : Type*} [AddCommGroup E]
    {φ : E → ℝ} (hφ : ∀ x, 0 ≤ φ x) (X : ℝ → Ω → E) {S T : ℝ} (hST : S ≤ T) (ω : Ω)
    (hInt : IntegrableOn (fun p : ℝ × ℝ ↦ φ (X p.1 ω - X p.2 ω))
      (Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    selfIntersectionTime φ X S ω ≤ selfIntersectionTime φ X T ω := by
  rw [selfIntersectionTime_apply, selfIntersectionTime_apply]
  exact MeasureTheory.setIntegral_mono_set hInt (ae_of_all _ fun p ↦ hφ (X p.1 ω - X p.2 ω))
    (Eventually.of_forall fun _ hp ↦
      Set.prod_mono (Set.Icc_subset_Icc_right hST) (Set.Icc_subset_Icc_right hST) hp)

/-- **Superadditivity of mollified self-intersection local time**:
$L_S(\omega) + L_T(\theta_S \omega) \le L_{S + T}(\omega)$ for $S, T \ge 0$. -/
theorem selfIntersectionTime_superadditive {Ω E : Type*} [AddCommGroup E]
    {φ : E → ℝ} (hφ : ∀ x, 0 ≤ φ x) (X : ℝ → Ω → E) (shift : Ω → Ω)
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (ω : Ω)
    (hInt : IntegrableOn (fun p : ℝ × ℝ ↦ φ (X p.1 ω - X p.2 ω))
      (Set.Icc 0 (S + T) ×ˢ Set.Icc 0 (S + T)))
    (hShift : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T,
      X (S + u) ω - X (S + v) ω = X u (shift ω) - X v (shift ω)) :
    selfIntersectionTime φ X S ω + selfIntersectionTime φ X T (shift ω) ≤
      selfIntersectionTime φ X (S + T) ω := by
  let f : ℝ × ℝ → ℝ := fun p ↦ φ (X p.1 ω - X p.2 ω)
  let A : Set (ℝ × ℝ) := Set.Icc 0 S ×ˢ Set.Icc 0 S
  let B : Set (ℝ × ℝ) := Set.Icc S (S + T) ×ˢ Set.Icc S (S + T)
  let B' : Set (ℝ × ℝ) := B \ {(S, S)}
  have hA_sub : A ⊆ Set.Icc 0 (S + T) ×ˢ Set.Icc 0 (S + T) := Set.prod_mono
    (Set.Icc_subset_Icc_right (le_add_of_nonneg_right hT))
    (Set.Icc_subset_Icc_right (le_add_of_nonneg_right hT))
  have hB_sub : B ⊆ Set.Icc 0 (S + T) ×ˢ Set.Icc 0 (S + T) :=
    Set.prod_mono (Set.Icc_subset_Icc_left hS) (Set.Icc_subset_Icc_left hS)
  have hAB'_disj : Disjoint A B' := by
    rw [Set.disjoint_left]; rintro ⟨u, v⟩ ⟨⟨_, huS⟩, ⟨_, hvS⟩⟩ ⟨⟨⟨hSu, _⟩, ⟨hSv, _⟩⟩, hne⟩
    exact hne (Prod.ext (le_antisymm huS hSu) (le_antisymm hvS hSv))
  have hunion : (∫ p in A ∪ B', f p) = (∫ p in A, f p) + (∫ p in B', f p) :=
    MeasureTheory.setIntegral_union hAB'_disj
      ((measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_singleton _))
      (hInt.mono_set hA_sub) (hInt.mono_set (Set.sdiff_subset.trans hB_sub))
  have hle : (∫ p in A ∪ B', f p) ≤ ∫ p in Set.Icc 0 (S + T) ×ˢ Set.Icc 0 (S + T), f p :=
    MeasureTheory.setIntegral_mono_set hInt (ae_of_all _ fun p ↦ hφ _)
      (Eventually.of_forall fun _ hp ↦ Set.union_subset hA_sub (Set.sdiff_subset.trans hB_sub) hp)
  have hsing : (volume : Measure (ℝ × ℝ)) {(S, S)} = 0 := by
    rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hB'_ae : B' =ᵐ[volume] B := ae_eq_set.mpr ⟨by simp [B'],
    measure_mono_null (fun ⟨u, v⟩ ⟨hm, hnm⟩ ↦ by by_contra h; exact hnm ⟨hm, h⟩) hsing⟩
  have hB_eq : (∫ p in B, f p) = selfIntersectionTime φ X T (shift ω) := by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addLeft S).prodCongr (MeasurableEquiv.addLeft S)
    have he : ∀ p : ℝ × ℝ, e p = (S + p.1, S + p.2) := fun _ ↦ rfl
    have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_add_left volume S).prod (measurePreserving_add_left volume S)
    have himg : e '' (Set.Icc 0 T ×ˢ Set.Icc 0 T) = B := by
      ext ⟨u, v⟩; simp only [B, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists, he,
        Prod.mk.injEq]
      constructor
      · rintro ⟨u₀, v₀, ⟨_, _⟩, rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
        exact ⟨u - S, v - S, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
          by ring, by ring⟩
    rw [← himg, hmp.setIntegral_image_emb e.measurableEmbedding]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
    rintro ⟨u, v⟩ ⟨hu, hv⟩; simp only [f, he]; rw [hShift u hu v hv]
  calc selfIntersectionTime φ X S ω + selfIntersectionTime φ X T (shift ω)
      = (∫ p in A, f p) + (∫ p in B', f p) := by
          rw [selfIntersectionTime_apply, ← hB_eq, setIntegral_congr_set hB'_ae]
    _ = ∫ p in A ∪ B', f p := hunion.symm
    _ ≤ selfIntersectionTime φ X (S + T) ω := hle

/-- Positive witness: the straight coordinate-$0$ walk of length $n$ in $\mathbb{Z}^d$ ($d \ge 1$)
is a self-avoiding walk and a Hammersley–Welsh bridge. -/
def straightWalk (d n : ℕ) [NeZero d] : SelfAvoidingWalk d n where
  toFun k := (Pi.single 0 (k.1 : ℤ) : Fin d → ℤ)
  start_eq := by simp
  step_unit k := by
    refine isLatticeStep_iff_sq_sum_eq_one.mp ?_
    have hstep := isLatticeStep_add_smul_single
      (Pi.single (0 : Fin d) (k.1 : ℤ) : Fin d → ℤ) 0 (Or.inr rfl)
    have hEq : (Pi.single (0 : Fin d) (k.succ.1 : ℤ) : Fin d → ℤ) =
        (Pi.single (0 : Fin d) (k.castSucc.1 : ℤ) : Fin d → ℤ) +
        (1 : ℤ) • (Pi.single 0 (1 : ℤ) : Fin d → ℤ) := by
      ext j; by_cases hj : j = 0 <;> simp [hj, Fin.val_succ, Fin.val_castSucc]
    rwa [hEq]
  injective a b hab := Fin.ext (Int.ofNat.inj (by simpa using congrFun hab 0))

/-- `straightWalk d n` satisfies `IsSAWBridge`. -/
theorem isSAWBridge_straightWalk (d n : ℕ) [NeZero d] : IsSAWBridge (straightWalk d n) := by
  intro k hk
  have hcoe : ∀ j : Fin (n + 1), straightWalk d n j 0 = (j.1 : ℤ) := fun j ↦ by
    change (Pi.single (0 : Fin d) (j.1 : ℤ) : Fin d → ℤ) 0 = (j.1 : ℤ)
    simp
  have h0 := hcoe 0
  simp only [Fin.val_zero, CharP.cast_eq_zero] at h0
  have hn0 := hcoe (Fin.last n)
  simp only [Fin.val_last] at hn0
  rw [h0, hcoe k, hn0]
  exact ⟨Nat.cast_pos.mpr (Fin.lt_def.mp hk), Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)⟩

/-- Positive 2D turning witness: the 2-step right-angle walk $(0,0) \to (1,0) \to (1,1)$. -/
def twoStepRightAngleWitness : SelfAvoidingWalk 2 2 where
  toFun k := ![ ![(0 : ℤ), 0], ![(1 : ℤ), 0], ![(1 : ℤ), 1] ] k
  start_eq := by ext i; fin_cases i <;> rfl
  step_unit k := by fin_cases k <;> decide
  injective a b hab := by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-- Positive witness: a constant path with unit interaction kernel on $[0, 1]^2$ has
self-intersection local time $1$. -/
theorem selfIntersectionTime_const_witness :
    selfIntersectionTime (fun _ : ℝ ↦ (1 : ℝ)) (fun (_ : ℝ) (_ : Unit) ↦ (0 : ℝ)) 1 () = 1 := by
  rw [selfIntersectionTime_apply, MeasureTheory.integral_const,
    Measure.real_def, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  norm_num

/-- Negative witness: a backtracking 2-step path $0 \to 1 \to 0$ on $\mathbb{Z}$ takes valid
unit steps from $0$ yet fails injectivity. -/
theorem backtrackingPath_not_injective :
    let γ : Fin 3 → (Fin 1 → ℤ) := fun k _ ↦ if k.1 = 1 then 1 else 0
    γ 0 = 0 ∧ (∀ k : Fin 2, IsLatticeStep (γ k.castSucc) (γ k.succ)) ∧
      ¬ Function.Injective γ := by
  intro γ; refine ⟨by ext i; simp [γ], fun k ↦ ?_, fun hinj ↦ ?_⟩
  · fin_cases k <;> (rw [isLatticeStep_iff]; decide)
  · exact absurd (hinj (by ext i; simp [γ]) : (0 : Fin 3) = 2) (by decide)

/-- Negative witness: the diagonal move $(0, 0) \to (1, 1)$ in $\mathbb{Z}^2$ is not a lattice
step. -/
theorem diagonalStep_not_isLatticeStep : ¬ IsLatticeStep (0 : Fin 2 → ℤ) (fun _ ↦ 1) := by
  rw [isLatticeStep_iff]; decide

/-- Negative witness: a valid 3-step self-avoiding walk in $\mathbb{Z}^2$ whose first step moves
orthogonally to $x_0$ fails `IsSAWBridge`. -/
theorem loopingWalk_not_isSAWBridge : ∃ w : SelfAvoidingWalk 2 3, ¬ IsSAWBridge w := by
  let w : SelfAvoidingWalk 2 3 :=
    { toFun := ![ ![(0 : ℤ), 0], ![(0 : ℤ), 1], ![(1 : ℤ), 1], ![(1 : ℤ), 0] ]
      start_eq := by ext i; fin_cases i <;> rfl
      step_unit := fun k ↦ by fin_cases k <;> decide
      injective := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide) }
  refine ⟨w, fun hw ↦ ?_⟩
  have h1 := (hw 1 (by decide)).1; have h00 : w 0 0 = 0 := rfl
  have h10 : w 1 0 = 0 := rfl; omega

end SelfIntersectionAndWitnesses

end ProbabilityTheory
