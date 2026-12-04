module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import PaperLib.Probability.RandomWalk.KilledGreen.Basic
public import PaperLib.Probability.RandomWalk.KilledGreen.LastExit
public import PaperLib.Probability.RandomWalk.LatticeWalk.GreenAsymptotics
public import PaperLib.Probability.RandomWalk.LatticeWalk.PotentialKernel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max

/-!
# Discrete Harmonic Analysis, Ball Green Bounds, and Harnack Inequality on `ℤᵈ`

We develop finite-domain discrete harmonic analysis, killed-Green Poisson and exit-potential
representations, two-sided Euclidean-ball killed-Green bounds, the discrete Harnack inequality
for all `d ≥ 2`, and the iterated Harnack chaining lemma for
`PaperLib.ProbabilityTheory.latticeWalk d`.

## Main declarations

* `ProbabilityTheory.IsLatticeHarmonicOn`, `ProbabilityTheory.isLatticeHarmonicOn_comp_add`:
  discrete harmonicity predicate on `D : Set (Fin d → ℤ)` and translation invariance.
* `ProbabilityTheory.nonneg_of_superharmonic_finite`,
  `ProbabilityTheory.eq_zero_of_isLatticeHarmonicOn_finite`: finite-domain discrete minimum
  principle and Dirichlet uniqueness.
* `ProbabilityTheory.eq_sum_killedGreen_sub_avg_of_finite`: finite-domain killed-Green Poisson
  representation.
* `ProbabilityTheory.latticeWalk_two_killedGreen_compl_eq_sum_potentialKernel`,
  `ProbabilityTheory.latticeWalk_killedGreen_compl_eq_sub_sum_green`: exact exit-potential
  (`d = 2`) and exit-Green (`3 ≤ d`) formulas for finite-domain killed Green functions.
* `ProbabilityTheory.exists_lattice_killedGreen_ball_bounds_of_three_le`,
  `ProbabilityTheory.exists_lattice_killedGreen_ball_lower`,
  `ProbabilityTheory.exists_lattice_killedGreen_ball_bounds_two`: two-sided killed-Green bounds
  on Euclidean balls `B(x₀, 26 R)` in dimensions `d ≥ 3` and `d = 2`.
* `ProbabilityTheory.exists_lattice_harnack_ball`, `ProbabilityTheory.lattice_harnack_chain`:
  discrete Harnack inequality on Euclidean balls for all `d ≥ 2` and iterated chaining along
  bounded-step sequences.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset Real Topology

namespace ProbabilityTheory

/-! ### Section 1: Discrete Harmonic Functions and Finite-Domain Potential Theory -/

section DiscreteHarmonic

/-- A real-valued function `u : (Fin d → ℤ) → ℝ` is **discrete harmonic** on `D : Set (Fin d → ℤ)`
if for every `x ∈ D`, `u x` equals the uniform average of `u` over the `2 d` nearest neighbors of
`x` in `SimpleGraph.latticeGraph d`. -/
def IsLatticeHarmonicOn (d : ℕ) (D : Set (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ x ∈ D, u x = (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, u y

/-- Definitional expansion of `IsLatticeHarmonicOn`. -/
theorem isLatticeHarmonicOn_def (d : ℕ) (D : Set (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) :
    IsLatticeHarmonicOn d D u ↔
      ∀ x ∈ D, u x = (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, u y :=
  Iff.rfl

/-- Evaluation characterization of `IsLatticeHarmonicOn`. -/
@[simp, grind =]
theorem isLatticeHarmonicOn_iff (d : ℕ) (D : Set (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) :
    IsLatticeHarmonicOn d D u ↔
      ∀ x ∈ D, u x = (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, u y :=
  Iff.rfl

/-- Monotonicity of `IsLatticeHarmonicOn` under shrinking the domain. -/
theorem IsLatticeHarmonicOn.mono {d : ℕ} {D₁ D₂ : Set (Fin d → ℤ)}
    {u : (Fin d → ℤ) → ℝ} (hu : IsLatticeHarmonicOn d D₂ u) (hsub : D₁ ⊆ D₂) :
    IsLatticeHarmonicOn d D₁ u := fun x hx ↦ hu x (hsub hx)

/-- Coordinate-sum expansion of a sum over `neighborFinset` in `SimpleGraph.latticeGraph d`. -/
theorem sum_neighborFinset_latticeGraph_eq_sum_fin {d : ℕ} {α : Type*} [AddCommMonoid α]
    (x : Fin d → ℤ) (f : (Fin d → ℤ) → α) :
    ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, f y =
      ∑ i : Fin d, (f (x + Pi.single i 1) + f (x - Pi.single i 1)) := by
  rw [SimpleGraph.neighborFinset_latticeGraph, Finset.sum_image
    (fun p _ q _ h ↦ latticeSignedBasis_injective d (add_left_cancel h)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, latticeSignedBasis_def, latticeSignedBasis_def]
  simp [sub_eq_add_neg, Pi.single_neg]

private lemma sum_neighborFinset_add_right {d : ℕ} {α : Type*} [AddCommMonoid α]
    (x v : Fin d → ℤ) (f : (Fin d → ℤ) → α) :
    ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, f (y + v) =
      ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset (x + v), f y := by
  rw [sum_neighborFinset_latticeGraph_eq_sum_fin, sum_neighborFinset_latticeGraph_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1 <;> (congr 1; abel)

private lemma card_neighborFinset_real (d : ℕ) (x : Fin d → ℤ) :
    (((SimpleGraph.latticeGraph d).neighborFinset x).card : ℝ) = 2 * (d : ℝ) := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_latticeGraph]
  push_cast; rfl

private lemma latticeWalk_real_singleton_of_adj (d : ℕ) [NeZero d] {x y : Fin d → ℤ}
    (h : (SimpleGraph.latticeGraph d).Adj x y) :
    ((latticeWalk d) x).real {y} = (2 * (d : ℝ))⁻¹ := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  rw [measureReal_def, ← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph d,
    ProbabilityTheory.Kernel.transitionKernelOfMatrix_apply_singleton,
    (SimpleGraph.latticeGraph d).srwMatrix_of_adj h, SimpleGraph.degree_latticeGraph,
    Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_ofReal (inv_nonneg.mpr hd_pos.le)]

private lemma latticeWalk_apply_singleton_of_not_adj (d : ℕ) [NeZero d] {x y : Fin d → ℤ}
    (h : ¬ (SimpleGraph.latticeGraph d).Adj x y) :
    (latticeWalk d) x {y} = 0 := by
  rw [← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph d,
    ProbabilityTheory.Kernel.transitionKernelOfMatrix_apply_singleton,
    (SimpleGraph.latticeGraph d).srwMatrix_of_not_adj h, ENNReal.ofReal_zero]

/-- Rewriting a countable one-step `latticeWalk d` sum as a finite neighbor-finset average. -/
theorem tsum_latticeWalk_real_mul (d : ℕ) [NeZero d] (x : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ) :
    (∑' y : Fin d → ℤ, ((latticeWalk d) x).real {y} * f y) =
      (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, f y := by
  have hsupp : ∀ y : Fin d → ℤ, y ∉ (SimpleGraph.latticeGraph d).neighborFinset x →
      ((latticeWalk d) x).real {y} * f y = 0 := fun y hy ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp [measureReal_def, latticeWalk_apply_singleton_of_not_adj d hy]
  rw [tsum_eq_sum hsupp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [latticeWalk_real_singleton_of_adj d ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)]

/-- Triangle inequality for the Euclidean lattice norm `latticeNorm`. -/
theorem latticeNorm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    latticeNorm (x + y) ≤ latticeNorm x + latticeNorm y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin d ↦ (x j : ℝ)) (fun j : Fin d ↦ (y j : ℝ))
  have hprod : ∑ j : Fin d, (x j : ℝ) * (y j : ℝ) ≤ latticeNorm x * latticeNorm y := by
    have h1 : (∑ j : Fin d, (x j : ℝ) * (y j : ℝ)) ^ 2 ≤ (latticeNorm x * latticeNorm y) ^ 2 := by
      rw [mul_pow, latticeNorm_sq, latticeNorm_sq, latticeNormSq_def, latticeNormSq_def]
      exact hcs
    exact le_of_abs_le ((sq_le_sq.mp h1).trans_eq
      (abs_of_nonneg (mul_nonneg (latticeNorm_nonneg x) (latticeNorm_nonneg y))))
  have hsq : latticeNorm (x + y) ^ 2 ≤ (latticeNorm x + latticeNorm y) ^ 2 := by
    rw [latticeNorm_sq, latticeNormSq_def]
    calc ∑ j : Fin d, ((x + y) j : ℝ) ^ 2
        = (∑ j : Fin d, (x j : ℝ) ^ 2) + (∑ j : Fin d, (y j : ℝ) ^ 2) +
            2 * ∑ j : Fin d, (x j : ℝ) * (y j : ℝ) := by
          simp_rw [Pi.add_apply, Int.cast_add, add_sq, mul_assoc, Finset.sum_add_distrib,
            ← Finset.mul_sum]; ring
      _ ≤ latticeNorm x ^ 2 + latticeNorm y ^ 2 + 2 * (latticeNorm x * latticeNorm y) := by
          rw [latticeNorm_sq, latticeNorm_sq, latticeNormSq_def, latticeNormSq_def]; linarith
      _ = (latticeNorm x + latticeNorm y) ^ 2 := by ring
  nlinarith [latticeNorm_nonneg (x + y), latticeNorm_nonneg x, latticeNorm_nonneg y]

private lemma latticeNorm_sub_le {d : ℕ} (x y : Fin d → ℤ) :
    latticeNorm (x - y) ≤ latticeNorm x + latticeNorm y := by
  simpa only [sub_eq_add_neg, latticeNorm_neg] using latticeNorm_add_le x (-y)

private lemma latticeNorm_adj_sub_eq_one {d : ℕ} {x y : Fin d → ℤ}
    (h : (SimpleGraph.latticeGraph d).Adj x y) : latticeNorm (y - x) = 1 := by
  obtain ⟨⟨i, b⟩, rfl⟩ := h
  rw [add_sub_cancel_left, latticeNorm_def, latticeNormSq_def]
  have hsq : ∑ j : Fin d, (latticeSignedBasis d (i, b) j : ℝ) ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · cases b <;> simp [latticeSignedBasis_apply]
    · intro j _ hj; simp [latticeSignedBasis_apply, hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsq, Real.sqrt_one]

/-- Euclidean norm is bounded above by the `ℓ₁` norm on `ℤᵈ`. -/
theorem latticeNorm_le_intL1Norm {d : ℕ} (x : Fin d → ℤ) :
    latticeNorm x ≤ (Combinatorics.Grid.intL1Norm x : ℝ) := by
  have hsq : latticeNorm x ^ 2 ≤ (Combinatorics.Grid.intL1Norm x : ℝ) ^ 2 := by
    rw [latticeNorm_sq, latticeNormSq_def, Combinatorics.Grid.intL1Norm_def, Nat.cast_sum]
    have hterm (j : Fin d) : (x j : ℝ) ^ 2 = ((x j).natAbs : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    simp_rw [hterm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ Nat.cast_nonneg _
  nlinarith [latticeNorm_nonneg x, Nat.cast_nonneg (α := ℝ) (Combinatorics.Grid.intL1Norm x)]

/-- `ℓ₁` norm is bounded above by `d` times the Euclidean norm on `ℤᵈ`. -/
theorem intL1Norm_le_mul_latticeNorm {d : ℕ} (x : Fin d → ℤ) :
    (Combinatorics.Grid.intL1Norm x : ℝ) ≤ (d : ℝ) * latticeNorm x := by
  rw [Combinatorics.Grid.intL1Norm_def, Nat.cast_sum]
  calc ∑ j : Fin d, ((x j).natAbs : ℝ)
      ≤ ∑ _j : Fin d, latticeNorm x := Finset.sum_le_sum fun j _ ↦ by
        have hsq : ((x j).natAbs : ℝ) ^ 2 ≤ latticeNorm x ^ 2 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs, latticeNorm_sq,
            latticeNormSq_def]
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ j)
        nlinarith [Nat.cast_nonneg (α := ℝ) (x j).natAbs, latticeNorm_nonneg x]
    _ = (d : ℝ) * latticeNorm x := by simp

/-- Translation invariance of discrete harmonicity on `ℤ^d`. -/
theorem isLatticeHarmonicOn_comp_add (d : ℕ) (D : Set (Fin d → ℤ))
    (u : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) :
    IsLatticeHarmonicOn d D (fun x ↦ u (x + v)) ↔ IsLatticeHarmonicOn d ((· + v) '' D) u := by
  simp only [isLatticeHarmonicOn_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    rw [← sum_neighborFinset_add_right x v u]; exact h x hx
  · intro h x hx
    rw [sum_neighborFinset_add_right x v u]; exact h (x + v) ⟨x, hx, rfl⟩

/-- **Finite-domain discrete minimum principle**: if `u` is superharmonic on a finite set `D`
and nonnegative outside `D`, then `u` is nonnegative everywhere. -/
theorem nonneg_of_superharmonic_finite {d : ℕ} [NeZero d] (D : Finset (Fin d → ℤ))
    {u : (Fin d → ℤ) → ℝ}
    (hsuper : ∀ x ∈ D,
      (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, u y ≤ u x)
    (hbdry : ∀ y, y ∉ D → 0 ≤ u y) (x : Fin d → ℤ) : 0 ≤ u x := by
  by_contra hneg
  push Not at hneg
  have hD_ne : D.Nonempty := ⟨x, by by_contra hx; linarith [hbdry x hx]⟩
  obtain ⟨x₀, hx₀D, hx₀_min⟩ := D.exists_min_image u hD_ne
  have hm_neg : u x₀ < 0 :=
    lt_of_le_of_lt (hx₀_min x (by by_contra hx; linarith [hbdry x hx])) hneg
  let M : Finset (Fin d → ℤ) := D.filter fun z ↦ u z = u x₀
  have hM_ne : M.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀D, rfl⟩⟩
  obtain ⟨z, hzM, hz_max⟩ := M.exists_max_image (fun w : Fin d → ℤ ↦ w 0) hM_ne
  obtain ⟨hzD, huz⟩ := Finset.mem_filter.mp hzM
  have hge_all : ∀ y : Fin d → ℤ, u z ≤ u y := fun y ↦ by
    by_cases hyD : y ∈ D
    · exact huz ▸ hx₀_min y hyD
    · linarith [hbdry y hyD]
  set e0 : Fin d → ℤ := Pi.single 0 1
  have hstep_mem : z + e0 ∈ (SimpleGraph.latticeGraph d).neighborFinset z := by
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.latticeGraph_adj]
    exact ⟨(0, true), by simp [e0, latticeSignedBasis_true]⟩
  have hstrict : u z < u (z + e0) := by
    by_contra hle
    have heq : u (z + e0) = u z := le_antisymm (not_lt.mp hle) (hge_all (z + e0))
    have hnotD : z + e0 ∉ D := fun hmem ↦ by
      have hM' : z + e0 ∈ M := Finset.mem_filter.mpr ⟨hmem, heq.trans huz⟩
      have hcoord := hz_max (z + e0) hM'
      simp [e0] at hcoord
    linarith [hbdry (z + e0) hnotD]
  have hsum_gt : ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, u z <
      ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, u y :=
    Finset.sum_lt_sum (fun y _ ↦ hge_all y) ⟨z + e0, hstep_mem, hstrict⟩
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hconst :
      (2 * (d : ℝ))⁻¹ * ∑ _y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, u z = u z := by
    rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_real, inv_mul_cancel_left₀ hd_pos.ne']
  have havg_gt : u z < (2 * (d : ℝ))⁻¹ *
      ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, u y := by
    rw [← hconst]; exact mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hd_pos)
  linarith [hsuper z hzD]

/-- **Finite-domain discrete Dirichlet uniqueness**: a function discrete harmonic on a finite set
`D` and vanishing outside `D` vanishes identically. -/
theorem eq_zero_of_isLatticeHarmonicOn_finite {d : ℕ} [NeZero d] (D : Finset (Fin d → ℤ))
    {u : (Fin d → ℤ) → ℝ} (hharm : IsLatticeHarmonicOn d (D : Set (Fin d → ℤ)) u)
    (hzero : ∀ x, x ∉ D → u x = 0) (x : Fin d → ℤ) : u x = 0 := by
  have hpos : 0 ≤ u x :=
    nonneg_of_superharmonic_finite D (fun z hz ↦ (hharm z hz).symm.le)
      (fun y hy ↦ (hzero y hy).symm.le) x
  have hneg : 0 ≤ -u x :=
    nonneg_of_superharmonic_finite D (u := fun y ↦ -u y)
      (fun z hz ↦ by
        simp only [Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]
        exact (hharm z hz).le)
      (fun y hy ↦ by simp [hzero y hy]) x
  linarith

private lemma compl_finset_nonempty {d : ℕ} [NeZero d] (D : Finset (Fin d → ℤ)) :
    ((D : Set (Fin d → ℤ))ᶜ).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
  exact Set.infinite_univ (hempty ▸ D.finite_toSet)

/-- **Finite-domain killed-Green Poisson representation**: any function `f` vanishing outside a
finite set `D` equals the killed-Green potential of its discrete negative Laplacian on `D`. -/
theorem eq_sum_killedGreen_sub_avg_of_finite {d : ℕ} [NeZero d] (D : Finset (Fin d → ℤ))
    {f : (Fin d → ℤ) → ℝ} (hf : ∀ x, x ∉ D → f x = 0) (x : Fin d → ℤ) :
    f x = ∑ z ∈ D, (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ x z *
      (f z - (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, f y) := by
  let A : Set (Fin d → ℤ) := (D : Set (Fin d → ℤ))ᶜ
  have hA_ne : A.Nonempty := compl_finset_nonempty D
  let g (z : Fin d → ℤ) : ℝ :=
    f z - (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, f y
  let w (v : Fin d → ℤ) : ℝ := ∑ z ∈ D, (latticeWalk d).killedGreen A v z * g z
  suffices hdiff : f x - w x = 0 by linarith
  refine eq_zero_of_isLatticeHarmonicOn_finite D (u := fun v ↦ f v - w v) ?_ ?_ x
  · intro u hu
    have hu_notA : u ∉ A := by simp [A, hu]
    have hstep (z : Fin d → ℤ) : (latticeWalk d).killedGreen A u z =
        (if u = z then 1 else 0) + (2 * (d : ℝ))⁻¹ *
          ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset u,
            (latticeWalk d).killedGreen A y z := by
      rw [← tsum_latticeWalk_real_mul]
      exact (latticeWalk d).killedGreen_eq_tsum_step hu_notA
        (latticeWalk_killedGreenENNReal_ne_top_of_nonempty d hA_ne u z)
    have hw_eq : w u = g u + (2 * (d : ℝ))⁻¹ *
        ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset u, w y := by
      dsimp only [w]
      simp_rw [hstep, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, mul_assoc, ← Finset.mul_sum]
      rw [ite_eq_left (Finset.mem_coe.mp hu)]
      congr 2
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [Finset.sum_sub_distrib, mul_sub]
    dsimp only [g] at hw_eq
    linarith
  · intro u hu
    have huA : u ∈ A := by simp [A, hu]
    have hw0 : w u = 0 := Finset.sum_eq_zero fun z _ ↦ by
      rw [(latticeWalk d).killedGreen_of_mem_left A.to_countable.measurableSet huA z, zero_mul]
    rw [hf u hu, hw0, sub_self]

private lemma exit_prob_eq_sum_killedGreen {d : ℕ} [NeZero d] (D : Finset (Fin d → ℤ))
    {x w : Fin d → ℤ} (hx : x ∈ D) (hw : w ∉ D) :
    (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
        {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k y ↦ y k)
            (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} =
      (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset w,
        (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ y x := by
  let A : Set (Fin d → ℤ) := (D : Set (Fin d → ℤ))ᶜ
  have hA_ne : A.Nonempty := compl_finset_nonempty D
  have hx_notA : x ∉ A := by simp [A, hx]
  have hw_A : w ∈ A := by simp [A, hw]
  have henn := (latticeWalk d).hitting_eq_tsum_killedGreenENNReal
    (fun p q ↦ by simpa [pow_one] using latticeWalk_pow_symm d 1 p q) hx_notA hw_A
  have hsupp : ∀ y : Fin d → ℤ, y ∉ (SimpleGraph.latticeGraph d).neighborFinset w →
      (latticeWalk d) w {y} * (latticeWalk d).killedGreenENNReal A y x = 0 := fun y hy ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp [latticeWalk_apply_singleton_of_not_adj d hy]
  rw [tsum_eq_sum hsupp] at henn
  have hfin : ∀ y ∈ (SimpleGraph.latticeGraph d).neighborFinset w,
      (latticeWalk d) w {y} * (latticeWalk d).killedGreenENNReal A y x ≠ ⊤ := fun y _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _)
      (latticeWalk_killedGreenENNReal_ne_top_of_nonempty d hA_ne y x)
  rw [measureReal_def, henn, ENNReal.toReal_sum hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def,
    latticeWalk_real_singleton_of_adj d ((SimpleGraph.mem_neighborFinset _ _ _).mp hy),
    ← ProbabilityTheory.Kernel.killedGreen_def]

private lemma exit_prob_eq_zero_of_notMem_outerBdry {d : ℕ} [NeZero d] (D : Finset (Fin d → ℤ))
    {x w : Fin d → ℤ} (hx : x ∈ D) (hw : w ∉ D)
    (hwB : w ∉ (D.biUnion fun u ↦ (SimpleGraph.latticeGraph d).neighborFinset u) \ D) :
    (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
        {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k y ↦ y k)
            (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} = 0 := by
  rw [exit_prob_eq_sum_killedGreen D hx hw]
  suffices h0 : ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset w,
      (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ y x = 0 by rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hy_notD : y ∉ D := fun hyD ↦ hwB (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
    ⟨y, hyD, by simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] using hy⟩, hw⟩)
  exact (latticeWalk d).killedGreen_of_mem_left
    ((D : Set (Fin d → ℤ))ᶜ).to_countable.measurableSet (by simp [hy_notD]) x

private lemma eq_sum_exit_prob_add_killedGreen_of_finite {d : ℕ} [NeZero d]
    (D : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} (hx : x ∈ D) :
    let B := (D.biUnion fun u ↦ (SimpleGraph.latticeGraph d).neighborFinset u) \ D
    h x =
      (∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
          {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
            stoppedValue (fun k y ↦ y k)
              (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} * h w) +
      ∑ z ∈ D, (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ x z *
        (h z - (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, h y) := by
  intro B
  let f (v : Fin d → ℤ) : ℝ := if v ∈ D then h v else 0
  have hrep := eq_sum_killedGreen_sub_avg_of_finite D (f := f) (fun v hv ↦ by simp [f, hv]) x
  rw [show f x = h x by simp [f, hx]] at hrep
  have hsplit (z : Fin d → ℤ) (hz : z ∈ D) :
      f z - (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, f y =
        (h z - (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, h y) +
        (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z,
          (if y ∈ B then h y else 0) := by
    have hnb : ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, f y +
        ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, (if y ∈ B then h y else 0) =
        ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, h y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      dsimp only [f]
      by_cases hyD : y ∈ D
      · have hyB : y ∉ B := fun hB ↦ (Finset.mem_sdiff.mp hB).2 hyD
        simp [hyD, hyB]
      · have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨z, hz, hy⟩, hyD⟩
        simp [hyD, hyB]
    rw [show f z = h z by simp [f, hz]]
    linarith [congrArg ((2 * (d : ℝ))⁻¹ * ·) hnb]
  rw [Finset.sum_congr rfl fun z hz ↦ congrArg _ (hsplit z hz)] at hrep
  simp_rw [mul_add, Finset.sum_add_distrib] at hrep
  rw [hrep, add_comm]
  congr 1
  calc ∑ z ∈ D, (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ x z *
          ((2 * (d : ℝ))⁻¹ * ∑ w ∈ (SimpleGraph.latticeGraph d).neighborFinset z,
            if w ∈ B then h w else 0)
      = ∑ z ∈ D, ∑ w ∈ B,
          (if w ∈ (SimpleGraph.latticeGraph d).neighborFinset z then
            (2 * (d : ℝ))⁻¹ * (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ x z * h w
          else 0) := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hsub_inter : ∑ w ∈ (SimpleGraph.latticeGraph d).neighborFinset z,
              (if w ∈ B then h w else 0) =
            ∑ w ∈ B, (if w ∈ (SimpleGraph.latticeGraph d).neighborFinset z then h w else 0) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext w; simp [and_comm]
        rw [hsub_inter, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ w ∈ B, (2 * (d : ℝ))⁻¹ *
          (∑ z ∈ D, if z ∈ (SimpleGraph.latticeGraph d).neighborFinset w then
            (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ z x else 0) * h w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hiff : w ∈ (SimpleGraph.latticeGraph d).neighborFinset z ↔
            z ∈ (SimpleGraph.latticeGraph d).neighborFinset w := by
          simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        simp only [hiff, latticeWalk_killedGreen_symm d _ x z]
        split_ifs <;> ring
    _ = ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
          {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
            stoppedValue (fun k y ↦ y k)
              (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} * h w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [exit_prob_eq_sum_killedGreen D hx (Finset.mem_sdiff.mp hw).2]
        congr 2
        rw [← Finset.sum_filter]
        refine (Finset.sum_subset (fun z hz ↦ (Finset.mem_filter.mp hz).2) fun z hz hnot ↦ ?_).trans
          (Finset.sum_congr rfl fun _ _ ↦ rfl)
        have hz_notD : z ∉ D := fun hzD ↦ hnot (Finset.mem_filter.mpr ⟨hzD, hz⟩)
        exact (latticeWalk d).killedGreen_of_mem_left
          ((D : Set (Fin d → ℤ))ᶜ).to_countable.measurableSet (by simp [hz_notD]) x

private lemma sum_exit_prob_eq_one {d : ℕ} [NeZero d] (D : Finset (Fin d → ℤ))
    {x : Fin d → ℤ} (hx : x ∈ D) :
    let B := (D.biUnion fun u ↦ (SimpleGraph.latticeGraph d).neighborFinset u) \ D
    ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
      {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
        stoppedValue (fun k y ↦ y k)
          (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} = 1 := by
  intro B
  have h := eq_sum_exit_prob_add_killedGreen_of_finite D (fun _ ↦ (1 : ℝ)) hx
  dsimp only at h
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hzero : ∑ z ∈ D, (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ x z *
      (1 - (2 * (d : ℝ))⁻¹ * ∑ _y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, (1 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_real,
        inv_mul_cancel₀ hd_pos.ne', sub_self, mul_zero]
  rw [hzero, add_zero] at h
  simpa using h.symm

/-- **Exact exit-potential formula in dimension `2`**: for a finite set `D : Finset (Fin 2 → ℤ)`,
with outer vertex boundary `B = (D.biUnion fun u ↦ (latticeGraph 2).neighborFinset u) \ D`,
any `x ∈ D`, and any `z : Fin d → ℤ`,
`G_{Dᶜ}(x, z) = (∑ w ∈ B, ℙ_x(τ_{Dᶜ} < ∞, X_{τ_{Dᶜ}} = w) * a(w - z)) - a(x - z)`. -/
theorem latticeWalk_two_killedGreen_compl_eq_sum_potentialKernel (D : Finset (Fin 2 → ℤ))
    {x z : Fin 2 → ℤ} (hx : x ∈ D) (hz : z ∈ D) :
    let B := (D.biUnion fun u ↦ (SimpleGraph.latticeGraph 2).neighborFinset u) \ D
    (latticeWalk 2).killedGreen (D : Set (Fin 2 → ℤ))ᶜ x z =
      (∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk 2)).real
          {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0 ω ≠ ⊤ ∧
            stoppedValue (fun k y ↦ y k)
              (hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0) ω = w} *
          latticePotentialKernel (w - z)) -
        latticePotentialKernel (x - z) := by
  intro B
  have hrep := eq_sum_exit_prob_add_killedGreen_of_finite D
    (fun v ↦ latticePotentialKernel (v - z)) hx
  have hlap (v : Fin 2 → ℤ) :
      latticePotentialKernel (v - z) - (2 * (2 : ℝ))⁻¹ *
          ∑ y ∈ (SimpleGraph.latticeGraph 2).neighborFinset v, latticePotentialKernel (y - z) =
        -(if v = z then 1 else 0) := by
    have hshift : ∑ y ∈ (SimpleGraph.latticeGraph 2).neighborFinset v,
        latticePotentialKernel (y - z) =
      ∑ y ∈ (SimpleGraph.latticeGraph 2).neighborFinset (v - z), latticePotentialKernel y := by
      simp_rw [sub_eq_add_neg]
      exact sum_neighborFinset_add_right v (-z) latticePotentialKernel
    have hp := sum_neighborFinset_latticePotentialKernel_sub (v - z)
    have hiff : (if v - z = 0 then (1 : ℝ) else 0) = if v = z then 1 else 0 := by
      simp [sub_eq_zero]
    rw [hiff] at hp
    rw [hshift, show (2 * (2 : ℝ))⁻¹ = (1 / 4 : ℝ) by norm_num]
    linarith
  have hsum : ∑ v ∈ D, (latticeWalk 2).killedGreen (D : Set (Fin 2 → ℤ))ᶜ x v *
        (latticePotentialKernel (v - z) - (2 * (2 : ℝ))⁻¹ *
          ∑ y ∈ (SimpleGraph.latticeGraph 2).neighborFinset v, latticePotentialKernel (y - z)) =
      -(latticeWalk 2).killedGreen (D : Set (Fin 2 → ℤ))ᶜ x z := by
    simp_rw [hlap, mul_neg, Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hz, ite_true]
  dsimp only at hrep
  rw [Nat.cast_ofNat, hsum] at hrep
  linarith

/-- Identification of `(latticeWalk d).killedGreen ∅ x z` with `latticeGreen d (x - z)` for
`3 ≤ d`. -/
theorem latticeWalk_killedGreen_empty_eq_latticeGreen_sub {d : ℕ} (hd : 3 ≤ d) (x z : Fin d → ℤ) :
    let _ : NeZero d := ⟨by omega⟩
    (latticeWalk d).killedGreen ∅ x z = latticeGreen d (x - z) := by
  intro _
  have htr := latticeWalk_killedGreen_image_add d ∅ (x - z) 0 z
  rw [Set.image_empty, sub_add_cancel, zero_add] at htr
  rw [htr, latticeWalk_killedGreen_empty_eq_greenFun,
    SimpleGraph.greenFun_srwMatrix_latticeGraph_eq_tsum hd, latticeGreen_def]

/-- **Exact exit-Green formula in dimensions `3 ≤ d`**: for a finite set `D : Finset (Fin d → ℤ)`,
with outer vertex boundary `B = (D.biUnion fun u ↦ (latticeGraph d).neighborFinset u) \ D`,
any `x ∈ D`, and any `z : Fin d → ℤ`,
`G_{Dᶜ}(x, z) = G(x - z) - ∑ w ∈ B, ℙ_x(τ_{Dᶜ} < ∞, X_{τ_{Dᶜ}} = w) * G(w - z)`. -/
theorem latticeWalk_killedGreen_compl_eq_sub_sum_green {d : ℕ} (hd : 3 ≤ d)
    (D : Finset (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ D) (z : Fin d → ℤ) :
    let _ : NeZero d := ⟨by omega⟩
    let B := (D.biUnion fun u ↦ (SimpleGraph.latticeGraph d).neighborFinset u) \ D
    (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ x z =
      latticeGreen d (x - z) -
        ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
          {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
            stoppedValue (fun k y ↦ y k)
              (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} *
          latticeGreen d (w - z) := by
  intro _ B
  have hexp := (latticeWalk d).killedGreen_eq_add_tsum_of_subset
    (Set.empty_subset (D : Set (Fin d → ℤ))ᶜ)
    (latticeWalk_killedGreenENNReal_ne_top_of_three_le hd ∅ x z)
  rw [Set.sdiff_empty, latticeWalk_killedGreen_empty_eq_latticeGreen_sub hd x z] at hexp
  have htsum : (∑' w : Fin d → ℤ, ((D : Set (Fin d → ℤ))ᶜ).indicator (fun w ↦
      (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
        {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k y ↦ y k)
            (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} *
        (latticeWalk d).killedGreen ∅ w z) w) =
      ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
        {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k y ↦ y k)
            (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} *
        latticeGreen d (w - z) := by
    rw [tsum_eq_sum (s := B)]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Set.indicator_of_mem (by simp [(Finset.mem_sdiff.mp hw).2]),
        latticeWalk_killedGreen_empty_eq_latticeGreen_sub hd w z]
    · intro w hwB
      by_cases hwD : w ∈ D
      · exact Set.indicator_of_notMem (by simp [hwD]) _
      · rw [Set.indicator_of_mem (by simp [hwD]),
          exit_prob_eq_zero_of_notMem_outerBdry D hx hwD hwB, zero_mul]
  rw [htsum] at hexp
  linarith

end DiscreteHarmonic

/-! ### Section 2: Two-Sided Euclidean Ball Green Bounds and Discrete Harnack Inequality -/

section BallGreenAndHarnack

/-- Leading two-sided Uchiyama sandwich for `latticeGreen d` in dimensions `3 ≤ d`: there exists
`R_u ≥ 2` such that `(1/2) C₁ |x|^{-(d-2)} ≤ G(x) ≤ (3/2) C₁ |x|^{-(d-2)}` for all `|x| ≥ R_u`. -/
theorem exists_latticeGreen_leading_sandwich {d : ℕ} (hd : 3 ≤ d) :
    ∃ R_u : ℝ, 2 ≤ R_u ∧ ∀ x : Fin d → ℤ, R_u ≤ latticeNorm x →
      (1 / 2 : ℝ) * latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) ≤ latticeGreen d x ∧
      latticeGreen d x ≤ (3 / 2 : ℝ) * latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) := by
  obtain ⟨C, hC, R₁, _, huch⟩ := latticeGreen_asymptotic_uchiyama hd
  have hc1 : 0 < latticeGreenLeadingConst d := latticeGreenLeadingConst_pos hd
  have hc2 : 0 < latticeGreenSecondConst d := latticeGreenSecondConst_pos hd
  set M : ℝ := 2 * latticeGreenSecondConst d + C
  set R_u : ℝ := max (max R₁ 2) (Real.sqrt (2 * M / latticeGreenLeadingConst d) + 1)
  refine ⟨R_u, (le_max_right R₁ 2).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hxR₁ : R₁ ≤ latticeNorm x := ((le_max_left R₁ 2).trans (le_max_left _ _)).trans hx
  have hx2 : 2 ≤ latticeNorm x := ((le_max_right R₁ 2).trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < latticeNorm x := by linarith
  have hx_sq_ge : 2 * M / latticeGreenLeadingConst d ≤ (latticeNorm x) ^ 2 := by
    have hge : Real.sqrt (2 * M / latticeGreenLeadingConst d) ≤ latticeNorm x := by
      linarith [(le_max_right _ _).trans hx]
    calc 2 * M / latticeGreenLeadingConst d
        = (Real.sqrt (2 * M / latticeGreenLeadingConst d)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ (latticeNorm x) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
  have hM_le : M / (latticeNorm x) ^ 2 ≤ (1 / 2 : ℝ) * latticeGreenLeadingConst d := by
    rw [div_le_iff₀ (pow_pos hx_pos 2)]
    have hmul := (div_le_iff₀ hc1).mp hx_sq_ge
    linarith
  have h4le : ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4 ≤ 1 := by
    calc ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4
        ≤ ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hsq : ((x j : ℝ) / latticeNorm x) ^ 2 ≤ 1 := by
            rw [div_pow, latticeNorm_sq,
              div_le_one (pow_pos hx_pos 2 |>.trans_eq (latticeNorm_sq x)), latticeNormSq_def]
            exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ j)
          nlinarith [sq_nonneg ((x j : ℝ) / latticeNorm x)]
      _ = 1 := by
          simp only [div_pow, ← Finset.sum_div, ← latticeNormSq_def, latticeNorm_sq]
          exact div_self (by rw [← latticeNorm_sq]; positivity)
  have haniso_abs :
      |(∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)| ≤ 2 := by
    have hnn : 0 ≤ ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have h3 : 0 ≤ 3 / ((d : ℝ) + 2) := by positivity
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h3le : 3 / ((d : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow_d : (latticeNorm x) ^ d = (latticeNorm x) ^ (d - 2) * (latticeNorm x) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
  have hpow_d2 : (latticeNorm x) ^ (d + 2) =
      (latticeNorm x) ^ (d - 2) * (latticeNorm x) ^ 4 := by
    rw [← pow_add]; congr 1; omega
  have hrem : |latticeGreen d x - latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2)| ≤
      M / (latticeNorm x) ^ 2 / (latticeNorm x) ^ (d - 2) := by
    have hu := huch x hxR₁
    set aniso := latticeGreenSecondConst d *
      ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) / (latticeNorm x) ^ d
    have han : |aniso| ≤ 2 * latticeGreenSecondConst d / (latticeNorm x) ^ 2 /
        (latticeNorm x) ^ (d - 2) := by
      dsimp only [aniso]
      rw [abs_div, abs_mul, abs_of_pos hc2, abs_of_pos (pow_pos hx_pos d), hpow_d, div_div,
        mul_comm ((latticeNorm x) ^ 2)]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left haniso_abs hc2.le).trans_eq (mul_comm _ _)) (by positivity)
    have hC_le : C / (latticeNorm x) ^ (d + 2) ≤
        C / (latticeNorm x) ^ 2 / (latticeNorm x) ^ (d - 2) := by
      rw [hpow_d2, div_div, mul_comm ((latticeNorm x) ^ 2)]
      refine div_le_div_of_nonneg_left hC.le (by positivity) ?_
      have hsq : (latticeNorm x) ^ 2 ≤ (latticeNorm x) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have htri : |latticeGreen d x - latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2)| ≤
        |latticeGreen d x - (latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) + aniso)| +
        |aniso| := by
      rw [show latticeGreen d x - latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) =
        (latticeGreen d x - (latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) + aniso)) +
          aniso by ring]
      exact abs_add_le _ _
    dsimp only [M]
    linarith [htri, hu, han, hC_le,
      show (2 * latticeGreenSecondConst d + C) / (latticeNorm x) ^ 2 / (latticeNorm x) ^ (d - 2) =
        2 * latticeGreenSecondConst d / (latticeNorm x) ^ 2 / (latticeNorm x) ^ (d - 2) +
          C / (latticeNorm x) ^ 2 / (latticeNorm x) ^ (d - 2) by ring]
  have herr : |latticeGreen d x - latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2)| ≤
      (1 / 2 : ℝ) * latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) :=
    hrem.trans (div_le_div_of_nonneg_right hM_le (by positivity))
  have habs := abs_le.mp herr
  constructor <;> linarith [
    show (1 / 2 : ℝ) * latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) =
      latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) -
        (1 / 2 : ℝ) * latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) by ring,
    show (3 / 2 : ℝ) * latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) =
      latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) +
        (1 / 2 : ℝ) * latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) by ring]

private lemma finite_ball_translate (d : ℕ) (x₀ : Fin d → ℤ) (r : ℝ) :
    {y : Fin d → ℤ | latticeNorm (y - x₀) ≤ r}.Finite := by
  have heq : {y : Fin d → ℤ | latticeNorm (y - x₀) ≤ r} =
      (· + x₀) '' {z : Fin d → ℤ | latticeNorm z ≤ r} := by
    ext y; simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun h ↦ ⟨y - x₀, h, sub_add_cancel y x₀⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
  rw [heq]
  exact (finite_setOf_latticeNorm_le d r).image _

private lemma zpow_two_sub_eq_inv_pow {d : ℕ} (hd : 3 ≤ d) (R : ℝ) :
    R ^ (2 - (d : ℤ)) = (R ^ (d - 2))⁻¹ := by
  have heq : (2 - (d : ℤ)) = -((d - 2 : ℕ) : ℤ) := by omega
  rw [heq, zpow_neg, zpow_natCast]

/-- **Two-sided Euclidean ball Green bounds in dimensions `3 ≤ d`**: for `x ∈ B(x₀, R)` and
`z` in the annulus `2 R - 1 ≤ |z - x₀| ≤ 2 R`, the Green function killed outside `B(x₀, 26 R)`
is comparable to `R ^ (2 - d)`. -/
theorem exists_lattice_killedGreen_ball_bounds_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    let _ : NeZero d := ⟨by omega⟩
    ∃ R₀ > 0, ∃ c_lo > 0, ∃ c_hi > 0,
      ∀ R ≥ R₀, ∀ x₀ x z : Fin d → ℤ,
        latticeNorm (x - x₀) ≤ R →
        2 * R - 1 ≤ latticeNorm (z - x₀) →
        latticeNorm (z - x₀) ≤ 2 * R →
        c_lo * R ^ (2 - (d : ℤ)) ≤
          (latticeWalk d).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x z ∧
        (latticeWalk d).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x z ≤
          c_hi * R ^ (2 - (d : ℤ)) := by
  intro _
  obtain ⟨R_u, hRu2, huch⟩ := exists_latticeGreen_leading_sandwich hd
  have hc1 : 0 < latticeGreenLeadingConst d := latticeGreenLeadingConst_pos hd
  let c_lo : ℝ := latticeGreenLeadingConst d / (4 * (3 : ℝ) ^ (d - 2))
  let c_hi : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ (d - 2) * latticeGreenLeadingConst d
  refine ⟨max (2 * R_u) 4, by positivity, c_lo, by positivity, c_hi, by positivity,
    fun R hR x₀ x z hx hz_lo hz_hi ↦ ?_⟩
  have h2Ru_le : 2 * R_u ≤ R := (le_max_left _ _).trans hR
  have hR4 : 4 ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hfin_D : {y : Fin d → ℤ | latticeNorm (y - x₀) ≤ 26 * R}.Finite :=
    finite_ball_translate d x₀ (26 * R)
  set D : Finset (Fin d → ℤ) := hfin_D.toFinset
  have hD_coe : (D : Set (Fin d → ℤ)) = {y | latticeNorm (y - x₀) ≤ 26 * R} :=
    hfin_D.coe_toFinset
  have hxD : x ∈ D := hfin_D.mem_toFinset.mpr (show latticeNorm (x - x₀) ≤ 26 * R by linarith)
  have hxz_lo : R / 2 ≤ latticeNorm (x - z) := by
    have htri : latticeNorm (z - x₀) ≤ latticeNorm (x - z) + latticeNorm (x - x₀) := by
      have := latticeNorm_add_le (z - x) (x - x₀)
      rw [sub_add_sub_cancel, show z - x = -(x - z) by abel, latticeNorm_neg] at this; exact this
    linarith
  have hxz_hi : latticeNorm (x - z) ≤ 3 * R := by
    have := latticeNorm_sub_le (x - x₀) (z - x₀)
    rw [show (x - x₀) - (z - x₀) = x - z by abel] at this; linarith
  have hGxz := huch (x - z) (by linarith)
  rw [← hD_coe, zpow_two_sub_eq_inv_pow hd R]
  constructor
  · rw [latticeWalk_killedGreen_compl_eq_sub_sum_green hd D hxD z]
    set B := (D.biUnion fun u ↦ (SimpleGraph.latticeGraph d).neighborFinset u) \ D
    have hGxz_lo : (1 / 2 : ℝ) * latticeGreenLeadingConst d / (3 * R) ^ (d - 2) ≤
        latticeGreen d (x - z) :=
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
        (pow_le_pow_left₀ (by linarith) hxz_hi _)).trans hGxz.1
    have hGw_hi (w : Fin d → ℤ) (hw : w ∈ B) :
        latticeGreen d (w - z) ≤
          (1 / 4 : ℝ) * latticeGreenLeadingConst d / (3 * R) ^ (d - 2) := by
      have hw_notD : w ∉ D := (Finset.mem_sdiff.mp hw).2
      have hw_gt : 26 * R < latticeNorm (w - x₀) := by
        by_contra hle; exact hw_notD (hfin_D.mem_toFinset.mpr (not_lt.mp hle))
      have hwz_ge : 24 * R ≤ latticeNorm (w - z) := by
        have htri := latticeNorm_add_le (w - z) (z - x₀)
        rw [sub_add_sub_cancel] at htri; linarith
      have hGw := (huch (w - z) (by linarith)).2
      have h8ge : (8 : ℝ) ≤ (8 : ℝ) ^ (d - 2) := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by omega : 1 ≤ d - 2)
      have hpow24 : (24 * R) ^ (d - 2) = (8 : ℝ) ^ (d - 2) * (3 * R) ^ (d - 2) := by
        rw [← mul_pow]; congr 1; ring
      calc latticeGreen d (w - z)
          ≤ (3 / 2 : ℝ) * latticeGreenLeadingConst d / (24 * R) ^ (d - 2) :=
            hGw.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
              (pow_le_pow_left₀ (by linarith) hwz_ge _))
        _ = ((3 / 2 : ℝ) / (8 : ℝ) ^ (d - 2)) *
              (latticeGreenLeadingConst d / (3 * R) ^ (d - 2)) := by rw [hpow24]; ring
        _ ≤ (1 / 4 : ℝ) * (latticeGreenLeadingConst d / (3 * R) ^ (d - 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (8 : ℝ) ^ (d - 2))]; linarith
        _ = (1 / 4 : ℝ) * latticeGreenLeadingConst d / (3 * R) ^ (d - 2) := by ring
    have hsum_le : ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
          {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
            stoppedValue (fun k y ↦ y k)
              (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} *
          latticeGreen d (w - z) ≤
        (1 / 4 : ℝ) * latticeGreenLeadingConst d / (3 * R) ^ (d - 2) := by
      calc _ ≤ ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
              {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
                stoppedValue (fun k y ↦ y k)
                  (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = w} *
              ((1 / 4 : ℝ) * latticeGreenLeadingConst d / (3 * R) ^ (d - 2)) :=
            Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hGw_hi w hw) measureReal_nonneg
        _ = (1 / 4 : ℝ) * latticeGreenLeadingConst d / (3 * R) ^ (d - 2) := by
            rw [← Finset.sum_mul, sum_exit_prob_eq_one D hxD, one_mul]
    have hcalc : c_lo * (R ^ (d - 2))⁻¹ =
        (1 / 2 : ℝ) * latticeGreenLeadingConst d / (3 * R) ^ (d - 2) -
        (1 / 4 : ℝ) * latticeGreenLeadingConst d / (3 * R) ^ (d - 2) := by
      dsimp only [c_lo]; rw [mul_pow]; field_simp; ring
    linarith
  · calc (latticeWalk d).killedGreen (D : Set (Fin d → ℤ))ᶜ x z
        ≤ (latticeWalk d).killedGreen ∅ x z :=
          (latticeWalk d).killedGreen_anti (Set.empty_subset _)
            (latticeWalk_killedGreenENNReal_ne_top_of_three_le hd ∅ x z)
      _ = latticeGreen d (x - z) := latticeWalk_killedGreen_empty_eq_latticeGreen_sub hd x z
      _ ≤ (3 / 2 : ℝ) * latticeGreenLeadingConst d / (R / 2) ^ (d - 2) :=
          hGxz.2.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
            (pow_le_pow_left₀ (by linarith) hxz_lo _))
      _ = c_hi * (R ^ (d - 2))⁻¹ := by
          dsimp only [c_hi]; rw [div_pow]; field_simp

/-- **Centered lower bound on the ball killed Green function in dimensions `3 ≤ d`**: for `R ≥ R₀`
and `R / 4 ≤ |w - v| ≤ R`, `c * R ^ (2 - d) ≤ G_{B(v, 26 R)ᶜ}(w, v)`. -/
theorem exists_lattice_killedGreen_ball_lower {d : ℕ} (hd : 3 ≤ d) :
    let _ : NeZero d := ⟨by omega⟩
    ∃ R₀ > 0, ∃ c > 0,
      ∀ R ≥ R₀, ∀ v w : Fin d → ℤ,
        R / 4 ≤ latticeNorm (w - v) →
        latticeNorm (w - v) ≤ R →
        c * R ^ (2 - (d : ℤ)) ≤
          (latticeWalk d).killedGreen {y | latticeNorm (y - v) ≤ 26 * R}ᶜ w v := by
  intro _
  obtain ⟨R_u, hRu2, huch⟩ := exists_latticeGreen_leading_sandwich hd
  have hc1 : 0 < latticeGreenLeadingConst d := latticeGreenLeadingConst_pos hd
  refine ⟨max (4 * R_u) 4, by positivity, latticeGreenLeadingConst d / 4, by positivity,
    fun R hR v w hw_lo hw_hi ↦ ?_⟩
  have h4Ru : 4 * R_u ≤ R := (le_max_left _ _).trans hR
  have hR4 : 4 ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hfin_D : {y : Fin d → ℤ | latticeNorm (y - v) ≤ 26 * R}.Finite :=
    finite_ball_translate d v (26 * R)
  set D : Finset (Fin d → ℤ) := hfin_D.toFinset
  have hD_coe : (D : Set (Fin d → ℤ)) = {y | latticeNorm (y - v) ≤ 26 * R} := hfin_D.coe_toFinset
  have hwD : w ∈ D := hfin_D.mem_toFinset.mpr (show latticeNorm (w - v) ≤ 26 * R by linarith)
  rw [← hD_coe, zpow_two_sub_eq_inv_pow hd R,
    latticeWalk_killedGreen_compl_eq_sub_sum_green hd D hwD v]
  set B := (D.biUnion fun u ↦ (SimpleGraph.latticeGraph d).neighborFinset u) \ D
  have hGwv_lo : (1 / 2 : ℝ) * latticeGreenLeadingConst d / R ^ (d - 2) ≤
      latticeGreen d (w - v) :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
      (pow_le_pow_left₀ (by linarith) hw_hi _)).trans (huch (w - v) (by linarith)).1
  have hGu_hi (u : Fin d → ℤ) (hu : u ∈ B) :
      latticeGreen d (u - v) ≤ (1 / 4 : ℝ) * latticeGreenLeadingConst d / R ^ (d - 2) := by
    have hu_notD : u ∉ D := (Finset.mem_sdiff.mp hu).2
    have hu_gt : 26 * R < latticeNorm (u - v) := by
      by_contra hle; exact hu_notD (hfin_D.mem_toFinset.mpr (not_lt.mp hle))
    have h26ge : (26 : ℝ) ≤ (26 : ℝ) ^ (d - 2) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 26) (by omega : 1 ≤ d - 2)
    calc latticeGreen d (u - v)
        ≤ (3 / 2 : ℝ) * latticeGreenLeadingConst d / (26 * R) ^ (d - 2) :=
          (huch (u - v) (by linarith)).2.trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
              (pow_le_pow_left₀ (by linarith) hu_gt.le _))
      _ = ((3 / 2 : ℝ) / (26 : ℝ) ^ (d - 2)) * (latticeGreenLeadingConst d / R ^ (d - 2)) := by
          rw [mul_pow]; ring
      _ ≤ (1 / 4 : ℝ) * (latticeGreenLeadingConst d / R ^ (d - 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (26 : ℝ) ^ (d - 2))]; linarith
      _ = (1 / 4 : ℝ) * latticeGreenLeadingConst d / R ^ (d - 2) := by ring
  have hsum_le : ∑ u ∈ B, (markovChainLaw (Measure.dirac w) (latticeWalk d)).real
        {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k y ↦ y k)
            (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = u} *
        latticeGreen d (u - v) ≤
      (1 / 4 : ℝ) * latticeGreenLeadingConst d / R ^ (d - 2) := by
    calc _ ≤ ∑ u ∈ B, (markovChainLaw (Measure.dirac w) (latticeWalk d)).real
            {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0 ω ≠ ⊤ ∧
              stoppedValue (fun k y ↦ y k)
                (hittingAfter (fun k y ↦ y k) (D : Set (Fin d → ℤ))ᶜ 0) ω = u} *
            ((1 / 4 : ℝ) * latticeGreenLeadingConst d / R ^ (d - 2)) :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hGu_hi u hu) measureReal_nonneg
      _ = (1 / 4 : ℝ) * latticeGreenLeadingConst d / R ^ (d - 2) := by
          rw [← Finset.sum_mul, sum_exit_prob_eq_one D hwD, one_mul]
  have hcalc : latticeGreenLeadingConst d / 4 * (R ^ (d - 2))⁻¹ =
      (1 / 2 : ℝ) * latticeGreenLeadingConst d / R ^ (d - 2) -
      (1 / 4 : ℝ) * latticeGreenLeadingConst d / R ^ (d - 2) := by ring
  linarith

/-- **Two-sided Euclidean ball Green bounds in dimension `2`**: for `R ≥ R₀`, `x ∈ B(x₀, R)`, and
`2 R - 1 ≤ |z - x₀| ≤ 2 R`,
`(2 / π) log 2 ≤ G_{B(x₀, 26 R)ᶜ}(x, z) ≤ (2 / π) log 30`. -/
theorem exists_lattice_killedGreen_ball_bounds_two :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ x₀ x z : Fin 2 → ℤ,
      latticeNorm (x - x₀) ≤ R →
      2 * R - 1 ≤ latticeNorm (z - x₀) →
      latticeNorm (z - x₀) ≤ 2 * R →
      (2 / Real.pi) * Real.log 2 ≤
        (latticeWalk 2).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x z ∧
      (latticeWalk 2).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x z ≤
        (2 / Real.pi) * Real.log 30 := by
  obtain ⟨C, hC, hasymp⟩ := exists_latticePotentialKernel_asymptotic
  have hlog3029 : 0 < Real.log (30 / 29 : ℝ) := Real.log_pos (by norm_num)
  set ε : ℝ := (2 / Real.pi) * Real.log (30 / 29 : ℝ)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le4 : ε ≤ (2 / Real.pi) * Real.log 4 :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by norm_num)) (by positivity)
  set R₀ : ℝ := max 30 (Real.sqrt (5 * C / ε) + 1)
  refine ⟨R₀, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 30) (le_max_left _ _),
    fun R hR x₀ x z hx hz_lo hz_hi ↦ ?_⟩
  have hR30 : 30 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have h5C : 5 * C / R ^ 2 ≤ ε := by
    have hge : Real.sqrt (5 * C / ε) ≤ R := by linarith [(le_max_right _ _).trans hR]
    have hsq : 5 * C / ε ≤ R ^ 2 := by
      calc 5 * C / ε = (Real.sqrt (5 * C / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    rw [div_le_iff₀ (pow_pos hR_pos 2)]
    linarith [(div_le_iff₀ hε_pos).mp hsq]
  have hfin_D : {y : Fin 2 → ℤ | latticeNorm (y - x₀) ≤ 26 * R}.Finite :=
    finite_ball_translate 2 x₀ (26 * R)
  set D : Finset (Fin 2 → ℤ) := hfin_D.toFinset
  have hD_coe : (D : Set (Fin 2 → ℤ)) = {y | latticeNorm (y - x₀) ≤ 26 * R} := hfin_D.coe_toFinset
  have hxD : x ∈ D := hfin_D.mem_toFinset.mpr (show latticeNorm (x - x₀) ≤ 26 * R by linarith)
  have hzD : z ∈ D := hfin_D.mem_toFinset.mpr (show latticeNorm (z - x₀) ≤ 26 * R by linarith)
  have hxz_lo : R - 1 ≤ latticeNorm (x - z) := by
    have htri := latticeNorm_add_le (z - x) (x - x₀)
    rw [sub_add_sub_cancel, show z - x = -(x - z) by abel, latticeNorm_neg] at htri; linarith
  have hxz_half : R / 2 ≤ latticeNorm (x - z) := by linarith
  have hxz_hi : latticeNorm (x - z) ≤ 3 * R := by
    have := latticeNorm_sub_le (x - x₀) (z - x₀)
    rw [show (x - x₀) - (z - x₀) = x - z by abel] at this; linarith
  have hxz_pos : 0 < latticeNorm (x - z) := by linarith
  have hxz_ne : x - z ≠ 0 := latticeNorm_eq_zero.not.mp hxz_pos.ne'
  rw [← hD_coe, latticeWalk_two_killedGreen_compl_eq_sum_potentialKernel D hxD hzD]
  set B := (D.biUnion fun u ↦ (SimpleGraph.latticeGraph 2).neighborFinset u) \ D
  have hdiff_rep : (∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk 2)).real
        {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k y ↦ y k)
            (hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0) ω = w} *
        latticePotentialKernel (w - z)) - latticePotentialKernel (x - z) =
      ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk 2)).real
        {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k y ↦ y k)
            (hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0) ω = w} *
        (latticePotentialKernel (w - z) - latticePotentialKernel (x - z)) := by
    have hsum1 := sum_exit_prob_eq_one D hxD
    dsimp only at hsum1
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hsum1, one_mul]
  rw [hdiff_rep]
  have hpt (w : Fin 2 → ℤ) (hw : w ∈ B) :
      (2 / Real.pi) * Real.log 2 ≤
        latticePotentialKernel (w - z) - latticePotentialKernel (x - z) ∧
      latticePotentialKernel (w - z) - latticePotentialKernel (x - z) ≤
        (2 / Real.pi) * Real.log 30 := by
    have hw_notD : w ∉ D := (Finset.mem_sdiff.mp hw).2
    have hw_gt : 26 * R < latticeNorm (w - x₀) := by
      by_contra hle; exact hw_notD (hfin_D.mem_toFinset.mpr (not_lt.mp hle))
    obtain ⟨u, huD, huw⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hw).1
    have hu_le : latticeNorm (u - x₀) ≤ 26 * R := hfin_D.mem_toFinset.mp huD
    have hwu_one : latticeNorm (w - u) = 1 :=
      latticeNorm_adj_sub_eq_one ((SimpleGraph.mem_neighborFinset _ _ _).mp huw)
    have hw_le : latticeNorm (w - x₀) ≤ 26 * R + 1 := by
      have := latticeNorm_add_le (w - u) (u - x₀)
      rw [sub_add_sub_cancel] at this; linarith
    have hwz_lo : 24 * R ≤ latticeNorm (w - z) := by
      have := latticeNorm_add_le (w - z) (z - x₀)
      rw [sub_add_sub_cancel] at this; linarith
    have hwz_hi : latticeNorm (w - z) ≤ 28 * R + 1 := by
      have := latticeNorm_sub_le (w - x₀) (z - x₀)
      rw [show (w - x₀) - (z - x₀) = w - z by abel] at this; linarith
    have hwz_pos : 0 < latticeNorm (w - z) := by linarith
    have hwz_ne : w - z ≠ 0 := latticeNorm_eq_zero.not.mp hwz_pos.ne'
    have he_xz := hasymp (x - z) hxz_ne
    have he_wz := hasymp (w - z) hwz_ne
    have hc_xz : C / latticeNormSq (x - z) ≤ 4 * C / R ^ 2 := by
      rw [← latticeNorm_sq]
      calc C / latticeNorm (x - z) ^ 2
          ≤ C / (R / 2) ^ 2 :=
            div_le_div_of_nonneg_left hC.le (by positivity)
              (pow_le_pow_left₀ (by linarith) hxz_half 2)
        _ = 4 * C / R ^ 2 := by ring
    have hc_wz : C / latticeNormSq (w - z) ≤ C / R ^ 2 := by
      rw [← latticeNorm_sq]
      exact div_le_div_of_nonneg_left hC.le (pow_pos hR_pos 2)
        (pow_le_pow_left₀ hR_pos.le (by linarith) 2)
    have hratio_lo : (8 : ℝ) ≤ latticeNorm (w - z) / latticeNorm (x - z) := by
      rw [le_div_iff₀ hxz_pos]; linarith
    have hratio_hi : latticeNorm (w - z) / latticeNorm (x - z) ≤ 29 := by
      rw [div_le_iff₀ hxz_pos]; linarith
    have hlog_lo : Real.log 2 + Real.log 4 ≤
        Real.log (latticeNorm (w - z)) - Real.log (latticeNorm (x - z)) := by
      rw [← Real.log_mul (by norm_num) (by norm_num), show (2 : ℝ) * 4 = 8 by norm_num,
        ← Real.log_div hwz_pos.ne' hxz_pos.ne']
      exact Real.log_le_log (by norm_num) hratio_lo
    have hlog_hi : Real.log (latticeNorm (w - z)) - Real.log (latticeNorm (x - z)) ≤
        Real.log 30 - Real.log (30 / 29 : ℝ) := by
      rw [← Real.log_div hwz_pos.ne' hxz_pos.ne',
        ← Real.log_div (by norm_num : (30 : ℝ) ≠ 0) (by norm_num : (30 / 29 : ℝ) ≠ 0),
        show (30 : ℝ) / (30 / 29 : ℝ) = 29 by norm_num]
      exact Real.log_le_log (div_pos hwz_pos hxz_pos) hratio_hi
    have h2pi_nn : 0 ≤ (2 / Real.pi : ℝ) := by positivity
    have hmlo := mul_le_mul_of_nonneg_left hlog_lo h2pi_nn
    have hmhi := mul_le_mul_of_nonneg_left hlog_hi h2pi_nn
    have h5split : 4 * C / R ^ 2 + C / R ^ 2 = 5 * C / R ^ 2 := by ring
    constructor
    · linarith [(abs_le.mp he_wz).1, (abs_le.mp he_xz).2, hc_xz, hc_wz, h5split, h5C, hε_le4, hmlo]
    · linarith [(abs_le.mp he_wz).2, (abs_le.mp he_xz).1, hc_xz, hc_wz, h5split, h5C, hmhi]
  have hsum1 := sum_exit_prob_eq_one D hxD
  dsimp only at hsum1
  constructor
  · calc (2 / Real.pi) * Real.log 2
        = ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk 2)).real
            {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0 ω ≠ ⊤ ∧
              stoppedValue (fun k y ↦ y k)
                (hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0) ω = w} *
            ((2 / Real.pi) * Real.log 2) := by
          rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun w hw ↦
            mul_le_mul_of_nonneg_left (hpt w hw).1 measureReal_nonneg
  · calc _ ≤ ∑ w ∈ B, (markovChainLaw (Measure.dirac x) (latticeWalk 2)).real
            {ω | hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0 ω ≠ ⊤ ∧
              stoppedValue (fun k y ↦ y k)
                (hittingAfter (fun k y ↦ y k) (D : Set (Fin 2 → ℤ))ᶜ 0) ω = w} *
            ((2 / Real.pi) * Real.log 30) :=
          Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hpt w hw).2 measureReal_nonneg
      _ = (2 / Real.pi) * Real.log 30 := by
          rw [← Finset.sum_mul, hsum1, one_mul]

/-- **Discrete Harnack inequality on Euclidean balls (`2 ≤ d`)**: there exist `R₀ > 0` and
`c_H ∈ (0, 1)` depending only on `d` such that for every `R ≥ R₀`, every center `x₀`, and every
function `u` nonnegative on `B(x₀, 26 R + 1)` and discrete harmonic on `B(x₀, 26 R)`,
`c_H * u x₂ ≤ u x₁` for all `x₁, x₂ ∈ B(x₀, R)`. -/
theorem exists_lattice_harnack_ball {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ R₀ > 0, ∃ c_H ∈ Set.Ioo (0 : ℝ) 1,
      ∀ R ≥ R₀, ∀ x₀ : Fin d → ℤ, ∀ u : (Fin d → ℤ) → ℝ,
        (∀ y, latticeNorm (y - x₀) ≤ 26 * R + 1 → 0 ≤ u y) →
        IsLatticeHarmonicOn d {y | latticeNorm (y - x₀) ≤ 26 * R} u →
        ∀ x₁ x₂ : Fin d → ℤ,
          latticeNorm (x₁ - x₀) ≤ R →
          latticeNorm (x₂ - x₀) ≤ R →
          c_H * u x₂ ≤ u x₁ := by
  have hgreen : ∃ R₀ > 0, ∃ c_H ∈ Set.Ioo (0 : ℝ) 1,
      ∀ R ≥ R₀, ∀ x₀ x₁ x₂ z : Fin d → ℤ,
        latticeNorm (x₁ - x₀) ≤ R → latticeNorm (x₂ - x₀) ≤ R →
        2 * R - 1 ≤ latticeNorm (z - x₀) → latticeNorm (z - x₀) ≤ 2 * R →
        c_H * (latticeWalk d).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x₂ z ≤
          (latticeWalk d).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x₁ z := by
    by_cases hd3 : 3 ≤ d
    · obtain ⟨R₀, hR₀, c_lo, hc_lo, c_hi, hc_hi, hbd⟩ :=
        exists_lattice_killedGreen_ball_bounds_of_three_le hd3
      refine ⟨R₀, hR₀, min (c_lo / c_hi) (1 / 2),
        ⟨lt_min (div_pos hc_lo hc_hi) (by norm_num),
          lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
        fun R hR x₀ x₁ x₂ z hx₁ hx₂ hz_lo hz_hi ↦ ?_⟩
      have h1 := (hbd R hR x₀ x₁ z hx₁ hz_lo hz_hi).1
      have h2 := (hbd R hR x₀ x₂ z hx₂ hz_lo hz_hi).2
      calc min (c_lo / c_hi) (1 / 2) *
              (latticeWalk d).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x₂ z
          ≤ (c_lo / c_hi) * (c_hi * R ^ (2 - (d : ℤ))) :=
            mul_le_mul (min_le_left _ _) h2 (ProbabilityTheory.Kernel.killedGreen_nonneg _ _ _ _)
              (div_pos hc_lo hc_hi).le
        _ = c_lo * R ^ (2 - (d : ℤ)) := by field_simp [hc_hi.ne']
        _ ≤ _ := h1
    · have hd2 : d = 2 := by omega
      subst hd2
      obtain ⟨R₀, hR₀, hbd⟩ := exists_lattice_killedGreen_ball_bounds_two
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
      have hlt : Real.log 2 < Real.log 30 := Real.log_lt_log (by norm_num) (by norm_num)
      refine ⟨R₀, hR₀, Real.log 2 / Real.log 30,
        ⟨div_pos hlog2 hlog30, (div_lt_one hlog30).mpr hlt⟩,
        fun R hR x₀ x₁ x₂ z hx₁ hx₂ hz_lo hz_hi ↦ ?_⟩
      have h1 := (hbd R hR x₀ x₁ z hx₁ hz_lo hz_hi).1
      have h2 := (hbd R hR x₀ x₂ z hx₂ hz_lo hz_hi).2
      calc (Real.log 2 / Real.log 30) *
              (latticeWalk 2).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x₂ z
          ≤ (Real.log 2 / Real.log 30) * ((2 / Real.pi) * Real.log 30) :=
            mul_le_mul_of_nonneg_left h2 (div_pos hlog2 hlog30).le
        _ = (2 / Real.pi) * Real.log 2 := by field_simp [hlog30.ne']
        _ ≤ _ := h1
  obtain ⟨R₀, hR₀, c_H, hc_H, hGcmp⟩ := hgreen
  refine ⟨R₀, hR₀, c_H, hc_H, fun R hR x₀ u hu_nn hu_harm x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  have hR_pos : 0 < R := hR₀.trans_le hR
  have hfin3 : {y : Fin d → ℤ | latticeNorm (y - x₀) ≤ 2 * R}.Finite :=
    finite_ball_translate d x₀ (2 * R)
  have hfin4 : {y : Fin d → ℤ | latticeNorm (y - x₀) ≤ 26 * R}.Finite :=
    finite_ball_translate d x₀ (26 * R)
  set D₃ : Finset (Fin d → ℤ) := hfin3.toFinset
  set D₄ : Finset (Fin d → ℤ) := hfin4.toFinset
  set E : Finset (Fin d → ℤ) := D₄ \ D₃
  have hD₄_coe : (D₄ : Set (Fin d → ℤ)) = {y | latticeNorm (y - x₀) ≤ 26 * R} := hfin4.coe_toFinset
  have hsub34 : D₃ ⊆ D₄ := fun y hy ↦
    hfin4.mem_toFinset.mpr (show latticeNorm (y - x₀) ≤ 26 * R by
      have hy3 : latticeNorm (y - x₀) ≤ 2 * R := hfin3.mem_toFinset.mp hy
      linarith)
  set B_E := (E.biUnion fun y ↦ (SimpleGraph.latticeGraph d).neighborFinset y) \ E
  let g (y : Fin d → ℤ) : ℝ := if y ∈ D₃ then u y else 0
  let v (y : Fin d → ℤ) : ℝ :=
    if y ∈ E then
      ∑ w ∈ B_E, (latticeWalk d).hitBeforeProb {w} ((E : Set (Fin d → ℤ))ᶜ \ {w}) y * g w
    else g y
  have hv_outside : ∀ y, y ∉ D₄ → v y = 0 := fun y hy ↦ by
    have hyE : y ∉ E := fun h ↦ hy (Finset.mem_sdiff.mp h).1
    have hy3 : y ∉ D₃ := fun h ↦ hy (hsub34 h)
    simp [v, g, hyE, hy3]
  have hv_on_D₃ : ∀ y ∈ D₃, v y = u y := fun y hy ↦ by
    have hyE : y ∉ E := fun h ↦ (Finset.mem_sdiff.mp h).2 hy
    simp [v, g, hyE, hy]
  have hv_harm_E : IsLatticeHarmonicOn d (E : Set (Fin d → ℤ)) v := by
    intro y hy
    have hyE : y ∈ E := hy
    have hv_y : v y =
        ∑ w ∈ B_E, (latticeWalk d).hitBeforeProb {w} ((E : Set (Fin d → ℤ))ᶜ \ {w}) y * g w := by
      simp [v, hyE]
    rw [hv_y]
    have hnb_eq (z : Fin d → ℤ) (hz : z ∈ (SimpleGraph.latticeGraph d).neighborFinset y) :
        v z = ∑ w ∈ B_E,
          (latticeWalk d).hitBeforeProb {w} ((E : Set (Fin d → ℤ))ᶜ \ {w}) z * g w := by
      by_cases hzE : z ∈ E
      · simp [v, hzE]
      · have hzB : z ∈ B_E := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hyE, hz⟩, hzE⟩
        have hsum_single : ∑ w ∈ B_E,
            (latticeWalk d).hitBeforeProb {w} ((E : Set (Fin d → ℤ))ᶜ \ {w}) z * g w = g z := by
          rw [Finset.sum_eq_single z]
          · rw [(latticeWalk d).hitBeforeProb_of_mem_left (measurableSet_singleton z)
              (((E : Set (Fin d → ℤ))ᶜ \ {z}).to_countable.measurableSet) rfl
              (fun h ↦ h.2 rfl), one_mul]
          · intro w _ hwz
            rw [(latticeWalk d).hitBeforeProb_of_mem_right
              (((E : Set (Fin d → ℤ))ᶜ \ {w}).to_countable.measurableSet)
              ⟨by simp [hzE], hwz.symm⟩, zero_mul]
          · intro h; exact (h hzB).elim
        simp [v, hzE, hsum_single]
    rw [Finset.sum_congr rfl fun z hz ↦ hnb_eq z hz, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    have hnot : y ∉ ({w} : Set (Fin d → ℤ)) ∪ ((E : Set (Fin d → ℤ))ᶜ \ {w}) := by
      rintro (rfl | h)
      · exact (Finset.mem_sdiff.mp hw).2 hyE
      · exact h.1 hyE
    rw [(latticeWalk d).hitBeforeProb_eq_integral (measurableSet_singleton w)
      (((E : Set (Fin d → ℤ))ᶜ \ {w}).to_countable.measurableSet) hnot,
      integral_latticeWalk_eq_sum_neighborFinset]
  have hv_le_u : ∀ y, latticeNorm (y - x₀) ≤ 26 * R + 1 → v y ≤ u y := by
    let w (y : Fin d → ℤ) : ℝ := if latticeNorm (y - x₀) ≤ 26 * R + 1 then u y - v y else 0
    have hw_nn : ∀ y, 0 ≤ w y := fun y ↦ nonneg_of_superharmonic_finite E (u := w)
      (fun z hzE ↦ by
        have hzD4 : z ∈ D₄ := (Finset.mem_sdiff.mp hzE).1
        have hz_le : latticeNorm (z - x₀) ≤ 26 * R := hfin4.mem_toFinset.mp hzD4
        have hnb_in (t : Fin d → ℤ) (ht : t ∈ (SimpleGraph.latticeGraph d).neighborFinset z) :
            latticeNorm (t - x₀) ≤ 26 * R + 1 := by
          have := latticeNorm_add_le (t - z) (z - x₀)
          rw [sub_add_sub_cancel,
            latticeNorm_adj_sub_eq_one ((SimpleGraph.mem_neighborFinset _ _ _).mp ht)] at this
          linarith
        have hsum_w : ∑ t ∈ (SimpleGraph.latticeGraph d).neighborFinset z, w t =
            ∑ t ∈ (SimpleGraph.latticeGraph d).neighborFinset z, u t -
            ∑ t ∈ (SimpleGraph.latticeGraph d).neighborFinset z, v t := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t ht ↦ by simp [w, hnb_in t ht]
        rw [hsum_w, mul_sub]
        have hu_z := hu_harm z hz_le
        have hv_z := hv_harm_E z hzE
        simp only [w, show latticeNorm (z - x₀) ≤ 26 * R + 1 by linarith, ite_true]
        linarith)
      (fun z hzE ↦ by
        dsimp only [w]
        split_ifs with hle
        · by_cases hz3 : z ∈ D₃
          · rw [hv_on_D₃ z hz3, sub_self]
          · simp only [v, g, hzE, hz3, ite_false, sub_zero]
            exact hu_nn z hle
        · exact le_rfl) y
    intro y hy
    have hwy := hw_nn y
    simp only [w, hy, ite_true] at hwy
    linarith
  let L (z : Fin d → ℤ) : ℝ :=
    v z - (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, v y
  set S : Finset (Fin d → ℤ) := D₃.filter fun z ↦ 2 * R - 1 ≤ latticeNorm (z - x₀)
  have hL_zero : ∀ z ∈ D₄, z ∉ S → L z = 0 := fun z hzD4 hzS ↦ by
    dsimp only [L]
    by_cases hz3 : z ∈ D₃
    · have hz_lt : latticeNorm (z - x₀) < 2 * R - 1 := by
        by_contra hge; exact hzS (Finset.mem_filter.mpr ⟨hz3, not_lt.mp hge⟩)
      have hnb3 (y : Fin d → ℤ) (hy : y ∈ (SimpleGraph.latticeGraph d).neighborFinset z) :
          y ∈ D₃ := by
        refine hfin3.mem_toFinset.mpr ?_
        change latticeNorm (y - x₀) ≤ 2 * R
        have := latticeNorm_add_le (y - z) (z - x₀)
        rw [sub_add_sub_cancel,
          latticeNorm_adj_sub_eq_one ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)] at this
        linarith
      rw [hv_on_D₃ z hz3, Finset.sum_congr rfl fun y hy ↦ hv_on_D₃ y (hnb3 y hy),
        ← hu_harm z (hfin4.mem_toFinset.mp hzD4), sub_self]
    · have hzE : z ∈ E := Finset.mem_sdiff.mpr ⟨hzD4, hz3⟩
      linarith [hv_harm_E z hzE]
  have hL_nn : ∀ z ∈ S, 0 ≤ L z := fun z hzS ↦ by
    have hz3 : z ∈ D₃ := (Finset.mem_filter.mp hzS).1
    have hzD4 : z ∈ D₄ := hsub34 hz3
    have hz_le : latticeNorm (z - x₀) ≤ 26 * R := hfin4.mem_toFinset.mp hzD4
    have hnb_le (y : Fin d → ℤ) (hy : y ∈ (SimpleGraph.latticeGraph d).neighborFinset z) :
        v y ≤ u y := by
      refine hv_le_u y ?_
      have := latticeNorm_add_le (y - z) (z - x₀)
      rw [sub_add_sub_cancel,
        latticeNorm_adj_sub_eq_one ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)] at this
      linarith
    have hsum_le : ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, v y ≤
        ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset z, u y :=
      Finset.sum_le_sum hnb_le
    dsimp only [L]
    rw [hv_on_D₃ z hz3]
    have hd_nn : 0 ≤ (2 * (d : ℝ))⁻¹ := by positivity
    linarith [hu_harm z hz_le, mul_le_mul_of_nonneg_left hsum_le hd_nn]
  have hrep (x : Fin d → ℤ) (hx : latticeNorm (x - x₀) ≤ R) :
      u x = ∑ z ∈ S, (latticeWalk d).killedGreen {y | latticeNorm (y - x₀) ≤ 26 * R}ᶜ x z *
        L z := by
    have hx3 : x ∈ D₃ := hfin3.mem_toFinset.mpr (show latticeNorm (x - x₀) ≤ 2 * R by linarith)
    rw [← hv_on_D₃ x hx3, eq_sum_killedGreen_sub_avg_of_finite D₄ hv_outside x, hD₄_coe]
    symm
    refine Finset.sum_subset (fun z hz ↦ hsub34 (Finset.mem_filter.mp hz).1) fun z hzD4 hzS ↦ ?_
    rw [hL_zero z hzD4 hzS, mul_zero]
  rw [hrep x₁ hx₁, hrep x₂ hx₂, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hzS ↦ ?_
  have hz_lo : 2 * R - 1 ≤ latticeNorm (z - x₀) := (Finset.mem_filter.mp hzS).2
  have hz_hi : latticeNorm (z - x₀) ≤ 2 * R := hfin3.mem_toFinset.mp (Finset.mem_filter.mp hzS).1
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hGcmp R hR x₀ x₁ x₂ z hx₁ hx₂ hz_lo hz_hi) (hL_nn z hzS)

/-- **Harnack chaining lemma**: given a one-step Euclidean-ball Harnack constant `c_H ≥ 0` at
scale `R` and a chain `c : Fin (K + 1) → (Fin d → ℤ)` with
`latticeNorm (c i.succ - c i.castSucc) ≤ R`, if `u` is nonnegative on `B(c i.castSucc, 26 R + 1)`
and discrete harmonic on `B(c i.castSucc, 26 R)` for every `i : Fin K`, then
`c_H ^ K * u (c (Fin.last K)) ≤ u (c 0)`. -/
theorem lattice_harnack_chain {d : ℕ} {R c_H : ℝ} (hc_nn : 0 ≤ c_H)
    {u : (Fin d → ℤ) → ℝ}
    (hharnack : ∀ x₀ : Fin d → ℤ,
      (∀ y, latticeNorm (y - x₀) ≤ 26 * R + 1 → 0 ≤ u y) →
      IsLatticeHarmonicOn d {y | latticeNorm (y - x₀) ≤ 26 * R} u →
      ∀ x₁ x₂ : Fin d → ℤ,
        latticeNorm (x₁ - x₀) ≤ R → latticeNorm (x₂ - x₀) ≤ R → c_H * u x₂ ≤ u x₁)
    {K : ℕ} (c : Fin (K + 1) → (Fin d → ℤ))
    (hstep : ∀ i : Fin K, latticeNorm (c i.succ - c i.castSucc) ≤ R)
    (hnn : ∀ i : Fin K, ∀ y, latticeNorm (y - c i.castSucc) ≤ 26 * R + 1 → 0 ≤ u y)
    (hharm : ∀ i : Fin K,
      IsLatticeHarmonicOn d {y | latticeNorm (y - c i.castSucc) ≤ 26 * R} u) :
    c_H ^ K * u (c (Fin.last K)) ≤ u (c 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hR_nn : 0 ≤ R := (latticeNorm_nonneg _).trans (hstep 0)
    have h0 : c_H * u (c 1) ≤ u (c 0) :=
      hharnack (c 0) (hnn 0) (hharm 0) (c 0) (c 1)
        (by rw [sub_self, latticeNorm_zero]; exact hR_nn) (hstep 0)
    have htail : c_H ^ K * u (c (Fin.last (K + 1))) ≤ u (c 1) := by
      have hsub := ih (fun j ↦ c j.succ)
        (fun i ↦ by
          have hs := hstep i.succ
          rwa [← Fin.succ_castSucc] at hs)
        (fun i ↦ by
          have hn := hnn i.succ
          rwa [← Fin.succ_castSucc] at hn)
        (fun i ↦ by
          have hh := hharm i.succ
          rwa [← Fin.succ_castSucc] at hh)
      have h01 : (0 : Fin (K + 1)).succ = (1 : Fin (K + 1 + 1)) := by
        ext; simp [Nat.mod_eq_of_lt (by omega : 1 < K + 1 + 1)]
      rwa [Fin.succ_last, h01] at hsub
    calc c_H ^ (K + 1) * u (c (Fin.last (K + 1)))
        = c_H * (c_H ^ K * u (c (Fin.last (K + 1)))) := by rw [pow_succ']; ring
      _ ≤ c_H * u (c 1) := mul_le_mul_of_nonneg_left htail hc_nn
      _ ≤ u (c 0) := h0

end BallGreenAndHarnack

end ProbabilityTheory
