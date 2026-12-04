module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Weyl Lattice-Point Counting Asymptotics on $\mathbb{Z}^d$

Develops elementary Weyl lattice-point counting on `EuclideanSpace ℝ (Fin d)` via scaled unit-cube
tilings: for any bounded set $U \subseteq \mathbb{R}^d$ whose topological frontier has Lebesgue
measure $0$, $R^{-d} \#\{k \in \mathbb{Z}^d : k \in R \cdot U\} \to \mathrm{vol}(U)$ as
$R \to \infty$. Specializes to superlevel sets $\{\xi : g(\xi) > t\}$ of continuous
$(-\tau)$-homogeneous symbols ($\tau > 0$).

## Main declarations

- `MeasureTheory.intLatticePoint`: canonical embedding of `Fin d → ℤ` into
  `EuclideanSpace ℝ (Fin d)`, with `_def`, `_apply`, `_zero`, `_injective`, and `_eq_zero_iff`.
- `MeasureTheory.tendsto_rpow_neg_mul_ncard_intLatticePoint_smul`: Weyl lattice-point counting
  asymptotics for bounded sets with null frontier.
- `MeasureTheory.volume_homog_gt_eq`: positive-homogeneity volume scaling
  $\mathrm{vol}\{g > t\} = t^{-d/\tau} \mathrm{vol}\{g > 1\}$.
- `MeasureTheory.isBounded_homog_gt_one`, `MeasureTheory.volume_frontier_homog_gt_one_eq_zero`:
  boundedness and null frontier of superlevel sets of continuous $(-\tau)$-homogeneous functions.
- `MeasureTheory.tendsto_rpow_div_mul_ncard_intLatticePoint_homog_gt`: Weyl counting asymptotics
  $t^{d/\tau} \#\{k \in \mathbb{Z}^d \setminus \{0\} : g(k) > t\} \to \mathrm{vol}\{g > 1\}$ as
  $t \to 0^+$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Pointwise Real

namespace MeasureTheory

/-- Canonical embedding of the integer lattice `Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def intLatticePoint {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (k i : ℝ))

theorem intLatticePoint_def {d : ℕ} (k : Fin d → ℤ) :
    intLatticePoint k = WithLp.toLp 2 (fun i ↦ (k i : ℝ)) := by rw [intLatticePoint]

@[simp, grind =]
theorem intLatticePoint_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    intLatticePoint k i = (k i : ℝ) := by rw [intLatticePoint_def]

@[simp, grind =]
theorem intLatticePoint_zero {d : ℕ} : intLatticePoint (0 : Fin d → ℤ) = 0 := by ext i; simp

theorem intLatticePoint_injective {d : ℕ} : Function.Injective (intLatticePoint (d := d)) := by
  intro k₁ k₂ h; ext i; simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h

@[simp, grind =]
theorem intLatticePoint_eq_zero_iff {d : ℕ} {k : Fin d → ℤ} :
    intLatticePoint k = 0 ↔ k = 0 := by
  rw [← intLatticePoint_zero, intLatticePoint_injective.eq_iff]

/-- Scaled half-open unit cube `R⁻¹ • (k + [0, 1)^d)` around `R⁻¹ • k`. -/
private def latticeCube {d : ℕ} (R : ℝ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, (k i : ℝ) / R ≤ x i ∧ x i < ((k i : ℝ) + 1) / R}

private lemma measurableSet_latticeCube {d : ℕ} (R : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (latticeCube R k) := by
  rw [show latticeCube R k = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) |
      (k i : ℝ) / R ≤ x i ∧ x i < ((k i : ℝ) + 1) / R} by ext x; simp [latticeCube]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma pairwise_disjoint_latticeCube {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Pairwise (Disjoint on latticeCube (d := d) R) := fun k₁ k₂ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
  have h1 : k₁ i < k₂ i + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hR).mp (lt_of_le_of_lt (hx₁ i).1 (hx₂ i).2)
  have h2 : k₂ i < k₁ i + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hR).mp (lt_of_le_of_lt (hx₂ i).1 (hx₁ i).2)
  omega

private lemma exists_mem_latticeCube {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin d)) : ∃ k : Fin d → ℤ, x ∈ latticeCube R k :=
  ⟨fun i ↦ ⌊R * x i⌋, fun i ↦
    ⟨(div_le_iff₀ hR).mpr (by rw [mul_comm]; exact Int.floor_le _),
     (lt_div_iff₀ hR).mpr (by rw [mul_comm]; exact Int.lt_floor_add_one _)⟩⟩

private lemma volume_latticeCube {d : ℕ} {R : ℝ} (hR : 0 < R) (k : Fin d → ℤ) :
    volume (latticeCube R k) = ENNReal.ofReal (R ^ (-(d : ℝ))) := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' latticeCube R k =
      Set.univ.pi (fun i : Fin d ↦ Set.Ico ((k i : ℝ) / R) (((k i : ℝ) + 1) / R)) := by
    ext y; simp [latticeCube]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_latticeCube R k).nullMeasurableSet, hpre, volume_pi_pi]
  simp_rw [Real.volume_Ico, show ∀ i : Fin d, ((k i : ℝ) + 1) / R - (k i : ℝ) / R = R⁻¹ from
    fun i ↦ by field_simp [hR.ne']; ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le), ← Real.rpow_natCast, Real.inv_rpow hR.le,
    ← Real.rpow_neg hR.le]

private lemma dist_le_of_mem_latticeCube {d : ℕ} {R : ℝ} (hR : 0 < R)
    {k : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ latticeCube R k) :
    dist x (R⁻¹ • intLatticePoint k) ≤ √(d : ℝ) / R := by
  rw [EuclideanSpace.dist_eq, show √(d : ℝ) / R = √((d : ℝ) / R ^ 2) by
    rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hR.le]]
  refine Real.sqrt_le_sqrt
    ((Finset.sum_le_sum (g := fun _ : Fin d ↦ (1 / R) ^ 2) fun i _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
  have hnn : 0 ≤ x i - (k i : ℝ) / R := sub_nonneg.mpr (hx i).1
  have hlt : x i - (k i : ℝ) / R < 1 / R := by
    have := sub_lt_sub_right (hx i).2 ((k i : ℝ) / R)
    rwa [show ((k i : ℝ) + 1) / R - (k i : ℝ) / R = 1 / R by ring] at this
  rw [Real.dist_eq, show (R⁻¹ • intLatticePoint k) i = (k i : ℝ) / R by simp [div_eq_inv_mul],
    abs_of_nonneg hnn]
  exact pow_le_pow_left₀ hnn hlt.le 2

private lemma finite_intLatticePoint_mem_of_isBounded {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    {k : Fin d → ℤ | intLatticePoint k ∈ S}.Finite := by
  obtain ⟨r, hr⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let N : ℤ := ⌈max r 0⌉
  refine (Set.Finite.pi fun _ ↦ Set.finite_Icc (-N) N).subset fun k hk i _ ↦ ?_
  have h1 : |(k i : ℝ)| ≤ ‖intLatticePoint k‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intLatticePoint k) i
  have h2 : ‖intLatticePoint k‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hr hk
  have hi : |(k i : ℝ)| ≤ (N : ℝ) := (h1.trans h2).trans ((le_max_left r 0).trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast (abs_le.mp hi).1, by exact_mod_cast (abs_le.mp hi).2⟩

/-- Weyl lattice-point counting asymptotics: for any bounded set $U \subseteq \mathbb{R}^d$ whose
topological frontier has Lebesgue measure $0$,
$R^{-d} \#\{k \in \mathbb{Z}^d : k \in R \cdot U\} \to \mathrm{vol}(U)$ as $R \to \infty$. -/
theorem tendsto_rpow_neg_mul_ncard_intLatticePoint_smul {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_bdd : Bornology.IsBounded U) (hU_frontier : volume (frontier U) = 0) :
    Tendsto (fun R : ℝ ↦
      R ^ (-(d : ℝ)) *
        ((Set.ncard {k : Fin d → ℤ | intLatticePoint k ∈ R • U} : ℕ) : ℝ))
      atTop (nhds (volume U).toReal) := by
  classical
  have hvol_cl : volume U = volume (closure U) := le_antisymm (measure_mono subset_closure)
    ((measure_mono (t := U ∪ frontier U) fun x hx ↦
      if hxU : x ∈ U then Or.inl hxU else Or.inr ⟨hx, fun h ↦ hxU (interior_subset h)⟩).trans
      ((measure_union_le _ _).trans_eq (by rw [hU_frontier, add_zero])))
  have hvol_int : volume (interior U) = volume U := le_antisymm (measure_mono interior_subset)
    ((measure_mono (t := interior U ∪ frontier U) fun x hx ↦
      if hxI : x ∈ interior U then Or.inl hxI else Or.inr ⟨subset_closure hx, hxI⟩).trans
      ((measure_union_le _ _).trans_eq (by rw [hU_frontier, add_zero])))
  have hfinU : volume U ≠ ⊤ := by rw [hvol_cl]; exact hU_bdd.closure.measure_lt_top.ne
  obtain ⟨r₀, hr₀⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let O : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.thickening (1 / ((n : ℝ) + 1)) U
  let I : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {x | Metric.closedBall x (1 / ((n : ℝ) + 1)) ⊆ interior U}
  have hO_fin : ∀ n, volume (O n) ≠ ⊤ := fun n ↦ ((measure_mono (t := Metric.closedBall 0 (r₀ + 1))
    fun x hx ↦ by
      obtain ⟨y, hyU, hxy⟩ := Metric.mem_thickening_iff.mp hx
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact Metric.mem_closedBall.mpr ((dist_triangle x y 0).trans
        (by linarith [Metric.mem_closedBall.mp (hr₀ hyU)]))).trans_lt measure_closedBall_lt_top).ne
  have hO_lim : Tendsto (fun n ↦ (volume (O n)).toReal) atTop (nhds (volume U).toReal) := by
    have hO_anti : Antitone O := fun m n hmn ↦
      Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) U
    have h := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ Metric.isOpen_thickening.nullMeasurableSet) hO_anti ⟨0, hO_fin 0⟩
    rw [show (⋂ n : ℕ, O n) = closure U by
      ext x; simp only [Set.mem_iInter, O, Metric.mem_thickening_iff, Metric.mem_closure_iff]
      refine ⟨fun h ε hε ↦ ?_, fun h n ↦ h _ (by positivity)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; obtain ⟨y, hyU, hxy⟩ := h n
      exact ⟨y, hyU, hxy.trans hn⟩, ← hvol_cl] at h
    exact (ENNReal.continuousAt_toReal hfinU).tendsto.comp h
  have hI_lim : Tendsto (fun n ↦ (volume (I n)).toReal) atTop (nhds (volume U).toReal) := by
    have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume)
      (fun m n hmn x hx ↦ (Metric.closedBall_subset_closedBall
        (one_div_le_one_div_of_le (by positivity) (by gcongr))).trans hx : Monotone I)
    rw [show (⋃ n : ℕ, I n) = interior U by
      ext x; simp only [Set.mem_iUnion, I, Set.mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ ↦ hn (Metric.mem_closedBall_self (by positivity)), fun hx ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      exact ⟨n, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩, hvol_int] at h
    exact (ENNReal.continuousAt_toReal hfinU).tendsto.comp h
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hO_lim) ε hε
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hI_lim) ε hε
  let N := max N₁ N₂
  have hO_cl : (volume (O N)).toReal < (volume U).toReal + ε := by
    have := hN₁ N (le_max_left _ _); rw [Real.dist_eq, abs_lt] at this; linarith
  have hI_cl : (volume U).toReal - ε < (volume (I N)).toReal := by
    have := hN₂ N (le_max_right _ _); rw [Real.dist_eq, abs_lt] at this; linarith
  refine ⟨max 1 ((√(d : ℝ) + 1) * ((N : ℝ) + 1)), fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR)
  have hdiag : √(d : ℝ) / R < 1 / ((N : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hR_pos (by positivity)]
    nlinarith [Real.sqrt_nonneg (d : ℝ), (le_max_right (1 : ℝ) _).trans hR]
  let S_R : Set (Fin d → ℤ) := {k | intLatticePoint k ∈ R • U}
  have hS_fin : S_R.Finite := finite_intLatticePoint_mem_of_isBounded
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R * max r₀ 0, by
      rintro _ ⟨u, huU, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le]
      have hu : ‖u‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hr₀ huU
      exact mul_le_mul_of_nonneg_left (hu.trans (le_max_left _ _)) hR_pos.le⟩)
  have hR_vol : volume (⋃ k ∈ S_R, latticeCube R k) =
      ENNReal.ofReal (R ^ (-(d : ℝ)) * ((S_R.ncard : ℕ) : ℝ)) := by
    rw [show (⋃ k ∈ S_R, latticeCube R k) = ⋃ k ∈ hS_fin.toFinset, latticeCube R k by ext x; simp,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ pairwise_disjoint_latticeCube hR_pos hne)
        (fun k _ ↦ measurableSet_latticeCube R k)]
    simp_rw [volume_latticeCube hR_pos, Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card S_R hS_fin,
      ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _), mul_comm]; simp
  have hsub_u : (⋃ k ∈ S_R, latticeCube R k) ⊆ O N := fun x hx ↦ by
    simp only [Set.mem_iUnion] at hx
    obtain ⟨k, ⟨u, huU, hku⟩, hxk⟩ := hx
    refine Metric.mem_thickening_iff.mpr ⟨R⁻¹ • intLatticePoint k, ?_,
      (dist_le_of_mem_latticeCube hR_pos hxk).trans_lt hdiag⟩
    rwa [show R⁻¹ • intLatticePoint k = u by rw [← hku, inv_smul_smul₀ hR_pos.ne']]
  have hsub_l : I N ⊆ (⋃ k ∈ S_R, latticeCube R k) := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := exists_mem_latticeCube hR_pos x
    refine Set.mem_biUnion ⟨R⁻¹ • intLatticePoint k, interior_subset (hx ?_),
      smul_inv_smul₀ hR_pos.ne' _⟩ hxk
    rw [Metric.mem_closedBall, dist_comm]
    exact (dist_le_of_mem_latticeCube hR_pos hxk).trans hdiag.le
  have hnn : 0 ≤ R ^ (-(d : ℝ)) * ((S_R.ncard : ℕ) : ℝ) := by positivity
  have hu : R ^ (-(d : ℝ)) * ((S_R.ncard : ℕ) : ℝ) ≤ (volume (O N)).toReal := by
    rw [← ENNReal.toReal_ofReal hnn, ← hR_vol]
    exact ENNReal.toReal_mono (hO_fin N) (measure_mono hsub_u)
  have hl : (volume (I N)).toReal ≤ R ^ (-(d : ℝ)) * ((S_R.ncard : ℕ) : ℝ) := by
    rw [← ENNReal.toReal_ofReal hnn, ← hR_vol]
    exact ENNReal.toReal_mono (by rw [hR_vol]; exact ENNReal.ofReal_ne_top) (measure_mono hsub_l)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Positive-homogeneity volume scaling: if $g$ is positively homogeneous of degree $-\tau < 0$
on $\mathbb{R}^d \setminus \{0\}$, then
$\mathrm{vol}\{\xi : g(\xi) > t\} = t^{-d/\tau} \mathrm{vol}\{\xi : g(\xi) > 1\}$
for all $t > 0$. -/
theorem volume_homog_gt_eq {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-τ) * g x)
    {t : ℝ} (ht : 0 < t) :
    volume {ξ : EuclideanSpace ℝ (Fin d) | g ξ > t} =
      ENNReal.ofReal (t ^ (-(d : ℝ) / τ)) *
        volume {ξ : EuclideanSpace ℝ (Fin d) | g ξ > 1} := by
  have h0 : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 := measure_singleton 0
  set R : ℝ := t ^ (-1 / τ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ht _
  have hR_pow : R ^ (-τ) = t := by
    rw [← Real.rpow_mul ht.le, show (-1 / τ) * (-τ) = 1 by field_simp [hτ.ne'], Real.rpow_one]
  have hset : {ξ : EuclideanSpace ℝ (Fin d) | g ξ > t} \ {0} =
      R • ({ξ : EuclideanSpace ℝ (Fin d) | g ξ > 1} \ {0}) := by
    ext ξ; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_smul_set]
    constructor
    · rintro ⟨hξt, hξ0⟩
      refine ⟨R⁻¹ • ξ, ⟨?_, smul_ne_zero (inv_ne_zero hR_pos.ne') hξ0⟩, smul_inv_smul₀ hR_pos.ne' ξ⟩
      have h1 : g ξ = t * g (R⁻¹ • ξ) := by
        conv_lhs => rw [← smul_inv_smul₀ hR_pos.ne' ξ]
        rw [hg_hom R hR_pos _ (smul_ne_zero (inv_ne_zero hR_pos.ne') hξ0), hR_pow]
      rw [gt_iff_lt] at hξt ⊢; nlinarith
    · rintro ⟨y, ⟨hy1, hy0⟩, rfl⟩
      refine ⟨?_, smul_ne_zero hR_pos.ne' hy0⟩
      rw [hg_hom R hR_pos y hy0, hR_pow, gt_iff_lt]; rw [gt_iff_lt] at hy1; nlinarith
  rw [← measure_sdiff_null h0, hset, Measure.addHaar_smul_of_nonneg volume hR_pos.le,
    measure_sdiff_null h0, finrank_euclideanSpace_fin]
  congr 2; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring

/-- The punctured superlevel set $\{\xi \neq 0 : g(\xi) > 1\}$ of a continuous $(-\tau)$-homogeneous
function ($\tau > 0$) is bounded. -/
theorem isBounded_homog_gt_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hg_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-τ) * g x) :
    Bornology.IsBounded {ξ : EuclideanSpace ℝ (Fin d) | ξ ≠ 0 ∧ g ξ > 1} := by
  have hcomp : IsCompact (g '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).image_of_continuousOn
      (hg_cont.mono fun ω hω h0 ↦ by simp [Set.mem_singleton_iff.mp h0] at hω)
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall 0
  let M' : ℝ := max M 1
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M' ^ (1 / τ), fun ξ ⟨hξ0, hξ1⟩ ↦ ?_⟩
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  let ω : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
  have hω_mem : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp [ω, norm_smul, inv_mul_cancel₀ hnorm.ne']
  have hgω : g ω ≤ M' :=
    ((le_abs_self _).trans (by simpa [Real.dist_eq] using hM ⟨ω, hω_mem, rfl⟩)).trans
      (le_max_left _ _)
  have hdecomp : g ξ = ‖ξ‖ ^ (-τ) * g ω := by
    conv_lhs => rw [← smul_inv_smul₀ hnorm.ne' ξ]
    exact hg_hom ‖ξ‖ hnorm ω (smul_ne_zero (inv_ne_zero hnorm.ne') hξ0)
  have hpow : ‖ξ‖ ^ τ ≤ M' := by
    have h1 : 1 < ‖ξ‖ ^ (-τ) * g ω := hdecomp ▸ hξ1
    rw [Real.rpow_neg hnorm.le, ← div_eq_inv_mul, one_lt_div (Real.rpow_pos_of_pos hnorm τ)] at h1
    exact h1.le.trans hgω
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖ξ‖ = (‖ξ‖ ^ τ) ^ (1 / τ) := by
        rw [← Real.rpow_mul hnorm.le, mul_one_div_cancel hτ.ne', Real.rpow_one]
    _ ≤ M' ^ (1 / τ) := Real.rpow_le_rpow (Real.rpow_pos_of_pos hnorm τ).le hpow (by positivity)

/-- The frontier of $\{\xi \neq 0 : g(\xi) > 1\}$ has Lebesgue measure zero for any continuous
$(-\tau)$-homogeneous function ($\tau > 0$). -/
theorem volume_frontier_homog_gt_one_eq_zero {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hg_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-τ) * g x) :
    volume (frontier {ξ : EuclideanSpace ℝ (Fin d) | ξ ≠ 0 ∧ g ξ > 1}) = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ξ ≠ 0 ∧ g ξ > 1}
  let S : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ξ ≠ 0 ∧ g ξ = 1}
  have hU_open : IsOpen U := by
    rw [show U = {(0 : EuclideanSpace ℝ (Fin d))}ᶜ ∩ g ⁻¹' Set.Ioi 1 by ext ξ; simp [U]]
    exact hg_cont.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
  have hfr_sub : frontier U ⊆ {(0 : EuclideanSpace ℝ (Fin d))} ∪ S := fun x hx ↦ by
    rw [frontier, hU_open.interior_eq] at hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · refine Or.inr ⟨hx0, le_antisymm (by by_contra hlt; exact hx.2 ⟨hx0, not_le.mp hlt⟩) ?_⟩
      obtain ⟨u, huU, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx.1
      exact ge_of_tendsto
        ((hg_cont.continuousAt (isOpen_compl_singleton.mem_nhds hx0)).tendsto.comp hu_lim)
        (Eventually.of_forall fun n ↦ (huU n).2.le)
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := (isBounded_homog_gt_one hτ hg_cont hg_hom).subset_closedBall 0
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2 * R, fun x hx ↦ ?_⟩
    have hx' : (2 : ℝ)⁻¹ • x ∈ U := ⟨smul_ne_zero (by norm_num) hx.1, by
      rw [hg_hom (2 : ℝ)⁻¹ (by norm_num) x hx.1, hx.2, mul_one, Real.inv_rpow two_pos.le,
        Real.rpow_neg two_pos.le, inv_inv]; exact Real.one_lt_rpow one_lt_two hτ⟩
    have hle : ‖(2 : ℝ)⁻¹ • x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx'
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)] at hle
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hS_meas : MeasurableSet S := by
    have hcl : IsClosed (S ∪ {0}) := by
      rw [← isOpen_compl_iff, show (S ∪ {0})ᶜ = {(0 : EuclideanSpace ℝ (Fin d))}ᶜ ∩ g ⁻¹' ({1}ᶜ) by
        ext ξ; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage, S]; tauto]
      exact hg_cont.isOpen_inter_preimage isOpen_compl_singleton isClosed_singleton.isOpen_compl
    rw [show S = (S ∪ {0}) \ {0} by
      ext ξ; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, S]; tauto]
    exact hcl.measurableSet.diff (measurableSet_singleton 0)
  have hS_zero : volume S = 0 := by
    by_contra hpos
    let r : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 2)
    have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
    have hr_ge : ∀ n, 1 ≤ r n := fun n ↦ by
      dsimp [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hr_le : ∀ n, r n ≤ 2 := fun n ↦ by
      dsimp [r]
      linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith) (by positivity)]
    have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ r n • S) := fun m n hmn ↦ by
      rw [Function.onFun, Set.disjoint_left]; rintro _ ⟨x, hxS, rfl⟩ ⟨y, hyS, hxy⟩
      have heq : (r m) ^ (-τ) = (r n) ^ (-τ) := by
        have h1 : g (r m • x) = (r m) ^ (-τ) := by rw [hg_hom _ (hr_pos m) x hxS.1, hxS.2, mul_one]
        have h2 : g (r n • y) = (r n) ^ (-τ) := by rw [hg_hom _ (hr_pos n) y hyS.1, hyS.2, mul_one]
        rw [← h1, ← h2]; exact congr_arg g hxy.symm
      rw [Real.rpow_neg (hr_pos m).le, Real.rpow_neg (hr_pos n).le] at heq
      have hreq : r m = r n := by
        have := congr_arg (fun z : ℝ ↦ z ^ (1 / τ)) (inv_injective heq)
        simpa [← Real.rpow_mul (hr_pos m).le, ← Real.rpow_mul (hr_pos n).le,
          one_div, mul_inv_cancel₀ hτ.ne'] using this
      have h1 : ((m : ℝ) + 2)⁻¹ = ((n : ℝ) + 2)⁻¹ := by
        simpa [r, one_div] using add_left_cancel hreq
      exact hmn (by exact_mod_cast (by linarith [inv_injective h1] : (m : ℝ) = n))
    have hmeas_smul : ∀ n : ℕ, MeasurableSet (r n • S) := fun n ↦ by
      rw [show r n • S = (fun x : EuclideanSpace ℝ (Fin d) ↦ (r n)⁻¹ • x) ⁻¹' S by
        ext x; simp only [Set.mem_smul_set, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, inv_smul_smul₀ (hr_pos n).ne'],
          fun hx ↦ ⟨(r n)⁻¹ • x, hx, smul_inv_smul₀ (hr_pos n).ne' x⟩⟩]
      exact hS_meas.preimage (continuous_const_smul _).measurable
    obtain ⟨M, hM⟩ := hS_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    have hsum_le : ∑' n : ℕ, volume (r n • S) < ⊤ := by
      rw [← measure_iUnion hdisj hmeas_smul]
      refine (measure_mono (t := Metric.closedBall 0 (2 * max M 0)) fun z hz ↦ ?_).trans_lt
        measure_closedBall_lt_top
      simp only [Set.mem_iUnion, Set.mem_smul_set] at hz
      obtain ⟨n, x, hxS, rfl⟩ := hz
      have hxM : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hxS
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
      exact mul_le_mul (hr_le n) (hxM.trans (le_max_left _ _)) (norm_nonneg x) (by positivity)
    have hterm_ge : ∀ n : ℕ, volume S ≤ volume (r n • S) := fun n ↦ by
      rw [Measure.addHaar_smul_of_nonneg volume (hr_pos n).le, finrank_euclideanSpace_fin]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((r n) ^ d) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (hr_ge n))
      simpa using mul_le_mul_left h1 (volume S)
    exact not_lt_of_ge ((ENNReal.tsum_const_eq_top_of_ne_zero hpos).symm.trans_le
      (tsum_le_tsum hterm_ge)) hsum_le
  exact measure_mono_null hfr_sub
    (by rw [measure_union_null_iff]; exact ⟨measure_singleton 0, hS_zero⟩)

/-- Weyl lattice-point counting asymptotics for continuous $(-\tau)$-homogeneous symbols:
as $t \to 0^+$, $t^{d/\tau} \#\{k \in \mathbb{Z}^d \setminus \{0\} : g(k) > t\} \to
\mathrm{vol}\{\xi \in \mathbb{R}^d : g(\xi) > 1\}$. -/
theorem tendsto_rpow_div_mul_ncard_intLatticePoint_homog_gt {d : ℕ} [NeZero d] {τ : ℝ}
    (hτ : 0 < τ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hg_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-τ) * g x) :
    Tendsto (fun t : ℝ ↦
      t ^ ((d : ℝ) / τ) *
        ((Set.ncard {k : Fin d → ℤ | k ≠ 0 ∧ g (intLatticePoint k) > t} : ℕ) : ℝ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (volume {ξ : EuclideanSpace ℝ (Fin d) | g ξ > 1}).toReal) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ξ ≠ 0 ∧ g ξ > 1}
  have hweyl := tendsto_rpow_neg_mul_ncard_intLatticePoint_smul
    (isBounded_homog_gt_one hτ hg_cont hg_hom)
    (volume_frontier_homog_gt_one_eq_zero hτ hg_cont hg_hom)
  rw [show volume U = volume {ξ : EuclideanSpace ℝ (Fin d) | g ξ > 1} by
    rw [show U = {ξ : EuclideanSpace ℝ (Fin d) | g ξ > 1} \ {0} by ext ξ; simp [U, and_comm],
      measure_sdiff_null (measure_singleton 0)]] at hweyl
  have hR_lim : Tendsto (fun t : ℝ ↦ t ^ (-1 / τ)) (nhdsWithin 0 (Ioi 0)) atTop := by
    refine ((tendsto_rpow_atTop (div_pos one_pos hτ)).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    dsimp [Function.comp]; rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, neg_div]
  refine (hweyl.comp hR_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  set R : ℝ := t ^ (-1 / τ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ht0 _
  have hR_pow : R ^ (-τ) = t := by
    rw [← Real.rpow_mul ht0.le, show (-1 / τ) * (-τ) = 1 by field_simp [hτ.ne'], Real.rpow_one]
  have hset_eq : {k : Fin d → ℤ | intLatticePoint k ∈ R • U} =
      {k : Fin d → ℤ | k ≠ 0 ∧ g (intLatticePoint k) > t} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, U]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, hku⟩
      refine ⟨fun hk ↦ smul_ne_zero hR_pos.ne' hu0 (by rwa [hk, intLatticePoint_zero] at hku), ?_⟩
      rw [← hku, hg_hom R hR_pos u hu0, hR_pow, gt_iff_lt]; rw [gt_iff_lt] at hu1; nlinarith
    · rintro ⟨hk0, hgt⟩
      have hkp0 : intLatticePoint k ≠ 0 := by rwa [ne_eq, intLatticePoint_eq_zero_iff]
      refine ⟨R⁻¹ • intLatticePoint k, ⟨smul_ne_zero (inv_ne_zero hR_pos.ne') hkp0, ?_⟩,
        smul_inv_smul₀ hR_pos.ne' _⟩
      have h1 : g (intLatticePoint k) = t * g (R⁻¹ • intLatticePoint k) := by
        conv_lhs => rw [← smul_inv_smul₀ hR_pos.ne' (intLatticePoint k)]
        rw [hg_hom R hR_pos _ (smul_ne_zero (inv_ne_zero hR_pos.ne') hkp0), hR_pow]
      rw [gt_iff_lt] at hgt ⊢; nlinarith
  dsimp [Function.comp]
  rw [show R ^ (-(d : ℝ)) = t ^ ((d : ℝ) / τ) by rw [← Real.rpow_mul ht0.le]; congr 1; ring,
    hset_eq]

end MeasureTheory
