module

public import PaperLib.Topology.FixedPoint.MultidimensionalFixedPoint.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Generalized Multidimensional Fixed Point Theorems

Altering distance functions, sequential order-regularity, and the generalized
`(ψ, θ, φ)`-multidimensional `Υ`-fixed point theorem on complete metric spaces with a preorder,
together with dual-seed existence, uniqueness and global Picard convergence under pairwise
`PartitionLe`-bounds, cyclic-shift diagonal reduction on lattices, and sharpness witnesses.

## Main definitions

- `PaperLib.MultidimensionalFixedPoint.IsAlteringDistance`.
- `PaperLib.MultidimensionalFixedPoint.IsOrderRegular`.

## Main results

- `PaperLib.MultidimensionalFixedPoint.isAlteringDistance_id`,
  `PaperLib.MultidimensionalFixedPoint.OrderClosedTopology.isOrderRegular`.
- `PaperLib.MultidimensionalFixedPoint.dist_le_of_psi_theta_phi`,
  `PaperLib.MultidimensionalFixedPoint.tendsto_zero_of_psi_le_theta_sub_phi`.
- `PaperLib.MultidimensionalFixedPoint.exists_upsilonFixedPoint_of_psi_theta_phi`,
  `PaperLib.MultidimensionalFixedPoint.exists_upsilonFixedPoint_of_psi_theta_phi_ge`,
  `PaperLib.MultidimensionalFixedPoint.upsilonFixedPoint_eq_of_common_bound`,
  `PaperLib.MultidimensionalFixedPoint.tendsto_upsilonMap_iterate_of_common_bound`,
  `PaperLib.MultidimensionalFixedPoint.existsUnique_upsilonFixedPoint_of_psi_theta_phi`,
  `PaperLib.MultidimensionalFixedPoint.exists_upsilonFixedPoint_of_alteringDistance`,
  `PaperLib.MultidimensionalFixedPoint.existsUnique_upsilonFixedPoint_of_alteringDistance`,
  `PaperLib.MultidimensionalFixedPoint.existsUnique_diag_fixedPoint_cyclicShift`.
- `PaperLib.MultidimensionalFixedPoint.exists_nonunique_upsilonFixedPoint_without_common_bound`,
  `PaperLib.MultidimensionalFixedPoint.exists_no_upsilonFixedPoint_when_gap_zero`.

## References

- A. F. Roldán López de Hierro, J. Martínez-Moreno, and C. Roldán, *Multidimensional fixed point
  theorems in partially ordered complete metric spaces*, J. Math. Anal. Appl. **396** (2012),
  536–545, `doi:10.1016/j.jmaa.2012.06.049`.
- M. S. Khan, M. Swaleh, and S. Sessa, *Fixed point theorems by altering distances between the
  points*, Bull. Aust. Math. Soc. **30** (1984), 1–9, `doi:10.1017/s0004972700001659`.
- T. Gnana Bhaskar and V. Lakshmikantham, *Fixed point theorems in partially ordered metric spaces
  and applications*, Nonlinear Anal. **65** (2006), 1379–1393,
  `doi:10.1016/j.na.2005.10.017`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, 2003, `doi:10.1007/978-0-387-21593-8`, `ISBN 0-387-00173-5`.

## Tags

multidimensional fixed point, altering distance, order-regularity, cyclic shift, Picard iteration
-/

public section

namespace PaperLib.MultidimensionalFixedPoint

open Filter Topology

section AlteringDistance

/-- A Khan–Swaleh–Sessa altering distance function on `[0, ∞)`: continuous and monotone on
`[0, ∞)`, vanishing at `0`, and strictly positive on `(0, ∞)` (equivalently `ψ t = 0 ↔ t = 0`
on `[0, ∞)`). -/
@[expose]
def IsAlteringDistance (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧ MonotoneOn ψ (Set.Ici 0) ∧ ψ 0 = 0 ∧ ∀ t > 0, 0 < ψ t

/-- Unfolding identity for `IsAlteringDistance`. -/
theorem isAlteringDistance_def (ψ : ℝ → ℝ) :
    IsAlteringDistance ψ =
      (ContinuousOn ψ (Set.Ici 0) ∧ MonotoneOn ψ (Set.Ici 0) ∧ ψ 0 = 0 ∧ ∀ t > 0, 0 < ψ t) := rfl

/-- Unfolding equivalence for `IsAlteringDistance`. -/
theorem isAlteringDistance_iff {ψ : ℝ → ℝ} :
    IsAlteringDistance ψ ↔
      ContinuousOn ψ (Set.Ici 0) ∧ MonotoneOn ψ (Set.Ici 0) ∧ ψ 0 = 0 ∧ ∀ t > 0, 0 < ψ t :=
  Iff.rfl

/-- An altering distance function is continuous on `[0, ∞)`. -/
theorem IsAlteringDistance.continuousOn {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) :
    ContinuousOn ψ (Set.Ici 0) := hψ.1

/-- An altering distance function is monotone on `[0, ∞)`. -/
theorem IsAlteringDistance.monotoneOn {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) :
    MonotoneOn ψ (Set.Ici 0) := hψ.2.1

/-- An altering distance function satisfies `ψ 0 = 0`. -/
theorem IsAlteringDistance.map_zero {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) :
    ψ 0 = 0 := hψ.2.2.1

/-- An altering distance function is strictly positive on `(0, ∞)`. -/
theorem IsAlteringDistance.map_pos {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) {t : ℝ} (ht : 0 < t) :
    0 < ψ t := hψ.2.2.2 t ht

/-- On `[0, ∞)`, an altering distance function vanishes if and only if its argument is `0`. -/
theorem IsAlteringDistance.map_eq_zero_iff {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) {t : ℝ}
    (ht : 0 ≤ t) : ψ t = 0 ↔ t = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, hψ.map_zero]⟩
  rcases ht.eq_or_lt with rfl | hpos
  · rfl
  · exact absurd h0 (hψ.map_pos hpos).ne'

/-- An altering distance function maps `[0, ∞)` into `[0, ∞)`. -/
theorem IsAlteringDistance.mapsTo {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) :
    Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0) := fun _ ht ↦
  (le_of_eq hψ.map_zero.symm).trans (hψ.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht)

/-- The identity map on `ℝ` is an altering distance function. -/
theorem isAlteringDistance_id : IsAlteringDistance id :=
  ⟨continuousOn_id, monotoneOn_id, rfl, fun _ ht ↦ ht⟩

end AlteringDistance

section OrderRegularity

/-- Sequential order-regularity of a preordered topological space `X`: every convergent monotone
sequence is bounded above by its limit, and every convergent antitone sequence is bounded below
by its limit. -/
@[expose]
def IsOrderRegular (X : Type*) [TopologicalSpace X] [Preorder X] : Prop :=
  (∀ ⦃u : ℕ → X⦄, Monotone u → ∀ ⦃x : X⦄, Tendsto u atTop (𝓝 x) → ∀ n, u n ≤ x) ∧
    (∀ ⦃v : ℕ → X⦄, Antitone v → ∀ ⦃y : X⦄, Tendsto v atTop (𝓝 y) → ∀ n, y ≤ v n)

/-- Unfolding identity for `IsOrderRegular`. -/
theorem isOrderRegular_def (X : Type*) [TopologicalSpace X] [Preorder X] :
    IsOrderRegular X =
      ((∀ ⦃u : ℕ → X⦄, Monotone u → ∀ ⦃x : X⦄, Tendsto u atTop (𝓝 x) → ∀ n, u n ≤ x) ∧
        (∀ ⦃v : ℕ → X⦄, Antitone v → ∀ ⦃y : X⦄, Tendsto v atTop (𝓝 y) → ∀ n, y ≤ v n)) := rfl

/-- Unfolding equivalence for `IsOrderRegular`. -/
theorem isOrderRegular_iff (X : Type*) [TopologicalSpace X] [Preorder X] :
    IsOrderRegular X ↔
      (∀ ⦃u : ℕ → X⦄, Monotone u → ∀ ⦃x : X⦄, Tendsto u atTop (𝓝 x) → ∀ n, u n ≤ x) ∧
        (∀ ⦃v : ℕ → X⦄, Antitone v → ∀ ⦃y : X⦄, Tendsto v atTop (𝓝 y) → ∀ n, y ≤ v n) := Iff.rfl

/-- Every preordered topological space with an order-closed topology is sequentially
order-regular. -/
theorem OrderClosedTopology.isOrderRegular (X : Type*) [TopologicalSpace X] [Preorder X]
    [OrderClosedTopology X] : IsOrderRegular X :=
  ⟨fun _ hu _ hx ↦ hu.ge_of_tendsto hx, fun _ hv _ hy ↦ hv.le_of_tendsto hy⟩

end OrderRegularity

section ContractionLemmas

/-- Under the `(ψ, θ, φ)`-contraction inequality with monotone `ψ` on `[0, ∞)` and strict positive
gap `ψ t - θ t + φ t > 0` for `t > 0`, `F` is nonexpansive on `PartitionLe A`-comparable pairs. -/
theorem dist_le_of_psi_theta_phi {ι X : Type*} [Fintype ι] [MetricSpace X] [LE X]
    {A : Set ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ}
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    {x y : ι → X} (hxy : PartitionLe A x y) :
    dist (F x) (F y) ≤ dist x y := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
  · have heq : x = y := dist_eq_zero.mp h0.symm
    simp [heq]
  · by_contra hlt
    push Not at hlt
    have hψ_le : ψ (dist x y) ≤ ψ (dist (F x) (F y)) :=
      hψ_mono dist_nonneg dist_nonneg hlt.le
    linarith [hcontr hxy, hgap (dist x y) hpos]

/-- Semicontinuity limit-elimination lemma: if `a, b : ℕ → [0, ∞)` both converge to `L` and
satisfy `ψ (a n) ≤ θ (b n) - φ (b n)` with `ψ` continuous on `[0, ∞)`, `θ` upper semicontinuous
on `[0, ∞)`, `φ` lower semicontinuous on `[0, ∞)`, and `ψ t - θ t + φ t > 0` for `t > 0`, then
`L = 0`. -/
theorem tendsto_zero_of_psi_le_theta_sub_phi {ψ θ φ : ℝ → ℝ} {a b : ℕ → ℝ} {L : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (hb_nonneg : ∀ n, 0 ≤ b n)
    (hineq : ∀ n, ψ (a n) ≤ θ (b n) - φ (b n))
    (ha_lim : Tendsto a atTop (𝓝 L))
    (hb_lim : Tendsto b atTop (𝓝 L)) :
    L = 0 := by
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' ha_lim ha_nonneg
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
  have hL_mem : L ∈ Set.Ici (0 : ℝ) := hL_nonneg
  set ε : ℝ := (ψ L - θ L + φ L) / 3
  have hε_eq : 3 * ε = ψ L - θ L + φ L := by dsimp [ε]; ring
  have hε : 0 < ε := by linarith [hgap L hL_pos]
  have ha_within : Tendsto a atTop (𝓝[Set.Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_lim
      (Eventually.of_forall ha_nonneg)
  have hb_within : Tendsto b atTop (𝓝[Set.Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b hb_lim
      (Eventually.of_forall hb_nonneg)
  have hψ_ev : ∀ᶠ n in atTop, ψ L - ε < ψ (a n) :=
    ((hψ_cont L hL_mem).tendsto.comp ha_within).eventually (Ioi_mem_nhds (by linarith))
  have hθ_ev : ∀ᶠ n in atTop, θ (b n) < θ L + ε :=
    hb_within.eventually (hθ_usc L hL_mem (θ L + ε) (by linarith))
  have hφ_ev : ∀ᶠ n in atTop, φ L - ε < φ (b n) :=
    hb_within.eventually (hφ_lsc L hL_mem (φ L - ε) (by linarith))
  obtain ⟨n, h1, h2, h3⟩ := (hψ_ev.and (hθ_ev.and hφ_ev)).exists
  linarith [hineq n]

private lemma dist_upsilonMap_coord_le {ι X : Type*} [Fintype ι] [MetricSpace X] [LE X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ}
    (hΥ : IsPartitionCompatible A Υ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    {u v : ι → X} (huv : PartitionLe A u v) (i : ι) :
    dist (upsilonMap Υ F u i) (upsilonMap Υ F v i) ≤ dist (u ∘ Υ i) (v ∘ Υ i) ∧
      ψ (dist (upsilonMap Υ F u i) (upsilonMap Υ F v i)) ≤
        θ (dist (u ∘ Υ i) (v ∘ Υ i)) - φ (dist (u ∘ Υ i) (v ∘ Υ i)) := by
  by_cases hi : i ∈ A
  · have hcomp := (hΥ.comp_comparable huv i).1 hi
    exact ⟨dist_le_of_psi_theta_phi hψ_mono hgap hcontr hcomp, hcontr hcomp⟩
  · have hcomp := (hΥ.comp_comparable huv i).2 hi
    refine ⟨?_, ?_⟩
    · simpa only [upsilonMap_apply, dist_comm] using
        dist_le_of_psi_theta_phi hψ_mono hgap hcontr hcomp
    · simpa only [upsilonMap_apply, dist_comm] using hcontr hcomp

private lemma dist_upsilonMap_le {ι X : Type*} [Fintype ι] [MetricSpace X] [LE X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ}
    (hΥ : IsPartitionCompatible A Υ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    {u v : ι → X} (huv : PartitionLe A u v) :
    dist (upsilonMap Υ F u) (upsilonMap Υ F v) ≤ dist u v :=
  (dist_pi_le_iff dist_nonneg).mpr fun i ↦
    (dist_upsilonMap_coord_le hΥ hψ_mono hgap hcontr huv i).1.trans (dist_comp_le (Υ i) u v)

private lemma exists_upsilonMap_squeeze {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X]
    [LE X] {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ}
    (hΥ : IsPartitionCompatible A Υ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    {u v : ι → X} (huv : PartitionLe A u v) :
    ∃ b : ℝ, dist (upsilonMap Υ F u) (upsilonMap Υ F v) ≤ b ∧ b ≤ dist u v ∧
      ψ (dist (upsilonMap Υ F u) (upsilonMap Υ F v)) ≤ θ b - φ b := by
  obtain ⟨i, hi⟩ := exists_dist_eq_pi_dist (upsilonMap Υ F u) (upsilonMap Υ F v)
  have hcoord := dist_upsilonMap_coord_le hΥ hψ_mono hgap hcontr huv i
  refine ⟨dist (u ∘ Υ i) (v ∘ Υ i), hi ▸ hcoord.1, dist_comp_le (Υ i) u v, hi ▸ hcoord.2⟩

private lemma partitionLe_iterate {ι X : Type*} [LE X] {A : Set ι} {Υ : ι → ι → ι}
    {F : (ι → X) → X} (hΥ : IsPartitionCompatible A Υ) (hF : IsPartitionMixedMonotone A F)
    {u v : ι → X} (huv : PartitionLe A u v) (n : ℕ) :
    PartitionLe A ((upsilonMap Υ F)^[n] u) ((upsilonMap Υ F)^[n] v) := by
  induction n with
  | zero => exact huv
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using hF.upsilonMap_mono hΥ ih

private lemma tendsto_dist_iterate_zero_of_comparable {ι X : Type*} [Fintype ι] [MetricSpace X]
    [LE X] {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    {u v : ι → X} (huv : PartitionLe A u v) :
    Tendsto (fun n ↦ dist ((upsilonMap Υ F)^[n] u) ((upsilonMap Υ F)^[n] v)) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have h0 : ∀ n, dist ((upsilonMap Υ F)^[n] u) ((upsilonMap Υ F)^[n] v) = 0 := fun n ↦
      dist_eq_zero.mpr (Subsingleton.elim _ _)
    simp only [h0]
    exact tendsto_const_nhds
  · set d : ℕ → ℝ := fun n ↦ dist ((upsilonMap Υ F)^[n] u) ((upsilonMap Υ F)^[n] v)
    have hcomp : ∀ n, PartitionLe A ((upsilonMap Υ F)^[n] u) ((upsilonMap Υ F)^[n] v) :=
      partitionLe_iterate hΥ hF huv
    have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
      simpa only [d, Function.iterate_succ_apply'] using
        dist_upsilonMap_le hΥ hψ_mono hgap hcontr (hcomp n)
    have hd_bdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    have hd_lim : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf hd_anti hd_bdd
    have hsq : ∀ n, ∃ b : ℝ, d (n + 1) ≤ b ∧ b ≤ d n ∧ ψ (d (n + 1)) ≤ θ b - φ b := fun n ↦ by
      simpa only [d, Function.iterate_succ_apply'] using
        exists_upsilonMap_squeeze hΥ hψ_mono hgap hcontr (hcomp n)
    let b : ℕ → ℝ := fun n ↦ (hsq n).choose
    have hb_spec : ∀ n, d (n + 1) ≤ b n ∧ b n ≤ d n ∧ ψ (d (n + 1)) ≤ θ (b n) - φ (b n) :=
      fun n ↦ (hsq n).choose_spec
    have hd_succ : Tendsto (fun n ↦ d (n + 1)) atTop (𝓝 (⨅ n, d n)) :=
      hd_lim.comp (tendsto_add_atTop_nat 1)
    have hb_lim : Tendsto b atTop (𝓝 (⨅ n, d n)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hd_succ hd_lim
        (fun n ↦ (hb_spec n).1) (fun n ↦ (hb_spec n).2.1)
    have hL0 : (⨅ n, d n) = 0 :=
      tendsto_zero_of_psi_le_theta_sub_phi hψ_cont hθ_usc hφ_lsc hgap
        (fun _ ↦ dist_nonneg) (fun n ↦ dist_nonneg.trans (hb_spec n).1)
        (fun n ↦ (hb_spec n).2.2) hd_succ hb_lim
    rwa [hL0] at hd_lim

private lemma cauchySeq_upsilonMap_iterate {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X]
    [Preorder X] {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ} {x₀ : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    (hseed : PartitionLe A x₀ (upsilonMap Υ F x₀)) :
    CauchySeq (fun n ↦ (upsilonMap Υ F)^[n] x₀) := by
  classical
  set x : ℕ → ι → X := fun n ↦ (upsilonMap Υ F)^[n] x₀
  set δ : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  have hx_step : ∀ n, PartitionLe A (x n) (x (n + 1)) := fun n ↦ by
    simpa only [x, Function.iterate_succ_apply] using partitionLe_iterate hΥ hF hseed n
  have hx_le : ∀ {p q : ℕ}, p ≤ q → PartitionLe A (x p) (x q) := by
    intro p q hpq
    induction hpq with
    | refl => exact PartitionLe.refl A (x p)
    | step _ ih => exact ih.trans (hx_step _)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, x, Function.iterate_succ_apply] using
      tendsto_dist_iterate_zero_of_comparable hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hseed
  by_contra hnc
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hbad⟩ := hnc
  have hbad_lt : ∀ N, ∃ p ≥ N, ∃ q, p < q ∧ ε ≤ dist (x p) (x q) := by
    intro N
    obtain ⟨p, hp, q, hq, hpq⟩ := hbad N
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact ⟨p, hp, q, hlt, hpq⟩
    · simp only [dist_self] at hpq
      linarith
    · exact ⟨q, hq, p, hgt, by rwa [dist_comm]⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hδ_lim.eventually (Iio_mem_nhds hε))
  let m : ℕ → ℕ := fun k ↦ (hbad_lt (K₀ + k)).choose
  have hm_ge : ∀ k, K₀ + k ≤ m k := fun k ↦ (hbad_lt (K₀ + k)).choose_spec.1
  have hn_ex : ∀ k, ∃ q, m k < q ∧ ε ≤ dist (x (m k)) (x q) :=
    fun k ↦ (hbad_lt (K₀ + k)).choose_spec.2
  let n : ℕ → ℕ := fun k ↦ Nat.find (hn_ex k)
  have hn_lt : ∀ k, m k < n k := fun k ↦ (Nat.find_spec (hn_ex k)).1
  have hn_dist : ∀ k, ε ≤ dist (x (m k)) (x (n k)) := fun k ↦ (Nat.find_spec (hn_ex k)).2
  have hn_gt_succ : ∀ k, m k + 1 < n k := by
    intro k
    have hne : n k ≠ m k + 1 := by
      intro heq
      have h1 : ε ≤ δ (m k) := by simpa only [δ, ← heq] using hn_dist k
      have h2 : δ (m k) < ε := hK₀ (m k) (by have := hm_ge k; omega)
      linarith
    have := hn_lt k
    omega
  have hn_prev_lt : ∀ k, dist (x (m k)) (x (n k - 1)) < ε := by
    intro k
    have hlt_find : n k - 1 < n k := by have := hn_gt_succ k; omega
    have hgt_m : m k < n k - 1 := by have := hn_gt_succ k; omega
    have hnot := Nat.find_min (hn_ex k) hlt_find
    push Not at hnot
    exact hnot hgt_m
  have hmk_top : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show k ≤ m k by have := hm_ge k; omega) tendsto_id
  have hnk_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hn_lt k).le) hmk_top
  have hnk_prev_top : Tendsto (fun k ↦ n k - 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by have := hn_gt_succ k; omega) hmk_top
  have hδm : Tendsto (fun k ↦ δ (m k)) atTop (𝓝 0) := hδ_lim.comp hmk_top
  have hδn : Tendsto (fun k ↦ δ (n k)) atTop (𝓝 0) := hδ_lim.comp hnk_top
  have hδnp : Tendsto (fun k ↦ δ (n k - 1)) atTop (𝓝 0) := hδ_lim.comp hnk_prev_top
  have hd_upper : ∀ k, dist (x (m k)) (x (n k)) ≤ ε + δ (n k - 1) := by
    intro k
    have hsub : n k - 1 + 1 = n k := by have := hn_gt_succ k; omega
    have htri := dist_triangle (x (m k)) (x (n k - 1)) (x (n k))
    have hδeq : dist (x (n k - 1)) (x (n k)) = δ (n k - 1) := by simp only [δ, hsub]
    linarith [hn_prev_lt k]
  have hd_lim : Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (𝓝 ε) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hδnp) hn_dist hd_upper
  set a : ℕ → ℝ := fun k ↦ dist (x (m k + 1)) (x (n k + 1))
  have ha_lower : ∀ k, dist (x (m k)) (x (n k)) - δ (m k) - δ (n k) ≤ a k := by
    intro k
    have h1 := dist_triangle (x (m k)) (x (m k + 1)) (x (n k))
    have h2 := dist_triangle (x (m k + 1)) (x (n k + 1)) (x (n k))
    have h3 : dist (x (n k + 1)) (x (n k)) = δ (n k) := dist_comm _ _
    linarith
  have ha_upper : ∀ k, a k ≤ dist (x (m k)) (x (n k)) + δ (m k) + δ (n k) := by
    intro k
    have h1 := dist_triangle (x (m k + 1)) (x (m k)) (x (n k + 1))
    have h2 := dist_triangle (x (m k)) (x (n k)) (x (n k + 1))
    have h3 : dist (x (m k + 1)) (x (m k)) = δ (m k) := dist_comm _ _
    linarith
  have ha_lim : Tendsto a atTop (𝓝 ε) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using (hd_lim.sub hδm).sub hδn)
      (by simpa only [add_zero] using (hd_lim.add hδm).add hδn) ha_lower ha_upper
  have hsq : ∀ k, ∃ b : ℝ, a k ≤ b ∧ b ≤ dist (x (m k)) (x (n k)) ∧ ψ (a k) ≤ θ b - φ b := by
    intro k
    simpa only [a, x, Function.iterate_succ_apply'] using
      exists_upsilonMap_squeeze hΥ hψ_mono hgap hcontr (hx_le (hn_lt k).le)
  let b : ℕ → ℝ := fun k ↦ (hsq k).choose
  have hb_spec : ∀ k, a k ≤ b k ∧ b k ≤ dist (x (m k)) (x (n k)) ∧
      ψ (a k) ≤ θ (b k) - φ (b k) := fun k ↦ (hsq k).choose_spec
  have hb_lim : Tendsto b atTop (𝓝 ε) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha_lim hd_lim
      (fun k ↦ (hb_spec k).1) (fun k ↦ (hb_spec k).2.1)
  have hε0 : ε = 0 :=
    tendsto_zero_of_psi_le_theta_sub_phi hψ_cont hθ_usc hφ_lsc hgap
      (fun _ ↦ dist_nonneg) (fun k ↦ dist_nonneg.trans (hb_spec k).1)
      (fun k ↦ (hb_spec k).2.2) ha_lim hb_lim
  linarith

end ContractionLemmas

section MainTheorems

/-- Generalized `(ψ, θ, φ)`-multidimensional fixed point existence theorem: on a complete metric
space `X` with a preorder, if `Υ` is partition-compatible for `A`, `F` is mixed monotone for `A`,
`(ψ, θ, φ)` satisfies the semicontinuity, monotonicity, and strict-gap conditions, `F` satisfies
the `(ψ, θ, φ)`-contraction inequality on `PartitionLe A`-comparable pairs, `x₀` is a comparable
seed with `PartitionLe A x₀ (upsilonMap Υ F x₀)`, and either `F` is continuous or `X` is
sequentially order-regular, then the Picard iterates `(upsilonMap Υ F)^[n] x₀` form a
`PartitionLe A`-monotone sequence converging to a `Υ`-fixed point of `F`. -/
theorem exists_upsilonFixedPoint_of_psi_theta_phi
    {ι X : Type*} [Fintype ι] [MetricSpace X] [CompleteSpace X] [Preorder X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ} {x₀ : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    (hseed : PartitionLe A x₀ (upsilonMap Υ F x₀))
    (hcont_or_reg : Continuous F ∨ IsOrderRegular X) :
    ∃ x : ι → X, IsUpsilonFixedPoint Υ F x ∧
      Tendsto (fun n ↦ (upsilonMap Υ F)^[n] x₀) atTop (𝓝 x) ∧
      ∀ ⦃p q : ℕ⦄, p ≤ q →
        PartitionLe A ((upsilonMap Υ F)^[p] x₀) ((upsilonMap Υ F)^[q] x₀) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨x₀, fun i ↦ isEmptyElim i, ?_,
      fun _ _ _ ↦ ⟨fun i _ ↦ isEmptyElim i, fun i _ ↦ isEmptyElim i⟩⟩
    have hconst : ∀ n, (upsilonMap Υ F)^[n] x₀ = x₀ := fun _ ↦ Subsingleton.elim _ _
    simp only [hconst]
    exact tendsto_const_nhds
  · set x : ℕ → ι → X := fun n ↦ (upsilonMap Υ F)^[n] x₀
    have hcauchy : CauchySeq x :=
      cauchySeq_upsilonMap_iterate hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hseed
    obtain ⟨xstar, hxstar⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx_succ : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 xstar) :=
      hxstar.comp (tendsto_add_atTop_nat 1)
    have hx_step : ∀ n, PartitionLe A (x n) (x (n + 1)) := fun n ↦ by
      simpa only [x, Function.iterate_succ_apply] using partitionLe_iterate hΥ hF hseed n
    have hx_le : ∀ ⦃p q : ℕ⦄, p ≤ q → PartitionLe A (x p) (x q) := by
      intro p q hpq
      induction hpq with
      | refl => exact PartitionLe.refl A (x p)
      | step _ ih => exact ih.trans (hx_step _)
    refine ⟨xstar, ?_, hxstar, hx_le⟩
    rw [isUpsilonFixedPoint_iff_upsilonMap_eq]
    rcases hcont_or_reg with hcont | hreg
    · have hΦ_cont : Continuous (upsilonMap Υ F) :=
        continuous_pi fun i ↦ hcont.comp (continuous_pi fun j ↦ continuous_apply (Υ i j))
      have hlim : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 (upsilonMap Υ F xstar)) := by
        simpa only [x, Function.iterate_succ_apply', Function.comp_def] using
          hΦ_cont.continuousAt.tendsto.comp hxstar
      exact tendsto_nhds_unique hlim hx_succ
    · have hx_le_star : ∀ n, PartitionLe A (x n) xstar := by
        intro n
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have hmono : Monotone (fun k ↦ x k i) := fun p q hpq ↦ (hx_le hpq).1 i hi
          have hlim_i : Tendsto (fun k ↦ x k i) atTop (𝓝 (xstar i)) :=
            (continuous_apply i).continuousAt.tendsto.comp hxstar
          exact hreg.1 hmono hlim_i n
        · have hanti : Antitone (fun k ↦ x k i) := fun p q hpq ↦ (hx_le hpq).2 i hi
          have hlim_i : Tendsto (fun k ↦ x k i) atTop (𝓝 (xstar i)) :=
            (continuous_apply i).continuousAt.tendsto.comp hxstar
          exact hreg.2 hanti hlim_i n
      have hdist_le : ∀ n, dist (x (n + 1)) (upsilonMap Υ F xstar) ≤ dist (x n) xstar := fun n ↦ by
        simpa only [x, Function.iterate_succ_apply'] using
          dist_upsilonMap_le hΥ hψ_mono hgap hcontr (hx_le_star n)
      have hdist_lim : Tendsto (fun n ↦ dist (x (n + 1)) (upsilonMap Υ F xstar)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_iff_dist_tendsto_zero.mp hxstar) (fun _ ↦ dist_nonneg) hdist_le
      have hlim : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 (upsilonMap Υ F xstar)) :=
        tendsto_iff_dist_tendsto_zero.mpr hdist_lim
      exact tendsto_nhds_unique hlim hx_succ

/-- Dual-seed variant of `exists_upsilonFixedPoint_of_psi_theta_phi`: when the initial seed
satisfies `PartitionLe A (upsilonMap Υ F x₀) x₀`, the Picard iterates `(upsilonMap Υ F)^[n] x₀`
still form a `PartitionLe A`-antitone sequence converging to a `Υ`-fixed point of `F`. -/
theorem exists_upsilonFixedPoint_of_psi_theta_phi_ge
    {ι X : Type*} [Fintype ι] [MetricSpace X] [CompleteSpace X] [Preorder X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ} {x₀ : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    (hseed : PartitionLe A (upsilonMap Υ F x₀) x₀)
    (hcont_or_reg : Continuous F ∨ IsOrderRegular X) :
    ∃ x : ι → X, IsUpsilonFixedPoint Υ F x ∧
      Tendsto (fun n ↦ (upsilonMap Υ F)^[n] x₀) atTop (𝓝 x) ∧
      ∀ ⦃p q : ℕ⦄, p ≤ q →
        PartitionLe A ((upsilonMap Υ F)^[q] x₀) ((upsilonMap Υ F)^[p] x₀) := by
  let dualPre : Preorder X :=
    { le := fun a b ↦ b ≤ a
      lt := fun a b ↦ b < a
      le_refl := fun a ↦ le_refl a
      le_trans := fun _ _ _ hab hbc ↦ le_trans hbc hab
      lt_iff_le_not_ge := fun a b ↦ lt_iff_le_not_ge }
  have hF_dual : @IsPartitionMixedMonotone ι X dualPre.toLE A F :=
    fun _ _ hxy ↦ hF ⟨hxy.1, hxy.2⟩
  have hcontr_dual : ∀ ⦃x y : ι → X⦄, @PartitionLe ι X dualPre.toLE A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y) := by
    intro x y hxy
    simpa only [dist_comm] using hcontr ⟨hxy.1, hxy.2⟩
  have hseed_dual : @PartitionLe ι X dualPre.toLE A x₀ (upsilonMap Υ F x₀) :=
    ⟨hseed.1, hseed.2⟩
  have hcr_dual : Continuous F ∨ @IsOrderRegular X _ dualPre :=
    hcont_or_reg.imp id fun hreg ↦ ⟨fun _ hu _ hx ↦ hreg.2 hu hx, fun _ hv _ hy ↦ hreg.1 hv hy⟩
  obtain ⟨x, hx, hlim, hmono⟩ :=
    @exists_upsilonFixedPoint_of_psi_theta_phi ι X _ _ _ dualPre A Υ F ψ θ φ x₀
      hΥ hF_dual hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr_dual hseed_dual hcr_dual
  exact ⟨x, hx, hlim, fun p q hpq ↦ ⟨(hmono hpq).1, (hmono hpq).2⟩⟩

private lemma upsilonMap_iterate_fixed {ι X : Type*} {Υ : ι → ι → ι} {F : (ι → X) → X}
    {x : ι → X} (hx : IsUpsilonFixedPoint Υ F x) (n : ℕ) :
    (upsilonMap Υ F)^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, isUpsilonFixedPoint_iff_upsilonMap_eq.mp hx]

private lemma tendsto_upsilonMap_iterate_of_comparable_fixed {ι X : Type*} [Fintype ι]
    [MetricSpace X] [LE X] {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ}
    {x z : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃u v : ι → X⦄, PartitionLe A u v →
      ψ (dist (F u) (F v)) ≤ θ (dist u v) - φ (dist u v))
    (hx : IsUpsilonFixedPoint Υ F x)
    (hcomp : PartitionLe A x z ∨ PartitionLe A z x) :
    Tendsto (fun n ↦ (upsilonMap Υ F)^[n] z) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  rcases hcomp with hxz | hzx
  · simpa only [upsilonMap_iterate_fixed hx, dist_comm] using
      tendsto_dist_iterate_zero_of_comparable hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hxz
  · simpa only [upsilonMap_iterate_fixed hx] using
      tendsto_dist_iterate_zero_of_comparable hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hzx

/-- Uniqueness of `Υ`-fixed points under a common `PartitionLe A`-upper or lower bound: any two
`Υ`-fixed points `x` and `y` admitting a common upper or lower bound are equal. -/
theorem upsilonFixedPoint_eq_of_common_bound
    {ι X : Type*} [Fintype ι] [MetricSpace X] [LE X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ} {x y : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃u v : ι → X⦄, PartitionLe A u v →
      ψ (dist (F u) (F v)) ≤ θ (dist u v) - φ (dist u v))
    (hx : IsUpsilonFixedPoint Υ F x)
    (hy : IsUpsilonFixedPoint Υ F y)
    (hbound : ∃ z : ι → X,
      (PartitionLe A x z ∧ PartitionLe A y z) ∨ (PartitionLe A z x ∧ PartitionLe A z y)) :
    x = y := by
  obtain ⟨z, ⟨hxz, hyz⟩ | ⟨hzx, hzy⟩⟩ := hbound
  · have hlimx := tendsto_upsilonMap_iterate_of_comparable_fixed
      hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hx (Or.inl hxz)
    have hlimy := tendsto_upsilonMap_iterate_of_comparable_fixed
      hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hy (Or.inl hyz)
    exact tendsto_nhds_unique hlimx hlimy
  · have hlimx := tendsto_upsilonMap_iterate_of_comparable_fixed
      hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hx (Or.inr hzx)
    have hlimy := tendsto_upsilonMap_iterate_of_comparable_fixed
      hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hy (Or.inr hzy)
    exact tendsto_nhds_unique hlimx hlimy

/-- Global Picard convergence: if `x` is a `Υ`-fixed point of `F` and `z` shares a common
`PartitionLe A`-upper or lower bound with `x`, then `(upsilonMap Υ F)^[n] z → x`. -/
theorem tendsto_upsilonMap_iterate_of_common_bound
    {ι X : Type*} [Fintype ι] [MetricSpace X] [LE X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ} {x z : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃u v : ι → X⦄, PartitionLe A u v →
      ψ (dist (F u) (F v)) ≤ θ (dist u v) - φ (dist u v))
    (hx : IsUpsilonFixedPoint Υ F x)
    (hbound : ∃ w : ι → X,
      (PartitionLe A z w ∧ PartitionLe A x w) ∨ (PartitionLe A w z ∧ PartitionLe A w x)) :
    Tendsto (fun n ↦ (upsilonMap Υ F)^[n] z) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  obtain ⟨w, ⟨hzw, hxw⟩ | ⟨hwz, hwx⟩⟩ := hbound
  · have h1 := tendsto_dist_iterate_zero_of_comparable
      hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hzw
    have h2 : Tendsto (fun n ↦ dist ((upsilonMap Υ F)^[n] w) x) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (tendsto_upsilonMap_iterate_of_comparable_fixed
        hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hx (Or.inl hxw))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h1.add h2) (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle _ ((upsilonMap Υ F)^[n] w) _)
  · have h1 : Tendsto (fun n ↦ dist ((upsilonMap Υ F)^[n] z) ((upsilonMap Υ F)^[n] w))
        atTop (𝓝 0) := by
      simpa only [dist_comm] using tendsto_dist_iterate_zero_of_comparable
        hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hwz
    have h2 : Tendsto (fun n ↦ dist ((upsilonMap Υ F)^[n] w) x) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (tendsto_upsilonMap_iterate_of_comparable_fixed
        hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hx (Or.inr hwx))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h1.add h2) (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle _ ((upsilonMap Υ F)^[n] w) _)

/-- Existence and uniqueness of a `Υ`-fixed point under the generalized `(ψ, θ, φ)`-contraction
hypotheses when every pair of tuples admits a common `PartitionLe A`-upper or lower bound. -/
theorem existsUnique_upsilonFixedPoint_of_psi_theta_phi
    {ι X : Type*} [Fintype ι] [MetricSpace X] [CompleteSpace X] [Preorder X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ} {x₀ : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    (hseed : PartitionLe A x₀ (upsilonMap Υ F x₀))
    (hcont_or_reg : Continuous F ∨ IsOrderRegular X)
    (hbound : ∀ x y : ι → X, ∃ z : ι → X,
      (PartitionLe A x z ∧ PartitionLe A y z) ∨ (PartitionLe A z x ∧ PartitionLe A z y)) :
    ∃! x : ι → X, IsUpsilonFixedPoint Υ F x := by
  obtain ⟨x, hx, _, _⟩ := exists_upsilonFixedPoint_of_psi_theta_phi
    hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hseed hcont_or_reg
  exact ⟨x, hx, fun y hy ↦ upsilonFixedPoint_eq_of_common_bound
    hΥ hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hy hx (hbound y x)⟩

/-- Altering-distance existence specialization of `exists_upsilonFixedPoint_of_psi_theta_phi`:
takes `IsAlteringDistance ψ` directly without requiring common bounds. -/
theorem exists_upsilonFixedPoint_of_alteringDistance
    {ι X : Type*} [Fintype ι] [MetricSpace X] [CompleteSpace X] [Preorder X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ} {x₀ : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ : IsAlteringDistance ψ)
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    (hseed : PartitionLe A x₀ (upsilonMap Υ F x₀))
    (hcont_or_reg : Continuous F ∨ IsOrderRegular X) :
    ∃ x : ι → X, IsUpsilonFixedPoint Υ F x ∧
      Tendsto (fun n ↦ (upsilonMap Υ F)^[n] x₀) atTop (𝓝 x) ∧
      ∀ ⦃p q : ℕ⦄, p ≤ q →
        PartitionLe A ((upsilonMap Υ F)^[p] x₀) ((upsilonMap Υ F)^[q] x₀) :=
  exists_upsilonFixedPoint_of_psi_theta_phi hΥ hF hψ.continuousOn hψ.monotoneOn
    hθ_usc hφ_lsc hgap hcontr hseed hcont_or_reg

/-- Altering-distance specialization of `existsUnique_upsilonFixedPoint_of_psi_theta_phi`: takes
`IsAlteringDistance ψ` directly. Note that `θ 0 = 0` and `φ 0 = 0` are not required. -/
theorem existsUnique_upsilonFixedPoint_of_alteringDistance
    {ι X : Type*} [Fintype ι] [MetricSpace X] [CompleteSpace X] [Preorder X]
    {A : Set ι} {Υ : ι → ι → ι} {F : (ι → X) → X} {ψ θ φ : ℝ → ℝ} {x₀ : ι → X}
    (hΥ : IsPartitionCompatible A Υ)
    (hF : IsPartitionMixedMonotone A F)
    (hψ : IsAlteringDistance ψ)
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : ι → X⦄, PartitionLe A x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    (hseed : PartitionLe A x₀ (upsilonMap Υ F x₀))
    (hcont_or_reg : Continuous F ∨ IsOrderRegular X)
    (hbound : ∀ x y : ι → X, ∃ z : ι → X,
      (PartitionLe A x z ∧ PartitionLe A y z) ∨ (PartitionLe A z x ∧ PartitionLe A z y)) :
    ∃! x : ι → X, IsUpsilonFixedPoint Υ F x :=
  existsUnique_upsilonFixedPoint_of_psi_theta_phi hΥ hF hψ.continuousOn hψ.monotoneOn
    hθ_usc hφ_lsc hgap hcontr hseed hcont_or_reg hbound

/-- Cyclic-shift diagonal fixed point theorem on a complete metric lattice: for `0 < m`, a
mixed monotone `(ψ, θ, φ)`-contraction `F : (Fin (2 * m) → X) → X` with respect to
`evenIndexSet m` admitting a `cyclicShift m`-comparable seed admits a unique `cyclicShift m`-fixed
point, which is a constant tuple `fun _ ↦ u`, and `u : X` is the unique diagonal solution of
`F (fun _ ↦ v) = v`. -/
theorem existsUnique_diag_fixedPoint_cyclicShift
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Lattice X]
    {m : ℕ} (hm : 0 < m)
    {F : (Fin (2 * m) → X) → X} {ψ θ φ : ℝ → ℝ} {x₀ : Fin (2 * m) → X}
    (hF : IsPartitionMixedMonotone (evenIndexSet m) F)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0))
    (hφ_lsc : LowerSemicontinuousOn φ (Set.Ici 0))
    (hgap : ∀ t > 0, 0 < ψ t - θ t + φ t)
    (hcontr : ∀ ⦃x y : Fin (2 * m) → X⦄, PartitionLe (evenIndexSet m) x y →
      ψ (dist (F x) (F y)) ≤ θ (dist x y) - φ (dist x y))
    (hseed : PartitionLe (evenIndexSet m) x₀ (upsilonMap (cyclicShift m) F x₀))
    (hcont_or_reg : Continuous F ∨ IsOrderRegular X) :
    ∃ u : X,
      (∀ x : Fin (2 * m) → X, IsUpsilonFixedPoint (cyclicShift m) F x ↔ x = fun _ ↦ u) ∧
        (∀ v : X, F (fun _ ↦ v) = v ↔ v = u) := by
  obtain ⟨xstar, hxstar, hxstar_uniq⟩ :=
    existsUnique_upsilonFixedPoint_of_psi_theta_phi (isPartitionCompatible_cyclicShift m)
      hF hψ_cont hψ_mono hθ_usc hφ_lsc hgap hcontr hseed hcont_or_reg
      fun x y ↦ let ⟨z, hxz, hyz⟩ := exists_partitionLe_upperBound (evenIndexSet m) x y
        ⟨z, Or.inl ⟨hxz, hyz⟩⟩
  let i₀ : Fin (2 * m) := ⟨0, Nat.mul_pos (by decide) hm⟩
  have : Nonempty (Fin (2 * m)) := ⟨i₀⟩
  let u : X := xstar i₀
  have hxstar_const : xstar = fun _ ↦ u :=
    funext fun j ↦ eq_of_isUpsilonFixedPoint_cyclicShift_unique hxstar hxstar_uniq j i₀
  have hfix :
      ∀ x : Fin (2 * m) → X, IsUpsilonFixedPoint (cyclicShift m) F x ↔ x = fun _ ↦ u :=
    fun x ↦ ⟨fun hx ↦ (hxstar_uniq x hx).trans hxstar_const,
      fun hx ↦ hx ▸ hxstar_const ▸ hxstar⟩
  refine ⟨u, hfix, fun v ↦ ?_⟩
  rw [← isUpsilonFixedPoint_const_iff (Υ := cyclicShift m) (F := F), hfix]
  exact ⟨fun hv ↦ congrFun hv i₀, fun hv ↦ hv ▸ rfl⟩

end MainTheorems

section WitnessesAndSharpness

private lemma log_one_add_max_zero_mono : Monotone (fun u : ℝ ↦ Real.log (1 + max u 0)) := by
  intro a b hab
  have ha : 0 < 1 + max a 0 := by linarith [le_max_right a 0]
  exact Real.log_le_log ha (by linarith [max_le_max_right (0 : ℝ) hab])

private lemma log_one_add_max_zero_sub_le {a b : ℝ} (hab : a ≤ b) :
    Real.log (1 + max b 0) - Real.log (1 + max a 0) ≤ Real.log (1 + (b - a)) := by
  have ha1 : 1 ≤ 1 + max a 0 := by linarith [le_max_right a 0]
  have ha : 0 < 1 + max a 0 := by linarith
  have hb : 0 < 1 + max b 0 := by linarith [le_max_right b 0]
  have hmax_le : max b 0 - max a 0 ≤ b - a := by
    rcases le_total a 0 with ha0 | ha0 <;> rcases le_total b 0 with hb0 | hb0
    · simp only [max_eq_right ha0, max_eq_right hb0]; linarith
    · simp only [max_eq_right ha0, max_eq_left hb0]; linarith
    · simp only [max_eq_left ha0, max_eq_right hb0]; linarith
    · simp only [max_eq_left ha0, max_eq_left hb0]; linarith
  have hdiv_le : (1 + max b 0) / (1 + max a 0) ≤ 1 + (b - a) := by
    rw [div_le_iff₀ ha]
    nlinarith
  rw [← Real.log_div hb.ne' ha.ne']
  exact Real.log_le_log (div_pos hb ha) hdiv_le

/-- Concrete non-degenerate intended-domain witness on `Fin 2 → ℝ` with `ψ = id`,
`θ t = Real.log (1 + t)`, `φ = 0`, and the nonlinear mixed-monotone operator
`F x = (1 / 2) * log (1 + max (x 0) 0) - (1 / 2) * log (1 + max (x 1) 0) + 1`, satisfying every
hypothesis of the altering-distance and cyclic-shift theorems with a non-fixed seed and admitting
a unique `cyclicShift 1`-fixed point and unique diagonal fixed point. -/
private theorem exists_upsilonFixedPoint_log_contraction_witness :
    let F : (Fin (2 * 1) → ℝ) → ℝ := fun x ↦
      (1 / 2) * Real.log (1 + max (x 0) 0) - (1 / 2) * Real.log (1 + max (x 1) 0) + 1
    let θ : ℝ → ℝ := fun t ↦ Real.log (1 + t)
    let x₀ : Fin (2 * 1) → ℝ := fun i ↦ if i = 0 then 0 else 2
    IsAlteringDistance id ∧
    UpperSemicontinuousOn θ (Set.Ici 0) ∧
    LowerSemicontinuousOn (0 : ℝ → ℝ) (Set.Ici 0) ∧
    (∀ t > 0, 0 < id t - θ t + (0 : ℝ → ℝ) t) ∧
    IsPartitionMixedMonotone (evenIndexSet 1) F ∧
    Continuous F ∧
    (∀ ⦃u v : Fin (2 * 1) → ℝ⦄, PartitionLe (evenIndexSet 1) u v →
      id (dist (F u) (F v)) ≤ θ (dist u v) - (0 : ℝ → ℝ) (dist u v)) ∧
    PartitionLe (evenIndexSet 1) x₀ (upsilonMap (cyclicShift 1) F x₀) ∧
    (∃! x : Fin (2 * 1) → ℝ, IsUpsilonFixedPoint (cyclicShift 1) F x) ∧
    (∃! c : ℝ, F (fun _ ↦ c) = c) := by
  dsimp only
  set F : (Fin (2 * 1) → ℝ) → ℝ := fun x ↦
    (1 / 2) * Real.log (1 + max (x 0) 0) - (1 / 2) * Real.log (1 + max (x 1) 0) + 1
  set θ : ℝ → ℝ := fun t ↦ Real.log (1 + t)
  set x₀ : Fin (2 * 1) → ℝ := fun i ↦ if i = 0 then 0 else 2
  have h0_mem : (0 : Fin (2 * 1)) ∈ evenIndexSet 1 := by
    rw [mem_evenIndexSet_iff, Nat.even_iff]; decide
  have h1_notMem : (1 : Fin (2 * 1)) ∉ evenIndexSet 1 := by
    rw [mem_evenIndexSet_iff, Nat.even_iff]; decide
  have hθ_cont : ContinuousOn θ (Set.Ici 0) :=
    (continuousOn_const.add continuousOn_id).log fun t ht ↦ by
      have ht0 : (0 : ℝ) ≤ t := ht
      simp only [Pi.add_apply, id_eq]
      linarith
  have hθ_usc : UpperSemicontinuousOn θ (Set.Ici 0) := hθ_cont.upperSemicontinuousOn
  have hφ_lsc : LowerSemicontinuousOn (0 : ℝ → ℝ) (Set.Ici 0) := lowerSemicontinuousOn_const
  have hgap : ∀ t > 0, 0 < id t - θ t + (0 : ℝ → ℝ) t := fun t ht ↦ by
    have hlt := Real.log_lt_sub_one_of_pos (show 0 < 1 + t by linarith) (by linarith)
    simp only [id_eq, Pi.zero_apply, add_zero, θ]
    linarith
  have hF_mm : IsPartitionMixedMonotone (evenIndexSet 1) F := by
    intro u v huv
    have h0 : u 0 ≤ v 0 := huv.le_of_mem h0_mem
    have h1 : v 1 ≤ u 1 := huv.ge_of_notMem h1_notMem
    dsimp only [F]
    linarith [log_one_add_max_zero_mono h0, log_one_add_max_zero_mono h1]
  have hF_cont : Continuous F := by
    have hterm : ∀ i : Fin (2 * 1), Continuous (fun x : Fin (2 * 1) → ℝ ↦
        (1 / 2 : ℝ) * Real.log (1 + max (x i) 0)) := fun i ↦
      continuous_const.mul ((continuous_const.add ((continuous_apply i).max continuous_const)).log
        fun x ↦ by linarith [le_max_right (x i) 0])
    exact ((hterm 0).sub (hterm 1)).add continuous_const
  have hcontr : ∀ ⦃u v : Fin (2 * 1) → ℝ⦄, PartitionLe (evenIndexSet 1) u v →
      id (dist (F u) (F v)) ≤ θ (dist u v) - (0 : ℝ → ℝ) (dist u v) := by
    intro u v huv
    have h0 : u 0 ≤ v 0 := huv.le_of_mem h0_mem
    have h1 : v 1 ≤ u 1 := huv.ge_of_notMem h1_notMem
    have hF_le : F u ≤ F v := hF_mm huv
    have hdist_eq : dist (F u) (F v) = F v - F u := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      ring
    have hd0 : v 0 - u 0 ≤ dist u v := by
      have := dist_le_pi_dist u v 0
      rw [Real.dist_eq, abs_of_nonpos (by linarith)] at this
      linarith
    have hd1 : u 1 - v 1 ≤ dist u v := by
      have := dist_le_pi_dist u v 1
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at this
      linarith
    have hlog0 : Real.log (1 + max (v 0) 0) - Real.log (1 + max (u 0) 0) ≤ θ (dist u v) :=
      (log_one_add_max_zero_sub_le h0).trans
        (Real.log_le_log (by linarith) (by linarith))
    have hlog1 : Real.log (1 + max (u 1) 0) - Real.log (1 + max (v 1) 0) ≤ θ (dist u v) :=
      (log_one_add_max_zero_sub_le h1).trans
        (Real.log_le_log (by linarith) (by linarith))
    simp only [id_eq, Pi.zero_apply, sub_zero, hdist_eq, F]
    linarith
  have hseed : PartitionLe (evenIndexSet 1) x₀ (upsilonMap (cyclicShift 1) F x₀) := by
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have hcs11 : cyclicShift 1 1 1 = 0 := Fin.ext (by simp [cyclicShift_val])
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · change x₀ 0 ≤ upsilonMap (cyclicShift 1) F x₀ 0
        have hval : upsilonMap (cyclicShift 1) F x₀ 0 = 1 - (1 / 2) * Real.log 3 := by
          simp only [upsilonMap_apply, F, Function.comp_apply, cyclicShift_zero, x₀]
          norm_num
          ring
        rw [hval]
        simp only [x₀, ↓reduceIte]
        linarith
      · exact absurd hi h1_notMem
    · fin_cases i
      · exact absurd h0_mem hi
      · change upsilonMap (cyclicShift 1) F x₀ 1 ≤ x₀ 1
        have hval : upsilonMap (cyclicShift 1) F x₀ 1 = (1 / 2) * Real.log 3 + 1 := by
          simp only [upsilonMap_apply, F, Function.comp_apply, cyclicShift_apply_zero, hcs11, x₀]
          norm_num
        rw [hval]
        simp only [x₀]
        norm_num
        linarith
  have huniq_ups : ∃! x : Fin (2 * 1) → ℝ, IsUpsilonFixedPoint (cyclicShift 1) F x :=
    existsUnique_upsilonFixedPoint_of_alteringDistance (isPartitionCompatible_cyclicShift 1)
      hF_mm isAlteringDistance_id hθ_usc hφ_lsc hgap hcontr hseed (Or.inl hF_cont)
      fun u v ↦ let ⟨z, huz, hvz⟩ := exists_partitionLe_upperBound (evenIndexSet 1) u v
        ⟨z, Or.inl ⟨huz, hvz⟩⟩
  have huniq_diag : ∃! c : ℝ, F (fun _ ↦ c) = c := by
    obtain ⟨u, _, hu⟩ := existsUnique_diag_fixedPoint_cyclicShift Nat.zero_lt_one hF_mm
      isAlteringDistance_id.continuousOn isAlteringDistance_id.monotoneOn
      hθ_usc hφ_lsc hgap hcontr hseed (Or.inl hF_cont)
    exact ⟨u, (hu u).mpr rfl, fun v hv ↦ (hu v).mp hv⟩
  exact ⟨isAlteringDistance_id, hθ_usc, hφ_lsc, hgap, hF_mm, hF_cont, hcontr, hseed,
    huniq_ups, huniq_diag⟩

/-- Sharpness witness for uniqueness: on the closed anti-diagonal subspace
`X = {p : Fin 2 → ℝ // p 0 + p 1 = 0}` with its canonical complete metric and induced partial
order (where distinct points are incomparable), the coordinate projection `F u = u 0` satisfies
all existence hypotheses with `ψ = id`, `θ t = t / 2`, `φ = 0`, and every `x : Fin (2 * 1) → X`
is a `cyclicShift 1`-fixed point (hence a comparable seed), yielding distinct fixed points. -/
theorem exists_nonunique_upsilonFixedPoint_without_common_bound :
    CompleteSpace {p : Fin 2 → ℝ // p 0 + p 1 = 0} ∧
    IsPartitionMixedMonotone (evenIndexSet 1)
      (fun u : Fin (2 * 1) → {p : Fin 2 → ℝ // p 0 + p 1 = 0} ↦ u 0) ∧
    Continuous (fun u : Fin (2 * 1) → {p : Fin 2 → ℝ // p 0 + p 1 = 0} ↦ u 0) ∧
    (∀ ⦃u v : Fin (2 * 1) → {p : Fin 2 → ℝ // p 0 + p 1 = 0}⦄,
      PartitionLe (evenIndexSet 1) u v →
      id (dist (u 0) (v 0)) ≤ (dist u v) / 2 - (0 : ℝ → ℝ) (dist u v)) ∧
    (∀ x : Fin (2 * 1) → {p : Fin 2 → ℝ // p 0 + p 1 = 0},
      IsUpsilonFixedPoint (cyclicShift 1) (fun u ↦ u 0) x) ∧
    (∃ x₁ x₂ : Fin (2 * 1) → {p : Fin 2 → ℝ // p 0 + p 1 = 0},
      x₁ ≠ x₂ ∧
      IsUpsilonFixedPoint (cyclicShift 1) (fun u ↦ u 0) x₁ ∧
      IsUpsilonFixedPoint (cyclicShift 1) (fun u ↦ u 0) x₂) := by
  set X := {p : Fin 2 → ℝ // p 0 + p 1 = 0}
  have hclosed : IsClosed {p : Fin 2 → ℝ | p 0 + p 1 = 0} :=
    isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const
  have hcomp : CompleteSpace X := hclosed.completeSpace_coe
  have hle_eq : ∀ a b : X, a ≤ b → a = b := by
    intro a b hab
    apply Subtype.ext
    funext i
    have h0 : a.val 0 ≤ b.val 0 := hab 0
    have h1 : a.val 1 ≤ b.val 1 := hab 1
    have ha : a.val 0 + a.val 1 = 0 := a.property
    have hb : b.val 0 + b.val 1 = 0 := b.property
    fin_cases i <;> dsimp <;> linarith
  have hple_eq : ∀ u v : Fin (2 * 1) → X, PartitionLe (evenIndexSet 1) u v → u = v := by
    intro u v huv
    funext i
    by_cases hi : i ∈ evenIndexSet 1
    · exact hle_eq _ _ (huv.le_of_mem hi)
    · exact (hle_eq _ _ (huv.ge_of_notMem hi)).symm
  have hfix : ∀ x : Fin (2 * 1) → X, IsUpsilonFixedPoint (cyclicShift 1) (fun u ↦ u 0) x :=
    fun x i ↦ congrArg x (cyclicShift_apply_zero 1 i)
  let p₀ : X := ⟨fun _ ↦ 0, by norm_num⟩
  let p₁ : X := ⟨fun i ↦ if i = 0 then 1 else -1, by norm_num⟩
  refine ⟨hcomp, ?_, continuous_apply 0, ?_, hfix, fun _ ↦ p₀, fun _ ↦ p₁, ?_, hfix _, hfix _⟩
  · intro u v huv
    rw [hple_eq u v huv]
  · intro u v huv
    rw [hple_eq u v huv]
    simp
  · intro heq
    have h0 : (p₀ : Fin 2 → ℝ) 0 = (p₁ : Fin 2 → ℝ) 0 :=
      congrArg (fun f ↦ (f 0).val 0) heq
    norm_num [p₀, p₁] at h0

/-- Sharpness witness for the strict positive gap `ψ t - θ t + φ t > 0`: on `ℝ` with `ψ = θ = id`
and `φ = 0` (so `ψ t - θ t + φ t = 0`), the translation `F x = x 0 + 1` on `Fin 1 → ℝ` satisfies
mixed monotonicity, continuity, the contraction inequality, and the comparable-seed condition,
yet admits no `Υ`-fixed point. -/
theorem exists_no_upsilonFixedPoint_when_gap_zero :
    IsPartitionCompatible (Set.univ : Set (Fin 1)) (fun _ ↦ id) ∧
    IsPartitionMixedMonotone (Set.univ : Set (Fin 1)) (fun x : Fin 1 → ℝ ↦ x 0 + 1) ∧
    Continuous (fun x : Fin 1 → ℝ ↦ x 0 + 1) ∧
    IsAlteringDistance id ∧
    UpperSemicontinuousOn id (Set.Ici 0) ∧
    LowerSemicontinuousOn (0 : ℝ → ℝ) (Set.Ici 0) ∧
    (∀ ⦃u v : Fin 1 → ℝ⦄, PartitionLe Set.univ u v →
      id (dist (u 0 + 1) (v 0 + 1)) ≤ id (dist u v) - (0 : ℝ → ℝ) (dist u v)) ∧
    PartitionLe (Set.univ : Set (Fin 1)) (fun _ : Fin 1 ↦ (0 : ℝ))
      (upsilonMap (fun _ ↦ id) (fun x : Fin 1 → ℝ ↦ x 0 + 1) (fun _ ↦ (0 : ℝ))) ∧
    ∀ x : Fin 1 → ℝ,
      ¬ IsUpsilonFixedPoint (fun _ ↦ id) (fun x : Fin 1 → ℝ ↦ x 0 + 1) x := by
  refine ⟨fun _ ↦ ⟨fun _ ↦ ⟨fun _ _ ↦ trivial, fun _ hi ↦ absurd trivial hi⟩,
      fun hi ↦ absurd trivial hi⟩,
    fun u v huv ↦ by linarith [huv.le_of_mem (Set.mem_univ (0 : Fin 1))],
    (continuous_apply 0).add continuous_const, isAlteringDistance_id,
    continuousOn_id.upperSemicontinuousOn, lowerSemicontinuousOn_const, ?_, ?_, ?_⟩
  · intro u v _
    simp only [id_eq, Pi.zero_apply, sub_zero, Real.dist_eq, add_sub_add_right_eq_sub]
    exact dist_le_pi_dist u v 0
  · refine ⟨fun i _ ↦ ?_, fun _ hi ↦ absurd trivial hi⟩
    fin_cases i
    simp [upsilonMap_apply]
  · intro x hx
    have h0 := hx 0
    simp only [Function.comp_apply, id_eq] at h0
    linarith

end WitnessesAndSharpness

end PaperLib.MultidimensionalFixedPoint
