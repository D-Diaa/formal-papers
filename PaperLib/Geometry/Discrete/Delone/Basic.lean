module

public import PaperLib.Geometry.SpherePacking.ContactNumber
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Delone Sets, Clusters, Cluster Groups, and Volume-Packing Bounds

Foundational metric, normed-space, and Euclidean theory of `(r, R)`-Delone sets, exact Delone
parameters, volume-packing finiteness and cardinality bounds, `ρ`-clusters, symmetry and cluster
stabilizer groups, cluster equivalence, `ρ`-cluster isometricity, regular Delone systems, affine
full-dimensionality and rigidity of `2R`-clusters, and prime-factor multiplicity bounds `Ω(G)`
for finite cluster groups.

## Main declarations

- `PaperLib.EuclideanGeometry.IsDeloneSet`,
  `PaperLib.EuclideanGeometry.isDeloneSet_iff_isSpherePacking`,
  `PaperLib.EuclideanGeometry.IsExactDeloneParams`, `PaperLib.EuclideanGeometry.intGridDelone`,
  `PaperLib.EuclideanGeometry.isExactDeloneParams_intGridDelone`
- `PaperLib.EuclideanGeometry.IsSpherePacking.finite_and_ncard_inter_closedBall_le`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.finite_inter_closedBall`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.exists_ne_mem_closedBall_add_smul`
- `PaperLib.EuclideanGeometry.deloneCluster`, `PaperLib.EuclideanGeometry.deloneSymmetryGroup`,
  `PaperLib.EuclideanGeometry.deloneClusterGroup`,
  `PaperLib.EuclideanGeometry.deloneClusterGroup_antitone`,
  `PaperLib.EuclideanGeometry.AreEquivalentClusters`,
  `PaperLib.EuclideanGeometry.AreEquivalentClusters.mulEquivDeloneClusterGroup`,
  `PaperLib.EuclideanGeometry.IsClusterIsometric`,
  `PaperLib.EuclideanGeometry.IsRegularSystem`
- `PaperLib.EuclideanGeometry.affineRank`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.affineSpan_deloneCluster_eq_top`,
  `PaperLib.EuclideanGeometry.isometryEquiv_eq_of_eqOn_affineSpan_eq_top`,
  `PaperLib.EuclideanGeometry.finite_and_natCard_le_pow_of_mapsTo_affineSpan_eq_top`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.finite_deloneClusterGroup_of_two_mul_R_le`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.natCard_deloneClusterGroup_le_pow`
- `PaperLib.EuclideanGeometry.groupPrimeFactorCount`,
  `PaperLib.EuclideanGeometry.deloneClusterOmega`,
  `PaperLib.EuclideanGeometry.two_pow_groupPrimeFactorCount_le`,
  `PaperLib.EuclideanGeometry.groupPrimeFactorCount_add_one_le_logb_two`,
  `PaperLib.EuclideanGeometry.groupPrimeFactorCount_le_of_le`,
  `PaperLib.EuclideanGeometry.groupPrimeFactorCount_lt_of_lt`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.deloneClusterOmega_antitone`,
  `PaperLib.EuclideanGeometry.isRegularSystem_intGridDelone`,
  `PaperLib.EuclideanGeometry.not_isDeloneSet_empty`,
  `PaperLib.EuclideanGeometry.not_isDeloneSet_singleton`

## References

- N. P. Dolbilin, J. C. Lagarias, and M. Senechal, *Multiregular Point Systems*, Discrete Comput.
  Geom. 20 (1998), 477–498. DOI: 10.1007/pl00009397.
- J. C. Lagarias, *Geometric Models for Quasicrystals I. Delone Sets of Finite Type*, Discrete
  Comput. Geom. 21 (1999), 161–191. DOI: 10.1007/pl00009413.
- I. A. Baburin, M. Bouniaev, N. Dolbilin, N. Yu. Erokhovets, A. Garber, S. V. Krivovichev, and
  E. Schulte, *On the origin of crystallinity: a lower bound for the regularity radius of Delone
  sets*, Acta Crystallogr. Sect. A 74 (2018), 616–629. DOI: 10.1107/s2053273318012135.
-/

public section

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry
open scoped ENNReal

/-! ### Delone sets and exact Delone parameters -/

section MetricDelone

variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']

/-- A subset `X` of a pseudo-metric space `E` is an `(r, R)`-Delone set if `0 < r ≤ R`, every open
ball of radius `r` contains at most one point of `X`, and every closed ball of radius `R` contains
at least one point of `X`. -/
def IsDeloneSet (r R : ℝ) (X : Set E) : Prop :=
  0 < r ∧ r ≤ R ∧ (∀ y : E, (X ∩ Metric.ball y r).Subsingleton) ∧
    ∀ y : E, (X ∩ Metric.closedBall y R).Nonempty

theorem isDeloneSet_def (r R : ℝ) (X : Set E) :
    IsDeloneSet r R X =
      (0 < r ∧ r ≤ R ∧ (∀ y : E, (X ∩ Metric.ball y r).Subsingleton) ∧
        ∀ y : E, (X ∩ Metric.closedBall y R).Nonempty) := by rfl

@[grind =]
theorem isDeloneSet_iff {r R : ℝ} {X : Set E} :
    IsDeloneSet r R X ↔
      0 < r ∧ r ≤ R ∧ (∀ y : E, (X ∩ Metric.ball y r).Subsingleton) ∧
        ∀ y : E, (X ∩ Metric.closedBall y R).Nonempty := Iff.rfl

/-- The packing parameter `r` of an `(r, R)`-Delone set is strictly positive. -/
theorem IsDeloneSet.pos_r {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X) : 0 < r := h.1

/-- An `(r, R)`-Delone set satisfies `r ≤ R`. -/
theorem IsDeloneSet.le_R {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X) : r ≤ R := h.2.1

/-- The covering parameter `R` of an `(r, R)`-Delone set is strictly positive. -/
theorem IsDeloneSet.pos_R {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X) : 0 < R :=
  h.1.trans_le h.2.1

/-- Every open ball of radius `r` meets an `(r, R)`-Delone set in at most one point. -/
theorem IsDeloneSet.inter_ball_subsingleton {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X)
    (y : E) : (X ∩ Metric.ball y r).Subsingleton := h.2.2.1 y

/-- Every closed ball of radius `R` meets an `(r, R)`-Delone set in at least one point. -/
theorem IsDeloneSet.inter_closedBall_nonempty {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X)
    (y : E) : (X ∩ Metric.closedBall y R).Nonempty := h.2.2.2 y

/-- In a nonempty ambient space, every Delone set is nonempty. -/
theorem IsDeloneSet.nonempty [Nonempty E] {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X) :
    X.Nonempty :=
  let ⟨x, hx, _⟩ := h.inter_closedBall_nonempty (Classical.arbitrary E); ⟨x, hx⟩

/-- In a nonempty ambient space, the empty set is never a Delone set. -/
theorem not_isDeloneSet_empty [Nonempty E] (r R : ℝ) : ¬ IsDeloneSet r R (∅ : Set E) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Isometric equivalences preserve `(r, R)`-Delone sets. -/
theorem IsDeloneSet.image_isometryEquiv {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X)
    (g : E ≃ᵢ E') : IsDeloneSet r R (g '' X) := by
  refine ⟨h.pos_r, h.le_R, fun y ↦ ?_, fun y ↦ ?_⟩
  · have heq : g '' X ∩ Metric.ball y r = g '' (X ∩ Metric.ball (g.symm y) r) := by
      rw [Set.image_inter g.injective, g.image_ball, g.apply_symm_apply]
    rw [heq]; exact (h.inter_ball_subsingleton (g.symm y)).image g
  · obtain ⟨x, hxX, hxB⟩ := h.inter_closedBall_nonempty (g.symm y)
    refine ⟨g x, ⟨x, hxX, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, ← g.symm.dist_eq, g.symm_apply_apply]; exact hxB

/-- Parameters `(r, R)` are exact for a Delone set `X` if `IsDeloneSet r R X`, no `r' > r` retains
the open-ball `r'`-packing property, and no `0 < R' < R` retains the closed-ball `R'`-covering
property. -/
def IsExactDeloneParams (r R : ℝ) (X : Set E) : Prop :=
  IsDeloneSet r R X ∧
    (∀ r' : ℝ, r < r' → ¬ ∀ y : E, (X ∩ Metric.ball y r').Subsingleton) ∧
    ∀ R' : ℝ, 0 < R' → R' < R → ¬ ∀ y : E, (X ∩ Metric.closedBall y R').Nonempty

theorem isExactDeloneParams_def (r R : ℝ) (X : Set E) :
    IsExactDeloneParams r R X =
      (IsDeloneSet r R X ∧
        (∀ r' : ℝ, r < r' → ¬ ∀ y : E, (X ∩ Metric.ball y r').Subsingleton) ∧
        ∀ R' : ℝ, 0 < R' → R' < R → ¬ ∀ y : E, (X ∩ Metric.closedBall y R').Nonempty) := by rfl

@[grind =]
theorem isExactDeloneParams_iff {r R : ℝ} {X : Set E} :
    IsExactDeloneParams r R X ↔
      IsDeloneSet r R X ∧
        (∀ r' : ℝ, r < r' → ¬ ∀ y : E, (X ∩ Metric.ball y r').Subsingleton) ∧
        ∀ R' : ℝ, 0 < R' → R' < R → ¬ ∀ y : E, (X ∩ Metric.closedBall y R').Nonempty := Iff.rfl

/-- Exact Delone parameters satisfy `IsDeloneSet`. -/
theorem IsExactDeloneParams.isDeloneSet {r R : ℝ} {X : Set E} (h : IsExactDeloneParams r R X) :
    IsDeloneSet r R X := h.1

/-- Isometric equivalences preserve exact Delone parameters. -/
theorem IsExactDeloneParams.image_isometryEquiv {r R : ℝ} {X : Set E}
    (h : IsExactDeloneParams r R X) (g : E ≃ᵢ E') : IsExactDeloneParams r R (g '' X) := by
  refine ⟨h.1.image_isometryEquiv g, fun r' hr' hsub ↦ h.2.1 r' hr' fun y ↦ ?_,
    fun R' hR'0 hR' hcov ↦ h.2.2 R' hR'0 hR' fun y ↦ ?_⟩
  · have heq : X ∩ Metric.ball y r' = g.symm '' (g '' X ∩ Metric.ball (g y) r') := by
      rw [Set.image_inter g.symm.injective, g.symm.image_ball, g.symm_apply_apply]; ext z; simp
    rw [heq]; exact (hsub (g y)).image g.symm
  · obtain ⟨z, ⟨x, hxX, rfl⟩, hzB⟩ := hcov (g y)
    rw [Metric.mem_closedBall, g.dist_eq] at hzB; exact ⟨x, hxX, hzB⟩
end MetricDelone

section NormedDelone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a real seminormed space, open-ball `r`-subsingleton intersections with `r > 0` are
equivalent to `IsSpherePacking r X`. -/
theorem isSpherePacking_iff_forall_inter_ball_subsingleton {r : ℝ} {X : Set E} :
    IsSpherePacking r X ↔ 0 < r ∧ ∀ y : E, (X ∩ Metric.ball y r).Subsingleton := by
  rw [isSpherePacking_iff]
  refine ⟨fun ⟨hr, hpair⟩ ↦ ⟨hr, fun y x₁ ⟨hx₁X, hx₁B⟩ x₂ ⟨hx₂X, hx₂B⟩ ↦ ?_⟩,
    fun ⟨hr, hsub⟩ ↦ ⟨hr, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩⟩
  · by_contra hne
    have hge := hpair hx₁X hx₂X hne
    rw [Metric.mem_ball] at hx₁B hx₂B
    linarith [dist_triangle_right x₁ x₂ y]
  · by_contra! hlt
    have hm₁ : x₁ ∈ X ∩ Metric.ball (midpoint ℝ x₁ x₂) r := by
      refine ⟨hx₁, ?_⟩
      rw [Metric.mem_ball, dist_comm, dist_midpoint_left]
      norm_num
      linarith
    have hm₂ : x₂ ∈ X ∩ Metric.ball (midpoint ℝ x₁ x₂) r := by
      refine ⟨hx₂, ?_⟩
      rw [Metric.mem_ball, dist_comm, dist_midpoint_right]
      norm_num
      linarith
    exact hne (hsub (midpoint ℝ x₁ x₂) hm₁ hm₂)

/-- On a real seminormed space, `IsDeloneSet r R X` is equivalent to `r ≤ R`, `IsSpherePacking r X`,
and closed-ball `R`-covering. -/
theorem isDeloneSet_iff_isSpherePacking {r R : ℝ} {X : Set E} :
    IsDeloneSet r R X ↔
      r ≤ R ∧ IsSpherePacking r X ∧ ∀ y : E, (X ∩ Metric.closedBall y R).Nonempty := by
  rw [isDeloneSet_iff, isSpherePacking_iff_forall_inter_ball_subsingleton]
  tauto

/-- Every `(r, R)`-Delone set in a real seminormed space is a radius-`r` sphere packing. -/
theorem IsDeloneSet.isSpherePacking {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X) :
    IsSpherePacking r X :=
  (isDeloneSet_iff_isSpherePacking.mp h).2.1

/-- Distinct points of an `(r, R)`-Delone set in a real seminormed space lie at distance at least
`2 * r`. -/
theorem IsDeloneSet.dist_ge {r R : ℝ} {X : Set E} (h : IsDeloneSet r R X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : 2 * r ≤ dist x y :=
  h.isSpherePacking.dist_le hx hy hxy

/-- Distinct points of a Delone set with exact parameters `(r, R)` in a real seminormed space lie
at distance at least `2 * r`. -/
theorem IsExactDeloneParams.dist_ge {r R : ℝ} {X : Set E} (h : IsExactDeloneParams r R X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : 2 * r ≤ dist x y :=
  h.isDeloneSet.dist_ge hx hy hxy

end NormedDelone

/-! ### Volume-packing finiteness and cardinality bounds -/

section VolumePacking

/-- In `ℝ^d`, a radius-`r` sphere packing intersects every closed ball of radius `ρ ≥ 0` in a
finite set of cardinality at most `(ρ / r + 1) ^ d`. -/
theorem IsSpherePacking.finite_and_ncard_inter_closedBall_le {d : ℕ} {r : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsSpherePacking r X)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (X ∩ Metric.closedBall x ρ).Finite ∧
      ((X ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ (ρ / r + 1) ^ d := by
  have hr : 0 < r := hX.pos
  have hcard_bound : ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
      (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∩ Metric.closedBall x ρ →
      (F.card : ℝ) ≤ (ρ / r + 1) ^ d := by
    intro F hF
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
      have hle : F.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
      simpa using (Nat.cast_le (α := ℝ).mpr hle)
    · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      have hdisj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
          (fun y ↦ Metric.ball y r) :=
        fun y₁ hy₁ y₂ hy₂ hne ↦ Metric.ball_disjoint_ball (by
          linarith [hX.dist_le (hF hy₁).1 (hF hy₂).1 hne])
      have hsub : (⋃ y ∈ F, Metric.ball y r) ⊆ Metric.closedBall x (ρ + r) := by
        intro z hz
        rcases Set.mem_iUnion₂.mp hz with ⟨y, hyF, hzy⟩
        rw [Metric.mem_closedBall]
        have hyx : dist y x ≤ ρ := Metric.mem_closedBall.mp (hF hyF).2
        have hzy' : dist z y < r := Metric.mem_ball.mp hzy
        linarith [dist_triangle z y x]
      have hvol : ∑ y ∈ F, MeasureTheory.volume (Metric.ball y r) ≤
          MeasureTheory.volume (Metric.closedBall x (ρ + r)) := by
        rw [← MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
        exact MeasureTheory.measure_mono hsub
      let c : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
      have hc : 0 < c := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
        (Real.Gamma_pos_of_pos (by positivity))
      have hball : ∀ y : EuclideanSpace ℝ (Fin d),
          MeasureTheory.volume (Metric.ball y r) = ENNReal.ofReal (r ^ d * c) := fun y ↦ by
        rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr.le,
          ← ENNReal.ofReal_mul (by positivity)]
      have hcball : MeasureTheory.volume (Metric.closedBall x (ρ + r)) =
          ENNReal.ofReal ((ρ + r) ^ d * c) := by
        rw [EuclideanSpace.volume_closedBall, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      simp_rw [hball, hcball, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
      have hreal : (F.card : ℝ) * (r ^ d * c) ≤ (ρ + r) ^ d * c :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
      have hrd : (F.card : ℝ) * r ^ d ≤ (ρ + r) ^ d :=
        le_of_mul_le_mul_right (by linarith) hc
      have hdiv : (F.card : ℝ) ≤ (ρ + r) ^ d / r ^ d :=
        (le_div_iff₀ (pow_pos hr d)).mpr hrd
      refine hdiv.trans_eq ?_
      rw [← div_pow, add_div, div_self hr.ne']
  have hfin : (X ∩ Metric.closedBall x ρ).Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (⌊(ρ / r + 1) ^ d⌋₊ + 1)
    have hle : F.card ≤ ⌊(ρ / r + 1) ^ d⌋₊ :=
      Nat.le_floor (hcard_bound F hFsub)
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact hcard_bound hfin.toFinset (by rw [hfin.coe_toFinset])

/-- Every closed ball in `ℝ^d` (of any real radius `ρ`) meets an `(r, R)`-Delone set in a finite
set. -/
theorem IsDeloneSet.finite_inter_closedBall {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    (X ∩ Metric.closedBall x ρ).Finite := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · rw [Metric.closedBall_eq_empty.mpr hρ, Set.inter_empty]
    exact Set.finite_empty
  · exact (IsSpherePacking.finite_and_ncard_inter_closedBall_le hX.isSpherePacking x hρ).1

/-- For `d ≥ 1`, no singleton in `ℝ^d` is a Delone set. -/
theorem not_isDeloneSet_singleton {d : ℕ} (hd : 1 ≤ d) (r R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ¬ IsDeloneSet r R ({x} : Set (EuclideanSpace ℝ (Fin d))) := by
  intro h
  let i₀ : Fin d := ⟨0, hd⟩
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let y : EuclideanSpace ℝ (Fin d) := x + (R + 1) • u
  obtain ⟨z, hz_eq, hz_ball⟩ := h.inter_closedBall_nonempty y
  rw [Set.mem_singleton_iff.mp hz_eq, Metric.mem_closedBall, dist_eq_norm] at hz_ball
  have hsub : x - y = -((R + 1) • u) := by simp [y]
  have hR : 0 < R + 1 := by linarith [h.pos_R]
  have hu_norm : ‖u‖ = 1 := by simp [u]
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one] at hz_ball
  linarith

/-- For any `(r, R)`-Delone set `X ⊆ ℝ^d`, point `x ∈ ℝ^d`, and unit vector `u`, the closed ball
`Metric.closedBall (x + R • u) R` contains a point of `X` distinct from `x`. -/
theorem IsDeloneSet.exists_ne_mem_closedBall_add_smul {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    (x : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ z ∈ X, z ≠ x ∧ z ∈ Metric.closedBall (x + R • u) R := by
  have hR : 0 < R := hX.pos_R
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ x + (R + 1 / ((n : ℝ) + 1)) • u
  choose z hzX hzy using fun n ↦ hX.inter_closedBall_nonempty (y n)
  have hzx_le : ∀ n, z n ∈ X ∩ Metric.closedBall x (2 * R + 1) := fun n ↦ by
    refine ⟨hzX n, Metric.mem_closedBall.mpr ?_⟩
    have hd1 : dist (z n) (y n) ≤ R := Metric.mem_closedBall.mp (hzy n)
    have _hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have _hcast : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hd2 : dist (y n) x = R + 1 / ((n : ℝ) + 1) := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by positivity)]
    linarith [dist_triangle (z n) (y n) x]
  have hzx_ne : ∀ n, z n ≠ x := fun n h_eq ↦ by
    have hd1 : dist x (y n) ≤ R := h_eq ▸ Metric.mem_closedBall.mp (hzy n)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hd2 : dist x (y n) = R + 1 / ((n : ℝ) + 1) := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by positivity)]
    linarith
  have hfin_sub : Finite ↥(X ∩ Metric.closedBall x (2 * R + 1)) :=
    (hX.finite_inter_closedBall x (2 * R + 1)).to_subtype
  obtain ⟨w, hw_inf⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ ↦ (⟨z n, hzx_le n⟩ : ↥(X ∩ Metric.closedBall x (2 * R + 1))))
  have hw_set_inf : { n : ℕ | z n = w.1 }.Infinite := by
    have hpre : (fun n : ℕ ↦ (⟨z n, hzx_le n⟩ : ↥(X ∩ Metric.closedBall x (2 * R + 1)))) ⁻¹' {w} =
        { n : ℕ | z n = w.1 } := by
      ext n
      simp [Subtype.ext_iff]
    exact hpre ▸ Set.infinite_coe_iff.mp hw_inf
  obtain ⟨n₀, hn₀⟩ := hw_set_inf.nonempty
  refine ⟨w.1, w.2.1, hn₀ ▸ hzx_ne n₀, Metric.mem_closedBall.mpr ?_⟩
  by_contra! hgt
  set δ : ℝ := dist w.1 (x + R • u) - R
  have hδ : 0 < δ := sub_pos.mpr hgt
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hex_ge : ∃ n, N ≤ n ∧ z n = w.1 := by
    by_contra! hlt
    exact hw_set_inf ((Finset.finite_toSet (Finset.range N)).subset
      fun n hn ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (by
        by_contra hge
        exact hlt n (Nat.le_of_not_lt hge) hn)))
  obtain ⟨n, hnN, hzn⟩ := hex_ge
  have hn_lt : 1 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hN' : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ n + 1)
    nlinarith
  have hd_yn : dist (y n) (x + R • u) = 1 / ((n : ℝ) + 1) := by
    rw [dist_eq_norm]
    have hsub : y n - (x + R • u) = (1 / ((n : ℝ) + 1)) • u := by
      simp [y, add_smul]
    rw [hsub, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
  have hd_zn : dist w.1 (y n) ≤ R := hzn ▸ Metric.mem_closedBall.mp (hzy n)
  linarith [dist_triangle w.1 (y n) (x + R • u)]

end VolumePacking

/-! ### Clusters, symmetry groups, cluster groups, and regularity -/

section ClustersAndGroups

variable {E : Type*} [PseudoMetricSpace E]

/-- The `ρ`-cluster of `X` centered at `x`: `X ∩ Metric.closedBall x ρ`. -/
def deloneCluster (X : Set E) (x : E) (ρ : ℝ) : Set E := X ∩ Metric.closedBall x ρ

theorem deloneCluster_def (X : Set E) (x : E) (ρ : ℝ) :
    deloneCluster X x ρ = X ∩ Metric.closedBall x ρ := by rfl

@[simp, grind =]
theorem mem_deloneCluster_iff {X : Set E} {x y : E} {ρ : ℝ} :
    y ∈ deloneCluster X x ρ ↔ y ∈ X ∧ dist y x ≤ ρ := by
  rw [deloneCluster, Set.mem_inter_iff, Metric.mem_closedBall]

/-- Monotonicity of `deloneCluster` in the radius `ρ`. -/
theorem deloneCluster_mono {X : Set E} {x : E} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    deloneCluster X x ρ₁ ⊆ deloneCluster X x ρ₂ :=
  Set.inter_subset_inter_right X (Metric.closedBall_subset_closedBall hρ)

/-- Intersection identity restricting a larger cluster to a smaller radius. -/
theorem deloneCluster_inter_closedBall {X : Set E} {x : E} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    deloneCluster X x ρ₂ ∩ Metric.closedBall x ρ₁ = deloneCluster X x ρ₁ := by
  rw [deloneCluster, deloneCluster, Set.inter_assoc,
    Set.inter_eq_right.mpr (Metric.closedBall_subset_closedBall hρ)]

/-- If `x ∈ X` and `0 ≤ ρ`, then `x` belongs to `deloneCluster X x ρ`. -/
theorem self_mem_deloneCluster {X : Set E} {x : E} {ρ : ℝ} (hx : x ∈ X) (hρ : 0 ≤ ρ) :
    x ∈ deloneCluster X x ρ :=
  mem_deloneCluster_iff.mpr ⟨hx, by simpa using hρ⟩

/-- The global symmetry group `{ g : E ≃ᵢ E | g '' X = X }` of a point set `X`. -/
def deloneSymmetryGroup (X : Set E) : Subgroup (E ≃ᵢ E) where
  carrier := { g : E ≃ᵢ E | g '' X = X }
  mul_mem' {g₁ g₂} hg₁ hg₂ := by change (g₁ ∘ g₂) '' X = X; rw [Set.image_comp, hg₂, hg₁]
  one_mem' := by change id '' X = X; simp
  inv_mem' {g} hg := by change g.symm '' X = X; nth_rw 1 [← hg]; rw [Set.image_image]; simp

theorem deloneSymmetryGroup_def (X : Set E) :
    (deloneSymmetryGroup X : Set (E ≃ᵢ E)) = { g : E ≃ᵢ E | g '' X = X } := by rfl

@[simp, grind =]
theorem mem_deloneSymmetryGroup_iff {X : Set E} {g : E ≃ᵢ E} :
    g ∈ deloneSymmetryGroup X ↔ g '' X = X := Iff.rfl

/-- A global symmetry maps every cluster `deloneCluster X x ρ` onto `deloneCluster X (g x) ρ`. -/
theorem image_deloneCluster_of_mem_deloneSymmetryGroup {X : Set E} {g : E ≃ᵢ E}
    (hg : g ∈ deloneSymmetryGroup X) (x : E) (ρ : ℝ) :
    g '' deloneCluster X x ρ = deloneCluster X (g x) ρ := by
  rw [deloneCluster, deloneCluster, Set.image_inter g.injective, hg, g.image_closedBall]

/-- The `ρ`-cluster stabilizer subgroup `{ g : E ≃ᵢ E | g x = x ∧ g '' C_x(ρ) = C_x(ρ) }`. -/
def deloneClusterGroup (X : Set E) (x : E) (ρ : ℝ) : Subgroup (E ≃ᵢ E) where
  carrier := { g : E ≃ᵢ E | g x = x ∧ g '' deloneCluster X x ρ = deloneCluster X x ρ }
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨by change g₁ (g₂ x) = x; rw [hg₂.1, hg₁.1],
    by change (g₁ ∘ g₂) '' _ = _; rw [Set.image_comp, hg₂.2, hg₁.2]⟩
  one_mem' := ⟨rfl, by change id '' _ = _; simp⟩
  inv_mem' {g} hg := ⟨g.symm_apply_eq.mpr hg.1.symm,
    by change g.symm '' _ = _; nth_rw 1 [← hg.2]; rw [Set.image_image]; simp⟩

theorem deloneClusterGroup_def (X : Set E) (x : E) (ρ : ℝ) :
    (deloneClusterGroup X x ρ : Set (E ≃ᵢ E)) =
      { g : E ≃ᵢ E | g x = x ∧ g '' deloneCluster X x ρ = deloneCluster X x ρ } := by rfl

@[simp, grind =]
theorem mem_deloneClusterGroup_iff {X : Set E} {x : E} {ρ : ℝ} {g : E ≃ᵢ E} :
    g ∈ deloneClusterGroup X x ρ ↔
      g x = x ∧ g '' deloneCluster X x ρ = deloneCluster X x ρ := Iff.rfl

/-- Every global symmetry of `X` fixing `x` belongs to `deloneClusterGroup X x ρ`. -/
theorem mem_deloneClusterGroup_of_mem_deloneSymmetryGroup {X : Set E} {x : E} {g : E ≃ᵢ E}
    (hg : g ∈ deloneSymmetryGroup X) (hgx : g x = x) (ρ : ℝ) :
    g ∈ deloneClusterGroup X x ρ :=
  ⟨hgx, by rw [image_deloneCluster_of_mem_deloneSymmetryGroup hg x ρ, hgx]⟩

/-- Cluster groups decrease monotonically as the cluster radius increases. -/
theorem deloneClusterGroup_antitone {X : Set E} {x : E} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    deloneClusterGroup X x ρ₂ ≤ deloneClusterGroup X x ρ₁ := by
  rintro g ⟨hgx, hgC⟩
  exact ⟨hgx, by rw [← deloneCluster_inter_closedBall hρ, Set.image_inter g.injective, hgC,
    g.image_closedBall, hgx]⟩

/-- Two `ρ`-clusters centered at `x` and `x'` in `X` are equivalent if an ambient isometric
equivalence sends `x` to `x'` and `deloneCluster X x ρ` onto `deloneCluster X x' ρ`. -/
def AreEquivalentClusters (X : Set E) (x x' : E) (ρ : ℝ) : Prop :=
  ∃ g : E ≃ᵢ E, g x = x' ∧ g '' deloneCluster X x ρ = deloneCluster X x' ρ

theorem areEquivalentClusters_def (X : Set E) (x x' : E) (ρ : ℝ) :
    AreEquivalentClusters X x x' ρ =
      (∃ g : E ≃ᵢ E, g x = x' ∧ g '' deloneCluster X x ρ = deloneCluster X x' ρ) := by rfl

@[grind =]
theorem areEquivalentClusters_iff {X : Set E} {x x' : E} {ρ : ℝ} :
    AreEquivalentClusters X x x' ρ ↔
      ∃ g : E ≃ᵢ E, g x = x' ∧ g '' deloneCluster X x ρ = deloneCluster X x' ρ := Iff.rfl

/-- Reflexivity of `AreEquivalentClusters`. -/
theorem AreEquivalentClusters.refl (X : Set E) (x : E) (ρ : ℝ) :
    AreEquivalentClusters X x x ρ := ⟨1, rfl, by change id '' _ = _; simp⟩

/-- Symmetry of `AreEquivalentClusters`. -/
theorem AreEquivalentClusters.symm {X : Set E} {x x' : E} {ρ : ℝ}
    (h : AreEquivalentClusters X x x' ρ) : AreEquivalentClusters X x' x ρ := by
  rcases h with ⟨g, hgx, hgC⟩
  refine ⟨g⁻¹, by simp [← hgx], ?_⟩
  change g.symm '' deloneCluster X x' ρ = deloneCluster X x ρ; rw [← hgC, Set.image_image]; simp

/-- Transitivity of `AreEquivalentClusters`. -/
theorem AreEquivalentClusters.trans {X : Set E} {x x' x'' : E} {ρ : ℝ}
    (h₁ : AreEquivalentClusters X x x' ρ) (h₂ : AreEquivalentClusters X x' x'' ρ) :
    AreEquivalentClusters X x x'' ρ := by
  rcases h₁ with ⟨g₁, hgx₁, hgC₁⟩; rcases h₂ with ⟨g₂, hgx₂, hgC₂⟩
  exact ⟨g₂ * g₁, by change g₂ (g₁ x) = x''; rw [hgx₁, hgx₂],
    by change (g₂ ∘ g₁) '' _ = _; rw [Set.image_comp, hgC₁, hgC₂]⟩

/-- Downward monotonicity of `AreEquivalentClusters` in the radius `ρ`. -/
theorem AreEquivalentClusters.of_le {X : Set E} {x x' : E} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (h : AreEquivalentClusters X x x' ρ₂) : AreEquivalentClusters X x x' ρ₁ := by
  rcases h with ⟨g, hgx, hgC⟩
  exact ⟨g, hgx, by rw [← deloneCluster_inter_closedBall hρ, ← deloneCluster_inter_closedBall hρ,
    Set.image_inter g.injective, hgC, g.image_closedBall, hgx]⟩

/-- Equivalent `ρ`-clusters have canonically isomorphic cluster groups via conjugation. -/
noncomputable def AreEquivalentClusters.mulEquivDeloneClusterGroup {X : Set E} {x x' : E}
    {ρ : ℝ} (h : AreEquivalentClusters X x x' ρ) :
    deloneClusterGroup X x ρ ≃* deloneClusterGroup X x' ρ := by
  have hconj : ∀ {a b : E} {f k : E ≃ᵢ E},
      f a = b → f '' deloneCluster X a ρ = deloneCluster X b ρ →
      k ∈ deloneClusterGroup X a ρ → f * k * f⁻¹ ∈ deloneClusterGroup X b ρ := by
    intro a b f k hfa hfC hk
    refine ⟨by change f (k (f.symm b)) = b; rw [← hfa, f.symm_apply_apply, hk.1], ?_⟩
    change (f ∘ k ∘ f.symm) '' deloneCluster X b ρ = deloneCluster X b ρ
    have hsymm : f.symm '' deloneCluster X b ρ = deloneCluster X a ρ := by
      rw [← hfC, Set.image_image]; simp
    rw [Set.image_comp, Set.image_comp, hsymm, hk.2, hfC]
  let g : E ≃ᵢ E := h.choose
  have hgx : g x = x' := h.choose_spec.1
  have hgC : g '' deloneCluster X x ρ = deloneCluster X x' ρ := h.choose_spec.2
  have hgx' : g⁻¹ x' = x := by simp [← hgx]
  have hgC' : (g⁻¹ : E ≃ᵢ E) '' deloneCluster X x' ρ = deloneCluster X x ρ := by
    change g.symm '' _ = _; rw [← hgC, Set.image_image]; simp
  exact
    { toFun := fun k ↦ ⟨g * k.1 * g⁻¹, hconj hgx hgC k.2⟩
      invFun := fun k ↦ ⟨g⁻¹ * k.1 * (g⁻¹)⁻¹, hconj hgx' hgC' k.2⟩
      left_inv := fun k ↦ Subtype.ext (by group)
      right_inv := fun k ↦ Subtype.ext (by group)
      map_mul' := fun k₁ k₂ ↦ Subtype.ext (by
        change g * (k₁.1 * k₂.1) * g⁻¹ = (g * k₁.1 * g⁻¹) * (g * k₂.1 * g⁻¹); group) }

@[simp, grind =]
theorem AreEquivalentClusters.coe_mulEquivDeloneClusterGroup_apply {X : Set E} {x x' : E} {ρ : ℝ}
    (h : AreEquivalentClusters X x x' ρ) (k : deloneClusterGroup X x ρ) :
    ((h.mulEquivDeloneClusterGroup k : deloneClusterGroup X x' ρ) : E ≃ᵢ E) =
      (areEquivalentClusters_iff.mp h).choose * k.1 *
        (areEquivalentClusters_iff.mp h).choose⁻¹ := by rfl

/-- Equivalent `ρ`-clusters have cluster groups of equal `Nat.card`. -/
theorem AreEquivalentClusters.natCard_deloneClusterGroup_eq {X : Set E} {x x' : E} {ρ : ℝ}
    (h : AreEquivalentClusters X x x' ρ) :
    Nat.card (deloneClusterGroup X x ρ) = Nat.card (deloneClusterGroup X x' ρ) :=
  Nat.card_congr h.mulEquivDeloneClusterGroup.toEquiv

/-- A set `X` is `ρ`-cluster-isometric if all pairs of points in `X` have equivalent `ρ`-clusters.
-/
def IsClusterIsometric (X : Set E) (ρ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, AreEquivalentClusters X x x' ρ

theorem isClusterIsometric_def (X : Set E) (ρ : ℝ) :
    IsClusterIsometric X ρ = (∀ x ∈ X, ∀ x' ∈ X, AreEquivalentClusters X x x' ρ) := by rfl

@[grind =]
theorem isClusterIsometric_iff {X : Set E} {ρ : ℝ} :
    IsClusterIsometric X ρ ↔ ∀ x ∈ X, ∀ x' ∈ X, AreEquivalentClusters X x x' ρ := Iff.rfl

/-- Downward monotonicity of `IsClusterIsometric` in the radius `ρ`. -/
theorem IsClusterIsometric.of_le {X : Set E} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (h : IsClusterIsometric X ρ₂) : IsClusterIsometric X ρ₁ :=
  fun x hx x' hx' ↦ (h x hx x' hx').of_le hρ

/-- Isometric equivalences preserve `IsClusterIsometric`. -/
theorem IsClusterIsometric.image_isometryEquiv {E' : Type*} [PseudoMetricSpace E']
    {X : Set E} {ρ : ℝ} (h : IsClusterIsometric X ρ) (f : E ≃ᵢ E') :
    IsClusterIsometric (f '' X) ρ := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  obtain ⟨g, hgx, hgC⟩ := h x hx x' hx'
  refine ⟨(f.symm.trans g).trans f, by simp [hgx], ?_⟩
  have hcl : ∀ a : E, deloneCluster (f '' X) (f a) ρ = f '' deloneCluster X a ρ := fun a ↦ by
    rw [deloneCluster, deloneCluster, Set.image_inter f.injective, f.image_closedBall]
  rw [hcl, hcl]
  change (f ∘ g ∘ f.symm) '' (f '' deloneCluster X x ρ) = f '' deloneCluster X x' ρ
  have hsymm : f.symm '' (f '' deloneCluster X x ρ) = deloneCluster X x ρ := by
    rw [Set.image_image]; simp
  rw [Set.image_comp, Set.image_comp, hsymm, hgC]

/-- A set `X` is a regular system if `deloneSymmetryGroup X` acts transitively on `X`. -/
def IsRegularSystem (X : Set E) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∃ g ∈ deloneSymmetryGroup X, g x = x'

theorem isRegularSystem_def (X : Set E) :
    IsRegularSystem X = (∀ x ∈ X, ∀ x' ∈ X, ∃ g ∈ deloneSymmetryGroup X, g x = x') := by rfl

@[grind =]
theorem isRegularSystem_iff {X : Set E} :
    IsRegularSystem X ↔ ∀ x ∈ X, ∀ x' ∈ X, ∃ g ∈ deloneSymmetryGroup X, g x = x' := Iff.rfl

/-- Every regular system is `ρ`-cluster-isometric at every radius `ρ : ℝ`. -/
theorem IsRegularSystem.isClusterIsometric {X : Set E} (h : IsRegularSystem X) (ρ : ℝ) :
    IsClusterIsometric X ρ := fun x hx x' hx' ↦
  let ⟨g, hg, hgx⟩ := h x hx x' hx'
  ⟨g, hgx, hgx ▸ image_deloneCluster_of_mem_deloneSymmetryGroup hg x ρ⟩
end ClustersAndGroups

section NormedClusters

/-- For `0 ≤ ρ < 2 * r` and `x ∈ X` in a real seminormed space, `deloneCluster X x ρ = {x}`. -/
theorem IsDeloneSet.deloneCluster_eq_singleton_of_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {r R ρ : ℝ} {X : Set E} (hX : IsDeloneSet r R X) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 2 * r) {x : E} (hx : x ∈ X) :
    deloneCluster X x ρ = {x} := by
  ext y
  rw [mem_deloneCluster_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyX, _hyd⟩ ↦ ?_, ?_⟩
  · by_contra hne
    linarith [hX.dist_ge hyX hx hne]
  · rintro rfl
    exact ⟨hx, by simpa using hρ0⟩

/-- Every `ρ`-cluster of an `(r, R)`-Delone set in `ℝ^d` is finite. -/
theorem IsDeloneSet.finite_deloneCluster {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    (deloneCluster X x ρ).Finite :=
  hX.finite_inter_closedBall x ρ

end NormedClusters

/-! ### Affine rank, full-dimensionality of `2R`-clusters, and rigidity -/

section AffineRigidity

/-- Affine rank of a subset `M ⊆ ℝ^d`, defined as `Module.finrank ℝ (vectorSpan ℝ M)`. -/
noncomputable def affineRank {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ M)

theorem affineRank_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) :
    affineRank M = Module.finrank ℝ (vectorSpan ℝ M) := by rfl

/-- Monotonicity of `affineRank` under set inclusion. -/
theorem affineRank_mono {d : ℕ} {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))} (h : M₁ ⊆ M₂) :
    affineRank M₁ ≤ affineRank M₂ :=
  Submodule.finrank_mono (vectorSpan_mono ℝ h)

/-- Every subset of `ℝ^d` has affine rank at most `d`. -/
theorem affineRank_le {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) :
    affineRank M ≤ d :=
  (Submodule.finrank_le (vectorSpan ℝ M)).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))

/-- A nonempty subset `M ⊆ ℝ^d` has `affineRank M = d` if and only if `affineSpan ℝ M = ⊤`. -/
theorem affineRank_eq_iff_affineSpan_eq_top {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : M.Nonempty) :
    affineRank M = d ↔ affineSpan ℝ M = ⊤ := by
  rw [affineRank, AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hM]
  refine ⟨fun h ↦ Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm), fun h ↦ ?_⟩
  rw [h, finrank_top, finrank_euclideanSpace_fin]

/-- Isometric equivalences of `ℝ^d` preserve `affineRank`. -/
theorem affineRank_image_isometryEquiv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (M : Set (EuclideanSpace ℝ (Fin d))) :
    affineRank (g '' M) = affineRank M := by
  let e := g.toRealAffineIsometryEquiv
  open scoped Pointwise in
  have hvsub_eq : g '' M -ᵥ g '' M =
      e.linearIsometryEquiv.toLinearEquiv.toLinearMap '' (M -ᵥ M) := by
    ext v
    simp only [Set.mem_vsub, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, rfl⟩
      refine ⟨p₁ -ᵥ p₂, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, ?_⟩
      simpa [e] using e.map_vsub p₁ p₂
    · rintro ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, rfl⟩
      refine ⟨g p₁, ⟨p₁, hp₁, rfl⟩, g p₂, ⟨p₂, hp₂, rfl⟩, ?_⟩
      simpa [e] using (e.map_vsub p₁ p₂).symm
  have hvspan : vectorSpan ℝ (g '' M) =
      (vectorSpan ℝ M).map e.linearIsometryEquiv.toLinearEquiv.toLinearMap := by
    rw [vectorSpan_def, vectorSpan_def, hvsub_eq, LinearMap.map_span]
  rw [affineRank, affineRank, hvspan]
  exact LinearEquiv.finrank_map_eq e.linearIsometryEquiv.toLinearEquiv (vectorSpan ℝ M)

/-- Every `ρ`-cluster of radius `ρ ≥ 2 * R` around a point `x ∈ X` of an `(r, R)`-Delone set in
`ℝ^d` spans the entire affine space `ℝ^d`. -/
theorem IsDeloneSet.affineSpan_deloneCluster_eq_top {d : ℕ} {r R ρ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hρ : 2 * R ≤ ρ) :
    affineSpan ℝ (deloneCluster X x ρ) = ⊤ := by
  have h2R : affineSpan ℝ (deloneCluster X x (2 * R)) = ⊤ := by
    set S := affineSpan ℝ (deloneCluster X x (2 * R))
    have hR : 0 < R := hX.pos_R
    have hx_cl : x ∈ deloneCluster X x (2 * R) := self_mem_deloneCluster hx (by positivity)
    by_contra hS_ne
    have hdir_ne : S.direction ≠ ⊤ := by
      intro hdir
      rw [direction_affineSpan] at hdir
      exact hS_ne
        ((AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
          ⟨x, hx_cl⟩).mpr hdir)
    have horth_ne : S.directionᗮ ≠ ⊥ := by
      rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    let v : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hv_mem : v ∈ S.directionᗮ := S.directionᗮ.smul_mem _ hw_mem
    have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hw_ne
    obtain ⟨z, hzX, hzx_ne, hz_ball⟩ := hX.exists_ne_mem_closedBall_add_smul x hv_norm
    have hz_dist_v : ‖(z - x) - R • v‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
      simpa [sub_add_eq_sub_sub] using hz_ball
    have hRv : ‖R • v‖ = R := by rw [norm_smul, hv_norm, mul_one, Real.norm_of_nonneg hR.le]
    have hz_cl : z ∈ deloneCluster X x (2 * R) := by
      rw [mem_deloneCluster_iff]
      refine ⟨hzX, ?_⟩
      have h1 : ‖z - x‖ ≤ ‖(z - x) - R • v‖ + ‖R • v‖ := by
        simpa [sub_add_cancel] using norm_add_le ((z - x) - R • v) (R • v)
      rw [dist_eq_norm]
      linarith
    have hz_dir : z - x ∈ S.direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hz_cl) (subset_affineSpan ℝ _ hx_cl)
    have hinner : @inner ℝ _ _ (z - x) (R • v) = 0 := by
      rw [inner_smul_right, (S.direction.mem_orthogonal v).mp hv_mem (z - x) hz_dir, mul_zero]
    have hsq := norm_sub_sq_real (z - x) (R • v)
    rw [hinner, hRv] at hsq
    have hle_sq : ‖(z - x) - R • v‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz_dist_v 2
    have hzx0 : ‖z - x‖ = 0 := by nlinarith [norm_nonneg (z - x)]
    exact hzx_ne (sub_eq_zero.mp (norm_eq_zero.mp hzx0))
  exact eq_top_iff.mpr (h2R ▸ affineSpan_mono ℝ (deloneCluster_mono hρ))

/-- Two isometric equivalences of `ℝ^d` agreeing on a subset `M` with `affineSpan ℝ M = ⊤` are
equal. -/
theorem isometryEquiv_eq_of_eqOn_affineSpan_eq_top {d : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)}
    {M : Set (EuclideanSpace ℝ (Fin d))} (heq : Set.EqOn g₁ g₂ M)
    (hspan : affineSpan ℝ M = ⊤) : g₁ = g₂ := by
  have haff : g₁.toRealAffineIsometryEquiv.toAffineEquiv =
      g₂.toRealAffineIsometryEquiv.toAffineEquiv :=
    AffineEquiv.ext_on hspan _ _ heq
  exact IsometryEquiv.ext fun p ↦ DFunLike.congr_fun haff p

/-- If a subgroup `G` of `ℝ^d ≃ᵢ ℝ^d` fixes a point `x ∈ ℝ^d` and maps a finite affinely
full-dimensional subset `M ⊆ ℝ^d` into itself, then `G` is finite and
`Nat.card G ≤ (M \ {x}).ncard ^ d` (hence also `Nat.card G ≤ M.ncard ^ d`). -/
theorem finite_and_natCard_le_pow_of_mapsTo_affineSpan_eq_top {d : ℕ}
    {G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (x : EuclideanSpace ℝ (Fin d))
    (hM_fin : M.Finite) (hspan : affineSpan ℝ M = ⊤)
    (hfix : ∀ g ∈ G, g x = x) (hmaps : ∀ g ∈ G, Set.MapsTo g M M) :
    Finite G ∧ Nat.card G ≤ (M \ {x}).ncard ^ d ∧ Nat.card G ≤ M.ncard ^ d := by
  classical
  have hspan_ins : affineSpan ℝ (insert x M) = ⊤ :=
    eq_top_iff.mpr (hspan ▸ affineSpan_mono ℝ (Set.subset_insert x M))
  have hvspan : vectorSpan ℝ (insert x M) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan_ins
  have hsdiff_eq : insert x M \ {x} = M \ {x} := by ext y; simp
  rw [vectorSpan_eq_span_vsub_set_right_ne ℝ (Set.mem_insert x M), hsdiff_eq] at hvspan
  obtain ⟨b, hb_sub, hb_span, hb_ind⟩ := exists_linearIndependent ℝ ((· -ᵥ x) '' (M \ {x}))
  rw [hvspan] at hb_span
  have hb_fin : b.Finite := (hM_fin.sdiff.image (· -ᵥ x)).subset hb_sub
  let _ : Fintype b := hb_fin.fintype
  let B : Module.Basis b ℝ (EuclideanSpace ℝ (Fin d)) :=
    Module.Basis.mk hb_ind (by rw [Subtype.range_coe, hb_span])
  have hcard_b : Fintype.card b = d := by
    have hfr := Module.finrank_eq_card_basis B
    rw [finrank_euclideanSpace_fin] at hfr; exact hfr.symm
  let σ : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard_b).symm
  choose v hv_mem hv_vsub using fun i : Fin d ↦ hb_sub (σ i).2
  have hspan_v : affineSpan ℝ (insert x (Set.range v)) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        (Set.insert_nonempty _ _), eq_top_iff, ← hb_span, Submodule.span_le]
    intro u hu
    obtain ⟨i, hi⟩ := σ.surjective ⟨u, hu⟩
    have hvsub_eq : v i -ᵥ x = u := (hv_vsub i).trans (congrArg Subtype.val hi)
    rw [← hvsub_eq]
    exact vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem x ⟨i, rfl⟩) (Set.mem_insert x _)
  have hmap_mem : ∀ (g : G) (i : Fin d), g.1 (v i) ∈ M \ {x} := fun g i ↦
    ⟨hmaps g.1 g.2 (hv_mem i).1, fun heq ↦ by
      rw [Set.mem_singleton_iff, ← hfix g.1 g.2] at heq; exact (hv_mem i).2 (g.1.injective heq)⟩
  let φ : G → (Fin d → ↥(M \ {x})) := fun g i ↦ ⟨g.1 (v i), hmap_mem g i⟩
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ hφ; apply Subtype.ext
    refine isometryEquiv_eq_of_eqOn_affineSpan_eq_top ?_ hspan_v
    rintro p (rfl | ⟨i, rfl⟩)
    · exact (hfix g₁.1 g₁.2).trans (hfix g₂.1 g₂.2).symm
    · exact congrArg Subtype.val (congrFun hφ i)
  have _ : Finite ↥(M \ {x}) := hM_fin.sdiff.to_subtype
  have hG_fin : Finite G := Finite.of_injective φ hφ_inj
  have hcard1 : Nat.card G ≤ (M \ {x}).ncard ^ d := by
    calc
      Nat.card G ≤ Nat.card (Fin d → ↥(M \ {x})) := Nat.card_le_card_of_injective φ hφ_inj
      _ = (M \ {x}).ncard ^ d := by
        let _ : Fintype ↥(M \ {x}) := Fintype.ofFinite ↥(M \ {x})
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ⟨hG_fin, hcard1,
    hcard1.trans (Nat.pow_le_pow_left (Set.ncard_le_ncard Set.sdiff_subset hM_fin) d)⟩

/-- For `ρ ≥ 2 * R` and `x ∈ X`, the cluster group `deloneClusterGroup X x ρ` of an `(r, R)`-Delone
set in `ℝ^d` is finite. -/
theorem IsDeloneSet.finite_deloneClusterGroup_of_two_mul_R_le {d : ℕ} {r R ρ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hρ : 2 * R ≤ ρ) :
    Finite (deloneClusterGroup X x ρ) :=
  (finite_and_natCard_le_pow_of_mapsTo_affineSpan_eq_top x
    (hX.finite_deloneCluster x ρ)
    (hX.affineSpan_deloneCluster_eq_top hx hρ)
    (fun _ hg ↦ (mem_deloneClusterGroup_iff.mp hg).1)
    (fun _ hg y hy ↦ (mem_deloneClusterGroup_iff.mp hg).2 ▸ ⟨y, hy, rfl⟩)).1

/-- Basis-choice cardinality bound on `deloneClusterGroup X x ρ` for `ρ ≥ 2 * R`. -/
theorem IsDeloneSet.natCard_deloneClusterGroup_le_pow {d : ℕ} {r R ρ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hρ : 2 * R ≤ ρ) :
    Nat.card (deloneClusterGroup X x ρ) ≤ (deloneCluster X x ρ \ {x}).ncard ^ d ∧
      Nat.card (deloneClusterGroup X x ρ) ≤ (deloneCluster X x ρ).ncard ^ d :=
  let h := finite_and_natCard_le_pow_of_mapsTo_affineSpan_eq_top x
    (hX.finite_deloneCluster x ρ)
    (hX.affineSpan_deloneCluster_eq_top hx hρ)
    (fun _ hg ↦ (mem_deloneClusterGroup_iff.mp hg).1)
    (fun _ hg y hy ↦ (mem_deloneClusterGroup_iff.mp hg).2 ▸ ⟨y, hy, rfl⟩)
  ⟨h.2.1, h.2.2⟩
end AffineRigidity

/-! ### Prime-factor multiplicity `Ω(G)` and cluster invariant `Ω_x(ρ)` -/

section PrimeFactorBounds

/-- Number of prime factors of `Nat.card G` counted with multiplicity (`0` if `G` is infinite or of
order `1`). -/
noncomputable def groupPrimeFactorCount (G : Type*) : ℕ :=
  ArithmeticFunction.cardFactors (Nat.card G)

theorem groupPrimeFactorCount_def (G : Type*) :
    groupPrimeFactorCount G = ArithmeticFunction.cardFactors (Nat.card G) := by rfl

@[simp, grind =]
theorem groupPrimeFactorCount_subsingleton (G : Type*) [Subsingleton G] :
    groupPrimeFactorCount G = 0 := by
  by_cases hG : Nonempty G
  · let _ : Unique G := uniqueOfSubsingleton hG.some; simp [groupPrimeFactorCount]
  · have _ : IsEmpty G := not_nonempty_iff.mp hG; simp [groupPrimeFactorCount]

private theorem two_pow_length_le_prod :
    ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod
  | [], _ => by simp
  | p :: tl, h => by
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p List.mem_cons_self)
      (two_pow_length_le_prod tl fun q hq ↦ h q (List.mem_cons_of_mem p hq))

/-- For any finite nonempty type `G` (`0 < Nat.card G`), `2 ^ groupPrimeFactorCount G ≤ Nat.card G`.
-/
theorem two_pow_groupPrimeFactorCount_le {G : Type*} (hG : 0 < Nat.card G) :
    2 ^ groupPrimeFactorCount G ≤ Nat.card G := by
  rw [groupPrimeFactorCount, ArithmeticFunction.cardFactors_apply]
  exact (two_pow_length_le_prod (Nat.card G).primeFactorsList fun p hp ↦
    (Nat.prime_of_mem_primeFactorsList hp).two_le).trans_eq (Nat.prod_primeFactorsList hG.ne')

/-- Logarithmic upper bound `(groupPrimeFactorCount G : ℝ) + 1 ≤ Real.logb 2 (2 * Nat.card G)`
whenever `0 < Nat.card G`. -/
theorem groupPrimeFactorCount_add_one_le_logb_two {G : Type*} (hG : 0 < Nat.card G) :
    (groupPrimeFactorCount G : ℝ) + 1 ≤ Real.logb 2 (2 * (Nat.card G : ℝ)) := by
  have hpow : (2 : ℝ) ^ (groupPrimeFactorCount G + 1) ≤ 2 * (Nat.card G : ℝ) := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (two_pow_groupPrimeFactorCount_le hG)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num), Nat.cast_add,
    Nat.cast_one] at hlog

/-- Monotonicity of `groupPrimeFactorCount` for subgroups `H ≤ K` of a group when `K` is finite. -/
theorem groupPrimeFactorCount_le_of_le {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) [Finite K] :
    groupPrimeFactorCount H ≤ groupPrimeFactorCount K := by
  have hcard_eq : Nat.card H * H.relIndex K = Nat.card K := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv]
    exact (H.subgroupOf K).card_mul_index
  have hmul_ne : Nat.card H * H.relIndex K ≠ 0 := hcard_eq ▸ (Nat.card_pos (α := K)).ne'
  rw [groupPrimeFactorCount, groupPrimeFactorCount, ← hcard_eq,
    ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul hmul_ne)
      (right_ne_zero_of_mul hmul_ne)]
  exact Nat.le_add_right _ _

/-- Strict monotonicity of `groupPrimeFactorCount` for proper subgroups `H < K` when `K` is finite.
-/
theorem groupPrimeFactorCount_lt_of_lt {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H < K) [Finite K] :
    groupPrimeFactorCount H < groupPrimeFactorCount K := by
  have hcard_eq : Nat.card H * H.relIndex K = Nat.card K := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK.le).toEquiv]
    exact (H.subgroupOf K).card_mul_index
  have hmul_ne : Nat.card H * H.relIndex K ≠ 0 := hcard_eq ▸ (Nat.card_pos (α := K)).ne'
  have hrel_ne_zero : H.relIndex K ≠ 0 := right_ne_zero_of_mul hmul_ne
  have hrel_ne_one : H.relIndex K ≠ 1 := by rw [ne_eq, Subgroup.relIndex_eq_one]; exact hHK.not_ge
  rw [groupPrimeFactorCount, groupPrimeFactorCount, ← hcard_eq,
    ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul hmul_ne) hrel_ne_zero]
  exact Nat.lt_add_of_pos_right (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega))

/-- Prime-factor multiplicity `Ω_x(ρ)` of the cluster group `deloneClusterGroup X x ρ`. -/
noncomputable def deloneClusterOmega {E : Type*} [PseudoMetricSpace E]
    (X : Set E) (x : E) (ρ : ℝ) : ℕ :=
  groupPrimeFactorCount (deloneClusterGroup X x ρ)

theorem deloneClusterOmega_def {E : Type*} [PseudoMetricSpace E] (X : Set E) (x : E) (ρ : ℝ) :
    deloneClusterOmega X x ρ = groupPrimeFactorCount (deloneClusterGroup X x ρ) := by rfl

/-- Equivalent `ρ`-clusters have equal prime-factor multiplicity `deloneClusterOmega`. -/
theorem AreEquivalentClusters.deloneClusterOmega_eq {E : Type*} [PseudoMetricSpace E]
    {X : Set E} {x x' : E} {ρ : ℝ} (h : AreEquivalentClusters X x x' ρ) :
    deloneClusterOmega X x ρ = deloneClusterOmega X x' ρ := by
  rw [deloneClusterOmega, deloneClusterOmega, groupPrimeFactorCount, groupPrimeFactorCount,
    h.natCard_deloneClusterGroup_eq]

/-- For `2 * R ≤ ρ₁ ≤ ρ₂` and `x ∈ X`, `deloneClusterOmega X x ρ` is antitone in `ρ`. -/
theorem IsDeloneSet.deloneClusterOmega_antitone {d : ℕ} {r R ρ₁ ρ₂ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (h2R : 2 * R ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    deloneClusterOmega X x ρ₂ ≤ deloneClusterOmega X x ρ₁ := by
  have _ : Finite (deloneClusterGroup X x ρ₁) := hX.finite_deloneClusterGroup_of_two_mul_R_le hx h2R
  exact groupPrimeFactorCount_le_of_le (deloneClusterGroup_antitone hρ)
end PrimeFactorBounds

/-! ### Integer lattice benchmark witness `ℤ^d ⊆ ℝ^d` -/

section IntGridBenchmark

/-- The standard integer lattice `ℤ^d` embedded into `EuclideanSpace ℝ (Fin d)`. -/
def intGridDelone (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range fun z : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ)

theorem intGridDelone_def (d : ℕ) :
    intGridDelone d = Set.range fun z : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ) := by rfl

@[grind =]
theorem mem_intGridDelone_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ intGridDelone d ↔ ∃ z : Fin d → ℤ, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) = x := Iff.rfl

/-- The integer lattice `intGridDelone d` is a regular system in `ℝ^d` for every `d : ℕ`. -/
theorem isRegularSystem_intGridDelone (d : ℕ) : IsRegularSystem (intGridDelone d) := by
  rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ ((z₂ i - z₁ i : ℤ) : ℝ)
  let g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) :=
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v).toIsometryEquiv
  refine ⟨g, ?_, ?_⟩
  · rw [mem_deloneSymmetryGroup_iff]
    ext y
    simp only [Set.mem_image, mem_intGridDelone_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨fun i ↦ z₂ i - z₁ i + z i, ?_⟩
      ext i
      simp [g, v]
    · rintro ⟨z, rfl⟩
      refine ⟨WithLp.toLp 2 fun i ↦ ((z i - (z₂ i - z₁ i) : ℤ) : ℝ), ⟨_, rfl⟩, ?_⟩
      ext i
      simp [g, v]
  · ext i
    simp [g, v]

/-- For `d ≥ 1`, `intGridDelone d` is a Delone set with exact parameters `(1 / 2, √d / 2)`. -/
theorem isExactDeloneParams_intGridDelone {d : ℕ} (hd : 1 ≤ d) :
    IsExactDeloneParams (1 / 2) (Real.sqrt d / 2) (intGridDelone d) := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    simpa using Real.sqrt_le_sqrt hd_real
  have hdelone : IsDeloneSet (1 / 2) (Real.sqrt d / 2) (intGridDelone d) := by
    rw [isDeloneSet_iff_isSpherePacking]
    refine ⟨by linarith, ?_, ?_⟩
    · rw [isSpherePacking_iff]
      refine ⟨by norm_num, ?_⟩
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
      have hex : ∃ i : Fin d, z₁ i ≠ z₂ i := by
        by_contra! hall
        exact hne (congrArg (fun z : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ)) (funext hall))
      obtain ⟨i₀, hi₀⟩ := hex
      have hdiff_ge : (1 : ℝ) ≤ ((z₁ i₀ : ℝ) - (z₂ i₀ : ℝ)) ^ 2 := by
        have habs : (1 : ℝ) ≤ |(z₁ i₀ : ℝ) - (z₂ i₀ : ℝ)| := by
          have hz : (1 : ℤ) ≤ |z₁ i₀ - z₂ i₀| := Int.one_le_abs (sub_ne_zero.mpr hi₀)
          exact_mod_cast hz
        nlinarith [sq_abs ((z₁ i₀ : ℝ) - (z₂ i₀ : ℝ))]
      have hsum_ge : (1 : ℝ) ≤
          ∑ i : Fin d, ‖(z₁ i : ℝ) - (z₂ i : ℝ)‖ ^ 2 := by
        refine hdiff_ge.trans ?_
        have hterm : ((z₁ i₀ : ℝ) - (z₂ i₀ : ℝ)) ^ 2 = ‖(z₁ i₀ : ℝ) - (z₂ i₀ : ℝ)‖ ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
        rw [hterm]
        exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖(z₁ i : ℝ) - (z₂ i : ℝ)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hdist_sq : dist (WithLp.toLp 2 fun i ↦ (z₁ i : ℝ))
          (WithLp.toLp 2 fun i ↦ (z₂ i : ℝ)) ^ 2 =
          ∑ i : Fin d, ‖(z₁ i : ℝ) - (z₂ i : ℝ)‖ ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.dist_eq, sq_abs]
      have hd_nonneg : 0 ≤ dist (WithLp.toLp 2 fun i ↦ (z₁ i : ℝ))
          (WithLp.toLp 2 fun i ↦ (z₂ i : ℝ)) := dist_nonneg
      nlinarith
    · intro y
      let z : Fin d → ℤ := fun i ↦ ⌊y.ofLp i + 1 / 2⌋
      refine ⟨WithLp.toLp 2 fun i ↦ (z i : ℝ), ⟨z, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
      have hcoord : ∀ i : Fin d, ((z i : ℝ) - y.ofLp i) ^ 2 ≤ 1 / 4 := fun i ↦ by
        have h1 : (z i : ℝ) ≤ y.ofLp i + 1 / 2 := Int.floor_le (y.ofLp i + 1 / 2)
        have h2 : y.ofLp i + 1 / 2 < (z i : ℝ) + 1 := Int.lt_floor_add_one (y.ofLp i + 1 / 2)
        nlinarith
      have hdist_sq : dist (WithLp.toLp 2 fun i ↦ (z i : ℝ)) y ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hsum : ∑ i : Fin d, dist (z i : ℝ) (y.ofLp i) ^ 2 ≤ ∑ _i : Fin d, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by simpa [Real.dist_eq, sq_abs] using hcoord i
        refine hsum.trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]
        ring
      have _hnonneg : 0 ≤ Real.sqrt d / 2 := by positivity
      nlinarith [dist_nonneg (x := WithLp.toLp 2 fun i ↦ (z i : ℝ)) (y := y)]
  refine ⟨hdelone, fun r' hr' hsub ↦ ?_, fun R' hR'0 hR' hcov ↦ ?_⟩
  · let i₀ : Fin d := ⟨0, hd⟩
    let p₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let p₁ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i ↦ if i = i₀ then (1 : ℝ) else 0
    let m : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i ↦ if i = i₀ then (1 / 2 : ℝ) else 0
    have hp₀X : p₀ ∈ intGridDelone d := ⟨0, by ext i; simp [p₀]⟩
    have hp₁X : p₁ ∈ intGridDelone d :=
      ⟨fun i ↦ if i = i₀ then 1 else 0, by ext i; by_cases h : i = i₀ <;> simp [p₁, h]⟩
    have hp₀B : p₀ ∈ Metric.ball m r' := by
      rw [Metric.mem_ball, EuclideanSpace.dist_eq]
      have hsum : (∑ i : Fin d, dist (p₀.ofLp i) (m.ofLp i) ^ 2) = (1 / 2) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [p₀, m, Real.dist_eq]
        · intro i _ hi
          simp [p₀, m, hi]
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
      rw [hsum, Real.sqrt_sq (by norm_num)]
      exact hr'
    have hp₁B : p₁ ∈ Metric.ball m r' := by
      rw [Metric.mem_ball, EuclideanSpace.dist_eq]
      have hsum : (∑ i : Fin d, dist (p₁.ofLp i) (m.ofLp i) ^ 2) = (1 / 2) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [p₁, m, Real.dist_eq]
          norm_num
        · intro i _ hi
          simp [p₁, m, hi]
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
      rw [hsum, Real.sqrt_sq (by norm_num)]
      exact hr'
    have hpeq : p₀ = p₁ := hsub m ⟨hp₀X, hp₀B⟩ ⟨hp₁X, hp₁B⟩
    have h01 : (0 : ℝ) = 1 := by
      simpa [p₀, p₁] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i₀) hpeq
    norm_num at h01
  · let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    obtain ⟨_, ⟨z, rfl⟩, hzc⟩ := hcov c
    rw [Metric.mem_closedBall] at hzc
    have hcoord : ∀ i : Fin d, (1 / 4 : ℝ) ≤ dist (z i : ℝ) (c.ofLp i) ^ 2 := fun i ↦ by
      rw [Real.dist_eq, sq_abs]
      change (1 / 4 : ℝ) ≤ ((z i : ℝ) - 1 / 2) ^ 2
      rcases le_or_gt (z i) 0 with hzi | hzi
      · have hz' : (z i : ℝ) ≤ 0 := by exact_mod_cast hzi
        nlinarith
      · have hz' : (1 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast (by omega : 1 ≤ z i)
        nlinarith
    have hdist_ge : (Real.sqrt d / 2) ^ 2 ≤
        dist (WithLp.toLp 2 fun i ↦ (z i : ℝ)) c ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have hsum : (∑ _i : Fin d, (1 / 4 : ℝ)) ≤
          ∑ i : Fin d, dist (z i : ℝ) (c.ofLp i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
      have hconst : (d : ℝ) / 4 = ∑ _i : Fin d, (1 / 4 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      linarith
    have _hR'_sq : R' ^ 2 < (Real.sqrt d / 2) ^ 2 :=
      pow_lt_pow_left₀ hR' hR'0.le (by norm_num)
    nlinarith [dist_nonneg (x := WithLp.toLp 2 fun i ↦ (z i : ℝ)) (y := c)]

end IntGridBenchmark

end PaperLib.EuclideanGeometry
