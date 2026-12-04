module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lattice-Point Counting, Smooth Strict Convexity, and Axis-of-Revolution Support Estimates

Foundational Euclidean convex-geometry, differential-geometric, and lattice-point counting
estimates in dimension $3$, proved entirely under standard Lean axioms:

- **Lattice-point counting & discrepancy**: `PaperLib.AnalyticNumberTheory.intThreeBox`,
  `PaperLib.AnalyticNumberTheory.latticePointCount`,
  `PaperLib.AnalyticNumberTheory.latticePointDiscrepancy`, invariance under lattice-preserving
  linear isometries, explicit cube-filter formulas, polynomial growth and boundedness on compact
  intervals in $\mathbb{R}^3$, Lebesgue measurability on $[0, \infty)$, and the dyadic shell bound
  $\sum_{0 < \|m\| \le R} \|m\|^{-2} \le 250 R$.
- **Strict convexity from positive Gauss curvature**: invariance of
  `SpaceForm.IsEuclideanStrictConvex` under linear isometries and
  `PaperLib.SpaceForm.isEuclideanStrictConvex_of_pos_gaussCurvature` for smooth convex bodies in
  $\mathbb{R}^3$.
- **Axis-of-revolution support functions**: `PaperLib.ConvexBody.IsAxisOfRevolution`, inner/outer
  ball bounds for `ConvexBody.innerSupportFun`, cylindrical reduction to the $(u_1, 0, u_3)$-plane,
  coordinate-permutation reduction to the third axis, and uniform spectral boxes along $(1, 0, 1)$.

## Main declarations

- `PaperLib.AnalyticNumberTheory.latticePointCount`,
  `PaperLib.AnalyticNumberTheory.latticePointDiscrepancy`,
  `PaperLib.AnalyticNumberTheory.exists_abs_latticePointDiscrepancy_le`,
  `PaperLib.AnalyticNumberTheory.exists_bddOn_latticePointDiscrepancy`,
  `PaperLib.AnalyticNumberTheory.aestronglyMeasurable_latticePointDiscrepancy`
- `PaperLib.AnalyticNumberTheory.intThreeBox`,
  `PaperLib.AnalyticNumberTheory.sum_inv_norm_sq_int3_le`
- `PaperLib.SpaceForm.isEuclideanStrictConvex_of_pos_gaussCurvature`
- `PaperLib.ConvexBody.IsAxisOfRevolution`,
  `PaperLib.ConvexBody.isAxisOfRevolution_closedBall_zero`,
  `PaperLib.ConvexBody.exists_norm_bounds_innerSupportFun`,
  `PaperLib.ConvexBody.innerSupportFun_eq_of_isAxisOfRevolution_two`,
  `PaperLib.ConvexBody.exists_axisTwo_equiv_of_isAxisOfRevolution`,
  `PaperLib.ConvexBody.exists_spectral_box_innerSupportFun`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Lattice-Point Counting, Discrepancy, Measurability, and Dyadic Shell Bounds -/

namespace PaperLib.AnalyticNumberTheory

private def intVec {d : ℕ} (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (m i : ℝ))

private lemma intVec_injective {d : ℕ} : Function.Injective (intVec (d := d)) := fun m₁ m₂ h ↦ by
  ext i
  exact by simpa [intVec] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h

/-- The integer cube `[-⌈R⌉, ⌈R⌉]^3` in `Fin 3 → ℤ`, containing all lattice vectors of Euclidean
norm at most `R`. -/
noncomputable def intThreeBox (R : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-⌈R⌉) ⌈R⌉

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.intThreeBox`. -/
theorem intThreeBox_def (R : ℝ) :
    intThreeBox R = Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-⌈R⌉) ⌈R⌉ := by
  rw [intThreeBox]

/-- Membership characterization for `PaperLib.AnalyticNumberTheory.intThreeBox`. -/
@[grind =]
theorem mem_intThreeBox_iff {R : ℝ} {m : Fin 3 → ℤ} :
    m ∈ intThreeBox R ↔ ∀ i : Fin 3, -⌈R⌉ ≤ m i ∧ m i ≤ ⌈R⌉ := by
  simp [intThreeBox_def]

private lemma mem_cube_of_norm_le {d : ℕ} {R : ℝ} {m : Fin d → ℤ}
    (hm : ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ≤ R) (i : Fin d) :
    -⌈R⌉ ≤ m i ∧ m i ≤ ⌈R⌉ := by
  have h1 : |(m i : ℝ)| ≤ ‖WithLp.toLp 2 (fun j ↦ (m j : ℝ))‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 (fun j ↦ (m j : ℝ))) i
  have h2 : |(m i : ℝ)| ≤ R := h1.trans hm
  rw [abs_le] at h2
  have hlo : ((-⌈R⌉ : ℤ) : ℝ) ≤ (m i : ℝ) := by push_cast; linarith [Int.le_ceil R, h2.1]
  exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp (h2.2.trans (Int.le_ceil R))⟩

/-- Every `m : Fin 3 → ℤ` whose Euclidean vector has norm at most `R` belongs to
`PaperLib.AnalyticNumberTheory.intThreeBox R`. -/
theorem mem_intThreeBox_of_norm_le {R : ℝ} {m : Fin 3 → ℤ}
    (hm : ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ≤ R) : m ∈ intThreeBox R :=
  mem_intThreeBox_iff.mpr fun i ↦ mem_cube_of_norm_le hm i

/-- The number of integer lattice points `m ∈ ℤ^d` lying in `√t • K` (and `0` for `t < 0`). -/
noncomputable def latticePointCount {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) : ℕ :=
  if 0 ≤ t then
    Set.ncard {m : Fin d → ℤ | (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈ Real.sqrt t • K}
  else 0

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.latticePointCount`. -/
theorem latticePointCount_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    latticePointCount K t =
      if 0 ≤ t then
        Set.ncard {m : Fin d → ℤ | (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈ Real.sqrt t • K}
      else 0 := by
  rw [latticePointCount]

/-- For `t < 0`, `PaperLib.AnalyticNumberTheory.latticePointCount K t = 0`. -/
theorem latticePointCount_of_neg {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ}
    (ht : t < 0) : latticePointCount K t = 0 := by
  rw [latticePointCount_def]
  split_ifs with h
  · exact absurd h (not_le.mpr ht)
  · rfl

/-- For `t ≥ 0`, `latticePointCount K t` equals the `Set.ncard` of integer points in `√t • K`. -/
theorem latticePointCount_of_nonneg {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ}
    (ht : 0 ≤ t) :
    latticePointCount K t =
      Set.ncard {m : Fin d → ℤ | (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈ Real.sqrt t • K} := by
  rw [latticePointCount_def]
  split_ifs
  rfl

/-- Finiteness of `{m : Fin d → ℤ | WithLp.toLp 2 m ∈ √t • K}` whenever `K` is bounded inside a
closed ball `Metric.closedBall 0 R`. -/
theorem finite_latticePoints_of_subset_closedBall {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hK : K ⊆ Metric.closedBall 0 R) (t : ℝ) :
    {m : Fin d → ℤ | (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈ Real.sqrt t • K}.Finite := by
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈Real.sqrt t * R⌉) ⌈Real.sqrt t * R⌉
  refine box.finite_toSet.subset fun m ⟨x, hx, hmx⟩ ↦ ?_
  have hnorm : ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ≤ Real.sqrt t * R := by
    rw [← hmx, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hK hx)) (Real.sqrt_nonneg t)
  simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
  exact fun i ↦ mem_cube_of_norm_le hnorm i

/-- Explicit finite-cube cardinality formula for `PaperLib.AnalyticNumberTheory.latticePointCount`
when `K ⊆ Metric.closedBall 0 R` and `0 ≤ t`. -/
theorem latticePointCount_eq_finset_card {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hK : K ⊆ Metric.closedBall 0 R)
    {t : ℝ} (ht : 0 ≤ t)
    [DecidablePred fun m : Fin d → ℤ ↦
      (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈ Real.sqrt t • K] :
    latticePointCount K t =
      ((Fintype.piFinset fun _ : Fin d ↦
          Finset.Icc (-⌈Real.sqrt t * R⌉) ⌈Real.sqrt t * R⌉).filter
        fun m : Fin d → ℤ ↦ (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈ Real.sqrt t • K).card := by
  rw [latticePointCount_of_nonneg K ht]
  set S : Finset (Fin d → ℤ) :=
    (Fintype.piFinset fun _ : Fin d ↦
        Finset.Icc (-⌈Real.sqrt t * R⌉) ⌈Real.sqrt t * R⌉).filter
      fun m : Fin d → ℤ ↦ (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈ Real.sqrt t • K
  have hset :
      {m : Fin d → ℤ | (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈ Real.sqrt t • K} = (S : Set _) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc]
    refine ⟨fun hm ↦ ⟨fun i ↦ ?_, hm⟩, fun hm ↦ hm.2⟩
    rcases hm with ⟨x, hx, hmx⟩
    refine mem_cube_of_norm_le ?_ i
    rw [← hmx, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hK hx)) (Real.sqrt_nonneg t)
  rw [hset, Set.ncard_coe_finset]

/-- Invariance of `PaperLib.AnalyticNumberTheory.latticePointCount` under any linear isometric
equivalence preserving `ℤ^d` bijectively. -/
theorem latticePointCount_map_linearIsometryEquiv_int {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hU_fwd : ∀ m : Fin d → ℤ, ∃ m' : Fin d → ℤ,
      U (WithLp.toLp 2 fun j ↦ (m j : ℝ)) = WithLp.toLp 2 fun j ↦ (m' j : ℝ))
    (hU_bwd : ∀ m' : Fin d → ℤ, ∃ m : Fin d → ℤ,
      U (WithLp.toLp 2 fun j ↦ (m j : ℝ)) = WithLp.toLp 2 fun j ↦ (m' j : ℝ))
    (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    latticePointCount (U '' K) t = latticePointCount K t := by
  classical
  by_cases ht : 0 ≤ t
  · rw [latticePointCount_of_nonneg _ ht, latticePointCount_of_nonneg _ ht]
    choose f hf using hU_fwd
    choose g hg using hU_bwd
    have hf' : ∀ m, U (intVec m) = intVec (f m) := hf
    have hg' : ∀ m', U (intVec (g m')) = intVec m' := hg
    have hfg : ∀ m', f (g m') = m' := fun m' ↦ intVec_injective (by
      rw [← hf', hg'])
    have hgf : ∀ m, g (f m) = m := fun m ↦ intVec_injective (U.injective (by
      rw [hg', hf']))
    refine Set.ncard_congr (fun m _ ↦ g m) ?_ ?_ ?_
    · rintro m ⟨_, ⟨x, hx, rfl⟩, hmx⟩
      refine ⟨x, hx, U.injective ?_⟩
      change U (Real.sqrt t • x) = U (intVec (g m))
      rw [map_smul, show Real.sqrt t • U x = intVec m from hmx, hg']
    · intro m₁ m₂ _ _ h
      simpa [hfg] using congrArg f h
    · rintro m ⟨x, hx, hmx⟩
      refine ⟨f m, ⟨U x, mem_image_of_mem U hx, ?_⟩, hgf m⟩
      change Real.sqrt t • U x = intVec (f m)
      rw [← map_smul, show Real.sqrt t • x = intVec m from hmx, hf']
  · have ht' : t < 0 := not_le.mp ht
    rw [latticePointCount_of_neg _ ht', latticePointCount_of_neg _ ht']

/-- The lattice-point discrepancy `P_K(t) = #{m ∈ ℤ^d : m ∈ √t K} - vol(K) t^{d/2}` for `t ≥ 0`
(and `0` for `t < 0`). -/
noncomputable def latticePointDiscrepancy {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) : ℝ :=
  if 0 ≤ t then
    (latticePointCount (K : Set (EuclideanSpace ℝ (Fin d))) t : ℝ) -
      (MeasureTheory.volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * t ^ ((d : ℝ) / 2)
  else 0

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.latticePointDiscrepancy`. -/
theorem latticePointDiscrepancy_def {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) :
    latticePointDiscrepancy K t =
      if 0 ≤ t then
        (latticePointCount (K : Set (EuclideanSpace ℝ (Fin d))) t : ℝ) -
          (MeasureTheory.volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * t ^ ((d : ℝ) / 2)
      else 0 := by
  rw [latticePointDiscrepancy]

/-- For `t < 0`, `PaperLib.AnalyticNumberTheory.latticePointDiscrepancy K t = 0`. -/
theorem latticePointDiscrepancy_of_neg {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht : t < 0) : latticePointDiscrepancy K t = 0 := by
  rw [latticePointDiscrepancy_def]
  split_ifs with h
  · exact absurd h (not_le.mpr ht)
  · rfl

/-- For `t ≥ 0`, `latticePointDiscrepancy K t` expands to count minus volume scaling term. -/
theorem latticePointDiscrepancy_of_nonneg {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht : 0 ≤ t) :
    latticePointDiscrepancy K t =
      (latticePointCount (K : Set (EuclideanSpace ℝ (Fin d))) t : ℝ) -
        (MeasureTheory.volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * t ^ ((d : ℝ) / 2) := by
  rw [latticePointDiscrepancy_def]
  split_ifs
  rfl

/-- Invariance of `PaperLib.AnalyticNumberTheory.latticePointDiscrepancy` under any linear
isometric equivalence preserving `ℤ^d` bijectively. -/
theorem latticePointDiscrepancy_map_linearIsometryEquiv_int {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hU_fwd : ∀ m : Fin d → ℤ, ∃ m' : Fin d → ℤ,
      U (WithLp.toLp 2 fun j ↦ (m j : ℝ)) = WithLp.toLp 2 fun j ↦ (m' j : ℝ))
    (hU_bwd : ∀ m' : Fin d → ℤ, ∃ m : Fin d → ℤ,
      U (WithLp.toLp 2 fun j ↦ (m j : ℝ)) = WithLp.toLp 2 fun j ↦ (m' j : ℝ))
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    latticePointDiscrepancy (K.map U.toContinuousLinearMap) t =
      latticePointDiscrepancy K t := by
  by_cases ht : 0 ≤ t
  · rw [latticePointDiscrepancy_of_nonneg _ ht, latticePointDiscrepancy_of_nonneg _ ht,
      ConvexBody.coe_map]
    have himg_set :
        (U.toContinuousLinearMap '' (K : Set (EuclideanSpace ℝ (Fin d)))) =
          U '' (K : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x; simp
    rw [himg_set, latticePointCount_map_linearIsometryEquiv_int U hU_fwd hU_bwd (K : Set _) t]
    have himg : U '' (K : Set (EuclideanSpace ℝ (Fin d))) = U.symm ⁻¹' (K : Set _) := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ show U.symm x ∈ (K : Set _) from
          by rw [← hyx, U.symm_apply_apply]; exact hy,
        fun hx ↦ ⟨U.symm x, hx, U.apply_symm_apply x⟩⟩
    rw [himg, U.symm.measurePreserving.measure_preimage K.isClosed.measurableSet.nullMeasurableSet]
  · have ht' : t < 0 := not_le.mp ht
    rw [latticePointDiscrepancy_of_neg _ ht', latticePointDiscrepancy_of_neg _ ht']

/-- Global polynomial bound `|P_K(t)| ≤ C (1 + t^{3/2})` for any convex body `K ⊂ ℝ^3`. -/
theorem exists_abs_latticePointDiscrepancy_le (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    ∃ C > 0, ∀ t ≥ 0, |latticePointDiscrepancy K t| ≤ C * (1 + t ^ (3 / 2 : ℝ)) := by
  classical
  obtain ⟨R₀, hR₀, hK_sub⟩ := K.isBounded.exists_pos_norm_le
  have hK_ball : (K : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.closedBall 0 R₀ :=
    fun x hx ↦ mem_closedBall_zero_iff.mpr (hK_sub x hx)
  let V : ℝ := (MeasureTheory.volume (K : Set (EuclideanSpace ℝ (Fin 3)))).toReal
  let C : ℝ := 8 * (2 * R₀ + 3) ^ 3 + V + 1
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  rw [latticePointDiscrepancy_of_nonneg K ht]
  have hcnt_le : (latticePointCount (K : Set (EuclideanSpace ℝ (Fin 3))) t : ℝ) ≤
      8 * (2 * R₀ + 3) ^ 3 * (1 + t ^ (3 / 2 : ℝ)) := by
    rw [latticePointCount_eq_finset_card hK_ball ht]
    have hcard : ((intThreeBox (Real.sqrt t * R₀)).filter fun m ↦
        (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈
          Real.sqrt t • (K : Set (EuclideanSpace ℝ (Fin 3)))).card ≤
        (intThreeBox (Real.sqrt t * R₀)).card := Finset.card_filter_le _ _
    have hbox : ((intThreeBox (Real.sqrt t * R₀)).card : ℝ) ≤ (2 * (Real.sqrt t * R₀) + 3) ^ 3 := by
      rw [intThreeBox_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
      rw [Int.card_Icc]
      have hpos_int : (0 : ℤ) ≤ ⌈Real.sqrt t * R₀⌉ + 1 - -⌈Real.sqrt t * R₀⌉ := by
        have := Int.ceil_nonneg (mul_nonneg (Real.sqrt_nonneg t) hR₀.le); omega
      have hnat : ((⌈Real.sqrt t * R₀⌉ + 1 - -⌈Real.sqrt t * R₀⌉).toNat : ℝ) =
          ((⌈Real.sqrt t * R₀⌉ + 1 - -⌈Real.sqrt t * R₀⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos_int
      rw [hnat]; push_cast; linarith [Int.ceil_lt_add_one (Real.sqrt t * R₀)]
    have hpow_sqrt : Real.sqrt t ^ 3 = t ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
    let s := Real.sqrt t
    have hs1 : 2 * (s * R₀) + 3 ≤ (2 * R₀ + 3) * (1 + s) := by
      have : 0 ≤ s := Real.sqrt_nonneg t; nlinarith
    have hs2 : (2 * (s * R₀) + 3) ^ 3 ≤ (2 * R₀ + 3) ^ 3 * (1 + s) ^ 3 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hs1 3
    have hs3 : (1 + s) ^ 3 ≤ 8 * (1 + s ^ 3) := by
      have : 0 ≤ s := Real.sqrt_nonneg t
      nlinarith [sq_nonneg (s - 1), sq_nonneg s]
    have hcube : (2 * (Real.sqrt t * R₀) + 3) ^ 3 ≤
        8 * (2 * R₀ + 3) ^ 3 * (1 + t ^ (3 / 2 : ℝ)) := by
      calc (2 * (s * R₀) + 3) ^ 3 ≤ (2 * R₀ + 3) ^ 3 * (1 + s) ^ 3 := hs2
        _ ≤ (2 * R₀ + 3) ^ 3 * (8 * (1 + s ^ 3)) := mul_le_mul_of_nonneg_left hs3 (by positivity)
        _ = 8 * (2 * R₀ + 3) ^ 3 * (1 + t ^ (3 / 2 : ℝ)) := by rw [hpow_sqrt]; ring
    rw [intThreeBox_def] at hcard hbox
    exact (Nat.cast_le.mpr hcard).trans (hbox.trans hcube)
  have hvol_le : V * t ^ ((3 : ℝ) / 2) ≤ V * (1 + t ^ (3 / 2 : ℝ)) := by
    norm_num
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ENNReal.toReal_nonneg
  have hpos1 : 0 ≤ 1 + t ^ (3 / 2 : ℝ) := by positivity
  calc |(latticePointCount (K : Set (EuclideanSpace ℝ (Fin 3))) t : ℝ) - V * t ^ ((3 : ℝ) / 2)|
      ≤ (latticePointCount (K : Set (EuclideanSpace ℝ (Fin 3))) t : ℝ) + V * t ^ ((3 : ℝ) / 2) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        · rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht _))]
    _ ≤ C * (1 + t ^ (3 / 2 : ℝ)) := by dsimp only [C]; nlinarith

/-- Uniform boundedness of `PaperLib.AnalyticNumberTheory.latticePointDiscrepancy K` on any compact
interval `[0, W]` for `K ⊂ ℝ^3`. -/
theorem exists_bddOn_latticePointDiscrepancy (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (W : ℝ) : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 W, |latticePointDiscrepancy K t| ≤ M := by
  obtain ⟨C, hC, hle⟩ := exists_abs_latticePointDiscrepancy_le K
  refine ⟨C * (1 + max W 0 ^ (3 / 2 : ℝ)), fun t ht ↦ (hle t ht.1).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hC.le
  exact Real.rpow_le_rpow ht.1 (ht.2.trans (le_max_left W 0)) (by norm_num)

/-- Almost-everywhere strong measurability of
`PaperLib.AnalyticNumberTheory.latticePointDiscrepancy K` on `[0, ∞)` with respect to Lebesgue
measure. -/
theorem aestronglyMeasurable_latticePointDiscrepancy
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    MeasureTheory.AEStronglyMeasurable (latticePointDiscrepancy K)
      (MeasureTheory.volume.restrict (Set.Ici 0)) := by
  classical
  obtain ⟨R, _, hK_sub⟩ := K.isBounded.exists_pos_norm_le
  have hK_ball : (K : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.closedBall 0 R :=
    fun x hx ↦ mem_closedBall_zero_iff.mpr (hK_sub x hx)
  let S : (Fin 3 → ℤ) → Set ℝ :=
    fun m ↦ {t : ℝ | 0 ≤ t ∧ intVec m ∈ Real.sqrt t • (K : Set (EuclideanSpace ℝ (Fin 3)))}
  have hS_meas : ∀ m : Fin 3 → ℤ, MeasurableSet (S m) := fun m ↦ by
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (Real.sqrt t)⁻¹ • intVec m
    have hg : Measurable g := (Real.continuous_sqrt.measurable.inv).smul measurable_const
    have heq : S m = (S m ∩ {0}) ∪ (Set.Ioi 0 ∩ g ⁻¹' (K : Set _)) := by
      ext t
      simp only [S, g, mem_union, mem_inter_iff, mem_singleton_iff, mem_Ioi, mem_preimage,
        mem_ofPred_eq]
      refine ⟨fun ⟨ht, hm⟩ ↦ ht.eq_or_lt.elim (fun h0 ↦ Or.inl ⟨⟨ht, hm⟩, h0.symm⟩) fun h0 ↦
        Or.inr ⟨h0, (mem_smul_set_iff_inv_smul_mem₀ (Real.sqrt_pos.mpr h0).ne' _ _).mp hm⟩, ?_⟩
      rintro (⟨ht, _⟩ | ⟨h0, hm⟩)
      · exact ht
      · exact ⟨h0.le, (mem_smul_set_iff_inv_smul_mem₀ (Real.sqrt_pos.mpr h0).ne' _ _).mpr hm⟩
    rw [heq]
    have h0 : MeasurableSet (S m ∩ {0}) :=
      ((Set.subsingleton_singleton (a := (0 : ℝ))).anti Set.inter_subset_right).measurableSet
    exact h0.union (measurableSet_Ioi.inter (K.isClosed.measurableSet.preimage hg))
  have htsum_meas :
      Measurable (fun t : ℝ ↦
        (∑' m : Fin 3 → ℤ, (S m).indicator (fun _ ↦ (1 : ℝ≥0∞)) t).toReal) :=
    (Measurable.tsum fun m ↦ measurable_const.indicator (hS_meas m)).ennreal_toReal
  have hcnt_eq : (fun t : ℝ ↦ (latticePointCount (K : Set (EuclideanSpace ℝ (Fin 3))) t : ℝ)) =
      fun t : ℝ ↦ (∑' m : Fin 3 → ℤ, (S m).indicator (fun _ ↦ (1 : ℝ≥0∞)) t).toReal := by
    ext t
    by_cases ht : 0 ≤ t
    · have hfin := finite_latticePoints_of_subset_closedBall hK_ball t
      have htsum : (∑' m : Fin 3 → ℤ, (S m).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) =
          (hfin.toFinset.card : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := hfin.toFinset)]
        · have hsum : ∑ m ∈ hfin.toFinset, (S m).indicator (fun _ ↦ (1 : ℝ≥0∞)) t =
              ∑ _m ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun m hm ↦ Set.indicator_of_mem
              (show t ∈ S m from ⟨ht, hfin.mem_toFinset.mp hm⟩) _
          rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
        · intro m hm
          exact Set.indicator_of_notMem
            (show t ∉ S m from fun hmem ↦ hm (hfin.mem_toFinset.mpr hmem.2)) _
      rw [htsum, ENNReal.toReal_natCast, latticePointCount_of_nonneg _ ht,
        ← Set.ncard_coe_finset, hfin.coe_toFinset]
    · have hzero : (fun m ↦ (S m).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) = fun _ ↦ 0 := by
        ext m; exact Set.indicator_of_notMem (show t ∉ S m from fun h ↦ ht h.1) _
      simp [latticePointCount_of_neg _ (not_le.mp ht), hzero]
  have hfull : Measurable (latticePointDiscrepancy K) := by
    rw [show latticePointDiscrepancy K = _ from funext (latticePointDiscrepancy_def K)]
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact (hcnt_eq ▸ htsum_meas).sub (measurable_const.mul (measurable_id.pow_const _))
  exact hfull.stronglyMeasurable.aestronglyMeasurable.restrict

/-- Dyadic shell upper bound on the inverse squared norms of nonzero integer lattice points in
`ℝ^3`: `∑_{0 < \|m\| ≤ R} \|m\|⁻² ≤ 250 * R` for all `1 ≤ R`. -/
theorem sum_inv_norm_sq_int3_le :
    ∀ R : ℝ, 1 ≤ R →
      ∑ m ∈ (intThreeBox R).filter
          (fun m ↦ m ≠ 0 ∧ ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ≤ R),
        (‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2)⁻¹ ≤ 250 * R := by
  intro R hR
  let N : ℕ := Nat.clog 2 (Nat.floor R + 1)
  have hN_pos : 0 < N := Nat.clog_pos (by decide) (Nat.lt_add_of_pos_left (Nat.floor_pos.mpr hR))
  have hR_lt : R < (2 : ℝ) ^ N := by
    have hle : Nat.floor R + 1 ≤ 2 ^ N := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mp le_rfl
    exact (Nat.lt_floor_add_one R).trans_le (by exact_mod_cast hle)
  have hpow_le : (2 : ℝ) ^ (N - 1) ≤ R := by
    have hnot : ¬ Nat.floor R + 1 ≤ 2 ^ (N - 1) := by
      rw [← Nat.clog_le_iff_le_pow (b := 2) (by decide)]
      exact (Nat.sub_lt hN_pos zero_lt_one).not_ge
    have hle_nat : 2 ^ (N - 1) ≤ Nat.floor R := Nat.lt_succ_iff.mp (not_le.mp hnot)
    exact (by exact_mod_cast hle_nat : (2 : ℝ) ^ (N - 1) ≤ Nat.floor R).trans
      (Nat.floor_le (by linarith))
  let S := (intThreeBox R).filter (fun m ↦ m ≠ 0 ∧ ‖intVec m‖ ≤ R)
  let shell : ℕ → Finset (Fin 3 → ℤ) := fun j ↦
    S.filter fun m ↦ (2 : ℝ) ^ j ≤ ‖intVec m‖ ∧ ‖intVec m‖ < (2 : ℝ) ^ (j + 1)
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint shell := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    have hi := (Finset.mem_filter.mp hmi).2
    have hj := (Finset.mem_filter.mp hmj).2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
      linarith
    · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hlt
      linarith
  have hsub : S ⊆ (Finset.range N).biUnion shell := by
    intro m hm
    obtain ⟨_, hm_ne, hm_le⟩ := Finset.mem_filter.mp hm
    have hm_ge1 : (1 : ℝ) ≤ ‖intVec m‖ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hm_ne
      have hi1 : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      exact hi1.trans (by simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec m) i)
    let k : ℕ := Nat.floor ‖intVec m‖
    have hk_pos : 0 < k := Nat.floor_pos.mpr hm_ge1
    let j : ℕ := Nat.log 2 k
    have hj_lo : (2 : ℝ) ^ j ≤ ‖intVec m‖ :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hk_pos.ne' : (2 : ℝ) ^ j ≤ k).trans
        (Nat.floor_le (by positivity))
    have hj_hi : ‖intVec m‖ < (2 : ℝ) ^ (j + 1) := by
      have h1 : k + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) k
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h1)
    have hj_lt : j < N := by
      have hk_lt : k < 2 ^ N := by
        exact_mod_cast (Nat.floor_le (by positivity)).trans_lt (hm_le.trans_lt hR_lt)
      exact (Nat.log_lt_iff_lt_pow (by decide) hk_pos.ne').mpr hk_lt
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hm, hj_lo, hj_hi⟩⟩
  have hsum_le : ∑ m ∈ S, (‖intVec m‖ ^ 2)⁻¹ ≤
      ∑ j ∈ Finset.range N, ∑ m ∈ shell j, (‖intVec m‖ ^ 2)⁻¹ := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hshell_le : ∀ j ∈ Finset.range N,
      ∑ m ∈ shell j, (‖intVec m‖ ^ 2)⁻¹ ≤ 125 * (2 : ℝ) ^ j := fun j _ ↦ by
    have hbox_sub : shell j ⊆
        Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ) := by
      intro m hm
      have hhi : ‖intVec m‖ ≤ (2 : ℝ) ^ (j + 1) := (Finset.mem_filter.mp hm).2.2.le
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hnorm_i : |(m i : ℝ)| ≤ ‖intVec m‖ := by
        simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec m) i
      have h1 : |(m i : ℝ)| ≤ (2 : ℝ) ^ (j + 1) := hnorm_i.trans hhi
      rw [abs_le] at h1
      have hlo : ((-(2 ^ (j + 1) : ℤ) : ℤ) : ℝ) ≤ (m i : ℝ) := by push_cast; linarith [h1.1]
      have hhi' : (m i : ℝ) ≤ ((2 ^ (j + 1) : ℤ) : ℝ) := by push_cast; linarith [h1.2]
      exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi'⟩
    have hcard_le : ((shell j).card : ℝ) ≤ 125 * ((2 : ℝ) ^ j) ^ 3 := by
      refine (Nat.cast_le.mpr (Finset.card_le_card hbox_sub)).trans ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow, Int.card_Icc]
      have hpos_int : (0 : ℤ) ≤ (2 ^ (j + 1) : ℤ) + 1 - -(2 ^ (j + 1) : ℤ) := by
        linarith [pow_pos (by decide : (0 : ℤ) < 2) (j + 1)]
      have hnat : (((2 ^ (j + 1) + 1 - -(2 ^ (j + 1) : ℤ)).toNat : ℝ)) =
          (((2 ^ (j + 1) + 1 - -(2 ^ (j + 1) : ℤ) : ℤ) : ℝ)) := by
        exact_mod_cast Int.toNat_of_nonneg hpos_int
      rw [hnat]
      have hlin : (((2 ^ (j + 1) + 1 - -(2 ^ (j + 1) : ℤ) : ℤ) : ℝ)) ≤ 5 * (2 : ℝ) ^ j := by
        push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
      simpa [mul_pow, show (5 : ℝ) ^ 3 = 125 by norm_num] using
        pow_le_pow_left₀ (by positivity) hlin 3
    calc ∑ m ∈ shell j, (‖intVec m‖ ^ 2)⁻¹
        ≤ ∑ _m ∈ shell j, (((2 : ℝ) ^ j) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun m hm ↦ inv_anti₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hm).2.1 2)
      _ = ((shell j).card : ℝ) * (((2 : ℝ) ^ j) ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (125 * ((2 : ℝ) ^ j) ^ 3) * (((2 : ℝ) ^ j) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 125 * (2 : ℝ) ^ j := by
          have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num); field_simp [h2j]
  have hgeom : ∑ j ∈ Finset.range N, 125 * (2 : ℝ) ^ j ≤ 250 * R := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) N]
    have hpow2 : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel hN_pos, pow_succ']
    calc 125 * (((2 : ℝ) ^ N - 1) / (2 - 1)) ≤ 125 * (2 : ℝ) ^ N := by linarith
      _ = 250 * (2 : ℝ) ^ (N - 1) := by rw [hpow2]; ring
      _ ≤ 250 * R := by gcongr
  exact hsum_le.trans ((Finset.sum_le_sum hshell_le).trans hgeom)

end PaperLib.AnalyticNumberTheory

/-! ### 2. Strict Convexity from Positive Gauss Curvature and Isometry Invariance -/

namespace PaperLib.SpaceForm

open _root_.SpaceForm

private lemma inj_of_fderiv_iso {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanAmbient n}
    (hIso : ∀ v w, ⟪f v, f w⟫ = ⟪v, w⟫) : Function.Injective f := fun v w hvw ↦ by
  have h0 : ‖f (v - w)‖ = 0 := by rw [map_sub, hvw, sub_self, norm_zero]
  have h1 : ‖v - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← hIso, real_inner_self_eq_norm_sq, h0, zero_pow two_ne_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))

private lemma exists_boundaryChart_signedDist {n : ℕ} {K : Set (EuclideanAmbient n)}
    {p : EuclideanAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    (hc : IsEuclideanBoundaryChart K p φ ν) :
    ∃ S : EuclideanAmbient n → ℝ,
      ContDiffAt ℝ ⊤ S p ∧ HasFDerivAt S (innerSL ℝ (ν 0)) p ∧
      (∀ᶠ x in 𝓝 p, x ∈ K ↔ S x ≤ 0) := by
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, hνd, hν_orth, hIso, _, _, hmem⟩
  let L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanAmbient n :=
    (fderiv ℝ φ 0).comp (ContinuousLinearMap.fst ℝ _ _) +
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (ν 0)
  let L_inv : EuclideanAmbient n →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (fderiv ℝ φ 0).adjoint.prod (innerSL ℝ (ν 0))
  have hν0_norm : ‖ν 0‖ = 1 := (hν_orth 0 (Metric.mem_ball_self hr)).1
  have hφν0 : ∀ v, ⟪ν 0, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    rw [real_inner_comm]; exact (hν_orth 0 (Metric.mem_ball_self hr)).2 v
  have hleft : ∀ q, L_inv (L q) = q := by
    rintro ⟨v, t⟩; apply Prod.ext
    · apply ext_inner_right ℝ; intro w
      change ⟪(fderiv ℝ φ 0).adjoint (fderiv ℝ φ 0 v + t • ν 0), w⟫ = ⟪v, w⟫
      rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_smul_left,
        hφν0 w, mul_zero, add_zero, hIso v w]
    · change ⟪ν 0, fderiv ℝ φ 0 v + t • ν 0⟫ = t
      rw [inner_add_right, real_inner_smul_right, hφν0 v, zero_add,
        real_inner_self_eq_norm_sq, hν0_norm, one_pow, mul_one]
  have hL_inj : Function.Injective L := fun q₁ q₂ h ↦ by
    have := congrArg L_inv h; rwa [hleft q₁, hleft q₂] at this
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).mp hL_inj
  have hright : ∀ x, L (L_inv x) = x := fun x ↦ by obtain ⟨q, rfl⟩ := hL_surj x; rw [hleft q]
  let L_equiv := ContinuousLinearEquiv.equivOfInverse L L_inv hleft hright
  let Ψ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanAmbient n := fun q ↦ φ q.1 + q.2 • ν q.1
  have hφ_at : ContDiffAt ℝ ⊤ φ 0 := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hν_at : ContDiffAt ℝ ⊤ ν 0 := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  let p₀ : EuclideanSpace ℝ (Fin n) × ℝ := (0, 0)
  have hΨ_at : ContDiffAt ℝ ⊤ Ψ p₀ :=
    (hφ_at.comp p₀ contDiffAt_fst).add (contDiffAt_snd.smul (hν_at.comp p₀ contDiffAt_fst))
  have hΨ_deriv : HasFDerivAt Ψ (L_equiv : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] _) p₀ := by
    have h1 := ((hφ_at.differentiableAt (by simp)).hasFDerivAt).comp p₀
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (p := p₀))
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ q.2 • ν q.1)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (ν 0)) p₀ :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (p := p₀)).smul
        (((hν_at.differentiableAt (by simp)).hasFDerivAt).comp p₀
          (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
            (p := p₀)))).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀])
    exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [L_equiv, L])
  have hstrict := hΨ_at.hasStrictFDerivAt hΨ_deriv (by simp)
  let e := hΨ_at.toOpenPartialHomeomorph Ψ hΨ_deriv (by simp)
  let S : EuclideanAmbient n → ℝ := fun x ↦ (e.symm x).2
  have hΨ0 : Ψ p₀ = p := by simp [Ψ, p₀, hφ0]
  refine ⟨S, contDiffAt_snd.comp p (by rw [← hΨ0]; exact hΨ_at.to_localInverse hΨ_deriv (by simp)),
    ?_, ?_⟩
  · have hd : HasFDerivAt e.symm (L_equiv.symm : EuclideanAmbient n →L[ℝ] _) p := by
      rw [← hΨ0]; exact hstrict.to_localInverse.hasFDerivAt
    exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := e.symm p)).comp p hd).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  · have h1 : ∀ᶠ x in 𝓝 p, Ψ (e.symm x) = x := by
      rw [← hΨ0]; exact hstrict.eventually_right_inverse
    have h2 : ∀ᶠ x in 𝓝 p,
        e.symm x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo (-δ) δ := by
      rw [← hΨ0]
      exact hstrict.localInverse_tendsto.eventually
        (prod_mem_nhds (Metric.ball_mem_nhds 0 hr) (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ))
    filter_upwards [h1, h2] with x hx1 hx2
    conv_lhs => rw [← hx1]
    dsimp only [Ψ, S]
    exact hmem (e.symm x).1 hx2.1 (e.symm x).2 hx2.2

private lemma signedDist_comp_chart_eq_zero {n : ℕ} {K : Set (EuclideanAmbient n)}
    {p : EuclideanAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    {S : EuclideanAmbient n → ℝ} (hS_cd : ContDiffAt ℝ ⊤ S p)
    (hS_mem : ∀ᶠ x in 𝓝 p, x ∈ K ↔ S x ≤ 0) (hc : IsEuclideanBoundaryChart K p φ ν) :
    ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), S (φ y) = 0 := by
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, _, _, _, _, hmem⟩
  have hS_ev_cont : ∀ᶠ x in 𝓝 p, ContinuousAt S x :=
    ((hS_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).eventually (by simp)).mono
      fun _ hx ↦ hx.continuousAt
  have hcomb : ∀ᶠ x in 𝓝 (φ 0),
      (x ∈ K ↔ S x ≤ 0) ∧ ContinuousAt S x ∧ (∀ᶠ z in 𝓝 x, z ∈ K ↔ S z ≤ 0) := by
    rw [hφ0]; exact hS_mem.and (hS_ev_cont.and (eventually_eventually_nhds.mpr hS_mem))
  have hφ_at := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).continuousAt
  filter_upwards [Metric.ball_mem_nhds 0 hr, hφ_at.tendsto.eventually hcomb]
    with y hy ⟨hiff, hS_at, hy_nhds⟩
  refine le_antisymm (hiff.mp (by simpa using (hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).mpr le_rfl)) ?_
  have htend : Tendsto (fun s : ℝ ↦ φ y + s • ν y) (𝓝[>] 0) (𝓝 (φ y)) := by
    have hcont : Continuous (fun s : ℝ ↦ φ y + s • ν y) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hS_at.tendsto.comp htend) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ, htend.eventually hy_nhds] with s hs hs_iff
  have hout : ¬ (φ y + s • ν y ∈ K) := by
    rw [hmem y hy s ⟨by linarith [hs.1], hs.2⟩]; linarith [hs.1]
  exact le_of_lt (not_le.mp fun h0 ↦ hout (hs_iff.mpr h0))

private lemma shapeOperator_inner_eq_hessian {n : ℕ} {K : Set (EuclideanAmbient n)}
    {p : EuclideanAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    {S : EuclideanAmbient n → ℝ} {w₀ : EuclideanAmbient n}
    (hS_cd : ContDiffAt ℝ 2 S p) (hS_fd : HasFDerivAt S (innerSL ℝ w₀) p)
    (hSφ : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), S (φ y) = 0)
    (hc : IsEuclideanBoundaryChart K p φ ν) (hw₀ : ν 0 = w₀) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ =
      fderiv ℝ (fderiv ℝ S) p (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) := by
  obtain ⟨r, hr, _, _, _, _, _, hφ0, hφd, _, hν_orth, hIso, _, _, _⟩ := hc
  have hφ2 : ContDiffAt ℝ 2 φ 0 := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hInj := inj_of_fderiv_iso hIso
  have h0 : fderiv ℝ (fderiv ℝ (S ∘ φ)) 0 v w = 0 := by
    have hEq : (S ∘ φ) =ᶠ[𝓝 0] (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) := hSφ
    have h1 : fderiv ℝ (S ∘ φ) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      (eventually_eventually_nhds.mpr hEq).mono fun _ hx ↦ by
        rw [Filter.EventuallyEq.fderiv_eq hx]; simp
    rw [Filter.EventuallyEq.fderiv_eq h1]; simp
  have hc' := TauCeti.fderiv_fderiv_comp_apply (f := S) (φ := φ) (b := 0)
    (by rwa [hφ0]) hφ2 v w
  rw [h0, hφ0, hS_fd.fderiv] at hc'
  have hS_in : ⟪fderiv ℝ φ 0 (TauCeti.shapeOperator φ 0 (-ν 0) v), fderiv ℝ φ 0 w⟫ =
      ⟪-ν 0, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ := by
    rw [TauCeti.inner_fderiv_shapeOperator_apply hInj]
    refine TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal ?_ v w
    rintro x ⟨u, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, inner_neg_right]
    rw [(hν_orth 0 (Metric.mem_ball_self hr)).2 u, neg_zero]
  rw [hIso] at hS_in
  rw [hS_in, hw₀]
  simp only [innerSL_apply_apply, inner_neg_left] at hc' ⊢
  linarith

private lemma pos_eigenvalues_of_boundaryChart_congr {n : ℕ} {K : Set (EuclideanAmbient n)}
    {p : EuclideanAmbient n} {φ₁ ν₁ φ₂ ν₂ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    (hc₁ : IsEuclideanBoundaryChart K p φ₁ ν₁) (hc₂ : IsEuclideanBoundaryChart K p φ₂ ν₂)
    {hS₁ : (TauCeti.shapeOperator φ₁ 0 (-ν₁ 0)).IsSymmetric}
    {hS₂ : (TauCeti.shapeOperator φ₂ 0 (-ν₂ 0)).IsSymmetric}
    (hpos₁ : ∀ i : Fin n, 0 < hS₁.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i) :
    ∀ i : Fin n, 0 < hS₂.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i := by
  obtain ⟨S₁, hS₁_cd, hS₁_fd, hS₁_mem⟩ := exists_boundaryChart_signedDist hc₁
  have hS₁φ₁ := signedDist_comp_chart_eq_zero hS₁_cd hS₁_mem hc₁
  have hS₁φ₂ := signedDist_comp_chart_eq_zero hS₁_cd hS₁_mem hc₂
  have hc₁' := hc₁
  obtain ⟨r₁, hr₁, _, _, _, _, _, _, _, _, hν₁_orth, hIso₁, _, _, _⟩ := hc₁'
  have hc₂' := hc₂
  obtain ⟨r₂, hr₂, δ₂, hδ₂, _, _, _, hφ₂0, hφ₂d, _, hν₂_orth, hIso₂, _, _, hmem₂⟩ := hc₂'
  have hφ₂2 : ContDiffAt ℝ 2 φ₂ 0 := (hφ₂d.contDiffAt (Metric.ball_mem_nhds 0 hr₂)).of_le (by simp)
  have hInj₁ := inj_of_fderiv_iso hIso₁
  have hInj₂ := inj_of_fderiv_iso hIso₂
  have hν₁_orth₂ : ∀ v, ⟪ν₁ 0, fderiv ℝ φ₂ 0 v⟫ = 0 := fun v ↦ by
    have hcomp := (show HasFDerivAt S₁ (innerSL ℝ (ν₁ 0)) (φ₂ 0) by rwa [hφ₂0]).comp 0
      (hφ₂2.differentiableAt (by simp)).hasFDerivAt
    have h0 : fderiv ℝ (S₁ ∘ φ₂) 0 = 0 := by
      have hEq : (S₁ ∘ φ₂) =ᶠ[𝓝 0] (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) := hS₁φ₂
      rw [Filter.EventuallyEq.fderiv_eq hEq]; simp
    simpa using congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
      (hcomp.fderiv.symm.trans h0)
  have hν_eq : ν₁ 0 = ν₂ 0 := by
    have hν₁_mem : ν₁ 0 ∈ (fderiv ℝ φ₂ 0).rangeᗮ := by
      rintro _ ⟨v, rfl⟩; rw [real_inner_comm]; exact hν₁_orth₂ v
    have hν₂_mem : ν₂ 0 ∈ (fderiv ℝ φ₂ 0).rangeᗮ := by
      rintro _ ⟨v, rfl⟩; exact (hν₂_orth 0 (Metric.mem_ball_self hr₂)).2 v
    have hν₁_norm : ‖ν₁ 0‖ = 1 := (hν₁_orth 0 (Metric.mem_ball_self hr₁)).1
    have hν₂_norm : ‖ν₂ 0‖ = 1 := (hν₂_orth 0 (Metric.mem_ball_self hr₂)).1
    have hdim_orth : Module.finrank ℝ (fderiv ℝ φ₂ 0).rangeᗮ = 1 := by
      have h1 := (fderiv ℝ φ₂ 0).range.finrank_add_finrank_orthogonal
      have hdom : Module.finrank ℝ (fderiv ℝ φ₂ 0).range = n := by
        rw [LinearMap.finrank_range_of_inj hInj₂, finrank_euclideanSpace_fin]
      have hamb : Module.finrank ℝ (EuclideanAmbient n) = n + 1 := finrank_euclideanSpace_fin
      omega
    have hspan : Submodule.span ℝ {ν₂ 0} = (fderiv ℝ φ₂ 0).rangeᗮ :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hν₂_mem))
        (by rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hν₂_norm), hdim_orth])
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hν₁_mem) with ⟨c, hc⟩
    have hc_sq : c ^ 2 = 1 := by
      have h := congrArg (fun x ↦ ‖x‖ ^ 2) hc
      rw [norm_smul, hν₂_norm, mul_one, hν₁_norm, one_pow, Real.norm_eq_abs, sq_abs] at h; exact h
    have hc_nn : 0 ≤ c := by
      let γ : ℝ → EuclideanAmbient n := fun t ↦ p + t • ν₂ 0
      have hγ : HasDerivAt γ (ν₂ 0) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (ν₂ 0)).const_add p).congr_deriv (one_smul ℝ (ν₂ 0))
      have hS₁_fd' : HasFDerivAt S₁ (innerSL ℝ (ν₁ 0)) (γ 0) := by simpa [γ] using hS₁_fd
      have hg : HasDerivAt (S₁ ∘ γ) ⟪ν₁ 0, ν₂ 0⟫ 0 := hS₁_fd'.comp_hasDerivAt 0 hγ
      have hg0 : (S₁ ∘ γ) 0 = 0 := by simpa [γ, hφ₂0] using hS₁φ₂.self_of_nhds
      have hg_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (S₁ ∘ γ) t := by
        have htend : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
          simpa [γ] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsGT hδ₂, htend.eventually hS₁_mem] with t ht ht_iff
        have hout : ¬ (γ t ∈ K) := by
          rw [show γ t = φ₂ 0 + t • ν₂ 0 by simp [γ, hφ₂0],
            hmem₂ 0 (Metric.mem_ball_self hr₂) t ⟨by linarith [ht.1], ht.2⟩]
          linarith [ht.1]
        exact le_of_lt (not_le.mp fun hle ↦ hout (ht_iff.mpr hle))
      have hderiv_nn : 0 ≤ ⟪ν₁ 0, ν₂ 0⟫ := by
        refine ge_of_tendsto hg.tendsto_slope_zero_right ?_
        filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin, hg_pos]
          with t ht hgt
        rw [hg0, sub_zero, smul_eq_mul]
        exact by simpa using mul_nonneg (inv_nonneg.mpr ht.le) hgt
      have hc_in : ⟪ν₁ 0, ν₂ 0⟫ = c := by
        rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₂_norm, one_pow, mul_one]
      rwa [← hc_in]
    rw [← hc, show c = 1 by nlinarith, one_smul]
  have hS₁2 : ContDiffAt ℝ 2 S₁ p := hS₁_cd.of_le (by simp)
  have h2nd₁ := shapeOperator_inner_eq_hessian hS₁2 hS₁_fd hS₁φ₁ hc₁ rfl
  have h2nd₂ := shapeOperator_inner_eq_hessian hS₁2 hS₁_fd hS₁φ₂ hc₂ hν_eq.symm
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ φ₁ 0).adjoint.comp (fderiv ℝ φ₂ 0)
  have hrange_eq : (fderiv ℝ φ₁ 0).range = (ℝ ∙ ν₁ 0)ᗮ := by
    have hle : (fderiv ℝ φ₁ 0).range ≤ (ℝ ∙ ν₁ 0)ᗮ := by
      rintro _ ⟨v, rfl⟩; rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (hν₁_orth 0 (Metric.mem_ball_self hr₁)).2 v
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := (ℝ ∙ ν₁ 0).finrank_add_finrank_orthogonal
    have hν₁_norm : ‖ν₁ 0‖ = 1 := (hν₁_orth 0 (Metric.mem_ball_self hr₁)).1
    rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hν₁_norm)] at h1
    have hdom : Module.finrank ℝ (fderiv ℝ φ₁ 0).range = n := by
      rw [LinearMap.finrank_range_of_inj hInj₁, finrank_euclideanSpace_fin]
    have hamb : Module.finrank ℝ (EuclideanAmbient n) = n + 1 := finrank_euclideanSpace_fin
    omega
  have hT_eq : ∀ v, fderiv ℝ φ₁ 0 (T v) = fderiv ℝ φ₂ 0 v := fun v ↦ by
    have hmem_orth : fderiv ℝ φ₂ 0 v ∈ (ℝ ∙ ν₁ 0)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]; exact hν₁_orth₂ v
    obtain ⟨u, hu⟩ : fderiv ℝ φ₂ 0 v ∈ (fderiv ℝ φ₁ 0).range := by rwa [hrange_eq]
    have hadj : (fderiv ℝ φ₁ 0).adjoint (fderiv ℝ φ₁ 0 u) = u := by
      apply ext_inner_right ℝ; intro w; rw [ContinuousLinearMap.adjoint_inner_left, hIso₁ u w]
    simp only [ContinuousLinearMap.coe_coe] at hu
    change (fderiv ℝ φ₁ 0) ((fderiv ℝ φ₁ 0).adjoint (fderiv ℝ φ₂ 0 v)) = fderiv ℝ φ₂ 0 v
    rw [← hu]
    exact congrArg (fderiv ℝ φ₁ 0) hadj
  have hT_inj : Function.Injective T := fun v w hvw ↦ hInj₂ (by rw [← hT_eq v, ← hT_eq w, hvw])
  intro i
  let v := hS₂.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i
  have hv_ne : v ≠ 0 := (hS₂.eigenvectorBasis _).orthonormal.ne_zero i
  have hTv_ne : T v ≠ 0 := fun h0 ↦ hv_ne (hT_inj (h0.trans (map_zero T).symm))
  have heig_val : ⟪v, TauCeti.shapeOperator φ₂ 0 (-ν₂ 0) v⟫ =
      hS₂.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i := by
    rw [hS₂.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      (hS₂.eigenvectorBasis _).orthonormal.1 i]
    simp
  have hquad₁ : 0 < ⟪T v, TauCeti.shapeOperator φ₁ 0 (-ν₁ 0) (T v)⟫ := by
    let b := hS₁.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    have hsum : ⟪T v, TauCeti.shapeOperator φ₁ 0 (-ν₁ 0) (T v)⟫ =
        ∑ k : Fin n, hS₁.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) k *
          (b.repr (T v) k) ^ 2 := by
      rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrepr : b.repr (TauCeti.shapeOperator φ₁ 0 (-ν₁ 0) (T v)) k =
          hS₁.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) k * b.repr (T v) k := by
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
          ← hS₁ (b k) (T v),
          hS₁.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) k,
          real_inner_smul_left]
        rfl
      rw [hrepr]; ring
    rw [hsum]
    have hne0 : ∃ k : Fin n, b.repr (T v) k ≠ 0 := by
      by_contra h; push Not at h
      exact hTv_ne (b.repr.injective ((by ext k; exact h k : b.repr (T v) = 0).trans
        (map_zero b.repr).symm))
    obtain ⟨k₀, hk₀⟩ := hne0
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hpos₁ k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ _, mul_pos (hpos₁ k₀) (sq_pos_of_ne_zero hk₀)⟩
  have heq : ⟪v, TauCeti.shapeOperator φ₂ 0 (-ν₂ 0) v⟫ =
      ⟪T v, TauCeti.shapeOperator φ₁ 0 (-ν₁ 0) (T v)⟫ := by
    conv_lhs => rw [real_inner_comm]
    rw [h2nd₂ v v, ← hT_eq v, ← h2nd₁ (T v) (T v)]
    conv_rhs => rw [real_inner_comm]
  linarith

private lemma isEuclideanBoundaryChart_image {n : ℕ}
    (U : EuclideanAmbient n ≃ₗᵢ[ℝ] EuclideanAmbient n)
    {K : Set (EuclideanAmbient n)} {p : EuclideanAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    (hc : IsEuclideanBoundaryChart K p φ ν) :
    IsEuclideanBoundaryChart (U '' K) (U p) (U ∘ φ) (U ∘ ν) := by
  rcases hc with ⟨r, hr, δ, hδ, V, hVo, hpV, hφ0, hφd, hνd, hν_orth, hIso, hInj, hImg, hmem⟩
  have hU_coe : ∀ z : EuclideanAmbient n, U.toContinuousLinearMap z = U z := fun _ ↦ rfl
  refine ⟨r, hr, δ, hδ, U '' V, U.toHomeomorph.isOpenMap _ hVo, mem_image_of_mem U hpV,
    by simp [hφ0], U.toContinuousLinearMap.contDiff.comp_contDiffOn hφd,
    U.toContinuousLinearMap.contDiff.comp_contDiffOn hνd, fun y hy ↦ ?_, fun v w ↦ ?_,
    fun q₁ hq₁ q₂ hq₂ heq ↦ hInj hq₁ hq₂ (U.injective (by simpa [map_add, map_smul] using heq)),
    ?_, fun y hy s hs ↦ ?_⟩
  · have hfd : fderiv ℝ (U ∘ φ) y = U.toContinuousLinearMap.comp (fderiv ℝ φ y) :=
      (U.toContinuousLinearMap.hasFDerivAt.comp y
        ((hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
          (by simp)).hasFDerivAt).fderiv
    refine ⟨by simpa using (hν_orth y hy).1, fun v ↦ ?_⟩
    rw [hfd, ContinuousLinearMap.comp_apply, Function.comp_apply, hU_coe, U.inner_map_map]
    exact (hν_orth y hy).2 v
  · have hfd : fderiv ℝ (U ∘ φ) 0 = U.toContinuousLinearMap.comp (fderiv ℝ φ 0) :=
      (U.toContinuousLinearMap.hasFDerivAt.comp 0
        ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt
          (by simp)).hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hU_coe,
      hU_coe, U.inner_map_map]
    exact hIso v w
  · ext x; simp only [mem_image, Function.comp_apply]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨φ q.1 + q.2 • ν q.1, ?_, by simp [map_add, map_smul]⟩
      rw [← hImg]; exact ⟨q, hq, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← hImg] at hz; rcases hz with ⟨q, hq, rfl⟩
      exact ⟨q, hq, by simp [map_add, map_smul]⟩
  · have heq : (U ∘ φ) y + s • (U ∘ ν) y = U (φ y + s • ν y) := by simp [map_add, map_smul]
    rw [heq, U.injective.mem_set_image]
    exact hmem y hy s hs

private lemma isEuclideanStrictConvex_linearIsometryEquiv {n : ℕ}
    (U : EuclideanAmbient n ≃ₗᵢ[ℝ] EuclideanAmbient n) {K : Set (EuclideanAmbient n)}
    (hK : IsEuclideanStrictConvex K) : IsEuclideanStrictConvex (U '' K) := by
  have hsm : IsSmoothEuclideanDomain (U '' K) := by
    refine ⟨hK.1.1.image U.continuous, ?_, fun p' hp' ↦ ?_⟩
    · rw [← U.coe_toHomeomorph, ← Homeomorph.image_interior]; exact hK.1.2.1.image U
    · rw [← U.coe_toHomeomorph, ← Homeomorph.image_frontier] at hp'
      rcases hp' with ⟨p, hp, rfl⟩
      obtain ⟨φ, ν, hc⟩ := hK.1.2.2 p hp
      exact ⟨U ∘ φ, U ∘ ν, isEuclideanBoundaryChart_image U hc⟩
  refine ⟨hsm, fun p' hp' ↦ ?_⟩
  have hp'_fr := hp'
  rw [← U.coe_toHomeomorph, ← Homeomorph.image_frontier] at hp'_fr
  rcases hp'_fr with ⟨p, hp, rfl⟩
  dsimp only [LinearIsometryEquiv.coe_toHomeomorph] at hp' ⊢
  obtain ⟨φ₁, ν₁, hc₁, hS₁, heig₁⟩ := euclideanPrincipalCurvatures_spec K p (hK.1.2.2 p hp)
  obtain ⟨φ', ν', hc', hS', heig'⟩ :=
    euclideanPrincipalCurvatures_spec (U '' K) (U p) (hsm.2.2 _ hp')
  have hpos₁ : ∀ i : Fin n, 0 < hS₁.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i :=
    fun i ↦ by rw [← heig₁]; exact hK.2 p hp i
  let φ₂ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := U.symm ∘ φ'
  let ν₂ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := U.symm ∘ ν'
  have hc₂ : IsEuclideanBoundaryChart K p φ₂ ν₂ := by
    have hKeq : U.symm '' (U '' K) = K := by ext x; simp
    have hpeq : U.symm (U p) = p := U.symm_apply_apply p
    simpa [φ₂, ν₂, hKeq, hpeq] using isEuclideanBoundaryChart_image U.symm hc'
  have hS_eq : TauCeti.shapeOperator φ₂ 0 (-ν₂ 0) = TauCeti.shapeOperator φ' 0 (-ν' 0) := by
    obtain ⟨r, hr, _, _, _, _, _, _, hφd, _, hν'_orth, hIso, _, _, _⟩ := hc'
    obtain ⟨r2, hr2, _, _, _, _, _, _, _, _, hν2_orth, _, _, _, _⟩ := hc₂
    have hφ2 : ContDiffAt ℝ 2 φ' 0 := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
    have hInj' := inj_of_fderiv_iso hIso
    have hfd : fderiv ℝ φ₂ 0 = U.symm.toContinuousLinearMap.comp (fderiv ℝ φ' 0) :=
      (U.symm.toContinuousLinearMap.hasFDerivAt.comp 0
        (hφ2.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hInj2 : Function.Injective (fderiv ℝ φ₂ 0) := by
      rw [hfd]; exact U.symm.injective.comp hInj'
    refine ((TauCeti.eq_shapeOperator_iff hInj2).mpr fun v w ↦ ?_).symm
    have h2fd : ∀ a b, fderiv ℝ (fderiv ℝ φ₂) 0 a b = U.symm (fderiv ℝ (fderiv ℝ φ') 0 a b) :=
      fun a b ↦ by
        have hc := TauCeti.fderiv_fderiv_comp_apply (f := U.symm.toContinuousLinearMap)
          (φ := φ') (b := 0) U.symm.toContinuousLinearMap.contDiff.contDiffAt hφ2 a b
        have h0 : fderiv ℝ (fderiv ℝ (U.symm.toContinuousLinearMap : _ → _)) (φ' 0) = 0 := by
          have : fderiv ℝ (U.symm.toContinuousLinearMap : _ → _) =
              fun _ ↦ U.symm.toContinuousLinearMap :=
            funext fun _ ↦ U.symm.toContinuousLinearMap.fderiv
          rw [this]; simp
        rw [h0, U.symm.toContinuousLinearMap.fderiv] at hc
        simpa [φ₂] using hc
    have hUs_coe : ∀ z : EuclideanAmbient n, U.symm.toContinuousLinearMap z = U.symm z :=
      fun _ ↦ rfl
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hUs_coe, hUs_coe, U.symm.inner_map_map,
      TauCeti.inner_fderiv_shapeOperator_apply hInj']
    have hν2_mem : -ν₂ 0 ∈ (fderiv ℝ φ₂ 0).rangeᗮ := by
      rintro x ⟨u, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, inner_neg_right]
      rw [(hν2_orth 0 (Metric.mem_ball_self hr2)).2 u, neg_zero]
    have hν'_mem : -ν' 0 ∈ (fderiv ℝ φ' 0).rangeᗮ := by
      rintro x ⟨u, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, inner_neg_right]
      rw [(hν'_orth 0 (Metric.mem_ball_self hr)).2 u, neg_zero]
    rw [TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν2_mem,
      TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν'_mem, h2fd v w,
      show -ν₂ 0 = U.symm (-ν' 0) from (map_neg U.symm (ν' 0)).symm]
    exact (U.symm.inner_map_map (-ν' 0) (fderiv ℝ (fderiv ℝ φ') 0 v w)).symm
  have hS₂ : (TauCeti.shapeOperator φ₂ 0 (-ν₂ 0)).IsSymmetric := by rw [hS_eq]; exact hS'
  have hpos₂ := pos_eigenvalues_of_boundaryChart_congr hc₁ hc₂ (hS₁ := hS₁) (hS₂ := hS₂) hpos₁
  rw [heig']; intro i; simpa [hS_eq] using hpos₂ i

private lemma second_deriv_nonpos_of_local_max {g : ℝ → ℝ}
    (hg2 : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0) (hle : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hg1 : HasDerivAt g (deriv g 0) 0 := (hg2.differentiableAt (by simp)).hasDerivAt
  have hg'0 : deriv g 0 = 0 := by
    have hge : 0 ≤ deriv g 0 := by
      refine ge_of_tendsto hg1.tendsto_slope_zero_left ?_
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin,
        hle.filter_mono nhdsWithin_le_nhds] with t ht hgt
      rw [hg0, sub_zero, smul_eq_mul]
      exact by simpa using mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.le) hgt
    have hle' : deriv g 0 ≤ 0 := by
      refine le_of_tendsto hg1.tendsto_slope_zero_right ?_
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin,
        hle.filter_mono nhdsWithin_le_nhds] with t ht hgt
      rw [hg0, sub_zero, smul_eq_mul]
      exact by simpa using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hgt
    linarith
  have hg'1 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := by
    have h2_eq : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
    have hfd : HasDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0 1) 0 :=
      ((hg2.fderiv_right (m := 1) h2_eq).differentiableAt (by simp)).hasDerivAt
    have h1 := hfd.clm_apply (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    have hfun : (fun t ↦ fderiv ℝ g t 1) = deriv g := funext fun t ↦ rfl
    rw [hfun] at h1
    exact h1.differentiableAt.hasDerivAt
  have hderiv_pos : ∀ᶠ t in 𝓝[>] 0, 0 < deriv g t := by
    have hgt := hg'1.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin, hgt] with t ht hlt
    rw [hg'0, sub_zero, smul_eq_mul] at hlt
    have hlt' : 0 < t⁻¹ * deriv g t := by simpa using hlt
    exact pos_of_mul_pos_right hlt' (inv_nonneg.mpr ht.le)
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), (0 < t → 0 < deriv g t) ∧ g t ≤ 0 ∧ ContDiffAt ℝ 2 g t :=
    (eventually_nhdsWithin_iff.mp hderiv_pos).and (hle.and (hg2.eventually (by simp)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hdiff_on : ∀ t ∈ Set.Icc (0 : ℝ) (r / 2), HasDerivAt g (deriv g t) t := fun t ht ↦
    ((hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2])).2.2.differentiableAt (by simp)).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) (half_pos hr)
    (fun t ht ↦ (hdiff_on t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdiff_on t ⟨ht.1.le, ht.2.le⟩)
  have hderiv_c : 0 < deriv g c :=
    (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]
      linarith [hc.2])).1 hc.1
  have hgt_le : g (r / 2) ≤ 0 :=
    (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (half_pos hr).le]
      linarith)).2.1
  rw [hg0, sub_zero, sub_zero] at hslope
  have hmul : g (r / 2) = deriv g c * (r / 2) := by
    field_simp [(half_pos hr).ne'] at hslope ⊢; linarith
  linarith [mul_pos hderiv_c (half_pos hr)]

/-- A smooth bounded convex body `K ⊂ ℝ^3` whose Gauss curvature `κ₁ κ₂` is strictly positive at
every boundary point is strictly convex (`SpaceForm.IsEuclideanStrictConvex (K : Set _)`). -/
theorem isEuclideanStrictConvex_of_pos_gaussCurvature
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hsm : IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hpos : ∀ p ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
      0 < ∏ i : Fin 2, euclideanPrincipalCurvatures (K : Set (EuclideanSpace ℝ (Fin 3))) p i) :
    IsEuclideanStrictConvex (K : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨hsm, fun p hp ↦ ?_⟩
  obtain ⟨φ, ν, hc, hSymm, heig⟩ := euclideanPrincipalCurvatures_spec _ p (hsm.2.2 p hp)
  obtain ⟨S, hS_cd, hS_fd, hS_mem⟩ := exists_boundaryChart_signedDist hc
  have hS0 : S p = 0 := by
    have h0 := (signedDist_comp_chart_eq_zero hS_cd hS_mem hc).self_of_nhds
    obtain ⟨_, _, _, _, _, _, _, hφ0, _, _, _, _, _, _, _⟩ := hc; simpa [hφ0] using h0
  have hc' := hc
  obtain ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, hν_orth, hIso, _, _, hmem⟩ := hc'
  have hp_mem : p ∈ K := by
    simpa [hφ0] using (hmem 0 (Metric.mem_ball_self hr) 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).mpr le_rfl
  have hsupp : ∀ x ∈ K, ⟪ν 0, x - p⟫ ≤ 0 := fun x hx ↦ by
    by_contra hgt; push Not at hgt
    let γ : ℝ → EuclideanAmbient 2 := fun t ↦ p + t • (x - p)
    have hγ : HasDerivAt γ (x - p) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (x - p)).const_add p).congr_deriv (one_smul ℝ (x - p))
    have hS_fd' : HasFDerivAt S (innerSL ℝ (ν 0)) (γ 0) := by simpa [γ] using hS_fd
    have hg : HasDerivAt (S ∘ γ) ⟪ν 0, x - p⟫ 0 := hS_fd'.comp_hasDerivAt 0 hγ
    have hslope := hg.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hgt)
    have htend : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
      simpa [γ] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpos0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, ht0, ht1, hiff, hsl⟩ :=
      (hpos0.and (hlt1.and ((htend.eventually hS_mem).and hslope))).exists
    have hγ_mem : γ t ∈ K := by
      rw [show γ t = (1 - t) • p + t • x from by simp only [γ]; module]
      exact K.convex hp_mem hx (by linarith [ht1.2]) ht0.le (by ring)
    have hS_le : S (γ t) ≤ 0 := hiff.mp hγ_mem
    simp only [Function.comp_apply, show γ 0 = p from by simp [γ], hS0, sub_zero,
      smul_eq_mul, zero_add] at hsl
    linarith [pos_of_mul_pos_right hsl (inv_nonneg.mpr ht0.le)]
  have hInj := inj_of_fderiv_iso hIso
  have hnonneg_quad : ∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ ⟪v, TauCeti.shapeOperator φ 0 (-ν 0) v⟫ := fun v ↦ by
    let g : ℝ → ℝ := fun t ↦ ⟪ν 0, φ (t • v) - p⟫
    have hφ2 : ContDiffAt ℝ 2 φ 0 := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
    have hφ2_at : ContDiffAt ℝ 2 φ ((0 : ℝ) • v) := by simpa using hφ2
    have hsmul : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • v) 0 :=
      (contDiffAt_id (𝕜 := ℝ) (E := ℝ)).smul contDiffAt_const
    have hg2 : ContDiffAt ℝ 2 g 0 :=
      (innerSL ℝ (ν 0)).contDiff.contDiffAt.comp 0 ((hφ2_at.comp 0 hsmul).sub contDiffAt_const)
    have hg0 : g 0 = 0 := by simp [g, hφ0]
    have hle : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ 0 := by
      have htend : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ t • v) := by fun_prop
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hr)] with t ht
      exact hsupp (φ (t • v))
        (by simpa using (hmem (t • v) ht 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).mpr le_rfl)
    have h2_le := second_deriv_nonpos_of_local_max hg2 hg0 hle
    have h2_eq : deriv (deriv g) 0 = ⟪ν 0, fderiv ℝ (fderiv ℝ φ) 0 v v⟫ := by
      have hφ_ev : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 φ (t • v) :=
        ((continuousAt_id : ContinuousAt id (0 : ℝ)).smul continuousAt_const).tendsto.eventually
          (by simpa using hφ2.eventually (by simp))
      have hdg : deriv g =ᶠ[𝓝 0] fun t ↦ ⟪ν 0, fderiv ℝ φ (t • v) v⟫ := by
        filter_upwards [hφ_ev] with t ht
        have hlin : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
          simpa using (hasDerivAt_id t).smul_const v
        have hφt : HasDerivAt (fun s : ℝ ↦ φ (s • v)) (fderiv ℝ φ (t • v) v) t :=
          (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlin
        have hgt : HasDerivAt g ⟪ν 0, fderiv ℝ φ (t • v) v⟫ t :=
          (innerSL ℝ (ν 0)).hasFDerivAt.comp_hasDerivAt t (hφt.sub_const p)
        exact hgt.deriv
      have hfd1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (t • v)) (fderiv ℝ (fderiv ℝ φ) 0 v) 0 := by
        have h2_eq : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
        have h1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0) ((0 : ℝ) • v) := by
          simpa using ((hφ2.fderiv_right (m := 1) h2_eq).differentiableAt (by simp)).hasFDerivAt
        have hlin : HasDerivAt (fun s : ℝ ↦ s • v) v (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
        exact h1.comp_hasDerivAt 0 hlin
      have hfd2 : HasDerivAt (fun t : ℝ ↦ ⟪ν 0, fderiv ℝ φ (t • v) v⟫)
          ⟪ν 0, fderiv ℝ (fderiv ℝ φ) 0 v v⟫ 0 :=
        ((innerSL ℝ (ν 0)).hasFDerivAt.comp_hasDerivAt 0
          (hfd1.clm_apply (hasDerivAt_const (0 : ℝ) v))).congr_deriv (by simp)
      rw [hdg.deriv_eq, hfd2.deriv]
    have hS_in : ⟪v, TauCeti.shapeOperator φ 0 (-ν 0) v⟫ =
        -⟪ν 0, fderiv ℝ (fderiv ℝ φ) 0 v v⟫ := by
      rw [real_inner_comm, ← hIso, TauCeti.inner_fderiv_shapeOperator_apply hInj]
      have hν_mem : -ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
        rintro x ⟨u, rfl⟩
        simp only [ContinuousLinearMap.coe_coe, inner_neg_right]
        rw [(hν_orth 0 (Metric.mem_ball_self hr)).2 u, neg_zero]
      rw [TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν_mem, inner_neg_left]
    linarith
  have hnonneg_eig : ∀ i : Fin 2, 0 ≤ euclideanPrincipalCurvatures (K : Set _) p i := fun i ↦ by
    rw [heig]
    let v := hSymm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i
    have hv := hnonneg_quad v
    rw [hSymm.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      (hSymm.eigenvectorBasis _).orthonormal.1 i, one_pow, mul_one] at hv
    exact hv
  have hprod := hpos p hp
  rw [Fin.prod_univ_two] at hprod
  intro i; fin_cases i <;>
    exact lt_of_le_of_ne (hnonneg_eig _) fun h0 ↦ by
      dsimp at h0; rw [← h0] at hprod; simp at hprod

end PaperLib.SpaceForm

/-! ### 3. Axis-of-Revolution Convex Bodies and Spectral Support Boxes -/

namespace PaperLib.ConvexBody

/-- A convex body `K ⊂ ℝ^3` has coordinate axis `i : Fin 3` as an axis of revolution if it is
invariant under every linear isometry fixing `e_i`. -/
def IsAxisOfRevolution (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) : Prop :=
  ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
    T (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 → ∀ x, T x ∈ K ↔ x ∈ K

/-- Definitional unfolding of `PaperLib.ConvexBody.IsAxisOfRevolution`. -/
theorem isAxisOfRevolution_def (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) :
    IsAxisOfRevolution K i =
      ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        T (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 → ∀ x, T x ∈ K ↔ x ∈ K := by
  rw [IsAxisOfRevolution]

/-- Characterization of `PaperLib.ConvexBody.IsAxisOfRevolution`. -/
@[grind =]
theorem isAxisOfRevolution_iff {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {i : Fin 3} :
    IsAxisOfRevolution K i ↔
      ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        T (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 → ∀ x, T x ∈ K ↔ x ∈ K := by
  rw [IsAxisOfRevolution]

/-- Any centered closed Euclidean ball `ConvexBody.closedBall 0 hr` in `ℝ^3` has every coordinate
axis as an axis of revolution. -/
theorem isAxisOfRevolution_closedBall_zero {r : ℝ} (hr : 0 ≤ r) (i : Fin 3) :
    IsAxisOfRevolution (_root_.ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) _ hr) i := by
  rw [isAxisOfRevolution_iff]
  intro T _ x
  simp [_root_.ConvexBody.mem_closedBall, dist_zero_right]

/-- If `0 ∈ interior K` in `ℝ^d`, then `K.innerSupportFun u` satisfies two-sided linear norm
bounds `a * ‖u‖ ≤ K.innerSupportFun u ≤ b * ‖u‖` with `0 < a ≤ b`. -/
theorem exists_norm_bounds_innerSupportFun {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hK : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ u, a * ‖u‖ ≤ K.innerSupportFun u ∧ K.innerSupportFun u ≤ b * ‖u‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  obtain ⟨R, _, hK_sub⟩ := K.isBounded.exists_pos_norm_le
  let a : ℝ := r / 2
  let b : ℝ := max a R
  refine ⟨a, b, half_pos hr, le_max_left a R, fun u ↦ ⟨?_, ?_⟩⟩
  · by_cases hu : u = 0
    · subst hu; simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let x : EuclideanSpace ℝ (Fin d) := (a / ‖u‖) • u
      have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hu_pos.ne']
        dsimp only [a]; linarith
      have hx_in : x ∈ K := hball hx_ball
      have hinner : ⟪x, u⟫ = a * ‖u‖ := by
        simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hu_pos.ne']
      rw [← hinner]
      exact K.inner_le_innerSupportFun u hx_in
  · refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    exact (real_inner_le_norm x u).trans
      (mul_le_mul_of_nonneg_right ((hK_sub x hx).trans (le_max_right a R)) (norm_nonneg u))

/-- For a body of revolution around axis `2`, `K.innerSupportFun (u₁, u₂, u₃)` depends only on
`√(u₁² + u₂²)` and `u₃`. -/
theorem innerSupportFun_eq_of_isAxisOfRevolution_two
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} (hrot : IsAxisOfRevolution K 2)
    (u₁ u₂ u₃ : ℝ) :
    K.innerSupportFun (WithLp.toLp 2 ![u₁, u₂, u₃]) =
      K.innerSupportFun (WithLp.toLp 2 ![Real.sqrt (u₁ ^ 2 + u₂ ^ 2), 0, u₃]) := by
  let r := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
  rcases (Real.sqrt_nonneg (u₁ ^ 2 + u₂ ^ 2)).eq_or_lt with hr0 | hr_pos
  · have hsum0 : u₁ ^ 2 + u₂ ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hr0.symm
    have hu₁ : u₁ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂]
    have hu₂ : u₂ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂]
    rw [← hr0, hu₁, hu₂]
  · let c := u₁ / r
    let s := u₂ / r
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hr2 : r ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [c, s]
      rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr_pos.ne')]
    let M : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![c * x 0 + s * x 1, -s * x 0 + c * x 1, x 2]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun a x ↦ by ext i; fin_cases i <;> simp <;> ring }
    let M_inv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1, x 2]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun a x ↦ by ext i; fin_cases i <;> simp <;> ring }
    have hleft : ∀ x, M_inv (M x) = x := fun x ↦ by
      ext i; fin_cases i
      · calc M_inv (M x) 0
            = c * (c * x 0 + s * x 1) - s * (-s * x 0 + c * x 1) := rfl
          _ = (c ^ 2 + s ^ 2) * x 0 := by ring
          _ = x 0 := by rw [hcs, one_mul]
      · calc M_inv (M x) 1
            = s * (c * x 0 + s * x 1) + c * (-s * x 0 + c * x 1) := rfl
          _ = (c ^ 2 + s ^ 2) * x 1 := by ring
          _ = x 1 := by rw [hcs, one_mul]
      · rfl
    have hright : ∀ x, M (M_inv x) = x := fun x ↦ by
      ext i; fin_cases i
      · calc M (M_inv x) 0
            = c * (c * x 0 - s * x 1) + s * (s * x 0 + c * x 1) := rfl
          _ = (c ^ 2 + s ^ 2) * x 0 := by ring
          _ = x 0 := by rw [hcs, one_mul]
      · calc M (M_inv x) 1
            = -s * (c * x 0 - s * x 1) + c * (s * x 0 + c * x 1) := rfl
          _ = (c ^ 2 + s ^ 2) * x 1 := by ring
          _ = x 1 := by rw [hcs, one_mul]
      · rfl
    have hinner : ∀ x y, ⟪M x, M y⟫ = ⟪x, y⟫ := fun x y ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three]
      rw [show M x 0 = c * x 0 + s * x 1 from rfl,
        show M x 1 = -s * x 0 + c * x 1 from rfl,
        show M x 2 = x 2 from rfl,
        show M y 0 = c * y 0 + s * y 1 from rfl,
        show M y 1 = -s * y 0 + c * y 1 from rfl,
        show M y 2 = y 2 from rfl]
      calc _ = (c ^ 2 + s ^ 2) * (x 0 * y 0 + x 1 * y 1) + x 2 * y 2 := by ring
        _ = y 0 * x 0 + y 1 * x 1 + y 2 * x 2 := by rw [hcs, one_mul]; ring
    let T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toLinearEquiv :=
          LinearEquiv.ofLinearMap M M_inv
            (by ext x i; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) (hright x))
            (by ext x i; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) (hleft x))
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq]
          exact hinner x x }
    have hT_fix : T (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
      ext i; fin_cases i <;> simp [T, M]
    have hTu : T (WithLp.toLp 2 ![u₁, u₂, u₃]) = WithLp.toLp 2 ![r, 0, u₃] := by
      ext i; fin_cases i
      · change c * u₁ + s * u₂ = r
        have hr2 : r ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt (by positivity)
        dsimp only [c, s]
        calc u₁ / r * u₁ + u₂ / r * u₂ = (u₁ * u₁ + u₂ * u₂) / r := by ring
          _ = r ^ 2 / r := by rw [← sq, ← sq, ← hr2]
          _ = r := by rw [sq, mul_div_cancel_right₀ _ hr_pos.ne']
      · change -s * u₁ + c * u₂ = 0
        dsimp only [c, s]; ring
      · rfl
    rw [_root_.ConvexBody.innerSupportFun_def, _root_.ConvexBody.innerSupportFun_def]
    congr 1; ext t; simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨T x, (hrot T hT_fix x).mpr hx, ?_⟩
      rw [← hTu]; exact T.inner_map_map x (WithLp.toLp 2 ![u₁, u₂, u₃])
    · rintro ⟨y, hy, rfl⟩
      refine ⟨T.symm y, (hrot T hT_fix (T.symm y)).mp (by simpa using hy), ?_⟩
      rw [← hTu]; conv_rhs => rw [← T.apply_symm_apply y]
      exact (T.inner_map_map (T.symm y) (WithLp.toLp 2 ![u₁, u₂, u₃])).symm

/-- Any convex body `K ⊂ ℝ^3` of revolution around coordinate axis `i : Fin 3` can be mapped by a
lattice-preserving coordinate permutation isometry `U` to one of revolution around axis `2`,
preserving `0 ∈ interior K`, `SpaceForm.IsEuclideanStrictConvex`, and
`PaperLib.AnalyticNumberTheory.latticePointDiscrepancy`. -/
theorem exists_axisTwo_equiv_of_isAxisOfRevolution
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {i : Fin 3} (hrot : IsAxisOfRevolution K i) :
    ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ m : Fin 3 → ℤ, ∃ m' : Fin 3 → ℤ,
        U (WithLp.toLp 2 fun j ↦ (m j : ℝ)) = WithLp.toLp 2 fun j ↦ (m' j : ℝ)) ∧
      (∀ m' : Fin 3 → ℤ, ∃ m : Fin 3 → ℤ,
        U (WithLp.toLp 2 fun j ↦ (m j : ℝ)) = WithLp.toLp 2 fun j ↦ (m' j : ℝ)) ∧
      IsAxisOfRevolution (K.map U.toContinuousLinearMap) 2 ∧
      ((0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 3))) →
        (0 : EuclideanSpace ℝ (Fin 3)) ∈
          interior ((K.map U.toContinuousLinearMap :
            ConvexBody (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (_root_.SpaceForm.IsEuclideanStrictConvex (K : Set (EuclideanSpace ℝ (Fin 3))) →
        _root_.SpaceForm.IsEuclideanStrictConvex
          ((K.map U.toContinuousLinearMap :
            ConvexBody (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ t : ℝ, AnalyticNumberTheory.latticePointDiscrepancy (K.map U.toContinuousLinearMap) t =
        AnalyticNumberTheory.latticePointDiscrepancy K t) := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap i 2
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (σ.symm j))
      invFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (σ j))
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp
      left_inv := fun x ↦ by ext j; simp
      right_inv := fun x ↦ by ext j; simp
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv σ.symm _ _ fun j ↦ by simp }
  have hU_fwd : ∀ m : Fin 3 → ℤ, ∃ m' : Fin 3 → ℤ,
      U (WithLp.toLp 2 fun j ↦ (m j : ℝ)) = WithLp.toLp 2 fun j ↦ (m' j : ℝ) :=
    fun m ↦ ⟨m ∘ σ.symm, by ext j; simp [U]⟩
  have hU_bwd : ∀ m' : Fin 3 → ℤ, ∃ m : Fin 3 → ℤ,
      U (WithLp.toLp 2 fun j ↦ (m j : ℝ)) = WithLp.toLp 2 fun j ↦ (m' j : ℝ) :=
    fun m' ↦ ⟨m' ∘ σ, by ext j; simp [U]⟩
  have hUi : U (EuclideanSpace.single i 1) = EuclideanSpace.single 2 1 := by
    ext j
    change (EuclideanSpace.single i (1 : ℝ)) (σ.symm j) = (EuclideanSpace.single 2 (1 : ℝ)) j
    simp only [PiLp.single_apply]
    have hiff : σ.symm j = i ↔ j = 2 := by
      rw [σ.symm_apply_eq]
      simp [σ]
    simp [hiff]
  refine ⟨U, hU_fwd, hU_bwd, ?_, ?_, ?_, fun t ↦
    AnalyticNumberTheory.latticePointDiscrepancy_map_linearIsometryEquiv_int U hU_fwd hU_bwd K t⟩
  · rw [isAxisOfRevolution_iff]
    intro T hT x
    let T' : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := U.trans (T.trans U.symm)
    have hT' : T' (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 := by
      simp [T', hUi, hT, U.symm_apply_eq.mpr hUi.symm]
    have hmem_map : ∀ z, z ∈ K.map U.toContinuousLinearMap ↔
        z ∈ U '' (K : Set (EuclideanSpace ℝ (Fin 3))) := fun z ↦ by simp
    rw [hmem_map, hmem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨U.symm x, ?_, U.apply_symm_apply x⟩
      have hy' : T' (U.symm x) = y := by simp [T', ← hyx]
      exact (hrot T' hT' (U.symm x)).mp (hy' ▸ hy)
    · rintro ⟨y, hy, hyx⟩
      refine ⟨T' (U.symm x), (hrot T' hT' (U.symm x)).mpr ?_, ?_⟩
      · have hy' : U.symm x = y := by rw [← hyx, U.symm_apply_apply]
        exact hy' ▸ hy
      · simp [T']
  · intro h0
    rw [_root_.ConvexBody.coe_map]
    change (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (U '' (K : Set _))
    rw [← U.coe_toHomeomorph, ← Homeomorph.image_interior]
    exact ⟨0, h0, map_zero U⟩
  · intro hsc
    rw [_root_.ConvexBody.coe_map]
    exact SpaceForm.isEuclideanStrictConvex_linearIsometryEquiv U hsc

/-- Spectral box around the ray `(1, 0, 1)` where `K.innerSupportFun (u₁, 0, u₃)` is sandwiched
between `C₀ α` and `2 α` for any `C₀ ∈ (0, 2)`. -/
theorem exists_spectral_box_innerSupportFun
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hK : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 3))))
    {C₀ : ℝ} (hC₀ : C₀ ∈ Set.Ioo (0 : ℝ) 2) :
    ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < c₃ ∧ c₃ < c₄ ∧
      ∀ ⦃α u₁ u₃ : ℝ⦄, 0 < α → c₁ * α ≤ u₁ → u₁ ≤ c₂ * α → c₃ * α ≤ u₃ → u₃ ≤ c₄ * α →
        C₀ * α ≤ K.innerSupportFun (WithLp.toLp 2 ![u₁, 0, u₃]) ∧
          K.innerSupportFun (WithLp.toLp 2 ![u₁, 0, u₃]) ≤ 2 * α := by
  rcases hC₀ with ⟨hC₀_pos, hC₀_lt⟩
  obtain ⟨a, _, ha, _, hbounds⟩ := exists_norm_bounds_innerSupportFun K hK
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    norm_num [v₀] at this
  have hh₀ : 0 < K.innerSupportFun v₀ :=
    lt_of_lt_of_le (mul_pos ha (norm_pos_iff.mpr hv₀_ne)) (hbounds v₀).1
  let M : ℝ := (C₀ + 2) / 2
  have hM_lo : C₀ < M := by dsimp only [M]; linarith
  have hM_hi : M < 2 := by dsimp only [M]; linarith
  let s : ℝ := M / K.innerSupportFun v₀
  have hs : 0 < s := div_pos (lt_trans hC₀_pos hM_lo) hh₀
  let R : ℝ := sSup ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin 3)))) + 1
  have hR : 0 < R := by dsimp only [R]; linarith [K.sSup_norm_image_nonneg]
  let ε : ℝ := min (M - C₀) (2 - M)
  have hε : 0 < ε := lt_min (sub_pos.mpr hM_lo) (sub_pos.mpr hM_hi)
  let δ : ℝ := min (s / 2) (ε / (2 * R))
  have hδ : 0 < δ := lt_min (half_pos hs) (div_pos hε (by positivity))
  refine ⟨s - δ, s + δ, s - δ, s + δ, by linarith [min_le_left (s / 2) (ε / (2 * R))],
    by linarith, by linarith [min_le_left (s / 2) (ε / (2 * R))], by linarith, ?_⟩
  intro α u₁ u₃ hα h1 h2 h3 h4
  let w₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u₁ / α, 0, u₃ / α]
  let ws : EuclideanSpace ℝ (Fin 3) := s • v₀
  have hws_val : K.innerSupportFun ws = M := by
    rw [K.innerSupportFun_smul_of_nonneg v₀ hs.le]
    dsimp only [s]; field_simp [hh₀.ne']
  have hdiff : |K.innerSupportFun w₁ - K.innerSupportFun ws| ≤ ε := by
    rw [K.innerSupportFun_eq_supportFun_toDual, K.innerSupportFun_eq_supportFun_toDual]
    have hlip := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ _ w₁)
      (InnerProductSpace.toDual ℝ _ ws)
    rw [← map_sub, (InnerProductSpace.toDual ℝ _).norm_map] at hlip
    have hp1 : |u₁ / α - s| ≤ δ := abs_le.mpr ⟨by linarith [(le_div_iff₀ hα).mpr h1],
      by linarith [(div_le_iff₀ hα).mpr h2]⟩
    have hp3 : |u₃ / α - s| ≤ δ := abs_le.mpr ⟨by linarith [(le_div_iff₀ hα).mpr h3],
      by linarith [(div_le_iff₀ hα).mpr h4]⟩
    have hnorm_diff : ‖w₁ - ws‖ ≤ 2 * δ := by
      have hsq : ‖w₁ - ws‖ ^ 2 = (u₁ / α - s) ^ 2 + (u₃ / α - s) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [w₁, ws, v₀]
      have hle_sq : ‖w₁ - ws‖ ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [hsq]
        have h1sq : (u₁ / α - s) ^ 2 ≤ δ ^ 2 := by
          nlinarith [sq_abs (u₁ / α - s), abs_nonneg (u₁ / α - s)]
        have h3sq : (u₃ / α - s) ^ 2 ≤ δ ^ 2 := by
          nlinarith [sq_abs (u₃ / α - s), abs_nonneg (u₃ / α - s)]
        nlinarith [sq_nonneg δ]
      exact le_of_sq_le_sq hle_sq (by positivity)
    calc |K.supportFun (InnerProductSpace.toDual ℝ _ w₁) -
            K.supportFun (InnerProductSpace.toDual ℝ _ ws)|
        ≤ sSup ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin 3)))) * ‖w₁ - ws‖ := hlip
      _ ≤ R * (2 * δ) := mul_le_mul (by dsimp only [R]; linarith) hnorm_diff (norm_nonneg _) hR.le
      _ ≤ R * (2 * (ε / (2 * R))) := by
          gcongr; exact min_le_right (s / 2) (ε / (2 * R))
      _ = ε := by field_simp [hR.ne']
  have hw₁_bounds : C₀ ≤ K.innerSupportFun w₁ ∧ K.innerSupportFun w₁ ≤ 2 := by
    rw [hws_val, abs_sub_le_iff] at hdiff
    exact ⟨by linarith [hdiff.2, min_le_left (M - C₀) (2 - M)],
      by linarith [hdiff.1, min_le_right (M - C₀) (2 - M)]⟩
  have hscale : α • w₁ = WithLp.toLp 2 ![u₁, 0, u₃] := by
    ext j; fin_cases j
    · change α * (u₁ / α) = u₁; exact mul_div_cancel₀ u₁ hα.ne'
    · change α * 0 = 0; ring
    · change α * (u₃ / α) = u₃; exact mul_div_cancel₀ u₃ hα.ne'
  rw [← hscale, K.innerSupportFun_smul_of_nonneg w₁ hα.le]
  exact ⟨by rw [mul_comm C₀ α]; exact mul_le_mul_of_nonneg_left hw₁_bounds.1 hα.le,
    by rw [mul_comm 2 α]; exact mul_le_mul_of_nonneg_left hw₁_bounds.2 hα.le⟩

end PaperLib.ConvexBody
