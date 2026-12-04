module

public import PaperLib.Dynamics.Billiard.PolygonalUnfolding
public import PaperLib.Dynamics.Surface.InfiniteStaircase
public import PaperLib.Dynamics.Surface.WindTreeUnfolding
public import PaperLib.Topology.Surface.NoncompactClassification

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Covering.Besicovitch
import PaperLib.Dynamics.Surface.StaircaseAffineGroup
import PaperLib.Dynamics.Surface.LambdaStaircaseTopology

/-!
# Infinite-Type Flat Surface and Billiard Pillars

Published literature pillars (`megatheorem`) and proved theorems for triangular polygonal
billiards, irrational integer skew walks, and infinite staircases. Pure geometric, combinatorial,
and ergodic carriers live in `PaperLib.Dynamics.Surface.PolygonGluing`,
`PaperLib.Dynamics.Surface.InfiniteStaircase`, `PaperLib.Dynamics.Surface.BilliardFoliation`,
`PaperLib.Dynamics.Surface.WindTreeUnfolding`, and the `LambdaStaircase*` realization modules.

All base, sharpness, skew-walk ergodicity, and infinite-staircase / `λ`-staircase affine-group and
Veech-group theorems are proved under standard Lean axioms; the two remaining published literature
pillars are declared as `megatheorem`s.

## Main results

* Proved theorems (standard Lean axioms):
  * `PaperLib.Dynamics.exists_periodicBilliardOrbit_isosceles`: period-`4` isosceles billiard orbit.
  * `PaperLib.Dynamics.schmidt_irrational_skewWalk_ergodic`: Schmidt's skew-walk ergodicity theorem.
  * `PaperLib.Dynamics.hooper_lambda_staircase_affine_group`: Hooper's unified `λ`-staircase
    theorem (`λ ≥ 2`) realizing `S_λ` as a Loch Ness monster with empty zero locus and exact
    orientation-preserving affine derivative group `⟨[[1, λ], [0, 1]], -I_2, r_+(λ) J⟩`.
  * `PaperLib.Dynamics.hooper_hubert_weiss_staircase_veech`: Hooper–Hubert–Weiss theorem (`λ = 2`)
    with Veech group `Γ_θ`.
  * `PaperLib.Dynamics.hooper_lambda_staircase_veech_and_dynamics`: Hooper's `λ > 2` theorem with
    Rosen Veech subgroup `G_λ`, affine homothety `r_+(λ)² · I_2`, and Loch Ness monster topology.
  * `PaperLib.Dynamics.not_isFlatChart_two_smul`,
    `PaperLib.Dynamics.not_isInfiniteStaircaseSurface_complexPlane`: scale and plane sharpness.
* Literature pillars (`megatheorem`):
  * `PaperLib.Dynamics.troubetzkoy_right_triangle_periodic_billiards`: Troubetzkoy's right-triangle
    periodic billiard theorem.
  * `PaperLib.Dynamics.schwartz_obtuse_triangle_hundred_degrees_periodic_billiard`: Schwartz's
    `100°` obtuse-triangle periodic billiard theorem.

## References

* S. Troubetzkoy, *Periodic billiard orbits in right triangles*, Ann. Inst. Fourier **55** (2005),
  no. 1, 29–46, DOI `10.5802/aif.2088`.
* R. E. Schwartz, *Obtuse Triangular Billiards II: One Hundred Degrees Worth of Periodic
  Trajectories*, Experiment. Math. **18** (2009), no. 2, 137–171,
  DOI `10.1080/10586458.2009.10128891`.
* S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library **30**, AMS, 2005,
  DOI `10.1090/stml/030`.
* K. Schmidt, *A cylinder flow arising from irregularity of distribution*, Compositio Math. **36**
  (1978), no. 3, 225–232.
* W. P. Hooper, P. Hubert, and B. Weiss, *Dynamics on the infinite staircase*, Discrete Contin.
  Dyn. Syst. **33** (2013), no. 9, 4341–4355, DOI `10.3934/dcds.2013.33.4341`.
* D. Rosen, *A class of continued fractions associated with certain properly discontinuous
  groups*, Duke Math. J. **21** (1954), 549–563, DOI `10.1215/s0012-7094-54-02154-7`.
* W. P. Hooper, *The invariant measures of some infinite interval exchange maps*, Geom. Topol.
  **19** (2015), 1895–2038, DOI `10.2140/gt.2015.19.1895`.
* A. Zorich, *Flat Surfaces*, in *Frontiers in Number Theory, Physics, and Geometry I*,
  Springer, 2006, 437–583, DOI `10.1007/978-3-540-31347-2_13`.
-/

public section

open scoped EuclideanGeometry MatrixGroups
open Set TauCeti.RiemannSurface

namespace PaperLib.Dynamics
open _root_.Dynamics

/-! ### 1. Triangular Polygonal Billiard Pillars -/

/-- **Troubetzkoy's Right-Triangle Periodic Billiard Theorem** (S. Troubetzkoy, *Periodic billiard
orbits in right triangles*, *Ann. Inst. Fourier* **55** (2005), no. 1, 29–46, Theorem 1;
DOI `10.5802/aif.2088`): every right Euclidean triangle in `ℝ²` admits periodic polygonal billiard
orbits whose reflection points are dense in its perimeter. -/
megatheorem troubetzkoy_right_triangle_periodic_billiards
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (hright : IsRightTriangle T) :
    (∀ p ∈ frontier (convexHull ℝ (Set.range T.points)), ∀ ε > 0,
      ∃ (k : ℕ) (sideIdx : ZMod k → Fin 3) (bounce : ZMod k → EuclideanSpace ℝ (Fin 2)),
        IsPeriodicTriangleBilliardOrbit T k sideIdx bounce ∧ dist (bounce 0) p < ε) ∧
      ∃ (k : ℕ) (sideIdx : ZMod k → Fin 3) (bounce : ZMod k → EuclideanSpace ℝ (Fin 2)),
        IsPeriodicTriangleBilliardOrbit T k sideIdx bounce

/-- **Schwartz's Obtuse-Triangle `100°` Periodic Billiard Theorem** (R. E. Schwartz, *Obtuse
Triangular Billiards II: One Hundred Degrees Worth of Periodic Trajectories*, *Experiment. Math.*
**18** (2009), no. 2, 137–171, Theorem 1.1; DOI `10.1080/10586458.2009.10128891`): every obtuse
Euclidean triangle `T` in `ℝ²` (`IsObtuseTriangle T`) whose largest interior angle satisfies
`maxTriangleAngle T ≤ 5 * Real.pi / 9` (`100°`) admits a periodic polygonal billiard trajectory
(`IsPeriodicTriangleBilliardOrbit T k sideIdx bounce`). -/
megatheorem schwartz_obtuse_triangle_hundred_degrees_periodic_billiard
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hobt : IsObtuseTriangle T) (hle : maxTriangleAngle T ≤ 5 * Real.pi / 9) :
    ∃ (k : ℕ) (sideIdx : ZMod k → Fin 3) (bounce : ZMod k → EuclideanSpace ℝ (Fin 2)),
      IsPeriodicTriangleBilliardOrbit T k sideIdx bounce

/-- Every isosceles Euclidean triangle with apex `(0, h)` (`0 < h`) and base vertices `(-1, 0)`
and `(1, 0)` admits an explicit period-`4` periodic billiard orbit bouncing orthogonally off the two
equal legs and symmetrically off the base midpoint `(0, 0)`. -/
theorem exists_periodicBilliardOrbit_isosceles {h : ℝ} (hh : 0 < h)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : T.points 0 = WithLp.toLp 2 ![0, h]) (h1 : T.points 1 = WithLp.toLp 2 ![-1, 0])
    (h2 : T.points 2 = WithLp.toLp 2 ![1, 0]) :
    ∃ (sideIdx : ZMod 4 → Fin 3) (bounce : ZMod 4 → EuclideanSpace ℝ (Fin 2)),
      IsPeriodicTriangleBilliardOrbit T 4 sideIdx bounce := by
  have hd : 0 < h ^ 2 + 1 := by positivity
  let sx : ℝ := h ^ 2 / (h ^ 2 + 1); let sy : ℝ := h / (h ^ 2 + 1)
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![sx, sy]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-sx, sy]
  let sideIdx : ZMod 4 → Fin 3 := fun j ↦ match j.val with | 0 => 0 | 1 => 1 | 2 => 0 | _ => 2
  let bounce : ZMod 4 → EuclideanSpace ℝ (Fin 2) := fun j ↦
    match j.val with | 0 => p0 | 1 => p1 | 2 => p0 | _ => p3
  have hb (j : ZMod 4) :
      (bounce (j - 1) = p3 ∧ bounce j = p0 ∧ bounce (j + 1) = p1 ∧ sideIdx j = 0) ∨
      (bounce (j - 1) = p0 ∧ bounce j = p1 ∧ bounce (j + 1) = p0 ∧ sideIdx j = 1) ∨
      (bounce (j - 1) = p1 ∧ bounce j = p0 ∧ bounce (j + 1) = p3 ∧ sideIdx j = 0) ∨
      (bounce (j - 1) = p0 ∧ bounce j = p3 ∧ bounce (j + 1) = p0 ∧ sideIdx j = 2) := by
    fin_cases j <;> [exact .inl ⟨rfl, rfl, rfl, rfl⟩; exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩);
      exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)); exact .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))]
  have hmem_int (p : EuclideanSpace ℝ (Fin 2)) (hw0 : 0 < p 1 / h)
      (hw1 : 0 < 1 - p 1 / h - p 0) (hw2 : 0 < 1 - p 1 / h + p 0) :
      p ∈ T.closedInterior ∧ ∀ m : Fin 3, p ∉ affineSpan ℝ (T.points '' {m}ᶜ) := by
    let w : Fin 3 → ℝ := ![p 1 / h, (1 - p 1 / h - p 0) / 2, (1 - p 1 / h + p 0) / 2]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by fin_cases i <;> simp [w] <;> linarith
    have hcomb : Finset.univ.affineCombination ℝ T.points w = p := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum]
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, h0, h1, h2, w] <;> field_simp [hh.ne']; ring
    refine ⟨hcomb ▸ (Affine.Simplex.affineCombination_mem_closedInterior_iff hw_sum).mpr
        (fun i ↦ ⟨(hw_pos i).le, hw_sum ▸ Finset.single_le_sum (fun m _ ↦ (hw_pos m).le)
          (Finset.mem_univ i)⟩), fun m hm ↦ ?_⟩
    rw [← Affine.Simplex.range_faceOpposite_points, ← hcomb,
      Affine.Simplex.affineCombination_mem_affineSpan_faceOpposite_iff hw_sum] at hm
    exact (hw_pos m).ne' hm
  refine ⟨sideIdx, bounce, (isPeriodicTriangleBilliardOrbit_iff ..).mpr
    ⟨by decide, fun j ↦ ?_, fun j ↦ ?_, fun j p hp ↦ ?_, fun j ↦ ?_⟩⟩
  · rcases hb j with ⟨-, hbj, hbp, -⟩ | ⟨-, hbj, hbp, -⟩ | ⟨-, hbj, hbp, -⟩ | ⟨-, hbj, hbp, -⟩ <;>
      (rw [hbj, hbp]; intro heq; have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
       simp [p0, p1, p3, sy, hh.ne', hd.ne'] at h1')
    all_goals linarith [div_pos hh hd]
  · have hbase : p0 ∈ openSegment ℝ (T.points (0 + 1)) (T.points (0 + 2)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext i; fin_cases i <;> simp [p0, h1, h2]⟩
    rcases hb j with ⟨-, hbj, -, hs⟩ | ⟨-, hbj, -, hs⟩ | ⟨-, hbj, -, hs⟩ | ⟨-, hbj, -, hs⟩
    · rw [hbj, hs]; exact hbase
    · rw [hbj, hs]; exact ⟨sx, 1 / (h ^ 2 + 1), by positivity, by positivity,
        by dsimp [sx]; field_simp, by ext i; fin_cases i <;> simp [p1, sx, sy, h0, h2]; field_simp⟩
    · rw [hbj, hs]; exact hbase
    · rw [hbj, hs]; exact ⟨1 / (h ^ 2 + 1), sx, by positivity, by positivity,
        by dsimp [sx]; field_simp; ring,
        by ext i; fin_cases i <;> simp [p3, sx, sy, h0, h1]; field_simp⟩
  · rcases hp with ⟨a, b, ha, hb', hab, rfl⟩
    rcases hb j with ⟨-, hbj, hbp, -⟩ | ⟨-, hbj, hbp, -⟩ | ⟨-, hbj, hbp, -⟩ | ⟨-, hbj, hbp, -⟩ <;>
      (rw [hbj, hbp]; apply hmem_int <;>
        simp [p0, p1, p3, sx, sy] <;> field_simp [hh.ne', hd.ne'] <;> nlinarith)
  · dsimp only
    rcases hb j with ⟨hbm, hbj, hbp, hs⟩ | ⟨hbm, hbj, hbp, hs⟩ |
        ⟨hbm, hbj, hbp, hs⟩ | ⟨hbm, hbj, hbp, hs⟩ <;> (
      rw [map_smul, show ‖bounce j - bounce (j - 1)‖ = ‖bounce (j + 1) - bounce j‖ from
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [hbm, hbj, hbp]; simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, p0, p1, p3])]
      rw [hbm, hbj, hbp, hs]; congr 1
      rw [toEuclideanLin_reflectionMatrix]; swap
      exact sub_ne_zero.mpr (T.independent.injective.ne (by decide))
      ext i; fin_cases i <;> simp [p0, p1, p3, sx, sy, h0, h1, h2, PiLp.inner_apply,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, -mul_eq_zero, -div_eq_zero_iff])
    all_goals ring

example :
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsObtuseTriangle T ∧ maxTriangleAngle T ≤ 5 * Real.pi / 9 ∧
        ∃ (k : ℕ) (sideIdx : ZMod k → Fin 3) (bounce : ZMod k → EuclideanSpace ℝ (Fin 2)),
          IsPeriodicTriangleBilliardOrbit T k sideIdx bounce) ∧
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsRightTriangle T ∧ ¬ IsObtuseTriangle T ∧ maxTriangleAngle T ≤ 5 * Real.pi / 9) ∧
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsObtuseTriangle T ∧ 5 * Real.pi / 9 < maxTriangleAngle T) := by
  have hpi := Real.pi_pos
  let mk (h : ℝ) (hh : 0 < h) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![WithLp.toLp 2 ![0, h], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]], by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
      intro c hc ⟨j, hj⟩
      rw [show (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} by
        decide, Finset.sum_pair (by decide)] at hc
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
      simp [vsub_eq_sub] at h0 h1
      fin_cases j <;> dsimp at hj ⊢ <;> first | exact (hj rfl).elim | nlinarith⟩
  have hobt_of (h : ℝ) (hh : 0 < h) (hl : h < 1) : IsObtuseTriangle (mk h hh) :=
    (isObtuseTriangle_iff _).mpr ⟨0, by simp [mk, PiLp.inner_apply, Fin.sum_univ_two]; nlinarith⟩
  have hcos_apex (h : ℝ) (hh : 0 < h) : Real.cos (∠ ((mk h hh).points 1) ((mk h hh).points 0)
      ((mk h hh).points 2)) = (h ^ 2 - 1) / (h ^ 2 + 1) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    have hn : ‖(mk h hh).points 1 -ᵥ (mk h hh).points 0‖ = Real.sqrt (h ^ 2 + 1) ∧
        ‖(mk h hh).points 2 -ᵥ (mk h hh).points 0‖ = Real.sqrt (h ^ 2 + 1) :=
      ⟨by rw [EuclideanSpace.norm_eq]; simp [mk, Fin.sum_univ_two, vsub_eq_sub, add_comm],
       by rw [EuclideanSpace.norm_eq]; simp [mk, Fin.sum_univ_two, vsub_eq_sub, add_comm]⟩
    rw [hn.1, hn.2, Real.mul_self_sqrt (by positivity)]
    simp [mk, PiLp.inner_apply, Fin.sum_univ_two, vsub_eq_sub]; ring
  have hmax_of (h : ℝ) (hh : 0 < h) (ha : ∠ ((mk h hh).points 1) ((mk h hh).points 0)
      ((mk h hh).points 2) ≤ 5 * Real.pi / 9) : maxTriangleAngle (mk h hh) ≤ 5 * Real.pi / 9 := by
    have hlt (a b c : Fin 3) (hab : a ≠ b) (hcb : c ≠ b) (hvw : 0 < inner ℝ ((mk h hh).points a -ᵥ
        (mk h hh).points b) ((mk h hh).points c -ᵥ (mk h hh).points b)) :
        ∠ ((mk h hh).points a) ((mk h hh).points b) ((mk h hh).points c) ≤ 5 * Real.pi / 9 := by
      refine le_trans (le_of_lt ?_) (by linarith : Real.pi / 2 ≤ 5 * Real.pi / 9)
      rw [EuclideanGeometry.angle, ← Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith⟩
          ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩,
        Real.cos_pi_div_two, InnerProductGeometry.cos_angle]
      have hne := (mk h hh).independent.injective
      exact div_pos hvw (mul_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (hne.ne hab)))
        (norm_pos_iff.mpr (vsub_ne_zero.mpr (hne.ne hcb))))
    rw [maxTriangleAngle_def]; exact max_le ha (max_le
      (hlt 2 1 0 (by decide) (by decide) (by simp [mk, PiLp.inner_apply, Fin.sum_univ_two]))
      (hlt 0 2 1 (by decide) (by decide) (by simp [mk, PiLp.inner_apply, Fin.sum_univ_two])))
  have hcos100 : Real.cos (5 * Real.pi / 9) = -Real.sin (Real.pi / 18) := by
    rw [show 5 * Real.pi / 9 = Real.pi / 18 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hI : ∀ p q r : EuclideanSpace ℝ (Fin 2), ∠ p q r ∈ Set.Icc 0 Real.pi := fun _ _ _ ↦
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  refine ⟨?_, ?_, ?_⟩
  · let T := mk (9 / 10) (by norm_num)
    have hsin_lb : (1 / 9 : ℝ) ≤ Real.sin (Real.pi / 18) := by
      have h := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ Real.pi / 18) (by linarith)
      nlinarith [show 2 / Real.pi * (Real.pi / 18) = (1 / 9 : ℝ) by field_simp [hpi.ne']; ring]
    have hapex_le : ∠ (T.points 1) (T.points 0) (T.points 2) ≤ 5 * Real.pi / 9 :=
      le_of_lt <| (Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith⟩ (hI ..)).mp
        (by rw [hcos_apex (9 / 10) (by norm_num), hcos100]; linarith)
    obtain ⟨s, b, horb⟩ := exists_periodicBilliardOrbit_isosceles (by norm_num) T rfl rfl rfl
    exact ⟨T, hobt_of (9 / 10) (by norm_num) (by norm_num),
      hmax_of (9 / 10) (by norm_num) hapex_le, 4, s, b, horb⟩
  · let T := mk 1 (by norm_num)
    have hapex : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi / 2 :=
      Real.injOn_cos (hI ..) ⟨by positivity, by linarith⟩
        (by rw [hcos_apex 1 (by norm_num), Real.cos_pi_div_two]; norm_num)
    exact ⟨T, (isRightTriangle_iff T).mpr ⟨0, by simp [T, mk, PiLp.inner_apply, Fin.sum_univ_two]⟩,
      fun h ↦ by rcases (isObtuseTriangle_iff T).mp h with ⟨i, hi⟩; fin_cases i <;>
        simp [T, mk, PiLp.inner_apply, Fin.sum_univ_two] at hi; all_goals norm_num at hi,
      hmax_of 1 (by norm_num) (by linarith)⟩
  · let T := mk (1 / 2) (by norm_num)
    have hapex_gt : 5 * Real.pi / 9 < ∠ (T.points 1) (T.points 0) (T.points 2) :=
      (Real.strictAntiOn_cos.lt_iff_gt (hI ..) ⟨by positivity, by linarith⟩).mp (by
        have hsin_ub : Real.sin (Real.pi / 18) < 1 / 2 := Real.sin_pi_div_six ▸
          Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        rw [hcos_apex (1 / 2) (by norm_num), hcos100]; linarith)
    exact ⟨T, hobt_of (1 / 2) (by norm_num) (by norm_num),
      by rw [maxTriangleAngle_def]; exact lt_of_lt_of_le hapex_gt (le_max_left _ _)⟩

/-! ### 2. Irrational Integer Skew-Walk Ergodicity (Schmidt's Theorem) -/

private noncomputable def skewWalk0 (α : ℝ) (p : SkewUnitIco × ℤ) : SkewUnitIco × ℤ :=
  (skewRotAdd α p.1, p.2 + halfIntervalStep p.1.1)

private noncomputable def skewCocycle (α : ℝ) (k : ℕ) (x : SkewUnitIco) : ℤ :=
  ∑ j ∈ Finset.range k, halfIntervalStep (skewRotAdd ((j : ℝ) * α) x).1

private lemma skewWalk0_iterate (α : ℝ) (k : ℕ) (x : SkewUnitIco) (n : ℤ) :
    (skewWalk0 α)^[k] (x, n) = (skewRotAdd ((k : ℝ) * α) x, n + skewCocycle α k x) := by
  induction k with
  | zero => simp [skewCocycle]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext ?_ ?_
    · change skewRotAdd α (skewRotAdd ((k : ℝ) * α) x) = skewRotAdd (((k + 1 : ℕ) : ℝ) * α) x
      rw [skewRotAdd_add]; push_cast; ring_nf
    · change n + skewCocycle α k x + halfIntervalStep (skewRotAdd ((k : ℝ) * α) x).1 =
        n + skewCocycle α (k + 1) x
      simp only [skewCocycle, Finset.sum_range_succ, add_assoc]

private lemma volume_inter_Ioo_eq_of_subset_Icc {T : Set ℝ} (hT : T ⊆ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume (T ∩ Set.Ioo (0 : ℝ) 1) = MeasureTheory.volume T := by
  have hsub : T \ (T ∩ Set.Ioo (0 : ℝ) 1) ⊆ ({0, 1} : Set ℝ) := by
    rintro x ⟨hxT, hxnot⟩
    have hIcc := hT hxT
    by_cases h0 : x = 0; · exact Or.inl h0
    by_cases h1 : x = 1; · exact Or.inr h1
    exact (hxnot ⟨hxT, lt_of_le_of_ne hIcc.1 (Ne.symm h0), lt_of_le_of_ne hIcc.2 h1⟩).elim
  have hnull : MeasureTheory.volume (T \ (T ∩ Set.Ioo (0 : ℝ) 1)) = 0 :=
    MeasureTheory.measure_mono_null hsub (Set.Finite.measure_zero (by simp) _)
  refine le_antisymm (MeasureTheory.measure_mono Set.inter_subset_left) ?_
  have hcov : T ⊆ (T ∩ Set.Ioo (0 : ℝ) 1) ∪ (T \ (T ∩ Set.Ioo (0 : ℝ) 1)) := fun _ hx ↦ by
    simp [hx]
  exact (MeasureTheory.measure_mono hcov).trans
    ((MeasureTheory.measure_union_le _ _).trans (by rw [hnull, add_zero]))

private lemma ergodic_skewRotAdd {α : ℝ} (hα : Irrational α) :
    Ergodic (skewRotAdd α) skewUnitIcoMeasure := by
  let hp : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hord : addOrderOf (α : AddCircle (1 : ℝ)) = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro n hn hmul
    have hmk : QuotientAddGroup.mk (n • α) = (0 : AddCircle (1 : ℝ)) := by simpa using hmul
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hmk
    obtain ⟨k, hk⟩ := hmk
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
    refine hα ⟨(k : ℚ) / (n : ℚ), ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    push_cast
    rw [div_eq_iff hn0, mul_comm, hk]
  have herg_circle : Ergodic (· + (α : AddCircle (1 : ℝ)))
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) :=
    (@AddCircle.ergodic_add_right 1 hp (α : AddCircle (1 : ℝ))).mpr hord
  let e : AddCircle (1 : ℝ) ≃ᵐ SkewUnitIco :=
    (@AddCircle.measurableEquivIco 1 hp 0).trans
      ⟨Equiv.subtypeEquivRight fun _ ↦ by simp [Set.mem_Ico],
        measurable_subtype_coe.subtype_mk, measurable_subtype_coe.subtype_mk⟩
  have he_mp : MeasureTheory.MeasurePreserving e
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) skewUnitIcoMeasure := by
    refine ⟨e.measurable, ?_⟩
    ext s hs
    rw [MeasureTheory.Measure.map_apply e.measurable hs, skewUnitIcoMeasure_def,
      (MeasurableEmbedding.subtype_coe measurableSet_Ico).comap_apply,
      @AddCircle.add_projection_respects_measure 1 hp 0 (e ⁻¹' s) (e.measurable hs)]
    have h1 : MeasureTheory.volume ((QuotientAddGroup.mk ⁻¹' (e ⁻¹' s)) ∩ Set.Ioc 0 (0 + 1)) =
        MeasureTheory.volume
          (((QuotientAddGroup.mk ⁻¹' (e ⁻¹' s)) ∩ Set.Ioc 0 (0 + 1)) ∩ Set.Ioo (0 : ℝ) 1) :=
      (volume_inter_Ioo_eq_of_subset_Icc (Set.inter_subset_right.trans
        (by rw [zero_add]; exact Set.Ioc_subset_Icc_self))).symm
    have h2 : MeasureTheory.volume ((Subtype.val : SkewUnitIco → ℝ) '' s) =
        MeasureTheory.volume (((Subtype.val : SkewUnitIco → ℝ) '' s) ∩ Set.Ioo (0 : ℝ) 1) :=
      (volume_inter_Ioo_eq_of_subset_Icc (T := (Subtype.val : SkewUnitIco → ℝ) '' s)
        fun _ ⟨y, _, hy⟩ ↦ hy ▸ Set.Ico_subset_Icc_self y.2).symm
    rw [h1, h2]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, zero_add, Set.mem_Ioo,
      Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨⟨hx_pre, -⟩, hx0, hx1⟩
      refine ⟨⟨x, ⟨hx0.le, hx1⟩, ?_, rfl⟩, hx0, hx1⟩
      have heq : e (QuotientAddGroup.mk x) = ⟨x, ⟨hx0.le, hx1⟩⟩ := by
        apply Subtype.ext
        change (@AddCircle.equivIco ℝ _ 1 _ _ hp 0 _ (QuotientAddGroup.mk x) : ℝ) = x
        rw [@AddCircle.equivIco_coe_eq ℝ _ 1 _ _ hp 0 _ x (by simp [hx0.le, hx1])]
      rwa [← heq]
    · rintro ⟨⟨y, hy, hys, rfl⟩, hx0, hx1⟩
      refine ⟨⟨?_, hx0, hx1.le⟩, hx0, hx1⟩
      have heq : e (QuotientAddGroup.mk y) = ⟨y, hy⟩ := by
        apply Subtype.ext
        change (@AddCircle.equivIco ℝ _ 1 _ _ hp 0 _ (QuotientAddGroup.mk y) : ℝ) = y
        rw [@AddCircle.equivIco_coe_eq ℝ _ 1 _ _ hp 0 _ y (by simp [hy.1, hy.2])]
      rw [heq]; exact hys
  have hsemi : Function.Semiconj e (· + (α : AddCircle (1 : ℝ))) (skewRotAdd α) := by
    intro y
    apply Subtype.ext
    rw [skewRotAdd_val]
    let x : ℝ := (e y).1
    have hxy : (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = y :=
      @AddCircle.coe_equivIco ℝ _ 1 _ _ hp 0 _ y
    have hadd : y + (α : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x + α) := by
      rw [← hxy]; rfl
    change (@AddCircle.equivIco ℝ _ 1 _ _ hp 0 _ (y + (α : AddCircle (1 : ℝ))) : ℝ) =
      Int.fract (x + α)
    rw [hadd, @AddCircle.coe_equivIco_mk_apply ℝ _ 1 _ _ hp _ (x + α), div_one, mul_one]
  exact ⟨measurePreserving_skewRotAdd α,
    he_mp.preErgodic_of_preErgodic_semiconj herg_circle.toPreErgodic hsemi⟩

private def IsFareyBracket (α : ℝ) (p : ℤ) (q : ℕ) (r : ℤ) (s : ℕ) : Prop :=
  0 < q ∧ 0 < s ∧ (q : ℤ) * r - p * (s : ℤ) = 1 ∧ (p : ℝ) < (q : ℝ) * α ∧ (s : ℝ) * α < (r : ℝ)

private lemma isFareyBracket_left_bound {α : ℝ} {p : ℤ} {q : ℕ} {r : ℤ} {s : ℕ}
    (hb : IsFareyBracket α p q r s) :
    Nat.Coprime p.natAbs q ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (s : ℝ) := by
  rcases hb with ⟨hq, hs, hdet, hlt1, hlt2⟩
  refine ⟨?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : (Nat.gcd p.natAbs q : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd p.natAbs q : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd : (Nat.gcd p.natAbs q : ℤ) ∣ 1 := by
      rw [← hdet]; exact dvd_sub (dvd_mul_of_dvd_left hd2 r) (dvd_mul_of_dvd_left hd1 s)
    exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hd)
  · rw [abs_of_pos (sub_pos.mpr hlt1), lt_div_iff₀ (Nat.cast_pos.mpr hs)]
    have hdetR : (q : ℝ) * (r : ℝ) - (p : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hdet
    nlinarith [(Nat.cast_pos (α := ℝ)).mpr hq]

private lemma isFareyBracket_right_bound {α : ℝ} {p : ℤ} {q : ℕ} {r : ℤ} {s : ℕ}
    (hb : IsFareyBracket α p q r s) :
    Nat.Coprime r.natAbs s ∧ |(s : ℝ) * α - (r : ℝ)| < 1 / (q : ℝ) := by
  rcases hb with ⟨hq, hs, hdet, hlt1, hlt2⟩
  refine ⟨?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : (Nat.gcd r.natAbs s : ℤ) ∣ r := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd r.natAbs s : ℤ) ∣ (s : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd : (Nat.gcd r.natAbs s : ℤ) ∣ 1 := by
      rw [← hdet]; exact dvd_sub (dvd_mul_of_dvd_right hd1 q) (dvd_mul_of_dvd_right hd2 p)
    exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hd)
  · rw [abs_of_neg (sub_neg.mpr hlt2), neg_sub, lt_div_iff₀ (Nat.cast_pos.mpr hq)]
    have hdetR : (q : ℝ) * (r : ℝ) - (p : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hdet
    nlinarith [(Nat.cast_pos (α := ℝ)).mpr hs]

private noncomputable def fareySeq (α : ℝ) : ℕ → ℤ × ℕ × ℤ × ℕ
  | 0 => (⌊α⌋, 1, ⌊α⌋ + 1, 1)
  | n + 1 =>
    let (p, q, r, s) := fareySeq α n
    if ((p + r : ℤ) : ℝ) < ((q + s : ℕ) : ℝ) * α then
      (p + r, q + s, r, s)
    else
      (p, q, p + r, q + s)

private lemma fareySeq_bracket {α : ℝ} (hα : Irrational α) (n : ℕ) :
    IsFareyBracket α (fareySeq α n).1 (fareySeq α n).2.1
      (fareySeq α n).2.2.1 (fareySeq α n).2.2.2 := by
  induction n with
  | zero =>
    refine ⟨one_pos, one_pos, by simp [fareySeq], ?_, ?_⟩
    · simp only [fareySeq, Nat.cast_one, one_mul]
      exact lt_of_le_of_ne (Int.floor_le α) fun h ↦ hα ⟨⌊α⌋, by simpa using h⟩
    · simp only [fareySeq, Nat.cast_one, one_mul, Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one α
  | succ n ih =>
    rcases hst : fareySeq α n with ⟨p, q, r, s⟩
    rw [hst] at ih; dsimp only at ih
    rcases ih with ⟨hq, hs, hdet, hlt1, hlt2⟩
    have hne : ((p + r : ℤ) : ℝ) ≠ ((q + s : ℕ) : ℝ) * α := fun heq ↦
      hα ⟨((p + r : ℤ) : ℚ) / ((q + s : ℕ) : ℚ), by
        have hqs : ((q + s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hqs heq ⊢; rw [div_eq_iff hqs, mul_comm]; exact heq⟩
    simp only [fareySeq, hst]
    split_ifs with hdir
    · dsimp only; refine ⟨by omega, hs, ?_, hdir, hlt2⟩
      push_cast; linarith
    · dsimp only; refine ⟨hq, by omega, ?_, hlt1, lt_of_le_of_ne (le_of_not_gt hdir) hne.symm⟩
      push_cast; linarith

private lemma exists_odd_farey_approx {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ Odd q ∧ Nat.Coprime p.natAbs q ∧
      |(q : ℝ) * α - (p : ℝ)| < 2 / (3 * (q : ℝ)) := by
  let isRight : ℕ → Prop := fun n ↦
    let (p, q, r, s) := fareySeq α n
    ((p + r : ℤ) : ℝ) < ((q + s : ℕ) : ℝ) * α
  have hstep_q : ∀ n, (fareySeq α n).2.1 ≤ (fareySeq α (n + 1)).2.1 := fun n ↦ by
    rcases h : fareySeq α n with ⟨p, q, r, s⟩
    simp only [fareySeq, h]; split_ifs <;> dsimp only <;> omega
  have hstep_s : ∀ n, (fareySeq α n).2.2.2 ≤ (fareySeq α (n + 1)).2.2.2 := fun n ↦ by
    rcases h : fareySeq α n with ⟨p, q, r, s⟩
    simp only [fareySeq, h]; split_ifs <;> dsimp only <;> omega
  have hq_mono : Monotone fun n ↦ (fareySeq α n).2.1 := monotone_nat_of_le_succ hstep_q
  have hs_mono : Monotone fun n ↦ (fareySeq α n).2.2.2 := monotone_nat_of_le_succ hstep_s
  have hinf_right : ∀ n₀, ∃ n ≥ n₀, isRight n := by
    intro n₀
    by_contra hall
    have hnot : ∀ n ≥ n₀, ¬ isRight n := fun n hn h ↦ hall ⟨n, hn, h⟩
    rcases h0 : fareySeq α n₀ with ⟨p₀, q₀, r₀, s₀⟩
    have hb0 := fareySeq_bracket hα n₀; rw [h0] at hb0
    have hloop : ∀ k, (fareySeq α (n₀ + k)).1 = p₀ ∧ (fareySeq α (n₀ + k)).2.1 = q₀ ∧
        (fareySeq α (n₀ + k)).2.2.2 = s₀ + k * q₀ := by
      intro k
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        have hnr : ¬ isRight (n₀ + k) := hnot (n₀ + k) (by omega)
        rcases hk : fareySeq α (n₀ + k) with ⟨p, q, r, s⟩
        dsimp only [isRight] at hnr; rw [hk] at ih hnr
        have hstep : fareySeq α (n₀ + (k + 1)) = (p, q, p + r, q + s) := by
          rw [show n₀ + (k + 1) = (n₀ + k) + 1 by omega]
          simp only [fareySeq, hk, ite_eq_right_iff]
          exact fun h ↦ absurd h hnr
        rw [hstep]
        refine ⟨ih.1, ih.2.1, ?_⟩
        dsimp only at ih ⊢; nlinarith [ih.2.1, ih.2.2]
    have hgap : 0 < (q₀ : ℝ) * α - (p₀ : ℝ) := sub_pos.mpr hb0.2.2.2.1
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((q₀ : ℝ) * α - (p₀ : ℝ)))
    have hbk := fareySeq_bracket hα (n₀ + k)
    have hbd := (isFareyBracket_left_bound hbk).2
    rw [(hloop k).1, (hloop k).2.1, (hloop k).2.2, abs_of_pos hgap] at hbd
    have hden : (k : ℝ) ≤ ((s₀ + k * q₀ : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith [hb0.1] : k ≤ s₀ + k * q₀)
    have h1 : 1 / ((s₀ + k * q₀ : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos one_pos hgap) hk
      exact one_div_le_one_div_of_le hkpos hden
    have h2 : 1 / (k : ℝ) < (q₀ : ℝ) * α - (p₀ : ℝ) := by
      rw [div_lt_iff₀ (lt_trans (div_pos one_pos hgap) hk), mul_comm]
      exact (div_lt_iff₀ hgap).mp hk
    linarith
  have hinf_left : ∀ n₀, ∃ n ≥ n₀, ¬ isRight n := by
    intro n₀
    by_contra hall
    have hyes : ∀ n ≥ n₀, isRight n := fun n hn ↦ Classical.byContradiction fun h ↦ hall ⟨n, hn, h⟩
    rcases h0 : fareySeq α n₀ with ⟨p₀, q₀, r₀, s₀⟩
    have hb0 := fareySeq_bracket hα n₀; rw [h0] at hb0
    have hloop : ∀ k, (fareySeq α (n₀ + k)).2.2.1 = r₀ ∧ (fareySeq α (n₀ + k)).2.2.2 = s₀ ∧
        (fareySeq α (n₀ + k)).2.1 = q₀ + k * s₀ := by
      intro k
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        have hr : isRight (n₀ + k) := hyes (n₀ + k) (by omega)
        rcases hk : fareySeq α (n₀ + k) with ⟨p, q, r, s⟩
        dsimp only [isRight] at hr; rw [hk] at ih hr
        have hstep : fareySeq α (n₀ + (k + 1)) = (p + r, q + s, r, s) := by
          rw [show n₀ + (k + 1) = (n₀ + k) + 1 by omega]
          simp only [fareySeq, hk, ite_eq_left_iff]
          exact fun h ↦ absurd hr h
        rw [hstep]
        refine ⟨ih.1, ih.2.1, ?_⟩
        dsimp only at ih ⊢; nlinarith [ih.2.1, ih.2.2]
    have hgap : 0 < (r₀ : ℝ) - (s₀ : ℝ) * α := sub_pos.mpr hb0.2.2.2.2
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((r₀ : ℝ) - (s₀ : ℝ) * α))
    have hbk := fareySeq_bracket hα (n₀ + k)
    have hbd := (isFareyBracket_right_bound hbk).2
    rw [(hloop k).1, (hloop k).2.1, (hloop k).2.2, abs_of_neg (sub_neg.mpr hb0.2.2.2.2),
      neg_sub] at hbd
    have hden : (k : ℝ) ≤ ((q₀ + k * s₀ : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith [hb0.2.1] : k ≤ q₀ + k * s₀)
    have h1 : 1 / ((q₀ + k * s₀ : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos one_pos hgap) hk
      exact one_div_le_one_div_of_le hkpos hden
    have h2 : 1 / (k : ℝ) < (r₀ : ℝ) - (s₀ : ℝ) * α := by
      rw [div_lt_iff₀ (lt_trans (div_pos one_pos hgap) hk), mul_comm]
      exact (div_lt_iff₀ hgap).mp hk
    linarith
  have hq_unb : ∀ M : ℕ, ∃ n, M ≤ (fareySeq α n).2.1 := by
    intro M
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, hrm⟩ := hinf_right n
      refine ⟨m + 1, ?_⟩
      have hqm : M ≤ (fareySeq α m).2.1 := hn.trans (hq_mono hm)
      have hbm := fareySeq_bracket hα m
      rcases hfm : fareySeq α m with ⟨p, q, r, s⟩
      dsimp only [isRight] at hrm; rw [hfm] at hqm hrm hbm
      have hstep : fareySeq α (m + 1) = (p + r, q + s, r, s) := by
        simp only [fareySeq, hfm, ite_eq_left_iff]; exact fun h ↦ absurd hrm h
      rw [hstep]; have := hbm.2.1; dsimp only at hqm this ⊢; omega
  have hs_unb : ∀ M : ℕ, ∃ n, M ≤ (fareySeq α n).2.2.2 := by
    intro M
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, hlm⟩ := hinf_left n
      refine ⟨m + 1, ?_⟩
      have hsm : M ≤ (fareySeq α m).2.2.2 := hn.trans (hs_mono hm)
      have hbm := fareySeq_bracket hα m
      rcases hfm : fareySeq α m with ⟨p, q, r, s⟩
      dsimp only [isRight] at hlm; rw [hfm] at hsm hlm hbm
      have hstep : fareySeq α (m + 1) = (p, q, p + r, q + s) := by
        simp only [fareySeq, hfm, ite_eq_right_iff]; exact fun h ↦ absurd h hlm
      rw [hstep]; have := hbm.1; dsimp only at hsm this ⊢; omega
  obtain ⟨nq, hnq⟩ := hq_unb N
  obtain ⟨ns, hns⟩ := hs_unb N
  let n₀ := max nq ns
  obtain ⟨nr, hnr, hright_nr⟩ := hinf_right n₀
  have hex_left : ∃ k : ℕ, ¬ isRight (nr + k) := by
    obtain ⟨m, hm, hlm⟩ := hinf_left nr
    exact ⟨m - nr, by rwa [Nat.add_sub_cancel' hm]⟩
  let k₀ := Nat.find hex_left
  have hk₀_spec : ¬ isRight (nr + k₀) := Nat.find_spec hex_left
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, add_zero] at hk₀_spec; exact hk₀_spec hright_nr
  let n := nr + (k₀ - 1)
  have hn_ge : n₀ ≤ n := by omega
  have hright_n : isRight n := by
    by_contra hn_left
    have hle := Nat.find_min' hex_left hn_left
    omega
  have hleft_n1 : ¬ isRight (n + 1) := by
    rwa [show n + 1 = nr + k₀ by omega]
  rcases hfn : fareySeq α n with ⟨p, q, r, s⟩
  have hB0 : IsFareyBracket α p q r s := by simpa [hfn] using fareySeq_bracket hα n
  have hN_q : N ≤ q := by
    have := hnq.trans (hq_mono ((le_max_left nq ns).trans hn_ge))
    dsimp only at this; rwa [hfn] at this
  have hN_s : N ≤ s := by
    have := hns.trans (hs_mono ((le_max_right nq ns).trans hn_ge))
    dsimp only at this; rwa [hfn] at this
  have hfn1 : fareySeq α (n + 1) = (p + r, q + s, r, s) := by
    rw [fareySeq, hfn]; simp only [ite_eq_left_iff]
    exact fun h ↦ absurd (by simpa [isRight, hfn] using hright_n) h
  have hB1 : IsFareyBracket α (p + r) (q + s) r s := by
    simpa [hfn1] using fareySeq_bracket hα (n + 1)
  have hfn2 : fareySeq α (n + 2) = (p + r, q + s, p + r + r, q + s + s) := by
    rw [fareySeq, hfn1]; simp only [ite_eq_right_iff]
    exact fun h ↦ absurd h (by simpa [isRight, hfn1] using hleft_n1)
  have hB2 : IsFareyBracket α (p + r) (q + s) (p + r + r) (q + s + s) := by
    simpa [hfn2] using fareySeq_bracket hα (n + 2)
  have hlt_frac : ∀ {a b : ℕ} {x : ℝ}, 0 < a → 0 < b → 3 * a ≤ 2 * b →
      x < 1 / (b : ℝ) → x < 2 / (3 * (a : ℝ)) := by
    intro a b x ha hb h32 hx
    refine hx.trans_le ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (by positivity)]
    have : (3 * a : ℝ) ≤ 2 * b := by exact_mod_cast h32
    linarith
  have hpar : Odd q ∨ Odd s := by
    by_contra hboth
    have hq_e : Even q := Nat.not_odd_iff_even.mp fun h ↦ hboth (Or.inl h)
    have hs_e : Even s := Nat.not_odd_iff_even.mp fun h ↦ hboth (Or.inr h)
    rcases hq_e with ⟨a, rfl⟩; rcases hs_e with ⟨b, rfl⟩
    have hdet : ((a + a : ℕ) : ℤ) * r - p * ((b + b : ℕ) : ℤ) = 1 := hB0.2.2.1
    push_cast at hdet
    have h2 : (2 : ℤ) ∣ 1 := ⟨(a : ℤ) * r - p * (b : ℤ), by linarith⟩
    omega
  rcases Nat.even_or_odd q with hqe | hqo <;> rcases Nat.even_or_odd s with hse | hso
  · exfalso; exact hpar.elim (Nat.not_odd_iff_even.mpr hqe) (Nat.not_odd_iff_even.mpr hse)
  · by_cases hle : s ≤ 2 * q
    · exact ⟨r, s, hN_s, hso, (isFareyBracket_right_bound hB1).1,
        hlt_frac hB1.2.1 hB1.1 (by omega) (isFareyBracket_right_bound hB1).2⟩
    · refine ⟨p + r, q + s, by omega, hqe.add_odd hso, (isFareyBracket_left_bound hB2).1,
        hlt_frac hB2.1 hB2.2.1 (by omega) (isFareyBracket_left_bound hB2).2⟩
  · have hq1_odd : Odd (q + s) := hqo.add_even hse
    have hs2_odd : Odd (q + s + s) := hq1_odd.add_even hse
    have hB3 := fareySeq_bracket hα (n + 3)
    rw [fareySeq, hfn2] at hB3
    dsimp only at hB3
    split_ifs at hB3 with hdir3
    · dsimp only at hB3
      exact ⟨p + r + r, q + s + s, by omega, hs2_odd, (isFareyBracket_right_bound hB3).1,
        hlt_frac hB3.2.1 hB3.1 (by omega) (isFareyBracket_right_bound hB3).2⟩
    · dsimp only at hB3
      exact ⟨p + r, q + s, by omega, hq1_odd, (isFareyBracket_left_bound hB3).1,
        hlt_frac hB3.1 hB3.2.1 (by omega) (isFareyBracket_left_bound hB3).2⟩
  · by_cases hle : 3 * q ≤ 2 * s
    · exact ⟨p, q, hN_q, hqo, (isFareyBracket_left_bound hB0).1,
        hlt_frac hB0.1 hB0.2.1 hle (isFareyBracket_left_bound hB0).2⟩
    · exact ⟨r, s, hN_s, hso, (isFareyBracket_right_bound hB1).1,
        hlt_frac hB1.2.1 hB1.1 (by omega) (isFareyBracket_right_bound hB1).2⟩

private lemma skewCocycle_eq_one_or_neg_one {α : ℝ} {p : ℤ} {m k : ℕ}
    (hcop : Nat.Coprime p.natAbs (2 * m + 1))
    {x : SkewUnitIco} {u : ℝ}
    (hx : x.1 = (k : ℝ) / (2 * m + 1 : ℕ) + u)
    (hu0 : max 0 (-((2 * m + 1 : ℕ) * α - (p : ℝ))) < u)
    (hu1 : u < 1 / (2 * m + 1 : ℕ) - max 0 ((2 * m + 1 : ℕ) * α - (p : ℝ))) :
    skewCocycle α (2 * m + 1) x = 1 ∨ skewCocycle α (2 * m + 1) x = -1 := by
  set q : ℕ := 2 * m + 1
  set δ : ℝ := (q : ℝ) * α - (p : ℝ)
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  let rem : ℕ → ℕ := fun j ↦ (((k : ℤ) + (j : ℤ) * p) % (q : ℤ)).toNat
  have hrem_lt : ∀ j, rem j < q := fun j ↦ by
    dsimp [rem]
    have hnn := Int.emod_nonneg ((k : ℤ) + (j : ℤ) * p) (Int.natCast_ne_zero.mpr hqpos.ne')
    have hlt := Int.emod_lt_of_pos ((k : ℤ) + (j : ℤ) * p) (Int.natCast_pos.mpr hqpos)
    omega
  have hrem_cast : ∀ j, (rem j : ℤ) = ((k : ℤ) + (j : ℤ) * p) % (q : ℤ) := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hqpos.ne'))
  have hrem_inj : Set.InjOn rem (Finset.range q : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have heqZ : ((k : ℤ) + (j₁ : ℤ) * p) % (q : ℤ) = ((k : ℤ) + (j₂ : ℤ) * p) % (q : ℤ) := by
      rw [← hrem_cast j₁, ← hrem_cast j₂, heq]
    have hdvd : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * p := by
      have hsub := Int.ModEq.dvd heqZ.symm
      have heq_sub : ((k : ℤ) + (j₁ : ℤ) * p) - ((k : ℤ) + (j₂ : ℤ) * p) =
          ((j₁ : ℤ) - (j₂ : ℤ)) * p := by ring
      rwa [heq_sub] at hsub
    have hcopZ : IsCoprime (q : ℤ) p := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact hcop.symm
    have hdvd_j : (q : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd
    rcases hdvd_j with ⟨c, hc⟩
    have h0 : c = 0 := by nlinarith
    rw [h0, mul_zero] at hc
    omega
  have hrem_bij : Set.BijOn rem (Finset.range q) (Finset.range q) := by
    refine ⟨fun j _ ↦ Finset.mem_range.mpr (hrem_lt j), hrem_inj, ?_⟩
    have hcard : (Finset.image rem (Finset.range q)).card = (Finset.range q).card :=
      Finset.card_image_of_injOn hrem_inj
    have hsub : Finset.image rem (Finset.range q) ⊆ Finset.range q :=
      Finset.image_subset_iff.mpr fun j _ ↦ Finset.mem_range.mpr (hrem_lt j)
    have himg : Finset.image rem (Finset.range q) = Finset.range q :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro r hr
    have hr' : r ∈ Finset.image rem (Finset.range q) := himg.symm ▸ hr
    rcases Finset.mem_image.mp hr' with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  have hshift_pos : ∀ j < q, 0 < u + (j : ℝ) * δ / (q : ℝ) := fun j hj ↦ by
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hjlt : (j : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hj
    by_cases hδ : 0 ≤ δ
    · have hu : 0 < u := lt_of_le_of_lt (le_max_left _ _) hu0
      have hterm : 0 ≤ (j : ℝ) * δ / (q : ℝ) := by positivity
      linarith
    · have hδneg : δ < 0 := lt_of_not_ge hδ
      have hu : -δ < u := lt_of_le_of_lt (le_max_right _ _) hu0
      have hterm : δ < (j : ℝ) * δ / (q : ℝ) := by
        rw [lt_div_iff₀ hqR]; nlinarith
      linarith
  have hshift_lt : ∀ j < q, u + (j : ℝ) * δ / (q : ℝ) < 1 / (q : ℝ) := fun j hj ↦ by
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hjlt : (j : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hj
    by_cases hδ : 0 ≤ δ
    · have hu : u < 1 / (q : ℝ) - δ := lt_of_lt_of_le hu1 (by linarith [le_max_right 0 δ])
      have hterm : (j : ℝ) * δ / (q : ℝ) ≤ δ := by
        rw [div_le_iff₀ hqR]; nlinarith
      linarith
    · have hδneg : δ < 0 := lt_of_not_ge hδ
      have hu : u < 1 / (q : ℝ) := lt_of_lt_of_le hu1 (by linarith [le_max_left 0 δ])
      have hterm : (j : ℝ) * δ / (q : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hjR hδneg.le) hqR.le
      linarith
  have hrot_val : ∀ j < q,
      (skewRotAdd ((j : ℝ) * α) x).1 = (rem j : ℝ) / (q : ℝ) + u + (j : ℝ) * δ / (q : ℝ) := by
    intro j hj
    rw [skewRotAdd_val, hx]
    set t : ℤ := ((k : ℤ) + (j : ℤ) * p) / (q : ℤ)
    have hdiv_mod : (k : ℤ) + (j : ℤ) * p = (q : ℤ) * t + (rem j : ℤ) := by
      rw [hrem_cast j]; exact (Int.mul_ediv_add_emod _ _).symm
    have hdiv_modR : (k : ℝ) + (j : ℝ) * (p : ℝ) = (q : ℝ) * (t : ℝ) + (rem j : ℝ) := by
      exact_mod_cast hdiv_mod
    have hsplit : (k : ℝ) / (q : ℝ) + u + (j : ℝ) * α =
        ((rem j : ℝ) / (q : ℝ) + u + (j : ℝ) * δ / (q : ℝ)) + (t : ℝ) := by
      have hα_eq : α = ((p : ℝ) + δ) / (q : ℝ) := by
        dsimp [δ]; field_simp [hqR.ne']; ring
      rw [hα_eq]; field_simp [hqR.ne']; linarith
    rw [hsplit, Int.fract_add_intCast]
    apply Int.fract_eq_self.mpr
    have hr0 : (0 : ℝ) ≤ (rem j : ℝ) / (q : ℝ) := by positivity
    have hr_le : (rem j : ℝ) ≤ (q : ℝ) - 1 := by
      have : rem j + 1 ≤ q := hrem_lt j
      have : ((rem j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    refine ⟨by linarith [hshift_pos j hj], ?_⟩
    have hdiv_le : (rem j : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) :=
      div_le_div_of_nonneg_right hr_le hqR.le
    have hsum : ((q : ℝ) - 1) / (q : ℝ) + 1 / (q : ℝ) = 1 := by field_simp [hqR.ne']; ring
    linarith [hshift_lt j hj]
  have hstep_lt : ∀ j < q, rem j < m →
      halfIntervalStep (skewRotAdd ((j : ℝ) * α) x).1 = 1 := fun j hj hrm ↦ by
    apply halfIntervalStep_of_lt
    rw [hrot_val j hj]
    have hrm' : (rem j : ℝ) ≤ (m : ℝ) - 1 := by
      have : rem j + 1 ≤ m := hrm
      have : ((rem j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hdiv_le : (rem j : ℝ) / (q : ℝ) ≤ ((m : ℝ) - 1) / (q : ℝ) :=
      div_le_div_of_nonneg_right hrm' hqR.le
    have hm_half : (m : ℝ) / (q : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hqR two_pos]
      have : (2 * m : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 * m < q)
      linarith
    have hcomb : ((m : ℝ) - 1) / (q : ℝ) + 1 / (q : ℝ) = (m : ℝ) / (q : ℝ) := by
      field_simp [hqR.ne']; ring
    linarith [hshift_lt j hj]
  have hstep_gt : ∀ j < q, m < rem j →
      halfIntervalStep (skewRotAdd ((j : ℝ) * α) x).1 = -1 := fun j hj hrm ↦ by
    apply halfIntervalStep_of_ge
    rw [hrot_val j hj]
    have hrm' : (m : ℝ) + 1 ≤ (rem j : ℝ) := by
      have : m + 1 ≤ rem j := hrm
      have : ((m + 1 : ℕ) : ℝ) ≤ (rem j : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hdiv_ge : ((m : ℝ) + 1) / (q : ℝ) ≤ (rem j : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right hrm' hqR.le
    have hm_half : 1 / 2 ≤ ((m : ℝ) + 1) / (q : ℝ) := by
      rw [div_le_div_iff₀ two_pos hqR]
      have : (q : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
        have : q ≤ 2 * (m + 1) := by omega
        have : (q : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      linarith
    linarith [hshift_pos j hj]
  obtain ⟨jm, hjm_mem, hjm_eq⟩ := hrem_bij.surjOn (Finset.mem_range.mpr (by omega : m < q))
  have hjm_lt : jm < q := Finset.mem_range.mp hjm_mem
  let g : ℕ → ℤ := fun r ↦ if r < m then 1 else if m < r then -1 else
    halfIntervalStep (skewRotAdd ((jm : ℝ) * α) x).1
  have hsum_eq : skewCocycle α q x = ∑ r ∈ Finset.range q, g r := by
    rw [skewCocycle]
    refine Finset.sum_nbij rem (fun j _ ↦ Finset.mem_range.mpr (hrem_lt j)) hrem_inj hrem_bij.surjOn
      fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    dsimp only [g]
    rcases lt_trichotomy (rem j) m with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; exact hstep_lt j hjlt hlt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd heq (ne_of_lt h)),
        ite_eq_right_iff.mpr (fun h ↦ absurd heq (ne_of_gt h))]
      have hjeq : j = jm := hrem_inj hj hjm_mem (heq.trans hjm_eq.symm)
      rw [hjeq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hgt (not_lt_of_gt h)),
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      exact hstep_gt j hjlt hgt
  have hsplit_sum : ∑ r ∈ Finset.range q, g r =
      halfIntervalStep (skewRotAdd ((jm : ℝ) * α) x).1 := by
    rw [show q = m + 1 + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have h1 : ∑ r ∈ Finset.range m, g r = (m : ℤ) := by
      have : ∀ r ∈ Finset.range m, g r = 1 := fun r hr ↦ by
        dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) h]
      rw [Finset.sum_congr rfl this]; simp
    have h2 : g m = halfIntervalStep (skewRotAdd ((jm : ℝ) * α) x).1 := by
      dsimp [g]; simp
    have h3 : ∑ r ∈ Finset.range m, g (m + 1 + r) = -(m : ℤ) := by
      have : ∀ r ∈ Finset.range m, g (m + 1 + r) = -1 := fun r _ ↦ by
        dsimp [g]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      rw [Finset.sum_congr rfl this]; simp
    rw [h1, h2, h3]; ring
  rw [hsum_eq, hsplit_sum]
  by_cases hlt : (skewRotAdd ((jm : ℝ) * α) x).1 < 1 / 2
  · exact Or.inl (halfIntervalStep_of_lt hlt)
  · exact Or.inr (halfIntervalStep_of_ge (le_of_not_gt hlt))

private lemma exists_density_Ioo {B' : Set ℝ} (hBm : MeasurableSet B')
    (hBsub : B' ⊆ Set.Ico (0 : ℝ) 1) (hBpos : 0 < MeasureTheory.volume B') :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      MeasureTheory.volume (Set.Ioo a b \ B') < ENNReal.ofReal ((b - a) / 10) := by
  let S := B' ∩ Set.Ioo (0 : ℝ) 1
  have hSvol : MeasureTheory.volume S = MeasureTheory.volume B' :=
    volume_inter_Ioo_eq_of_subset_Icc (hBsub.trans Set.Ico_subset_Icc_self)
  have hSne : MeasureTheory.volume.restrict S ≠ 0 := by
    intro h0
    have hval := congrArg (fun μ : MeasureTheory.Measure ℝ ↦ μ Set.univ) h0
    simp only [MeasureTheory.Measure.restrict_apply_univ, FunLike.coe_zero,
      Pi.zero_apply, hSvol] at hval
    exact hBpos.ne' hval
  have hae :=
    Besicovitch.ae_tendsto_measure_inter_div (MeasureTheory.volume : MeasureTheory.Measure ℝ) S
  have hae_mem : ∀ᵐ x ∂MeasureTheory.volume.restrict S, x ∈ S :=
    MeasureTheory.ae_restrict_mem (hBm.inter measurableSet_Ioo)
  obtain ⟨x, hxS, htend⟩ :=
    @Filter.Eventually.exists _ _ _ (MeasureTheory.ae_neBot.mpr hSne) (hae_mem.and hae)
  have h910_eq : (9 / 10 : ENNReal) = ENNReal.ofReal (9 / 10) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hopen : Set.Ioi ((9 / 10 : ENNReal)) ∈ nhds (1 : ENNReal) :=
    isOpen_Ioi.mem_nhds (by
      rw [h910_eq, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have hev1 := htend.eventually hopen
  have hmin : 0 < min x (1 - x) := lt_min hxS.2.1 (sub_pos.mpr hxS.2.2)
  have hev2 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r < min x (1 - x) :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hmin)
  have hev3 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hratio, hrmin, hrpos⟩ := (hev1.and (hev2.and hev3)).exists
  have hr_x : r < x := lt_of_lt_of_le hrmin (min_le_left _ _)
  have hr_1x : r < 1 - x := lt_of_lt_of_le hrmin (min_le_right _ _)
  refine ⟨x - r, x + r, by linarith, by linarith, by linarith, ?_⟩
  have hcb_vol : MeasureTheory.volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_closedBall]
  have hIoo_vol : MeasureTheory.volume (Set.Ioo (x - r) (x + r)) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Ioo]; ring_nf
  have hsub_Ioo : Set.Ioo (x - r) (x + r) ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hinter_eq : MeasureTheory.volume (S ∩ Metric.closedBall x r) =
      MeasureTheory.volume (B' ∩ Set.Ioo (x - r) (x + r)) := by
    have hsub1 : (S ∩ Metric.closedBall x r) \ (B' ∩ Set.Ioo (x - r) (x + r)) ⊆
        ({x - r, x + r} : Set ℝ) := by
      rintro y ⟨⟨⟨hyB, _⟩, hycb⟩, hynot⟩
      rw [Real.closedBall_eq_Icc] at hycb
      by_cases h1 : y = x - r
      · exact Or.inl h1
      · by_cases h2 : y = x + r
        · exact Or.inr h2
        · exact (hynot ⟨hyB, lt_of_le_of_ne hycb.1 (Ne.symm h1), lt_of_le_of_ne hycb.2 h2⟩).elim
    have hsub2 : B' ∩ Set.Ioo (x - r) (x + r) ⊆ S ∩ Metric.closedBall x r := fun y ⟨hyB, hyI⟩ ↦
      ⟨⟨hyB, hsub_Ioo hyI⟩, by rw [Real.closedBall_eq_Icc]; exact ⟨hyI.1.le, hyI.2.le⟩⟩
    have hnull : MeasureTheory.volume
        ((S ∩ Metric.closedBall x r) \ (B' ∩ Set.Ioo (x - r) (x + r))) = 0 :=
      MeasureTheory.measure_mono_null hsub1 (Set.Finite.measure_zero (by simp) _)
    rw [← Set.union_sdiff_cancel hsub2]
    exact le_antisymm ((MeasureTheory.measure_union_le _ _).trans (by rw [hnull, add_zero]))
      (MeasureTheory.measure_mono Set.subset_union_left)
  have hcb_ne0 : MeasureTheory.volume (Metric.closedBall x r) ≠ 0 := by
    rw [hcb_vol]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hcb_ntop : MeasureTheory.volume (Metric.closedBall x r) ≠ ⊤ := by
    rw [hcb_vol]; exact ENNReal.ofReal_ne_top
  have hmul : (9 / 10 : ENNReal) * ENNReal.ofReal (2 * r) <
      MeasureTheory.volume (B' ∩ Set.Ioo (x - r) (x + r)) := by
    rw [← hinter_eq, ← hcb_vol]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hcb_ne0) (Or.inl hcb_ntop)).mp hratio
  have hpart : MeasureTheory.volume (Set.Ioo (x - r) (x + r) \ B') +
      MeasureTheory.volume (B' ∩ Set.Ioo (x - r) (x + r)) = ENNReal.ofReal (2 * r) := by
    rw [← hIoo_vol, Set.inter_comm B']
    exact MeasureTheory.measure_sdiff_add_inter (Set.Ioo (x - r) (x + r)) hBm
  have h10 : (9 / 10 : ENNReal) * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (((x + r) - (x - r)) / 10) = ENNReal.ofReal (2 * r) := by
    rw [h910_eq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
      (by linarith)]
    congr 1; ring
  have hlt_add : MeasureTheory.volume (Set.Ioo (x - r) (x + r) \ B') +
      (9 / 10 : ENNReal) * ENNReal.ofReal (2 * r) <
      ENNReal.ofReal (((x + r) - (x - r)) / 10) +
      (9 / 10 : ENNReal) * ENNReal.ofReal (2 * r) := by
    calc MeasureTheory.volume (Set.Ioo (x - r) (x + r) \ B') +
          (9 / 10 : ENNReal) * ENNReal.ofReal (2 * r)
        < MeasureTheory.volume (Set.Ioo (x - r) (x + r) \ B') +
          MeasureTheory.volume (B' ∩ Set.Ioo (x - r) (x + r)) :=
          ENNReal.add_lt_add_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (hIoo_vol ▸ MeasureTheory.measure_mono Set.sdiff_subset)) hmul
      _ = ENNReal.ofReal (2 * r) := hpart
      _ = (9 / 10 : ENNReal) * ENNReal.ofReal (2 * r) +
          ENNReal.ofReal (((x + r) - (x - r)) / 10) := h10.symm
      _ = ENNReal.ofReal (((x + r) - (x - r)) / 10) +
          (9 / 10 : ENNReal) * ENNReal.ofReal (2 * r) := add_comm _ _
  have h910_ne_top : (9 / 10 : ENNReal) * ENNReal.ofReal (2 * r) ≠ ⊤ := by
    rw [h910_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact (ENNReal.add_lt_add_iff_right h910_ne_top).mp hlt_add

private lemma exists_essential_step_one_or_neg_one {α : ℝ} (hα : Irrational α)
    {B : Set SkewUnitIco} (hBm : MeasurableSet B) (hBpos : 0 < skewUnitIcoMeasure B) :
    ∃ (q : ℕ) (x : SkewUnitIco), x ∈ B ∧ skewRotAdd ((q : ℝ) * α) x ∈ B ∧
      (skewCocycle α q x = 1 ∨ skewCocycle α q x = -1) := by
  let B' : Set ℝ := Subtype.val '' B
  have hemb : MeasurableEmbedding (Subtype.val : SkewUnitIco → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hB'm : MeasurableSet B' := hemb.measurableSet_image.mpr hBm
  have hB'sub : B' ⊆ Set.Ico (0 : ℝ) 1 := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  have hB'vol : MeasureTheory.volume B' = skewUnitIcoMeasure B := by
    rw [skewUnitIcoMeasure_def, hemb.comap_apply]
  obtain ⟨a, b, ha0, hab, hb1, hdens⟩ := exists_density_Ioo hB'm hB'sub (hB'vol ▸ hBpos)
  let c : ℝ := min a (min (1 - b) ((b - a) / 100))
  have hcpos : 0 < c := lt_min ha0 (lt_min (sub_pos.mpr hb1) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  obtain ⟨p, q, hNq, ⟨m, rfl⟩, hcop, happrox⟩ := exists_odd_farey_approx hα (max N 1)
  set qN : ℕ := 2 * m + 1
  set δ : ℝ := (qN : ℝ) * α - (p : ℝ)
  have hqpos : 0 < qN := by omega
  have hqR : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr hqpos
  have hq_inv : 1 / (qN : ℝ) < c := by
    have hNqR : (N : ℝ) ≤ (qN : ℝ) := by exact_mod_cast (le_max_left N 1).trans hNq
    have hqgt : 1 / c < (qN : ℝ) := lt_of_lt_of_le hN hNqR
    rw [div_lt_iff₀ hqR, mul_comm]
    exact (div_lt_iff₀ hcpos).mp hqgt
  have hq_a : 1 / (qN : ℝ) < a := lt_of_lt_of_le hq_inv (min_le_left _ _)
  have hq_1b : 1 / (qN : ℝ) < 1 - b :=
    lt_of_lt_of_le hq_inv ((min_le_right _ _).trans (min_le_left _ _))
  have hq_ba : 1 / (qN : ℝ) < (b - a) / 100 :=
    lt_of_lt_of_le hq_inv ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_lt_inv : |δ| < 1 / (qN : ℝ) := by
    refine happrox.trans ?_
    rw [div_lt_div_iff₀ (by positivity) hqR]; linarith
  let goodInt : ℕ → Set ℝ := fun k ↦
    Set.Ioo ((k : ℝ) / (qN : ℝ) + max 0 (-δ)) (((k : ℝ) + 1) / (qN : ℝ) - max 0 δ)
  let G : Set ℝ := ⋃ k ∈ Finset.range qN, goodInt k
  let kLo : ℕ := Nat.ceil (a * (qN : ℝ))
  let kHi : ℕ := Nat.floor (b * (qN : ℝ))
  have hkHi_le : kHi ≤ qN := by
    have : b * (qN : ℝ) ≤ (qN : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast this)
  have hkLo_le : kLo ≤ kHi := by
    have h1 : (kLo : ℝ) < a * (qN : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : b * (qN : ℝ) - 1 < (kHi : ℝ) := Nat.sub_one_lt_floor (b * (qN : ℝ))
    have hbaq : (100 : ℝ) < (b - a) * (qN : ℝ) := by
      have := (div_lt_iff₀ hqR).mp (by linarith : 1 / (qN : ℝ) < (b - a) / 100)
      linarith
    have : (kLo : ℝ) < (kHi : ℝ) := by linarith
    exact_mod_cast this.le
  have hG_lb : ENNReal.ofReal ((32 / 100 : ℝ) * (b - a)) <
      MeasureTheory.volume (Set.Ioo a b ∩ G) := by
    let idx : Finset ℕ := Finset.Ico kLo kHi
    have hsub_G : (⋃ k ∈ idx, goodInt k) ⊆ Set.Ioo a b ∩ G := by
      intro y hy
      simp only [Set.mem_iUnion, Finset.mem_Ico, idx] at hy
      rcases hy with ⟨k, ⟨hk1, hk2⟩, hyk⟩
      have hkq : k < qN := lt_of_lt_of_le hk2 hkHi_le
      have hka : a ≤ (k : ℝ) / (qN : ℝ) := by
        rw [le_div_iff₀ hqR]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hk1)
      have hkb : ((k : ℝ) + 1) / (qN : ℝ) ≤ b := by
        rw [div_le_iff₀ hqR]
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (kHi : ℝ) := by exact_mod_cast hk2
        push_cast at hle
        exact hle.trans (Nat.floor_le (mul_nonneg (by linarith) hqR.le))
      have hma : 0 ≤ max 0 (-δ) := le_max_left _ _
      have hmb : 0 ≤ max 0 δ := le_max_left _ _
      refine ⟨⟨by linarith [hyk.1], by linarith [hyk.2]⟩, ?_⟩
      exact Set.mem_biUnion (Finset.mem_range.mpr hkq) hyk
    have hdisj : Set.PairwiseDisjoint (idx : Set ℕ) goodInt := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      have hma : 0 ≤ max 0 (-δ) := le_max_left _ _
      have hmb : 0 ≤ max 0 δ := le_max_left _ _
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((k₁ : ℝ) + 1) / (qN : ℝ) ≤ (k₂ : ℝ) / (qN : ℝ) := by
          apply div_le_div_of_nonneg_right _ hqR.le
          have : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
          push_cast at this; exact this
        linarith [hy₁.2, hy₂.1]
      · have hle : ((k₂ : ℝ) + 1) / (qN : ℝ) ≤ (k₁ : ℝ) / (qN : ℝ) := by
          apply div_le_div_of_nonneg_right _ hqR.le
          have : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
          push_cast at this; exact this
        linarith [hy₂.2, hy₁.1]
    have hvol_piece : ∀ k, ENNReal.ofReal (1 / (3 * (qN : ℝ))) ≤
        MeasureTheory.volume (goodInt k) := fun k ↦ by
      rw [Real.volume_Ioo]
      apply ENNReal.ofReal_le_ofReal
      have hlen : (((k : ℝ) + 1) / (qN : ℝ) - max 0 δ) - ((k : ℝ) / (qN : ℝ) + max 0 (-δ)) =
          1 / (qN : ℝ) - |δ| := by
        have hmax : max 0 δ + max 0 (-δ) = |δ| := by
          rcases le_total 0 δ with h | h
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h]; ring
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h]; ring
        have hdiff : ((k : ℝ) + 1) / (qN : ℝ) - (k : ℝ) / (qN : ℝ) = 1 / (qN : ℝ) := by
          field_simp [hqR.ne']; ring
        linarith
      rw [hlen]
      have : 1 / (qN : ℝ) - 2 / (3 * (qN : ℝ)) = 1 / (3 * (qN : ℝ)) := by
        field_simp [hqR.ne']; ring
      linarith
    have hvol_union : MeasureTheory.volume (⋃ k ∈ idx, goodInt k) =
        ∑ k ∈ idx, MeasureTheory.volume (goodInt k) :=
      MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo
    have hsum_ge : ENNReal.ofReal ((idx.card : ℝ) * (1 / (3 * (qN : ℝ)))) ≤
        MeasureTheory.volume (Set.Ioo a b ∩ G) := by
      refine le_trans ?_ (MeasureTheory.measure_mono hsub_G)
      rw [hvol_union]
      calc ENNReal.ofReal ((idx.card : ℝ) * (1 / (3 * (qN : ℝ))))
          = (idx.card : ENNReal) * ENNReal.ofReal (1 / (3 * (qN : ℝ))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = ∑ _k ∈ idx, ENNReal.ofReal (1 / (3 * (qN : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ idx, MeasureTheory.volume (goodInt k) :=
            Finset.sum_le_sum fun k _ ↦ hvol_piece k
    refine lt_of_lt_of_le ?_ hsum_ge
    have hcard : (idx.card : ℝ) = (kHi : ℝ) - (kLo : ℝ) := by
      dsimp [idx]; rw [Nat.card_Ico, Nat.cast_sub hkLo_le]
    have h1 : (kLo : ℝ) < a * (qN : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : b * (qN : ℝ) - 1 < (kHi : ℝ) := Nat.sub_one_lt_floor (b * (qN : ℝ))
    have hbaq : (100 : ℝ) < (b - a) * (qN : ℝ) := by
      have := (div_lt_iff₀ hqR).mp hq_ba; linarith
    have h3 : (98 / 100 : ℝ) * ((b - a) * (qN : ℝ)) < (kHi : ℝ) - (kLo : ℝ) := by linarith
    have h4 : (32 / 100 : ℝ) * (b - a) <
        ((98 / 100 : ℝ) * ((b - a) * (qN : ℝ))) * (1 / (3 * (qN : ℝ))) := by
      field_simp [hqR.ne']; linarith
    have hlt_real : (32 / 100 : ℝ) * (b - a) < (idx.card : ℝ) * (1 / (3 * (qN : ℝ))) := by
      rw [hcard]; exact lt_trans h4 (mul_lt_mul_of_pos_right h3 (by positivity))
    have hpos_rhs : 0 < (idx.card : ℝ) * (1 / (3 * (qN : ℝ))) :=
      lt_trans (by linarith) hlt_real
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hlt_real
  have hbad_ub : MeasureTheory.volume (Set.Ioo a b \ (B' ∩ (· + δ) ⁻¹' B')) <
      ENNReal.ofReal ((21 / 100 : ℝ) * (b - a)) := by
    have hdecomp : Set.Ioo a b \ (B' ∩ (· + δ) ⁻¹' B') ⊆
        (Set.Ioo a b \ B') ∪ (Set.Ioo a b \ (· + δ) ⁻¹' B') := by
      rintro y ⟨hy, hnot⟩
      by_cases hyB : y ∈ B'
      · exact Or.inr ⟨hy, fun h ↦ hnot ⟨hyB, h⟩⟩
      · exact Or.inl ⟨hy, hyB⟩
    have hshift_eq : MeasureTheory.volume (Set.Ioo a b \ (· + δ) ⁻¹' B') =
        MeasureTheory.volume (Set.Ioo (a + δ) (b + δ) \ B') := by
      have hpre : (· + δ) ⁻¹' (Set.Ioo (a + δ) (b + δ) \ B') =
          Set.Ioo a b \ (· + δ) ⁻¹' B' := by
        ext y; simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_Ioo]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
      rw [← hpre, MeasureTheory.measure_preimage_add_right]
    have hshift_sub : Set.Ioo (a + δ) (b + δ) \ B' ⊆
        (Set.Ioo a b \ B') ∪ (Set.Ioo (a + δ) (b + δ) \ Set.Ioo a b) := by
      rintro y ⟨hy, hyB⟩
      by_cases hy0 : y ∈ Set.Ioo a b
      · exact Or.inl ⟨hy0, hyB⟩
      · exact Or.inr ⟨hy, hy0⟩
    have htail : MeasureTheory.volume (Set.Ioo (a + δ) (b + δ) \ Set.Ioo a b) ≤
        ENNReal.ofReal |δ| := by
      by_cases hδ : 0 ≤ δ
      · have hsub : Set.Ioo (a + δ) (b + δ) \ Set.Ioo a b ⊆ Set.Ico b (b + δ) := by
          rintro y ⟨⟨h1, h2⟩, hnot⟩
          exact ⟨le_of_not_gt fun hlt ↦ hnot ⟨by linarith, hlt⟩, h2⟩
        calc MeasureTheory.volume (Set.Ioo (a + δ) (b + δ) \ Set.Ioo a b)
            ≤ MeasureTheory.volume (Set.Ico b (b + δ)) := MeasureTheory.measure_mono hsub
          _ = ENNReal.ofReal |δ| := by rw [Real.volume_Ico, add_sub_cancel_left, abs_of_nonneg hδ]
      · have hδneg : δ < 0 := lt_of_not_ge hδ
        have hsub : Set.Ioo (a + δ) (b + δ) \ Set.Ioo a b ⊆ Set.Ioc (a + δ) a := by
          rintro y ⟨⟨h1, h2⟩, hnot⟩
          exact ⟨h1, le_of_not_gt fun hgt ↦ hnot ⟨hgt, by linarith⟩⟩
        calc MeasureTheory.volume (Set.Ioo (a + δ) (b + δ) \ Set.Ioo a b)
            ≤ MeasureTheory.volume (Set.Ioc (a + δ) a) := MeasureTheory.measure_mono hsub
          _ = ENNReal.ofReal |δ| := by
              rw [Real.volume_Ioc, sub_add_cancel_left, abs_of_neg hδneg]
    have htail_lt : MeasureTheory.volume (Set.Ioo (a + δ) (b + δ) \ Set.Ioo a b) <
        ENNReal.ofReal ((b - a) / 100) :=
      lt_of_le_of_lt htail ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
        (lt_trans hδ_lt_inv hq_ba))
    calc MeasureTheory.volume (Set.Ioo a b \ (B' ∩ (· + δ) ⁻¹' B'))
        ≤ MeasureTheory.volume (Set.Ioo a b \ B') +
            MeasureTheory.volume (Set.Ioo a b \ (· + δ) ⁻¹' B') :=
          (MeasureTheory.measure_mono hdecomp).trans (MeasureTheory.measure_union_le _ _)
      _ ≤ MeasureTheory.volume (Set.Ioo a b \ B') +
            (MeasureTheory.volume (Set.Ioo a b \ B') +
              MeasureTheory.volume (Set.Ioo (a + δ) (b + δ) \ Set.Ioo a b)) := by
          rw [hshift_eq]
          exact add_le_add_right ((MeasureTheory.measure_mono hshift_sub).trans
            (MeasureTheory.measure_union_le _ _)) _
      _ < ENNReal.ofReal ((b - a) / 10) +
            (ENNReal.ofReal ((b - a) / 10) + ENNReal.ofReal ((b - a) / 100)) :=
          ENNReal.add_lt_add hdens (ENNReal.add_lt_add hdens htail_lt)
      _ = ENNReal.ofReal ((21 / 100 : ℝ) * (b - a)) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
  have hnonempty : (Set.Ioo a b ∩ G ∩ (B' ∩ (· + δ) ⁻¹' B')).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Ioo a b ∩ G ⊆ Set.Ioo a b \ (B' ∩ (· + δ) ⁻¹' B') := fun y hy ↦
      ⟨hy.1, fun hyB ↦ by
        have : y ∈ (∅ : Set ℝ) := hemp ▸ ⟨hy, hyB⟩
        exact this⟩
    have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    have h21_lt_32 : ENNReal.ofReal ((21 / 100 : ℝ) * (b - a)) <
        ENNReal.ofReal ((32 / 100 : ℝ) * (b - a)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact not_lt_of_ge hle (lt_trans hbad_ub (lt_trans h21_lt_32 hG_lb))
  obtain ⟨y, ⟨hyIoo, hyG⟩, hyB', hyδB'⟩ := hnonempty
  obtain ⟨x, hxB, rfl⟩ := hyB'
  obtain ⟨x', hx'B, hx'eq⟩ := hyδB'
  have hrot_eq : skewRotAdd ((qN : ℝ) * α) x = x' := by
    apply Subtype.ext
    rw [skewRotAdd_val, hx'eq]
    dsimp only
    have hsplit : x.1 + (qN : ℝ) * α = (x.1 + δ) + (p : ℝ) := by dsimp [δ]; ring
    rw [hsplit, Int.fract_add_intCast]
    have hδ1 : -a < δ := by linarith [(abs_lt.mp (lt_trans hδ_lt_inv hq_a)).1]
    have hδ2 : δ < 1 - b := (abs_lt.mp (lt_trans hδ_lt_inv hq_1b)).2
    exact Int.fract_eq_self.mpr ⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩
  simp only [G, Set.mem_iUnion, Finset.mem_range] at hyG
  obtain ⟨k, _, hyk⟩ := hyG
  refine ⟨qN, x, hxB, hrot_eq ▸ hx'B, ?_⟩
  let u : ℝ := x.1 - (k : ℝ) / (qN : ℝ)
  have hx_eq : x.1 = (k : ℝ) / (qN : ℝ) + u := by dsimp [u]; ring
  have hu0 : max 0 (-δ) < u := by dsimp [u]; linarith [hyk.1]
  have hu1 : u < 1 / (qN : ℝ) - max 0 δ := by
    dsimp [u]
    have hdiff : ((k : ℝ) + 1) / (qN : ℝ) - (k : ℝ) / (qN : ℝ) = 1 / (qN : ℝ) := by
      field_simp [hqR.ne']; ring
    linarith [hyk.2]
  exact skewCocycle_eq_one_or_neg_one hcop hx_eq hu0 hu1

private lemma skewWalkMeasure_eq_tsum_local {S : Set (SkewUnitIco × ℤ)} (hS : MeasurableSet S) :
    skewWalkMeasure S = ∑' n : ℤ, skewUnitIcoMeasure ((Prod.mk · n) ⁻¹' S) := by
  have hpart : S = ⋃ n : ℤ, ((Prod.mk · n) ⁻¹' S) ×ˢ ({n} : Set ℤ) := by
    ext ⟨x, n⟩; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦
      ((Prod.mk · n) ⁻¹' S) ×ˢ ({n} : Set ℤ)) :=
    fun m n hmn ↦ Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hmn (hp1.2.symm.trans hp2.2)
  have hm : ∀ n : ℤ, MeasurableSet (((Prod.mk · n) ⁻¹' S) ×ˢ ({n} : Set ℤ)) := fun n ↦
    (hS.preimage (measurable_id.prodMk measurable_const)).prod (MeasurableSet.singleton n)
  conv_lhs => rw [hpart, MeasureTheory.measure_iUnion hdisj hm]
  congr 1; ext n
  rw [skewWalkMeasure_def, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.count_singleton,
    mul_one]

/-- **Schmidt's Irrational Cylinder Skew-Product Ergodicity Theorem** (K. Schmidt, *A cylinder flow
arising from irregularity of distribution*, Compositio Math. **36** (1978), no. 3, 225–232,
Theorem 1): for every irrational rotation parameter `α ∈ ℝ \ ℚ`, the constant-parameter integer
skew walk `skewWalkMap (fun _ ↦ α)` on `[0, 1) × ℤ` is ergodic with respect to `skewWalkMeasure`. -/
theorem schmidt_irrational_skewWalk_ergodic
    {α : ℝ} (hα : Irrational α) :
    Ergodic (skewWalkMap fun _ : ℤ ↦ α) skewWalkMeasure := by
  refine ⟨measurePreserving_skewWalkMap _, ⟨fun s hs hinv ↦ ?_⟩⟩
  let Φ : SkewUnitIco × ℤ → SkewUnitIco × ℤ := fun p ↦ (skewRotAdd α p.1, p.2)
  let Φinv : SkewUnitIco × ℤ → SkewUnitIco × ℤ := fun p ↦ (skewRotAdd (-α) p.1, p.2)
  have hΦ_mp : MeasureTheory.MeasurePreserving Φ skewWalkMeasure skewWalkMeasure :=
    skewWalkMeasure_def ▸
      (measurePreserving_skewRotAdd α).prod (MeasureTheory.MeasurePreserving.id _)
  have hΦinv_mp : MeasureTheory.MeasurePreserving Φinv skewWalkMeasure skewWalkMeasure :=
    skewWalkMeasure_def ▸
      (measurePreserving_skewRotAdd (-α)).prod (MeasureTheory.MeasurePreserving.id _)
  have hconj_eq : ∀ p : SkewUnitIco × ℤ,
      Φinv (skewWalk0 α p) = skewWalkMap (fun _ ↦ α) (Φinv p) := fun ⟨x, n⟩ ↦ by
    refine Prod.ext ?_ ?_
    · dsimp only [Φinv, skewWalk0]
      rw [skewWalkMap_fst, skewRotAdd_add, skewRotAdd_add, add_neg_cancel, neg_add_cancel]
    · dsimp only [Φinv, skewWalk0]
      rw [skewWalkMap_snd, skewRotAdd_add, neg_add_cancel, skewRotAdd_zero]
  have h0_eq_comp : skewWalk0 α = Φ ∘ (skewWalkMap fun _ ↦ α) ∘ Φinv := by
    funext ⟨x, n⟩; simpa [Φ, Φinv, skewRotAdd_add] using congrArg Φ (hconj_eq (x, n))
  have hmp0 : MeasureTheory.MeasurePreserving (skewWalk0 α) skewWalkMeasure skewWalkMeasure :=
    h0_eq_comp ▸ hΦ_mp.comp ((measurePreserving_skewWalkMap _).comp hΦinv_mp)
  have hstep_meas : Measurable (fun x : SkewUnitIco ↦ halfIntervalStep x.1) := by
    have h : Measurable fun x : SkewUnitIco ↦ (skewWalk0 α (x, 0)).2 :=
      measurable_snd.comp (hmp0.measurable.comp (measurable_id.prodMk measurable_const))
    simpa [skewWalk0] using h
  let skewWalk0Inv : SkewUnitIco × ℤ → SkewUnitIco × ℤ :=
    fun p ↦ (skewRotAdd (-α) p.1, p.2 - halfIntervalStep (skewRotAdd (-α) p.1).1)
  have hinv_meas : Measurable skewWalk0Inv :=
    ((measurePreserving_skewRotAdd (-α)).measurable.comp measurable_fst).prodMk
      (measurable_snd.sub
        (hstep_meas.comp ((measurePreserving_skewRotAdd (-α)).measurable.comp measurable_fst)))
  have hleft_inv : Function.LeftInverse skewWalk0Inv (skewWalk0 α) := fun ⟨x, n⟩ ↦ by
    dsimp [skewWalk0, skewWalk0Inv]
    rw [skewRotAdd_add, add_neg_cancel, skewRotAdd_zero, add_sub_cancel_right]
  have hright_inv : Function.RightInverse skewWalk0Inv (skewWalk0 α) := fun ⟨x, n⟩ ↦ by
    dsimp [skewWalk0, skewWalk0Inv]
    rw [skewRotAdd_add, neg_add_cancel, skewRotAdd_zero, sub_add_cancel]
  let e0 : (SkewUnitIco × ℤ) ≃ᵐ (SkewUnitIco × ℤ) :=
    ⟨⟨skewWalk0 α, skewWalk0Inv, hleft_inv, hright_inv⟩, hmp0.measurable, hinv_meas⟩
  have hmp0inv : MeasureTheory.MeasurePreserving skewWalk0Inv skewWalkMeasure skewWalkMeasure :=
    hmp0.symm e0
  obtain ⟨s₀, -, hs₀m, hs₀ae⟩ := hs.exists_measurable_subset_ae_eq
  let A₀ : Set (SkewUnitIco × ℤ) := Φinv ⁻¹' s₀
  have hA₀m : MeasurableSet A₀ := hΦinv_mp.measurable hs₀m
  have hA₀ae : A₀ =ᵐ[skewWalkMeasure] Φinv ⁻¹' s :=
    hΦinv_mp.quasiMeasurePreserving.preimage_ae_eq hs₀ae
  have hA₀inv : skewWalk0 α ⁻¹' A₀ =ᵐ[skewWalkMeasure] A₀ := by
    have h1 := hmp0.quasiMeasurePreserving.preimage_ae_eq hA₀ae
    have h2 : skewWalk0 α ⁻¹' (Φinv ⁻¹' s) = Φinv ⁻¹' ((skewWalkMap fun _ ↦ α) ⁻¹' s) := by
      ext p; simp only [Set.mem_preimage, hconj_eq]
    have h3 := hΦinv_mp.quasiMeasurePreserving.preimage_ae_eq hinv
    exact h1.trans (h2 ▸ h3.trans hA₀ae.symm)
  have hA₀inv_neg : skewWalk0Inv ⁻¹' A₀ =ᵐ[skewWalkMeasure] A₀ := by
    have h1 : skewWalk0Inv ⁻¹' (skewWalk0 α ⁻¹' A₀) = A₀ := by
      ext p; simp only [Set.mem_preimage, hright_inv p]
    have h2 := hmp0inv.quasiMeasurePreserving.preimage_ae_eq hA₀inv.symm
    rwa [h1] at h2
  let iterZ : ℤ → (SkewUnitIco × ℤ) → (SkewUnitIco × ℤ) := fun k ↦
    match k with
    | Int.ofNat n => (skewWalk0 α)^[n]
    | Int.negSucc n => skewWalk0Inv^[n + 1]
  have hiter_meas : ∀ k : ℤ, Measurable (iterZ k) := fun k ↦ by
    cases k with
    | ofNat n => exact hmp0.measurable.iterate n
    | negSucc n => exact hmp0inv.measurable.iterate (n + 1)
  have hiter_succ : ∀ (k : ℤ) (p : SkewUnitIco × ℤ),
      iterZ k (skewWalk0 α p) = iterZ (k + 1) p := fun k p ↦ by
    cases k with
    | ofNat n =>
      change (skewWalk0 α)^[n] (skewWalk0 α p) = (skewWalk0 α)^[n + 1] p
      rw [Function.iterate_succ_apply]
    | negSucc n =>
      cases n with
      | zero => exact hleft_inv p
      | succ n =>
        change skewWalk0Inv^[n + 2] (skewWalk0 α p) = skewWalk0Inv^[n + 1] p
        rw [Function.iterate_succ_apply, hleft_inv p]
  have hiter_ae : ∀ k : ℤ, iterZ k ⁻¹' A₀ =ᵐ[skewWalkMeasure] A₀ := fun k ↦ by
    cases k with
    | ofNat n =>
      induction n with
      | zero => exact MeasureTheory.ae_eq_set.mpr ⟨by simp [iterZ], by simp [iterZ]⟩
      | succ n ih =>
        change (skewWalk0 α)^[n + 1] ⁻¹' A₀ =ᵐ[skewWalkMeasure] A₀
        rw [Function.iterate_succ, Set.preimage_comp]
        exact (hmp0.quasiMeasurePreserving.preimage_ae_eq ih).trans hA₀inv
    | negSucc n =>
      change skewWalk0Inv^[n + 1] ⁻¹' A₀ =ᵐ[skewWalkMeasure] A₀
      induction n with
      | zero => exact hA₀inv_neg
      | succ n ih =>
        rw [Function.iterate_succ, Set.preimage_comp]
        exact (hmp0inv.quasiMeasurePreserving.preimage_ae_eq ih).trans hA₀inv_neg
  let A : Set (SkewUnitIco × ℤ) := ⋂ k : ℤ, iterZ k ⁻¹' A₀
  have hAm : MeasurableSet A := MeasurableSet.iInter fun k ↦ hiter_meas k hA₀m
  have hAinv : skewWalk0 α ⁻¹' A = A := by
    ext p; simp only [A, Set.mem_preimage, Set.mem_iInter, hiter_succ]
    exact ⟨fun h k ↦ by simpa [sub_add_cancel] using h (k - 1), fun h k ↦ h (k + 1)⟩
  have hAae : A =ᵐ[skewWalkMeasure] Φinv ⁻¹' s := by
    refine (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩).trans hA₀ae
    · have hemp : A \ A₀ = ∅ := Set.sdiff_eq_empty.mpr fun p hp ↦ by
        simpa [iterZ] using Set.mem_iInter.mp hp 0
      rw [hemp, MeasureTheory.measure_empty]
    · have hsub : A₀ \ A ⊆ ⋃ k : ℤ, A₀ \ iterZ k ⁻¹' A₀ := by
        rintro p ⟨hp0, hpA⟩
        simp only [A, Set.mem_iInter, not_forall] at hpA
        obtain ⟨k, hk⟩ := hpA; exact Set.mem_iUnion.mpr ⟨k, hp0, hk⟩
      exact MeasureTheory.measure_mono_null hsub
        (MeasureTheory.measure_iUnion_null fun k ↦ (MeasureTheory.ae_eq_set.mp (hiter_ae k)).2)
  have hAiter : ∀ k : ℕ, (skewWalk0 α)^[k] ⁻¹' A = A := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hAinv]
  let fiber : ℤ → Set SkewUnitIco := fun n ↦ (Prod.mk · n) ⁻¹' A
  have hfm : ∀ n, MeasurableSet (fiber n) := fun n ↦
    hAm.preimage (measurable_id.prodMk measurable_const)
  have hdiff_zero : ∀ n : ℤ, skewUnitIcoMeasure (fiber n \ fiber (n + 1)) = 0 ∧
      skewUnitIcoMeasure (fiber (n + 1) \ fiber n) = 0 := fun n ↦ by
    refine ⟨?_, ?_⟩
    · by_contra hne
      obtain ⟨q, x, hxB, hRxB, hcoc⟩ := exists_essential_step_one_or_neg_one hα
        ((hfm n).diff (hfm (n + 1))) (pos_iff_ne_zero.mpr hne)
      rcases hcoc with h1 | hm1
      · have hmem : (skewWalk0 α)^[q] (x, n) ∈ A := (Set.ext_iff.mp (hAiter q) (x, n)).mpr hxB.1
        rw [skewWalk0_iterate, h1] at hmem; exact hRxB.2 hmem
      · have hmem : (skewWalk0 α)^[q] (x, n + 1) ∈ A ↔ (x, n + 1) ∈ A :=
          Set.ext_iff.mp (hAiter q) (x, n + 1)
        rw [skewWalk0_iterate, hm1, add_neg_cancel_right] at hmem; exact hxB.2 (hmem.mp hRxB.1)
    · by_contra hne
      obtain ⟨q, x, hxB, hRxB, hcoc⟩ := exists_essential_step_one_or_neg_one hα
        ((hfm (n + 1)).diff (hfm n)) (pos_iff_ne_zero.mpr hne)
      rcases hcoc with h1 | hm1
      · have hmem : (skewWalk0 α)^[q] (x, n) ∈ A ↔ (x, n) ∈ A :=
          Set.ext_iff.mp (hAiter q) (x, n)
        rw [skewWalk0_iterate, h1] at hmem; exact hxB.2 (hmem.mp hRxB.1)
      · have hmem : (skewWalk0 α)^[q] (x, n + 1) ∈ A :=
          (Set.ext_iff.mp (hAiter q) (x, n + 1)).mpr hxB.1
        rw [skewWalk0_iterate, hm1, add_neg_cancel_right] at hmem; exact hRxB.2 hmem
  have hae_step : ∀ n : ℤ, fiber n =ᵐ[skewUnitIcoMeasure] fiber (n + 1) := fun n ↦
    MeasureTheory.ae_eq_set.mpr (hdiff_zero n)
  have hae_zero : ∀ n : ℤ, fiber n =ᵐ[skewUnitIcoMeasure] fiber 0 := fun n ↦ by
    induction n using Int.induction_on with
    | zero => exact MeasureTheory.ae_eq_set.mpr ⟨by simp, by simp⟩
    | succ k ih => exact (hae_step (k : ℤ)).symm.trans ih
    | pred k ih =>
      have h := hae_step (-k - 1); rw [show (-k - 1 : ℤ) + 1 = -k by omega] at h; exact h.trans ih
  have hrot_inv : skewRotAdd α ⁻¹' fiber 0 =ᵐ[skewUnitIcoMeasure] fiber 0 := by
    have hpre1 : skewRotAdd α ⁻¹' fiber 1 =ᵐ[skewUnitIcoMeasure] skewRotAdd α ⁻¹' fiber 0 :=
      (measurePreserving_skewRotAdd α).quasiMeasurePreserving.preimage_ae_eq (hae_zero 1)
    have hpre2 : skewRotAdd α ⁻¹' fiber (-1) =ᵐ[skewUnitIcoMeasure] skewRotAdd α ⁻¹' fiber 0 :=
      (measurePreserving_skewRotAdd α).quasiMeasurePreserving.preimage_ae_eq (hae_zero (-1))
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : skewRotAdd α ⁻¹' fiber 0 \ fiber 0 ⊆
          (skewRotAdd α ⁻¹' fiber 0 \ skewRotAdd α ⁻¹' fiber 1) ∪
          (skewRotAdd α ⁻¹' fiber 0 \ skewRotAdd α ⁻¹' fiber (-1)) := by
        rintro x ⟨hx0, hxn0⟩
        have hstep := Set.ext_iff.mp hAinv (x, 0)
        simp only [Set.mem_preimage, skewWalk0, zero_add] at hstep
        by_cases hx : x.1 < 1 / 2
        · rw [halfIntervalStep_of_lt hx] at hstep; exact Or.inl ⟨hx0, fun h1 ↦ hxn0 (hstep.mp h1)⟩
        · rw [halfIntervalStep_of_ge (le_of_not_gt hx)] at hstep
          exact Or.inr ⟨hx0, fun hm1 ↦ hxn0 (hstep.mp hm1)⟩
      exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null
        (MeasureTheory.ae_eq_set.mp hpre1).2 (MeasureTheory.ae_eq_set.mp hpre2).2)
    · have hsub : fiber 0 \ skewRotAdd α ⁻¹' fiber 0 ⊆
          (skewRotAdd α ⁻¹' fiber 1 \ skewRotAdd α ⁻¹' fiber 0) ∪
          (skewRotAdd α ⁻¹' fiber (-1) \ skewRotAdd α ⁻¹' fiber 0) := by
        rintro x ⟨hx0, hxn0⟩
        have hstep := Set.ext_iff.mp hAinv (x, 0)
        simp only [Set.mem_preimage, skewWalk0, zero_add] at hstep
        by_cases hx : x.1 < 1 / 2
        · rw [halfIntervalStep_of_lt hx] at hstep; exact Or.inl ⟨hstep.mpr hx0, hxn0⟩
        · rw [halfIntervalStep_of_ge (le_of_not_gt hx)] at hstep; exact Or.inr ⟨hstep.mpr hx0, hxn0⟩
      exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null
        (MeasureTheory.ae_eq_set.mp hpre1).1 (MeasureTheory.ae_eq_set.mp hpre2).1)
  have h0_dich : skewUnitIcoMeasure (fiber 0) = 0 ∨ skewUnitIcoMeasure (fiber 0)ᶜ = 0 :=
    (ergodic_skewRotAdd hα).toPreErgodic.measure_self_or_compl_eq_zero
      (hfm 0).nullMeasurableSet hrot_inv
  have hms : skewWalkMeasure A = skewWalkMeasure s :=
    (MeasureTheory.measure_congr hAae).trans (hΦinv_mp.measure_preimage hs)
  have hmsc : skewWalkMeasure Aᶜ = skewWalkMeasure sᶜ :=
    (MeasureTheory.measure_congr hAae.compl).trans (hΦinv_mp.measure_preimage hs.compl)
  refine Filter.eventuallyEmptyOrUniv_iff.mpr ?_
  rcases h0_dich with h0 | h0c
  · right
    have hs0 : skewWalkMeasure s = 0 := by
      rw [← hms, skewWalkMeasure_eq_tsum_local hAm]
      have hall0 : ∀ n : ℤ, skewUnitIcoMeasure (fiber n) = 0 := fun n ↦
        (MeasureTheory.measure_congr (hae_zero n)).trans h0
      simp only [fiber] at hall0; simp only [hall0, tsum_zero]
    rw [MeasureTheory.ae_iff]; simpa using hs0
  · left
    have hsc0 : skewWalkMeasure sᶜ = 0 := by
      rw [← hmsc, skewWalkMeasure_eq_tsum_local hAm.compl]
      have hall0 : ∀ n : ℤ, skewUnitIcoMeasure ((Prod.mk · n) ⁻¹' Aᶜ) = 0 := fun n ↦
        (MeasureTheory.measure_congr (hae_zero n).compl).trans h0c
      simp only [hall0, tsum_zero]
    rw [MeasureTheory.ae_iff]; exact hsc0

/-! ### 3. Infinite Staircase and `λ`-Staircase Pillars -/

/-- **Hooper's Unified `λ`-Staircase Affine Group Theorem** (W. P. Hooper, *The invariant measures
of some infinite interval exchange maps*, *Geom. Topol.* **19** (2015), 1895–2038, Theorems
1.2–1.4 and Section 2, DOI `10.2140/gt.2015.19.1895`; unifying the `λ = 2` case of W. P. Hooper,
P. Hubert, and B. Weiss, *Dynamics on the infinite staircase*, *Discrete Contin. Dyn. Syst.* **33**
(2013), no. 9, 4341–4355, Theorems 1 and 2, DOI `10.3934/dcds.2013.33.4341`): for every `λ ≥ 2`,
there exists an `AnalyticTranslationSurface` `S` realizing Hooper's `λ`-staircase
(`IsLambdaStaircaseSurface lam S`, `Z(S.form) = ∅`, underlying Loch Ness monster surface) whose
orientation-preserving affine derivative set `oneFormPosAffineDerivSet S.form` in `GL⁺(2, ℝ)` is
the group `hooperStaircaseAffineGroup lam hlam = ⟨[[1, λ], [0, 1]], -I_2, r_+(λ) J⟩`. -/
theorem hooper_lambda_staircase_affine_group
    {lam : ℝ} (hlam : 2 ≤ lam) :
    ∃ S : AnalyticTranslationSurface,
      IsLambdaStaircaseSurface lam S ∧
        oneFormZeroSet S.form = ∅ ∧
        TopologicalSpace.IsLochNessMonster S.Carrier ∧
        oneFormPosAffineDerivSet S.form =
          (hooperStaircaseAffineGroup lam hlam : Set (GL (Fin 2) ℝ)) :=
  ⟨lambdaStaircaseSurfaceULift lam hlam,
    isLambdaStaircaseSurface_lambdaStaircaseSurfaceULift hlam,
    oneFormZeroSet_lambdaStaircaseSurfaceULift hlam,
    isLochNessMonster_lambdaStaircaseSurfaceULift hlam,
    (oneFormPosAffineDerivSet_lambdaStaircaseSurfaceULift hlam).trans
      (oneFormPosAffineDerivSet_lambdaStaircaseSurface hlam)⟩

/-- **Hooper–Hubert–Weiss Infinite Staircase Veech Group Theorem** (W. P. Hooper, P. Hubert, and
B. Weiss, *Dynamics on the infinite staircase*, Discrete Contin. Dyn. Syst. **33** (2013), no. 9,
4341–4355, Theorems 1 and 2): there exists an `AnalyticTranslationSurface` `S` realizing
`InfiniteStaircaseRegular` (`IsInfiniteStaircaseSurface S`, `Z(S.form) = ∅`, underlying Loch Ness
monster surface) whose Veech group `oneFormVeechSet S.form` is the image of
`staircaseThetaSubgroup` in `SL(2, ℝ)`. -/
theorem hooper_hubert_weiss_staircase_veech :
    ∃ S : AnalyticTranslationSurface,
      IsInfiniteStaircaseSurface S ∧
        oneFormZeroSet S.form = ∅ ∧
        TopologicalSpace.IsLochNessMonster S.Carrier ∧
        oneFormVeechSet S.form =
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ''
            (staircaseThetaSubgroup : Set SL(2, ℤ)) := by
  obtain ⟨S, hlamS, hzero, hlnm, haff⟩ := hooper_lambda_staircase_affine_group (lam := 2) le_rfl
  refine ⟨S, (isLambdaStaircaseSurface_two_iff S).mp hlamS, hzero, hlnm, ?_⟩
  ext A
  rw [mem_oneFormVeechSet_iff_mapGL_mem_oneFormPosAffineDerivSet, haff]
  change Matrix.SpecialLinearGroup.mapGL ℝ A ∈ hooperStaircaseAffineGroup 2 le_rfl ↔ _
  rw [hooperStaircaseAffineGroup_two_eq]
  constructor
  · rintro ⟨B, hB, hAB⟩
    refine ⟨B, hB, ?_⟩
    exact Subtype.ext (congrArg Units.val hAB)
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, hB, rfl⟩

/-- Scale sharpness of flat-chart normalization: no nonempty flat chart `φ` for `ωf` remains flat
for the doubled `1`-form `2 • ωf`. -/
theorem not_isFlatChart_two_smul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : OneForm X) (φ : OpenPartialHomeomorph X ℂ) (hne : φ.target.Nonempty)
    (hφ : isFlatChart ωf φ) : ¬ isFlatChart ((2 : ℂ) • ωf) φ := by
  obtain ⟨z, hz⟩ := hne; intro h2; have h1 := ((isFlatChart_iff _ _).mp hφ).2 z hz
  have h2z := ((isFlatChart_iff _ _).mp h2).2 z hz
  rw [OneForm.coeff_const_smul, Pi.smul_apply, smul_eq_mul, h1] at h2z; norm_num at h2z

/-- Non-realizability of the unit-height infinite staircase by the Euclidean plane `(ℂ, dz)`:
the cylinder identification `(0, 0, 1/2) ~ (0, 2, 1/2)` forces a closed horizontal segment,
incompatible with a flat chart on `complexPlaneTranslationSurface`. -/
theorem not_isInfiniteStaircaseSurface_complexPlane :
    ¬ IsInfiniteStaircaseSurface complexPlaneTranslationSurface := by
  rw [isInfiniteStaircaseSurface_iff]
  rintro ⟨e, hstep⟩
  obtain ⟨φ, hφ, h0⟩ := hstep 0
  have hy0 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hnot_inf : ∀ x : Set.Icc (0 : ℝ) 2,
      infiniteStaircaseMk (0, x, ⟨1 / 2, Set.Ioo_subset_Icc_self hy0⟩) ∉
        infiniteStaircaseInfiniteVertices := by
    intro x hmem
    have hinv : ∀ {p q : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1},
        Relation.EqvGen generalizedStaircaseRel p q → (p.2.2.1 = 1 / 2 ↔ q.2.2.1 = 1 / 2) := by
      intro p q hpq
      induction hpq with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ha hb => exact ha.trans hb
      | rel _ _ hr =>
        rcases generalizedStaircaseRel_iff.mp hr with
          ⟨-, -, -, hpy⟩ | ⟨hpy, hqy, -⟩ | ⟨hpy, hqy, -⟩
        · rw [hpy]
        all_goals simp only [hpy, hqy]; norm_num
    rw [infiniteStaircaseInfiniteVertices_eq_four_orbits.1] at hmem
    rcases hmem with heq | heq | heq | heq <;>
      have h := (hinv (infiniteStaircaseMk_eq_iff.mp heq)).mp rfl <;> norm_num at h
  let f : Set.Icc (0 : ℝ) 2 → InfiniteStaircaseRegular := fun x ↦
    ⟨infiniteStaircaseMk (0, x, ⟨1 / 2, Set.Ioo_subset_Icc_self hy0⟩), ⟨trivial, hnot_inf x⟩⟩
  have hf_cont : Continuous f := (continuous_quotient_mk'.comp (by fun_prop)).subtype_mk _
  let p0 : ℂ := e (infiniteStaircaseInteriorPt 0 (x := 1 / 2) (by norm_num) hy0)
  have he_eq : ∀ x : Set.Icc (0 : ℝ) 2, x.1 ∈ Set.Ioo (0 : ℝ) 2 →
      e (f x) = p0 + ((x.1 - 1 / 2 : ℝ) : ℂ) := by
    rintro ⟨x, hxIcc⟩ hx
    have hfx : f ⟨x, hxIcc⟩ = infiniteStaircaseInteriorPt 0 hx hy0 :=
      Subtype.ext (infiniteStaircaseInteriorPt_val 0 hx hy0).symm
    obtain ⟨hp0_m, hp0_v⟩ := h0 (1 / 2) (1 / 2) (by norm_num) hy0
    have hseg : segment ℝ (φ p0)
        (φ p0 + ((x - 1 / 2 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) ⊆ φ.target := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hu : a * (1 / 2 : ℝ) + b * x ∈ Set.Ioo (0 : ℝ) 2 := by
        rcases eq_or_lt_of_le hb with rfl | _ <;>
          [exact ⟨by linarith, by linarith⟩; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩]
      obtain ⟨hmem, hval⟩ := h0 (a * (1 / 2) + b * x) (1 / 2) hu hy0
      convert φ.map_source hmem
      rw [hval, hp0_v]
      apply Complex.ext <;> simp [Complex.real_smul] <;> nlinarith
    have hfl := ((IsDirectionalTranslationFlow_def _ _ _).mp
      (isDirectionalTranslationFlow_complexPlane 0)).2.2.2 φ hφ p0 hp0_m (x - 1 / 2) hseg
    have hvals : φ (p0 + ((x - 1 / 2 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) =
        φ (e (infiniteStaircaseInteriorPt 0 hx hy0)) := by
      rw [hfl.2, hp0_v, (h0 x (1 / 2) hx hy0).2]; simp; ring
    rw [hfx]
    simpa using (φ.injOn hfl.1 (h0 x (1 / 2) hx hy0).1 hvals).symm
  have hdense : Dense (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 2) :=
    Topology.IsInducing.subtypeVal.dense_iff.mpr fun x ↦ by
      rw [Set.image_preimage_eq_iff.mpr (by simpa using Set.Ioo_subset_Icc_self),
        closure_Ioo (by norm_num)]
      exact x.2
  have hall := (e.continuous.comp hf_cont).ext_on hdense (by fun_prop) he_eq
  have hcon := (congrFun hall ⟨0, by norm_num, by norm_num⟩).symm.trans ((congrArg e (Subtype.ext
    (infiniteStaircaseMk_eq_of_rel (generalizedStaircaseRel_iff.mpr (Or.inl ⟨rfl, rfl, rfl,
      rfl⟩))) :
    f ⟨0, by norm_num, by norm_num⟩ = f ⟨2, by norm_num, by norm_num⟩)).trans (congrFun hall
    ⟨2, by norm_num, by norm_num⟩))
  norm_num at hcon

/-- **Hooper's `λ`-Staircase Affine Group and Homothety** (Hooper, Geom. Topol. **19** (2015),
1895–2038, Thms. 1.2–1.4; Rosen, Duke Math. J. **21** (1954), 549–563): for `λ > 2`, the
`λ`-staircase `S_λ` (`h_n = r_+(λ)^n`) contains `rosenGroup lam` in its Veech set and admits an
affine homothety of derivative `r_+(λ)² · I_2`. -/
theorem hooper_lambda_staircase_veech_and_dynamics
    {lam : ℝ} (hlam : 2 < lam) :
    ∃ (S : AnalyticTranslationSurface) (fDil : S.Carrier ≃ₜ S.Carrier),
      (rosenGroup lam : Set SL(2, ℝ)) ⊆ oneFormVeechSet S.form ∧
        IsAffineOneFormHomeomorph S.form fDil
          (scalarGL2 (lambdaStaircaseRoot lam ^ 2)
            (pow_ne_zero 2
              ((zero_lt_one.trans (lambdaStaircaseRoot_recurrence hlam 0).1).ne'))) ∧
        TopologicalSpace.IsLochNessMonster S.Carrier := by
  obtain ⟨S, -, -, hlnm, haff⟩ := hooper_lambda_staircase_affine_group hlam.le
  have hsc_mem : scalarGL2 (lambdaStaircaseRoot lam ^ 2)
      (pow_ne_zero 2 ((zero_lt_one.trans (lambdaStaircaseRoot_recurrence hlam 0).1).ne')) ∈
      oneFormPosAffineDerivSet S.form := by
    rw [haff]
    exact scalarGL2_sq_mem_hooperStaircaseAffineGroup hlam.le _
  obtain ⟨-, fDil, hfDil⟩ := (mem_oneFormPosAffineDerivSet_iff _ _).mp hsc_mem
  refine ⟨S, fDil, fun A hA ↦ ?_, hfDil, hlnm⟩
  rw [mem_oneFormVeechSet_iff_mapGL_mem_oneFormPosAffineDerivSet, haff]
  exact mapGL_mem_hooperStaircaseAffineGroup_of_mem_rosenGroup hlam.le hA

end PaperLib.Dynamics
