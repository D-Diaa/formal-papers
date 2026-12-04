module

public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Analysis.Quaternion.Basic
public import TauCeti.Analysis.Quaternion.UnitaryMatrix
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Geodesic Fubini–Study Metrics on Real, Complex, and Quaternionic Projective Spaces

This module defines the geodesic Fubini–Study distances `realDist` on
`TauCeti.RealProjectiveSpace n` (`ℝℙ^n`) and `quaternionicDist` on
`TauCeti.QuaternionicProjectiveSpace n` (`ℍℙ^n`), reuses the canonical
`TauCeti.ComplexProjectiveSpace.fubiniStudyDist` on `TauCeti.ComplexProjectiveSpace n` (`ℂℙ^n`),
proves their metric axioms (nonnegativity, diameter bound `≤ π / 2`, symmetry, definiteness,
triangle inequality, and joint continuity), and packages compatible `MetricSpace` structures
`realProjectiveMetricSpace`, `complexProjectiveMetricSpace`, and
`quaternionicProjectiveMetricSpace` via `MetricSpace.replaceTopology` so that their underlying
topologies match `TauCeti`'s quotient topologies definitionally.

No global orphan instances are declared on upstream `TauCeti` types. All results are proved under
standard Lean axioms.

## Main declarations

* `ProjectiveSpaceMetric.realOverlap`, `ProjectiveSpaceMetric.realDist`,
  `ProjectiveSpaceMetric.realDist_triangle`, `ProjectiveSpaceMetric.realDist_sin_bounds`,
  `ProjectiveSpaceMetric.realProjectiveMetricSpace`: real projective overlap, Fubini–Study metric
  on `ℝℙ^n`, Jordan bounds, and topology-compatible `MetricSpace` structure.
* `ProjectiveSpaceMetric.complexProjectiveMetricSpace`,
  `ProjectiveSpaceMetric.complexProjectiveMetricSpace_toTopologicalSpace`,
  `ProjectiveSpaceMetric.complexProjectiveMetricSpace_dist`: topology-compatible `MetricSpace`
  structure on `ℂℙ^n` wrapping `TauCeti.ComplexProjectiveSpace.fubiniStudyDist`.
* `ProjectiveSpaceMetric.quaternionicOverlap`, `ProjectiveSpaceMetric.quaternionicDist`,
  `ProjectiveSpaceMetric.quaternionicDist_triangle`,
  `ProjectiveSpaceMetric.quaternionicDist_sin_bounds`,
  `ProjectiveSpaceMetric.quaternionicProjectiveMetricSpace`: quaternionic projective overlap,
  Fubini–Study metric on `ℍℙ^n`, Jordan bounds, and topology-compatible `MetricSpace` structure.
-/

public section

open Metric Set Topology Quaternion
open scoped Quaternion RealInnerProductSpace RightActions

namespace ProjectiveSpaceMetric

noncomputable section

/-! ### 1. Shared Metric and Trigonometric Helpers -/

section SharedMetricHelpers

private lemma isOpen_iff_of_continuous_dist {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (d : X → X → ℝ) (hd_self : ∀ x, d x x = 0) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_eq_zero : ∀ x y, d x y = 0 → x = y)
    (hd_cont : Continuous fun p : X × X ↦ d p.1 p.2) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
  have hx_cont : ∀ x : X, Continuous (d x) := fun x ↦
    hd_cont.comp (f := fun y ↦ (x, y)) (continuous_const.prodMk continuous_id)
  constructor
  · intro hs x hx
    by_cases hcompl : sᶜ.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hs.isClosed_compl.isCompact.exists_isMinOn hcompl
        (hx_cont x).continuousOn
      have hpos : 0 < d x y₀ :=
        lt_of_le_of_ne (hd_nonneg x y₀) fun h0 ↦ (hd_eq_zero x y₀ h0.symm ▸ hy₀) hx
      exact ⟨d x y₀, hpos, fun y hy ↦ by by_contra hys; exact not_le_of_gt hy (hmin hys)⟩
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hcompl
      exact ⟨1, zero_lt_one, fun y _ ↦ hcompl ▸ Set.mem_univ y⟩
  · intro H
    have heq : s = ⋃ x ∈ s, ⋃ (ε : ℝ) (_ : 0 < ε) (_ : ∀ y, d x y < ε → y ∈ s),
        {y | d x y < ε} := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hys ↦ let ⟨ε, hε, hb⟩ := H y hys
        ⟨y, hys, ε, hε, hb, by rwa [hd_self]⟩,
        fun ⟨_, _, _, _, hb, hyx⟩ ↦ hb y hyx⟩
    rw [heq]
    exact isOpen_biUnion fun x _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_lt (hx_cont x) continuous_const

private lemma arccos_triangle_of_overlap {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hle : α * β - Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - β ^ 2) ≤ γ) :
    Real.arccos γ ≤ Real.arccos α + Real.arccos β := by
  have hcos : Real.cos (Real.arccos α + Real.arccos β) ≤ γ := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) hα1, Real.cos_arccos (by linarith) hβ1,
      Real.sin_arccos, Real.sin_arccos]
    exact hle
  have h0 : 0 ≤ Real.arccos α + Real.arccos β :=
    add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
  have hpi : Real.arccos α + Real.arccos β ≤ Real.pi := by
    linarith [Real.arccos_le_pi_div_two.mpr hα0, Real.arccos_le_pi_div_two.mpr hβ0]
  exact (Real.arccos_le_arccos hcos).trans_eq (Real.arccos_cos h0 hpi)

private lemma rclike_orthProj_norm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (x v : sphere (0 : EuclideanSpace 𝕜 (Fin (n + 1))) 1) :
    ‖(x : EuclideanSpace 𝕜 (Fin (n + 1))) -
        inner 𝕜 (v : EuclideanSpace 𝕜 (Fin (n + 1))) (x : EuclideanSpace 𝕜 (Fin (n + 1))) •
          (v : EuclideanSpace 𝕜 (Fin (n + 1)))‖ =
      Real.sqrt (1 - ‖inner 𝕜 (x : EuclideanSpace 𝕜 (Fin (n + 1)))
        (v : EuclideanSpace 𝕜 (Fin (n + 1)))‖ ^ 2) := by
  let x' : EuclideanSpace 𝕜 (Fin (n + 1)) := x
  let v' : EuclideanSpace 𝕜 (Fin (n + 1)) := v
  let c : 𝕜 := inner 𝕜 v' x'
  have hre : RCLike.re (inner 𝕜 x' (c • v')) = ‖c‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm x' v']
    change RCLike.re (c * starRingEnd 𝕜 c) = ‖c‖ ^ 2
    rw [mul_comm, RCLike.conj_mul]; norm_cast
  have hsq : ‖x' - c • v'‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), hre, norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere v]
    ring
  have hnc : ‖c‖ = ‖inner 𝕜 x' v'‖ := norm_inner_symm v' x'
  change ‖x' - c • v'‖ = Real.sqrt (1 - ‖inner 𝕜 x' v'‖ ^ 2)
  rw [← hnc, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma rclike_arccos_inner_triangle {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u v w : sphere (0 : EuclideanSpace 𝕜 (Fin (n + 1))) 1) :
    Real.arccos ‖inner 𝕜 (u : EuclideanSpace 𝕜 (Fin (n + 1)))
        (w : EuclideanSpace 𝕜 (Fin (n + 1)))‖ ≤
      Real.arccos ‖inner 𝕜 (u : EuclideanSpace 𝕜 (Fin (n + 1)))
          (v : EuclideanSpace 𝕜 (Fin (n + 1)))‖ +
        Real.arccos ‖inner 𝕜 (v : EuclideanSpace 𝕜 (Fin (n + 1)))
          (w : EuclideanSpace 𝕜 (Fin (n + 1)))‖ := by
  let u' : EuclideanSpace 𝕜 (Fin (n + 1)) := u
  let v' : EuclideanSpace 𝕜 (Fin (n + 1)) := v
  let w' : EuclideanSpace 𝕜 (Fin (n + 1)) := w
  let u_perp : EuclideanSpace 𝕜 (Fin (n + 1)) := u' - inner 𝕜 v' u' • v'
  let w_perp : EuclideanSpace 𝕜 (Fin (n + 1)) := w' - inner 𝕜 v' w' • v'
  have hvv : inner 𝕜 v' v' = 1 := by
    simp [v', inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere v]
  have hvw_perp : inner 𝕜 v' w_perp = 0 := by
    rw [inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
  have hdecomp : inner 𝕜 u' v' * inner 𝕜 v' w' = inner 𝕜 u' w' - inner 𝕜 u_perp w_perp := by
    have hperp : inner 𝕜 u_perp w_perp = inner 𝕜 u' w' - inner 𝕜 u' v' * inner 𝕜 v' w' := by
      rw [inner_sub_left, inner_smul_left, hvw_perp, mul_zero, sub_zero, inner_sub_right,
        inner_smul_right]
      ring
    rw [hperp]; ring
  have htri : ‖inner 𝕜 u' v'‖ * ‖inner 𝕜 v' w'‖ ≤ ‖inner 𝕜 u' w'‖ + ‖inner 𝕜 u_perp w_perp‖ := by
    rw [← norm_mul, hdecomp]; exact norm_sub_le _ _
  have hcs : ‖inner 𝕜 u_perp w_perp‖ ≤
      Real.sqrt (1 - ‖inner 𝕜 u' v'‖ ^ 2) * Real.sqrt (1 - ‖inner 𝕜 v' w'‖ ^ 2) := by
    refine (norm_inner_le_norm u_perp w_perp).trans_eq ?_
    rw [rclike_orthProj_norm u v, rclike_orthProj_norm w v, norm_inner_symm v' w']
  refine arccos_triangle_of_overlap (norm_nonneg _) ?_ (norm_nonneg _) ?_ (by linarith)
  · exact (norm_inner_le_norm u' v').trans_eq (by
      rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one])
  · exact (norm_inner_le_norm v' w').trans_eq (by
      rw [norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere w, mul_one])

end SharedMetricHelpers

/-! ### 2. Real Projective Space `ℝℙ^n` -/

section RealMetric

variable {n : ℕ}

/-- The real projective overlap modulus `|⟪u, v⟫|` on `TauCeti.RealProjectiveSpace n`. -/
def realOverlap (x y : TauCeti.RealProjectiveSpace n) : ℝ :=
  TauCeti.RealProjectiveSpace.lift n
    (fun u ↦ TauCeti.RealProjectiveSpace.lift n
      (fun v ↦ |⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
        (v : EuclideanSpace ℝ (Fin (n + 1)))⟫|)
      (fun v ↦ by
        change |⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
          -(v : EuclideanSpace ℝ (Fin (n + 1)))⟫| = _
        rw [inner_neg_right, abs_neg]) y)
    (fun u ↦ by
      induction y using TauCeti.RealProjectiveSpace.inductionOn with
      | h v =>
        rw [TauCeti.RealProjectiveSpace.lift_mk, TauCeti.RealProjectiveSpace.lift_mk]
        change |⟪-(u : EuclideanSpace ℝ (Fin (n + 1))),
          (v : EuclideanSpace ℝ (Fin (n + 1)))⟫| = _
        rw [inner_neg_left, abs_neg])
    x

/-- Unfolding formula for `realOverlap`. -/
theorem realOverlap_def (x y : TauCeti.RealProjectiveSpace n) :
    realOverlap x y =
      TauCeti.RealProjectiveSpace.lift n
        (fun u ↦ TauCeti.RealProjectiveSpace.lift n
          (fun v ↦ |⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
            (v : EuclideanSpace ℝ (Fin (n + 1)))⟫|)
          (fun v ↦ by
            change |⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
              -(v : EuclideanSpace ℝ (Fin (n + 1)))⟫| = _
            rw [inner_neg_right, abs_neg]) y)
        (fun u ↦ by
          induction y using TauCeti.RealProjectiveSpace.inductionOn with
          | h v =>
            rw [TauCeti.RealProjectiveSpace.lift_mk, TauCeti.RealProjectiveSpace.lift_mk]
            change |⟪-(u : EuclideanSpace ℝ (Fin (n + 1))),
              (v : EuclideanSpace ℝ (Fin (n + 1)))⟫| = _
            rw [inner_neg_left, abs_neg])
        x := by rfl

/-- On unit-sphere representatives, `realOverlap (mk n u) (mk n v) = |⟪u, v⟫|`. -/
@[simp, grind =]
theorem realOverlap_mk (u v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    realOverlap (TauCeti.RealProjectiveSpace.mk n u)
        (TauCeti.RealProjectiveSpace.mk n v) =
      |⟪(u : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫| := by
  rw [realOverlap_def, TauCeti.RealProjectiveSpace.lift_mk, TauCeti.RealProjectiveSpace.lift_mk]

/-- Symmetry of `realOverlap`. -/
theorem realOverlap_comm (x y : TauCeti.RealProjectiveSpace n) :
    realOverlap x y = realOverlap y x := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.RealProjectiveSpace.inductionOn with | h v =>
  rw [realOverlap_mk, realOverlap_mk, real_inner_comm]

/-- Self-overlap equals `1`. -/
@[simp, grind =]
theorem realOverlap_self (x : TauCeti.RealProjectiveSpace n) : realOverlap x x = 1 := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  rw [realOverlap_mk, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u]; norm_num

/-- `realOverlap` is nonnegative. -/
theorem realOverlap_nonneg (x y : TauCeti.RealProjectiveSpace n) : 0 ≤ realOverlap x y := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.RealProjectiveSpace.inductionOn with | h v =>
  rw [realOverlap_mk]; exact abs_nonneg _

/-- `realOverlap x y ≤ 1`. -/
theorem realOverlap_le_one (x y : TauCeti.RealProjectiveSpace n) : realOverlap x y ≤ 1 := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.RealProjectiveSpace.inductionOn with | h v =>
  rw [realOverlap_mk]
  exact (abs_real_inner_le_norm _ _).trans_eq
    (by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one])

/-- `realOverlap x y = 1 ↔ x = y`. -/
@[simp, grind =]
theorem realOverlap_eq_one_iff {x y : TauCeti.RealProjectiveSpace n} :
    realOverlap x y = 1 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ realOverlap_self x⟩
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.RealProjectiveSpace.inductionOn with | h v =>
  rw [realOverlap_mk] at h
  rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
  have hu : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := norm_eq_of_mem_sphere u
  have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := norm_eq_of_mem_sphere v
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h1 | hm1
  · left
    have hsq : ‖(u : EuclideanSpace ℝ (Fin (n + 1))) -
        (v : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu, hv, h1]; ring
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
  · right
    have hsq : ‖(u : EuclideanSpace ℝ (Fin (n + 1))) +
        (v : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu, hv, hm1]; ring
    exact Subtype.ext (eq_neg_of_add_eq_zero_left
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))

/-- Joint continuity of `realOverlap`. -/
@[continuity, fun_prop]
theorem continuous_realOverlap :
    Continuous (fun p : TauCeti.RealProjectiveSpace n × TauCeti.RealProjectiveSpace n ↦
      realOverlap p.1 p.2) := by
  rw [((TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk n).prodMap
    (TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk n)).isQuotientMap.continuous_iff]
  have hcomp :
      (fun p : TauCeti.RealProjectiveSpace n × TauCeti.RealProjectiveSpace n ↦
          realOverlap p.1 p.2) ∘
        Prod.map (TauCeti.RealProjectiveSpace.mk n) (TauCeti.RealProjectiveSpace.mk n) =
      fun uv : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        |⟪(uv.1 : EuclideanSpace ℝ (Fin (n + 1))),
          (uv.2 : EuclideanSpace ℝ (Fin (n + 1)))⟫| := by
    ext ⟨u, v⟩; simp
  rw [hcomp]
  exact continuous_abs.comp (continuous_inner.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))

/-- Geodesic Fubini–Study distance `arccos |⟪u, v⟫|` on `TauCeti.RealProjectiveSpace n`. -/
def realDist (x y : TauCeti.RealProjectiveSpace n) : ℝ :=
  Real.arccos (realOverlap x y)

/-- Unfolding formula for `realDist`. -/
theorem realDist_def (x y : TauCeti.RealProjectiveSpace n) :
    realDist x y = Real.arccos (realOverlap x y) := by rfl

/-- On unit-sphere representatives, `realDist (mk n u) (mk n v) = Real.arccos |⟪u, v⟫|`. -/
@[simp, grind =]
theorem realDist_mk (u v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    realDist (TauCeti.RealProjectiveSpace.mk n u)
        (TauCeti.RealProjectiveSpace.mk n v) =
      Real.arccos |⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
        (v : EuclideanSpace ℝ (Fin (n + 1)))⟫| := by
  rw [realDist_def, realOverlap_mk]

/-- `realDist x y ≥ 0`. -/
theorem realDist_nonneg (x y : TauCeti.RealProjectiveSpace n) : 0 ≤ realDist x y :=
  Real.arccos_nonneg _

/-- `realDist x y ≤ π / 2`. -/
theorem realDist_le_pi_div_two (x y : TauCeti.RealProjectiveSpace n) :
    realDist x y ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (realOverlap_nonneg x y)

/-- `cos (realDist x y) = realOverlap x y`. -/
@[simp, grind =]
theorem cos_realDist (x y : TauCeti.RealProjectiveSpace n) :
    Real.cos (realDist x y) = realOverlap x y :=
  Real.cos_arccos (by linarith [realOverlap_nonneg x y]) (realOverlap_le_one x y)

/-- `sin (realDist x y) = √(1 - realOverlap x y ^ 2)`. -/
theorem sin_realDist (x y : TauCeti.RealProjectiveSpace n) :
    Real.sin (realDist x y) = Real.sqrt (1 - realOverlap x y ^ 2) :=
  Real.sin_arccos (realOverlap x y)

/-- `realDist x x = 0`. -/
@[simp, grind =]
theorem realDist_self (x : TauCeti.RealProjectiveSpace n) : realDist x x = 0 := by
  simp [realDist_def]

/-- Symmetry of `realDist`. -/
theorem realDist_comm (x y : TauCeti.RealProjectiveSpace n) : realDist x y = realDist y x := by
  rw [realDist_def, realDist_def, realOverlap_comm]

/-- Definiteness of `realDist`. -/
@[simp, grind =]
theorem realDist_eq_zero_iff {x y : TauCeti.RealProjectiveSpace n} :
    realDist x y = 0 ↔ x = y := by
  rw [realDist_def, Real.arccos_eq_zero, ← realOverlap_eq_one_iff]
  exact ⟨fun h ↦ le_antisymm (realOverlap_le_one x y) h, fun h ↦ h.ge⟩

/-- Triangle inequality for `realDist`. -/
theorem realDist_triangle (x y z : TauCeti.RealProjectiveSpace n) :
    realDist x z ≤ realDist x y + realDist y z := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.RealProjectiveSpace.inductionOn with | h v =>
  induction z using TauCeti.RealProjectiveSpace.inductionOn with | h w =>
  simpa only [realDist_mk, Real.norm_eq_abs] using rclike_arccos_inner_triangle u v w

/-- Jordan bounds comparing `realDist` with `sin (realDist)`:
`(2 / π) * realDist x y ≤ sin (realDist x y) ≤ realDist x y`. -/
theorem realDist_sin_bounds (x y : TauCeti.RealProjectiveSpace n) :
    (2 / Real.pi) * realDist x y ≤ Real.sin (realDist x y) ∧
      Real.sin (realDist x y) ≤ realDist x y :=
  ⟨Real.mul_le_sin (realDist_nonneg x y) (realDist_le_pi_div_two x y),
    Real.sin_le (realDist_nonneg x y)⟩

/-- Joint continuity of `realDist`. -/
@[continuity, fun_prop]
theorem continuous_realDist :
    Continuous (fun p : TauCeti.RealProjectiveSpace n × TauCeti.RealProjectiveSpace n ↦
      realDist p.1 p.2) :=
  Real.continuous_arccos.comp continuous_realOverlap

/-- Open sets in `TauCeti.RealProjectiveSpace n` coincide with open sets for `realDist`. -/
theorem isOpen_iff_realDist (s : Set (TauCeti.RealProjectiveSpace n)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, realDist x y < ε → y ∈ s :=
  isOpen_iff_of_continuous_dist realDist realDist_self realDist_nonneg
    (fun _ _ h ↦ realDist_eq_zero_iff.mp h) continuous_realDist s

variable (n) in
/-- Geodesic Fubini–Study `MetricSpace` structure on `TauCeti.RealProjectiveSpace n`,
constructed via `MetricSpace.replaceTopology` so its underlying topological space is
definitionally equal to `TauCeti.RealProjectiveSpace.instTopologicalSpace n`. -/
@[expose, instance_reducible]
def realProjectiveMetricSpace : MetricSpace (TauCeti.RealProjectiveSpace n) :=
  (MetricSpace.ofDistTopology realDist realDist_self realDist_comm realDist_triangle
    isOpen_iff_realDist (fun _ _ h ↦ realDist_eq_zero_iff.mp h)).replaceTopology rfl

/-- The topological space underlying `realProjectiveMetricSpace n` is definitionally
`TauCeti.RealProjectiveSpace.instTopologicalSpace n`. -/
theorem realProjectiveMetricSpace_toTopologicalSpace (n : ℕ) :
    (realProjectiveMetricSpace n).toUniformSpace.toTopologicalSpace =
      TauCeti.RealProjectiveSpace.instTopologicalSpace n := rfl

/-- The distance function of `realProjectiveMetricSpace n` is definitionally `realDist`. -/
@[simp]
theorem realProjectiveMetricSpace_dist (n : ℕ) (x y : TauCeti.RealProjectiveSpace n) :
    (realProjectiveMetricSpace n).dist x y = realDist x y := rfl

end RealMetric

/-! ### 3. Complex Projective Space `ℂℙ^n` -/

section ComplexMetric

variable {n : ℕ}

variable (n) in
/-- Geodesic Fubini–Study `MetricSpace` structure on `TauCeti.ComplexProjectiveSpace n` built
directly from the canonical `TauCeti.ComplexProjectiveSpace.fubiniStudyDist` via
`MetricSpace.replaceTopology` so its underlying topological space is definitionally equal to
`TauCeti.ComplexProjectiveSpace.instTopologicalSpace n`. -/
@[expose, instance_reducible]
def complexProjectiveMetricSpace : MetricSpace (TauCeti.ComplexProjectiveSpace n) :=
  (MetricSpace.ofDistTopology
    (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n))
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle
    (fun s ↦ by
      rw [TauCeti.ComplexProjectiveSpace.isOpen_iff_fubiniStudyDist]
      rfl)
    (fun _ _ h ↦ TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_zero_iff.mp h)).replaceTopology
      rfl

/-- The topological space underlying `complexProjectiveMetricSpace n` is definitionally
`TauCeti.ComplexProjectiveSpace.instTopologicalSpace n`. -/
theorem complexProjectiveMetricSpace_toTopologicalSpace (n : ℕ) :
    (complexProjectiveMetricSpace n).toUniformSpace.toTopologicalSpace =
      TauCeti.ComplexProjectiveSpace.instTopologicalSpace n := rfl

/-- The distance function of `complexProjectiveMetricSpace n` is definitionally
`TauCeti.ComplexProjectiveSpace.fubiniStudyDist`. -/
@[simp]
theorem complexProjectiveMetricSpace_dist (n : ℕ) (x y : TauCeti.ComplexProjectiveSpace n) :
    (complexProjectiveMetricSpace n).dist x y =
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist x y := rfl

end ComplexMetric

/-! ### 4. Quaternionic Projective Space `ℍℙ^n` -/

section QuaternionicMetric

variable {n : ℕ}

private def quatInner {ι : Type*} [Fintype ι] (x y : PiLp 2 fun _ : ι ↦ ℍ) : ℍ :=
  ∑ i : ι, star (x i) * y i

private lemma quatInner_add_left {ι : Type*} [Fintype ι]
    (x₁ x₂ y : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner (x₁ + x₂) y = quatInner x₁ y + quatInner x₂ y := by
  simp [quatInner, add_mul, Finset.sum_add_distrib]

private lemma quatInner_add_right {ι : Type*} [Fintype ι]
    (x y₁ y₂ : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner x (y₁ + y₂) = quatInner x y₁ + quatInner x y₂ := by
  simp [quatInner, mul_add, Finset.sum_add_distrib]

private lemma quatInner_op_smul_left {ι : Type*} [Fintype ι]
    (x y : PiLp 2 fun _ : ι ↦ ℍ) (p : ℍ) :
    quatInner (x <• p) y = star p * quatInner x y := by
  simp only [quatInner, PiLp.smul_apply, op_smul_eq_mul, star_mul, Finset.mul_sum, mul_assoc]

private lemma quatInner_op_smul_right {ι : Type*} [Fintype ι]
    (x y : PiLp 2 fun _ : ι ↦ ℍ) (q : ℍ) :
    quatInner x (y <• q) = quatInner x y * q := by
  simp only [quatInner, PiLp.smul_apply, op_smul_eq_mul, Finset.sum_mul, mul_assoc]

private lemma star_quatInner {ι : Type*} [Fintype ι] (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    star (quatInner x y) = quatInner y x := by
  simp [quatInner, star_sum, star_mul]

private lemma quatInner_self {ι : Type*} [Fintype ι] (x : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ) := by
  simpa [quatInner, dotProduct] using TauCeti.star_dotProduct_self_ofLp x

private lemma re_quatInner {ι : Type*} [Fintype ι] (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    (quatInner x y).re = ⟪x, y⟫ := by
  let reHom : ℍ →+ ℝ := ⟨⟨QuaternionAlgebra.re, rfl⟩, fun _ _ ↦ rfl⟩
  change reHom (∑ i : ι, star (x i) * y i) = ∑ i : ι, (x i * star (y i)).re
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (star (x i) * y i).re = (x i * star (y i)).re
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

private lemma continuous_quatInner {ι : Type*} [Fintype ι] :
    Continuous fun p : (PiLp 2 fun _ : ι ↦ ℍ) × (PiLp 2 fun _ : ι ↦ ℍ) ↦
      quatInner p.1 p.2 := by
  unfold quatInner
  fun_prop

private lemma norm_quatInner_le {ι : Type*} [Fintype ι] (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    ‖quatInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases hxy : quatInner x y = 0
  · rw [hxy, norm_zero]; positivity
  set u : ℍ := (‖quatInner x y‖⁻¹ : ℝ) • star (quatInner x y)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Quaternion.norm_star, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxy)]
  have hre : (quatInner x (y <• u)).re = ‖quatInner x y‖ := by
    rw [quatInner_op_smul_right, show quatInner x y * u =
      ((‖quatInner x y‖⁻¹ : ℝ) • (quatInner x y * star (quatInner x y))) by simp [u],
      Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, Quaternion.re_coe]
    field_simp [norm_ne_zero_iff.mpr hxy]
  calc ‖quatInner x y‖
      = ⟪x, y <• u⟫ := by rw [← re_quatInner, hre]
    _ ≤ ‖x‖ * ‖y <• u‖ := real_inner_le_norm x (y <• u)
    _ = ‖x‖ * ‖y‖ := by rw [norm_smul, MulOpposite.norm_op, hu_norm, one_mul]

/-- The quaternionic projective overlap modulus `‖∑ i, star (u i) * v i‖` on
`TauCeti.QuaternionicProjectiveSpace n`. -/
def quaternionicOverlap (x y : TauCeti.QuaternionicProjectiveSpace n) : ℝ :=
  TauCeti.QuaternionicProjectiveSpace.lift n
    (fun u ↦ TauCeti.QuaternionicProjectiveSpace.lift n
      (fun v ↦ ‖∑ i : Fin (n + 1), star (u.1 i) * v.1 i‖)
      (fun q v ↦ by
        change ‖quatInner u.1 (v.1 <• (q : ℍ))‖ = ‖quatInner u.1 v.1‖
        rw [quatInner_op_smul_right, norm_mul, norm_eq_of_mem_sphere q, mul_one]) y)
    (fun q u ↦ by
      induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with
      | h v =>
        rw [TauCeti.QuaternionicProjectiveSpace.lift_mk,
          TauCeti.QuaternionicProjectiveSpace.lift_mk]
        change ‖quatInner (u.1 <• (q : ℍ)) v.1‖ = ‖quatInner u.1 v.1‖
        rw [quatInner_op_smul_left, norm_mul, Quaternion.norm_star,
          norm_eq_of_mem_sphere q, one_mul])
    x

/-- Unfolding formula for `quaternionicOverlap`. -/
theorem quaternionicOverlap_def (x y : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicOverlap x y =
      TauCeti.QuaternionicProjectiveSpace.lift n
        (fun u ↦ TauCeti.QuaternionicProjectiveSpace.lift n
          (fun v ↦ ‖∑ i : Fin (n + 1), star (u.1 i) * v.1 i‖)
          (fun q v ↦ by
            change ‖quatInner u.1 (v.1 <• (q : ℍ))‖ = ‖quatInner u.1 v.1‖
            rw [quatInner_op_smul_right, norm_mul, norm_eq_of_mem_sphere q, mul_one]) y)
        (fun q u ↦ by
          induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with
          | h v =>
            rw [TauCeti.QuaternionicProjectiveSpace.lift_mk,
              TauCeti.QuaternionicProjectiveSpace.lift_mk]
            change ‖quatInner (u.1 <• (q : ℍ)) v.1‖ = ‖quatInner u.1 v.1‖
            rw [quatInner_op_smul_left, norm_mul, Quaternion.norm_star,
              norm_eq_of_mem_sphere q, one_mul])
        x := by rfl

/-- On unit-sphere representatives,
`quaternionicOverlap (mk n u) (mk n v) = ‖∑ i, star (u i) * v i‖`. -/
@[simp, grind =]
theorem quaternionicOverlap_mk (u v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    quaternionicOverlap (TauCeti.QuaternionicProjectiveSpace.mk n u)
        (TauCeti.QuaternionicProjectiveSpace.mk n v) =
      ‖∑ i : Fin (n + 1), star (u.1 i) * v.1 i‖ := by
  rw [quaternionicOverlap_def, TauCeti.QuaternionicProjectiveSpace.lift_mk,
    TauCeti.QuaternionicProjectiveSpace.lift_mk]

/-- Symmetry of `quaternionicOverlap`. -/
theorem quaternionicOverlap_comm (x y : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicOverlap x y = quaternionicOverlap y x := by
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [quaternionicOverlap_mk, quaternionicOverlap_mk]
  change ‖quatInner u.1 v.1‖ = ‖quatInner v.1 u.1‖
  rw [← star_quatInner, Quaternion.norm_star]

/-- Self-overlap equals `1`. -/
@[simp, grind =]
theorem quaternionicOverlap_self (x : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicOverlap x x = 1 := by
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  rw [quaternionicOverlap_mk]
  change ‖quatInner u.1 u.1‖ = 1
  rw [quatInner_self, Quaternion.norm_coe, Real.norm_of_nonneg (sq_nonneg _),
    norm_eq_of_mem_sphere u, one_pow]

/-- `quaternionicOverlap` is nonnegative. -/
theorem quaternionicOverlap_nonneg (x y : TauCeti.QuaternionicProjectiveSpace n) :
    0 ≤ quaternionicOverlap x y := by
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [quaternionicOverlap_mk]; exact norm_nonneg _

/-- `quaternionicOverlap x y ≤ 1`. -/
theorem quaternionicOverlap_le_one (x y : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicOverlap x y ≤ 1 := by
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [quaternionicOverlap_mk]
  change ‖quatInner u.1 v.1‖ ≤ 1
  exact (norm_quatInner_le u.1 v.1).trans_eq
    (by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one])

/-- `quaternionicOverlap x y = 1 ↔ x = y`. -/
@[simp, grind =]
theorem quaternionicOverlap_eq_one_iff {x y : TauCeti.QuaternionicProjectiveSpace n} :
    quaternionicOverlap x y = 1 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quaternionicOverlap_self x⟩
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [quaternionicOverlap_mk] at h
  change ‖quatInner u.1 v.1‖ = 1 at h
  let q : ℍ := quatInner v.1 u.1
  have hq : ‖q‖ = 1 := by
    dsimp only [q]
    rw [← star_quatInner, Quaternion.norm_star, h]
  have hq_mem : q ∈ sphere (0 : ℍ) 1 := mem_sphere_zero_iff_norm.mpr hq
  have hinner_eq : quatInner u.1 (v.1 <• q) = 1 := by
    rw [quatInner_op_smul_right, ← star_quatInner v.1 u.1, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, hq, mul_one, Quaternion.coe_one]
  have hinner_eq' : quatInner (v.1 <• q) u.1 = 1 := by
    rw [← star_quatInner, hinner_eq, star_one]
  have hsq : ‖u.1 - v.1 <• q‖ ^ 2 = 0 := by
    have hq_sub : quatInner (u.1 - v.1 <• q) (u.1 - v.1 <• q) = 0 := by
      have h1 : u.1 - v.1 <• q = u.1 + v.1 <• (-q) := PiLp.ext fun i ↦ by simp [sub_eq_add_neg]
      have huu : quatInner u.1 u.1 = 1 := by
        rw [quatInner_self, norm_eq_of_mem_sphere u, one_pow, Quaternion.coe_one]
      have huv : quatInner u.1 (v.1 <• (-q)) = -1 := by
        rw [quatInner_op_smul_right, mul_neg, ← quatInner_op_smul_right, hinner_eq]
      have hvu : quatInner (v.1 <• (-q)) u.1 = -1 := by
        rw [quatInner_op_smul_left, star_neg, neg_mul, ← quatInner_op_smul_left, hinner_eq']
      have hvv : quatInner (v.1 <• (-q)) (v.1 <• (-q)) = 1 := by
        rw [quatInner_self, norm_smul, MulOpposite.norm_op, norm_neg, hq,
          norm_eq_of_mem_sphere v, mul_one, one_pow, Quaternion.coe_one]
      rw [h1, quatInner_add_left, quatInner_add_right, quatInner_add_right, huu, huv, hvu, hvv]
      abel
    rw [quatInner_self] at hq_sub
    exact Quaternion.coe_inj.mp hq_sub
  have hsub : u.1 = v.1 <• q := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  refine (TauCeti.QuaternionicProjectiveSpace.mk_eq_mk_iff n u v).mpr
    ⟨⟨q, hq_mem⟩, Subtype.ext hsub.symm⟩

/-- Joint continuity of `quaternionicOverlap`. -/
@[continuity, fun_prop]
theorem continuous_quaternionicOverlap :
    Continuous (fun p : TauCeti.QuaternionicProjectiveSpace n ×
        TauCeti.QuaternionicProjectiveSpace n ↦
      quaternionicOverlap p.1 p.2) := by
  rw [((TauCeti.QuaternionicProjectiveSpace.isOpenQuotientMap_mk n).prodMap
    (TauCeti.QuaternionicProjectiveSpace.isOpenQuotientMap_mk n)).isQuotientMap.continuous_iff]
  have hcomp :
      (fun p : TauCeti.QuaternionicProjectiveSpace n ×
            TauCeti.QuaternionicProjectiveSpace n ↦
          quaternionicOverlap p.1 p.2) ∘
        Prod.map (TauCeti.QuaternionicProjectiveSpace.mk n)
          (TauCeti.QuaternionicProjectiveSpace.mk n) =
      fun uv : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ×
          sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦
        ‖quatInner uv.1.1 uv.2.1‖ := by
    ext ⟨u, v⟩
    simp only [Function.comp_apply, Prod.map_apply, quaternionicOverlap_mk]
    rfl
  rw [hcomp]
  exact continuous_norm.comp (continuous_quatInner.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))

/-- Geodesic Fubini–Study distance `arccos ‖∑ i, star (u i) * v i‖` on
`TauCeti.QuaternionicProjectiveSpace n`. -/
def quaternionicDist (x y : TauCeti.QuaternionicProjectiveSpace n) : ℝ :=
  Real.arccos (quaternionicOverlap x y)

/-- Unfolding formula for `quaternionicDist`. -/
theorem quaternionicDist_def (x y : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicDist x y = Real.arccos (quaternionicOverlap x y) := by rfl

/-- On unit-sphere representatives,
`quaternionicDist (mk n u) (mk n v) = Real.arccos ‖∑ i, star (u i) * v i‖`. -/
@[simp, grind =]
theorem quaternionicDist_mk (u v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    quaternionicDist (TauCeti.QuaternionicProjectiveSpace.mk n u)
        (TauCeti.QuaternionicProjectiveSpace.mk n v) =
      Real.arccos ‖∑ i : Fin (n + 1), star (u.1 i) * v.1 i‖ := by
  rw [quaternionicDist_def, quaternionicOverlap_mk]

/-- `quaternionicDist x y ≥ 0`. -/
theorem quaternionicDist_nonneg (x y : TauCeti.QuaternionicProjectiveSpace n) :
    0 ≤ quaternionicDist x y :=
  Real.arccos_nonneg _

/-- `quaternionicDist x y ≤ π / 2`. -/
theorem quaternionicDist_le_pi_div_two (x y : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicDist x y ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (quaternionicOverlap_nonneg x y)

/-- `cos (quaternionicDist x y) = quaternionicOverlap x y`. -/
@[simp, grind =]
theorem cos_quaternionicDist (x y : TauCeti.QuaternionicProjectiveSpace n) :
    Real.cos (quaternionicDist x y) = quaternionicOverlap x y :=
  Real.cos_arccos (by linarith [quaternionicOverlap_nonneg x y])
    (quaternionicOverlap_le_one x y)

/-- `sin (quaternionicDist x y) = √(1 - quaternionicOverlap x y ^ 2)`. -/
theorem sin_quaternionicDist (x y : TauCeti.QuaternionicProjectiveSpace n) :
    Real.sin (quaternionicDist x y) = Real.sqrt (1 - quaternionicOverlap x y ^ 2) :=
  Real.sin_arccos (quaternionicOverlap x y)

/-- `quaternionicDist x x = 0`. -/
@[simp, grind =]
theorem quaternionicDist_self (x : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicDist x x = 0 := by
  simp [quaternionicDist_def]

/-- Symmetry of `quaternionicDist`. -/
theorem quaternionicDist_comm (x y : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicDist x y = quaternionicDist y x := by
  rw [quaternionicDist_def, quaternionicDist_def, quaternionicOverlap_comm]

/-- Definiteness of `quaternionicDist`. -/
@[simp, grind =]
theorem quaternionicDist_eq_zero_iff {x y : TauCeti.QuaternionicProjectiveSpace n} :
    quaternionicDist x y = 0 ↔ x = y := by
  rw [quaternionicDist_def, Real.arccos_eq_zero, ← quaternionicOverlap_eq_one_iff]
  exact ⟨fun h ↦ le_antisymm (quaternionicOverlap_le_one x y) h, fun h ↦ h.ge⟩

private lemma quatInner_orthProj_spec {u v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    quatInner v (u - v <• quatInner v u) = 0 ∧
      ‖u - v <• quatInner v u‖ ^ 2 = 1 - ‖quatInner v u‖ ^ 2 := by
  let p := u - v <• quatInner v u
  have hp_sub : p = u + v <• (-quatInner v u) := PiLp.ext fun i ↦ by simp [p, sub_eq_add_neg]
  have hpv : quatInner v p = 0 := by
    rw [hp_sub, quatInner_add_right, quatInner_op_smul_right, quatInner_self, hv, one_pow,
      Quaternion.coe_one, one_mul, add_neg_cancel]
  refine ⟨hpv, Quaternion.coe_inj.1 ?_⟩
  rw [← quatInner_self p, hp_sub, quatInner_add_left, quatInner_op_smul_left, ← hp_sub, hpv,
    mul_zero, add_zero, hp_sub, quatInner_add_right, quatInner_self, hu, one_pow,
    quatInner_op_smul_right, mul_neg, ← star_quatInner v u, Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, ← sq]
  simp [sub_eq_add_neg]

/-- Triangle inequality for `quaternionicDist`. -/
theorem quaternionicDist_triangle (x y z : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicDist x z ≤ quaternionicDist x y + quaternionicDist y z := by
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  induction z using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h w =>
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  let p := u.1 - v.1 <• quatInner v.1 u.1
  let r := w.1 - v.1 <• quatInner v.1 w.1
  obtain ⟨hpv, hp_sq⟩ := quatInner_orthProj_spec hu hv
  obtain ⟨hrv, hr_sq⟩ := quatInner_orthProj_spec hw hv
  have hp_norm : ‖p‖ = Real.sqrt (1 - ‖quatInner u.1 v.1‖ ^ 2) := by
    have hnorm : ‖quatInner v.1 u.1‖ = ‖quatInner u.1 v.1‖ := by
      rw [← star_quatInner, Quaternion.norm_star]
    dsimp only [p]
    rw [← hnorm, ← hp_sq, Real.sqrt_sq (norm_nonneg _)]
  have hr_norm : ‖r‖ = Real.sqrt (1 - ‖quatInner v.1 w.1‖ ^ 2) := by
    dsimp only [r]
    rw [← hr_sq, Real.sqrt_sq (norm_nonneg _)]
  have hdecomp : quatInner u.1 w.1 = quatInner u.1 v.1 * quatInner v.1 w.1 + quatInner p r := by
    have hu_eq : u.1 = p + v.1 <• quatInner v.1 u.1 := PiLp.ext fun i ↦ by simp [p]
    have hw_eq : w.1 = r + v.1 <• quatInner v.1 w.1 := PiLp.ext fun i ↦ by simp [r]
    have hpv' : quatInner p v.1 = 0 := by rw [← star_quatInner v.1 p, hpv, star_zero]
    conv_lhs => rw [hu_eq, hw_eq]
    rw [quatInner_add_left, quatInner_add_right, quatInner_add_right,
      quatInner_op_smul_right, hpv', zero_mul, add_zero, quatInner_op_smul_left, hrv, mul_zero,
      zero_add, quatInner_op_smul_left, quatInner_op_smul_right, quatInner_self, hv, one_pow,
      Quaternion.coe_one, one_mul, star_quatInner, add_comm]
  have htri : ‖quatInner u.1 v.1‖ * ‖quatInner v.1 w.1‖ ≤
      ‖quatInner u.1 w.1‖ + ‖quatInner p r‖ := by
    have h1 := norm_sub_norm_le (quatInner u.1 v.1 * quatInner v.1 w.1) (-quatInner p r)
    have h2 : quatInner u.1 v.1 * quatInner v.1 w.1 - (-quatInner p r) = quatInner u.1 w.1 := by
      rw [sub_neg_eq_add, hdecomp]
    rw [h2, norm_neg, norm_mul] at h1
    linarith
  have hcs : ‖quatInner p r‖ ≤
      Real.sqrt (1 - ‖quatInner u.1 v.1‖ ^ 2) * Real.sqrt (1 - ‖quatInner v.1 w.1‖ ^ 2) :=
    hp_norm ▸ hr_norm ▸ norm_quatInner_le p r
  rw [quaternionicDist_mk, quaternionicDist_mk, quaternionicDist_mk]
  change Real.arccos ‖quatInner u.1 w.1‖ ≤
    Real.arccos ‖quatInner u.1 v.1‖ + Real.arccos ‖quatInner v.1 w.1‖
  refine arccos_triangle_of_overlap (norm_nonneg _) ?_ (norm_nonneg _) ?_ (by linarith)
  · exact (norm_quatInner_le u.1 v.1).trans_eq (by rw [hu, hv, mul_one])
  · exact (norm_quatInner_le v.1 w.1).trans_eq (by rw [hv, hw, mul_one])

/-- Jordan bounds comparing `quaternionicDist` with `sin (quaternionicDist)`:
`(2 / π) * quaternionicDist x y ≤ sin (quaternionicDist x y) ≤ quaternionicDist x y`. -/
theorem quaternionicDist_sin_bounds (x y : TauCeti.QuaternionicProjectiveSpace n) :
    (2 / Real.pi) * quaternionicDist x y ≤ Real.sin (quaternionicDist x y) ∧
      Real.sin (quaternionicDist x y) ≤ quaternionicDist x y :=
  ⟨Real.mul_le_sin (quaternionicDist_nonneg x y) (quaternionicDist_le_pi_div_two x y),
    Real.sin_le (quaternionicDist_nonneg x y)⟩

/-- Joint continuity of `quaternionicDist`. -/
@[continuity, fun_prop]
theorem continuous_quaternionicDist :
    Continuous (fun p : TauCeti.QuaternionicProjectiveSpace n ×
        TauCeti.QuaternionicProjectiveSpace n ↦
      quaternionicDist p.1 p.2) :=
  Real.continuous_arccos.comp continuous_quaternionicOverlap

/-- Open sets in `TauCeti.QuaternionicProjectiveSpace n` coincide with open sets for
`quaternionicDist`. -/
theorem isOpen_iff_quaternionicDist (s : Set (TauCeti.QuaternionicProjectiveSpace n)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, quaternionicDist x y < ε → y ∈ s :=
  isOpen_iff_of_continuous_dist quaternionicDist quaternionicDist_self quaternionicDist_nonneg
    (fun _ _ h ↦ quaternionicDist_eq_zero_iff.mp h) continuous_quaternionicDist s

variable (n) in
/-- Geodesic Fubini–Study `MetricSpace` structure on `TauCeti.QuaternionicProjectiveSpace n`,
constructed via `MetricSpace.replaceTopology` so its underlying topological space is
definitionally equal to `TauCeti.QuaternionicProjectiveSpace.instTopologicalSpace n`. -/
@[expose, instance_reducible]
def quaternionicProjectiveMetricSpace : MetricSpace (TauCeti.QuaternionicProjectiveSpace n) :=
  (MetricSpace.ofDistTopology quaternionicDist quaternionicDist_self quaternionicDist_comm
    quaternionicDist_triangle isOpen_iff_quaternionicDist
    (fun _ _ h ↦ quaternionicDist_eq_zero_iff.mp h)).replaceTopology rfl

/-- The topological space underlying `quaternionicProjectiveMetricSpace n` is definitionally
`TauCeti.QuaternionicProjectiveSpace.instTopologicalSpace n`. -/
theorem quaternionicProjectiveMetricSpace_toTopologicalSpace (n : ℕ) :
    (quaternionicProjectiveMetricSpace n).toUniformSpace.toTopologicalSpace =
      TauCeti.QuaternionicProjectiveSpace.instTopologicalSpace n := rfl

/-- The distance function of `quaternionicProjectiveMetricSpace n` is definitionally
`quaternionicDist`. -/
@[simp]
theorem quaternionicProjectiveMetricSpace_dist (n : ℕ)
    (x y : TauCeti.QuaternionicProjectiveSpace n) :
    (quaternionicProjectiveMetricSpace n).dist x y = quaternionicDist x y := rfl

end QuaternionicMetric

end

end ProjectiveSpaceMetric
