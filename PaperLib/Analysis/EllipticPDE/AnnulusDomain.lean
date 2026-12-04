module

public import PaperLib.Analysis.EllipticPDE.RegularDomains

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Boundary Regularity of Euclidean Annular Domains

This module establishes the topological closure and frontier formulas for open concentric annuli
`Metric.ball c R \ Metric.closedBall c r` (`0 < r < R`) in real seminormed spaces, together with
`C^{2,α}` and `C^{1,1}` boundary regularity (`IsC2AlphaDomain` and `IsC11Domain`) for open
Euclidean annuli in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), together with planar examples and
counterexamples at `R ≤ r`, `r = 0`, and `n = 0`.

## Main declarations

* `Metric.closure_ball_sdiff_closedBall`: closure of `ball c R \ closedBall c r` equals
  `closedBall c R \ ball c r` for `0 < r < R` in any real seminormed space.
* `Metric.frontier_ball_sdiff_closedBall`: `frontier (ball c R \ closedBall c r)` equals
  `sphere c R ∪ sphere c r` for `0 < r < R` in any real seminormed space.
* `Metric.closure_ball_sdiff_closedBall_self_ne`: sharpness of `r < R` in nontrivial real normed
  spaces (`closure (ball c R \ closedBall c R) ≠ closedBall c R \ ball c R` for `0 < R`).
* `EuclideanSpace.isC2AlphaDomain_ball_sdiff_closedBall`: every open Euclidean annulus
  `ball c R \ closedBall c r` (`0 < r < R`, `0 < n`) is a `C^{2,α}` domain for all `α ≤ 1`.
* `EuclideanSpace.isC11Domain_ball_sdiff_closedBall`: every open Euclidean annulus
  `ball c R \ closedBall c r` (`0 < r < R`, `0 < n`) is a `C^{1,1}` domain.
* `EuclideanSpace.isC2AlphaDomain_unitBall_sdiff_closedBall_third`,
  `EuclideanSpace.isC11Domain_unitBall_sdiff_closedBall_third`: planar examples on
  `ball 0 1 \ closedBall 0 (1 / 3)` in `EuclideanSpace ℝ (Fin 2)`.
* `EuclideanSpace.not_isC11Domain_ball_sdiff_closedBall_of_le`,
  `EuclideanSpace.not_isC2AlphaDomain_ball_sdiff_closedBall_of_le`,
  `EuclideanSpace.not_isC11Domain_ball_sdiff_closedBall_zero`,
  `EuclideanSpace.not_isC2AlphaDomain_ball_sdiff_closedBall_zero`,
  `EuclideanSpace.ball_sdiff_closedBall_fin_zero_eq_empty`: counterexamples showing that
  annulus boundary regularity fails when `R ≤ r` (empty set), `r = 0` (punctured ball), or
  `n = 0`.
-/

public section

noncomputable section

/-! ### Topological closure and frontier of open normed annuli -/

namespace Metric

open Set

/-- The closure of an open annulus `ball c R \ closedBall c r` (`0 < r < R`) in a real seminormed
space is `closedBall c R \ ball c r`. -/
theorem closure_ball_sdiff_closedBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    closure (ball c R \ closedBall c r) = closedBall c R \ ball c r := by
  refine Subset.antisymm (closure_minimal ?_ (isClosed_closedBall.sdiff isOpen_ball)) ?_
  · exact fun _ hx ↦ ⟨ball_subset_closedBall hx.1, fun h ↦ hx.2 (ball_subset_closedBall h)⟩
  · intro x ⟨hxR, hxr⟩
    rw [mem_closedBall, dist_eq_norm] at hxR
    rw [mem_ball, dist_eq_norm, not_lt] at hxr
    have hnorm_pos : 0 < ‖x - c‖ := lt_of_lt_of_le hr hxr
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2 : ℝ) (ε / (R - r))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (sub_pos.mpr hrR))
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_eps : t ≤ ε / (R - r) := min_le_right _ _
    let ρ : ℝ := (1 - t) * ‖x - c‖ + t * ((r + R) / 2)
    have hr_lt_ρ : r < ρ := by dsimp only [ρ]; nlinarith
    have hρ_lt_R : ρ < R := by dsimp only [ρ]; nlinarith
    have hρ_pos : 0 < ρ := hr.trans hr_lt_ρ
    let y : E := c + (ρ / ‖x - c‖) • (x - c)
    have hdist_c : dist y c = ρ := by
      rw [dist_eq_norm, show y - c = (ρ / ‖x - c‖) • (x - c) by simp [y]]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le hnorm_pos.le),
        div_mul_cancel₀ _ hnorm_pos.ne']
    have hy_mem : y ∈ ball c R \ closedBall c r := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, hdist_c]; exact hρ_lt_R
      · rw [mem_closedBall, hdist_c, not_le]; exact hr_lt_ρ
    have hxy_sub : x - y = ((‖x - c‖ - ρ) / ‖x - c‖) • (x - c) := by
      calc x - y = (x - c) - (ρ / ‖x - c‖) • (x - c) := by simp only [y]; abel
        _ = (1 - ρ / ‖x - c‖) • (x - c) := by rw [sub_smul, one_smul]
        _ = ((‖x - c‖ - ρ) / ‖x - c‖) • (x - c) := by rw [sub_div, div_self hnorm_pos.ne']
    have hdist_xy : dist x y < ε := by
      rw [dist_eq_norm, hxy_sub, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos hnorm_pos, div_mul_cancel₀ _ hnorm_pos.ne']
      have hdiff : ‖x - c‖ - ρ = t * (‖x - c‖ - (r + R) / 2) := by dsimp only [ρ]; ring
      have habs : |‖x - c‖ - (r + R) / 2| ≤ (R - r) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hdiff, abs_mul, abs_of_pos ht_pos]
      have hmul : t * |‖x - c‖ - (r + R) / 2| ≤ t * ((R - r) / 2) :=
        mul_le_mul_of_nonneg_left habs ht_pos.le
      have hbound : t * ((R - r) / 2) ≤ (ε / (R - r)) * ((R - r) / 2) :=
        mul_le_mul_of_nonneg_right ht_eps (by linarith)
      have hhalf : (ε / (R - r)) * ((R - r) / 2) = ε / 2 := by
        have hne : R - r ≠ 0 := sub_ne_zero.mpr hrR.ne'
        field_simp [hne]
      linarith
    exact ⟨y, hy_mem, hdist_xy⟩

/-- The topological frontier of an open annulus `ball c R \ closedBall c r` (`0 < r < R`) in a
real seminormed space is the union `sphere c R ∪ sphere c r` of its outer and inner spheres. -/
theorem frontier_ball_sdiff_closedBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    frontier (ball c R \ closedBall c r) = sphere c R ∪ sphere c r := by
  rw [frontier, closure_ball_sdiff_closedBall c hr hrR,
    (isOpen_ball.sdiff isClosed_closedBall).interior_eq]
  ext x
  simp only [mem_sdiff, mem_union, mem_closedBall, mem_ball, mem_sphere]
  constructor
  · rintro ⟨⟨hxR, hxr⟩, hnot⟩
    push Not at hxr hnot
    rcases eq_or_lt_of_le hxR with hx_eq_R | hx_lt_R
    · exact Or.inl hx_eq_R
    · exact Or.inr (le_antisymm (hnot hx_lt_R) hxr)
  · rintro (hxR | hxr)
    · exact ⟨⟨hxR.le, by linarith⟩, fun ⟨hlt, _⟩ ↦ hlt.ne hxR⟩
    · exact ⟨⟨hrR.le.trans_eq' hxr.symm, by linarith⟩, fun ⟨_, hgt⟩ ↦ hgt hxr.le⟩

/-- Sharpness of `r < R` in `Metric.closure_ball_sdiff_closedBall`: when `r = R > 0` in a
nontrivial real normed space, `ball c R \ closedBall c R = ∅` has empty closure whereas
`closedBall c R \ ball c R = sphere c R` is nonempty. -/
theorem closure_ball_sdiff_closedBall_self_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (c : E) {R : ℝ} (hR : 0 < R) :
    closure (ball c R \ closedBall c R) ≠ closedBall c R \ ball c R := by
  have hempty : ball c R \ closedBall c R = ∅ :=
    sdiff_eq_empty.mpr ball_subset_closedBall
  rw [hempty, closure_empty]
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : E := c + (R / ‖v‖) • v
  have hx_dist : dist x c = R := by
    rw [dist_eq_norm, show x - c = (R / ‖v‖) • v by simp [x], norm_smul,
      Real.norm_of_nonneg (div_nonneg hR.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
  intro hEq
  have hx_mem : x ∈ (∅ : Set E) := by
    rw [hEq]
    exact ⟨mem_closedBall.mpr hx_dist.le, fun h ↦ (mem_ball.mp h).ne hx_dist⟩
  exact hx_mem

end Metric

/-! ### `C^{2,α}` and `C^{1,1}` boundary regularity of Euclidean annuli -/

namespace EuclideanSpace

open Metric Set TauCeti.PDE
open scoped NNReal

section Helpers

/-- Linear isometry reflection of `EuclideanSpace ℝ (Fin n)` negating coordinate `⟨0, hn⟩`. -/
private def coordZeroFlip {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun j ↦ if j = ⟨0, hn⟩ then -y j else y j
  invFun y := WithLp.toLp 2 fun j ↦ if j = ⟨0, hn⟩ then -y j else y j
  left_inv y := by
    ext j
    by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
  right_inv y := by
    ext j
    by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
  map_add' x y := by
    ext j
    by_cases hj : j = ⟨0, hn⟩
    · simp [hj, add_comm]
    · simp [hj]
  map_smul' a x := by
    ext j
    by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]

private lemma coordZeroFlip_apply_zero {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    coordZeroFlip hn y ⟨0, hn⟩ = -y ⟨0, hn⟩ := by
  simp [coordZeroFlip]

private lemma coordZeroFlip_self {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    coordZeroFlip hn (coordZeroFlip hn y) = y :=
  (coordZeroFlip hn).left_inv y

/-- On the domain `U` of a `C¹` boundary-flattening chart `(U, V, Φ, Ψ)` for `Ω`, points outside
`closure Ω` are characterized by `Φ x ⟨0, hn⟩ < 0`. -/
private lemma mem_compl_closure_iff_neg_of_chart {n : ℕ} (hn : 0 < n)
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦc : ContinuousOn Φ U) (hΨc : ContinuousOn Ψ V)
    (hchart : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) :
    x ∉ closure Ω ↔ Φ x ⟨0, hn⟩ < 0 := by
  constructor
  · intro hx_not
    have hx_not_Ω : x ∉ Ω := fun hxΩ ↦ hx_not (subset_closure hxΩ)
    have hle : Φ x ⟨0, hn⟩ ≤ 0 := not_lt.mp ((hchart x hxU).not.mp hx_not_Ω)
    by_contra hnot_lt
    have heq0 : Φ x ⟨0, hn⟩ = 0 := le_antisymm hle (not_lt.mp hnot_lt)
    exfalso
    apply hx_not
    rw [_root_.mem_closure_iff]
    intro W hW hxW
    have hΨ_cont : ContinuousAt Ψ (Φ x) := hΨc.continuousAt (hV.mem_nhds (hΦUV hxU))
    have hnhds : V ∩ Ψ ⁻¹' W ∈ nhds (Φ x) := by
      refine Filter.inter_mem (hV.mem_nhds (hΦUV hxU)) (hΨ_cont.preimage_mem_nhds ?_)
      rw [hL hxU]
      exact hW.mem_nhds hxW
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let y' : EuclideanSpace ℝ (Fin n) :=
      Φ x + (δ / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have hy'_ball : y' ∈ ball (Φ x) δ := by
      rw [mem_ball, dist_eq_norm, show y' - Φ x =
        (δ / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) by simp [y']]
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 2),
        PiLp.norm_single, norm_one, mul_one]
      linarith
    obtain ⟨hy'V, hΨy'W⟩ := hball hy'_ball
    have hy'_pos : 0 < y' ⟨0, hn⟩ := by
      have hcoord : y' ⟨0, hn⟩ = Φ x ⟨0, hn⟩ + δ / 2 := by simp [y']
      linarith
    have hΨy'Ω : Ψ y' ∈ Ω :=
      (hchart (Ψ y') (hΨVU hy'V)).mpr (by simpa [hR hy'V] using hy'_pos)
    exact ⟨Ψ y', hΨy'W, hΨy'Ω⟩
  · intro hlt hxcl
    have hΦ_coord : ContinuousOn (fun z ↦ Φ z ⟨0, hn⟩) U :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn hΦc
    let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun z ↦ Φ z ⟨0, hn⟩) ⁻¹' Iio 0
    have hW : IsOpen W := hΦ_coord.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨z, hzW, hzΩ⟩ := _root_.mem_closure_iff.mp hxcl W hW ⟨hxU, hlt⟩
    linarith [(hchart z hzW.1).mp hzΩ, show Φ z ⟨0, hn⟩ < 0 from hzW.2]

/-- Restricts a local `C^{2,α}` flattening chart `(U, V, Φ, Ψ, K)` for `S` to an open
sub-neighborhood `U ∩ W` on which `Ω` agrees with `S`. -/
private lemma shrink_c2Alpha_chart {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    {Ω S U V W : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) (hx₀U : x₀ ∈ U) (hx₀W : x₀ ∈ W)
    (hΦUV : MapsTo Φ U V) (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦcd : ContDiffOn ℝ 2 Φ U) (hΨcd : ContDiffOn ℝ 2 Ψ V)
    (hΦhol : HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U)
    (hΨhol : HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) V)
    (hchart : ∀ x ∈ U, x ∈ S ↔ 0 < Φ x ⟨0, hn⟩)
    (hagree : ∀ x ∈ U ∩ W, x ∈ Ω ↔ x ∈ S) :
    ∃ (U' V' : Set (EuclideanSpace ℝ (Fin n)))
      (Φ' Ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K' : ℝ≥0),
      IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ MapsTo Φ' U' V' ∧ MapsTo Ψ' V' U' ∧
      LeftInvOn Ψ' Φ' U' ∧ RightInvOn Ψ' Φ' V' ∧
      ContDiffOn ℝ 2 Φ' U' ∧ ContDiffOn ℝ 2 Ψ' V' ∧
      HolderOnWith K' α (iteratedFDeriv ℝ 2 Φ') U' ∧
      HolderOnWith K' α (iteratedFDeriv ℝ 2 Ψ') V' ∧
      ∀ x ∈ U', x ∈ Ω ↔ 0 < Φ' x ⟨0, hn⟩ := by
  let U' : Set (EuclideanSpace ℝ (Fin n)) := U ∩ W
  let V' : Set (EuclideanSpace ℝ (Fin n)) := V ∩ Ψ ⁻¹' U'
  have hU' : IsOpen U' := hU.inter hW
  have hV' : IsOpen V' := hΨcd.continuousOn.isOpen_inter_preimage hV hU'
  refine ⟨U', V', Φ, Ψ, K, hU', hV', ⟨hx₀U, hx₀W⟩, ?_, fun _ hy ↦ hy.2,
    hL.mono inter_subset_left, hR.mono inter_subset_left,
    hΦcd.mono inter_subset_left, hΨcd.mono inter_subset_left,
    hΦhol.mono inter_subset_left, hΨhol.mono inter_subset_left,
    fun x hx ↦ (hagree x hx).trans (hchart x hx.1)⟩
  intro x hx
  refine ⟨hΦUV hx.1, ?_⟩
  simpa only [mem_preimage, hL hx.1] using hx

/-- Reflects a local `C^{2,α}` flattening chart for `S` across the hyperplane `y₀ = 0` via
`coordZeroFlip`, producing a local `C^{2,α}` flattening chart for `(closure S)ᶜ`. -/
private lemma reflect_c2Alpha_chart {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    {S U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀U : x₀ ∈ U)
    (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦcd : ContDiffOn ℝ 2 Φ U) (hΨcd : ContDiffOn ℝ 2 Ψ V)
    (hΦhol : HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U)
    (hΨhol : HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) V)
    (hchart : ∀ x ∈ U, x ∈ S ↔ 0 < Φ x ⟨0, hn⟩) :
    ∃ (U' V' : Set (EuclideanSpace ℝ (Fin n)))
      (Φ' Ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K' : ℝ≥0),
      IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ MapsTo Φ' U' V' ∧ MapsTo Ψ' V' U' ∧
      LeftInvOn Ψ' Φ' U' ∧ RightInvOn Ψ' Φ' V' ∧
      ContDiffOn ℝ 2 Φ' U' ∧ ContDiffOn ℝ 2 Ψ' V' ∧
      HolderOnWith K' α (iteratedFDeriv ℝ 2 Φ') U' ∧
      HolderOnWith K' α (iteratedFDeriv ℝ 2 Ψ') V' ∧
      ∀ x ∈ U', x ∈ (closure S)ᶜ ↔ 0 < Φ' x ⟨0, hn⟩ := by
  let J := coordZeroFlip hn
  let V' : Set (EuclideanSpace ℝ (Fin n)) := J ⁻¹' V
  let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := J ∘ Φ
  let Ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := Ψ ∘ J
  have hV' : IsOpen V' := hV.preimage J.continuous
  have hΦ'_maps : MapsTo Φ' U V' := fun x hx ↦ by
    change J (J (Φ x)) ∈ V
    rw [coordZeroFlip_self]
    exact hΦUV hx
  have hΨ'_maps : MapsTo Ψ' V' U := fun y hy ↦ hΨVU hy
  have hL' : LeftInvOn Ψ' Φ' U := fun x hx ↦ by
    change Ψ (J (J (Φ x))) = x
    rw [coordZeroFlip_self]
    exact hL hx
  have hR' : RightInvOn Ψ' Φ' V' := fun y hy ↦ by
    change J (Φ (Ψ (J y))) = y
    rw [hR hy, coordZeroFlip_self]
  have hΦ'_cd : ContDiffOn ℝ 2 Φ' U := hΦcd.continuousLinearMap_comp J.toContinuousLinearMap
  have hΨ'_cd : ContDiffOn ℝ 2 Ψ' V' := hΨcd.comp_continuousLinearMap J.toContinuousLinearMap
  have hJ_clm :
      (J.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        J.toLinearIsometry.toContinuousLinearMap := by
    ext x
    rfl
  have hΦ'_hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Φ') U := fun x₁ hx₁ x₂ hx₂ ↦ by
    have hsub : iteratedFDeriv ℝ 2 Φ' x₁ - iteratedFDeriv ℝ 2 Φ' x₂ =
        J.toLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap
          (iteratedFDeriv ℝ 2 Φ x₁ - iteratedFDeriv ℝ 2 Φ x₂) := by
      have h1 : Φ' = J.toContinuousLinearEquiv ∘ Φ := rfl
      rw [h1, J.toContinuousLinearEquiv.iteratedFDeriv_comp_left,
        J.toContinuousLinearEquiv.iteratedFDeriv_comp_left, hJ_clm]
      ext m
      simp [map_sub]
    rw [edist_dist, dist_eq_norm, hsub, J.toLinearIsometry.norm_compContinuousMultilinearMap,
      ← dist_eq_norm, ← edist_dist]
    exact hΦhol x₁ hx₁ x₂ hx₂
  have hΨ'_hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ') V' := fun y₁ hy₁ y₂ hy₂ ↦ by
    have hcomp : ∀ y, iteratedFDeriv ℝ 2 Ψ' y =
        (iteratedFDeriv ℝ 2 Ψ (J y)).compContinuousLinearMap fun _ ↦ J := fun y ↦ by
      have h1 : Ψ' = Ψ ∘ J.toContinuousLinearEquiv := rfl
      have h2 : J y = J.toContinuousLinearEquiv y := rfl
      rw [h1, h2, ← iteratedFDerivWithin_univ]
      simpa only [← iteratedFDerivWithin_univ, preimage_univ] using
        J.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
          Ψ uniqueDiffOn_univ (mem_univ _) 2
    have hsub : iteratedFDeriv ℝ 2 Ψ' y₁ - iteratedFDeriv ℝ 2 Ψ' y₂ =
        (iteratedFDeriv ℝ 2 Ψ (J y₁) - iteratedFDeriv ℝ 2 Ψ (J y₂)).compContinuousLinearMap
          fun _ ↦ J := by
      rw [hcomp y₁, hcomp y₂]
      ext m
      simp
    rw [edist_dist, dist_eq_norm, hsub,
      ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv,
      ← dist_eq_norm, ← edist_dist, ← J.edist_map y₁ y₂]
    exact hΨhol (J y₁) hy₁ (J y₂) hy₂
  refine ⟨U, V', Φ', Ψ', K, hU, hV', hx₀U, hΦ'_maps, hΨ'_maps, hL', hR',
    hΦ'_cd, hΨ'_cd, hΦ'_hol, hΨ'_hol, fun x hx ↦ ?_⟩
  have hneg := mem_compl_closure_iff_neg_of_chart hn hU hV hΦUV hΨVU hL hR
    hΦcd.continuousOn hΨcd.continuousOn hchart hx
  change x ∉ closure S ↔ 0 < J (Φ x) ⟨0, hn⟩
  rw [coordZeroFlip_apply_zero, neg_pos]
  exact hneg

end Helpers

section Regularity

/-- Every open Euclidean annulus `ball c R \ closedBall c r` (`0 < r < R`) in `ℝⁿ` (`0 < n`) is a
`C^{2,α}` domain for all `α ≤ 1`. -/
theorem isC2AlphaDomain_ball_sdiff_closedBall {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain hn (ball c R \ closedBall c r) α := by
  have hR : 0 < R := hr.trans hrR
  rw [isC2AlphaDomain_iff]
  refine ⟨isOpen_ball.sdiff isClosed_closedBall, isBounded_ball.subset sdiff_subset, ?_, ?_⟩
  · let x_mid : EuclideanSpace ℝ (Fin n) :=
      c + ((r + R) / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have hdist : dist x_mid c = (r + R) / 2 := by
      rw [dist_eq_norm, show x_mid - c =
        ((r + R) / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) by simp [x_mid]]
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (r + R) / 2),
        PiLp.norm_single, norm_one, mul_one]
    refine ⟨x_mid, ?_, ?_⟩
    · rw [mem_ball, hdist]; linarith
    · rw [mem_closedBall, hdist, not_le]; linarith
  · intro x₀ hx₀
    rw [Metric.frontier_ball_sdiff_closedBall c hr hrR] at hx₀
    rcases hx₀ with hx₀R | hx₀r
    · have hball := (isC2AlphaDomain_iff hn (ball c R) α).mp (isC2AlphaDomain_ball hn c hR hα)
      have hx₀_front : x₀ ∈ frontier (ball c R) := by
        rw [frontier_ball c hR.ne']
        exact hx₀R
      obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, _, hL, hR_inv,
        hΦcd, hΨcd, hΦhol, hΨhol, hchart⟩ := hball.2.2.2 x₀ hx₀_front
      have hx₀W : x₀ ∈ (closedBall c r)ᶜ := by
        rw [mem_compl_iff, mem_closedBall, mem_sphere.mp hx₀R, not_le]
        exact hrR
      exact shrink_c2Alpha_chart hn hU hV isClosed_closedBall.isOpen_compl hx₀U hx₀W
        hΦUV hL hR_inv hΦcd hΨcd hΦhol hΨhol hchart
        fun x hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.2⟩⟩
    · have hball := (isC2AlphaDomain_iff hn (ball c r) α).mp (isC2AlphaDomain_ball hn c hr hα)
      have hx₀_front : x₀ ∈ frontier (ball c r) := by
        rw [frontier_ball c hr.ne']
        exact hx₀r
      obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR_inv,
        hΦcd, hΨcd, hΦhol, hΨhol, hchart⟩ := hball.2.2.2 x₀ hx₀_front
      obtain ⟨U₁, V₁, Φ₁, Ψ₁, K₁, hU₁, hV₁, hx₀U₁, hΦ₁UV, _, hL₁, hR₁,
        hΦ₁cd, hΨ₁cd, hΦ₁hol, hΨ₁hol, hchart₁⟩ :=
        reflect_c2Alpha_chart hn hU hV hx₀U hΦUV hΨVU hL hR_inv hΦcd hΨcd hΦhol hΨhol hchart
      have hchart_compl : ∀ x ∈ U₁, x ∈ (closedBall c r)ᶜ ↔ 0 < Φ₁ x ⟨0, hn⟩ := by
        intro x hx
        simpa only [closure_ball c hr.ne'] using hchart₁ x hx
      have hx₀W : x₀ ∈ ball c R := by
        rw [mem_ball, mem_sphere.mp hx₀r]
        exact hrR
      exact shrink_c2Alpha_chart hn hU₁ hV₁ isOpen_ball hx₀U₁ hx₀W
        hΦ₁UV hL₁ hR₁ hΦ₁cd hΨ₁cd hΦ₁hol hΨ₁hol hchart_compl
        fun x hx ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx.2, h⟩⟩

/-- Every open Euclidean annulus `ball c R \ closedBall c r` (`0 < r < R`) in `ℝⁿ` (`0 < n`) is a
`C^{1,1}` domain. -/
theorem isC11Domain_ball_sdiff_closedBall {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsC11Domain hn (ball c R \ closedBall c r) :=
  (isC2AlphaDomain_ball_sdiff_closedBall hn c hr hrR le_rfl).isC11Domain

end Regularity

section Examples

/-- The planar annulus `ball 0 1 \ closedBall 0 (1 / 3)` in `ℝ²` is a `C^{2,α}` domain for all
`α ≤ 1`. -/
theorem isC2AlphaDomain_unitBall_sdiff_closedBall_third {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain (n := 2) Nat.zero_lt_two
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ closedBall 0 (1 / 3)) α :=
  isC2AlphaDomain_ball_sdiff_closedBall Nat.zero_lt_two 0 (by norm_num) (by norm_num) hα

/-- The planar annulus `ball 0 1 \ closedBall 0 (1 / 3)` in `ℝ²` is a `C^{1,1}` domain. -/
theorem isC11Domain_unitBall_sdiff_closedBall_third :
    IsC11Domain (n := 2) Nat.zero_lt_two
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ closedBall 0 (1 / 3)) :=
  isC11Domain_ball_sdiff_closedBall Nat.zero_lt_two 0 (by norm_num) (by norm_num)

/-- When `R ≤ r`, `ball c R \ closedBall c r` is empty and therefore not a `C^{1,1}` domain. -/
theorem not_isC11Domain_ball_sdiff_closedBall_of_le {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hRr : R ≤ r) :
    ¬ IsC11Domain hn (ball c R \ closedBall c r) := by
  have hempty : ball c R \ closedBall c r = ∅ :=
    sdiff_eq_empty.mpr fun _ hx ↦ mem_closedBall.mpr ((mem_ball.mp hx).le.trans hRr)
  rw [hempty]
  exact not_isC11Domain_empty hn

/-- When `R ≤ r`, `ball c R \ closedBall c r` is empty and therefore not a `C^{2,α}` domain. -/
theorem not_isC2AlphaDomain_ball_sdiff_closedBall_of_le {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hRr : R ≤ r) (α : ℝ≥0) :
    ¬ IsC2AlphaDomain hn (ball c R \ closedBall c r) α :=
  fun h ↦ not_isC11Domain_ball_sdiff_closedBall_of_le hn c hRr h.isC11Domain

/-- A punctured ball `ball c R \ closedBall c 0` (`0 < R`) fails `interior (closure Ω) = Ω` and
is therefore not a `C^{1,1}` domain. -/
theorem not_isC11Domain_ball_sdiff_closedBall_zero {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ¬ IsC11Domain hn (ball c R \ closedBall c 0) := by
  intro hΩ
  have hsub : ball c R ⊆ closure (ball c R \ closedBall c 0) := by
    intro x hx
    by_cases hxc : x = c
    · subst hxc
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (R / 2) (ε / 2)
      have ht_pos : 0 < t := lt_min (half_pos hR) (half_pos hε)
      let y : EuclideanSpace ℝ (Fin n) := x + t • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
      have hdist : dist y x = t := by
        rw [dist_eq_norm, show y - x = t • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) by simp [y]]
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, PiLp.norm_single, norm_one, mul_one]
      refine ⟨y, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball, hdist]
        exact (min_le_left _ _).trans_lt (half_lt_self hR)
      · rw [mem_closedBall, hdist, not_le]
        exact ht_pos
      · rw [dist_comm, hdist]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
    · exact subset_closure ⟨hx, fun h ↦ hxc (by simpa [closedBall_zero] using h)⟩
  have hc_int : c ∈ interior (closure (ball c R \ closedBall c 0)) :=
    interior_maximal hsub isOpen_ball (mem_ball_self hR)
  rw [hΩ.interior_closure_eq] at hc_int
  exact hc_int.2 (mem_closedBall_self le_rfl)

/-- A punctured ball `ball c R \ closedBall c 0` (`0 < R`) is not a `C^{2,α}` domain. -/
theorem not_isC2AlphaDomain_ball_sdiff_closedBall_zero {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) :
    ¬ IsC2AlphaDomain hn (ball c R \ closedBall c 0) α :=
  fun h ↦ not_isC11Domain_ball_sdiff_closedBall_zero hn c hR h.isC11Domain

/-- In dimension `0`, every annulus `ball c R \ closedBall c r` with `0 ≤ r` is empty, even when
`0 < r < R`. -/
theorem ball_sdiff_closedBall_fin_zero_eq_empty
    (c : EuclideanSpace ℝ (Fin 0)) {r : ℝ} (hr : 0 ≤ r) (R : ℝ) :
    ball c R \ closedBall c r = ∅ := by
  ext x
  simp only [mem_sdiff, mem_ball, mem_closedBall, mem_empty_iff_false, iff_false, not_and, not_le]
  intro _
  have hxc : x = c := Subsingleton.elim x c
  rw [hxc, dist_self]
  exact not_lt.mpr hr

end Examples

end EuclideanSpace

end
