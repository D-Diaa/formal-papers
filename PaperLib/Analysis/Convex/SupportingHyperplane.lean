module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Supporting Hyperplanes, Smooth/Singular Boundary Points, and Coordinate Lifting

This module develops supporting hyperplanes and the smooth/singular boundary point dichotomy for
subsets of real normed spaces, together with a first-order sublevel smoothness criterion and
coordinate-lifting tools for product domains.

## Main definitions

- `PaperLib.Set.IsSupportingHyperplane`: supporting hyperplane to a set at a point via a nonzero
  continuous real linear functional and `AffineSubspace ℝ V`.
- `PaperLib.Set.IsSmoothBoundaryPt`: frontier point admitting a unique supporting hyperplane.
- `PaperLib.Set.IsSingularBoundaryPt`: frontier point not admitting a unique supporting hyperplane.

## Main results

- `PaperLib.Set.isSupportingHyperplane_def`, `PaperLib.Set.isSupportingHyperplane_iff`,
  `PaperLib.Set.IsSupportingHyperplane.mem_self`, `PaperLib.Set.IsSupportingHyperplane.nonempty`,
  `PaperLib.Set.isSupportingHyperplane_mk'_ker`, `PaperLib.Set.isSupportingHyperplane_of_subset`:
  basic API for supporting hyperplanes.
- `PaperLib.Set.isSmoothBoundaryPt_def`, `PaperLib.Set.isSmoothBoundaryPt_iff`,
  `PaperLib.Set.isSingularBoundaryPt_def`, `PaperLib.Set.isSingularBoundaryPt_iff`,
  `PaperLib.Set.not_isSmoothBoundaryPt_iff_isSingularBoundaryPt`,
  `PaperLib.Set.exists_isSupportingHyperplane_of_convex`,
  `PaperLib.Set.isSingularBoundaryPt_iff_exists_ne`: smooth vs. singular frontier points,
  Hahn–Banach existence of supporting hyperplanes for convex sets with nonempty interior, and the
  distinct-hyperplanes characterization of singular points.
- `PaperLib.Set.isSupportingHyperplane_eq_of_hasFDerivAt_sublevel`,
  `PaperLib.Set.isSupportingHyperplane_mk'_ker_of_hasFDerivAt_sublevel`,
  `PaperLib.Set.isSmoothBoundaryPt_of_hasFDerivAt_sublevel`: first-order sublevel smoothness
  criterion from a local defining function with nonzero Fréchet derivative.
- `PaperLib.Set.isSupportingHyperplane_of_comp`, `PaperLib.Set.IsSupportingHyperplane.comap`,
  `PaperLib.Set.affineSubspace_ne_of_exists_apply_ne_zero_and_eq_zero`,
  `PaperLib.Set.exists_apply_single_ne_zero_of_isSupportingHyperplane_pair`: pullback/lifting of
  supporting hyperplanes along continuous linear maps and non-vanishing on complementary coordinate
  axes for pairs.
- `PaperLib.Set.isSmoothBoundaryPt_closedBall_two`,
  `PaperLib.Set.isSingularBoundaryPt_unitSquare_corner`: concrete smooth and singular boundary
  point witnesses on `ℝ × ℝ`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 11 & Section 25.
- C. Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002, Chapter 2.
-/

public section

open Filter Set Topology

namespace PaperLib.Set

section HyperplaneAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The affine subspace `AffineSubspace.mk' w (LinearMap.ker l.toLinearMap)` has underlying set
`{x | l x = l w}`. -/
private lemma coe_mk'_ker (l : V →L[ℝ] ℝ) (w : V) :
    ((AffineSubspace.mk' w (LinearMap.ker l.toLinearMap) : AffineSubspace ℝ V) : Set V) =
      {x | l x = l w} := by
  ext x
  simp [AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]

/-- Two hyperplanes `{x | l₁ x = l₁ w}` and `{x | l₂ x = l₂ w}` are distinct whenever some vector
`v` satisfies `l₁ v ≠ 0` and `l₂ v = 0`. -/
theorem affineSubspace_ne_of_exists_apply_ne_zero_and_eq_zero
    {H₁ H₂ : AffineSubspace ℝ V} {l₁ l₂ : V →L[ℝ] ℝ} {w : V}
    (hH₁ : (H₁ : Set V) = {x | l₁ x = l₁ w})
    (hH₂ : (H₂ : Set V) = {x | l₂ x = l₂ w})
    (hv : ∃ v : V, l₁ v ≠ 0 ∧ l₂ v = 0) : H₁ ≠ H₂ := by
  obtain ⟨v, hv₁, hv₂⟩ := hv
  intro hEq
  have hmem : w + v ∈ (H₂ : Set V) := by
    rw [hH₂]
    simp [hv₂]
  rw [← hEq, hH₁] at hmem
  simp [hv₁] at hmem

end HyperplaneAlgebra

section SupportingAndBoundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An affine subspace `H : AffineSubspace ℝ V` is a **supporting hyperplane** to `D : Set V` at
`w : V` if there exists a nonzero continuous `ℝ`-linear functional `l : V →L[ℝ] ℝ` such that
`(H : Set V) = {x | l x = l w}` and `l x ≤ l w` for every `x ∈ D`. -/
@[expose]
def IsSupportingHyperplane (D : Set V) (w : V) (H : AffineSubspace ℝ V) : Prop :=
  ∃ l : V →L[ℝ] ℝ, l ≠ 0 ∧ (H : Set V) = {x | l x = l w} ∧ ∀ x ∈ D, l x ≤ l w

/-- Definitional unfolding of `PaperLib.Set.IsSupportingHyperplane`. -/
theorem isSupportingHyperplane_def (D : Set V) (w : V) (H : AffineSubspace ℝ V) :
    IsSupportingHyperplane D w H =
      ∃ l : V →L[ℝ] ℝ, l ≠ 0 ∧ (H : Set V) = {x | l x = l w} ∧ ∀ x ∈ D, l x ≤ l w :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Set.IsSupportingHyperplane`. -/
@[grind =]
theorem isSupportingHyperplane_iff {D : Set V} {w : V} {H : AffineSubspace ℝ V} :
    IsSupportingHyperplane D w H ↔
      ∃ l : V →L[ℝ] ℝ, l ≠ 0 ∧ (H : Set V) = {x | l x = l w} ∧ ∀ x ∈ D, l x ≤ l w :=
  Iff.rfl

/-- A supporting hyperplane to `D` at `w` contains `w`. -/
theorem IsSupportingHyperplane.mem_self {D : Set V} {w : V} {H : AffineSubspace ℝ V}
    (hH : IsSupportingHyperplane D w H) : w ∈ H := by
  obtain ⟨l, -, hH_eq, -⟩ := hH
  rw [← SetLike.mem_coe, hH_eq]
  rfl

/-- A supporting hyperplane to `D` at `w` is nonempty as a set. -/
theorem IsSupportingHyperplane.nonempty {D : Set V} {w : V} {H : AffineSubspace ℝ V}
    (hH : IsSupportingHyperplane D w H) : (H : Set V).Nonempty :=
  ⟨w, hH.mem_self⟩

/-- For any nonzero continuous `ℝ`-linear functional `l` bounded above by `l w` on `D`, the
affine subspace `AffineSubspace.mk' w (LinearMap.ker l.toLinearMap)` is a supporting hyperplane to
`D` at `w`. -/
theorem isSupportingHyperplane_mk'_ker {D : Set V} {w : V} {l : V →L[ℝ] ℝ}
    (hl : l ≠ 0) (hle : ∀ x ∈ D, l x ≤ l w) :
    IsSupportingHyperplane D w (AffineSubspace.mk' w (LinearMap.ker l.toLinearMap)) :=
  ⟨l, hl, coe_mk'_ker l w, hle⟩

/-- Shrinking the ambient set preserves supporting hyperplanes: if `D₁ ⊆ D₂` and `H` is a
supporting hyperplane to `D₂` at `w`, then `H` is a supporting hyperplane to `D₁` at `w`. -/
theorem isSupportingHyperplane_of_subset {D₁ D₂ : Set V} {w : V} {H : AffineSubspace ℝ V}
    (hsub : D₁ ⊆ D₂) (hH : IsSupportingHyperplane D₂ w H) : IsSupportingHyperplane D₁ w H := by
  obtain ⟨l, hl, hH_eq, hle⟩ := hH
  exact ⟨l, hl, hH_eq, fun x hx ↦ hle x (hsub hx)⟩

/-- A point `w : V` is a **smooth boundary point** of `D : Set V` if `w ∈ frontier D` and `D`
admits a unique supporting hyperplane at `w`. -/
@[expose]
def IsSmoothBoundaryPt (D : Set V) (w : V) : Prop :=
  w ∈ frontier D ∧ ∃! H : AffineSubspace ℝ V, IsSupportingHyperplane D w H

/-- Definitional unfolding of `PaperLib.Set.IsSmoothBoundaryPt`. -/
theorem isSmoothBoundaryPt_def (D : Set V) (w : V) :
    IsSmoothBoundaryPt D w =
      (w ∈ frontier D ∧ ∃! H : AffineSubspace ℝ V, IsSupportingHyperplane D w H) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Set.IsSmoothBoundaryPt`. -/
@[grind =]
theorem isSmoothBoundaryPt_iff {D : Set V} {w : V} :
    IsSmoothBoundaryPt D w ↔
      w ∈ frontier D ∧ ∃! H : AffineSubspace ℝ V, IsSupportingHyperplane D w H :=
  Iff.rfl

/-- A point `w : V` is a **singular boundary point** of `D : Set V` if `w ∈ frontier D` and `D`
does not admit a unique supporting hyperplane at `w`. -/
@[expose]
def IsSingularBoundaryPt (D : Set V) (w : V) : Prop :=
  w ∈ frontier D ∧ ¬ ∃! H : AffineSubspace ℝ V, IsSupportingHyperplane D w H

/-- Definitional unfolding of `PaperLib.Set.IsSingularBoundaryPt`. -/
theorem isSingularBoundaryPt_def (D : Set V) (w : V) :
    IsSingularBoundaryPt D w =
      (w ∈ frontier D ∧ ¬ ∃! H : AffineSubspace ℝ V, IsSupportingHyperplane D w H) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Set.IsSingularBoundaryPt`. -/
@[grind =]
theorem isSingularBoundaryPt_iff {D : Set V} {w : V} :
    IsSingularBoundaryPt D w ↔
      w ∈ frontier D ∧ ¬ ∃! H : AffineSubspace ℝ V, IsSupportingHyperplane D w H :=
  Iff.rfl

/-- On `frontier D`, failing to be a smooth boundary point is equivalent to being a singular
boundary point. -/
theorem not_isSmoothBoundaryPt_iff_isSingularBoundaryPt {D : Set V} {w : V}
    (hw : w ∈ frontier D) : ¬ IsSmoothBoundaryPt D w ↔ IsSingularBoundaryPt D w := by
  simp only [isSmoothBoundaryPt_iff, isSingularBoundaryPt_iff, hw, true_and]

/-- A convex set with nonempty interior admits a supporting hyperplane at every frontier point. -/
theorem exists_isSupportingHyperplane_of_convex {D : Set V} (hD : Convex ℝ D)
    (hDint : (interior D).Nonempty) {w : V} (hw : w ∈ frontier D) :
    ∃ H : AffineSubspace ℝ V, IsSupportingHyperplane D w H := by
  obtain ⟨l, hl, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hD hw.2 hDint
  exact ⟨AffineSubspace.mk' w (LinearMap.ker l.toLinearMap),
    isSupportingHyperplane_mk'_ker hl hle⟩

/-- For a convex set with nonempty interior, a frontier point is singular if and only if it admits
two distinct supporting hyperplanes. -/
theorem isSingularBoundaryPt_iff_exists_ne {D : Set V} (hD : Convex ℝ D)
    (hDint : (interior D).Nonempty) {w : V} :
    IsSingularBoundaryPt D w ↔
      w ∈ frontier D ∧ ∃ H₁ H₂ : AffineSubspace ℝ V,
        IsSupportingHyperplane D w H₁ ∧ IsSupportingHyperplane D w H₂ ∧ H₁ ≠ H₂ := by
  constructor
  · rintro ⟨hw, hnot⟩
    refine ⟨hw, ?_⟩
    obtain ⟨H₁, hH₁⟩ := exists_isSupportingHyperplane_of_convex hD hDint hw
    by_contra hnone
    push Not at hnone
    exact hnot ⟨H₁, hH₁, fun H₂ hH₂ ↦ (hnone H₁ H₂ hH₁ hH₂).symm⟩
  · rintro ⟨hw, H₁, H₂, hH₁, hH₂, hne⟩
    refine ⟨hw, ?_⟩
    rintro ⟨H, -, huniq⟩
    exact hne ((huniq H₁ hH₁).trans (huniq H₂ hH₂).symm)

end SupportingAndBoundary

section SublevelSmoothness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma exists_pos_smul_eq_of_hasFDerivAt_sublevel {D U : Set V} {w : V}
    {g : V → ℝ} {g' l : V →L[ℝ] ℝ}
    (hU : IsOpen U) (hwU : w ∈ U) (hg : HasFDerivAt g g' w) (hg' : g' ≠ 0)
    (hsub : {x ∈ U | g x ≤ g w} ⊆ D) (hl : l ≠ 0) (hle : ∀ x ∈ D, l x ≤ l w) :
    ∃ c : ℝ, 0 < c ∧ l = c • g' := by
  obtain ⟨u₀, hu₀⟩ := DFunLike.ne_iff.mp hg'
  change g' u₀ ≠ 0 at hu₀
  let u : V := (-(g' u₀)⁻¹) • u₀
  have hgu : g' u = -1 := by
    simp [u, map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
  have hmem_D : ∀ (v : V) (hv : g' v = 0) {ε : ℝ} (hε : 0 < ε),
      ∃ δ > 0, ∀ s : ℝ, |s| < δ → w + s • v + (ε * |s|) • u ∈ D := by
    intro v hv ε hε
    let d : ℝ → V := fun s ↦ s • v + (ε * |s|) • u
    let y : ℝ → V := fun s ↦ w + d s
    have hd_cont : Continuous d := by fun_prop
    have hd_zero : d 0 = 0 := by simp [d]
    have hy_tend : Tendsto y (𝓝 0) (𝓝 w) := by
      have h_add : Tendsto (fun s : ℝ ↦ w + d s) (𝓝 0) (𝓝 (w + d 0)) :=
        tendsto_const_nhds.add hd_cont.continuousAt.tendsto
      simpa [y, hd_zero] using h_add
    have hev_U : ∀ᶠ s in 𝓝 (0 : ℝ), y s ∈ U := hy_tend (hU.mem_nhds hwU)
    have ho : (fun s : ℝ ↦ g (y s) - g w - g' (d s)) =o[𝓝 0] d := by
      refine (hg.isLittleO.comp_tendsto hy_tend).congr (fun s ↦ ?_) (fun s ↦ ?_)
      · simp [y]
      · simp [y]
    have hO : d =O[𝓝 0] (id : ℝ → ℝ) := by
      refine Asymptotics.IsBigO.of_bound (‖v‖ + ε * ‖u‖) (Eventually.of_forall fun s ↦ ?_)
      have htri := norm_add_le (s • v) ((ε * |s|) • u)
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε, abs_abs, id_eq] at htri ⊢
      linarith
    have ho_id : (fun s : ℝ ↦ g (y s) - g w + ε * |s|) =o[𝓝 0] (id : ℝ → ℝ) := by
      have hgd : ∀ s : ℝ, g' (d s) = -(ε * |s|) := fun s ↦ by
        simp [d, map_add, map_smul, smul_eq_mul, hv, hgu]
      simpa [hgd, sub_neg_eq_add] using ho.trans_isBigO hO
    have hev_le : ∀ᶠ s in 𝓝 (0 : ℝ), g (y s) ≤ g w := by
      filter_upwards [ho_id.bound (half_pos hε)] with s hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq] at hs
      have h1 := (abs_le.mp hs).2
      have habs : 0 ≤ |s| := abs_nonneg s
      nlinarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev_U.and hev_le)
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    have hys := hball (by simpa [Real.dist_eq] using hs)
    simpa [y, d, add_assoc] using hsub ⟨hys.1, hys.2⟩
  have hker : ∀ v : V, g' v = 0 → l v = 0 := by
    intro v hv
    have hbound : ∀ ε : ℝ, 0 < ε → |l v| ≤ ε * |l u| := by
      intro ε hε
      obtain ⟨δ, hδ, hD⟩ := hmem_D v hv hε
      let s : ℝ := δ / 2
      have hs_pos : 0 < s := half_pos hδ
      have hs_lt : |s| < δ := by
        rw [abs_of_pos hs_pos]
        dsimp only [s]
        linarith
      have hneg_lt : |-s| < δ := by
        simpa [abs_neg] using hs_lt
      have hp := hle _ (hD s hs_lt)
      have hn := hle _ (hD (-s) hneg_lt)
      simp only [map_add, map_smul, smul_eq_mul, abs_neg, abs_of_pos hs_pos] at hp hn
      have hp' : s * l v + ε * s * l u ≤ 0 := by linarith
      have hn' : (-s) * l v + ε * s * l u ≤ 0 := by linarith
      have hp'' : l v ≤ ε * (-l u) := by
        nlinarith [mul_le_mul_of_nonneg_right hp' (inv_pos.mpr hs_pos).le,
          mul_inv_cancel₀ hs_pos.ne']
      have hn'' : -(l v) ≤ ε * (-l u) := by
        nlinarith [mul_le_mul_of_nonneg_right hn' (inv_pos.mpr hs_pos).le,
          mul_inv_cancel₀ hs_pos.ne']
      have hlu_le : -l u ≤ |l u| := neg_le_abs (l u)
      have h1 : l v ≤ ε * |l u| := hp''.trans (mul_le_mul_of_nonneg_left hlu_le hε.le)
      have h2 : -(l v) ≤ ε * |l u| := hn''.trans (mul_le_mul_of_nonneg_left hlu_le hε.le)
      exact abs_le.mpr ⟨by linarith, h1⟩
    by_contra hlv
    have hpos : 0 < |l v| := abs_pos.mpr hlv
    have hε : 0 < |l v| / (2 * (|l u| + 1)) := by positivity
    have hle_b := hbound _ hε
    have hdiv : |l v| / (2 * (|l u| + 1)) * |l u| ≤ |l v| / 2 := by
      have h1 : |l u| ≤ |l u| + 1 := by linarith
      have h2 : |l v| / (2 * (|l u| + 1)) * |l u| ≤
          |l v| / (2 * (|l u| + 1)) * (|l u| + 1) :=
        mul_le_mul_of_nonneg_left h1 hε.le
      have h3 : |l v| / (2 * (|l u| + 1)) * (|l u| + 1) = |l v| / 2 := by
        have hne : |l u| + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    linarith
  have hlu_nonpos : l u ≤ 0 := by
    obtain ⟨δ, hδ, hD⟩ := hmem_D 0 (map_zero g') one_pos
    let s : ℝ := δ / 2
    have hs_pos : 0 < s := half_pos hδ
    have hs_lt : |s| < δ := by
      rw [abs_of_pos hs_pos]
      dsimp only [s]
      linarith
    have hle_u := hle _ (hD s hs_lt)
    simp only [smul_zero, add_zero, one_mul, abs_of_pos hs_pos, map_add, map_smul,
      smul_eq_mul] at hle_u
    nlinarith
  refine ⟨-l u, ?_, ?_⟩
  · have h_eq : l = (-l u) • g' := by
      ext x
      have hx : g' (x + g' x • u) = 0 := by
        simp [map_add, map_smul, smul_eq_mul, hgu]
      have hlx := hker _ hx
      simp only [map_add, map_smul, smul_eq_mul] at hlx
      simp only [smul_apply, smul_eq_mul]
      linarith
    have hc_ne : -l u ≠ 0 := by
      intro hc0
      apply hl
      rw [h_eq, hc0, zero_smul]
    exact lt_of_le_of_ne (neg_nonneg.mpr hlu_nonpos) hc_ne.symm
  · ext x
    have hx : g' (x + g' x • u) = 0 := by
      simp [map_add, map_smul, smul_eq_mul, hgu]
    have hlx := hker _ hx
    simp only [map_add, map_smul, smul_eq_mul] at hlx
    simp only [smul_apply, smul_eq_mul]
    linarith

/-- If `{x ∈ U | g x ≤ g w} ⊆ D` for an open neighborhood `U` of `w` and `g` has nonzero Fréchet
derivative `g'` at `w`, then every supporting hyperplane `H` to `D` at `w` has underlying set
`{x | g' x = g' w}`. -/
theorem isSupportingHyperplane_eq_of_hasFDerivAt_sublevel {D U : Set V} {w : V}
    {g : V → ℝ} {g' : V →L[ℝ] ℝ} {H : AffineSubspace ℝ V}
    (hU : IsOpen U) (hwU : w ∈ U) (hg : HasFDerivAt g g' w) (hg' : g' ≠ 0)
    (hsub : {x ∈ U | g x ≤ g w} ⊆ D) (hH : IsSupportingHyperplane D w H) :
    (H : Set V) = {x | g' x = g' w} := by
  obtain ⟨l, hl, hH_eq, hle⟩ := hH
  obtain ⟨c, hc_pos, rfl⟩ :=
    exists_pos_smul_eq_of_hasFDerivAt_sublevel hU hwU hg hg' hsub hl hle
  rw [hH_eq]
  ext x
  simp [smul_eq_mul, hc_pos.ne']

/-- Under convexity and nonempty interior, if `w ∈ frontier D` lies in an open neighborhood `U`
with `{x ∈ U | g x ≤ g w} ⊆ D` and `HasFDerivAt g g' w` (`g' ≠ 0`), then the hyperplane
`AffineSubspace.mk' w (LinearMap.ker g'.toLinearMap)` supports `D` at `w`. -/
theorem isSupportingHyperplane_mk'_ker_of_hasFDerivAt_sublevel {D U : Set V} {w : V}
    {g : V → ℝ} {g' : V →L[ℝ] ℝ}
    (hD : Convex ℝ D) (hDint : (interior D).Nonempty) (hw : w ∈ frontier D)
    (hU : IsOpen U) (hwU : w ∈ U) (hg : HasFDerivAt g g' w) (hg' : g' ≠ 0)
    (hsub : {x ∈ U | g x ≤ g w} ⊆ D) :
    IsSupportingHyperplane D w (AffineSubspace.mk' w (LinearMap.ker g'.toLinearMap)) := by
  obtain ⟨H, l, hl, -, hle⟩ := exists_isSupportingHyperplane_of_convex hD hDint hw
  obtain ⟨c, hc_pos, rfl⟩ :=
    exists_pos_smul_eq_of_hasFDerivAt_sublevel hU hwU hg hg' hsub hl hle
  refine isSupportingHyperplane_mk'_ker hg' fun x hx ↦ ?_
  have hmul : c * g' x ≤ c * g' w := by simpa [smul_eq_mul] using hle x hx
  exact le_of_mul_le_mul_left hmul hc_pos

/-- **First-order sublevel smoothness criterion**: if `D` is convex with nonempty interior,
`w ∈ frontier D`, `U` is an open neighborhood of `w`, `g : V → ℝ` has nonzero Fréchet derivative
`g'` at `w`, and `{x ∈ U | g x ≤ g w} ⊆ D`, then `w` is a smooth boundary point of `D`. -/
theorem isSmoothBoundaryPt_of_hasFDerivAt_sublevel {D U : Set V} {w : V}
    {g : V → ℝ} {g' : V →L[ℝ] ℝ}
    (hD : Convex ℝ D) (hDint : (interior D).Nonempty) (hw : w ∈ frontier D)
    (hU : IsOpen U) (hwU : w ∈ U) (hg : HasFDerivAt g g' w) (hg' : g' ≠ 0)
    (hsub : {x ∈ U | g x ≤ g w} ⊆ D) :
    IsSmoothBoundaryPt D w := by
  refine ⟨hw, AffineSubspace.mk' w (LinearMap.ker g'.toLinearMap),
    isSupportingHyperplane_mk'_ker_of_hasFDerivAt_sublevel hD hDint hw hU hwU hg hg' hsub,
    fun H hH ↦ ?_⟩
  rw [AffineSubspace.ext_iff, coe_mk'_ker]
  exact isSupportingHyperplane_eq_of_hasFDerivAt_sublevel hU hwU hg hg' hsub hH

end SublevelSmoothness

section Lifting

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pulling back a supporting functional `l : W →L[ℝ] ℝ` along a continuous `ℝ`-linear map
`π : V →L[ℝ] W` produces a supporting hyperplane for any subset `D_V ⊆ π ⁻¹' D_W` at `w`,
provided `l.comp π ≠ 0`. -/
theorem isSupportingHyperplane_of_comp {π : V →L[ℝ] W} {D_V : Set V} {D_W : Set W}
    {w : V} {l : W →L[ℝ] ℝ} (hsub : D_V ⊆ π ⁻¹' D_W)
    (hle : ∀ y ∈ D_W, l y ≤ l (π w)) (hcomp : l.comp π ≠ 0) :
    IsSupportingHyperplane D_V w (AffineSubspace.mk' w (LinearMap.ker (l.comp π).toLinearMap)) :=
  isSupportingHyperplane_mk'_ker hcomp fun x hx ↦ hle (π x) (hsub hx)

/-- Pulling back a supporting hyperplane `H` to `D_W` at `π w` along a continuous `ℝ`-linear map
`π : V →L[ℝ] W` with dense range produces the supporting hyperplane
`H.comap π.toLinearMap.toAffineMap` to any `D_V ⊆ π ⁻¹' D_W` at `w`. -/
theorem IsSupportingHyperplane.comap {π : V →L[ℝ] W} {D_V : Set V} {D_W : Set W}
    {w : V} {H : AffineSubspace ℝ W} (hsub : D_V ⊆ π ⁻¹' D_W)
    (hH : IsSupportingHyperplane D_W (π w) H) (hπ : DenseRange π) :
    IsSupportingHyperplane D_V w (H.comap π.toLinearMap.toAffineMap) := by
  obtain ⟨l, hl, hH_eq, hle⟩ := hH
  have hcomp : l.comp π ≠ 0 := fun hzero ↦ hl <| by
    ext y
    exact congrFun (hπ.equalizer l.continuous continuous_zero
      (by ext x; simpa using DFunLike.congr_fun hzero x)) y
  refine ⟨l.comp π, hcomp, ?_, fun x hx ↦ hle (π x) (hsub hx)⟩
  ext x
  simp [hH_eq]

end Lifting

section PairLifting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `D ⊆ Fin 2 → E` contains all constant unimodular pairs `fun _ ↦ u` (`‖u‖ = 1`), and
`l : (Fin 2 → E) →L[ℝ] ℝ` is a nonzero functional attaining its supremum on `D` at `α`, then
whenever `‖α i‖ < 1` and `i ≠ j`, there exists `z : E` with `l (Pi.single j z) ≠ 0`. -/
theorem exists_apply_single_ne_zero_of_isSupportingHyperplane_pair
    {D : Set (Fin 2 → E)} {l : (Fin 2 → E) →L[ℝ] ℝ} {α : Fin 2 → E}
    (hdiag : ∀ u : E, ‖u‖ = 1 → (fun _ : Fin 2 ↦ u) ∈ D)
    (hl : l ≠ 0) (hle : ∀ x ∈ D, l x ≤ l α)
    {i j : Fin 2} (hij : i ≠ j) (hi : ‖α i‖ < 1) :
    ∃ z : E, l (Pi.single j z) ≠ 0 := by
  classical
  by_contra hzero
  push Not at hzero
  have hdecomp : ∀ x : Fin 2 → E, x = Pi.single i (x i) + Pi.single j (x j) := by
    intro x
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij ⊢
  have hl_eq : ∀ x : Fin 2 → E, l x = l (Pi.single i (x i)) := fun x ↦ by
    conv_lhs => rw [hdecomp x]
    rw [map_add, hzero (x j), add_zero]
  let φ : E →ₗ[ℝ] ℝ := l.toLinearMap.comp (LinearMap.single ℝ (fun _ : Fin 2 ↦ E) i)
  have hφ_apply : ∀ z : E, φ z = l (Pi.single i z) := fun z ↦ rfl
  have hφ_ne : φ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hl
    change l x₀ ≠ 0 at hx₀
    intro hφ0
    apply hx₀
    rw [hl_eq x₀, ← hφ_apply, hφ0]
    rfl
  obtain ⟨u, hu_norm, hu_lt⟩ : ∃ u : E, ‖u‖ = 1 ∧ φ (α i) < φ u := by
    by_cases hα : φ (α i) ≤ 0
    · obtain ⟨w₀, hw₀⟩ := DFunLike.ne_iff.mp hφ_ne
      change φ w₀ ≠ 0 at hw₀
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0
        apply hw₀
        rw [h0, map_zero]
      have hw₀_norm : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀_ne
      let u₁ : E := ‖w₀‖⁻¹ • w₀
      have hu₁_norm : ‖u₁‖ = 1 := by
        simp [u₁, norm_smul, inv_mul_cancel₀ hw₀_norm]
      have hu₁_ne : φ u₁ ≠ 0 := by
        simp [u₁, map_smul, smul_eq_mul, hw₀_norm, hw₀]
      rcases lt_or_gt_of_ne hu₁_ne with hneg | hpos
      · refine ⟨-u₁, by simpa using hu₁_norm, ?_⟩
        rw [map_neg]
        linarith
      · exact ⟨u₁, hu₁_norm, lt_of_le_of_lt hα hpos⟩
    · push Not at hα
      have hα_ne : α i ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hα
        exact lt_irrefl 0 hα
      have hα_pos : 0 < ‖α i‖ := norm_pos_iff.mpr hα_ne
      refine ⟨‖α i‖⁻¹ • α i, by simp [norm_smul, inv_mul_cancel₀ hα_pos.ne'], ?_⟩
      rw [map_smul, smul_eq_mul]
      have hinv : 1 < ‖α i‖⁻¹ := (one_lt_inv₀ hα_pos).mpr hi
      linarith [mul_lt_mul_of_pos_right hinv hα, one_mul (φ (α i))]
  have hmem : (fun _ : Fin 2 ↦ u) ∈ D := hdiag u hu_norm
  have hle_u := hle (fun _ : Fin 2 ↦ u) hmem
  rw [hl_eq (fun _ : Fin 2 ↦ u), hl_eq α, ← hφ_apply, ← hφ_apply] at hle_u
  exact (lt_of_lt_of_le hu_lt hle_u).false

end PairLifting

section Witnesses

/-- In `ℝ × ℝ` (with the `max` norm), `(1, 0)` is a smooth boundary point of
`Metric.closedBall (0 : ℝ × ℝ) 1`. -/
theorem isSmoothBoundaryPt_closedBall_two :
    IsSmoothBoundaryPt (Metric.closedBall (0 : ℝ × ℝ) 1) ((1 : ℝ), (0 : ℝ)) := by
  let D : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) 1
  let w : ℝ × ℝ := (1, 0)
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | -1 < p.1 ∧ -1 < p.2 ∧ p.2 < 1}
  have hD : Convex ℝ D := convex_closedBall (0 : ℝ × ℝ) 1
  have hDint : (interior D).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [interior_closedBall (0 : ℝ × ℝ) one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  have hw : w ∈ frontier D := by
    rw [frontier_closedBall (0 : ℝ × ℝ) one_ne_zero, mem_sphere_zero_iff_norm, Prod.norm_def]
    norm_num [w]
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hwU : w ∈ U := by norm_num [U, w]
  have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hg' : ContinuousLinearMap.fst ℝ ℝ ℝ ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 ((1 : ℝ), (0 : ℝ))
    simp at h1
  have hsub : {p ∈ U | p.1 ≤ w.1} ⊆ D := by
    rintro p ⟨⟨hp1_gt, hp2_gt, hp2_lt⟩, hp1_le⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith [hp1_le]
  exact isSmoothBoundaryPt_of_hasFDerivAt_sublevel hD hDint hw hU hwU hg hg' hsub

/-- The corner `(1, 1)` is a singular boundary point of the unit square
`{p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1}`. -/
theorem isSingularBoundaryPt_unitSquare_corner :
    IsSingularBoundaryPt {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1} ((1 : ℝ), (1 : ℝ)) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1}
  have hS_eq : S = Metric.closedBall (0 : ℝ × ℝ) 1 := by
    ext p
    simp [S, Prod.norm_def, max_le_iff]
  have hS : Convex ℝ S := by
    rw [hS_eq]
    exact convex_closedBall (0 : ℝ × ℝ) 1
  have hSint : (interior S).Nonempty := by
    rw [hS_eq, interior_closedBall (0 : ℝ × ℝ) one_ne_zero]
    exact ⟨(0, 0), Metric.mem_ball_self zero_lt_one⟩
  have hw : ((1 : ℝ), (1 : ℝ)) ∈ frontier S := by
    rw [hS_eq, frontier_closedBall (0 : ℝ × ℝ) one_ne_zero,
      mem_sphere_zero_iff_norm, Prod.norm_def]
    norm_num
  let l₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let l₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hl₁ : l₁ ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 ((1 : ℝ), (0 : ℝ))
    simp [l₁] at h1
  have hl₂ : l₂ ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 ((0 : ℝ), (1 : ℝ))
    simp [l₂] at h1
  let H₁ : AffineSubspace ℝ (ℝ × ℝ) := AffineSubspace.mk' (1, 1) (LinearMap.ker l₁.toLinearMap)
  let H₂ : AffineSubspace ℝ (ℝ × ℝ) := AffineSubspace.mk' (1, 1) (LinearMap.ker l₂.toLinearMap)
  have hH₁ : IsSupportingHyperplane S (1, 1) H₁ :=
    isSupportingHyperplane_mk'_ker hl₁ fun p hp ↦ (abs_le.mp hp.1).2
  have hH₂ : IsSupportingHyperplane S (1, 1) H₂ :=
    isSupportingHyperplane_mk'_ker hl₂ fun p hp ↦ (abs_le.mp hp.2).2
  have hne : H₁ ≠ H₂ :=
    affineSubspace_ne_of_exists_apply_ne_zero_and_eq_zero
      (coe_mk'_ker l₁ (1, 1)) (coe_mk'_ker l₂ (1, 1)) ⟨(1, 0), by simp [l₁, l₂]⟩
  exact (isSingularBoundaryPt_iff_exists_ne hS hSint).mpr ⟨hw, H₁, H₂, hH₁, hH₂, hne⟩

end Witnesses

end PaperLib.Set
