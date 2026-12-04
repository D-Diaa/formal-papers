/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

import Mathlib.Analysis.Calculus.LHopital
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Tangential Boundary Calculus and Almost-Everywhere Second-Order Boundary Geometry

Boundary `C¹` and `C^{1,1}` regularity (`HasC1BoundaryData`, `HasC11BoundaryData`), global
`C^{1,1}` extensions (`exists_global_c11_extension`), the extension-independent tangential gradient
`tangentialGrad` (orthogonality to `c1OutwardNormal`, continuity on `C¹` domains, and Lipschitz
continuity on `C^{1,1}` domains), and almost-everywhere second-order boundary geometry for bounded
`C^{1,1}` domains (`exists_secondOrder_boundary_geometry_ae`,
`IsUniformlyConvexC11Domain.exists_secondOrder_boundary_geometry_ae`).

## Main declarations

* `TauCeti.PDE.HasC1BoundaryData`, `TauCeti.PDE.HasC11BoundaryData`,
  `TauCeti.PDE.HasC11BoundaryData.hasC1BoundaryData`,
  `TauCeti.PDE.hasC11BoundaryData_continuousLinearMap`,
  `TauCeti.PDE.continuousOn_of_hasC1BoundaryData`,
  `TauCeti.PDE.hasC1BoundaryData_const`,
  `TauCeti.PDE.hasC1BoundaryData_add`,
  `TauCeti.PDE.hasC1BoundaryData_smul`,
  `TauCeti.PDE.not_hasC1BoundaryData_indicator_halfSpace`
* `TauCeti.PDE.exists_global_c11_extension`
* `TauCeti.PDE.tangentialGrad`, `TauCeti.PDE.tangentialGrad_eq_of_extension`,
  `TauCeti.PDE.inner_tangentialGrad_c1OutwardNormal`,
  `TauCeti.PDE.continuousOn_tangentialGrad`,
  `TauCeti.PDE.exists_lipschitzOnWith_tangentialGrad`
* `TauCeti.PDE.exists_secondOrder_boundary_geometry_ae`,
  `TauCeti.PDE.IsUniformlyConvexC11Domain.exists_secondOrder_boundary_geometry_ae`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Boundary `C¹` / `C^{1,1}` data, global extensions, and tangential gradient -/

section BoundaryData

variable {n : ℕ}

/-- A function `φ : ℝⁿ → ℝ` has `C¹` boundary data on `frontier Ω` if it agrees on
`frontier Ω` with a `C¹` function `φExt` on an open neighborhood `U ⊇ frontier Ω`. -/
def HasC1BoundaryData (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ frontier Ω ⊆ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω)

/-- Unfolding equality for `TauCeti.PDE.HasC1BoundaryData`. -/
theorem hasC1BoundaryData_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasC1BoundaryData Ω φ =
      (∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U ∧ frontier Ω ⊆ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω)) := by
  rw [HasC1BoundaryData]

@[simp, grind =]
theorem hasC1BoundaryData_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasC1BoundaryData Ω φ ↔
      ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U ∧ frontier Ω ⊆ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω) :=
  Iff.rfl

/-- A function `φ : ℝⁿ → ℝ` has `C^{1,1}` boundary data on `frontier Ω` if it agrees on
`frontier Ω` with a `C¹` function `φExt` on an open `U ⊇ frontier Ω` with Lipschitz `fderiv`. -/
def HasC11BoundaryData (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ frontier Ω ⊆ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω) ∧
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ φExt) U

/-- Unfolding equality for `TauCeti.PDE.HasC11BoundaryData`. -/
theorem hasC11BoundaryData_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasC11BoundaryData Ω φ =
      (∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U ∧ frontier Ω ⊆ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω) ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ φExt) U) := by
  rw [HasC11BoundaryData]

@[simp, grind =]
theorem hasC11BoundaryData_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasC11BoundaryData Ω φ ↔
      ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U ∧ frontier Ω ⊆ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω) ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ φExt) U :=
  Iff.rfl

/-- Every `C^{1,1}` boundary datum is in particular a `C¹` boundary datum. -/
theorem HasC11BoundaryData.hasC1BoundaryData {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : HasC11BoundaryData Ω φ) :
    HasC1BoundaryData Ω φ := by
  obtain ⟨U, φExt, hU, hfU, hcd, heq, _⟩ := (hasC11BoundaryData_iff Ω φ).mp hφ
  exact (hasC1BoundaryData_iff Ω φ).mpr ⟨U, φExt, hU, hfU, hcd, heq⟩

/-- Every continuous linear functional on `ℝⁿ` has `C^{1,1}` boundary data on any `Ω`. -/
theorem hasC11BoundaryData_continuousLinearMap (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : HasC11BoundaryData Ω L := by
  rw [hasC11BoundaryData_iff]
  exact ⟨univ, L, isOpen_univ, subset_univ _, L.contDiff.contDiffOn, eqOn_refl _ _, 0,
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp [L.fderiv]⟩

/-- Every function with `C¹` boundary data on `Ω` is continuous on `frontier Ω`. -/
theorem continuousOn_of_hasC1BoundaryData {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : HasC1BoundaryData Ω φ) :
    ContinuousOn φ (frontier Ω) := by
  obtain ⟨U, φExt, _, hfU, hcd, heq⟩ := (hasC1BoundaryData_iff _ _).mp hφ
  exact (hcd.continuousOn.mono hfU).congr fun x hx ↦ (heq hx).symm

/-- Constant functions have `C¹` boundary data on any set. -/
theorem hasC1BoundaryData_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) :
    HasC1BoundaryData Ω (fun _ ↦ c) := by
  rw [hasC1BoundaryData_iff]
  exact ⟨univ, fun _ ↦ c, isOpen_univ, subset_univ _, contDiffOn_const, eqOn_refl _ _⟩

/-- Sums of `C¹` boundary data are `C¹` boundary data. -/
theorem hasC1BoundaryData_add {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : HasC1BoundaryData Ω φ) (hψ : HasC1BoundaryData Ω ψ) :
    HasC1BoundaryData Ω (φ + ψ) := by
  obtain ⟨U₁, φExt, hU₁, hfU₁, hcd₁, heq₁⟩ := (hasC1BoundaryData_iff _ _).mp hφ
  obtain ⟨U₂, ψExt, hU₂, hfU₂, hcd₂, heq₂⟩ := (hasC1BoundaryData_iff _ _).mp hψ
  rw [hasC1BoundaryData_iff]
  refine ⟨U₁ ∩ U₂, φExt + ψExt, hU₁.inter hU₂, subset_inter hfU₁ hfU₂,
    (hcd₁.mono inter_subset_left).add (hcd₂.mono inter_subset_right), fun x hx ↦ ?_⟩
  simp [heq₁ hx, heq₂ hx]

/-- Scalar multiples of `C¹` boundary data are `C¹` boundary data. -/
theorem hasC1BoundaryData_smul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : HasC1BoundaryData Ω φ) :
    HasC1BoundaryData Ω (c • φ) := by
  obtain ⟨U, φExt, hU, hfU, hcd, heq⟩ := (hasC1BoundaryData_iff _ _).mp hφ
  rw [hasC1BoundaryData_iff]
  refine ⟨U, c • φExt, hU, hfU, contDiffOn_const.smul hcd, fun x hx ↦ ?_⟩
  simp [heq hx]

/-- Negative witness: the indicator of `{x ∈ ℝ² | 0 < x₀}` fails `HasC1BoundaryData` on
`ball 0 1`. -/
theorem not_hasC1BoundaryData_indicator_halfSpace :
    ¬ HasC1BoundaryData (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}.indicator 1) := by
  rw [hasC1BoundaryData_iff]; rintro ⟨U, φExt, _, hfU, hcd, heq⟩
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := {x | 0 < x 0}.indicator 1
  have hcont : ContinuousOn φ (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    (hcd.continuousOn.mono hfU).congr heq.symm
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ WithLp.toLp 2 ![Real.sin θ, Real.cos θ]
  have hc_cont : Continuous c := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hc_mem : ∀ θ : ℝ, c θ ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun θ ↦ by
    rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right]
    have hsq : ‖c θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact Real.sin_sq_add_cos_sq θ
    nlinarith [norm_nonneg (c θ)]
  have hca : ContinuousAt (φ ∘ c) 0 :=
    (hcont.comp_continuous hc_cont hc_mem).continuousAt
  have hc0 : (φ ∘ c) 0 = 0 := by
    change {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}.indicator 1 (c 0) = 0
    exact indicator_of_notMem (by simp [c]) _
  have htend : Tendsto (φ ∘ c) (𝓝[>] 0) (𝓝 0) := by
    rw [show 𝓝 (0 : ℝ) = 𝓝 ((φ ∘ c) 0) by rw [hc0]]
    exact hca.tendsto.mono_left nhdsWithin_le_nhds
  have hev1 : (φ ∘ c) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    change {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c θ) = 1
    have hpos : c θ ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} := by
      change 0 < (c θ) 0
      simpa [c] using Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    simp [indicator_of_mem hpos]
  exact zero_ne_one (tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev1.symm))

private lemma lipschitzOnWith_congr {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {K : ℝ≥0} {f g : α → β} {s : Set α} (hf : LipschitzOnWith K f s) (heq : EqOn g f s) :
    LipschitzOnWith K g s := fun x hx y hy ↦ by rw [heq hx, heq hy]; exact hf hx hy

private lemma lipschitzWith_of_hasCompactSupport_subset_open {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} {W : Set E} {K : ℝ≥0} (hW : IsOpen W) (hcpt : HasCompactSupport g)
    (hsupp : tsupport g ⊆ W) (hgW : LipschitzOnWith K g W)
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) : ∃ K' : ℝ≥0, LipschitzWith K' g := by
  obtain ⟨r, hr_pos, hr_sub⟩ := hcpt.isCompact.exists_thickening_subset_open hW hsupp
  have hr_sep : ∀ x ∈ tsupport g, ∀ y ∉ W, r ≤ dist x y := fun x hx y hy ↦
    not_lt.mp fun hlt ↦ hy (hr_sub (mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩))
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  let L : ℝ := max (K : ℝ) (2 * M / r)
  have hbd : ∀ a ∈ tsupport g, ∀ b ∉ W, ‖g a‖ ≤ L * dist a b := fun a ha b hb ↦ by
    calc ‖g a‖ ≤ 2 * M := by linarith [hM a]
      _ = (2 * M / r) * r := by field_simp [hr_pos.ne']
      _ ≤ (2 * M / r) * dist a b := mul_le_mul_of_nonneg_left (hr_sep a ha b hb) (by positivity)
      _ ≤ L * dist a b := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  refine ⟨L.toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal L (le_max_of_le_left K.coe_nonneg)]
  by_cases hxW : x ∈ W
  · by_cases hyW : y ∈ W
    · exact (hgW.dist_le_mul x hxW y hyW).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · by_cases hxs : x ∈ tsupport g
      · rw [image_eq_zero_of_notMem_tsupport fun hys ↦ hyW (hsupp hys), dist_zero_right]
        exact hbd x hxs y hyW
      · rw [image_eq_zero_of_notMem_tsupport hxs,
          image_eq_zero_of_notMem_tsupport fun hys ↦ hyW (hsupp hys), dist_self]; positivity
  · by_cases hys : y ∈ tsupport g
    · rw [image_eq_zero_of_notMem_tsupport fun hxs ↦ hxW (hsupp hxs), dist_zero_left, dist_comm]
      exact hbd y hys x hxW
    · rw [image_eq_zero_of_notMem_tsupport fun hxs ↦ hxW (hsupp hxs),
        image_eq_zero_of_notMem_tsupport hys, dist_self]; positivity

private lemma lipschitzOnWith_smul_clm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} {a : E → ℝ} {b : E → F} {Ka Kb : ℝ≥0} {Ma Mb : ℝ}
    (ha : LipschitzOnWith Ka a s) (hb : LipschitzOnWith Kb b s)
    (hMa : ∀ x ∈ s, ‖a x‖ ≤ Ma) (hMb : ∀ x ∈ s, ‖b x‖ ≤ Mb) :
    LipschitzOnWith ((Ka : ℝ) * max Mb 0 + max Ma 0 * (Kb : ℝ)).toNNReal
      (fun x ↦ a x • b x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm,
    show a x • b x - a y • b y = (a x - a y) • b x + a y • (b x - b y) by
      rw [sub_smul, smul_sub]; abel]
  have ht1 : ‖(a x - a y) • b x‖ ≤ (Ka : ℝ) * max Mb 0 * dist x y := by
    rw [norm_smul]
    calc ‖a x - a y‖ * ‖b x‖ ≤ ((Ka : ℝ) * dist x y) * max Mb 0 := by
          gcongr
          · rw [← dist_eq_norm]; exact ha.dist_le_mul x hx y hy
          · exact (hMb x hx).trans (le_max_left _ _)
      _ = (Ka : ℝ) * max Mb 0 * dist x y := by ring
  have ht2 : ‖a y • (b x - b y)‖ ≤ max Ma 0 * (Kb : ℝ) * dist x y := by
    rw [norm_smul]
    calc ‖a y‖ * ‖b x - b y‖ ≤ max Ma 0 * ((Kb : ℝ) * dist x y) := by
          gcongr
          · exact (hMa y hy).trans (le_max_left _ _)
          · rw [← dist_eq_norm]; exact hb.dist_le_mul x hx y hy
      _ = max Ma 0 * (Kb : ℝ) * dist x y := by ring
  calc _ ≤ (Ka : ℝ) * max Mb 0 * dist x y + max Ma 0 * (Kb : ℝ) * dist x y :=
        (norm_add_le _ _).trans (add_le_add ht1 ht2)
    _ = ((Ka : ℝ) * max Mb 0 + max Ma 0 * (Kb : ℝ)) * dist x y := by ring

/-- Global `C^{1,1}` extension from `HasC11BoundaryData` for any bounded domain `Ω ⊆ ℝⁿ`. -/
theorem exists_global_c11_extension {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded Ω) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : HasC11BoundaryData Ω φ) :
    ∃ φTilde : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φTilde ∧
      (∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ φTilde)) ∧ EqOn φTilde φ (frontier Ω) := by
  obtain ⟨U, φExt, hU, hfU, hcd, heq, K₀, hlip₀⟩ := (hasC11BoundaryData_iff Ω φ).mp hφ
  have hK_cpt := hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨χ, hχ_s, _, hχ_one, hχ_cpt, hχ_ts⟩ := hK_cpt.exists_contDiff_cutoff hU hfU
  obtain ⟨L, hL_cpt, _, htsL, hLU⟩ := exists_compact_closed_between hχ_cpt.isCompact hU hχ_ts
  let W : Set (EuclideanSpace ℝ (Fin n)) := interior L
  have hWU : W ⊆ U := interior_subset.trans hLU
  have hχ1 : ContDiff ℝ 1 χ := hχ_s.of_le (by simp)
  let φTilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x • φExt x
  have hφT_cd : ContDiff ℝ 1 φTilde :=
    hcd.contDiff_smul_of_tsupport_subset hU hχ1.contDiffOn hχ_ts
  have hsupp_fd : tsupport (fderiv ℝ φTilde) ⊆ tsupport χ :=
    closure_minimal (fun x hx ↦ by
      rw [Function.mem_support] at hx; by_contra hxχ
      have h0 : φTilde =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hxχ).mono fun y hy ↦ by simp [φTilde, hy]
      exact hx (by rw [h0.fderiv_eq]; simp)) (isClosed_tsupport χ)
  have hfd_cpt : HasCompactSupport (fderiv ℝ φTilde) :=
    HasCompactSupport.of_support_subset_isCompact hχ_cpt.isCompact
      ((subset_tsupport _).trans hsupp_fd)
  obtain ⟨η, hη_s, _, hη_one, hη_cpt, hη_ts⟩ := hL_cpt.exists_contDiff_cutoff hU hLU
  have hηφ_cd : ContDiff ℝ 1 (fun x ↦ η x • φExt x) :=
    hcd.contDiff_smul_of_tsupport_subset hU (hη_s.of_le (by simp)).contDiffOn hη_ts
  have hηφ_cpt : HasCompactSupport (fun x ↦ η x • φExt x) :=
    HasCompactSupport.of_support_subset_isCompact hη_cpt.isCompact fun x hx ↦
      subset_tsupport η fun h0 ↦ hx (by simp [h0])
  obtain ⟨Kφ, hKφ⟩ := hηφ_cd.lipschitzWith_of_hasCompactSupport hηφ_cpt one_ne_zero
  have hφExt_lipW : LipschitzOnWith Kφ φExt W := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    have hx1 : η x = 1 := interior_subset (hη_one (interior_subset hx))
    have hy1 : η y = 1 := interior_subset (hη_one (interior_subset hy))
    simpa [hx1, hy1] using hKφ.dist_le_mul x y
  obtain ⟨M₀, hM₀⟩ := hL_cpt.exists_bound_of_continuousOn (hcd.continuousOn.mono hLU)
  obtain ⟨M₁, hM₁⟩ := hL_cpt.exists_bound_of_continuousOn
    ((hcd.continuousOn_fderiv_of_isOpen hU le_rfl).mono hLU)
  obtain ⟨Mχ, hMχ⟩ := hχ1.continuous.bounded_above_of_compact_support hχ_cpt
  have hdχ_cd : ContDiff ℝ 1 (fderiv ℝ χ) := hχ_s.fderiv_right (by simp)
  have hdχ_cpt : HasCompactSupport (fderiv ℝ χ) := hχ_cpt.fderiv ℝ
  obtain ⟨Mdχ, hMdχ⟩ := hdχ_cd.continuous.bounded_above_of_compact_support hdχ_cpt
  obtain ⟨Kχ, hKχ⟩ := hχ1.lipschitzWith_of_hasCompactSupport hχ_cpt one_ne_zero
  obtain ⟨Kdχ, hKdχ⟩ := hdχ_cd.lipschitzWith_of_hasCompactSupport hdχ_cpt one_ne_zero
  obtain ⟨MdφT, hMdφT⟩ := (hφT_cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    hfd_cpt
  have hfd_W : EqOn (fderiv ℝ φTilde) (fun x ↦ χ x • fderiv ℝ φExt x + φExt x • fderiv ℝ χ x) W :=
    fun x hx ↦ by
      have hd : HasFDerivAt φTilde
          (χ x • fderiv ℝ φExt x + (fderiv ℝ χ x).smulRight (φExt x)) x :=
        (hχ1.differentiable one_ne_zero x).hasFDerivAt.smul
          ((hcd.contDiffAt (hU.mem_nhds (hWU hx))).differentiableAt one_ne_zero).hasFDerivAt
      rw [hd.fderiv]; ext v; simp [mul_comm]
  have hlip1 := lipschitzOnWith_smul_clm hKχ.lipschitzOnWith (hlip₀.mono hWU)
    (fun x _ ↦ hMχ x) (fun x hx ↦ hM₁ x (interior_subset hx))
  have hlip2 := lipschitzOnWith_smul_clm hφExt_lipW hKdχ.lipschitzOnWith
    (fun x hx ↦ hM₀ x (interior_subset hx)) (fun x _ ↦ hMdχ x)
  exact ⟨φTilde, hφT_cd, lipschitzWith_of_hasCompactSupport_subset_open isOpen_interior hfd_cpt
    (hsupp_fd.trans htsL) (lipschitzOnWith_congr (hlip1.add hlip2) hfd_W) hMdφT, fun x hx ↦ by
      have h1 : χ x = 1 := interior_subset (hχ_one hx); simp [φTilde, h1, heq hx]⟩

/-- Tangential gradient `∇_τ φ : ℝⁿ → ℝⁿ` on `frontier Ω` (`n ≥ 1`), defined via any local `C¹`
extension `φExt` around `x ∈ frontier Ω`, and `0` outside `frontier Ω`. -/
def tangentialGrad (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : x ∈ frontier Ω ∧
      ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω ∩ U) then
    ∇ h.2.choose_spec.choose x -
      ⟪∇ h.2.choose_spec.choose x, c1OutwardNormal hn Ω x⟫_ℝ • c1OutwardNormal hn Ω x
  else 0

/-- Unfolding equality for `TauCeti.PDE.tangentialGrad`. -/
theorem tangentialGrad_def (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGrad hn Ω φ x = by
      classical
      exact if h : x ∈ frontier Ω ∧
          ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω ∩ U) then
        ∇ h.2.choose_spec.choose x -
          ⟪∇ h.2.choose_spec.choose x, c1OutwardNormal hn Ω x⟫_ℝ • c1OutwardNormal hn Ω x
      else 0 := by
  rw [tangentialGrad]

@[simp, grind =]
theorem tangentialGrad_of_notMem_frontier (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) :
    tangentialGrad hn Ω φ x = 0 := by
  rw [tangentialGrad]; exact dite_eq_right_of_eq_false (eq_false fun h ↦ hx h.1)

private lemma tangential_proj_unique_of_c1Domain {hn : 0 < n}
    {Ω U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω)
    {φ φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    (hU₁ : IsOpen U₁) (hx₁ : x ∈ U₁) (hcd₁ : ContDiffOn ℝ 1 φ₁ U₁)
    (heq₁ : EqOn φ₁ φ (frontier Ω ∩ U₁))
    (hU₂ : IsOpen U₂) (hx₂ : x ∈ U₂) (hcd₂ : ContDiffOn ℝ 1 φ₂ U₂)
    (heq₂ : EqOn φ₂ φ (frontier Ω ∩ U₂)) :
    ∇ φ₁ x - ⟪∇ φ₁ x, c1OutwardNormal hn Ω x⟫_ℝ • c1OutwardNormal hn Ω x =
      ∇ φ₂ x - ⟪∇ φ₂ x, c1OutwardNormal hn Ω x⟫_ℝ • c1OutwardNormal hn Ω x := by
  set ν := c1OutwardNormal hn Ω x
  have hν_n : ‖ν‖ = 1 := norm_c1OutwardNormal hΩ hx
  let w := (∇ φ₁ x - ⟪∇ φ₁ x, ν⟫_ℝ • ν) - (∇ φ₂ x - ⟪∇ φ₂ x, ν⟫_ℝ • ν)
  have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_n]; ring
  obtain ⟨γ, hγ0, hγd, hγf⟩ := exists_c1_boundary_curve hΩ hx hw_orth
  have hf₁ : HasFDerivAt φ₁ (fderiv ℝ φ₁ x) (γ 0) := by
    rw [hγ0]; exact ((hcd₁.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt one_ne_zero).hasFDerivAt
  have hf₂ : HasFDerivAt φ₂ (fderiv ℝ φ₂ x) (γ 0) := by
    rw [hγ0]; exact ((hcd₂.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt one_ne_zero).hasFDerivAt
  have hd₁ : HasDerivAt (φ₁ ∘ γ) ⟪∇ φ₁ x, w⟫_ℝ 0 :=
    (hf₁.comp_hasDerivAt 0 hγd).congr_deriv (by rw [← inner_gradient_left])
  have hd₂ : HasDerivAt (φ₂ ∘ γ) ⟪∇ φ₂ x, w⟫_ℝ 0 :=
    (hf₂.comp_hasDerivAt 0 hγd).congr_deriv (by rw [← inner_gradient_left])
  have hev : (φ₂ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (φ₁ ∘ γ) := by
    filter_upwards [hγf, hγd.continuousAt.preimage_mem_nhds
      (by rw [hγ0]; exact (hU₁.inter hU₂).mem_nhds ⟨hx₁, hx₂⟩)] with t htf htU
    exact (heq₂ ⟨htf, htU.2⟩).trans (heq₁ ⟨htf, htU.1⟩).symm
  have hgrad_orth : ⟪∇ φ₁ x - ∇ φ₂ x, w⟫_ℝ = 0 := by
    rw [inner_sub_left, sub_eq_zero]; exact (hd₁.congr_of_eventuallyEq hev).unique hd₂
  have hw_eq : w = (∇ φ₁ x - ∇ φ₂ x) - (⟪∇ φ₁ x, ν⟫_ℝ - ⟪∇ φ₂ x, ν⟫_ℝ) • ν := by
    simp [w, sub_smul]; abel
  have hw0 : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; nth_rw 1 [hw_eq]
    have hνw : ⟪ν, w⟫_ℝ = 0 := by rwa [real_inner_comm]
    rw [inner_sub_left, real_inner_smul_left, hgrad_orth, hνw]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))

/-- Extension-independence of `tangentialGrad` on any `C¹` domain. -/
theorem tangentialGrad_eq_of_extension {hn : 0 < n} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) {φ φExt : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hcd : ContDiffOn ℝ 1 φExt U) (heq : EqOn φExt φ (frontier Ω ∩ U))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) (hxU : x ∈ U) :
    tangentialGrad hn Ω φ x =
      ∇ φExt x - ⟪∇ φExt x, c1OutwardNormal hn Ω x⟫_ℝ • c1OutwardNormal hn Ω x := by
  have hex : x ∈ frontier Ω ∧
      ∃ (U' : Set (EuclideanSpace ℝ (Fin n))) (φExt' : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U' ∧ x ∈ U' ∧ ContDiffOn ℝ 1 φExt' U' ∧ EqOn φExt' φ (frontier Ω ∩ U') :=
    ⟨hx, U, φExt, hU, hxU, hcd, heq⟩
  rw [tangentialGrad, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hU', hxU', hcd', heq'⟩ := hex.2.choose_spec.choose_spec
  exact tangential_proj_unique_of_c1Domain hΩ hx hU' hxU' hcd' heq' hU hxU hcd heq

@[simp, grind =]
theorem inner_tangentialGrad_c1OutwardNormal (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪tangentialGrad hn Ω φ x, c1OutwardNormal hn Ω x⟫_ℝ = 0 := by
  classical
  rw [tangentialGrad]
  by_cases h : x ∈ frontier Ω ∧
      ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φExt : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 φExt U ∧ EqOn φExt φ (frontier Ω ∩ U)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    by_cases hn_zero : c1OutwardNormal hn Ω x = 0
    · simp [hn_zero]
    · have hnorm : ‖c1OutwardNormal hn Ω x‖ = 1 := by
        rw [c1OutwardNormal_def] at hn_zero ⊢
        split_ifs at hn_zero ⊢ with hc
        · set g := ∇ (fun w ↦ hc.2.choose_spec.choose_spec.choose w ⟨0, hn⟩) x
          by_cases hg : ‖g‖ = 0
          · simp [hg] at hn_zero
          · simp [norm_smul, inv_mul_cancel₀ hg]
        · exact absurd rfl hn_zero
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
      ring
  · rw [dite_eq_right_of_eq_false (eq_false h), inner_zero_left]

/-- Continuity of `tangentialGrad` on `frontier Ω` for `C¹` boundary data on a `C¹` domain. -/
theorem continuousOn_tangentialGrad {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : HasC1BoundaryData Ω φ) :
    ContinuousOn (tangentialGrad hn Ω φ) (frontier Ω) := by
  obtain ⟨U, φExt, hU, hfU, hcd, heq⟩ := (hasC1BoundaryData_iff Ω φ).mp hφ
  have hgc : ContinuousOn (∇ φExt) (frontier Ω) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hcd.continuousOn_fderiv_of_isOpen hU le_rfl)).mono hfU
  have hνc := continuousOn_c1OutwardNormal hΩ
  refine (hgc.sub ((hgc.inner (𝕜 := ℝ) hνc).smul hνc)).congr fun x hx ↦ ?_
  exact tangentialGrad_eq_of_extension hΩ hU hcd (heq.mono inter_subset_left) hx (hfU hx)

/-- Lipschitz continuity of `tangentialGrad` on `frontier Ω` for `C^{1,1}` boundary data on a
`C^{1,1}` domain. -/
theorem exists_lipschitzOnWith_tangentialGrad {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn Ω) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : HasC11BoundaryData Ω φ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (tangentialGrad hn Ω φ) (frontier Ω) := by
  have hC1 := hΩ.isC1Domain
  obtain ⟨φTilde, hφT_cd, ⟨K₁, hK₁⟩, hφT_eq⟩ := exists_global_c11_extension hC1.isBounded hφ
  obtain ⟨Kν, hKν⟩ := exists_lipschitzOnWith_c1OutwardNormal hΩ
  have hg_lip : LipschitzWith K₁ (∇ φTilde) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φTilde x))
      ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φTilde y)) ≤ _
    rw [LinearIsometryEquiv.dist_map]; exact hK₁.dist_le_mul x y
  obtain ⟨Mg, hMg⟩ := hC1.isCompact_frontier.exists_bound_of_continuousOn
    hg_lip.continuous.continuousOn
  have hinner_lip : LipschitzOnWith ((K₁ : ℝ) + max Mg 0 * (Kν : ℝ)).toNNReal
      (fun x ↦ ⟪∇ φTilde x, c1OutwardNormal hn Ω x⟫_ℝ) (frontier Ω) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq,
      show ⟪∇ φTilde x, c1OutwardNormal hn Ω x⟫_ℝ - ⟪∇ φTilde y, c1OutwardNormal hn Ω y⟫_ℝ =
        ⟪∇ φTilde x - ∇ φTilde y, c1OutwardNormal hn Ω y⟫_ℝ +
        ⟪∇ φTilde x, c1OutwardNormal hn Ω x - c1OutwardNormal hn Ω y⟫_ℝ by
      rw [inner_sub_left, inner_sub_right]; ring]
    have h1 : |⟪∇ φTilde x - ∇ φTilde y, c1OutwardNormal hn Ω y⟫_ℝ| ≤ (K₁ : ℝ) * dist x y := by
      calc _ ≤ ‖∇ φTilde x - ∇ φTilde y‖ * ‖c1OutwardNormal hn Ω y‖ := abs_real_inner_le_norm _ _
        _ ≤ ((K₁ : ℝ) * dist x y) * 1 := by
            rw [norm_c1OutwardNormal hC1 hy, ← dist_eq_norm]; gcongr; exact hg_lip.dist_le_mul x y
        _ = (K₁ : ℝ) * dist x y := mul_one _
    have h2 : |⟪∇ φTilde x, c1OutwardNormal hn Ω x - c1OutwardNormal hn Ω y⟫_ℝ| ≤
        max Mg 0 * (Kν : ℝ) * dist x y := by
      calc _ ≤ ‖∇ φTilde x‖ * ‖c1OutwardNormal hn Ω x - c1OutwardNormal hn Ω y‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ max Mg 0 * ((Kν : ℝ) * dist x y) := by
            rw [← dist_eq_norm]
            exact mul_le_mul ((hMg x hx).trans (le_max_left _ _))
              (hKν.dist_le_mul x hx y hy) dist_nonneg (le_max_right _ _)
        _ = max Mg 0 * (Kν : ℝ) * dist x y := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hinner_bd : ∀ x ∈ frontier Ω, ‖⟪∇ φTilde x, c1OutwardNormal hn Ω x⟫_ℝ‖ ≤ max Mg 0 :=
    fun x hx ↦ by
      rw [Real.norm_eq_abs]
      calc |⟪∇ φTilde x, c1OutwardNormal hn Ω x⟫_ℝ|
          ≤ ‖∇ φTilde x‖ * ‖c1OutwardNormal hn Ω x‖ := abs_real_inner_le_norm _ _
        _ ≤ max Mg 0 := by
            rw [norm_c1OutwardNormal hC1 hx, mul_one]; exact (hMg x hx).trans (le_max_left _ _)
  have hprod := lipschitzOnWith_smul_clm hinner_lip hKν hinner_bd
    (fun x hx ↦ by rw [norm_c1OutwardNormal hC1 hx])
  refine ⟨_, lipschitzOnWith_congr (hg_lip.lipschitzOnWith.sub hprod) fun x hx ↦ ?_⟩
  exact tangentialGrad_eq_of_extension hC1 isOpen_univ hφT_cd.contDiffOn
    (hφT_eq.mono inter_subset_left) hx (mem_univ x)

end BoundaryData

/-! ### Section 2: Almost-everywhere second-order boundary geometry -/

section SecondOrderGeometry

private def coord0CLM {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private lemma hasDerivAt_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ :=
  ((hasDerivAt_id t₀).smul_const v).const_add x |>.congr_deriv (one_smul ℝ v)

private lemma chart_frontier_iff {n : ℕ} {hn : 0 < n}
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hU : IsOpen U) (hV : IsOpen V)
    (hΦUV : MapsTo Φ U V) (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦcd : ContDiffOn ℝ 1 Φ U) (hΨcd : ContDiffOn ℝ 1 Ψ V)
    (hchart : ∀ z ∈ U, z ∈ Ω ↔ 0 < Φ z ⟨0, hn⟩) :
    ∀ z ∈ U, z ∈ frontier Ω ↔ Φ z ⟨0, hn⟩ = 0 := by
  have hcl : ∀ z ∈ U, z ∈ closure Ω ↔ 0 ≤ Φ z ⟨0, hn⟩ := fun z hzU ↦ by
    constructor
    · intro hzcl; by_contra hlt; push Not at hlt
      let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun w ↦ Φ w ⟨0, hn⟩) ⁻¹' Iio 0
      have hW : IsOpen W := ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn
        hΦcd.continuousOn).isOpen_inter_preimage hU isOpen_Iio
      obtain ⟨w, hwW, hwΩ⟩ := _root_.mem_closure_iff.mp hzcl W hW ⟨hzU, hlt⟩
      linarith [(hchart w hwW.1).mp hwΩ, show Φ w ⟨0, hn⟩ < 0 from hwW.2]
    · intro hge; rw [_root_.mem_closure_iff]; intro W hW hzW
      have hΨ_c := hΨcd.continuousOn.continuousAt (hV.mem_nhds (hΦUV hzU))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (hV.mem_nhds (hΦUV hzU))
        (hΨ_c.preimage_mem_nhds ((hW.inter hU).mem_nhds (by rw [hL hzU]; exact ⟨hzW, hzU⟩)))
      let y₁ : EuclideanSpace ℝ (Fin n) := Φ z + (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
      obtain ⟨hy₁V, hΨy₁W, hΨy₁U⟩ := hball (by
        rw [mem_ball, dist_eq_norm, show y₁ - Φ z = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 by
          simp [y₁], norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2),
          PiLp.norm_single, norm_one, mul_one]; linarith)
      refine ⟨Ψ y₁, hΨy₁W, (hchart (Ψ y₁) hΨy₁U).mpr ?_⟩
      rw [hR hy₁V]; have : y₁ ⟨0, hn⟩ = Φ z ⟨0, hn⟩ + ε / 2 := by simp [y₁]
      linarith
  intro z hzU
  rw [frontier, Set.mem_sdiff, hΩ_open.interior_eq, hcl z hzU, hchart z hzU, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

private lemma chart_fderiv_inv_and_grad_ne_zero {n : ℕ} (hn : 0 < n)
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦcd : ContDiffOn ℝ 1 Φ U) (hΨcd : ContDiffOn ℝ 1 Ψ V)
    {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U) :
    (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ ∧
    (fderiv ℝ Φ z).comp (fderiv ℝ Ψ (Φ z)) = ContinuousLinearMap.id ℝ _ ∧
    ∇ (fun w ↦ Φ w ⟨0, hn⟩) z ≠ 0 := by
  have hΦ := ((hΦcd.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
  have hΨ := ((hΨcd.contDiffAt (hV.mem_nhds (hΦUV hzU))).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp1 : (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ :=
    ((hΨ.comp z hΦ).congr_of_eventuallyEq
      (Eventually.mono (hU.mem_nhds hzU) fun w hw ↦ (hL hw).symm)).unique (hasFDerivAt_id z)
  have hcomp2 : (fderiv ℝ Φ z).comp (fderiv ℝ Ψ (Φ z)) = ContinuousLinearMap.id ℝ _ := by
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (Ψ (Φ z))) (Ψ (Φ z)) := by rwa [hL hzU]
    have h := ((hΦ'.comp (Φ z) hΨ).congr_of_eventuallyEq
      (Eventually.mono (hV.mem_nhds (hΦUV hzU)) fun y hy ↦ (hR hy).symm)).unique
      (hasFDerivAt_id (Φ z))
    rwa [hL hzU] at h
  refine ⟨hcomp1, hcomp2, fun hgrad0 ↦ zero_ne_one (α := ℝ) ?_⟩
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h0 : HasFDerivAt (fun w ↦ Φ w ⟨0, hn⟩) ((coord0CLM hn).comp (fderiv ℝ Φ z)) z :=
    (coord0CLM hn).hasFDerivAt.comp z hΦ
  have hinner : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) z, fderiv ℝ Ψ (Φ z) e0⟫_ℝ = 1 := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, h0.fderiv, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ Φ z (fderiv ℝ Ψ (Φ z) e0) = e0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T e0) hcomp2
    rw [hv]; change e0 ⟨0, hn⟩ = 1; simp [e0]
  rwa [hgrad0, inner_zero_left] at hinner

private def flatSliceEmbedLI (n : ℕ) :
    EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x' := WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 = 0 then 0 else x' ⟨i.1 - 1, by omega⟩
  map_add' _ _ := by ext i; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> simp
  norm_map' x' := by
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 = 0 then 0 else x' ⟨i.1 - 1, by omega⟩
    change ‖y‖ = ‖x'‖
    have hsq : ‖y‖ ^ 2 = ‖x'‖ ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [EuclideanSpace.norm_sq_eq]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [y]
    nlinarith [norm_nonneg y, norm_nonneg x']

private def flatSliceEmbed (n : ℕ) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (flatSliceEmbedLI n).toContinuousLinearMap

private def flatSliceProj (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun j : Fin (n - 1) ↦ y ⟨j.1 + 1, by omega⟩

private lemma flatSliceEmbed_apply_zero {n : ℕ} (hn : 0 < n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) : flatSliceEmbed n x' ⟨0, hn⟩ = 0 := by
  simp [flatSliceEmbed, flatSliceEmbedLI]

private lemma flatSliceProj_flatSliceEmbed {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    flatSliceProj n (flatSliceEmbed n x') = x' := by
  ext j; simp [flatSliceProj, flatSliceEmbed, flatSliceEmbedLI]

private lemma flatSliceEmbed_flatSliceProj {n : ℕ} (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ⟨0, hn⟩ = 0) : flatSliceEmbed n (flatSliceProj n y) = y := by
  ext ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa [flatSliceEmbed, flatSliceEmbedLI] using hy.symm
  · simp [flatSliceEmbed, flatSliceEmbedLI, flatSliceProj, hk0.ne', Nat.sub_add_cancel hk0]

private lemma tendsto_div_half_sq_of_second_deriv {h h' : ℝ → ℝ} {d : ℝ}
    (hh0 : h 0 = 0) (hh'0 : h' 0 = 0)
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt h (h' t) t) (hd : HasDerivAt h' d 0) :
    Tendsto (fun s : ℝ ↦ h s / (s ^ 2 / 2)) (𝓝[≠] 0) (𝓝 d) := by
  have hg_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t ↦
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
  have h0 : HasDerivAt h (h' 0) 0 := hev.self_of_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE (nhdsWithin_le_nhds hev) (Eventually.of_forall hg_d)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hs)
    (by simpa [hh0] using h0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by simpa using (hg_d 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  refine hd.tendsto_slope_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [hh'0, smul_eq_mul, div_eq_inv_mul]

private lemma slice_chart_tangent_iso {n : ℕ} {hn : 0 < n}
    {Ω U Vfl : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hU : IsOpen U) (hVfl : IsOpen Vfl)
    (hΦUV : MapsTo Φ U Vfl) (hΨVU : MapsTo Ψ Vfl U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ Vfl)
    (hΦcd : ContDiffOn ℝ 1 Φ U) (hΨcd : ContDiffOn ℝ 1 Ψ Vfl)
    (hchart : ∀ z ∈ U, z ∈ Ω ↔ 0 < Φ z ⟨0, hn⟩)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hyV : flatSliceEmbed n y' ∈ Vfl)
    (hXyU : Ψ (flatSliceEmbed n y') ∈ U) (hXyf : Ψ (flatSliceEmbed n y') ∈ frontier Ω) :
    Function.Injective (fderiv ℝ (fun z' ↦ Ψ (flatSliceEmbed n z')) y') ∧
      LinearMap.range (fderiv ℝ (fun z' ↦ Ψ (flatSliceEmbed n z')) y').toLinearMap =
        {τ : EuclideanSpace ℝ (Fin n) |
          ⟪τ, c1OutwardNormal hn Ω (Ψ (flatSliceEmbed n y'))⟫_ℝ = 0} := by
  have hfd : fderiv ℝ (fun z' ↦ Ψ (flatSliceEmbed n z')) y' =
      (fderiv ℝ Ψ (flatSliceEmbed n y')).comp (flatSliceEmbed n) :=
    (((hΨcd.contDiffAt (hVfl.mem_nhds hyV)).differentiableAt one_ne_zero).hasFDerivAt.comp y'
      (flatSliceEmbed n).hasFDerivAt).fderiv
  have hΦX : Φ (Ψ (flatSliceEmbed n y')) = flatSliceEmbed n y' := hR hyV
  obtain ⟨hcomp1, hcomp2, hg_ne⟩ :=
    chart_fderiv_inv_and_grad_ne_zero hn hU hVfl hΦUV hL hR hΦcd hΨcd hXyU
  rw [hΦX] at hcomp1 hcomp2
  have hν_eq := c1OutwardNormal_eq_of_chart hΩ_open hU hVfl hΦUV hΨVU hL hR hΦcd hΨcd hchart
    hXyU hXyf
  have h0_fd : fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) (Ψ (flatSliceEmbed n y')) =
      (coord0CLM hn).comp (fderiv ℝ Φ (Ψ (flatSliceEmbed n y'))) :=
    ((coord0CLM hn).hasFDerivAt.comp (Ψ (flatSliceEmbed n y'))
      ((hΦcd.contDiffAt (hU.mem_nhds hXyU)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  constructor
  · intro v₁ v₂ hv; rw [hfd] at hv
    have h1 := congrArg (fderiv ℝ Φ (Ψ (flatSliceEmbed n y'))) hv
    have hc1 := congrArg (fun T ↦ T (flatSliceEmbed n v₁)) hcomp2
    have hc2 := congrArg (fun T ↦ T (flatSliceEmbed n v₂)) hcomp2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 hc1 hc2
    rw [← flatSliceProj_flatSliceEmbed v₁, ← flatSliceProj_flatSliceEmbed v₂, ← hc1, ← hc2, h1]
  · ext τ; constructor
    · rintro ⟨v, rfl⟩
      change ⟪fderiv ℝ (fun z' ↦ Ψ (flatSliceEmbed n z')) y' v,
        c1OutwardNormal hn Ω (Ψ (flatSliceEmbed n y'))⟫_ℝ = 0
      rw [hfd, ContinuousLinearMap.comp_apply]
      have himg : fderiv ℝ Φ (Ψ (flatSliceEmbed n y'))
          (fderiv ℝ Ψ (flatSliceEmbed n y') (flatSliceEmbed n v)) = flatSliceEmbed n v := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T ↦ T (flatSliceEmbed n v)) hcomp2
      have hg0 : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) (Ψ (flatSliceEmbed n y')),
          fderiv ℝ Ψ (flatSliceEmbed n y') (flatSliceEmbed n v)⟫_ℝ = 0 := by
        rw [inner_gradient_left, h0_fd, ContinuousLinearMap.comp_apply, himg]
        exact flatSliceEmbed_apply_zero hn v
      rw [hν_eq, real_inner_comm, inner_neg_left, real_inner_smul_left, hg0, mul_zero, neg_zero]
    · intro hτ; change ⟪τ, c1OutwardNormal hn Ω (Ψ (flatSliceEmbed n y'))⟫_ℝ = 0 at hτ
      have hτg : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) (Ψ (flatSliceEmbed n y')), τ⟫_ℝ = 0 := by
        rw [hν_eq, real_inner_comm, inner_neg_left, real_inner_smul_left, neg_eq_zero,
          mul_eq_zero] at hτ
        exact hτ.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hg_ne))
      have hw0 : (fderiv ℝ Φ (Ψ (flatSliceEmbed n y')) τ) ⟨0, hn⟩ = 0 := by
        change ((coord0CLM hn).comp (fderiv ℝ Φ (Ψ (flatSliceEmbed n y')))) τ = 0
        rwa [← h0_fd, ← inner_gradient_left]
      refine ⟨flatSliceProj n (fderiv ℝ Φ (Ψ (flatSliceEmbed n y')) τ), ?_⟩
      change fderiv ℝ (fun z' ↦ Ψ (flatSliceEmbed n z')) y'
        (flatSliceProj n (fderiv ℝ Φ (Ψ (flatSliceEmbed n y')) τ)) = τ
      rw [hfd, ContinuousLinearMap.comp_apply, flatSliceEmbed_flatSliceProj hn hw0]
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T τ) hcomp1

private lemma lipschitzOnWith_comp_flatSliceEmbed {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {K : ℝ≥0} {G : EuclideanSpace ℝ (Fin n) → E}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hG : LipschitzOnWith K G B) :
    LipschitzOnWith K (fun y' ↦ G (flatSliceEmbed n y')) (flatSliceEmbed n ⁻¹' B) :=
  LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
    simpa [flatSliceEmbed, (flatSliceEmbedLI n).dist_map a b] using hG.dist_le_mul _ ha _ hb

private lemma lipschitzOnWith_fderiv_comp_flatSliceEmbed {n : ℕ} {K : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Vfl B : Set (EuclideanSpace ℝ (Fin n))}
    (hVfl : IsOpen Vfl) (hBV : B ⊆ Vfl) (hΨcd : ContDiffOn ℝ 1 Ψ Vfl)
    (hΨlip : LipschitzOnWith K (fderiv ℝ Ψ) Vfl) :
    LipschitzOnWith K (fderiv ℝ (fun y' ↦ Ψ (flatSliceEmbed n y'))) (flatSliceEmbed n ⁻¹' B) := by
  have hfd_lip := lipschitzOnWith_comp_flatSliceEmbed (hΨlip.mono hBV)
  have hnorm_e : ‖flatSliceEmbed n‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; exact ((flatSliceEmbedLI n).norm_map v).le
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have hfa : fderiv ℝ (fun y' ↦ Ψ (flatSliceEmbed n y')) a =
      (fderiv ℝ Ψ (flatSliceEmbed n a)).comp (flatSliceEmbed n) :=
    (((hΨcd.contDiffAt (hVfl.mem_nhds (hBV ha))).differentiableAt one_ne_zero).hasFDerivAt.comp a
      (flatSliceEmbed n).hasFDerivAt).fderiv
  have hfb : fderiv ℝ (fun y' ↦ Ψ (flatSliceEmbed n y')) b =
      (fderiv ℝ Ψ (flatSliceEmbed n b)).comp (flatSliceEmbed n) :=
    (((hΨcd.contDiffAt (hVfl.mem_nhds (hBV hb))).differentiableAt one_ne_zero).hasFDerivAt.comp b
      (flatSliceEmbed n).hasFDerivAt).fderiv
  rw [hfa, hfb, dist_eq_norm,
    show (fderiv ℝ Ψ (flatSliceEmbed n a)).comp (flatSliceEmbed n) -
        (fderiv ℝ Ψ (flatSliceEmbed n b)).comp (flatSliceEmbed n) =
      (fderiv ℝ Ψ (flatSliceEmbed n a) - fderiv ℝ Ψ (flatSliceEmbed n b)).comp
        (flatSliceEmbed n) by ext v; simp]
  calc _ ≤ ‖fderiv ℝ Ψ (flatSliceEmbed n a) - fderiv ℝ Ψ (flatSliceEmbed n b)‖ *
          ‖flatSliceEmbed n‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((K : ℝ) * dist a b) * 1 :=
        mul_le_mul (by rw [← dist_eq_norm]; exact hfd_lip.dist_le_mul a ha b hb)
          hnorm_e (norm_nonneg _) (mul_nonneg K.coe_nonneg dist_nonneg)
    _ = (K : ℝ) * dist a b := mul_one _

private lemma exists_lipschitzOnWith_ball_of_contDiffOn {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Vfl : Set (EuclideanSpace ℝ (Fin n))} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hVfl : IsOpen Vfl) (hy₀ : y₀ ∈ Vfl) (hΨcd : ContDiffOn ℝ 1 Ψ Vfl) :
    ∃ (r' : ℝ) (M : ℝ≥0), 0 < r' ∧ ball y₀ r' ⊆ Vfl ∧ LipschitzOnWith M Ψ (ball y₀ r') := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVfl y₀ hy₀
  have hcball : closedBall y₀ (r / 2) ⊆ Vfl :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hBV : ball y₀ (r / 2) ⊆ Vfl := ball_subset_closedBall.trans hcball
  obtain ⟨MΨ, hMΨ⟩ := (isCompact_closedBall y₀ (r / 2)).exists_bound_of_continuousOn
    ((hΨcd.continuousOn_fderiv_of_isOpen hVfl le_rfl).mono hcball)
  refine ⟨r / 2, (max MΨ 0).toNNReal, half_pos hr_pos, hBV,
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hΨcd.contDiffAt (hVfl.mem_nhds (hBV hy))).differentiableAt one_ne_zero)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right _ _), coe_nnNorm]
        exact (hMΨ y (ball_subset_closedBall hy)).trans (le_max_left _ _))
      (convex_ball y₀ (r / 2))⟩

private lemma exists_local_c11_slice_chart {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn Ω)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier Ω) :
    ∃ (Up : Set (EuclideanSpace ℝ (Fin n))) (Vp : Set (EuclideanSpace ℝ (Fin (n - 1))))
      (Xp : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)) (Kp : ℝ≥0),
      IsOpen Up ∧ p ∈ Up ∧ IsOpen Vp ∧ MapsTo Xp Vp (Up ∩ frontier Ω) ∧
      (Up ∩ frontier Ω ⊆ Xp '' Vp) ∧ ContDiffOn ℝ 1 Xp Vp ∧
      LipschitzOnWith Kp Xp Vp ∧ LipschitzOnWith Kp (fderiv ℝ Xp) Vp ∧
      (∀ y' ∈ Vp, Function.Injective (fderiv ℝ Xp y') ∧
        LinearMap.range (fderiv ℝ Xp y').toLinearMap =
          {τ : EuclideanSpace ℝ (Fin n) | ⟪τ, c1OutwardNormal hn Ω (Xp y')⟫_ℝ = 0}) := by
  rcases (isC11Domain_iff hn Ω).mp hΩ with ⟨hΩ_open, _, _, hcharts⟩
  rcases hcharts p hp with
    ⟨U, Vfl, Φ, Ψ, K, hU, hVfl, hpU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, _, hΨlip, hchart⟩
  have hfr := chart_frontier_iff hΩ_open hU hVfl hΦUV hL hR hΦcd hΨcd hchart
  obtain ⟨r', M, hr', hBV, hΨ_lipB⟩ :=
    exists_lipschitzOnWith_ball_of_contDiffOn hVfl (hΦUV hpU) hΨcd
  have hUp_open : IsOpen (U ∩ Φ ⁻¹' ball (Φ p) r') :=
    isOpen_iff_mem_nhds.mpr fun _ ⟨hxU, hxB⟩ ↦
      Filter.inter_mem (hU.mem_nhds hxU)
        ((hΦcd.continuousOn.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds
          (isOpen_ball.mem_nhds hxB))
  have hp_Up : p ∈ U ∩ Φ ⁻¹' ball (Φ p) r' :=
    ⟨hpU, by rw [mem_preimage, mem_ball, dist_self]; exact hr'⟩
  have hVp_open : IsOpen (flatSliceEmbed n ⁻¹' ball (Φ p) r') :=
    isOpen_ball.preimage (flatSliceEmbed n).continuous
  have hXp_maps : MapsTo (fun y' ↦ Ψ (flatSliceEmbed n y'))
      (flatSliceEmbed n ⁻¹' ball (Φ p) r') ((U ∩ Φ ⁻¹' ball (Φ p) r') ∩ frontier Ω) :=
    fun y' hy' ↦ by
      have hyV : flatSliceEmbed n y' ∈ Vfl := hBV hy'
      have hΨU : Ψ (flatSliceEmbed n y') ∈ U := hΨVU hyV
      have hΦXp : Φ (Ψ (flatSliceEmbed n y')) = flatSliceEmbed n y' := hR hyV
      exact ⟨⟨hΨU, by rw [mem_preimage, hΦXp]; exact hy'⟩,
        (hfr (Ψ (flatSliceEmbed n y')) hΨU).mpr (by rw [hΦXp, flatSliceEmbed_apply_zero hn])⟩
  have hXp_surj : (U ∩ Φ ⁻¹' ball (Φ p) r') ∩ frontier Ω ⊆
      (fun y' ↦ Ψ (flatSliceEmbed n y')) '' (flatSliceEmbed n ⁻¹' ball (Φ p) r') :=
    fun x ⟨⟨hxU, hxB⟩, hxf⟩ ↦ by
      have hproj := flatSliceEmbed_flatSliceProj hn ((hfr x hxU).mp hxf)
      exact ⟨flatSliceProj n (Φ x), by rw [mem_preimage, hproj]; exact hxB,
        by dsimp only; rw [hproj, hL hxU]⟩
  have hXp_cd : ContDiffOn ℝ 1 (fun y' ↦ Ψ (flatSliceEmbed n y'))
      (flatSliceEmbed n ⁻¹' ball (Φ p) r') := fun y' hy' ↦
    ((hΨcd.contDiffAt (hVfl.mem_nhds (hBV hy'))).comp y'
      (flatSliceEmbed n).contDiff.contDiffAt).contDiffWithinAt
  have hXp_lip1 : LipschitzOnWith (M + K) (fun y' ↦ Ψ (flatSliceEmbed n y'))
      (flatSliceEmbed n ⁻¹' ball (Φ p) r') :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦
      ((lipschitzOnWith_comp_flatSliceEmbed hΨ_lipB).dist_le_mul a ha b hb).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr le_self_add) dist_nonneg)
  have hXp_lip2 : LipschitzOnWith (M + K) (fderiv ℝ (fun y' ↦ Ψ (flatSliceEmbed n y')))
      (flatSliceEmbed n ⁻¹' ball (Φ p) r') :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦
      ((lipschitzOnWith_fderiv_comp_flatSliceEmbed hVfl hBV hΨcd hΨlip).dist_le_mul a ha b hb).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr le_add_self) dist_nonneg)
  exact ⟨U ∩ Φ ⁻¹' ball (Φ p) r', flatSliceEmbed n ⁻¹' ball (Φ p) r',
    fun y' ↦ Ψ (flatSliceEmbed n y'), M + K,
    hUp_open, hp_Up, hVp_open, hXp_maps, hXp_surj, hXp_cd, hXp_lip1, hXp_lip2,
    fun y' hy' ↦ slice_chart_tangent_iso hΩ_open hU hVfl hΦUV hΨVU hL hR hΦcd hΨcd hchart
      (hBV hy') (hXp_maps hy').1.1 (hXp_maps hy').2⟩

private lemma curve_second_order_curvature_bound {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {κ : ℝ}
    (hunif : ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
      ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2)
    {V : Set (EuclideanSpace ℝ (Fin (n - 1)))} {x₀' : EuclideanSpace ℝ (Fin (n - 1))}
    {X : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)} {ξ τ : EuclideanSpace ℝ (Fin n)}
    (hV : IsOpen V) (hx₀' : x₀' ∈ V) (hX_maps : MapsTo X V (frontier Ω))
    (hX_eq : X x₀' = ξ) (hX_cd : ContDiffOn ℝ 1 X V) (hX_d2 : DifferentiableAt ℝ (fderiv ℝ X) x₀')
    (hξ_f : ξ ∈ frontier Ω) (hτ : ⟪τ, c1OutwardNormal hn Ω ξ⟫_ℝ = 0)
    {v : EuclideanSpace ℝ (Fin (n - 1))} (hv : fderiv ℝ X x₀' v = τ) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ frontier Ω) ∧ (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt γ (deriv γ s) s) ∧
      DifferentiableAt ℝ (deriv γ) 0 ∧ γ 0 = ξ ∧ deriv γ 0 = τ ∧
      2 * κ * ‖τ‖ ^ 2 ≤ -⟪c1OutwardNormal hn Ω ξ, deriv (deriv γ) 0⟫_ℝ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ X (x₀' + s • v)
  have hγ0 : γ 0 = ξ := by simp [γ, hX_eq]
  have hev_V : ∀ᶠ s : ℝ in 𝓝 0, x₀' + s • v ∈ V :=
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hV.mem_nhds hx₀')
  have hev_front : ∀ᶠ s : ℝ in 𝓝 0, γ s ∈ frontier Ω := hev_V.mono fun s hs ↦ hX_maps hs
  have hev_hd : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt γ (fderiv ℝ X (x₀' + s • v) v) s :=
    hev_V.mono fun s hs ↦ ((hX_cd.contDiffAt (hV.mem_nhds hs)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_affine_line x₀' v s)
  have hev_deq : deriv γ =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ X (x₀' + s • v) v :=
    hev_hd.mono fun _ hs ↦ hs.deriv
  have hderiv0 : deriv γ 0 = τ := by rw [hev_deq.self_of_nhds]; simpa using hv
  have hX_d2' : DifferentiableAt ℝ (fderiv ℝ X) (x₀' + (0 : ℝ) • v) := by simpa using hX_d2
  have hderiv_diff : DifferentiableAt ℝ (deriv γ) 0 :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).differentiableAt.comp (0 : ℝ)
      (hX_d2'.comp (0 : ℝ)
        (hasDerivAt_affine_line x₀' v 0).differentiableAt)).congr_of_eventuallyEq hev_deq
  set νξ := c1OutwardNormal hn Ω ξ
  have htend_lhs := tendsto_div_half_sq_of_second_deriv (h := fun s ↦ ⟪νξ, γ s - ξ⟫_ℝ)
    (h' := fun s ↦ ⟪νξ, deriv γ s⟫_ℝ) (by simp [hγ0])
    (by rw [hderiv0, real_inner_comm]; exact hτ)
    (hev_hd.mono fun s hs ↦ by
      rw [show ⟪νξ, deriv γ s⟫_ℝ = ⟪νξ, fderiv ℝ X (x₀' + s • v) v⟫_ℝ by rw [hs.deriv]]
      exact (innerSL ℝ νξ).hasFDerivAt.comp_hasDerivAt s (hs.sub_const ξ))
    ((innerSL ℝ νξ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv_diff.hasDerivAt)
  have hd_γ0 : HasDerivAt γ τ 0 := by
    rw [← hderiv0]; exact hev_hd.self_of_nhds.congr_deriv hev_hd.self_of_nhds.deriv.symm
  have htend_rhs : Tendsto (fun s : ℝ ↦ (-κ * ‖γ s - ξ‖ ^ 2) / (s ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (-2 * κ * ‖τ‖ ^ 2)) := by
    refine ((((continuous_pow 2).continuousAt.tendsto.comp
      hd_γ0.tendsto_slope_zero.norm).const_mul (-2 * κ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs0
    rw [Set.mem_compl_singleton_iff] at hs0
    change (-2 * κ) * (‖s⁻¹ • (γ (0 + s) - γ 0)‖ ^ 2) = (-κ * ‖γ s - ξ‖ ^ 2) / (s ^ 2 / 2)
    rw [zero_add, hγ0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    field_simp [pow_ne_zero 2 hs0]
  have hle_lim : ⟪νξ, deriv (deriv γ) 0⟫_ℝ ≤ -2 * κ * ‖τ‖ ^ 2 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs <| by
      filter_upwards [nhdsWithin_le_nhds hev_front, self_mem_nhdsWithin] with s hsf hs0
      exact div_le_div_of_nonneg_right (hunif ξ hξ_f (γ s) (frontier_subset_closure hsf))
        (div_pos (sq_pos_of_ne_zero (Set.mem_compl_singleton_iff.mp hs0)) two_pos).le
  exact ⟨γ, hev_front, hev_hd.mono fun s hs ↦ hs.congr_deriv hs.deriv.symm,
    hderiv_diff, hγ0, hderiv0, by linarith⟩

/-- **Almost-everywhere second-order boundary geometry** (`lem:c11-second-order-boundary-geometry`):
for a bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) satisfying `⟪ν x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2`,
there is a `μHE[n - 1]`-null set `N ⊆ frontier Ω` off which the boundary admits local `C^{1,1}`
parametrizations `X` with `ν ∘ X` and `fderiv ℝ X` differentiable at `x₀'`, and for every tangent
vector `τ ⊥ ν ξ` a twice-differentiable boundary curve `γ` with `γ 0 = ξ`, `deriv γ 0 = τ`, and
`2 * κ * ‖τ‖ ^ 2 ≤ -⟪ν ξ, deriv (deriv γ) 0⟫_ℝ`. -/
theorem exists_secondOrder_boundary_geometry_ae {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn Ω) {κ : ℝ}
    (hunif : ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
      ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2) :
    ∃ N : Set (EuclideanSpace ℝ (Fin n)),
      N ⊆ frontier Ω ∧ μHE[n - 1] N = 0 ∧
      ∀ ξ ∈ frontier Ω \ N,
        (∃ (V : Set (EuclideanSpace ℝ (Fin (n - 1)))) (x₀' : EuclideanSpace ℝ (Fin (n - 1)))
            (X : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
          IsOpen V ∧ x₀' ∈ V ∧ MapsTo X V (frontier Ω) ∧ X x₀' = ξ ∧
          ContDiffOn ℝ 1 X V ∧ LipschitzOnWith K (fderiv ℝ X) V ∧
          DifferentiableAt ℝ (c1OutwardNormal hn Ω ∘ X) x₀' ∧
          DifferentiableAt ℝ (fderiv ℝ X) x₀' ∧
          Function.Injective (fderiv ℝ X x₀') ∧
          LinearMap.range (fderiv ℝ X x₀').toLinearMap =
            {τ : EuclideanSpace ℝ (Fin n) | ⟪τ, c1OutwardNormal hn Ω ξ⟫_ℝ = 0}) ∧
        (∀ τ : EuclideanSpace ℝ (Fin n), ⟪τ, c1OutwardNormal hn Ω ξ⟫_ℝ = 0 →
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
            (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ frontier Ω) ∧
            (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt γ (deriv γ s) s) ∧
            DifferentiableAt ℝ (deriv γ) 0 ∧
            γ 0 = ξ ∧ deriv γ 0 = τ ∧
            2 * κ * ‖τ‖ ^ 2 ≤ -⟪c1OutwardNormal hn Ω ξ, deriv (deriv γ) 0⟫_ℝ) := by
  have hC1 := hΩ.isC1Domain
  obtain ⟨Kν, hKν⟩ := exists_lipschitzOnWith_c1OutwardNormal hΩ
  choose! Up Vp Xp Kp hUp_open hp_Up hVp_open hXp_maps hXp_surj hXp_cd hXp_lip1 hXp_lip2 hXp_iso
    using fun p (hp : p ∈ frontier Ω) ↦ exists_local_c11_slice_chart hΩ hp
  obtain ⟨F, hF_sub, hF_fin, hF_cover⟩ := hC1.isCompact_frontier.elim_finite_subcover_image
    (fun p hp ↦ hUp_open p hp) fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hp_Up x hx⟩
  let bad : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin (n - 1))) := fun p ↦
    {y' | y' ∈ Vp p ∧ ¬ (DifferentiableAt ℝ (c1OutwardNormal hn Ω ∘ Xp p) y' ∧
      DifferentiableAt ℝ (fderiv ℝ (Xp p)) y')}
  have hbad_null : ∀ p ∈ F, μHE[n - 1] (Xp p '' bad p) = 0 := fun p hpF ↦ by
    have hp := hF_sub hpF
    have hνX_lip : LipschitzOnWith (Kν * Kp p) (c1OutwardNormal hn Ω ∘ Xp p) (Vp p) :=
      hKν.comp (hXp_lip1 p hp) fun y' hy' ↦ (hXp_maps p hp hy').2
    have hae1 : ∀ᵐ y' ∂(volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))),
        y' ∈ Vp p → DifferentiableAt ℝ (c1OutwardNormal hn Ω ∘ Xp p) y' := by
      filter_upwards [hνX_lip.ae_differentiableWithinAt_of_mem] with y' hy' hy'V
      exact (hy' hy'V).differentiableAt ((hVp_open p hp).mem_nhds hy'V)
    have hae2 : ∀ᵐ y' ∂(volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))),
        y' ∈ Vp p → DifferentiableAt ℝ (fderiv ℝ (Xp p)) y' := by
      filter_upwards [(hXp_lip2 p hp).ae_differentiableWithinAt_of_mem] with y' hy' hy'V
      exact (hy' hy'V).differentiableAt ((hVp_open p hp).mem_nhds hy'V)
    have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))) (bad p) = 0 := by
      have hae : ∀ᵐ y' ∂(volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))), y' ∉ bad p := by
        filter_upwards [hae1, hae2] with y' h1 h2 hy'bad; exact hy'bad.2 ⟨h1 hy'bad.1, h2 hy'bad.1⟩
      exact measure_mono_null (fun _ hy ↦ not_not.mpr hy) (ae_iff.mp hae)
    have hHE_bad : μHE[n - 1] (bad p) = 0 := by
      have hHE_vol : (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin (n - 1)))) = volume := by
        simpa [finrank_euclideanSpace_fin] using
          (euclideanHausdorffMeasure_eq_volume (V := EuclideanSpace ℝ (Fin (n - 1))))
      rw [hHE_vol]; exact hvol0
    have hle := ((hXp_lip1 p hp).mono
      (fun _ hy ↦ hy.1 : bad p ⊆ Vp p)).euclideanHausdorffMeasure_image_le (n - 1)
    rw [hHE_bad, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
  let N : Set (EuclideanSpace ℝ (Fin n)) := ⋃ p ∈ F, Xp p '' bad p
  have hN_sub : N ⊆ frontier Ω := iUnion₂_subset fun p hpF ↦ by
    rintro _ ⟨y', hy', rfl⟩; exact (hXp_maps p (hF_sub hpF) hy'.1).2
  have hN_null : μHE[n - 1] N = 0 := (measure_biUnion_null_iff hF_fin.countable).mpr hbad_null
  refine ⟨N, hN_sub, hN_null, fun ξ ⟨hξ_front, hξ_notN⟩ ↦ ?_⟩
  obtain ⟨p, hpF, hξ_Up⟩ := mem_iUnion₂.mp (hF_cover hξ_front)
  have hp := hF_sub hpF
  obtain ⟨x₀', hx₀'_Vp, hX_eq⟩ := hXp_surj p hp ⟨hξ_Up, hξ_front⟩
  have hx₀'_good : DifferentiableAt ℝ (c1OutwardNormal hn Ω ∘ Xp p) x₀' ∧
      DifferentiableAt ℝ (fderiv ℝ (Xp p)) x₀' := by
    by_contra hnot
    exact hξ_notN (mem_iUnion₂.mpr ⟨p, hpF, x₀', ⟨hx₀'_Vp, hnot⟩, hX_eq⟩)
  obtain ⟨hinj, hrange⟩ := hXp_iso p hp x₀' hx₀'_Vp
  rw [hX_eq] at hrange
  refine ⟨⟨Vp p, x₀', Xp p, Kp p, hVp_open p hp, hx₀'_Vp, fun y' hy' ↦ (hXp_maps p hp hy').2,
      hX_eq, hXp_cd p hp, hXp_lip2 p hp, hx₀'_good.1, hx₀'_good.2, hinj, hrange⟩,
    fun τ hτ ↦ ?_⟩
  have hτ_mem : τ ∈ (LinearMap.range (fderiv ℝ (Xp p) x₀').toLinearMap : Set _) := by
    rw [hrange]; exact hτ
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hτ_mem
  exact curve_second_order_curvature_bound hunif (hVp_open p hp) hx₀'_Vp
    (fun y' hy' ↦ (hXp_maps p hp hy').2) hX_eq (hXp_cd p hp) hx₀'_good.2 hξ_front hτ hv

/-- Specialization of `exists_secondOrder_boundary_geometry_ae` to `IsUniformlyConvexC11Domain`. -/
theorem IsUniformlyConvexC11Domain.exists_secondOrder_boundary_geometry_ae {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC11Domain hn Ω) :
    ∃ κ > 0, ∃ N : Set (EuclideanSpace ℝ (Fin n)),
      N ⊆ frontier Ω ∧ μHE[n - 1] N = 0 ∧
      ∀ ξ ∈ frontier Ω \ N,
        (∃ (V : Set (EuclideanSpace ℝ (Fin (n - 1)))) (x₀' : EuclideanSpace ℝ (Fin (n - 1)))
            (X : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
          IsOpen V ∧ x₀' ∈ V ∧ MapsTo X V (frontier Ω) ∧ X x₀' = ξ ∧
          ContDiffOn ℝ 1 X V ∧ LipschitzOnWith K (fderiv ℝ X) V ∧
          DifferentiableAt ℝ (c1OutwardNormal hn Ω ∘ X) x₀' ∧
          DifferentiableAt ℝ (fderiv ℝ X) x₀' ∧
          Function.Injective (fderiv ℝ X x₀') ∧
          LinearMap.range (fderiv ℝ X x₀').toLinearMap =
            {τ : EuclideanSpace ℝ (Fin n) | ⟪τ, c1OutwardNormal hn Ω ξ⟫_ℝ = 0}) ∧
        (∀ τ : EuclideanSpace ℝ (Fin n), ⟪τ, c1OutwardNormal hn Ω ξ⟫_ℝ = 0 →
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
            (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ frontier Ω) ∧
            (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt γ (deriv γ s) s) ∧
            DifferentiableAt ℝ (deriv γ) 0 ∧
            γ 0 = ξ ∧ deriv γ 0 = τ ∧
            2 * κ * ‖τ‖ ^ 2 ≤ -⟪c1OutwardNormal hn Ω ξ, deriv (deriv γ) 0⟫_ℝ) := by
  obtain ⟨hΩ11, κ, hκ, hunif⟩ := (isUniformlyConvexC11Domain_iff hn Ω).mp hΩ
  exact ⟨κ, hκ, TauCeti.PDE.exists_secondOrder_boundary_geometry_ae hΩ11 hunif⟩

end SecondOrderGeometry

end TauCeti.PDE
