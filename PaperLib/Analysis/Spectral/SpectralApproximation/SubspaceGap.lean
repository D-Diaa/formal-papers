module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Kato Directed Gap and Symmetric Gap on Seminormed Spaces

For subspaces `Y, Z` of a seminormed space `E` over `𝕜` (`[RCLike 𝕜]`), this module defines Kato's
directed gap `PaperLib.Submodule.banachDirectedGap Y Z` as the supremum of `Metric.infDist y Z`
over unit vectors `y ∈ Y` (`‖y‖ = 1`, with `PaperLib.Submodule.banachDirectedGap ⊥ Z = 0`), and
the symmetric Banach gap `PaperLib.Submodule.banachGap Y Z` given by
`max (PaperLib.Submodule.banachDirectedGap Y Z) (PaperLib.Submodule.banachDirectedGap Z Y)`.

Unlike Hilbert-space orthogonal projection gaps (`Submodule.projectionGap`), general Banach-space
subspaces need not admit norm-one projections: directed gaps can be asymmetric even between
`1`-dimensional subspaces, and bounding `‖y - P y‖` for a bounded idempotent `P` requires an
explicit `‖1 - P‖` factor. We establish the order/metric API, the idempotent projection distance
bridge, the gap bound `‖P - Q‖` between ranges of bounded idempotents, the perturbed linear
equivalence gap lemma (used in Osborn's spectral subspace approximation theory), and concrete
`Fin 2 → ℂ` supremum-norm witnesses demonstrating strict `1`-dimensional asymmetry and sharpness of
the `‖1 - P‖` factor.

## Main declarations

* `PaperLib.Submodule.banachDirectedGap`, `PaperLib.Submodule.banachGap`,
  `PaperLib.Submodule.banachDirectedGap_def`, `PaperLib.Submodule.banachGap_def`: Kato directed
  gap and symmetric Banach gap between subspaces.
* `PaperLib.Submodule.banachDirectedGap_bot_left`,
  `PaperLib.Submodule.banachDirectedGap_eq_zero_of_le`,
  `PaperLib.Submodule.banachDirectedGap_self`, `PaperLib.Submodule.banachGap_self`,
  `PaperLib.Submodule.banachDirectedGap_nonneg`, `PaperLib.Submodule.banachGap_nonneg`,
  `PaperLib.Submodule.banachGap_comm`, `PaperLib.Submodule.le_banachGap_left`,
  `PaperLib.Submodule.le_banachGap_right`, `PaperLib.Submodule.banachDirectedGap_le_one`,
  `PaperLib.Submodule.banachGap_le_one`: basic algebraic and order properties.
* `PaperLib.Submodule.le_banachDirectedGap_of_mem`,
  `PaperLib.Submodule.banachDirectedGap_le_iff`, `PaperLib.Submodule.banachGap_le_iff`,
  `PaperLib.Submodule.banachDirectedGap_mono_left`,
  `PaperLib.Submodule.banachDirectedGap_anti_right`,
  `PaperLib.Submodule.infDist_le_banachDirectedGap_mul_norm`,
  `PaperLib.Submodule.infDist_le_banachGap_mul_norm`: supremum characterization, monotonicity, and
  homogeneous point-to-subspace distance bounds.
* `PaperLib.ContinuousLinearMap.norm_sub_idem_apply_le_infDist`,
  `PaperLib.ContinuousLinearMap.norm_sub_idem_apply_le_banachDirectedGap`,
  `PaperLib.ContinuousLinearMap.norm_sub_idem_apply_le_banachGap`,
  `PaperLib.Submodule.banachDirectedGap_range_idem_le`,
  `PaperLib.Submodule.banachGap_range_idem_le`: idempotent projection distance bridge and
  operator-norm gap bound between idempotent ranges.
* `PaperLib.Submodule.banachDirectedGap_le_of_linearEquiv_approx`,
  `PaperLib.Submodule.banachDirectedGap_symm_le_of_linearEquiv_approx`,
  `PaperLib.Submodule.banachGap_le_of_linearEquiv_approx`,
  `PaperLib.Submodule.banachGap_le_two_mul_of_linearEquiv_approx`: perturbed linear equivalence gap
  bounds.
* `PaperLib.Submodule.banachDirectedGap_span_one_one_one_zero`,
  `PaperLib.Submodule.banachDirectedGap_span_one_zero_one_one`,
  `PaperLib.Submodule.banachDirectedGap_span_fin2_asymmetry`,
  `PaperLib.ContinuousLinearMap.obliqueIdemFin2`,
  `PaperLib.ContinuousLinearMap.obliqueIdemFin2_def`,
  `PaperLib.ContinuousLinearMap.obliqueIdemFin2_apply_zero`,
  `PaperLib.ContinuousLinearMap.obliqueIdemFin2_apply_one`,
  `PaperLib.ContinuousLinearMap.isIdempotentElem_obliqueIdemFin2`,
  `PaperLib.ContinuousLinearMap.range_obliqueIdemFin2`,
  `PaperLib.ContinuousLinearMap.norm_one_sub_obliqueIdemFin2`: concrete `Fin 2 → ℂ`
  supremum-norm witnesses for asymmetry and sharpness of the `‖1 - P‖` factor.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  DOI `10.1007/978-3-642-66282-9`.
* J. E. Osborn, *Spectral approximation for compact operators*, *Mathematics of Computation* (1975),
  DOI `10.1090/s0025-5718-1975-0383117-3`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Springer, 2016,
  DOI `10.1007/978-3-319-31557-7`.
-/

public section

noncomputable section

open Metric Set

namespace PaperLib.Submodule

/-! ## 1. Kato Directed Gap and Symmetric Gap -/

section Basic

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Kato directed gap** `δ(Y, Z)` from a submodule `Y` to a submodule `Z` of a seminormed space
`E`, defined as the supremum of `Metric.infDist y Z` over all unit vectors `y ∈ Y` (`‖y‖ = 1`),
with value `0` when `Y` contains no unit vectors. -/
def banachDirectedGap (Y Z : _root_.Submodule 𝕜 E) : ℝ :=
  sSup ((fun y : E ↦ Metric.infDist y (Z : Set E)) '' ((Y : Set E) ∩ Metric.sphere 0 1))

/-- **Symmetric Banach gap** `δ̂(Y, Z) := max (δ(Y, Z)) (δ(Z, Y))` between submodules `Y` and `Z`
of a seminormed space `E`. -/
def banachGap (Y Z : _root_.Submodule 𝕜 E) : ℝ :=
  max (banachDirectedGap Y Z) (banachDirectedGap Z Y)

theorem banachDirectedGap_def (Y Z : _root_.Submodule 𝕜 E) :
    banachDirectedGap Y Z =
      sSup ((fun y : E ↦ Metric.infDist y (Z : Set E)) '' ((Y : Set E) ∩ Metric.sphere 0 1)) :=
  (rfl)

theorem banachGap_def (Y Z : _root_.Submodule 𝕜 E) :
    banachGap Y Z = max (banachDirectedGap Y Z) (banachDirectedGap Z Y) :=
  (rfl)

private lemma infDist_submodule_le_norm (Z : _root_.Submodule 𝕜 E) (y : E) :
    Metric.infDist y (Z : Set E) ≤ ‖y‖ :=
  (Metric.infDist_le_dist_of_mem Z.zero_mem).trans_eq (dist_zero_right y)

private lemma bddAbove_image_infDist_unitSphere (Y Z : _root_.Submodule 𝕜 E) :
    BddAbove ((fun y : E ↦ Metric.infDist y (Z : Set E)) '' ((Y : Set E) ∩ Metric.sphere 0 1)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨y, ⟨_, hy_sph⟩, rfl⟩
  exact (infDist_submodule_le_norm Z y).trans_eq (mem_sphere_zero_iff_norm.mp hy_sph)

/-- The Kato directed gap is always nonnegative. -/
theorem banachDirectedGap_nonneg (Y Z : _root_.Submodule 𝕜 E) : 0 ≤ banachDirectedGap Y Z :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Metric.infDist_nonneg

/-- The directed gap `banachDirectedGap Y Z` is bounded above by the symmetric gap
`banachGap Y Z`. -/
theorem le_banachGap_left (Y Z : _root_.Submodule 𝕜 E) :
    banachDirectedGap Y Z ≤ banachGap Y Z :=
  le_max_left _ _

/-- The reverse directed gap `banachDirectedGap Z Y` is bounded above by `banachGap Y Z`. -/
theorem le_banachGap_right (Y Z : _root_.Submodule 𝕜 E) :
    banachDirectedGap Z Y ≤ banachGap Y Z :=
  le_max_right _ _

/-- The symmetric Banach gap is always nonnegative. -/
theorem banachGap_nonneg (Y Z : _root_.Submodule 𝕜 E) : 0 ≤ banachGap Y Z :=
  (banachDirectedGap_nonneg Y Z).trans (le_banachGap_left Y Z)

/-- The symmetric Banach gap is commutative: `banachGap Y Z = banachGap Z Y`. -/
theorem banachGap_comm (Y Z : _root_.Submodule 𝕜 E) : banachGap Y Z = banachGap Z Y :=
  max_comm _ _

/-- Every unit vector `y ∈ Y` has distance at most `banachDirectedGap Y Z` to `Z`. -/
theorem le_banachDirectedGap_of_mem {Y Z : _root_.Submodule 𝕜 E} {y : E} (hy : y ∈ Y)
    (hnorm : ‖y‖ = 1) :
    Metric.infDist y (Z : Set E) ≤ banachDirectedGap Y Z :=
  le_csSup (bddAbove_image_infDist_unitSphere Y Z)
    ⟨y, ⟨hy, mem_sphere_zero_iff_norm.mpr hnorm⟩, rfl⟩

/-- Least-upper-bound characterization of `PaperLib.Submodule.banachDirectedGap`: for `0 ≤ c`,
`banachDirectedGap Y Z ≤ c` if and only if `Metric.infDist y Z ≤ c` for all unit `y ∈ Y`. -/
theorem banachDirectedGap_le_iff {Y Z : _root_.Submodule 𝕜 E} {c : ℝ} (hc : 0 ≤ c) :
    banachDirectedGap Y Z ≤ c ↔ ∀ y ∈ Y, ‖y‖ = 1 → Metric.infDist y (Z : Set E) ≤ c := by
  refine ⟨fun h y hy hnorm ↦ (le_banachDirectedGap_of_mem hy hnorm).trans h, fun h ↦ ?_⟩
  rw [banachDirectedGap_def]
  rcases (((Y : Set E) ∩ Metric.sphere 0 1).eq_empty_or_nonempty) with hemp | hne
  · simp [hemp, hc]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, ⟨hy, hy_sph⟩, rfl⟩
    exact h y hy (mem_sphere_zero_iff_norm.mp hy_sph)

/-- Least-upper-bound characterization of `PaperLib.Submodule.banachGap` for `0 ≤ c`. -/
theorem banachGap_le_iff {Y Z : _root_.Submodule 𝕜 E} {c : ℝ} (hc : 0 ≤ c) :
    banachGap Y Z ≤ c ↔
      (∀ y ∈ Y, ‖y‖ = 1 → Metric.infDist y (Z : Set E) ≤ c) ∧
        (∀ z ∈ Z, ‖z‖ = 1 → Metric.infDist z (Y : Set E) ≤ c) := by
  rw [banachGap_def, max_le_iff, banachDirectedGap_le_iff hc, banachDirectedGap_le_iff hc]

@[simp, grind =]
theorem banachDirectedGap_bot_left (Z : _root_.Submodule 𝕜 E) :
    banachDirectedGap ⊥ Z = 0 := by
  refine le_antisymm ?_ (banachDirectedGap_nonneg ⊥ Z)
  refine (banachDirectedGap_le_iff le_rfl).mpr fun y hy hnorm ↦ ?_
  rw [_root_.Submodule.mem_bot] at hy
  subst hy
  simp at hnorm

/-- If `Y ≤ Z`, then `banachDirectedGap Y Z = 0`. -/
theorem banachDirectedGap_eq_zero_of_le {Y Z : _root_.Submodule 𝕜 E} (hYZ : Y ≤ Z) :
    banachDirectedGap Y Z = 0 := by
  refine le_antisymm ?_ (banachDirectedGap_nonneg Y Z)
  refine (banachDirectedGap_le_iff le_rfl).mpr fun y hy _ ↦ ?_
  exact (Metric.infDist_zero_of_mem (hYZ hy)).le

@[simp, grind =]
theorem banachDirectedGap_self (Y : _root_.Submodule 𝕜 E) : banachDirectedGap Y Y = 0 :=
  banachDirectedGap_eq_zero_of_le le_rfl

@[simp, grind =]
theorem banachGap_self (Y : _root_.Submodule 𝕜 E) : banachGap Y Y = 0 := by
  simp [banachGap_def]

/-- The Kato directed gap is bounded above by `1`. -/
theorem banachDirectedGap_le_one (Y Z : _root_.Submodule 𝕜 E) : banachDirectedGap Y Z ≤ 1 :=
  (banachDirectedGap_le_iff zero_le_one).mpr fun y _ hnorm ↦
    (infDist_submodule_le_norm Z y).trans_eq hnorm

/-- The symmetric Banach gap is bounded above by `1`. -/
theorem banachGap_le_one (Y Z : _root_.Submodule 𝕜 E) : banachGap Y Z ≤ 1 :=
  max_le (banachDirectedGap_le_one Y Z) (banachDirectedGap_le_one Z Y)

/-- Monotonicity of `PaperLib.Submodule.banachDirectedGap` in its first argument. -/
@[gcongr]
theorem banachDirectedGap_mono_left {Y₁ Y₂ Z : _root_.Submodule 𝕜 E} (hY : Y₁ ≤ Y₂) :
    banachDirectedGap Y₁ Z ≤ banachDirectedGap Y₂ Z :=
  (banachDirectedGap_le_iff (banachDirectedGap_nonneg Y₂ Z)).mpr fun _ hy hnorm ↦
    le_banachDirectedGap_of_mem (hY hy) hnorm

/-- Antitonicity of `PaperLib.Submodule.banachDirectedGap` in its second argument. -/
@[gcongr]
theorem banachDirectedGap_anti_right {Y Z₁ Z₂ : _root_.Submodule 𝕜 E} (hZ : Z₁ ≤ Z₂) :
    banachDirectedGap Y Z₂ ≤ banachDirectedGap Y Z₁ :=
  (banachDirectedGap_le_iff (banachDirectedGap_nonneg Y Z₁)).mpr fun _ hy hnorm ↦
    (Metric.infDist_le_infDist_of_subset (SetLike.coe_subset_coe.mpr hZ) ⟨0, Z₁.zero_mem⟩).trans
      (le_banachDirectedGap_of_mem hy hnorm)

/-- **Homogeneous point-to-subspace distance bound** via `PaperLib.Submodule.banachDirectedGap`:
for every `y ∈ Y`, `Metric.infDist y Z ≤ banachDirectedGap Y Z * ‖y‖`. -/
theorem infDist_le_banachDirectedGap_mul_norm {Y Z : _root_.Submodule 𝕜 E} {y : E} (hy : y ∈ Y) :
    Metric.infDist y (Z : Set E) ≤ banachDirectedGap Y Z * ‖y‖ := by
  rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
  · exact (infDist_submodule_le_norm Z y).trans (by simp [← h0])
  · set c : 𝕜 := algebraMap ℝ 𝕜 ‖y‖
    have hc_norm : ‖c‖ = ‖y‖ := by simp [c]
    have hc_ne : c ≠ 0 := fun h ↦ hpos.ne' (by simpa [h] using hc_norm.symm)
    set u : E := c⁻¹ • y
    have hu_mem : u ∈ Y := Y.smul_mem c⁻¹ hy
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, hc_norm, inv_mul_cancel₀ hpos.ne']
    have hscale : Metric.infDist y (Z : Set E) / ‖y‖ ≤ Metric.infDist u (Z : Set E) := by
      refine (Metric.le_infDist ⟨0, Z.zero_mem⟩).mpr fun w hw ↦ ?_
      rw [div_le_iff₀ hpos]
      have hcw : c • w ∈ Z := Z.smul_mem c hw
      calc Metric.infDist y (Z : Set E)
          ≤ dist y (c • w) := Metric.infDist_le_dist_of_mem hcw
        _ = ‖c • (u - w)‖ := by
            rw [dist_eq_norm, smul_sub, smul_inv_smul₀ hc_ne]
        _ = dist u w * ‖y‖ := by
            rw [norm_smul, hc_norm, dist_eq_norm, mul_comm]
    exact (div_le_iff₀ hpos).mp (hscale.trans (le_banachDirectedGap_of_mem hu_mem hu_norm))

/-- **Homogeneous point-to-subspace distance bound** via `PaperLib.Submodule.banachGap`:
for every `y ∈ Y`, `Metric.infDist y Z ≤ banachGap Y Z * ‖y‖`. -/
theorem infDist_le_banachGap_mul_norm {Y Z : _root_.Submodule 𝕜 E} {y : E} (hy : y ∈ Y) :
    Metric.infDist y (Z : Set E) ≤ banachGap Y Z * ‖y‖ :=
  (infDist_le_banachDirectedGap_mul_norm hy).trans
    (mul_le_mul_of_nonneg_right (le_banachGap_left Y Z) (norm_nonneg y))

/-! ## 2. Perturbed Linear Equivalence Gap Lemma -/

/-- Forward directed gap bound under a norm-close linear equivalence `L : M ≃ₗ[𝕜] N`: if
`‖x - L x‖ ≤ η * ‖x‖` on `M` with `0 ≤ η`, then `banachDirectedGap M N ≤ η`. -/
theorem banachDirectedGap_le_of_linearEquiv_approx {M N : _root_.Submodule 𝕜 E} (L : M ≃ₗ[𝕜] N)
    {η : ℝ} (hη₀ : 0 ≤ η) (hL : ∀ x : M, ‖(x : E) - (L x : E)‖ ≤ η * ‖(x : E)‖) :
    banachDirectedGap M N ≤ η := by
  refine (banachDirectedGap_le_iff hη₀).mpr fun x hx hnorm ↦ ?_
  calc Metric.infDist x (N : Set E)
      ≤ dist x (L ⟨x, hx⟩ : E) := Metric.infDist_le_dist_of_mem (L ⟨x, hx⟩).2
    _ = ‖x - (L ⟨x, hx⟩ : E)‖ := dist_eq_norm _ _
    _ ≤ η * ‖x‖ := hL ⟨x, hx⟩
    _ = η := by rw [hnorm, mul_one]

/-- Reverse directed gap bound under a norm-close linear equivalence `L : M ≃ₗ[𝕜] N`: if
`‖x - L x‖ ≤ η * ‖x‖` on `M` with `0 ≤ η < 1`, then `banachDirectedGap N M ≤ η / (1 - η)`. -/
theorem banachDirectedGap_symm_le_of_linearEquiv_approx {M N : _root_.Submodule 𝕜 E}
    (L : M ≃ₗ[𝕜] N) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hL : ∀ x : M, ‖(x : E) - (L x : E)‖ ≤ η * ‖(x : E)‖) :
    banachDirectedGap N M ≤ η / (1 - η) := by
  have hsub_pos : 0 < 1 - η := sub_pos.mpr hη₁
  refine (banachDirectedGap_le_iff (div_nonneg hη₀ hsub_pos.le)).mpr fun y hy hnorm ↦ ?_
  set x : M := L.symm ⟨y, hy⟩
  have hLx : (L x : E) = y := congrArg Subtype.val (L.apply_symm_apply ⟨y, hy⟩)
  have hx_bound : ‖(x : E)‖ ≤ 1 / (1 - η) := by
    rw [le_div_iff₀ hsub_pos]
    have htri : ‖(x : E)‖ ≤ ‖y‖ + ‖(x : E) - y‖ := by
      simpa [add_sub_cancel] using norm_add_le y ((x : E) - y)
    have hdiff : ‖(x : E) - y‖ ≤ η * ‖(x : E)‖ := by
      simpa [hLx] using hL x
    linarith
  calc Metric.infDist y (M : Set E)
      ≤ dist y (x : E) := Metric.infDist_le_dist_of_mem x.2
    _ = ‖(x : E) - (L x : E)‖ := by rw [dist_comm, dist_eq_norm, hLx]
    _ ≤ η * ‖(x : E)‖ := hL x
    _ ≤ η * (1 / (1 - η)) := mul_le_mul_of_nonneg_left hx_bound hη₀
    _ = η / (1 - η) := mul_one_div η (1 - η)

/-- **Perturbed linear equivalence gap lemma.** If `L : M ≃ₗ[𝕜] N` satisfies
`‖x - L x‖ ≤ η * ‖x‖` for all `x : M` with `0 ≤ η < 1`, then `banachGap M N ≤ η / (1 - η)`. -/
theorem banachGap_le_of_linearEquiv_approx {M N : _root_.Submodule 𝕜 E} (L : M ≃ₗ[𝕜] N)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hL : ∀ x : M, ‖(x : E) - (L x : E)‖ ≤ η * ‖(x : E)‖) :
    banachGap M N ≤ η / (1 - η) := by
  have hsub_pos : 0 < 1 - η := sub_pos.mpr hη₁
  have hle_div : η ≤ η / (1 - η) := by
    rw [le_div_iff₀ hsub_pos]
    nlinarith
  exact max_le ((banachDirectedGap_le_of_linearEquiv_approx L hη₀ hL).trans hle_div)
    (banachDirectedGap_symm_le_of_linearEquiv_approx L hη₀ hη₁ hL)

/-- Quantitative half-radius corollary of
`PaperLib.Submodule.banachGap_le_of_linearEquiv_approx`: when `0 ≤ η ≤ 1 / 2`,
`banachGap M N ≤ 2 * η`. -/
theorem banachGap_le_two_mul_of_linearEquiv_approx {M N : _root_.Submodule 𝕜 E} (L : M ≃ₗ[𝕜] N)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hL : ∀ x : M, ‖(x : E) - (L x : E)‖ ≤ η * ‖(x : E)‖) :
    banachGap M N ≤ 2 * η := by
  have hη₁ : η < 1 := by linarith
  have hsub_pos : 0 < 1 - η := sub_pos.mpr hη₁
  refine (banachGap_le_of_linearEquiv_approx L hη₀ hη₁ hL).trans ?_
  rw [div_le_iff₀ hsub_pos]
  nlinarith

/-- For a continuous idempotent `P : E →L[𝕜] E` and any `Q : E →L[𝕜] E`, the directed gap from
`range P` to `range Q` is bounded above by `‖P - Q‖`. -/
theorem banachDirectedGap_range_idem_le {P Q : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    banachDirectedGap (LinearMap.range P.toLinearMap) (LinearMap.range Q.toLinearMap) ≤
      ‖P - Q‖ := by
  refine (banachDirectedGap_le_iff (norm_nonneg (P - Q))).mpr ?_
  rintro _ ⟨w, rfl⟩ hnorm
  have hPw_norm : ‖P w‖ = 1 := by simpa using hnorm
  have hPy : P (P w) = P w := by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hP.eq w
  calc Metric.infDist (P w) (LinearMap.range Q.toLinearMap : Set E)
      ≤ dist (P w) (Q (P w)) := Metric.infDist_le_dist_of_mem ⟨P w, rfl⟩
    _ = ‖(P - Q) (P w)‖ := by rw [dist_eq_norm, sub_apply, hPy]
    _ ≤ ‖P - Q‖ * ‖P w‖ := ContinuousLinearMap.le_opNorm (P - Q) (P w)
    _ = ‖P - Q‖ := by rw [hPw_norm, mul_one]

/-- **Gap bound between ranges of bounded idempotents:** for idempotents `P, Q : E →L[𝕜] E`,
`banachGap (range P) (range Q) ≤ ‖P - Q‖`. -/
theorem banachGap_range_idem_le {P Q : E →L[𝕜] E} (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) :
    banachGap (LinearMap.range P.toLinearMap) (LinearMap.range Q.toLinearMap) ≤ ‖P - Q‖ :=
  max_le (banachDirectedGap_range_idem_le hP)
    ((banachDirectedGap_range_idem_le hQ).trans_eq (norm_sub_rev Q P))

end Basic

end PaperLib.Submodule

/-! ## 3. Idempotent Projection Distance Bridge -/

namespace PaperLib.ContinuousLinearMap

section IdempotentBridge

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Idempotent projection distance bridge:** for any bounded idempotent `P : E →L[𝕜] E` and any
`y ∈ E`, `‖y - P y‖ ≤ ‖1 - P‖ * Metric.infDist y (range P)`. -/
theorem norm_sub_idem_apply_le_infDist {P : E →L[𝕜] E} (hP : IsIdempotentElem P) (y : E) :
    ‖y - P y‖ ≤ ‖1 - P‖ * Metric.infDist y (LinearMap.range P.toLinearMap : Set E) := by
  have hpoint : ∀ z ∈ (LinearMap.range P.toLinearMap : Set E),
      ‖y - P y‖ ≤ ‖1 - P‖ * dist y z := by
    rintro z ⟨w, rfl⟩
    have hPz : P (P w) = P w := by
      simpa only [mul_apply_eq_comp, _root_.ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun hP.eq w
    have hsub : y - P y = (1 - P) (y - P w) := by
      simp [map_sub, hPz]
    rw [hsub, dist_eq_norm]
    exact _root_.ContinuousLinearMap.le_opNorm (1 - P) (y - P w)
  rcases eq_or_lt_of_le (norm_nonneg (1 - P)) with h0 | hpos
  · have hy0 : ‖y - P y‖ ≤ 0 := by
      simpa [← h0] using hpoint 0 (LinearMap.range P.toLinearMap).zero_mem
    have hzero : ‖y - P y‖ = 0 := le_antisymm hy0 (norm_nonneg _)
    simp [hzero, ← h0]
  · rw [← div_le_iff₀' hpos]
    refine (Metric.le_infDist ⟨0, (LinearMap.range P.toLinearMap).zero_mem⟩).mpr fun z hz ↦ ?_
    exact (div_le_iff₀' hpos).mpr (hpoint z hz)

/-- For a bounded idempotent `P : E →L[𝕜] E` and any `y ∈ Y`,
`‖y - P y‖ ≤ ‖1 - P‖ * PaperLib.Submodule.banachDirectedGap Y (range P) * ‖y‖`. -/
theorem norm_sub_idem_apply_le_banachDirectedGap {P : E →L[𝕜] E} (hP : IsIdempotentElem P)
    {Y : _root_.Submodule 𝕜 E} {y : E} (hy : y ∈ Y) :
    ‖y - P y‖ ≤
      ‖1 - P‖ * PaperLib.Submodule.banachDirectedGap Y (LinearMap.range P.toLinearMap) * ‖y‖ := by
  rw [mul_assoc]
  exact (norm_sub_idem_apply_le_infDist hP y).trans
    (mul_le_mul_of_nonneg_left (PaperLib.Submodule.infDist_le_banachDirectedGap_mul_norm hy)
      (norm_nonneg (1 - P)))

/-- For a bounded idempotent `P : E →L[𝕜] E` and any `y ∈ Y`,
`‖y - P y‖ ≤ ‖1 - P‖ * PaperLib.Submodule.banachGap (range P) Y * ‖y‖`. -/
theorem norm_sub_idem_apply_le_banachGap {P : E →L[𝕜] E} (hP : IsIdempotentElem P)
    {Y : _root_.Submodule 𝕜 E} {y : E} (hy : y ∈ Y) :
    ‖y - P y‖ ≤
      ‖1 - P‖ * PaperLib.Submodule.banachGap (LinearMap.range P.toLinearMap) Y * ‖y‖ := by
  refine (norm_sub_idem_apply_le_banachDirectedGap hP hy).trans ?_
  gcongr
  exact PaperLib.Submodule.le_banachGap_right (LinearMap.range P.toLinearMap) Y

end IdempotentBridge

end PaperLib.ContinuousLinearMap

/-! ## 4. Concrete Witnesses on `(Fin 2 → ℂ, ‖·‖_∞)` -/

section Fin2Witnesses

private lemma norm_vec_one_one : ‖(![1, 1] : Fin 2 → ℂ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (Fin.forall_fin_two.mpr ?_)
    simp
  · simpa using norm_le_pi_norm (![1, 1] : Fin 2 → ℂ) 0

private lemma norm_vec_one_zero : ‖(![1, 0] : Fin 2 → ℂ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (Fin.forall_fin_two.mpr ?_)
    simp
  · simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℂ) 0

namespace PaperLib.Submodule

/-- On `Fin 2 → ℂ` with the supremum norm, the directed gap from `ℂ · (1, 1)` to `ℂ · (1, 0)`
equals `1`. -/
theorem banachDirectedGap_span_one_one_one_zero :
    banachDirectedGap (_root_.Submodule.span ℂ ({![1, 1]} : Set (Fin 2 → ℂ)))
      (_root_.Submodule.span ℂ {![1, 0]}) = 1 := by
  set Y : _root_.Submodule ℂ (Fin 2 → ℂ) := _root_.Submodule.span ℂ {![1, 1]}
  set Z : _root_.Submodule ℂ (Fin 2 → ℂ) := _root_.Submodule.span ℂ {![1, 0]}
  refine le_antisymm (banachDirectedGap_le_one Y Z) ?_
  have hy_mem : (![1, 1] : Fin 2 → ℂ) ∈ Y := _root_.Submodule.subset_span (mem_singleton _)
  refine le_trans ?_ (le_banachDirectedGap_of_mem (Z := Z) hy_mem norm_vec_one_one)
  refine (Metric.le_infDist ⟨0, Z.zero_mem⟩).mpr fun z hz ↦ ?_
  obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hz
  rw [dist_eq_norm]
  set d : Fin 2 → ℂ := ![1, 1] - c • ![1, 0]
  calc (1 : ℝ)
      = ‖d 1‖ := by simp [d]
    _ ≤ ‖d‖ := norm_le_pi_norm d 1

/-- On `Fin 2 → ℂ` with the supremum norm, the directed gap from `ℂ · (1, 0)` to `ℂ · (1, 1)`
equals `1 / 2`. -/
theorem banachDirectedGap_span_one_zero_one_one :
    banachDirectedGap (_root_.Submodule.span ℂ ({![1, 0]} : Set (Fin 2 → ℂ)))
      (_root_.Submodule.span ℂ {![1, 1]}) = 1 / 2 := by
  set Y : _root_.Submodule ℂ (Fin 2 → ℂ) := _root_.Submodule.span ℂ {![1, 1]}
  set Z : _root_.Submodule ℂ (Fin 2 → ℂ) := _root_.Submodule.span ℂ {![1, 0]}
  refine le_antisymm ?_ ?_
  · refine (banachDirectedGap_le_iff (by positivity)).mpr fun z hz hnorm ↦ ?_
    obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hz
    have hc : ‖c‖ = 1 := by
      rw [norm_smul, norm_vec_one_zero, mul_one] at hnorm
      exact hnorm
    have hy_mem : (c / 2) • (![1, 1] : Fin 2 → ℂ) ∈ Y :=
      Y.smul_mem (c / 2) (_root_.Submodule.subset_span (mem_singleton _))
    refine (Metric.infDist_le_dist_of_mem hy_mem).trans ?_
    rw [dist_eq_norm]
    set d : Fin 2 → ℂ := c • ![1, 0] - (c / 2) • ![1, 1]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · have h0 : d 0 = c / 2 := by
        simp [d]; ring
      rw [h0, norm_div, Complex.norm_ofNat, hc]
    · have h1 : d 1 = -(c / 2) := by
        simp [d]
      rw [h1, norm_neg, norm_div, Complex.norm_ofNat, hc]
  · have hz_mem : (![1, 0] : Fin 2 → ℂ) ∈ Z := _root_.Submodule.subset_span (mem_singleton _)
    refine le_trans ?_ (le_banachDirectedGap_of_mem (Z := Y) hz_mem norm_vec_one_zero)
    refine (Metric.le_infDist ⟨0, Y.zero_mem⟩).mpr fun y hy ↦ ?_
    obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hy
    rw [dist_eq_norm]
    set d : Fin 2 → ℂ := ![1, 0] - c • ![1, 1]
    have h0 : ‖(1 : ℂ) - c‖ ≤ ‖d‖ := by
      have h := norm_le_pi_norm d 0
      have hd0 : d 0 = 1 - c := by simp [d]
      rwa [hd0] at h
    have h1 : ‖c‖ ≤ ‖d‖ := by
      have h := norm_le_pi_norm d 1
      have hd1 : d 1 = -c := by simp [d]
      rwa [hd1, norm_neg] at h
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - c‖ + ‖c‖ := by
      simpa using norm_add_le ((1 : ℂ) - c) c
    linarith

/-- **Asymmetry witness on `(Fin 2 → ℂ, ‖·‖_∞)`:** the `1`-dimensional subspaces `ℂ · (1, 1)` and
`ℂ · (1, 0)` satisfy `δ(Y, Z) = 1 ≠ 1 / 2 = δ(Z, Y)`. -/
theorem banachDirectedGap_span_fin2_asymmetry :
    banachDirectedGap (_root_.Submodule.span ℂ ({![1, 1]} : Set (Fin 2 → ℂ)))
      (_root_.Submodule.span ℂ {![1, 0]}) ≠
    banachDirectedGap (_root_.Submodule.span ℂ ({![1, 0]} : Set (Fin 2 → ℂ)))
      (_root_.Submodule.span ℂ {![1, 1]}) := by
  rw [banachDirectedGap_span_one_one_one_zero, banachDirectedGap_span_one_zero_one_one]
  norm_num

end PaperLib.Submodule

namespace PaperLib.ContinuousLinearMap

/-- Non-orthogonal bounded idempotent `P(z₀, z₁) = (z₀ + 2 z₁, 0)` on `Fin 2 → ℂ`. -/
def obliqueIdemFin2 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  _root_.ContinuousLinearMap.pi
    ![_root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
        (2 : ℂ) • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1,
      0]

theorem obliqueIdemFin2_def :
    obliqueIdemFin2 =
      _root_.ContinuousLinearMap.pi
        ![_root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
            (2 : ℂ) • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1,
          0] :=
  (rfl)

@[simp, grind =]
theorem obliqueIdemFin2_apply_zero (z : Fin 2 → ℂ) : obliqueIdemFin2 z 0 = z 0 + 2 * z 1 := by
  simp [obliqueIdemFin2]

@[simp, grind =]
theorem obliqueIdemFin2_apply_one (z : Fin 2 → ℂ) : obliqueIdemFin2 z 1 = 0 := by
  simp [obliqueIdemFin2]

/-- `PaperLib.ContinuousLinearMap.obliqueIdemFin2` is an idempotent operator (`P * P = P`). -/
theorem isIdempotentElem_obliqueIdemFin2 : IsIdempotentElem obliqueIdemFin2 := by
  change obliqueIdemFin2 * obliqueIdemFin2 = obliqueIdemFin2
  ext z i
  fin_cases i <;> simp

/-- The range of `PaperLib.ContinuousLinearMap.obliqueIdemFin2` is `ℂ · (1, 0)`. -/
theorem range_obliqueIdemFin2 :
    LinearMap.range obliqueIdemFin2.toLinearMap =
      _root_.Submodule.span ℂ ({![1, 0]} : Set (Fin 2 → ℂ)) := by
  ext z
  simp only [LinearMap.mem_range, _root_.ContinuousLinearMap.coe_coe,
    _root_.Submodule.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w 0 + 2 * w 1, ?_⟩
    ext i
    fin_cases i <;> simp
  · rintro ⟨c, rfl⟩
    refine ⟨![c, 0], ?_⟩
    ext i
    fin_cases i <;> simp

/-- The complementary projection `1 - obliqueIdemFin2` has operator norm `2` on
`(Fin 2 → ℂ, ‖·‖_∞)`. -/
theorem norm_one_sub_obliqueIdemFin2 :
    ‖(1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) - obliqueIdemFin2‖ = 2 := by
  set Q : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := 1 - obliqueIdemFin2
  refine le_antisymm ?_ ?_
  · refine Q.opNorm_le_bound (by positivity) fun z ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg z))).mpr
      (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · have h0 : Q z 0 = -(2 * z 1) := by simp [Q]
      rw [h0, norm_neg, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z 1) (by positivity)
    · have h1 : Q z 1 = z 1 := by simp [Q]
      rw [h1]
      linarith [norm_le_pi_norm z 1, norm_nonneg z]
  · set y : Fin 2 → ℂ := ![1, 1]
    have h0 : Q y 0 = -2 := by simp [Q, y]
    have hle : (2 : ℝ) ≤ ‖Q y‖ := by
      have h := norm_le_pi_norm (Q y) 0
      rw [h0] at h
      norm_num at h
      exact h
    calc (2 : ℝ)
        ≤ ‖Q y‖ := hle
      _ ≤ ‖Q‖ * ‖y‖ := Q.le_opNorm y
      _ = ‖Q‖ := by rw [norm_vec_one_one, mul_one]

-- **Sharpness witness for the `‖1 - P‖` factor on `(Fin 2 → ℂ, ‖·‖_∞)`:** for the bounded
-- idempotent `P = obliqueIdemFin2` and unit vector `y = (1, 1) ∈ Q_sub := ℂ · (1, 1)`, one has
-- `PaperLib.Submodule.banachGap (range P) Q_sub = 1 < 2 = ‖y - P y‖ =`
-- `‖1 - P‖ * PaperLib.Submodule.banachGap (range P) Q_sub * ‖y‖`.
private theorem banachGap_lt_norm_sub_obliqueIdemFin2_witness :
    let P := obliqueIdemFin2
    let Q_sub : _root_.Submodule ℂ (Fin 2 → ℂ) := _root_.Submodule.span ℂ {![1, 1]}
    let y : Fin 2 → ℂ := ![1, 1]
    IsIdempotentElem P ∧ y ∈ Q_sub ∧ ‖y‖ = 1 ∧ ‖1 - P‖ = 2 ∧
      PaperLib.Submodule.banachGap (LinearMap.range P.toLinearMap) Q_sub = 1 ∧
      ‖y - P y‖ = 2 ∧
      PaperLib.Submodule.banachGap (LinearMap.range P.toLinearMap) Q_sub < ‖y - P y‖ := by
  intro P Q_sub y
  have hgap : PaperLib.Submodule.banachGap (LinearMap.range P.toLinearMap) Q_sub = 1 := by
    rw [range_obliqueIdemFin2, PaperLib.Submodule.banachGap_def,
      PaperLib.Submodule.banachDirectedGap_span_one_zero_one_one,
      PaperLib.Submodule.banachDirectedGap_span_one_one_one_zero]
    norm_num
  have hnorm_diff : ‖y - P y‖ = 2 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · have h0 : (y - P y) 0 = -2 := by simp [y, P]
        rw [h0]; norm_num
      · have h1 : (y - P y) 1 = 1 := by simp [y, P]
        rw [h1]; norm_num
    · have h0 : (y - P y) 0 = -2 := by simp [y, P]
      have hle := norm_le_pi_norm (y - P y) 0
      rw [h0] at hle
      norm_num at hle
      exact hle
  refine ⟨isIdempotentElem_obliqueIdemFin2, _root_.Submodule.subset_span (mem_singleton _),
    norm_vec_one_one, norm_one_sub_obliqueIdemFin2, hgap, hnorm_diff, ?_⟩
  rw [hgap, hnorm_diff]
  norm_num

end PaperLib.ContinuousLinearMap

end Fin2Witnesses
