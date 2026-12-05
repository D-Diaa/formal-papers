module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowConjugacy
public import PaperLib.Dynamics.Complex.FiberedPolynomial

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Planar Quasicircles, Closed Quasidisks, and Sester's Fibered Quasicircle Theorem

This module introduces planar $K$-quasicircles (`Complex.IsKQuasicircle`), quasicircles
(`Complex.IsQuasicircle`), and closed $K$-quasidisks (`Complex.IsClosedKQuasidisk`) on canonical
`Complex.IsQuasiconformalHomeomorphOn` homeomorphisms of $\mathbb{C}$, and proves Sester's
uniform degree-$d$ fibered quasicircle straightening theorem unconditionally in Lean with standard
axioms via
iterated $C^1$ damped-translation collar surgery, invariant Beltrami pullback, and the
unconditional Ahlfors–Bers–Stoilow straightening theorems in
`PaperLib.Analysis.CoronaCauchyBeltrami.StoilowConjugacy`.

## Main declarations

- Planar quasicircles and closed quasidisks: `Complex.IsKQuasicircle`, `Complex.IsQuasicircle`,
  `Complex.IsClosedKQuasidisk`, `Complex.isKQuasicircle_unitSphere`,
  `Complex.IsKQuasicircle.mono`, `Complex.IsKQuasicircle.affineImage`,
  `Complex.IsClosedKQuasidisk.frontier_isKQuasicircle`, `Complex.IsClosedKQuasidisk.affineImage`,
  `Complex.not_isKQuasicircle_of_not_isConnected`, `Complex.not_isQuasicircle_of_not_isConnected`
- Unconditional fibered quasicircle straightening:
  `Dynamics.exists_isClosedKQuasidisk_fiberFilledJulia`,
  `Dynamics.exists_isKQuasicircle_fiberJulia`,
  `Dynamics.exists_isClosedKQuasidisk_fiberFilledJulia_of_sSup_lt`,
  `Dynamics.exists_isKQuasicircle_fiberJulia_of_sSup_lt`,
  `Dynamics.exists_isKQuasicircle_fiberJulia_of_norm_lt`
- Concrete witnesses: `Dynamics.witness_fibered_quasicircle_zero`,
  `Dynamics.witness_fiberJulia_not_isQuasicircle`
-/

@[expose] public section

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate

/-! ### Planar Quasicircles and Closed Quasidisks -/

namespace Complex

section QuasicircleAndQuasidisk

/-- A subset $S \subseteq \mathbb{C}$ is a *planar $K$-quasicircle* if it is the image of the unit
circle $S^1 = \{z \in \mathbb{C} \mid \|z\| = 1\}$ under a global analytic $K$-quasiconformal
self-homeomorphism of $\mathbb{C}$. -/
def IsKQuasicircle (K : ℝ) (S : Set ℂ) : Prop :=
  ∃ ρ : ℂ ≃ₜ ℂ, IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ ∧ S = ρ '' Metric.sphere 0 1

lemma isKQuasicircle_def (K : ℝ) (S : Set ℂ) : IsKQuasicircle K S =
    (∃ ρ : ℂ ≃ₜ ℂ, IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ ∧
      S = ρ '' Metric.sphere 0 1) := rfl

@[simp, grind =]
lemma isKQuasicircle_iff {K : ℝ} {S : Set ℂ} : IsKQuasicircle K S ↔
    ∃ ρ : ℂ ≃ₜ ℂ, IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ ∧
      S = ρ '' Metric.sphere 0 1 := Iff.rfl

/-- A subset $S \subseteq \mathbb{C}$ is a *planar quasicircle* if it is a $K$-quasicircle for
some $K \ge 1$. -/
def IsQuasicircle (S : Set ℂ) : Prop := ∃ K : ℝ, IsKQuasicircle K S

lemma isQuasicircle_def (S : Set ℂ) : IsQuasicircle S = (∃ K : ℝ, IsKQuasicircle K S) := rfl

@[simp, grind =]
lemma isQuasicircle_iff {S : Set ℂ} : IsQuasicircle S ↔ ∃ K : ℝ, IsKQuasicircle K S := Iff.rfl

/-- A subset $S \subseteq \mathbb{C}$ is a *closed $K$-quasidisk* if it is the image of the closed
unit disk $\overline{B}(0, 1)$ under a global analytic $K$-quasiconformal self-homeomorphism of
$\mathbb{C}$. -/
def IsClosedKQuasidisk (K : ℝ) (S : Set ℂ) : Prop :=
  ∃ ρ : ℂ ≃ₜ ℂ, IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ ∧
    S = ρ '' Metric.closedBall 0 1

lemma isClosedKQuasidisk_def (K : ℝ) (S : Set ℂ) : IsClosedKQuasidisk K S =
    (∃ ρ : ℂ ≃ₜ ℂ, IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ ∧
      S = ρ '' Metric.closedBall 0 1) := rfl

@[simp, grind =]
lemma isClosedKQuasidisk_iff {K : ℝ} {S : Set ℂ} : IsClosedKQuasidisk K S ↔
    ∃ ρ : ℂ ≃ₜ ℂ, IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ ∧
      S = ρ '' Metric.closedBall 0 1 := Iff.rfl

private lemma isQuasiconformalHomeomorphOn_mono {K₁ K₂ : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHomeomorphOn K₁ f Ω Ω') (hle : K₁ ≤ K₂) :
    IsQuasiconformalHomeomorphOn K₂ f Ω Ω' := by
  rw [isQuasiconformalHomeomorphOn_iff]
  refine ⟨h.one_le.trans hle, h.exists_homeomorph, h.isACLOn, h.locallyIntegrableOn,
    h.ae_differentiableAt, h.ae_complexJacobian_pos, ?_⟩
  filter_upwards [h.ae_norm_planarWirtingerDerivBar_le] with z hz using hz.trans
    (mul_le_mul_of_nonneg_right (beltramiEccentricity_mono (by linarith [h.one_le]) hle)
      (norm_nonneg _))

private noncomputable def affineHomeomorph {a : ℂ} (ha : a ≠ 0) (b : ℂ) : ℂ ≃ₜ ℂ where
  toFun z := a * z + b
  invFun w := a⁻¹ * (w - b)
  left_inv z := by simp [ha]
  right_inv w := by simp [ha]
  continuous_toFun := (continuous_const.mul continuous_id).add continuous_const
  continuous_invFun := continuous_const.mul (continuous_id.sub continuous_const)

private lemma isQuasiconformalHomeomorphOn_affine_comp {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsQuasiconformalHomeomorphOn K (ρ.trans (affineHomeomorph ha b)) Set.univ Set.univ := by
  let A : ℂ → ℂ := fun w ↦ a * w + b
  have hA_hd (w : ℂ) : HasDerivAt A a w := by
    simpa [A] using ((hasDerivAt_id w).const_mul a).add_const b
  have hA_diff : Differentiable ℂ A := fun w ↦ (hA_hd w).differentiableAt
  have hA_c1 : ContDiff ℝ 1 A :=
    ((contDiff_const (𝕜 := ℂ).mul (contDiff_id (𝕜 := ℂ))).add
      (contDiff_const (𝕜 := ℂ))).restrict_scalars ℝ
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  change IsQuasiconformalHomeomorphOn K (A ∘ ρ) Set.univ Set.univ
  rw [isQuasiconformalHomeomorphOn_iff]
  refine ⟨hqc.one_le,
    ⟨(Homeomorph.Set.univ ℂ).trans
      ((ρ.trans (affineHomeomorph ha b)).trans (Homeomorph.Set.univ ℂ).symm), fun _ ↦ rfl⟩,
    isACLOn_comp_left_contDiffOn hqc.isACLOn ρ.continuous.continuousOn (mapsTo_univ _ _)
      hA_c1.contDiffOn isOpen_univ, ?_, ?_, ?_, ?_⟩
  · have hae : (‖a‖ ^ 2 • fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2) =ᵐ[volume.restrict Set.univ]
        fun z : ℂ ↦ ‖fderiv ℝ (A ∘ ρ) z‖ ^ 2 := by
      filter_upwards [hqc.ae_differentiableAt] with z hdz
      have hfd : HasFDerivAt (A ∘ ρ) (a • fderiv ℝ (ρ : ℂ → ℂ) z) z := by
        simpa only [Function.comp_def, A, Pi.smul_apply, smul_eq_mul] using
          (hdz.hasFDerivAt.const_smul a).add_const b
      rw [hfd.fderiv, norm_smul, mul_pow, Pi.smul_apply, smul_eq_mul]
    intro z _; obtain ⟨s, hs, hint⟩ := (hqc.locallyIntegrableOn.smul (‖a‖ ^ 2)) z (mem_univ z)
    exact ⟨s, hs, hint.congr (ae_restrict_of_ae_restrict_of_subset (Set.subset_univ s) hae)⟩
  · filter_upwards [hqc.ae_differentiableAt] with z hz using
      ((hA_diff (ρ z)).restrictScalars ℝ).comp z hz
  · filter_upwards [hqc.ae_differentiableAt, hqc.ae_complexJacobian_pos] with z hdz hJ
    rw [complexJacobian_apply, planarWirtingerDeriv_comp_of_differentiableAt_left (hA_diff _) hdz,
      planarWirtingerDerivBar_comp_of_differentiableAt_left (hA_diff _) hdz, (hA_hd _).deriv,
      norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub, ← complexJacobian_apply]
    exact mul_pos (sq_pos_of_pos ha_pos) hJ
  · filter_upwards [hqc.ae_differentiableAt, hqc.ae_norm_planarWirtingerDerivBar_le] with z hdz hle
    rw [planarWirtingerDeriv_comp_of_differentiableAt_left (hA_diff _) hdz,
      planarWirtingerDerivBar_comp_of_differentiableAt_left (hA_diff _) hdz, (hA_hd _).deriv,
      norm_mul, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hle ha_pos.le]

/-- The unit circle $S^1 \subseteq \mathbb{C}$ is a $K$-quasicircle for every $K \ge 1$. -/
theorem isKQuasicircle_unitSphere {K : ℝ} (hK : 1 ≤ K) :
    IsKQuasicircle K (Metric.sphere (0 : ℂ) 1) :=
  ⟨Homeomorph.refl ℂ, isQuasiconformalHomeomorphOn_id hK Set.univ, by simp⟩

/-- Every $K$-quasicircle has dilatation $1 \le K$. -/
theorem IsKQuasicircle.one_le {K : ℝ} {S : Set ℂ} (hS : IsKQuasicircle K S) : 1 ≤ K :=
  let ⟨_, hqc, _⟩ := hS; hqc.one_le

/-- Monotonicity of `Complex.IsKQuasicircle` in the dilatation bound $K$. -/
theorem IsKQuasicircle.mono {K₁ K₂ : ℝ} {S : Set ℂ} (hS : IsKQuasicircle K₁ S) (hle : K₁ ≤ K₂) :
    IsKQuasicircle K₂ S :=
  let ⟨ρ, hqc, hEq⟩ := hS; ⟨ρ, isQuasiconformalHomeomorphOn_mono hqc hle, hEq⟩

/-- Every $K$-quasicircle is compact. -/
theorem IsKQuasicircle.isCompact {K : ℝ} {S : Set ℂ} (hS : IsKQuasicircle K S) : IsCompact S :=
  let ⟨ρ, _, hEq⟩ := hS; hEq ▸ (isCompact_sphere (0 : ℂ) 1).image ρ.continuous

/-- Every $K$-quasicircle is connected. -/
theorem IsKQuasicircle.isConnected {K : ℝ} {S : Set ℂ} (hS : IsKQuasicircle K S) : IsConnected S :=
  let ⟨ρ, _, hEq⟩ := hS
  hEq ▸ (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)
    zero_le_one).image ρ ρ.continuous.continuousOn

/-- Every $K$-quasicircle is nonempty. -/
theorem IsKQuasicircle.nonempty {K : ℝ} {S : Set ℂ} (hS : IsKQuasicircle K S) : S.Nonempty :=
  hS.isConnected.nonempty

/-- Invariance of `Complex.IsKQuasicircle` under nondegenerate complex affine maps
$z \mapsto a z + b$ ($a \neq 0$). -/
theorem IsKQuasicircle.affineImage {K : ℝ} {S : Set ℂ} (hS : IsKQuasicircle K S)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) : IsKQuasicircle K ((fun z : ℂ ↦ a * z + b) '' S) :=
  let ⟨ρ, hqc, hEq⟩ := hS
  ⟨ρ.trans (affineHomeomorph ha b), isQuasiconformalHomeomorphOn_affine_comp hqc ha b,
    by rw [hEq, ← Set.image_comp]; rfl⟩

/-- No disconnected subset of $\mathbb{C}$ is a $K$-quasicircle. -/
theorem not_isKQuasicircle_of_not_isConnected {K : ℝ} {S : Set ℂ} (h : ¬ IsConnected S) :
    ¬ IsKQuasicircle K S := fun hS ↦ h hS.isConnected

/-- Every $K$-quasicircle is a quasicircle. -/
theorem IsKQuasicircle.isQuasicircle {K : ℝ} {S : Set ℂ} (hS : IsKQuasicircle K S) :
    IsQuasicircle S := ⟨K, hS⟩

/-- The unit circle $S^1 \subseteq \mathbb{C}$ is a quasicircle. -/
theorem isQuasicircle_unitSphere : IsQuasicircle (Metric.sphere (0 : ℂ) 1) :=
  (isKQuasicircle_unitSphere le_rfl).isQuasicircle

/-- Every quasicircle is compact. -/
theorem IsQuasicircle.isCompact {S : Set ℂ} (hS : IsQuasicircle S) : IsCompact S :=
  let ⟨_, hK⟩ := hS; hK.isCompact

/-- Every quasicircle is connected. -/
theorem IsQuasicircle.isConnected {S : Set ℂ} (hS : IsQuasicircle S) : IsConnected S :=
  let ⟨_, hK⟩ := hS; hK.isConnected

/-- Every quasicircle is nonempty. -/
theorem IsQuasicircle.nonempty {S : Set ℂ} (hS : IsQuasicircle S) : S.Nonempty :=
  hS.isConnected.nonempty

/-- Invariance of `Complex.IsQuasicircle` under nondegenerate complex affine maps
$z \mapsto a z + b$ ($a \neq 0$). -/
theorem IsQuasicircle.affineImage {S : Set ℂ} (hS : IsQuasicircle S)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) : IsQuasicircle ((fun z : ℂ ↦ a * z + b) '' S) :=
  let ⟨K, hK⟩ := hS; ⟨K, hK.affineImage ha b⟩

/-- No disconnected subset of $\mathbb{C}$ is a quasicircle. -/
theorem not_isQuasicircle_of_not_isConnected {S : Set ℂ} (h : ¬ IsConnected S) :
    ¬ IsQuasicircle S := fun hS ↦ h hS.isConnected

/-- The closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{C}$ is a closed $K$-quasidisk for
every $K \ge 1$. -/
theorem isClosedKQuasidisk_closedUnitBall {K : ℝ} (hK : 1 ≤ K) :
    IsClosedKQuasidisk K (Metric.closedBall (0 : ℂ) 1) :=
  ⟨Homeomorph.refl ℂ, isQuasiconformalHomeomorphOn_id hK Set.univ, by simp⟩

/-- Every closed $K$-quasidisk has dilatation $1 \le K$. -/
theorem IsClosedKQuasidisk.one_le {K : ℝ} {S : Set ℂ} (hS : IsClosedKQuasidisk K S) : 1 ≤ K :=
  let ⟨_, hqc, _⟩ := hS; hqc.one_le

/-- Monotonicity of `Complex.IsClosedKQuasidisk` in the dilatation bound $K$. -/
theorem IsClosedKQuasidisk.mono {K₁ K₂ : ℝ} {S : Set ℂ} (hS : IsClosedKQuasidisk K₁ S)
    (hle : K₁ ≤ K₂) : IsClosedKQuasidisk K₂ S :=
  let ⟨ρ, hqc, hEq⟩ := hS; ⟨ρ, isQuasiconformalHomeomorphOn_mono hqc hle, hEq⟩

/-- Every closed $K$-quasidisk is compact. -/
theorem IsClosedKQuasidisk.isCompact {K : ℝ} {S : Set ℂ} (hS : IsClosedKQuasidisk K S) :
    IsCompact S :=
  let ⟨ρ, _, hEq⟩ := hS; hEq ▸ (isCompact_closedBall (0 : ℂ) 1).image ρ.continuous

/-- Every closed $K$-quasidisk is connected. -/
theorem IsClosedKQuasidisk.isConnected {K : ℝ} {S : Set ℂ} (hS : IsClosedKQuasidisk K S) :
    IsConnected S :=
  let ⟨ρ, _, hEq⟩ := hS
  hEq ▸ ((convex_closedBall (0 : ℂ) 1).isConnected
    (nonempty_closedBall.mpr zero_le_one)).image ρ ρ.continuous.continuousOn

/-- Every closed $K$-quasidisk is nonempty. -/
theorem IsClosedKQuasidisk.nonempty {K : ℝ} {S : Set ℂ} (hS : IsClosedKQuasidisk K S) :
    S.Nonempty := hS.isConnected.nonempty

/-- The topological frontier of a closed $K$-quasidisk is a $K$-quasicircle. -/
theorem IsClosedKQuasidisk.frontier_isKQuasicircle {K : ℝ} {S : Set ℂ}
    (hS : IsClosedKQuasidisk K S) : IsKQuasicircle K (frontier S) :=
  let ⟨ρ, hqc, hEq⟩ := hS
  ⟨ρ, hqc, by rw [hEq, ← ρ.image_frontier, frontier_closedBall (0 : ℂ) one_ne_zero]⟩

/-- Invariance of `Complex.IsClosedKQuasidisk` under nondegenerate complex affine maps
$z \mapsto a z + b$ ($a \neq 0$). -/
theorem IsClosedKQuasidisk.affineImage {K : ℝ} {S : Set ℂ} (hS : IsClosedKQuasidisk K S)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) : IsClosedKQuasidisk K ((fun z : ℂ ↦ a * z + b) '' S) :=
  let ⟨ρ, hqc, hEq⟩ := hS
  ⟨ρ.trans (affineHomeomorph ha b), isQuasiconformalHomeomorphOn_affine_comp hqc ha b,
    by rw [hEq, ← Set.image_comp]; rfl⟩

end QuasicircleAndQuasidisk

end Complex

/-! ### Iterated Damped-Translation Collar Surgery and Fibered Straightening -/

namespace Dynamics

section CollarSurgery

private def hermiteClamp (s : ℝ) : ℝ := max 0 (min 1 s)

private def hermiteStep (s : ℝ) : ℝ := 1 - 3 * (hermiteClamp s) ^ 2 + 2 * (hermiteClamp s) ^ 3

private def hermiteStepDeriv (s : ℝ) : ℝ := -6 * hermiteClamp s + 6 * (hermiteClamp s) ^ 2

private lemma hermiteClamp_of_le_zero {s : ℝ} (hs : s ≤ 0) : hermiteClamp s = 0 := by
  rw [hermiteClamp, min_eq_right (hs.trans zero_le_one), max_eq_left hs]

private lemma hermiteClamp_of_one_le {s : ℝ} (hs : 1 ≤ s) : hermiteClamp s = 1 := by
  rw [hermiteClamp, min_eq_left hs, max_eq_right zero_le_one]

private lemma hermiteClamp_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : hermiteClamp s = s := by
  rw [hermiteClamp, min_eq_right h1, max_eq_right h0]

private lemma hermiteStep_of_le_zero {s : ℝ} (hs : s ≤ 0) : hermiteStep s = 1 := by
  rw [hermiteStep, hermiteClamp_of_le_zero hs]; norm_num

private lemma hermiteStep_of_one_le {s : ℝ} (hs : 1 ≤ s) : hermiteStep s = 0 := by
  rw [hermiteStep, hermiteClamp_of_one_le hs]; norm_num

private lemma hermiteStepDeriv_of_le_zero {s : ℝ} (hs : s ≤ 0) : hermiteStepDeriv s = 0 := by
  rw [hermiteStepDeriv, hermiteClamp_of_le_zero hs]; norm_num

private lemma hermiteStepDeriv_of_one_le {s : ℝ} (hs : 1 ≤ s) : hermiteStepDeriv s = 0 := by
  rw [hermiteStepDeriv, hermiteClamp_of_one_le hs]; norm_num

private lemma abs_hermiteStepDeriv_le (s : ℝ) : |hermiteStepDeriv s| ≤ 3 / 2 := by
  have h0 : 0 ≤ hermiteClamp s := le_max_left 0 _
  have h1 : hermiteClamp s ≤ 1 := max_le zero_le_one (min_le_left 1 s)
  rw [hermiteStepDeriv, abs_le]; constructor <;> nlinarith [sq_nonneg (hermiteClamp s - 1 / 2)]

private lemma hermiteStep_one_sub (s : ℝ) : hermiteStep (1 - s) = 1 - hermiteStep s := by
  have hcl : hermiteClamp (1 - s) = 1 - hermiteClamp s := by
    simp only [hermiteClamp]
    rcases le_total s 0 with h0 | h0
    · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0, min_eq_left (by linarith),
        max_eq_right zero_le_one]; ring
    · rcases le_total s 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_right h0, min_eq_right (by linarith),
          max_eq_right (by linarith)]
      · rw [min_eq_left h1, max_eq_right zero_le_one, min_eq_right (by linarith),
          max_eq_left (by linarith)]; ring
  rw [hermiteStep, hermiteStep, hcl]; ring

private lemma hasDerivAt_hermiteStep_zero : HasDerivAt hermiteStep 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' ?_ (by simpa using
    ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul (5 : ℝ))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
  rw [zero_add, hermiteStep_of_le_zero le_rfl, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  by_cases ht0 : t ≤ 0
  · rw [hermiteStep_of_le_zero ht0, sub_self, abs_zero, mul_zero]; positivity
  · push Not at ht0
    rw [hermiteStep, hermiteClamp_of_mem ht0.le ((le_abs_self t).trans ht.le),
      show 1 - 3 * t ^ 2 + 2 * t ^ 3 - 1 = t ^ 2 * (2 * t - 3) by ring, abs_mul, abs_pow,
      ← mul_assoc, show |t|⁻¹ * |t| ^ 2 = |t| by field_simp [(abs_pos.mpr ht0.ne').ne']]
    have hbd : |2 * t - 3| ≤ 5 := by rw [abs_le]; constructor <;> linarith [(abs_lt.mp ht).2]
    nlinarith [abs_nonneg t]

private lemma hasDerivAt_hermiteStep (s : ℝ) : HasDerivAt hermiteStep (hermiteStepDeriv s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs0
  · rw [hermiteStepDeriv_of_le_zero hs.le]
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun t ht ↦ hermiteStep_of_le_zero ht.le
  · rw [hermiteStepDeriv_of_le_zero le_rfl]; exact hasDerivAt_hermiteStep_zero
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) (-6 * s + 6 * s ^ 2) s := by
        simpa [sub_eq_add_neg] using (((hasDerivAt_const s (1 : ℝ)).fun_sub
          ((hasDerivAt_pow 2 s).const_mul (3 : ℝ))).fun_add
            ((hasDerivAt_pow 3 s).const_mul (2 : ℝ))).congr_deriv (by ring)
      rw [hermiteStepDeriv, hermiteClamp_of_mem hs0.le hs1.le]
      exact hpoly.congr_of_eventuallyEq <| Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1)
        fun t ht ↦ by rw [hermiteStep, hermiteClamp_of_mem ht.1.le ht.2.le]
    · rw [hermiteStepDeriv_of_one_le le_rfl]
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - hermiteStep (1 - t)) 0 1 := by
        simpa using ((show HasDerivAt hermiteStep 0 ((fun t : ℝ ↦ 1 - t) 1) by
          simpa using hasDerivAt_hermiteStep_zero).comp (1 : ℝ)
          (by simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1))).const_sub 1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only; rw [hermiteStep_one_sub]; ring)
    · rw [hermiteStepDeriv_of_one_le hs1.le]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioi_mem_nhds hs1) fun t ht ↦ hermiteStep_of_one_le ht.le

private lemma contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep := by
  have hc : Continuous hermiteClamp := continuous_const.max (continuous_const.min continuous_id)
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_hermiteStep s).differentiableAt, ?_⟩
  rw [show deriv hermiteStep = hermiteStepDeriv from
    funext fun s ↦ (hasDerivAt_hermiteStep s).deriv]
  exact (continuous_const.mul hc).add (continuous_const.mul (hc.pow 2))

private noncomputable def annularCutoff (a b t : ℝ) : ℝ := hermiteStep ((t - a) / (b - a))

private lemma annularCutoff_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    annularCutoff a b t = 1 :=
  hermiteStep_of_le_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)

private lemma annularCutoff_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    annularCutoff a b t = 0 :=
  hermiteStep_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))

private lemma hasDerivAt_annularCutoff {a b : ℝ} (t : ℝ) :
    HasDerivAt (annularCutoff a b) (hermiteStepDeriv ((t - a) / (b - a)) / (b - a)) t :=
  ((hasDerivAt_hermiteStep ((t - a) / (b - a))).comp t
    (by simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a))).congr_deriv (by ring)

private lemma contDiff_annularCutoff {a b : ℝ} : ContDiff ℝ 1 (annularCutoff a b) :=
  contDiff_hermiteStep.comp ((contDiff_id.sub contDiff_const).div_const (b - a))

private lemma deriv_annularCutoff_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    deriv (annularCutoff a b) t = 0 := by
  rw [(hasDerivAt_annularCutoff t).deriv, hermiteStepDeriv_of_le_zero
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le), zero_div]

private lemma deriv_annularCutoff_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    deriv (annularCutoff a b) t = 0 := by
  rw [(hasDerivAt_annularCutoff t).deriv,
    hermiteStepDeriv_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith)), zero_div]

private lemma abs_deriv_annularCutoff_le {a b : ℝ} (hab : a < b) (t : ℝ) :
    |deriv (annularCutoff a b) t| ≤ (3 / 2) / (b - a) := by
  rw [(hasDerivAt_annularCutoff t).deriv, abs_div, abs_of_pos (sub_pos.mpr hab)]
  exact div_le_div_of_nonneg_right (abs_hermiteStepDeriv_le _) (sub_pos.mpr hab).le

private lemma norm_sq_eq_re_sq_add_im_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

private lemma norm_sq_eq_clm : (fun u : ℂ ↦ ‖u‖ ^ 2) =
    fun u : ℂ ↦ Complex.reCLM u * Complex.reCLM u + Complex.imCLM u * Complex.imCLM u :=
  funext fun u ↦ by rw [norm_sq_eq_re_sq_add_im_sq, sq, sq]; rfl

private lemma hasFDerivAt_complex_norm_sq (w : ℂ) :
    HasFDerivAt (fun u : ℂ ↦ ‖u‖ ^ 2)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
  rw [norm_sq_eq_clm]
  exact (((Complex.reCLM.hasFDerivAt (x := w)).mul (Complex.reCLM.hasFDerivAt (x := w))).add
    ((Complex.imCLM.hasFDerivAt (x := w)).mul (Complex.imCLM.hasFDerivAt (x := w)))).congr_fderiv
    (by ext h; simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring)

private noncomputable def dampedShiftPerturb (a b : ℝ) (v w : ℂ) : ℂ :=
  (annularCutoff a b (‖w‖ ^ 2) : ℂ) * v

private noncomputable def dampedShift (a b : ℝ) (v w : ℂ) : ℂ :=
  w - dampedShiftPerturb a b v w

private lemma contDiff_dampedShiftPerturb (a b : ℝ) (v : ℂ) :
    ContDiff ℝ 1 (dampedShiftPerturb a b v) := by
  have hnsq : ContDiff ℝ 1 (fun u : ℂ ↦ ‖u‖ ^ 2) := by
    rw [norm_sq_eq_clm]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_annularCutoff.comp hnsq)).mul contDiff_const

private lemma contDiff_dampedShift (a b : ℝ) (v : ℂ) : ContDiff ℝ 1 (dampedShift a b v) :=
  contDiff_id.sub (contDiff_dampedShiftPerturb a b v)

private lemma hasFDerivAt_dampedShiftPerturb (a b : ℝ) (v w : ℂ) :
    HasFDerivAt (dampedShiftPerturb a b v)
      (ContinuousLinearMap.smulRight ((deriv (annularCutoff a b) (‖w‖ ^ 2)) •
        ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)) v) w := by
  have hcut : HasFDerivAt (annularCutoff a b ∘ fun u : ℂ ↦ ‖u‖ ^ 2)
      ((deriv (annularCutoff a b) (‖w‖ ^ 2)) •
        ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)) w :=
    (((hasDerivAt_annularCutoff (a := a) (b := b) (‖w‖ ^ 2)).hasFDerivAt).comp w
      (hasFDerivAt_complex_norm_sq w)).congr_fderiv
      (by ext h; simp [(hasDerivAt_annularCutoff (a := a) (b := b) (‖w‖ ^ 2)).deriv]; ring)
  rw [show dampedShiftPerturb a b v = fun u : ℂ ↦ (annularCutoff a b (‖u‖ ^ 2)) • v from
    funext fun u ↦ by simp [dampedShiftPerturb, Complex.real_smul]]
  exact hcut.smul_const v

private lemma hasFDerivAt_dampedShift (a b : ℝ) (v w : ℂ) :
    HasFDerivAt (dampedShift a b v)
      (ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.smulRight
        ((deriv (annularCutoff a b) (‖w‖ ^ 2)) •
          ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)) v) w :=
  (hasFDerivAt_id w).fun_sub (hasFDerivAt_dampedShiftPerturb a b v w)

private lemma planarWirtingerDeriv_dampedShift (a b : ℝ) (v w : ℂ) :
    planarWirtingerDeriv (dampedShift a b v) w =
      1 - ((deriv (annularCutoff a b) (‖w‖ ^ 2) : ℝ) : ℂ) * conj w * v := by
  rw [planarWirtingerDeriv_eq_fderiv, (hasFDerivAt_dampedShift a b v w).fderiv]
  apply Complex.ext <;> simp [Complex.real_smul] <;> ring

private lemma planarWirtingerDerivBar_dampedShift (a b : ℝ) (v w : ℂ) :
    planarWirtingerDerivBar (dampedShift a b v) w =
      -((deriv (annularCutoff a b) (‖w‖ ^ 2) : ℝ) : ℂ) * w * v := by
  rw [planarWirtingerDerivBar_eq_fderiv, (hasFDerivAt_dampedShift a b v w).fderiv]
  apply Complex.ext <;> simp [Complex.real_smul] <;> ring

private lemma norm_mul_deriv_annularCutoff_le {a b : ℝ} (hab : a < b) {v : ℂ}
    (hv : 3 * Real.sqrt b / (b - a) * ‖v‖ ≤ 1 / 2) (w : ℂ) :
    |deriv (annularCutoff a b) (‖w‖ ^ 2)| * ‖w‖ * ‖v‖ ≤ 1 / 4 := by
  by_cases hw : b ≤ ‖w‖ ^ 2
  · rw [deriv_annularCutoff_of_ge hab hw, abs_zero, zero_mul, zero_mul]; norm_num
  · push Not at hw
    have hw_le : ‖w‖ ≤ Real.sqrt b :=
      (by rw [Real.sqrt_sq (norm_nonneg w)] : ‖w‖ ≤ Real.sqrt (‖w‖ ^ 2)).trans
        (Real.sqrt_le_sqrt hw.le)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul (abs_deriv_annularCutoff_le hab (‖w‖ ^ 2))
      hw_le (norm_nonneg w) (div_nonneg (by norm_num) (sub_pos.mpr hab).le)) (norm_nonneg v)
    linarith [show (3 / 2) / (b - a) * Real.sqrt b * ‖v‖ =
      (1 / 2) * (3 * Real.sqrt b / (b - a) * ‖v‖) by ring]

private lemma lipschitzWith_dampedShiftPerturb {a b : ℝ} (hab : a < b) {v : ℂ}
    (hv : 3 * Real.sqrt b / (b - a) * ‖v‖ ≤ 1 / 2) :
    LipschitzWith (1 / 2 : NNReal) (dampedShiftPerturb a b v) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_dampedShiftPerturb a b v).differentiable one_ne_zero) fun w ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    (hasFDerivAt_dampedShiftPerturb a b v w).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, add_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
  have hcs : |2 * w.re * h.re + 2 * w.im * h.im| ≤ 2 * ‖w‖ * ‖h‖ := by
    have hsq : (w.re * h.re + w.im * h.im) ^ 2 ≤ (‖w‖ * ‖h‖) ^ 2 := by
      rw [mul_pow, norm_sq_eq_re_sq_add_im_sq w, norm_sq_eq_re_sq_add_im_sq h]
      nlinarith [sq_nonneg (w.re * h.im - w.im * h.re)]
    have habs := abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg w) (norm_nonneg h))
    rw [show 2 * w.re * h.re + 2 * w.im * h.im = 2 * (w.re * h.re + w.im * h.im) by ring,
      abs_mul, abs_of_pos two_pos]; linarith
  have hbd := norm_mul_deriv_annularCutoff_le hab hv w
  calc |deriv (annularCutoff a b) (‖w‖ ^ 2)| * |2 * w.re * h.re + 2 * w.im * h.im| * ‖v‖
      ≤ |deriv (annularCutoff a b) (‖w‖ ^ 2)| * (2 * ‖w‖ * ‖h‖) * ‖v‖ := by gcongr
    _ = 2 * (|deriv (annularCutoff a b) (‖w‖ ^ 2)| * ‖w‖ * ‖v‖) * ‖h‖ := by ring
    _ ≤ 2 * (1 / 4) * ‖h‖ := by gcongr
    _ = 1 / 2 * ‖h‖ := by ring

private lemma bijective_dampedShift {a b : ℝ} (hab : a < b) {v : ℂ}
    (hv : 3 * Real.sqrt b / (b - a) * ‖v‖ ≤ 1 / 2) :
    Function.Bijective (dampedShift a b v) := by
  have hlip := lipschitzWith_dampedShiftPerturb hab hv
  refine ⟨fun w₁ w₂ heq ↦ ?_, fun y ↦ ?_⟩
  · have hsub : w₁ - w₂ = dampedShiftPerturb a b v w₁ - dampedShiftPerturb a b v w₂ := by
      change w₁ - dampedShiftPerturb a b v w₁ = w₂ - dampedShiftPerturb a b v w₂ at heq
      linear_combination heq
    have hdist : dist w₁ w₂ ≤ (1 / 2 : ℝ) * dist w₁ w₂ := by
      have h := hlip.dist_le_mul w₁ w₂
      rw [dist_eq_norm, ← hsub, ← dist_eq_norm] at h; simpa using h
    exact dist_le_zero.mp (by linarith)
  · have hcontr : ContractingWith (1 / 2 : NNReal) (fun w ↦ y + dampedShiftPerturb a b v w) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        simpa [dist_eq_norm] using hlip.dist_le_mul w₁ w₂⟩
    refine ⟨hcontr.fixedPoint _, ?_⟩
    have hfp : y + dampedShiftPerturb a b v (hcontr.fixedPoint _) = hcontr.fixedPoint _ :=
      hcontr.fixedPoint_isFixedPt
    change hcontr.fixedPoint _ - dampedShiftPerturb a b v (hcontr.fixedPoint _) = y
    linear_combination -hfp

private lemma dampedShift_dilatation {a b : ℝ} (hab : a < b) {v : ℂ}
    (hv : 3 * Real.sqrt b / (b - a) * ‖v‖ ≤ 1 / 2) (w : ℂ) :
    0 < complexJacobian (dampedShift a b v) w ∧
      ‖planarWirtingerDerivBar (dampedShift a b v) w‖ ≤
        beltramiEccentricity 2 * ‖planarWirtingerDeriv (dampedShift a b v) w‖ := by
  have hbd := norm_mul_deriv_annularCutoff_le hab hv w
  have hbar : ‖planarWirtingerDerivBar (dampedShift a b v) w‖ ≤ 1 / 4 := by
    rw [planarWirtingerDerivBar_dampedShift, neg_mul, neg_mul, norm_neg, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]; exact hbd
  have hdz : 3 / 4 ≤ ‖planarWirtingerDeriv (dampedShift a b v) w‖ := by
    rw [planarWirtingerDeriv_dampedShift]
    have htri := norm_sub_norm_le (1 : ℂ)
      (((deriv (annularCutoff a b) (‖w‖ ^ 2) : ℝ) : ℂ) * conj w * v)
    rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_conj] at htri
    linarith
  exact ⟨by rw [complexJacobian_apply]; nlinarith [norm_nonneg (planarWirtingerDerivBar
    (dampedShift a b v) w)], by rw [beltramiEccentricity_def]; linarith⟩

private lemma complexJacobian_comp {g f : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    complexJacobian (g ∘ f) z = complexJacobian g (f z) * complexJacobian f z := by
  rw [complexJacobian_apply, complexJacobian_apply, complexJacobian_apply,
    planarWirtingerDeriv_comp hg hf, planarWirtingerDerivBar_comp hg hf]
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
    conj_re, conj_im]; ring

private lemma norm_planarWirtingerDerivBar_comp_le {g f : ℂ → ℂ} {z : ℂ} {K₁ K₂ : ℝ}
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z)
    (hJg : 0 < complexJacobian g (f z)) (hJf : 0 < complexJacobian f z)
    (hkg : ‖planarWirtingerDerivBar g (f z)‖ ≤
      beltramiEccentricity K₂ * ‖planarWirtingerDeriv g (f z)‖)
    (hkf : ‖planarWirtingerDerivBar f z‖ ≤
      beltramiEccentricity K₁ * ‖planarWirtingerDeriv f z‖) :
    ‖planarWirtingerDerivBar (g ∘ f) z‖ ≤
      beltramiEccentricity (K₁ * K₂) * ‖planarWirtingerDeriv (g ∘ f) z‖ := by
  set a := planarWirtingerDeriv g (f z); set b := planarWirtingerDerivBar g (f z)
  set c := planarWirtingerDeriv f z; set d := planarWirtingerDerivBar f z
  set P := planarWirtingerDeriv (g ∘ f) z; set Q := planarWirtingerDerivBar (g ∘ f) z
  have hJcomp : ‖P‖ ^ 2 - ‖Q‖ ^ 2 = (‖a‖ ^ 2 - ‖b‖ ^ 2) * (‖c‖ ^ 2 - ‖d‖ ^ 2) := by
    simpa [complexJacobian_apply, P, Q, a, b, c, d] using complexJacobian_comp hg hf
  have hP : ‖P‖ ≤ ‖a‖ * ‖c‖ + ‖b‖ * ‖d‖ :=
    (show P = a * c + b * conj d from planarWirtingerDeriv_comp hg hf) ▸
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_conj])
  have hQ : ‖Q‖ ≤ ‖a‖ * ‖d‖ + ‖b‖ * ‖c‖ :=
    (show Q = a * d + b * conj c from planarWirtingerDerivBar_comp hg hf) ▸
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_conj])
  have haux {K u v : ℝ} (hK : 1 ≤ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (h : v ≤ beltramiEccentricity K * u) : (u + v) ^ 2 ≤ K * (u ^ 2 - v ^ 2) := by
    rw [beltramiEccentricity_def, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h; nlinarith
  have hsq : (‖P‖ + ‖Q‖) ^ 2 ≤ (K₁ * K₂) * (‖P‖ ^ 2 - ‖Q‖ ^ 2) := calc
    (‖P‖ + ‖Q‖) ^ 2 ≤ ((‖a‖ + ‖b‖) * (‖c‖ + ‖d‖)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = (‖a‖ + ‖b‖) ^ 2 * (‖c‖ + ‖d‖) ^ 2 := mul_pow _ _ 2
    _ ≤ (K₂ * (‖a‖ ^ 2 - ‖b‖ ^ 2)) * (K₁ * (‖c‖ ^ 2 - ‖d‖ ^ 2)) :=
      mul_le_mul (haux hK₂ (norm_nonneg a) (norm_nonneg b) hkg)
        (haux hK₁ (norm_nonneg c) (norm_nonneg d) hkf) (sq_nonneg _)
        (mul_nonneg (by linarith) hJg.le)
    _ = (K₁ * K₂) * (‖P‖ ^ 2 - ‖Q‖ ^ 2) := by rw [hJcomp]; ring
  have hPQ_pos : 0 < ‖P‖ + ‖Q‖ := by
    have : 0 < ‖P‖ ^ 2 - ‖Q‖ ^ 2 := by rw [hJcomp]; exact mul_pos hJg hJf
    nlinarith [norm_nonneg P, norm_nonneg Q]
  have hlin : ‖P‖ + ‖Q‖ ≤ (K₁ * K₂) * (‖P‖ - ‖Q‖) := by
    nlinarith [show 0 ≤ (‖P‖ + ‖Q‖) * ((K₁ * K₂) * (‖P‖ - ‖Q‖) - (‖P‖ + ‖Q‖)) by nlinarith]
  rw [beltramiEccentricity_def, div_mul_eq_mul_div, le_div_iff₀ (by nlinarith)]; linarith

private lemma contDiff_iterate_dampedShift (a b : ℝ) (v : ℂ) (n : ℕ) :
    ContDiff ℝ 1 ((dampedShift a b v)^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => rw [Function.iterate_succ']; exact (contDiff_dampedShift a b v).comp ih

private lemma iterate_dampedShift_props {a b : ℝ} (hab : a < b) {v : ℂ}
    (hv : 3 * Real.sqrt b / (b - a) * ‖v‖ ≤ 1 / 2) (n : ℕ) :
    Function.Bijective ((dampedShift a b v)^[n]) ∧
      (∀ w : ℂ, 0 < complexJacobian ((dampedShift a b v)^[n]) w ∧
        ‖planarWirtingerDerivBar ((dampedShift a b v)^[n]) w‖ ≤
          beltramiEccentricity ((2 : ℝ) ^ n) *
            ‖planarWirtingerDeriv ((dampedShift a b v)^[n]) w‖) := by
  induction n with
  | zero => exact ⟨Function.bijective_id, fun _ ↦ by
      simp [complexJacobian_apply, beltramiEccentricity_one]⟩
  | succ n ih =>
    have hdil1 := dampedShift_dilatation hab hv
    rw [Function.iterate_succ']
    refine ⟨(bijective_dampedShift hab hv).comp ih.1, fun w ↦ ?_⟩
    have hfn := ((contDiff_iterate_dampedShift a b v n).differentiable one_ne_zero) w
    have hgn := ((contDiff_dampedShift a b v).differentiable one_ne_zero)
      (((dampedShift a b v)^[n]) w)
    refine ⟨?_, ?_⟩
    · rw [complexJacobian_comp hgn hfn]; exact mul_pos (hdil1 _).1 (ih.2 w).1
    · rw [pow_succ]; exact norm_planarWirtingerDerivBar_comp_le (one_le_pow₀ (by norm_num))
        (by norm_num) hgn hfn (hdil1 _).1 (ih.2 w).1 (hdil1 _).2 (ih.2 w).2

private lemma iterate_dampedShift_orbit_holo (a b : ℝ) (v : ℂ) (p : ℕ → ℂ) :
    ∀ n : ℕ, (∀ k < n, dampedShift a b v (p k) = p (k + 1) ∧
      deriv (annularCutoff a b) (‖p k‖ ^ 2) = 0) →
      (dampedShift a b v)^[n] (p 0) = p n ∧
        planarWirtingerDeriv ((dampedShift a b v)^[n]) (p 0) = 1 ∧
        planarWirtingerDerivBar ((dampedShift a b v)^[n]) (p 0) = 0 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rcases ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) with ⟨heq, hdz, hdb⟩
    rcases h n (Nat.lt_succ_self n) with ⟨hstep, hder⟩
    have hfn := ((contDiff_iterate_dampedShift a b v n).differentiable one_ne_zero) (p 0)
    have hgn := ((contDiff_dampedShift a b v).differentiable one_ne_zero) (p n)
    rw [Function.iterate_succ']
    exact ⟨by simp [heq, hstep],
      by rw [planarWirtingerDeriv_comp (heq.symm ▸ hgn) hfn, heq,
        planarWirtingerDeriv_dampedShift, planarWirtingerDerivBar_dampedShift, hder, hdz, hdb]
         simp,
      by rw [planarWirtingerDerivBar_comp (heq.symm ▸ hgn) hfn, heq,
        planarWirtingerDeriv_dampedShift, planarWirtingerDerivBar_dampedShift, hder, hdz, hdb]
         simp⟩

private lemma iterate_dampedShift_eq_self_and_deriv {a b : ℝ} (hab : a < b) (v : ℂ)
    (n : ℕ) {w : ℂ} (hw : b ≤ ‖w‖ ^ 2) :
    (dampedShift a b v)^[n] w = w ∧
      planarWirtingerDeriv ((dampedShift a b v)^[n]) w = 1 ∧
      planarWirtingerDerivBar ((dampedShift a b v)^[n]) w = 0 :=
  iterate_dampedShift_orbit_holo a b v (fun _ ↦ w) n fun _ _ ↦
    ⟨by simp [dampedShift, dampedShiftPerturb, annularCutoff_of_ge hab hw],
      deriv_annularCutoff_of_ge hab hw⟩

private lemma iterate_dampedShift_eq_sub_and_deriv {a b : ℝ} (hab : a < b) (v : ℂ)
    (n : ℕ) (w : ℂ) (hle : ∀ k < n, ‖w - (k : ℂ) * v‖ ^ 2 ≤ a) :
    (dampedShift a b v)^[n] w = w - (n : ℂ) * v ∧
      planarWirtingerDeriv ((dampedShift a b v)^[n]) w = 1 ∧
      planarWirtingerDerivBar ((dampedShift a b v)^[n]) w = 0 := by
  simpa using iterate_dampedShift_orbit_holo a b v (fun k ↦ w - (k : ℂ) * v) n fun k hk ↦
    ⟨by simp only [dampedShift, dampedShiftPerturb, annularCutoff_of_le hab (hle k hk),
        Complex.ofReal_one, one_mul, Nat.cast_add, Nat.cast_one]; ring,
      deriv_annularCutoff_of_le hab (hle k hk)⟩

private lemma bijective_mem_ball_iff_of_eq_outside {f : ℂ → ℂ} {r : ℝ}
    (hbij : Function.Bijective f) (hfix : ∀ w : ℂ, r ≤ ‖w‖ → f w = w) (w : ℂ) :
    f w ∈ Metric.ball (0 : ℂ) r ↔ w ∈ Metric.ball (0 : ℂ) r := by
  simp only [mem_ball_zero_iff]
  refine ⟨fun hlt ↦ by_contra fun hge ↦ ?_, fun hlt ↦ by_contra fun hge ↦ ?_⟩
  · push Not at hge; rw [hfix w hge] at hlt; linarith
  · push Not at hge; have hfw : f w = w := hbij.1 (hfix (f w) hge); rw [hfw] at hge; linarith

end CollarSurgery

/-! ### Unconditional Degree-`d` Fibered Quasicircle Straightening -/

section FiberedStraightening

private noncomputable def surgeryRadius (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ (1 / ((d : ℝ) - 1))

private noncomputable def surgeryA (d : ℕ) (M : ℝ) : ℝ := (surgeryRadius d / 2 + M) ^ 2

private noncomputable def surgeryB (d : ℕ) : ℝ := (surgeryRadius d) ^ 2

private noncomputable def surgeryMap {X : Type*} (d : ℕ) (c : X → ℂ) (M : ℝ) (N : ℕ)
    (x : X) (z : ℂ) : ℂ :=
  (dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N] (monicFiberMap d c x z)

private noncomputable def surgeryIter {X : Type*} (d : ℕ) (c : X → ℂ) (τ : X → X)
    (M : ℝ) (N : ℕ) : ℕ → X → ℂ → ℂ
  | 0, _, z => z
  | n + 1, x, z => surgeryMap d c M N (τ^[n] x) (surgeryIter d c τ M N n x z)

private def SurgerySetup {X : Type*} (d : ℕ) (c : X → ℂ) (M : ℝ) (N : ℕ) : Prop :=
  2 ≤ d ∧ 0 ≤ M ∧ (∀ x : X, ‖c x‖ ≤ M) ∧ M < (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∧ 0 < N ∧
    ∀ x : X, 3 * Real.sqrt (surgeryB d) / (surgeryB d - surgeryA d M) * ‖c x / (N : ℂ)‖ ≤ 1 / 2

private lemma surgeryIter_add {X : Type*} (d : ℕ) (c : X → ℂ) (τ : X → X) (M : ℝ) (N m n : ℕ)
    (x : X) (z : ℂ) :
    surgeryIter d c τ M N (m + n) x z =
      surgeryIter d c τ M N m (τ^[n] x) (surgeryIter d c τ M N n x z) := by
  induction m with
  | zero => simp [surgeryIter]
  | succ m ih => rw [Nat.succ_add, surgeryIter, ih, surgeryIter, ← Function.iterate_add_apply]

private lemma surgeryIter_succ' {X : Type*} (d : ℕ) (c : X → ℂ) (τ : X → X) (M : ℝ) (N n : ℕ)
    (x : X) (z : ℂ) :
    surgeryIter d c τ M N (n + 1) x z =
      surgeryIter d c τ M N n (τ x) (surgeryMap d c M N x z) := by
  simpa only [Function.iterate_one, surgeryIter, Function.iterate_zero_apply] using
    surgeryIter_add d c τ M N n 1 x z

private lemma contDiff_monicFiberMap {X : Type*} (d : ℕ) (c : X → ℂ) (x : X) :
    ContDiff ℝ 1 (monicFiberMap d c x) :=
  (((contDiff_id (𝕜 := ℂ)).pow d).add (contDiff_const (𝕜 := ℂ))).restrict_scalars ℝ

private lemma hasDerivAt_monicFiberMap {X : Type*} (d : ℕ) (c : X → ℂ) (x : X) (z : ℂ) :
    HasDerivAt (monicFiberMap d c x) ((d : ℂ) * z ^ (d - 1)) z := by
  simpa [monicFiberMap_def] using (hasDerivAt_pow d z).add_const (c x)

private lemma contDiff_surgeryMap {X : Type*} (d : ℕ) (c : X → ℂ) (M : ℝ) (N : ℕ) (x : X) :
    ContDiff ℝ 1 (surgeryMap d c M N x) :=
  (contDiff_iterate_dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)) N).comp
    (contDiff_monicFiberMap d c x)

private lemma contDiff_surgeryIter {X : Type*} (d : ℕ) (c : X → ℂ) (τ : X → X)
    (M : ℝ) (N n : ℕ) (x : X) : ContDiff ℝ 1 (surgeryIter d c τ M N n x) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact (contDiff_surgeryMap d c M N (τ^[n] x)).comp ih

private lemma surgeryRadius_props {d : ℕ} (hd : 2 ≤ d) :
    0 < surgeryRadius d ∧ surgeryRadius d < 1 ∧
      (surgeryRadius d) ^ d = (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∧
      (surgeryRadius d) ^ d = surgeryRadius d / 2 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hrd : (surgeryRadius d) ^ d = (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    rw [surgeryRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  have hrd_half : (surgeryRadius d) ^ d = surgeryRadius d / 2 := by
    rw [hrd, show (d : ℝ) / ((d : ℝ) - 1) = 1 / ((d : ℝ) - 1) + 1 by field_simp [hd1.ne']; ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one, surgeryRadius]; ring
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hd1), hrd, hrd_half⟩

private lemma surgeryA_lt_surgeryB {d : ℕ} (hd : 2 ≤ d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM_lt : M < (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) : surgeryA d M < surgeryB d := by
  obtain ⟨hr_pos, _, hrd, hrd_half⟩ := surgeryRadius_props hd
  dsimp only [surgeryA, surgeryB]; nlinarith

private lemma monicFiberMap_norm_gt {X : Type*} {d : ℕ} {c : X → ℂ} {M : ℝ} {N : ℕ}
    (hS : SurgerySetup d c M N) (x : X) {z : ℂ} (hz : 1 + M < ‖z‖) :
    1 + M < ‖monicFiberMap d c x z‖ := by
  have htri : ‖z‖ ^ d - ‖c x‖ ≤ ‖monicFiberMap d c x z‖ := by
    rw [monicFiberMap_apply, ← norm_pow]
    simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (z ^ d) (-c x)
  have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ d := pow_le_pow_right₀ (by linarith [hS.2.1]) hS.1
  nlinarith [hS.2.1, hS.2.2.1 x]

private lemma surgeryMap_inner {X : Type*} {d : ℕ} {c : X → ℂ} {M : ℝ} {N : ℕ}
    (hS : SurgerySetup d c M N) (x : X) {z : ℂ} (hz : ‖z‖ ≤ surgeryRadius d) :
    (dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N] (monicFiberMap d c x z) =
        z ^ d ∧
      planarWirtingerDeriv ((dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N])
        (monicFiberMap d c x z) = 1 ∧
      planarWirtingerDerivBar ((dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N])
        (monicFiberMap d c x z) = 0 := by
  obtain ⟨_, _, _, hrd_half⟩ := surgeryRadius_props hS.1
  have hab := surgeryA_lt_surgeryB hS.1 hS.2.1 hS.2.2.2.1
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.2.2.2.2.1.ne'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hS.2.2.2.2.1
  have hstep := iterate_dampedShift_eq_sub_and_deriv hab (c x / (N : ℂ)) N
    (monicFiberMap d c x z) fun k hk ↦ by
      have hfrac : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by
        rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast hk.le
      have hrew : monicFiberMap d c x z - (k : ℂ) * (c x / (N : ℂ)) =
          z ^ d + ((1 - (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * c x := by
        simp only [monicFiberMap_apply, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
          Complex.ofReal_natCast]; field_simp [hN_ne]; ring
      have hnorm : ‖monicFiberMap d c x z - (k : ℂ) * (c x / (N : ℂ))‖ ≤
          surgeryRadius d / 2 + M := by
        rw [hrew]
        calc ‖z ^ d + ((1 - (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * c x‖
            ≤ ‖z‖ ^ d + (1 - (k : ℝ) / (N : ℝ)) * ‖c x‖ := (norm_add_le _ _).trans (by
              rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfrac])
          _ ≤ (surgeryRadius d) ^ d + 1 * M := add_le_add (pow_le_pow_left₀ (norm_nonneg z) hz d)
              (mul_le_mul (by linarith [div_nonneg (Nat.cast_nonneg k) hN_pos.le])
                (hS.2.2.1 x) (norm_nonneg _) zero_le_one)
          _ = surgeryRadius d / 2 + M := by rw [hrd_half, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact ⟨hstep.1.trans (by rw [monicFiberMap_apply, mul_div_cancel₀ _ hN_ne, add_sub_cancel_right]),
    hstep.2.1, hstep.2.2⟩

private lemma surgeryMap_dz_db {X : Type*} (d : ℕ) (c : X → ℂ) (M : ℝ) (N : ℕ) (x : X) (z : ℂ) :
    planarWirtingerDeriv (surgeryMap d c M N x) z =
      planarWirtingerDeriv ((dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N])
        (monicFiberMap d c x z) * ((d : ℂ) * z ^ (d - 1)) ∧
    planarWirtingerDerivBar (surgeryMap d c M N x) z =
      planarWirtingerDerivBar ((dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N])
        (monicFiberMap d c x z) * conj ((d : ℂ) * z ^ (d - 1)) := by
  have hg := ((contDiff_iterate_dampedShift (surgeryA d M) (surgeryB d)
    (c x / (N : ℂ)) N).differentiable one_ne_zero) (monicFiberMap d c x z)
  have hf := (hasDerivAt_monicFiberMap d c x z).differentiableAt.restrictScalars ℝ
  have hd := planarWirtingerDeriv_of_hasDerivAt (hasDerivAt_monicFiberMap d c x z)
  have hb := planarWirtingerDerivBar_of_hasDerivAt (hasDerivAt_monicFiberMap d c x z)
  exact ⟨by change planarWirtingerDeriv (_ ∘ monicFiberMap d c x) z = _
            rw [planarWirtingerDeriv_comp hg hf, hd, hb, map_zero, mul_zero, add_zero],
         by change planarWirtingerDerivBar (_ ∘ monicFiberMap d c x) z = _
            rw [planarWirtingerDerivBar_comp hg hf, hd, hb, mul_zero, zero_add]⟩

private lemma surgery_ball_invar {X : Type*} {d : ℕ} {c : X → ℂ} (τ : X → X) {M : ℝ} {N : ℕ}
    (hS : SurgerySetup d c M N) :
    (∀ x {w}, surgeryRadius d ≤ ‖w‖ →
      (dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N] w = w ∧
      planarWirtingerDeriv ((dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N]) w = 1 ∧
      planarWirtingerDerivBar
        ((dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N]) w = 0) ∧
    (∀ x w, (dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N] w ∈
      Metric.ball (0 : ℂ) (surgeryRadius d) ↔ w ∈ Metric.ball (0 : ℂ) (surgeryRadius d)) ∧
    (∀ x {z}, ‖z‖ ≤ surgeryRadius d → ‖surgeryMap d c M N x z‖ < surgeryRadius d) ∧
    (∀ n x {z}, ‖z‖ < surgeryRadius d → ‖surgeryIter d c τ M N n x z‖ < surgeryRadius d) := by
  obtain ⟨hr_pos, _, _, hrd_half⟩ := surgeryRadius_props hS.1
  have hab := surgeryA_lt_surgeryB hS.1 hS.2.1 hS.2.2.2.1
  have hfix (x : X) {w : ℂ} (hw : surgeryRadius d ≤ ‖w‖) :=
    iterate_dampedShift_eq_self_and_deriv hab (c x / (N : ℂ)) N (pow_le_pow_left₀ hr_pos.le hw 2)
  have hball (x : X) (w : ℂ) := bijective_mem_ball_iff_of_eq_outside
    (iterate_dampedShift_props hab (hS.2.2.2.2.2 x) N).1 (fun u hu ↦ (hfix x hu).1) w
  have hQ (x : X) {z : ℂ} (hz : ‖z‖ ≤ surgeryRadius d) :
      ‖surgeryMap d c M N x z‖ < surgeryRadius d := by
    change ‖(dampedShift _ _ _)^[N] (monicFiberMap d c x z)‖ < surgeryRadius d
    rw [(surgeryMap_inner hS x hz).1, norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg z) hz d]
  refine ⟨hfix, hball, hQ, fun n x z hz ↦ ?_⟩
  induction n with
  | zero => exact hz
  | succ n ih => exact hQ (τ^[n] x) ih.le

private lemma surgeryIter_eq_monic_of_ge {X : Type*} {d : ℕ} {c : X → ℂ} (τ : X → X)
    {M : ℝ} {N : ℕ} (hS : SurgerySetup d c M N) (x : X) (z : ℂ) :
    ∀ n : ℕ, (∀ k < n,
      surgeryRadius d ≤ ‖monicFiberMap d c (τ^[k] x) (monicFiberIter d c τ k x z)‖) →
      surgeryIter d c τ M N n x z = monicFiberIter d c τ n x z := by
  have hfix := (surgery_ball_invar τ hS).1
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hge; change (dampedShift _ _ _)^[N] (monicFiberMap d c (τ^[n] x) _) = _
    rw [ih (fun k hk ↦ hge k (Nat.lt_succ_of_lt hk)),
      (hfix (τ^[n] x) (hge n (Nat.lt_succ_self n))).1, monicFiberIter_succ]

private lemma surgeryMap_qr_zero_lim {X : Type*} {d : ℕ} {c : X → ℂ} {M : ℝ} {N : ℕ}
    (hS : SurgerySetup d c M N) (x : X) :
    IsKQuasiregularOn ((2 : ℝ) ^ N) (surgeryMap d c M N x) Set.univ ∧
      (∀ z : ℂ, surgeryMap d c M N x z = 0 ↔ z = 0) ∧
      Tendsto (fun z : ℂ ↦ surgeryMap d c M N x z / z ^ d) (cocompact ℂ) (𝓝 1) := by
  obtain ⟨hr_pos, hr_lt, _, _⟩ := surgeryRadius_props hS.1
  have hab := surgeryA_lt_surgeryB hS.1 hS.2.1 hS.2.2.2.1
  have hη := iterate_dampedShift_props hab (hS.2.2.2.2.2 x) N
  have hQ_c1 := contDiff_surgeryMap d c M N x
  have hdz_db (z : ℂ) := surgeryMap_dz_db d c M N x z
  have hd0 : d ≠ 0 := by have := hS.1; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [isKQuasiregularOn_iff]
    refine ⟨one_le_pow₀ (by norm_num), hQ_c1.continuous.continuousOn,
      isACLOn_of_contDiffOn hQ_c1.contDiffOn,
      ((continuous_norm.comp
        (hQ_c1.continuous_fderiv one_ne_zero)).pow 2).locallyIntegrable.locallyIntegrableOn _,
      Eventually.of_forall fun z ↦ (hQ_c1.differentiable one_ne_zero) z,
      Eventually.of_forall fun z ↦ ?_, Eventually.of_forall fun z ↦ ?_⟩
    · rw [complexJacobian_apply, (hdz_db z).1, (hdz_db z).2, norm_mul,
        norm_mul (planarWirtingerDerivBar _ _), norm_conj, mul_pow, mul_pow, ← sub_mul,
        ← complexJacobian_apply]
      exact mul_nonneg (hη.2 _).1.le (sq_nonneg _)
    · rw [(hdz_db z).1, (hdz_db z).2, norm_mul, norm_mul, norm_conj, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hη.2 _).2 (norm_nonneg _)
  · intro z
    have h0 : (dampedShift (surgeryA d M) (surgeryB d) (c x / (N : ℂ)))^[N] (c x) = 0 := by
      have hi := (surgeryMap_inner hS x (z := 0) (by simpa using hr_pos.le)).1
      rwa [monicFiberMap_apply, zero_pow hd0, zero_add] at hi
    change (dampedShift _ _ _)^[N] (monicFiberMap d c x z) = 0 ↔ z = 0
    conv_lhs => rw [← h0]
    rw [hη.1.1.eq_iff, monicFiberMap_apply, add_eq_right, pow_eq_zero_iff hd0]
  · have hinv : Tendsto (fun z : ℂ ↦ (z ^ d)⁻¹) (cocompact ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) :=
        Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded
      simpa [inv_pow, zero_pow hd0] using h1.pow d
    have h1 : Tendsto (fun z : ℂ ↦ (1 : ℂ) + c x * (z ^ d)⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add ((tendsto_const_nhds (x := c x)).mul hinv)
    refine h1.congr' ?_
    filter_upwards [(isCompact_closedBall (0 : ℂ) (1 + M)).compl_mem_cocompact] with z hz
    have hz_gt : 1 + M < ‖z‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hz)
    have hP_ge : surgeryRadius d ≤ ‖monicFiberMap d c x z‖ := by
      linarith [monicFiberMap_norm_gt hS x hz_gt, hS.2.1]
    change 1 + c x * (z ^ d)⁻¹ = (dampedShift _ _ _)^[N] (monicFiberMap d c x z) / z ^ d
    rw [(iterate_dampedShift_eq_self_and_deriv hab (c x / (N : ℂ)) N
      (pow_le_pow_left₀ hr_pos.le hP_ge 2)).1, monicFiberMap_apply]
    have hzd : z ^ d ≠ 0 := pow_ne_zero d (norm_pos_iff.mp (by linarith [hS.2.1]))
    field_simp [hzd]

private noncomputable def fiberAnnulus {X : Type*} (d : ℕ) (c : X → ℂ) (x : X) : Set ℂ :=
  {z : ℂ | surgeryRadius d < ‖z‖ ∧ ‖monicFiberMap d c x z‖ < surgeryRadius d}

private noncomputable def fiberBeltrami {X : Type*} (d : ℕ) (c : X → ℂ) (τ : X → X)
    (M : ℝ) (N : ℕ) (x : X) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((surgeryIter d c τ M N n x) ⁻¹' (fiberAnnulus d c (τ^[n] x))).indicator
    (beltramiCoeff (surgeryIter d c τ M N (n + 1) x)) z

private lemma fiberAnnulus_disj_and_holo {X : Type*} {d : ℕ} {c : X → ℂ} (τ : X → X)
    {M : ℝ} {N : ℕ} (hS : SurgerySetup d c M N) :
    let U : X → ℕ → Set ℂ := fun x n ↦ (surgeryIter d c τ M N n x) ⁻¹' (fiberAnnulus d c (τ^[n] x))
    (∀ x, Pairwise (Function.onFun Disjoint (U x))) ∧
    (∀ x {z}, z ∉ fiberAnnulus d c x →
      planarWirtingerDerivBar (surgeryMap d c M N x) z = 0 ∧
      planarWirtingerDeriv (surgeryMap d c M N x) z = (d : ℂ) * z ^ (d - 1)) ∧
    (∀ x {n z}, z ∈ U x n → ∀ {j}, j < n → surgeryRadius d < ‖surgeryIter d c τ M N j x z‖) ∧
    (∀ x n {z}, z ∈ U x n →
      planarWirtingerDeriv (surgeryIter d c τ M N (n + 1) x) z ≠ 0 ∧
      ‖beltramiCoeff (surgeryIter d c τ M N (n + 1) x) z‖ ≤
        beltramiEccentricity ((2 : ℝ) ^ N)) := by
  intro U
  obtain ⟨hr_pos, _, _, _⟩ := surgeryRadius_props hS.1
  have hab := surgeryA_lt_surgeryB hS.1 hS.2.1 hS.2.2.2.1
  obtain ⟨hη_fix, hη_ball, hQ_ball, hQIter_ball⟩ := surgery_ball_invar τ hS
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hS.1; omega)
  have hQ_notA (x : X) {z : ℂ} (hz : z ∉ fiberAnnulus d c x) :
      planarWirtingerDerivBar (surgeryMap d c M N x) z = 0 ∧
        planarWirtingerDeriv (surgeryMap d c M N x) z = (d : ℂ) * z ^ (d - 1) := by
    have hpair : planarWirtingerDeriv ((dampedShift (surgeryA d M) (surgeryB d)
          (c x / (N : ℂ)))^[N]) (monicFiberMap d c x z) = 1 ∧
        planarWirtingerDerivBar ((dampedShift (surgeryA d M) (surgeryB d)
          (c x / (N : ℂ)))^[N]) (monicFiberMap d c x z) = 0 :=
      (le_or_gt ‖z‖ (surgeryRadius d)).elim (fun hle ↦ (surgeryMap_inner hS x hle).2)
        (fun hgt ↦ (hη_fix x (not_lt.mp fun hlt ↦ hz ⟨hgt, hlt⟩)).2)
    rw [(surgeryMap_dz_db d c M N x z).2, (surgeryMap_dz_db d c M N x z).1,
      hpair.2, hpair.1, zero_mul, one_mul]; exact ⟨rfl, rfl⟩
  have hU_disj (x : X) : Pairwise (Function.onFun Disjoint (U x)) := by
    intro m n hne; change Disjoint (U x m) (U x n); rw [Set.disjoint_left]; intro z hzm hzn
    have hlt {p q : ℕ} (hpq : p < q) (hzp : z ∈ U x p) (hzq : z ∈ U x q) : False := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hpq
      have h1 : ‖surgeryIter d c τ M N (p + 1) x z‖ < surgeryRadius d :=
        mem_ball_zero_iff.mp ((hη_ball (τ^[p] x) _).mpr (mem_ball_zero_iff.mpr hzp.2))
      have h2 := hQIter_ball k (τ^[p + 1] x) h1
      rw [← surgeryIter_add d c τ M N k (p + 1) x z, show k + (p + 1) = p + k + 1 by omega] at h2
      linarith [hzq.1]
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt h hzm hzn) (fun h ↦ hlt h hzn hzm)
  have hU_prior (x : X) {n : ℕ} {z : ℂ} (hz : z ∈ U x n) {j : ℕ} (hj : j < n) :
      surgeryRadius d < ‖surgeryIter d c τ M N j x z‖ := by
    by_contra hle; push Not at hle; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
    have h2 : ‖surgeryIter d c τ M N k (τ^[j + 1] x) (surgeryIter d c τ M N (j + 1) x z)‖ <
        surgeryRadius d := hQIter_ball k (τ^[j + 1] x) (hQ_ball (τ^[j] x) hle)
    rw [← surgeryIter_add d c τ M N k (j + 1) x z, show k + (j + 1) = j + k + 1 by omega] at h2
    linarith [hz.1]
  refine ⟨hU_disj, hQ_notA, hU_prior, fun x n z hz ↦ ?_⟩
  have hstep : ∀ k ≤ n, planarWirtingerDerivBar (surgeryIter d c τ M N k x) z = 0 ∧
      planarWirtingerDeriv (surgeryIter d c τ M N k x) z ≠ 0 := by
    intro k; induction k with
    | zero => intro _; simp [surgeryIter]
    | succ k ihk =>
      intro hkn; rcases ihk (Nat.le_of_succ_le hkn) with ⟨hdb, hdz⟩
      have hlt := Nat.lt_of_succ_le hkn
      have hnotA := hQ_notA (τ^[k] x) (fun hA ↦ Set.disjoint_left.mp (hU_disj x hlt.ne) hA hz)
      have hf := ((contDiff_surgeryIter d c τ M N k x).differentiable one_ne_zero) z
      have hg := ((contDiff_surgeryMap d c M N (τ^[k] x)).differentiable one_ne_zero)
        (surgeryIter d c τ M N k x z)
      exact ⟨by change planarWirtingerDerivBar (surgeryMap d c M N (τ^[k] x) ∘ _) z = 0
                rw [planarWirtingerDerivBar_comp hg hf, hnotA.1, hdb, mul_zero, zero_mul, add_zero],
             by change planarWirtingerDeriv (surgeryMap d c M N (τ^[k] x) ∘ _) z ≠ 0
                rw [planarWirtingerDeriv_comp hg hf, hnotA.1, hnotA.2, zero_mul, add_zero]
                exact mul_ne_zero (mul_ne_zero hd0
                  (pow_ne_zero _ (norm_pos_iff.mp (hr_pos.trans (hU_prior x hz hlt))))) hdz⟩
  rcases hstep n le_rfl with ⟨hdb, hdz⟩
  have hf := ((contDiff_surgeryIter d c τ M N n x).differentiable one_ne_zero) z
  have hg := ((contDiff_surgeryMap d c M N (τ^[n] x)).differentiable one_ne_zero)
    (surgeryIter d c τ M N n x z)
  have hdz_c : planarWirtingerDeriv (surgeryIter d c τ M N (n + 1) x) z =
      planarWirtingerDeriv (surgeryMap d c M N (τ^[n] x)) (surgeryIter d c τ M N n x z) *
        planarWirtingerDeriv (surgeryIter d c τ M N n x) z := by
    change planarWirtingerDeriv (surgeryMap d c M N (τ^[n] x) ∘ _) z = _
    rw [planarWirtingerDeriv_comp hg hf, hdb, map_zero, mul_zero, add_zero]
  have hdb_c : planarWirtingerDerivBar (surgeryIter d c τ M N (n + 1) x) z =
      planarWirtingerDerivBar (surgeryMap d c M N (τ^[n] x)) (surgeryIter d c τ M N n x z) *
        conj (planarWirtingerDeriv (surgeryIter d c τ M N n x) z) := by
    change planarWirtingerDerivBar (surgeryMap d c M N (τ^[n] x) ∘ _) z = _
    rw [planarWirtingerDerivBar_comp hg hf, hdb, mul_zero, zero_add]
  have hη_n := (iterate_dampedShift_props hab (hS.2.2.2.2.2 (τ^[n] x)) N).2
    (monicFiberMap d c (τ^[n] x) (surgeryIter d c τ M N n x z))
  have hη_dz_ne : planarWirtingerDeriv ((dampedShift (surgeryA d M) (surgeryB d)
      (c (τ^[n] x) / (N : ℂ)))^[N])
      (monicFiberMap d c (τ^[n] x) (surgeryIter d c τ M N n x z)) ≠ 0 := by
    intro h0; have hJ := hη_n.1
    rw [complexJacobian_apply, h0, norm_zero, zero_pow two_ne_zero, zero_sub, neg_pos] at hJ
    exact hJ.not_ge (sq_nonneg _)
  have hg_dz_ne :
      planarWirtingerDeriv (surgeryMap d c M N (τ^[n] x)) (surgeryIter d c τ M N n x z) ≠ 0 := by
    rw [(surgeryMap_dz_db d c M N (τ^[n] x) (surgeryIter d c τ M N n x z)).1]
    exact mul_ne_zero hη_dz_ne
      (mul_ne_zero hd0 (pow_ne_zero _ (norm_pos_iff.mp (hr_pos.trans hz.1))))
  refine ⟨by rw [hdz_c]; exact mul_ne_zero hg_dz_ne hdz, ?_⟩
  rw [beltramiCoeff_apply, hdb_c, hdz_c, norm_div, norm_mul, norm_mul, norm_conj,
    mul_div_mul_right _ _ (norm_pos_iff.mpr hdz).ne', div_le_iff₀ (norm_pos_iff.mpr hg_dz_ne),
    (surgeryMap_dz_db d c M N (τ^[n] x) (surgeryIter d c τ M N n x z)).2,
    (surgeryMap_dz_db d c M N (τ^[n] x) (surgeryIter d c τ M N n x z)).1,
    norm_mul, norm_mul, norm_conj, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hη_n.2 (norm_nonneg _)

private lemma fiberBeltrami_props {X : Type*} {d : ℕ} {c : X → ℂ} (τ : X → X)
    {M : ℝ} {N : ℕ} (hS : SurgerySetup d c M N) (x : X) :
    tsupport (fiberBeltrami d c τ M N x) ⊆ Metric.closedBall (0 : ℂ) (1 + M) ∧
    IsCompactBeltramiCoeff (beltramiEccentricity ((2 : ℝ) ^ N)) (fiberBeltrami d c τ M N x) ∧
    SatisfiesBeltramiPullback (fiberBeltrami d c τ M N x) (fiberBeltrami d c τ M N (τ x))
      (surgeryMap d c M N x) Set.univ := by
  obtain ⟨hr_pos, hr_lt, _, _⟩ := surgeryRadius_props hS.1
  have hk₀_adm : IsBeltramiCoeff (beltramiEccentricity ((2 : ℝ) ^ N)) :=
    isBeltramiCoeff_beltramiEccentricity (one_le_pow₀ (by norm_num))
  obtain ⟨hU_disj, hQ_notA, hU_prior, hQIter_succ⟩ := fiberAnnulus_disj_and_holo τ hS
  let U : X → ℕ → Set ℂ := fun y n ↦ (surgeryIter d c τ M N n y) ⁻¹' (fiberAnnulus d c (τ^[n] y))
  have hU_open (y : X) (n : ℕ) : IsOpen (U y n) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt (contDiff_monicFiberMap d c (τ^[n] y)).continuous.norm continuous_const)).preimage
        (contDiff_surgeryIter d c τ M N n y).continuous
  have hU_succ (y : X) (n : ℕ) (z : ℂ) : z ∈ U y (n + 1) ↔ surgeryMap d c M N y z ∈ U (τ y) n := by
    simp only [U, mem_preimage, surgeryIter_succ', ← Function.iterate_succ_apply]
  have hμ_mem (y : X) {n : ℕ} {z : ℂ} (hz : z ∈ U y n) :
      fiberBeltrami d c τ M N y z = beltramiCoeff (surgeryIter d c τ M N (n + 1) y) z := by
    dsimp [fiberBeltrami]
    rw [tsum_eq_single n fun m hm ↦ Set.indicator_of_notMem
      (fun hzm ↦ Set.disjoint_left.mp (hU_disj y hm) hzm hz) _]; exact Set.indicator_of_mem hz _
  have hμ_not (y : X) {z : ℂ} (hz : ∀ n : ℕ, z ∉ U y n) : fiberBeltrami d c τ M N y z = 0 := by
    dsimp [fiberBeltrami]
    rw [show (fun n ↦ (U y n).indicator (beltramiCoeff (surgeryIter d c τ M N (n + 1) y)) z) =
      fun _ ↦ 0 from funext fun n ↦ Set.indicator_of_notMem (hz n) _, tsum_zero]
  have hsupp : tsupport (fiberBeltrami d c τ M N x) ⊆ Metric.closedBall (0 : ℂ) (1 + M) := by
    refine closure_minimal (fun z hz ↦ by_contra fun hnot ↦ ?_) isClosed_closedBall
    have hgt_all : ∀ n : ℕ, 1 + M < ‖monicFiberIter d c τ n x z‖ := by
      intro n; induction n with
      | zero => exact not_le.mp (mem_closedBall_zero_iff.not.mp hnot)
      | succ n ih => rw [monicFiberIter_succ]; exact monicFiberMap_norm_gt hS (τ^[n] x) ih
    have heq_all (n : ℕ) : surgeryIter d c τ M N n x z = monicFiberIter d c τ n x z :=
      surgeryIter_eq_monic_of_ge τ hS x z n fun k _ ↦ by
        rw [← monicFiberIter_succ]; linarith [hgt_all (k + 1), hS.2.1]
    exact hz (hμ_not x fun n hzn ↦ by
      have hge := hgt_all (n + 1); rw [monicFiberIter_succ, ← heq_all n] at hge
      linarith [hzn.2, hS.2.1])
  have hmeas : Measurable (fiberBeltrami d c τ M N x) := by
    refine measurable_of_tendsto_metrizable
      (f := fun K z ↦
        ∑ n ∈ Finset.range K, (U x n).indicator (beltramiCoeff (surgeryIter d c τ M N (n + 1) x)) z)
      (fun K ↦ Finset.measurable_sum _ fun n _ ↦
        ((measurable_planarWirtingerDerivBar _).div (measurable_planarWirtingerDeriv _)).indicator
          (hU_open x n).measurableSet) (tendsto_pi_nhds.mpr fun z ↦ ?_)
    by_cases hex : ∃ n : ℕ, z ∈ U x n
    · obtain ⟨n, hzn⟩ := hex; rw [hμ_mem x hzn]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop n] with m hm
      rw [Finset.sum_eq_single n (fun k _ hkn ↦ Set.indicator_of_notMem
        (fun hzk ↦ Set.disjoint_left.mp (hU_disj x hkn) hzk hzn) _)
        (fun hnot ↦ (hnot (Finset.mem_range.mpr hm)).elim), Set.indicator_of_mem hzn]
    · push Not at hex; rw [hμ_not x hex]
      exact tendsto_const_nhds.congr fun _ ↦ by simp [Set.indicator_of_notMem (hex _)]
  refine ⟨hsupp, ⟨hk₀_adm, hmeas.aestronglyMeasurable,
    (isCompact_closedBall (0 : ℂ) (1 + M)).of_isClosed_subset (isClosed_tsupport _) hsupp,
    Eventually.of_forall fun z ↦ ?_⟩,
    satisfiesBeltramiPullback_iff.mpr (Eventually.of_forall fun z ↦ ?_)⟩
  · by_cases hex : ∃ n : ℕ, z ∈ U x n
    · obtain ⟨n, hzn⟩ := hex; rw [hμ_mem x hzn]; exact (hQIter_succ x n hzn).2
    · push Not at hex; rw [hμ_not x hex, norm_zero]; exact hk₀_adm.nonneg
  · by_cases h0 : z ∈ U x 0
    · rw [hμ_not (τ x) fun m hm ↦ Set.disjoint_left.mp (hU_disj x (Nat.succ_ne_zero m))
        ((hU_succ x m z).mpr hm) h0, hμ_mem x h0]
      have hdz_ne : planarWirtingerDeriv (surgeryMap d c M N x) z ≠ 0 := by
        simpa only [surgeryIter, Function.iterate_zero_apply] using (hQIter_succ x 0 h0).1
      change planarWirtingerDerivBar (surgeryMap d c M N x) z +
          0 * conj (planarWirtingerDeriv (surgeryMap d c M N x) z) =
        beltramiCoeff (surgeryMap d c M N x) z *
          (planarWirtingerDeriv (surgeryMap d c M N x) z + 0 * _)
      rw [beltramiCoeff_apply, zero_mul, add_zero, zero_mul, add_zero, div_mul_cancel₀ _ hdz_ne]
    · by_cases hex : ∃ n : ℕ, z ∈ U x (n + 1)
      · obtain ⟨n, hzn⟩ := hex
        have hfz : surgeryMap d c M N x z ∈ U (τ x) n := (hU_succ x n z).mp hzn
        have hP_holo := hQ_notA x h0
        have hdz_ne : planarWirtingerDeriv (surgeryMap d c M N x) z ≠ 0 := by
          rw [hP_holo.2]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (by have := hS.1; omega))
            (pow_ne_zero _ (norm_pos_iff.mp (hr_pos.trans (hU_prior x hzn (Nat.succ_pos n)))))
        have hcomp_eq : surgeryIter d c τ M N (n + 2) x =
            surgeryIter d c τ M N (n + 1) (τ x) ∘ surgeryMap d c M N x :=
          funext fun w ↦ surgeryIter_succ' d c τ M N (n + 1) x w
        have hf := ((contDiff_surgeryMap d c M N x).differentiable one_ne_zero) z
        have hg := ((contDiff_surgeryIter d c τ M N (n + 1) (τ x)).differentiable one_ne_zero)
          (surgeryMap d c M N x z)
        have hgz_ne := (hQIter_succ (τ x) n hfz).1
        rw [hP_holo.1, map_zero, mul_zero, add_zero, zero_add, hμ_mem x hzn, hμ_mem (τ x) hfz,
          beltramiCoeff_apply, beltramiCoeff_apply, hcomp_eq, planarWirtingerDerivBar_comp hg hf,
          planarWirtingerDeriv_comp hg hf, hP_holo.1, map_zero, mul_zero, mul_zero, zero_add,
          add_zero]
        field_simp [hdz_ne, hgz_ne]
      · push Not at hex
        rw [hμ_not x (fun n ↦ match n with | 0 => h0 | k + 1 => hex k),
          hμ_not (τ x) (fun m hm ↦ hex m ((hU_succ x m z).mpr hm)), (hQ_notA x h0).1]; simp

private lemma surgeryIter_isBounded_iff {X : Type*} {d : ℕ} {c : X → ℂ} (τ : X → X)
    {M : ℝ} {N : ℕ} (hS : SurgerySetup d c M N) (x : X) (z : ℂ) :
    IsBounded (Set.range fun n : ℕ ↦ monicFiberIter d c τ n x z) ↔
      IsBounded (Set.range fun n : ℕ ↦ surgeryIter d c τ M N n x z) := by
  classical
  obtain ⟨_, _, hrd, hrd_half⟩ := surgeryRadius_props hS.1
  obtain ⟨_, hη_ball, _, hQIter_ball⟩ := surgery_ball_invar τ hS
  by_cases hhit : ∃ n : ℕ, ‖monicFiberMap d c (τ^[n] x) (monicFiberIter d c τ n x z)‖ <
      surgeryRadius d
  · set n₀ : ℕ := Nat.find hhit
    have hn₀ : ‖monicFiberMap d c (τ^[n₀] x) (monicFiberIter d c τ n₀ x z)‖ < surgeryRadius d :=
      Nat.find_spec hhit
    have heq_n₀ := surgeryIter_eq_monic_of_ge τ hS x z n₀ fun k hk ↦
      not_lt.mp (Nat.find_min hhit hk)
    have hP_after : ∀ k : ℕ, ‖monicFiberIter d c τ (k + (n₀ + 1)) x z‖ < surgeryRadius d := by
      intro k; induction k with
      | zero => simpa [monicFiberIter_succ] using hn₀
      | succ k ih =>
        rw [Nat.succ_add, monicFiberIter_succ, monicFiberMap_apply]
        have h1 : ‖(monicFiberIter d c τ (k + (n₀ + 1)) x z) ^ d + c (τ^[k + (n₀ + 1)] x)‖ ≤
            (surgeryRadius d) ^ d + M := (norm_add_le _ _).trans (by
          rw [norm_pow]; exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ih.le d) (hS.2.2.1 _))
        linarith [hS.2.2.2.1]
    have hQ_after : ∀ k : ℕ, ‖surgeryIter d c τ M N (k + (n₀ + 1)) x z‖ < surgeryRadius d := by
      have h1 : ‖surgeryIter d c τ M N (n₀ + 1) x z‖ < surgeryRadius d := by
        change ‖(dampedShift _ _ _)^[N] (monicFiberMap d c (τ^[n₀] x) _)‖ < surgeryRadius d
        rw [heq_n₀]
        exact mem_ball_zero_iff.mp ((hη_ball (τ^[n₀] x) _).mpr (mem_ball_zero_iff.mpr hn₀))
      intro k; rw [surgeryIter_add d c τ M N k (n₀ + 1) x z]; exact hQIter_ball k (τ^[n₀ + 1] x) h1
    have hbdd_of {f : ℕ → ℂ} (h : ∀ k : ℕ, ‖f (k + (n₀ + 1))‖ < surgeryRadius d) :
        IsBounded (Set.range f) := by
      refine (((Finset.finite_toSet (Finset.range (n₀ + 1))).image f).isBounded.union
        (isBounded_closedBall (x := (0 : ℂ)) (r := surgeryRadius d))).subset ?_
      rintro _ ⟨m, rfl⟩
      by_cases hm : m < n₀ + 1
      · exact Or.inl ⟨m, Finset.mem_range.mpr hm, rfl⟩
      · push Not at hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
        exact Or.inr (mem_closedBall_zero_iff.mpr (h k).le)
    exact ⟨fun _ ↦ hbdd_of hQ_after, fun _ ↦ hbdd_of hP_after⟩
  · push Not at hhit
    simp_rw [fun n ↦ surgeryIter_eq_monic_of_ge τ hS x z n fun k _ ↦ hhit k]

private lemma exists_isClosedKQuasidisk_fiberFilledJulia_of_bound {X : Type*}
    {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (τ : X → X) {M : ℝ} (hM0 : 0 ≤ M)
    (hc_le : ∀ x : X, ‖c x‖ ≤ M) (hM_lt : M < (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) :
    ∃ K : ℝ, 1 < K ∧ ∀ x : X, Complex.IsClosedKQuasidisk K (fiberFilledJulia d c τ x) := by
  classical
  obtain ⟨hr_pos, _, _, _⟩ := surgeryRadius_props hd
  have hba_pos : 0 < surgeryB d - surgeryA d M := sub_pos.mpr (surgeryA_lt_surgeryB hd hM0 hM_lt)
  set N : ℕ := max 1 (Nat.ceil (6 * surgeryRadius d / (surgeryB d - surgeryA d M) * M))
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hS : SurgerySetup d c M N := by
    refine ⟨hd, hM0, hc_le, hM_lt, hN_pos, fun x ↦ ?_⟩
    rw [show Real.sqrt (surgeryB d) = surgeryRadius d from Real.sqrt_sq hr_pos.le, norm_div,
      Complex.norm_natCast]
    have hceil : 6 * surgeryRadius d / (surgeryB d - surgeryA d M) * M ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hc_le x) hN_real_pos.le)
      (by positivity : 0 ≤ 3 * surgeryRadius d / (surgeryB d - surgeryA d M))
    refine h1.trans ?_
    rw [show 3 * surgeryRadius d / (surgeryB d - surgeryA d M) * (M / (N : ℝ)) =
      (3 * surgeryRadius d / (surgeryB d - surgeryA d M) * M) / (N : ℝ) by ring,
      div_le_iff₀ hN_real_pos]
    linarith [show 6 * surgeryRadius d / (surgeryB d - surgeryA d M) * M =
      2 * (3 * surgeryRadius d / (surgeryB d - surgeryA d M) * M) by ring]
  set K₀ : ℝ := (2 : ℝ) ^ N; set k₀ : ℝ := beltramiEccentricity K₀
  have hK₀_gt : 1 < K₀ := one_lt_pow₀ (by norm_num) hN_pos.ne'
  have hQ_props (x : X) := surgeryMap_qr_zero_lim hS x
  have hμ_props (x : X) := fiberBeltrami_props τ hS x
  let ρ : X → (ℂ ≃ₜ ℂ) :=
    fun x ↦ Classical.choose (exists_isCompactBeltramiSolution (hμ_props x).2.1)
  have hρ (x : X) : IsCompactBeltramiSolution k₀ (fiberBeltrami d c τ M N x) (ρ x) :=
    Classical.choose_spec (exists_isCompactBeltramiSolution (hμ_props x).2.1)
  let ψ : X → (ℂ ≃ₜ ℂ) := fun x ↦ PaperLib.Complex.originBeltramiHomeomorph (ρ x)
  have hψ_conj (x : X) (z : ℂ) : ψ (τ x) (surgeryMap d c M N x z) = (ψ x z) ^ d :=
    originBeltramiHomeomorph_apply_eq_pow (by omega : 1 ≤ d) (hρ x) (hρ (τ x))
      (hQ_props x).1 (hμ_props x).2.2 (hQ_props x).2.1 (hQ_props x).2.2 z
  have hψ_iter (n : ℕ) (x : X) (z : ℂ) :
      ψ (τ^[n] x) (surgeryIter d c τ M N n x z) = (ψ x z) ^ (d ^ n) := by
    induction n with
    | zero => simp [surgeryIter]
    | succ n ih =>
      rw [Function.iterate_succ_apply',
        show surgeryIter d c τ M N (n + 1) x z =
          surgeryMap d c M N (τ^[n] x) (surgeryIter d c τ M N n x z) from rfl,
        hψ_conj, ih, ← pow_mul, ← pow_succ]
  have hψ_disp (y : X) (w : ℂ) : ‖ψ y w - w‖ ≤ 5 * (1 + M) :=
    PaperLib.Complex.norm_originBeltramiHomeomorph_sub_self_le_five_mul
      (hρ y) (by linarith) (hμ_props y).1 w
  refine ⟨K₀, hK₀_gt, fun x ↦ ⟨(ψ x).symm,
    by simpa [ψ, k₀, maximalDilatation_beltramiEccentricity (by linarith : (-1 : ℝ) < K₀)] using
      isQuasiconformalHomeomorphOn_originSymm_univ (hρ x), ?_⟩⟩
  ext z
  have hmem_iff : z ∈ fiberFilledJulia d c τ x ↔ ‖ψ x z‖ ≤ 1 := by
    rw [mem_fiberFilledJulia_iff, surgeryIter_isBounded_iff τ hS x z]
    refine ⟨fun hbdd ↦ by_contra fun hgt ↦ ?_, fun hle ↦ ?_⟩
    · push Not at hgt; obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hgt).comp (tendsto_atTop_mono
          (fun n ↦ Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < d))) tendsto_id))
        (C + 5 * (1 + M) + 1)).exists
      dsimp only [Function.comp_apply, id_eq] at hn
      have hdisp := hψ_disp (τ^[n] x) (surgeryIter d c τ M N n x z); rw [hψ_iter n x z] at hdisp
      have htri := norm_sub_norm_le ((ψ x z) ^ (d ^ n)) (surgeryIter d c τ M N n x z)
      rw [norm_pow] at htri; linarith [hC _ ⟨n, rfl⟩]
    · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 5 * (1 + M))).subset ?_
      rintro _ ⟨n, rfl⟩; rw [mem_closedBall_zero_iff]
      have hdisp := hψ_disp (τ^[n] x) (surgeryIter d c τ M N n x z); rw [hψ_iter n x z] at hdisp
      have htri := norm_sub_norm_le (surgeryIter d c τ M N n x z) ((ψ x z) ^ (d ^ n))
      rw [norm_sub_rev, norm_pow] at htri
      linarith [pow_le_one₀ (norm_nonneg (ψ x z)) hle (n := d ^ n)]
  rw [hmem_iff]
  exact ⟨fun hle ↦ ⟨ψ x z, mem_closedBall_zero_iff.mpr hle, (ψ x).symm_apply_apply z⟩,
    fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz]; simpa [mem_closedBall_zero_iff] using hw⟩

/-- **Sester's degree-$d$ uniform fibered quasicircle straightening theorem (filled-in Julia
sets)**: over any compact topological space `X`, if `c : X → ℂ` is continuous, `d ≥ 2`, and
`‖c x‖ < (1 / 2) ^ (d / (d - 1))` for all `x ∈ X`, then there exists a uniform constant `K > 1`
such that every fibered filled-in Julia set `fiberFilledJulia d c τ x` is a closed
$K$-quasidisk. -/
theorem exists_isClosedKQuasidisk_fiberFilledJulia {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (hc_lt : ∀ x : X, ‖c x‖ < (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) :
    ∃ K : ℝ, 1 < K ∧ ∀ x : X, Complex.IsClosedKQuasidisk K (fiberFilledJulia d c τ x) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
    exact exists_isClosedKQuasidisk_fiberFilledJulia_of_bound hd τ (norm_nonneg (c x₀))
      (fun x ↦ hx₀ (mem_univ x)) (hc_lt x₀)
  · exact ⟨2, by norm_num, fun x ↦ (hX ⟨x⟩).elim⟩

/-- **Sester's degree-$d$ uniform fibered quasicircle straightening theorem (Julia sets)**: over
any compact topological space `X`, if `c : X → ℂ` is continuous, `d ≥ 2`, and
`‖c x‖ < (1 / 2) ^ (d / (d - 1))` for all `x ∈ X`, then there exists a uniform constant `K > 1`
such that every fibered Julia set `fiberJulia d c τ x` is a planar $K$-quasicircle. -/
theorem exists_isKQuasicircle_fiberJulia {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (hc_lt : ∀ x : X, ‖c x‖ < (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) :
    ∃ K : ℝ, 1 < K ∧ ∀ x : X, Complex.IsKQuasicircle K (fiberJulia d c τ x) := by
  obtain ⟨K, hK, hdisk⟩ := exists_isClosedKQuasidisk_fiberFilledJulia hd hc τ hc_lt
  exact ⟨K, hK, fun x ↦ by rw [fiberJulia_def]; exact (hdisk x).frontier_isKQuasicircle⟩

/-- Supremum-bound form of `Dynamics.exists_isClosedKQuasidisk_fiberFilledJulia`: under
`sSup (Set.range fun x ↦ ‖c x‖) < (1 / 2) ^ (d / (d - 1))` on a compact space `X`, every fibered
filled-in Julia set is a closed $K$-quasidisk with a uniform constant `K > 1`. -/
theorem exists_isClosedKQuasidisk_fiberFilledJulia_of_sSup_lt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (hc_sup : sSup (Set.range fun x : X ↦ ‖c x‖) < (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) :
    ∃ K : ℝ, 1 < K ∧ ∀ x : X, Complex.IsClosedKQuasidisk K (fiberFilledJulia d c τ x) := by
  refine exists_isClosedKQuasidisk_fiberFilledJulia hd hc τ fun x ↦ ?_
  have hbdd : BddAbove (Set.range fun y : X ↦ ‖c y‖) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image hc.norm).bddAbove
  exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hc_sup

/-- Supremum-bound form of `Dynamics.exists_isKQuasicircle_fiberJulia`: under
`sSup (Set.range fun x ↦ ‖c x‖) < (1 / 2) ^ (d / (d - 1))` on a compact space `X`, every fibered
Julia set is a $K$-quasicircle with a uniform constant `K > 1`. -/
theorem exists_isKQuasicircle_fiberJulia_of_sSup_lt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (hc_sup : sSup (Set.range fun x : X ↦ ‖c x‖) < (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) :
    ∃ K : ℝ, 1 < K ∧ ∀ x : X, Complex.IsKQuasicircle K (fiberJulia d c τ x) := by
  obtain ⟨K, hK, hdisk⟩ := exists_isClosedKQuasidisk_fiberFilledJulia_of_sSup_lt hd hc τ hc_sup
  exact ⟨K, hK, fun x ↦ by rw [fiberJulia_def]; exact (hdisk x).frontier_isKQuasicircle⟩

/-- Continuous-map norm form of `Dynamics.exists_isKQuasicircle_fiberJulia`: for `c : C(X, ℂ)` on
a compact space `X` with `‖c‖ < (1 / 2) ^ (d / (d - 1))`, every fibered Julia set is a
$K$-quasicircle with a uniform constant `K > 1`. -/
theorem exists_isKQuasicircle_fiberJulia_of_norm_lt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {d : ℕ} (hd : 2 ≤ d) (c : C(X, ℂ)) (τ : X → X)
    (hc_norm : ‖c‖ < (1 / 2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) :
    ∃ K : ℝ, 1 < K ∧ ∀ x : X, Complex.IsKQuasicircle K (fiberJulia d c τ x) :=
  exists_isKQuasicircle_fiberJulia hd c.continuous τ fun x ↦
    (ContinuousMap.norm_coe_le_norm c x).trans_lt hc_norm

end FiberedStraightening

/-! ### Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive witness over `(Bool, Bool.not)` at $c \equiv 0$, $d = 2$: the filled-in Julia
set is a closed $1$-quasidisk and the Julia set is a $1$-quasicircle (hence a quasicircle). -/
theorem witness_fibered_quasicircle_zero :
    Complex.IsClosedKQuasidisk 1 (fiberFilledJulia 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false) ∧
      Complex.IsKQuasicircle 1 (fiberJulia 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false) ∧
      Complex.IsQuasicircle (fiberJulia 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false) := by
  obtain ⟨hK, hJ, _, _, _⟩ := witness_fibered_quadratic_zero
  exact ⟨hK.symm ▸ Complex.isClosedKQuasidisk_closedUnitBall le_rfl,
    hJ.symm ▸ Complex.isKQuasicircle_unitSphere le_rfl,
    (hJ.symm ▸ Complex.isKQuasicircle_unitSphere le_rfl).isQuasicircle⟩

/-- Concrete sharpness witness over `(Bool, Bool.not)` at $c \equiv 3$, $d = 2$: the real axis
escapes to $\infty$ while $J_{\mathrm{false}}$ is nonempty and invariant under complex conjugation,
so $J_{\mathrm{false}}$ is disconnected and fails `Complex.IsQuasicircle` (and every
`Complex.IsKQuasicircle K`). -/
theorem witness_fiberJulia_not_isQuasicircle :
    ¬ IsConnected (fiberJulia 2 (fun _ : Bool ↦ (3 : ℂ)) Bool.not false) ∧
      ¬ Complex.IsQuasicircle (fiberJulia 2 (fun _ : Bool ↦ (3 : ℂ)) Bool.not false) ∧
      ∀ K : ℝ, ¬ Complex.IsKQuasicircle K
        (fiberJulia 2 (fun _ : Bool ↦ (3 : ℂ)) Bool.not false) := by
  let c : Bool → ℂ := fun _ ↦ (3 : ℂ)
  have hreal_esc : ∀ z : ℂ, z.im = 0 → z ∉ fiberFilledJulia 2 c Bool.not false := by
    intro z hzim hzK
    have hiter : ∀ k : ℕ, (monicFiberIter 2 c Bool.not (k + 1) false z).im = 0 ∧
        (3 : ℝ) * (2 : ℝ) ^ k ≤ (monicFiberIter 2 c Bool.not (k + 1) false z).re := by
      intro k; induction k with
      | zero =>
        simp only [zero_add, monicFiberIter_succ, monicFiberIter_zero, monicFiberMap_apply,
          pow_zero, mul_one, c]
        rw [show z ^ 2 = ((z.re ^ 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [sq, hzim]]
        exact ⟨by simp [-Complex.ofReal_pow], by
          simp [-Complex.ofReal_pow]; linarith [sq_nonneg z.re]⟩
      | succ k ih =>
        set w := monicFiberIter 2 c Bool.not (k + 1) false z
        rw [monicFiberIter_succ, monicFiberMap_apply]
        change (w ^ 2 + (3 : ℂ)).im = 0 ∧ (3 : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (w ^ 2 + (3 : ℂ)).re
        rw [show w ^ 2 = ((w.re ^ 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [sq, ih.1]]
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact ⟨by simp [-Complex.ofReal_pow], by
          simp [-Complex.ofReal_pow, pow_succ]; nlinarith [ih.2]⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (mem_fiberFilledJulia_iff.mp hzK)
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 3)) (C + 1)).exists
    linarith [hC _ ⟨k + 1, rfl⟩, (hiter k).2,
      Complex.re_le_norm (monicFiberIter 2 c Bool.not (k + 1) false z)]
  have hconj_iter (n : ℕ) (x : Bool) (z : ℂ) :
      monicFiberIter 2 c Bool.not n x (conj z) = conj (monicFiberIter 2 c Bool.not n x z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [monicFiberIter_succ, monicFiberMap_apply, ih, map_add, map_pow, c, map_ofNat]
  have hbdd_conj {w : ℂ}
      (hw : IsBounded (Set.range fun n ↦ monicFiberIter 2 c Bool.not n false w)) :
      IsBounded (Set.range fun n ↦ monicFiberIter 2 c Bool.not n false (conj w)) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hw
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset fun _ ⟨n, hn⟩ ↦ ?_
    dsimp only at hn; rw [← hn, mem_closedBall_zero_iff, hconj_iter, norm_conj]
    exact hC _ ⟨n, rfl⟩
  have hconj_K : conj '' fiberFilledJulia 2 c Bool.not false =
      fiberFilledJulia 2 c Bool.not false := by
    ext z; simp only [mem_image, mem_fiberFilledJulia_iff]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hbdd_conj hw, fun hz ↦ ⟨conj z, hbdd_conj hz, conj_conj z⟩⟩
  have hconj_J {z : ℂ} (hz : z ∈ fiberJulia 2 c Bool.not false) :
      conj z ∈ fiberJulia 2 c Bool.not false := by
    rw [fiberJulia_def] at hz ⊢
    have hmem : conj z ∈ conjCLE.toHomeomorph '' frontier (fiberFilledJulia 2 c Bool.not false) :=
      ⟨z, hz, rfl⟩
    rw [conjCLE.toHomeomorph.image_frontier] at hmem; exact hconj_K ▸ hmem
  have hnot_conn : ¬ IsConnected (fiberJulia 2 c Bool.not false) := by
    intro hconn
    let U₁ : Set ℂ := {z : ℂ | 0 < z.im}; let U₂ : Set ℂ := {z : ℂ | z.im < 0}
    have hJ_sub_K : fiberJulia 2 c Bool.not false ⊆ fiberFilledJulia 2 c Bool.not false :=
      frontier_subset_iff_isClosed.mpr
        (isCompact_fiberFilledJulia le_rfl continuous_const Bool.not false).isClosed
    have hsub : fiberJulia 2 c Bool.not false ⊆ U₁ ∪ U₂ := fun z hz ↦
      (lt_trichotomy z.im 0).elim Or.inr fun h ↦
        h.elim (fun h0 ↦ (hreal_esc z h0 (hJ_sub_K hz)).elim) Or.inl
    obtain ⟨z₀, hz₀⟩ := fiberJulia_nonempty le_rfl continuous_const Bool.not false
    have hne0 : z₀.im ≠ 0 := fun h ↦ hreal_esc z₀ h (hJ_sub_K hz₀)
    obtain ⟨w, _, hw1, hw2⟩ := hconn.isPreconnected U₁ U₂
      (isOpen_lt continuous_const Complex.continuous_im)
      (isOpen_lt Complex.continuous_im continuous_const) hsub
      ((lt_or_gt_of_ne hne0).elim (fun h ↦ ⟨conj z₀, hconj_J hz₀, by simpa [U₁] using h⟩)
        fun h ↦ ⟨z₀, hz₀, h⟩)
      ((lt_or_gt_of_ne hne0).elim (fun h ↦ ⟨z₀, hz₀, h⟩)
        fun h ↦ ⟨conj z₀, hconj_J hz₀, by simpa [U₂] using h⟩)
    exact lt_asymm (show 0 < w.im from hw1) (show w.im < 0 from hw2)
  exact ⟨hnot_conn, Complex.not_isQuasicircle_of_not_isConnected hnot_conn,
    fun _ ↦ Complex.not_isKQuasicircle_of_not_isConnected hnot_conn⟩

end Witnesses

end Dynamics
