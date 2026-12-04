module

public import PaperLib.Analysis.Sobolev.Stratified.Calculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Horizontal Hardy and Poincaré Inequalities on Carnot Groups

This module develops horizontal radius bounds, the Ruzhansky–Suragan horizontal $L^p$ Hardy
inequality (both punctured for $1 < p < \infty$, $p \ne N_1$ and unpunctured in the subcritical
regime $1 < p < N_1$), directional $L^p$ Poincaré inequalities on bounded open domains for all
$1 \le p < \infty$, the unpunctured Ruzhansky–Suragan horizontal $L^p$ Poincaré inequality across
compactly supported $C^1$ functions on bounded open domains, and whole-group dilation
counterexamples on arbitrary stratified Carnot groups (`CarnotGroup`).

## Main declarations

- `PaperLib.CarnotGroup.horRadius`, `PaperLib.CarnotGroup.horPoincareConst`: horizontal radius
  $\sup_{x \in D} \|\pi_1(x)\|$ of a domain $D \subseteq G$ and the Ruzhansky–Suragan horizontal
  Poincaré constant $|N_1 - p|^p / (p R)^p$.
- `PaperLib.CarnotGroup.bddAbove_norm_piOne_image_of_isBounded`,
  `PaperLib.CarnotGroup.norm_piOne_le_horRadius`, `PaperLib.CarnotGroup.norm_piOne_lt_horRadius`,
  `PaperLib.CarnotGroup.horRadius_nonneg`, `PaperLib.CarnotGroup.horRadius_pos`,
  `PaperLib.CarnotGroup.horRadius_mono`, `PaperLib.CarnotGroup.horRadius_ball_one`,
  `PaperLib.CarnotGroup.horRadius_closedBall_one`, `PaperLib.CarnotGroup.horPoincareConst_pos`,
  `PaperLib.CarnotGroup.horPoincareConst_lt_inv_rpow_of_lt`: positivity, monotonicity, strict
  interior bounds, metric-ball evaluations, and sub-directional comparison for `horRadius` and
  `horPoincareConst`.
- `PaperLib.CarnotGroup.integrableOn_hardy_punctured`,
  `PaperLib.CarnotGroup.horizontal_hardy_punctured`,
  `PaperLib.CarnotGroup.horizontal_hardy_smooth_punctured`,
  `PaperLib.CarnotGroup.integrableOn_hardy_subcritical`,
  `PaperLib.CarnotGroup.horizontal_hardy_subcritical`: Ruzhansky–Suragan horizontal $L^p$ Hardy
  inequalities on $C_{\mathrm{c}}^1(D \setminus \{\pi_1 = 0\})$ for $p \ne N_1$ and unpunctured on
  $C_{\mathrm{c}}^1(D)$ for $1 < p < N_1$.
- `PaperLib.CarnotGroup.directional_poincare_c1CompactSupport`,
  `PaperLib.CarnotGroup.poincare_inv_horRadius_c1CompactSupport`: directional horizontal $L^p$
  Poincaré inequalities on nonempty bounded open sets for all $1 \le p < \infty$.
- `PaperLib.CarnotGroup.horizontal_poincare_punctured`,
  `PaperLib.CarnotGroup.horizontal_poincare_c1CompactSupport`,
  `PaperLib.CarnotGroup.horizontal_poincare_smoothCompactSupport`,
  `PaperLib.CarnotGroup.not_exists_horizontal_poincare_univ`: punctured and unpunctured
  Ruzhansky–Suragan horizontal $L^p$ Poincaré inequalities, whole-group sharpness via anisotropic
  dilation scaling, and concrete Heisenberg model evaluations.
-/

public section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.CarnotGroup

open _root_.CarnotGroup

/-! ### 1. Horizontal Radius and Ruzhansky–Suragan Poincaré Constant -/

section HorizontalRadius

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- The **horizontal radius** `R(D) = sSup ((fun x ↦ ‖piOne x‖) '' D)` of a subset `D ⊆ G`. -/
noncomputable def horRadius (D : Set G) : ℝ := sSup ((fun x : G ↦ ‖piOne x‖) '' D)

/-- Definitional unfolding of `PaperLib.CarnotGroup.horRadius`. -/
theorem horRadius_def (D : Set G) : horRadius D = sSup ((fun x : G ↦ ‖piOne x‖) '' D) := by rfl

@[simp, grind =]
theorem horRadius_empty : horRadius (∅ : Set G) = 0 := by
  rw [horRadius_def, image_empty, Real.sSup_empty]

/-- On any bounded subset `D ⊆ G`, the horizontal norms `{‖piOne x‖ | x ∈ D}` are bounded above. -/
theorem bddAbove_norm_piOne_image_of_isBounded {D : Set G} (hD : IsBounded D) :
    BddAbove ((fun x : G ↦ ‖piOne x‖) '' D) := by
  obtain ⟨M, hM⟩ := hD.subset_closedBall (1 : G)
  refine ⟨M, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (norm_piOne_le_homNorm x).trans
    ((dist_one_right x).symm.trans_le (mem_closedBall.mp (hM hx)))

/-- Every point `x` of a bounded set `D ⊆ G` satisfies `‖piOne x‖ ≤ horRadius D`. -/
theorem norm_piOne_le_horRadius {D : Set G} (hD : IsBounded D) {x : G} (hx : x ∈ D) :
    ‖piOne x‖ ≤ horRadius D :=
  horRadius_def D ▸ le_csSup (bddAbove_norm_piOne_image_of_isBounded hD) ⟨x, hx, rfl⟩

/-- Nonnegativity of `horRadius D` for every subset `D ⊆ G`. -/
theorem horRadius_nonneg (D : Set G) : 0 ≤ horRadius D :=
  horRadius_def D ▸ Real.sSup_nonneg fun _ ⟨x, _, hy⟩ ↦ hy ▸ norm_nonneg (piOne x)

/-- Every nonempty bounded open set `D ⊆ G` has strictly positive horizontal radius. -/
theorem horRadius_pos {D : Set G} (hopen : IsOpen D) (hne : D.Nonempty) (hbdd : IsBounded D) :
    0 < horRadius D := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  let k₀ : Fin (horDim G) := ⟨0, horDim_pos (G := G)⟩
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  let x₁ : G := horFlow k₀ ε x₀
  have hx₁ : x₁ ∈ D := hball <| by
    rw [mem_ball, dist_comm, dist_horFlow_self, abs_of_pos hε]; exact half_lt_self hr
  have hnorm_diff : ‖piOne x₁ - piOne x₀‖ = ε := by
    rw [show piOne x₁ - piOne x₀ = ε • EuclideanSpace.single k₀ (1 : ℝ) by
      rw [piOne_horFlow, add_sub_cancel_left], norm_smul, PiLp.norm_single, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hε, abs_one, mul_one]
  linarith [hnorm_diff ▸ norm_sub_le (piOne x₁) (piOne x₀),
    norm_piOne_le_horRadius hbdd hx₀, norm_piOne_le_horRadius hbdd hx₁]

/-- Monotonicity of `horRadius` on subsets of a bounded set `D₂ ⊆ G`. -/
theorem horRadius_mono {D₁ D₂ : Set G} (hsub : D₁ ⊆ D₂) (hbdd : IsBounded D₂) :
    horRadius D₁ ≤ horRadius D₂ := by
  rcases D₁.eq_empty_or_nonempty with rfl | hne
  · exact horRadius_empty.trans_le (horRadius_nonneg D₂)
  · rw [horRadius_def, horRadius_def]
    exact csSup_le_csSup (bddAbove_norm_piOne_image_of_isBounded hbdd) (hne.image _)
      (image_mono hsub)

/-- Strict interior bound `‖piOne x‖ < horRadius D` for every point `x` of a bounded open set `D`.
-/
theorem norm_piOne_lt_horRadius {D : Set G} (hopen : IsOpen D) (hbdd : IsBounded D)
    {x : G} (hx : x ∈ D) : ‖piOne x‖ < horRadius D := by
  by_cases hpi : piOne x = 0
  · rw [hpi, norm_zero]; exact horRadius_pos hopen ⟨x, hx⟩ hbdd
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hnx : 0 < ‖piOne x‖ := norm_pos_iff.mpr hpi
    let u : EuclideanSpace ℝ (Fin (horDim G)) := ‖piOne x‖⁻¹ • piOne x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
    let y : G := x * horizontalEmbed (δ • u)
    have hy : y ∈ D := hball <| by
      rw [mem_ball, dist_comm, dist_eq_homNorm, inv_mul_cancel_left, homNorm_horizontalEmbed,
        norm_smul, Real.norm_of_nonneg hδ.le, hu_norm, mul_one]
      exact half_lt_self hr
    have hny : ‖piOne y‖ = ‖piOne x‖ + δ := by
      have hpy : piOne y = (1 + δ * ‖piOne x‖⁻¹) • piOne x := by
        dsimp only [y, u]; rw [piOne_mul, piOne_horizontalEmbed, smul_smul, add_smul, one_smul]
      rw [hpy, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, mul_assoc,
        inv_mul_cancel₀ hnx.ne', mul_one]
    linarith [norm_piOne_le_horRadius hbdd hy]

/-- Strict coordinate bound `|piOne x k| < horRadius D` for every `x` in a bounded open set `D`. -/
theorem abs_piOne_apply_lt_horRadius (k : Fin (horDim G)) {D : Set G} (hopen : IsOpen D)
    (hbdd : IsBounded D) {x : G} (hx : x ∈ D) : |piOne x k| < horRadius D := by
  have hcoord : |piOne x k| ≤ ‖piOne x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (piOne x) k
  exact hcoord.trans_lt (norm_piOne_lt_horRadius hopen hbdd hx)

/-- Exact horizontal radius of a Carnot open ball `Metric.ball 1 r` (`0 < r`). -/
theorem horRadius_ball_one {r : ℝ} (hr : 0 < r) : horRadius (Metric.ball (1 : G) r) = r := by
  apply le_antisymm
  · rw [horRadius_def]
    refine csSup_le ((Metric.nonempty_ball.mpr hr).image _) fun y ⟨x, hx, hy⟩ ↦ hy ▸ ?_
    exact (norm_piOne_le_homNorm x).trans ((dist_one_right x).symm.trans_lt (mem_ball.mp hx)).le
  · refine le_of_forall_lt fun s hs ↦ ?_
    by_cases hs0 : s ≤ 0
    · exact hs0.trans_lt (horRadius_pos isOpen_ball (Metric.nonempty_ball.mpr hr) isBounded_ball)
    · push Not at hs0
      let t : ℝ := (s + r) / 2
      have ht_pos : 0 < t := by dsimp [t]; linarith
      let x : G := horizontalEmbed (t • horBasisVec (G := G) ⟨0, horDim_pos (G := G)⟩)
      have hx : x ∈ Metric.ball (1 : G) r := by
        rw [mem_ball, _root_.CarnotGroup.dist_one_right, homNorm_horizontalEmbed, norm_smul,
          norm_horBasisVec, Real.norm_of_nonneg ht_pos.le, mul_one]
        dsimp [t]; linarith
      have hle := norm_piOne_le_horRadius isBounded_ball hx
      rw [show ‖piOne x‖ = t by
        dsimp [x]; rw [piOne_horizontalEmbed, norm_smul, norm_horBasisVec,
          Real.norm_of_nonneg ht_pos.le, mul_one]] at hle
      dsimp [t] at hle; linarith

/-- Exact horizontal radius of a Carnot closed ball `Metric.closedBall 1 r` (`0 ≤ r`). -/
theorem horRadius_closedBall_one {r : ℝ} (hr : 0 ≤ r) :
    horRadius (Metric.closedBall (1 : G) r) = r := by
  apply le_antisymm
  · rw [horRadius_def]
    refine csSup_le ((Metric.nonempty_closedBall.mpr hr).image _) fun y ⟨x, hx, hy⟩ ↦ hy ▸ ?_
    exact (norm_piOne_le_homNorm x).trans ((dist_one_right x).symm.trans_le (mem_closedBall.mp hx))
  · let x : G := horizontalEmbed (r • horBasisVec (G := G) ⟨0, horDim_pos (G := G)⟩)
    have hx : x ∈ Metric.closedBall (1 : G) r := by
      rw [mem_closedBall, _root_.CarnotGroup.dist_one_right, homNorm_horizontalEmbed, norm_smul,
        norm_horBasisVec, Real.norm_of_nonneg hr, mul_one]
    have hle := norm_piOne_le_horRadius isBounded_closedBall hx
    rwa [show ‖piOne x‖ = r by
      dsimp [x]; rw [piOne_horizontalEmbed, norm_smul, norm_horBasisVec,
        Real.norm_of_nonneg hr, mul_one]] at hle

end HorizontalRadius

section HorPoincareConst

/-- The Ruzhansky–Suragan horizontal Poincaré constant `|N₁ - p| ^ p / (p * R) ^ p`. -/
noncomputable def horPoincareConst (N₁ : ℕ) (p R : ℝ) : ℝ := |(N₁ : ℝ) - p| ^ p / (p * R) ^ p

/-- Definitional unfolding of `PaperLib.CarnotGroup.horPoincareConst`. -/
theorem horPoincareConst_def (N₁ : ℕ) (p R : ℝ) :
    horPoincareConst N₁ p R = |(N₁ : ℝ) - p| ^ p / (p * R) ^ p := by rfl

@[simp, grind =]
theorem horPoincareConst_self {N₁ : ℕ} (hN₁ : 1 ≤ N₁) (R : ℝ) :
    horPoincareConst N₁ (N₁ : ℝ) R = 0 := by
  have hpos : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  rw [horPoincareConst_def, sub_self, abs_zero, Real.zero_rpow hpos.ne', zero_div]

/-- Factorization `horPoincareConst N₁ p R = (|N₁ - p| ^ p / p ^ p) * (1 / R ^ p)` for `0 ≤ p, R`.
-/
theorem horPoincareConst_eq_div_mul_inv_rpow (N₁ : ℕ) {p R : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) :
    horPoincareConst N₁ p R = (|(N₁ : ℝ) - p| ^ p / p ^ p) * (1 / R ^ p) := by
  rw [horPoincareConst_def, Real.mul_rpow hp hR, div_mul_div_comm, mul_one]

/-- Nonnegativity of `horPoincareConst N₁ p R` for `0 ≤ p` and `0 ≤ R`. -/
theorem horPoincareConst_nonneg (N₁ : ℕ) {p R : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) :
    0 ≤ horPoincareConst N₁ p R :=
  div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (mul_nonneg hp hR) p)

/-- Strict positivity of `horPoincareConst N₁ p R` when `0 < p`, `p ≠ N₁`, and `0 < R`. -/
theorem horPoincareConst_pos {N₁ : ℕ} {p R : ℝ} (hp : 0 < p) (hne : p ≠ (N₁ : ℝ)) (hR : 0 < R) :
    0 < horPoincareConst N₁ p R :=
  div_pos (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) p)
    (Real.rpow_pos_of_pos (mul_pos hp hR) p)

/-- For `1 ≤ N₁ < p` and `0 < R`, the Ruzhansky–Suragan constant is strictly dominated by the
directional Poincaré constant `1 / R ^ p`. -/
theorem horPoincareConst_lt_inv_rpow_of_lt {N₁ : ℕ} {p R : ℝ} (hN₁ : 1 ≤ N₁) (hp : (N₁ : ℝ) < p)
    (hR : 0 < R) : horPoincareConst N₁ p R < 1 / R ^ p := by
  have hN₁_pos : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  have hp_pos : 0 < p := hN₁_pos.trans hp
  have habs : |(N₁ : ℝ) - p| < p := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hp)]; linarith
  have hpR_pos : 0 < p ^ p * R ^ p :=
    mul_pos (Real.rpow_pos_of_pos hp_pos p) (Real.rpow_pos_of_pos hR p)
  rw [horPoincareConst_def, Real.mul_rpow hp_pos.le hR.le]
  refine (div_lt_div_of_pos_right (Real.rpow_lt_rpow (abs_nonneg _) habs hp_pos) hpR_pos).trans_eq
    ?_
  rw [div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hp_pos p).ne']

/-- Non-strict comparison `horPoincareConst N₁ p R ≤ 1 / R ^ p` when `1 ≤ N₁ < p` and `0 < R`. -/
theorem horPoincareConst_le_inv_rpow_of_lt {N₁ : ℕ} {p R : ℝ} (hN₁ : 1 ≤ N₁) (hp : (N₁ : ℝ) < p)
    (hR : 0 < R) : horPoincareConst N₁ p R ≤ 1 / R ^ p :=
  (horPoincareConst_lt_inv_rpow_of_lt hN₁ hp hR).le

end HorPoincareConst

/-! ### 2. Ruzhansky–Suragan Horizontal $L^p$ Hardy Inequalities -/

section HorizontalHardy

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private lemma integrable_of_cont_vanish_tsupport {u f : G → ℝ} (hf : Continuous f)
    (hu : HasCompactSupport u) (h0 : ∀ x, x ∉ tsupport u → f x = 0) :
    Integrable f (HomogeneousGroup.haarMeasure G) :=
  hf.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact hu fun x hx ↦ by
      by_contra hm; exact hx (h0 x hm)

private lemma setIntegral_eq_of_vanish_tsupport {D : Set G} {u f : G → ℝ}
    (hu : IsC1CompactSupport D u) (h0 : ∀ x, x ∉ tsupport u → f x = 0) :
    ∫ x in D, f x ∂HomogeneousGroup.haarMeasure G = ∫ x, f x ∂HomogeneousGroup.haarMeasure G :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦
    h0 x fun hm ↦ hxD ((isC1CompactSupport_iff.mp hu).2.2 hm)

private lemma horGrad_eq_zero_of_notMem_tsupport {u : G → ℝ} {x : G} (hx : x ∉ tsupport u) :
    horGrad u x = 0 := by
  ext k; rw [horGrad_apply]; simp [horDeriv_eq_zero_of_notMem_tsupport k hx]

/-- For `0 < p` and `IsC1CompactSupport D u`, `x ↦ |u x| ^ p` is Haar-integrable on `G`. -/
theorem IsC1CompactSupport.integrable_abs_rpow {D : Set G} {p : ℝ} (hp : 0 < p) {u : G → ℝ}
    (hu : IsC1CompactSupport D u) :
    Integrable (fun x ↦ |u x| ^ p) (HomogeneousGroup.haarMeasure G) :=
  integrable_of_cont_vanish_tsupport ((hu.continuous.abs).rpow_const fun _ ↦ Or.inr hp.le)
    (isC1CompactSupport_iff.mp hu).2.1 fun _ hx ↦
      by simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp.ne']

/-- For `0 < p` and `IsC1CompactSupport D u`, `x ↦ |u x| ^ p` is Haar-integrable on `D`. -/
theorem IsC1CompactSupport.integrableOn_abs_rpow {D : Set G} {p : ℝ} (hp : 0 < p) {u : G → ℝ}
    (hu : IsC1CompactSupport D u) :
    IntegrableOn (fun x ↦ |u x| ^ p) D (HomogeneousGroup.haarMeasure G) :=
  (hu.integrable_abs_rpow hp).integrableOn

/-- For `0 < p` and `IsC1CompactSupport D u`, `x ↦ |horDeriv k u x| ^ p` is Haar-integrable on `G`.
-/
theorem IsC1CompactSupport.integrable_abs_horDeriv_rpow (k : Fin (horDim G)) {D : Set G} {p : ℝ}
    (hp : 0 < p) {u : G → ℝ} (hu : IsC1CompactSupport D u) :
    Integrable (fun x ↦ |horDeriv k u x| ^ p) (HomogeneousGroup.haarMeasure G) :=
  integrable_of_cont_vanish_tsupport
    (((hasCompactSupport_horDeriv k hu).1.abs).rpow_const fun _ ↦ Or.inr hp.le)
    (isC1CompactSupport_iff.mp hu).2.1 fun _ hx ↦
      by simp [horDeriv_eq_zero_of_notMem_tsupport k hx, Real.zero_rpow hp.ne']

/-- For `0 < p` and `IsC1CompactSupport D u`, `x ↦ |horDeriv k u x| ^ p` is Haar-integrable on `D`.
-/
theorem IsC1CompactSupport.integrableOn_abs_horDeriv_rpow (k : Fin (horDim G)) {D : Set G} {p : ℝ}
    (hp : 0 < p) {u : G → ℝ} (hu : IsC1CompactSupport D u) :
    IntegrableOn (fun x ↦ |horDeriv k u x| ^ p) D (HomogeneousGroup.haarMeasure G) :=
  (hu.integrable_abs_horDeriv_rpow k hp).integrableOn

/-- Continuity of `horGrad u` for any `IsC1CompactSupport D u` test function. -/
theorem IsC1CompactSupport.continuous_horGrad {D : Set G} {u : G → ℝ}
    (hu : IsC1CompactSupport D u) : Continuous (horGrad u) := by
  rw [show horGrad u = fun x ↦ WithLp.toLp 2 (fun k ↦ horDeriv k u x) from
    funext fun x ↦ horGrad_def u x]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (horDim G) ↦ ℝ)).comp
    (continuous_pi fun k ↦ (hasCompactSupport_horDeriv k hu).1)

/-- For `0 < p` and `IsC1CompactSupport D u`, `x ↦ ‖horGrad u x‖ ^ p` is Haar-integrable on `G`. -/
theorem IsC1CompactSupport.integrable_norm_horGrad_rpow {D : Set G} {p : ℝ} (hp : 0 < p)
    {u : G → ℝ} (hu : IsC1CompactSupport D u) :
    Integrable (fun x ↦ ‖horGrad u x‖ ^ p) (HomogeneousGroup.haarMeasure G) :=
  integrable_of_cont_vanish_tsupport ((hu.continuous_horGrad.norm).rpow_const fun _ ↦ Or.inr hp.le)
    (isC1CompactSupport_iff.mp hu).2.1 fun _ hx ↦
      by simp [horGrad_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp.ne']

/-- For `0 < p` and `IsC1CompactSupport D u`, `x ↦ ‖horGrad u x‖ ^ p` is Haar-integrable on `D`. -/
theorem IsC1CompactSupport.integrableOn_norm_horGrad_rpow {D : Set G} {p : ℝ} (hp : 0 < p)
    {u : G → ℝ} (hu : IsC1CompactSupport D u) :
    IntegrableOn (fun x ↦ ‖horGrad u x‖ ^ p) D (HomogeneousGroup.haarMeasure G) :=
  (hu.integrable_norm_horGrad_rpow hp).integrableOn

private lemma one_le_coe_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top

private lemma contDiffAt_norm_piOne_rpow_coords {w : Fin (HomogeneousGroup.dim G) → ℝ}
    (hw : piOne ((HomogeneousGroup.coords (G := G)).symm w) ≠ 0) (α : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : Fin (HomogeneousGroup.dim G) → ℝ ↦
        ‖piOne ((HomogeneousGroup.coords (G := G)).symm v)‖ ^ α) w := by
  have hsq_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun v : Fin (HomogeneousGroup.dim G) → ℝ ↦
        ‖piOne ((HomogeneousGroup.coords (G := G)).symm v)‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_piOne_coords
  have hcomp := (Real.contDiffAt_rpow_const_of_ne (p := α / 2)
    (pow_ne_zero 2 (norm_pos_iff.mpr hw).ne')).comp w hsq_cd.contDiffAt
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_natCast ‖piOne ((HomogeneousGroup.coords (G := G)).symm v)‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]; ring_nf

private lemma contDiff_piOne_coord_k (k : Fin (horDim G)) :
    ContDiff ℝ 1 (fun v : Fin (HomogeneousGroup.dim G) → ℝ ↦
      piOne ((HomogeneousGroup.coords (G := G)).symm v) k) :=
  ((contDiff_apply ℝ (fun _ : Fin (horDim G) ↦ ℝ) k).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (horDim G) ↦ ℝ)).contDiff.comp
      contDiff_piOne_coords)).of_le one_le_coe_top

private lemma differentiableAt_piOne_div_norm_rpow (p : ℝ) (k : Fin (horDim G)) {x : G}
    (hx : piOne x ≠ 0) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ ‖piOne (horFlow k τ x)‖ ^ (-p) * piOne (horFlow k τ x) k)
      0 := by
  have hw : piOne ((HomogeneousGroup.coords (G := G)).symm (HomogeneousGroup.coords x)) ≠ 0 := by
    simpa using hx
  exact differentiableAt_horFlow_zero k (f := fun y : G ↦ ‖piOne y‖ ^ (-p) * piOne y k)
    ((((contDiffAt_norm_piOne_rpow_coords hw (-p)).of_le one_le_coe_top).mul
      ((contDiff_piOne_coord_k (G := G) k).contDiffAt
        (x := HomogeneousGroup.coords x))).differentiableAt one_ne_zero)

private lemma abs_rpow_sub_two_mul_self {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |(|s| ^ (p - 2) * s)| = |s| ^ (p - 1) := by
  by_cases hs : s = 0
  · simp [hs, Real.zero_rpow (sub_pos.mpr hp).ne']
  · have hpos : 0 < |s| := abs_pos.mpr hs
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos (p - 2)),
      ← Real.rpow_add_one hpos.ne' (p - 2)]; ring_nf

private lemma hardy_pow_le_of_linear_bound {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    {w g : G → ℝ} (hw_nn : ∀ x, 0 ≤ w x) (hg_nn : ∀ x, 0 ≤ g x)
    (hw_int : Integrable w (HomogeneousGroup.haarMeasure G))
    (hg_int : Integrable (fun x ↦ g x ^ p) (HomogeneousGroup.haarMeasure G))
    (hprod_int : Integrable (fun x ↦ p * (w x ^ ((p - 1) / p) * g x))
      (HomogeneousGroup.haarMeasure G))
    (hlin : c * ∫ x, w x ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x, p * (w x ^ ((p - 1) / p) * g x) ∂HomogeneousGroup.haarMeasure G) :
    (c ^ p / p ^ p) * ∫ x, w x ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x, g x ^ p ∂HomogeneousGroup.haarMeasure G := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hp0 : 0 < p := zero_lt_one.trans hp
  let α : ℝ := c / p
  have hα : 0 < α := div_pos hc hp0
  have hpt : ∀ x : G, α ^ (p - 1) * (p * (w x ^ ((p - 1) / p) * g x)) ≤
      (p - 1) * α ^ p * w x + g x ^ p := fun x ↦ by
    have ham := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (sub_pos.mpr hp).le hp0.le)
      (one_div_nonneg.mpr hp0.le) (mul_nonneg (Real.rpow_nonneg hα.le p) (hw_nn x))
      (Real.rpow_nonneg (hg_nn x) p) (by field_simp; ring)
    rw [Real.mul_rpow (Real.rpow_nonneg hα.le p) (hw_nn x), ← Real.rpow_mul hα.le,
      mul_div_cancel₀ _ hp0.ne', ← Real.rpow_mul (hg_nn x), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at ham
    calc α ^ (p - 1) * (p * (w x ^ ((p - 1) / p) * g x))
      _ = p * (α ^ (p - 1) * w x ^ ((p - 1) / p) * g x) := by ring
      _ ≤ p * ((p - 1) / p * (α ^ p * w x) + 1 / p * g x ^ p) :=
          mul_le_mul_of_nonneg_left ham hp0.le
      _ = (p - 1) * α ^ p * w x + g x ^ p := by field_simp
  have hscale : α ^ (p - 1) * (c * ∫ x, w x ∂μ) = p * α ^ p * ∫ x, w x ∂μ := by
    have hαp : α ^ (p - 1) * α = α ^ p := by
      rw [← Real.rpow_add_one hα.ne' (p - 1)]; ring_nf
    calc α ^ (p - 1) * (c * ∫ x, w x ∂μ)
      _ = p * (α ^ (p - 1) * α) * ∫ x, w x ∂μ := by dsimp [α]; field_simp
      _ = p * α ^ p * ∫ x, w x ∂μ := by rw [hαp]
  have step1 : p * α ^ p * ∫ x, w x ∂μ ≤
      ∫ x, α ^ (p - 1) * (p * (w x ^ ((p - 1) / p) * g x)) ∂μ := by
    rw [← hscale, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hlin (Real.rpow_nonneg hα.le _)
  have step2 : ∫ x, α ^ (p - 1) * (p * (w x ^ ((p - 1) / p) * g x)) ∂μ ≤
      (p - 1) * α ^ p * ∫ x, w x ∂μ + ∫ x, g x ^ p ∂μ := by
    refine (integral_mono (hprod_int.const_mul _) ((hw_int.const_mul _).add hg_int) hpt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (hw_int.const_mul _) hg_int, integral_const_mul]
  change (c ^ p / p ^ p) * ∫ x, w x ∂μ ≤ ∫ x, g x ^ p ∂μ
  rw [← Real.div_rpow hc.le hp0.le p]
  linarith

private lemma weighted_hardy_div_pt {D U : Set G} {p : ℝ} (hp : 1 < p) {u : G → ℝ}
    (hu : IsC1CompactSupport D u) {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hU_open : IsOpen U) (hU_ker : {x : G | piOne x = 0} ⊆ U)
    (hU_zero : ∀ y ∈ U, (ψ ‖piOne y‖ = 0 ∧ deriv ψ ‖piOne y‖ = 0) ∨ u y = 0) :
    let W : G → EuclideanSpace ℝ (Fin (horDim G)) := fun y ↦ ‖piOne y‖ ^ (-p) • piOne y
    let V : G → EuclideanSpace ℝ (Fin (horDim G)) := fun y ↦ (ψ ‖piOne y‖ * |u y| ^ p) • W y
    (∀ k : Fin (horDim G),
      ContDiff ℝ 1 ((fun x ↦ V x k) ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
        HasCompactSupport (fun x ↦ V x k)) ∧
    ∀ x : G, horDiv V x =
      ((horDim G : ℝ) - p) * (ψ ‖piOne x‖ * (|u x| ^ p / ‖piOne x‖ ^ p)) +
        deriv ψ ‖piOne x‖ * ‖piOne x‖ ^ (1 - p) * |u x| ^ p +
        p * ψ ‖piOne x‖ * |u x| ^ (p - 2) * u x * inner ℝ (W x) (horGrad u x) := by
  intro W V
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu_raw := isC1CompactSupport_iff.mp hu
  have hup_raw := isC1CompactSupport_iff.mp (hu.abs_rpow hp)
  have hU_prod_zero : ∀ y ∈ U, ψ ‖piOne y‖ * |u y| ^ p = 0 := fun y hy ↦ by
    rcases hU_zero y hy with ⟨h0, _⟩ | h0 <;> simp [h0, Real.zero_rpow hp0.ne']
  have hV_reg : ∀ k : Fin (horDim G),
      ContDiff ℝ 1 ((fun x ↦ V x k) ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
        HasCompactSupport (fun x ↦ V x k) := fun k ↦ by
    refine ⟨contDiff_iff_contDiffAt.mpr fun v ↦ ?_,
      HasCompactSupport.of_support_subset_isCompact hu_raw.2.1 fun x hx ↦
        subset_tsupport u fun h0 ↦ hx (by simp [V, h0, Real.zero_rpow hp0.ne'])⟩
    by_cases hvU : (HomogeneousGroup.coords (G := G)).symm v ∈ U
    · have hopen := hU_open.preimage HomogeneousGroup.coords.symm.continuous
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hvU, fun z hz ↦ by
          simp [Function.comp_apply, V, hU_prod_zero _ hz]⟩)
    · have hpi : piOne ((HomogeneousGroup.coords (G := G)).symm v) ≠ 0 := fun h0 ↦ hvU (hU_ker h0)
      have hψ_v : ContDiffAt ℝ 1 (fun z ↦ ψ ‖piOne ((HomogeneousGroup.coords (G := G)).symm z)‖)
          v := by
        simpa [Real.rpow_one, Function.comp_def] using (hψ_cd.of_le one_le_coe_top).contDiffAt.comp
          v ((contDiffAt_norm_piOne_rpow_coords hpi 1).of_le one_le_coe_top)
      simpa [Function.comp_def, V, W, mul_assoc] using (hψ_v.mul hup_raw.1.contDiffAt).mul
        (((contDiffAt_norm_piOne_rpow_coords hpi (-p)).of_le one_le_coe_top).mul
          (contDiff_piOne_coord_k (G := G) k).contDiffAt)
  refine ⟨hV_reg, fun x ↦ ?_⟩
  by_cases hxU : x ∈ U
  · have hV0 : horDiv V x = 0 := by
      rw [horDiv_def]
      refine Finset.sum_eq_zero fun k _ ↦ horDeriv_eq_zero_of_notMem_tsupport k fun hvk ↦ ?_
      have hsub : support (fun y ↦ V y k) ⊆ Uᶜ := fun y hy hyU ↦
        hy (by simp [V, hU_prod_zero y hyU])
      exact (closure_minimal hsub hU_open.isClosed_compl hvk) hxU
    rw [hV0]
    rcases hU_zero x hxU with ⟨hψ0, hdψ0⟩ | hu0
    · simp [hψ0, hdψ0]
    · simp [hu0, Real.zero_rpow hp0.ne']
  · have hpi : piOne x ≠ 0 := fun h0 ↦ hxU (hU_ker h0)
    have hpn : 0 < ‖piOne x‖ := norm_pos_iff.mpr hpi
    have hdiff_u : ∀ k, DifferentiableAt ℝ (fun τ ↦ u (horFlow k τ x)) 0 := fun k ↦
      differentiableAt_horFlow_zero k (hu_raw.1.differentiable one_ne_zero _)
    have hdiff_up : ∀ k, DifferentiableAt ℝ (fun τ ↦ |u (horFlow k τ x)| ^ p) 0 := fun k ↦
      differentiableAt_horFlow_zero k (hup_raw.1.differentiable one_ne_zero _)
    have hdiff_norm : ∀ k, DifferentiableAt ℝ (fun τ ↦ ‖piOne (horFlow k τ x)‖) 0 := fun k ↦ by
      have hw : piOne ((HomogeneousGroup.coords (G := G)).symm (HomogeneousGroup.coords x)) ≠ 0 :=
        by simpa using hpi
      simpa [Real.rpow_one] using differentiableAt_horFlow_zero k
        (f := fun y : G ↦ ‖piOne y‖ ^ (1 : ℝ))
        (((contDiffAt_norm_piOne_rpow_coords hw 1).of_le one_le_coe_top).differentiableAt
          one_ne_zero)
    have hdiff_ψ : ∀ k, DifferentiableAt ℝ (fun τ ↦ ψ ‖piOne (horFlow k τ x)‖) 0 := fun k ↦
      DifferentiableAt.comp 0 (by
        rw [horFlow_zero]; exact (hψ_cd.of_le one_le_coe_top).differentiable one_ne_zero _)
        (hdiff_norm k)
    have hgrad_ψ : horGrad (fun y : G ↦ ψ ‖piOne y‖) x =
        (deriv ψ ‖piOne x‖ * ‖piOne x‖⁻¹) • piOne x := by
      have hd := ((hψ_cd.of_le one_le_coe_top).differentiable one_ne_zero ‖piOne x‖).hasDerivAt
      rw [show (fun y : G ↦ ψ ‖piOne y‖) = ψ ∘ fun y : G ↦ ‖piOne y‖ from rfl,
        horGrad_comp_scalar (f := fun y : G ↦ ‖piOne y‖) hd hdiff_norm,
        horGrad_norm_piOne hpi, smul_smul]
    have hgrad_prod : horGrad (fun y : G ↦ ψ ‖piOne y‖ * |u y| ^ p) x =
        (|u x| ^ p * deriv ψ ‖piOne x‖ * ‖piOne x‖⁻¹) • piOne x +
          (p * ψ ‖piOne x‖ * |u x| ^ (p - 2) * u x) • horGrad u x := by
      rw [horGrad_mul hdiff_ψ hdiff_up, hgrad_ψ, horGrad_abs_rpow hp hdiff_u, smul_smul, smul_smul]
      congr 1 <;> [ring_nf; (congr 1; ring)]
    have hleib : ∀ k : Fin (horDim G), horDeriv k (fun y ↦ V y k) x =
        horGrad (fun y ↦ ψ ‖piOne y‖ * |u y| ^ p) x k * W x k +
          (ψ ‖piOne x‖ * |u x| ^ p) * horDeriv k (fun y ↦ W y k) x := fun k ↦ by
      rw [horGrad_apply]
      exact horDeriv_mul k ((hdiff_ψ k).mul (hdiff_up k))
        (differentiableAt_piOne_div_norm_rpow p k hpi)
    rw [horDiv_def, Finset.sum_congr rfl fun k _ ↦ hleib k, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← horDiv_def W x, horDiv_piOne_div_norm_rpow p hpi,
      show (∑ k : Fin (horDim G), horGrad (fun y ↦ ψ ‖piOne y‖ * |u y| ^ p) x k * W x k) =
        inner ℝ (W x) (horGrad (fun y ↦ ψ ‖piOne y‖ * |u y| ^ p) x) by
        rw [inner_horGrad_right]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [horGrad_apply, mul_comm],
      hgrad_prod, inner_add_right, inner_smul_right, inner_smul_right,
      show inner ℝ (W x) (piOne x) = ‖piOne x‖ ^ (-p) * ‖piOne x‖ ^ 2 by
        dsimp [W]
        rw [inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]]
    have hpow_simp : ‖piOne x‖⁻¹ * (‖piOne x‖ ^ (-p) * ‖piOne x‖ ^ 2) = ‖piOne x‖ ^ (1 - p) := by
      rw [← Real.rpow_neg_one ‖piOne x‖, ← Real.rpow_natCast ‖piOne x‖ 2,
        ← Real.rpow_add hpn, ← Real.rpow_add hpn]
      congr 1; ring
    calc |u x| ^ p * deriv ψ ‖piOne x‖ * ‖piOne x‖⁻¹ * (‖piOne x‖ ^ (-p) * ‖piOne x‖ ^ 2) +
          p * ψ ‖piOne x‖ * |u x| ^ (p - 2) * u x * inner ℝ (W x) (horGrad u x) +
          ψ ‖piOne x‖ * |u x| ^ p * (((horDim G : ℝ) - p) * ‖piOne x‖ ^ (-p))
      _ = ((horDim G : ℝ) - p) * (ψ ‖piOne x‖ * (|u x| ^ p * ‖piOne x‖ ^ (-p))) +
          deriv ψ ‖piOne x‖ * (‖piOne x‖⁻¹ * (‖piOne x‖ ^ (-p) * ‖piOne x‖ ^ 2)) * |u x| ^ p +
          p * ψ ‖piOne x‖ * |u x| ^ (p - 2) * u x * inner ℝ (W x) (horGrad u x) := by ring
      _ = ((horDim G : ℝ) - p) * (ψ ‖piOne x‖ * (|u x| ^ p / ‖piOne x‖ ^ p)) +
          deriv ψ ‖piOne x‖ * ‖piOne x‖ ^ (1 - p) * |u x| ^ p +
          p * ψ ‖piOne x‖ * |u x| ^ (p - 2) * u x * inner ℝ (W x) (horGrad u x) := by
            rw [hpow_simp, Real.rpow_neg hpn.le, div_eq_mul_inv]

/-- Unified weighted horizontal divergence bound for radial first-stratum cutoffs `ψ ‖piOne ·‖`. -/
private lemma weighted_hardy_div_bound {D U : Set G} {p : ℝ} (hp : 1 < p) {u : G → ℝ}
    (hu : IsC1CompactSupport D u) {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_nn : ∀ r, 0 ≤ ψ r) (hψ_le : ∀ r, ψ r ≤ 1) (hU_open : IsOpen U)
    (hU_ker : {x : G | piOne x = 0} ⊆ U)
    (hU_zero : ∀ y ∈ U, (ψ ‖piOne y‖ = 0 ∧ deriv ψ ‖piOne y‖ = 0) ∨ u y = 0) :
    let w : G → ℝ := fun x ↦ ψ ‖piOne x‖ * (|u x| ^ p / ‖piOne x‖ ^ p)
    let jCut : G → ℝ := fun x ↦ deriv ψ ‖piOne x‖ * ‖piOne x‖ ^ (1 - p) * |u x| ^ p
    let dom : G → ℝ := fun x ↦ p * (w x ^ ((p - 1) / p) * ‖horGrad u x‖)
    Continuous w ∧ Integrable w (HomogeneousGroup.haarMeasure G) ∧
      Integrable jCut (HomogeneousGroup.haarMeasure G) ∧
      Integrable dom (HomogeneousGroup.haarMeasure G) ∧
      |((horDim G : ℝ) - p) * ∫ x, w x ∂HomogeneousGroup.haarMeasure G +
          ∫ x, jCut x ∂HomogeneousGroup.haarMeasure G| ≤
        ∫ x, dom x ∂HomogeneousGroup.haarMeasure G := by
  intro w jCut dom
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu_supp := (isC1CompactSupport_iff.mp hu).2.1
  let W : G → EuclideanSpace ℝ (Fin (horDim G)) := fun y ↦ ‖piOne y‖ ^ (-p) • piOne y
  let V : G → EuclideanSpace ℝ (Fin (horDim G)) := fun y ↦ (ψ ‖piOne y‖ * |u y| ^ p) • W y
  obtain ⟨hV_reg, hdiv_pt⟩ := weighted_hardy_div_pt hp hu hψ_cd hU_open hU_ker hU_zero
  have hdiv_zero : ∫ x, horDiv V x ∂μ = 0 := integral_horDiv_eq_zero hV_reg
  let fCross : G → ℝ := fun x ↦
    p * ψ ‖piOne x‖ * |u x| ^ (p - 2) * u x * inner ℝ (W x) (horGrad u x)
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hxU : x ∈ U
    · exact (continuousAt_const (y := (0 : ℝ))).congr (eventuallyEq_iff_exists_mem.mpr
        ⟨U, hU_open.mem_nhds hxU, fun y hy ↦ by
          rcases hU_zero y hy with ⟨h0, _⟩ | h0
          · simp [w, h0]
          · simp [w, h0, Real.zero_rpow hp0.ne']⟩).symm
    · have hpn : 0 < ‖piOne x‖ := norm_pos_iff.mpr fun h0 ↦ hxU (hU_ker h0)
      exact (hψ_cd.continuous.comp continuous_piOne.norm).continuousAt.mul
        ((((hu.continuous.abs).rpow_const fun _ ↦ Or.inr hp0.le).continuousAt).div
          (((continuous_piOne.norm).rpow_const fun _ ↦ Or.inr hp0.le).continuousAt)
          (Real.rpow_pos_of_pos hpn p).ne')
  have hw_int : Integrable w μ := integrable_of_cont_vanish_tsupport hw_cont hu_supp fun _ hx ↦
    by simp [w, image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hjCut_cont : Continuous jCut := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hxU : x ∈ U
    · exact (continuousAt_const (y := (0 : ℝ))).congr (eventuallyEq_iff_exists_mem.mpr
        ⟨U, hU_open.mem_nhds hxU, fun y hy ↦ by
          rcases hU_zero y hy with ⟨_, hd0⟩ | h0
          · simp [jCut, hd0]
          · simp [jCut, h0, Real.zero_rpow hp0.ne']⟩).symm
    · have hpn : 0 < ‖piOne x‖ := norm_pos_iff.mpr fun h0 ↦ hxU (hU_ker h0)
      exact (((hψ_cd.continuous_deriv one_le_coe_top).comp continuous_piOne.norm).continuousAt.mul
        (continuous_piOne.norm.continuousAt.rpow_const (Or.inl hpn.ne'))).mul
        (((hu.continuous.abs).rpow_const fun _ ↦ Or.inr hp0.le).continuousAt)
  have hjCut_int : Integrable jCut μ :=
    integrable_of_cont_vanish_tsupport hjCut_cont hu_supp fun _ hx ↦
      by simp [jCut, image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hdiv_int : Integrable (horDiv V) μ := by
    rw [show horDiv V = fun x ↦ ∑ k : Fin (horDim G), horDeriv k (fun y ↦ V y k) x from
      funext fun x ↦ horDiv_def V x]
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hk := hasCompactSupport_horDeriv (D := Set.univ) k
      (isC1CompactSupport_iff.mpr ⟨(hV_reg k).1, (hV_reg k).2, subset_univ _⟩)
    exact hk.1.integrable_of_hasCompactSupport hk.2.1
  have hfCross_int : Integrable fCross μ := by
    rw [show fCross = fun x ↦ horDiv V x - (((horDim G : ℝ) - p) * w x + jCut x) by
      ext x; linarith [hdiv_pt x]]
    exact hdiv_int.sub ((hw_int.const_mul _).add hjCut_int)
  have hsum_zero :
      ((horDim G : ℝ) - p) * ∫ x, w x ∂μ + ∫ x, jCut x ∂μ + ∫ x, fCross x ∂μ = 0 := by
    have h1 := integral_add ((hw_int.const_mul ((horDim G : ℝ) - p)).add hjCut_int) hfCross_int
    have h2 := integral_add (hw_int.const_mul ((horDim G : ℝ) - p)) hjCut_int
    have h3 := integral_const_mul ((horDim G : ℝ) - p) w (μ := μ)
    have h0 : ∫ x, (((horDim G : ℝ) - p) * w x + jCut x + fCross x) ∂μ = 0 := by
      rw [← funext hdiv_pt]; exact hdiv_zero
    dsimp only [Pi.add_apply] at h1 h2; linarith
  have hdom_cont : Continuous dom := continuous_const.mul
    (((hw_cont.rpow_const fun _ ↦ Or.inr (div_nonneg (sub_pos.mpr hp).le hp0.le))).mul
      hu.continuous_horGrad.norm)
  have hdom_int : Integrable dom μ := integrable_of_cont_vanish_tsupport hdom_cont hu_supp
    fun x hx ↦ by
      have hw0 : w x = 0 := by simp [w, image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
      simp [dom, hw0, Real.zero_rpow (div_pos (sub_pos.mpr hp) hp0).ne']
  have hcross_le : ∀ x : G, |fCross x| ≤ dom x := fun x ↦ by
    by_cases hxU : x ∈ U
    · rcases hU_zero x hxU with ⟨hψ0, _⟩ | hu0
      · have hw0 : w x = 0 := by simp [w, hψ0]
        simp [fCross, dom, hψ0, hw0, Real.zero_rpow (div_pos (sub_pos.mpr hp) hp0).ne']
      · have hw0 : w x = 0 := by simp [w, hu0, Real.zero_rpow hp0.ne']
        simp [fCross, dom, hu0, hw0, Real.zero_rpow (div_pos (sub_pos.mpr hp) hp0).ne']
    · by_cases hψ0 : ψ ‖piOne x‖ = 0
      · have hw0 : w x = 0 := by simp [w, hψ0]
        simp [fCross, dom, hψ0, hw0, Real.zero_rpow (div_pos (sub_pos.mpr hp) hp0).ne']
      · have hψ_pos : 0 < ψ ‖piOne x‖ := lt_of_le_of_ne (hψ_nn _) (Ne.symm hψ0)
        have hpn : 0 < ‖piOne x‖ := norm_pos_iff.mpr fun h0 ↦ hxU (hU_ker h0)
        have hψ_le_pow : ψ ‖piOne x‖ ≤ ψ ‖piOne x‖ ^ ((p - 1) / p) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hψ_pos (hψ_le _)
            ((div_le_one hp0).mpr (by linarith))
        have hcs : |inner ℝ (W x) (horGrad u x)| ≤ ‖piOne x‖ ^ (1 - p) * ‖horGrad u x‖ := by
          refine (abs_real_inner_le_norm (W x) (horGrad u x)).trans_eq ?_
          dsimp [W]
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpn.le _),
            ← Real.rpow_add_one hpn.ne' (-p)]; ring_nf
        have hw_pow : w x ^ ((p - 1) / p) =
            ψ ‖piOne x‖ ^ ((p - 1) / p) * (|u x| ^ (p - 1) * ‖piOne x‖ ^ (1 - p)) := by
          dsimp [w]
          rw [Real.mul_rpow hψ_pos.le
              (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hpn.le p)),
            Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hpn.le p) _,
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hpn.le,
            mul_div_cancel₀ _ hp0.ne', div_eq_mul_inv (|u x| ^ (p - 1)), ← Real.rpow_neg hpn.le]
          congr 3; ring
        dsimp [fCross, dom]
        rw [show p * ψ ‖piOne x‖ * |u x| ^ (p - 2) * u x * inner ℝ (W x) (horGrad u x) =
            p * ψ ‖piOne x‖ * (|u x| ^ (p - 2) * u x) * inner ℝ (W x) (horGrad u x) by ring,
          abs_mul, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos hψ_pos,
          abs_rpow_sub_two_mul_self hp, hw_pow]
        refine (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hψ_le_pow hp0.le) (Real.rpow_nonneg (abs_nonneg _) _))
          hcs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨hw_cont, hw_int, hjCut_int, hdom_int, ?_⟩
  calc |((horDim G : ℝ) - p) * ∫ x, w x ∂μ + ∫ x, jCut x ∂μ|
    _ = |∫ x, fCross x ∂μ| := by
        rw [show ((horDim G : ℝ) - p) * ∫ x, w x ∂μ + ∫ x, jCut x ∂μ = -(∫ x, fCross x ∂μ) by
          linarith, abs_neg]
    _ ≤ ∫ x, |fCross x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, dom x ∂μ := integral_mono hfCross_int.abs hdom_int hcross_le

/-- For `0 < p` and `u ∈ C_c^1(D \ {piOne = 0})`, the Hardy weight `|u x| ^ p / ‖piOne x‖ ^ p`
is Haar-integrable on `D`. -/
theorem integrableOn_hardy_punctured {D : Set G} {p : ℝ} (hp : 0 < p) {u : G → ℝ}
    (hu : IsC1CompactSupport (D \ {x : G | piOne x = 0}) u) :
    IntegrableOn (fun x ↦ |u x| ^ p / ‖piOne x‖ ^ p) D (HomogeneousGroup.haarMeasure G) := by
  have hu_raw := isC1CompactSupport_iff.mp hu
  have hcont : Continuous (fun x ↦ |u x| ^ p / ‖piOne x‖ ^ p) :=
    continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases hpi : piOne x = 0
      · exact (continuousAt_const (y := (0 : ℝ))).congr (eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport u)ᶜ, (isClosed_tsupport u).isOpen_compl.mem_nhds
            (fun hm ↦ (hu_raw.2.2 hm).2 hpi), fun y hy ↦ by
              simp [image_eq_zero_of_notMem_tsupport hy, Real.zero_rpow hp.ne']⟩).symm
      · exact (((hu.continuous.abs).rpow_const fun _ ↦ Or.inr hp.le).continuousAt).div
          (((continuous_piOne.norm).rpow_const fun _ ↦ Or.inr hp.le).continuousAt)
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr hpi) p).ne'
  exact (integrable_of_cont_vanish_tsupport hcont hu_raw.2.1 fun _ hx ↦
    by simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp.ne']).integrableOn

/-- **Ruzhansky–Suragan punctured horizontal $L^p$ Hardy inequality**: for `1 < p`,
`p ≠ horDim G`, and `u ∈ C_c^1(D \ {piOne = 0})`,
`(|horDim G - p| ^ p / p ^ p) * ∫_D |u| ^ p / ‖piOne‖ ^ p ≤ ∫_D ‖horGrad u‖ ^ p`. -/
theorem horizontal_hardy_punctured {D : Set G} {p : ℝ} (hp : 1 < p)
    (hne_p : p ≠ (horDim G : ℝ)) {u : G → ℝ}
    (hu : IsC1CompactSupport (D \ {x : G | piOne x = 0}) u) :
    (|(horDim G : ℝ) - p| ^ p / p ^ p) *
        ∫ x in D, |u x| ^ p / ‖piOne x‖ ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hp0 : 0 < p := zero_lt_one.trans hp
  have huD : IsC1CompactSupport D u := hu.mono sdiff_subset
  have hker : {x : G | piOne x = 0} ⊆ (tsupport u)ᶜ :=
    fun _ hx hm ↦ ((isC1CompactSupport_iff.mp hu).2.2 hm).2 hx
  obtain ⟨_, hw_int, _, hdom_int, hbd⟩ := weighted_hardy_div_bound hp huD
    (ψ := fun _ : ℝ ↦ (1 : ℝ)) contDiff_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (isClosed_tsupport u).isOpen_compl hker
    (fun _ hy ↦ Or.inr (image_eq_zero_of_notMem_tsupport hy))
  simp only [one_mul, deriv_const', zero_mul, integral_zero, add_zero] at hw_int hdom_int hbd
  have hw_nn : 0 ≤ ∫ x, |u x| ^ p / ‖piOne x‖ ^ p ∂μ := integral_nonneg fun _ ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p)
  rw [abs_mul, abs_of_nonneg hw_nn] at hbd
  have hglob := hardy_pow_le_of_linear_bound hp (abs_pos.mpr (sub_ne_zero.mpr hne_p.symm))
    (fun _ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))
    (fun _ ↦ norm_nonneg _) hw_int (huD.integrable_norm_horGrad_rpow hp0) hdom_int hbd
  rwa [setIntegral_eq_of_vanish_tsupport huD (fun _ hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']),
    setIntegral_eq_of_vanish_tsupport huD (fun _ hx ↦ by
      simp [horGrad_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne'])]

/-- Smooth specialization of `PaperLib.CarnotGroup.horizontal_hardy_punctured` for
`u ∈ C_c^∞(D \ {piOne = 0})`. -/
theorem horizontal_hardy_smooth_punctured {D : Set G} {p : ℝ} (hp : 1 < p)
    (hne_p : p ≠ (horDim G : ℝ)) {u : G → ℝ}
    (hu : IsSmoothCompactSupport (D \ {x : G | piOne x = 0}) u) :
    (|(horDim G : ℝ) - p| ^ p / p ^ p) *
        ∫ x in D, |u x| ^ p / ‖piOne x‖ ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G :=
  horizontal_hardy_punctured hp hne_p hu.isC1CompactSupport

private lemma nat_cast_le_two_pow : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast [pow_succ]; linarith [nat_cast_le_two_pow m]

private lemma subcritical_cutoff_hardy_step {D : Set G} {p : ℝ} (hp : 1 < p)
    (hpN : p < (horDim G : ℝ)) {u : G → ℝ} (hu : IsC1CompactSupport D u) (m : ℕ) :
    let χm : ℝ → ℝ := fun r ↦ Real.smoothTransition ((2 : ℝ) ^ m * r - 1)
    let wm : G → ℝ := fun x ↦ χm ‖piOne x‖ * (|u x| ^ p / ‖piOne x‖ ^ p)
    Continuous wm ∧ Integrable wm (HomogeneousGroup.haarMeasure G) ∧
      ((horDim G : ℝ) - p) ^ p / p ^ p * ∫ x, wm x ∂HomogeneousGroup.haarMeasure G ≤
        ∫ x, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  intro χm wm
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m
  have hχm_cd : ContDiff ℝ (⊤ : ℕ∞) χm :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχm_mono : Monotone χm := fun _ _ hab ↦
    Real.smoothTransition.monotone (sub_le_sub_right (mul_le_mul_of_nonneg_left hab h2m_pos.le) 1)
  have hχm_zero : ∀ r : ℝ, (2 : ℝ) ^ m * r ≤ 1 → χm r = 0 := fun _ hr ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  let U0 : Set G := {y : G | (2 : ℝ) ^ m * ‖piOne y‖ < 1}
  have hU0_open : IsOpen U0 :=
    isOpen_lt (continuous_const.mul continuous_piOne.norm) continuous_const
  have hU0_ker : {x : G | piOne x = 0} ⊆ U0 := fun x (hx : piOne x = 0) ↦ by
    change (2 : ℝ) ^ m * ‖piOne x‖ < 1; rw [hx, norm_zero, mul_zero]; exact zero_lt_one
  have hU0_zero : ∀ y ∈ U0, (χm ‖piOne y‖ = 0 ∧ deriv χm ‖piOne y‖ = 0) ∨ u y = 0 :=
    fun y (hy : (2 : ℝ) ^ m * ‖piOne y‖ < 1) ↦ Or.inl ⟨hχm_zero _ hy.le, by
      have hev : χm =ᶠ[𝓝 ‖piOne y‖] fun _ : ℝ ↦ (0 : ℝ) :=
        eventuallyEq_iff_exists_mem.mpr ⟨{r : ℝ | (2 : ℝ) ^ m * r < 1},
          (isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds hy,
          fun r hr ↦ hχm_zero r (le_of_lt hr)⟩
      rw [hev.deriv_eq, deriv_const]⟩
  obtain ⟨hwm_cont, hwm_int, _, hdom_int, hbd⟩ := weighted_hardy_div_bound hp hu hχm_cd
    (fun _ ↦ Real.smoothTransition.nonneg _) (fun _ ↦ Real.smoothTransition.le_one _)
    hU0_open hU0_ker hU0_zero
  have hjCut_nn : 0 ≤ ∫ x, deriv χm ‖piOne x‖ * ‖piOne x‖ ^ (1 - p) * |u x| ^ p
      ∂HomogeneousGroup.haarMeasure G :=
    integral_nonneg fun _ ↦ mul_nonneg
      (mul_nonneg hχm_mono.deriv_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨hwm_cont, hwm_int, hardy_pow_le_of_linear_bound hp (sub_pos.mpr hpN)
    (fun _ ↦ mul_nonneg (Real.smoothTransition.nonneg _)
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p)))
    (fun _ ↦ norm_nonneg _) hwm_int (hu.integrable_norm_horGrad_rpow hp0) hdom_int
    ((le_add_of_nonneg_right hjCut_nn).trans ((le_abs_self _).trans hbd))⟩

private lemma subcritical_lintegral_hardy_bound {D : Set G} {p : ℝ} (hp : 1 < p)
    (hpN : p < (horDim G : ℝ)) {u : G → ℝ} (hu : IsC1CompactSupport D u) :
    ∫⁻ x in D, ENNReal.ofReal (|u x| ^ p / ‖piOne x‖ ^ p) ∂HomogeneousGroup.haarMeasure G ≤
      ENNReal.ofReal ((p ^ p / ((horDim G : ℝ) - p) ^ p) *
        ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G) := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc_pos : 0 < (horDim G : ℝ) - p := sub_pos.mpr hpN
  let χ : ℕ → ℝ → ℝ := fun m r ↦ Real.smoothTransition ((2 : ℝ) ^ m * r - 1)
  let wSeq : ℕ → G → ℝ := fun m x ↦ χ m ‖piOne x‖ * (|u x| ^ p / ‖piOne x‖ ^ p)
  let F : ℕ → G → ℝ≥0∞ := fun m x ↦ ENNReal.ofReal (wSeq m x)
  have hstep := fun m : ℕ ↦ subcritical_cutoff_hardy_step hp hpN hu m
  have hF_meas : ∀ m : ℕ, Measurable (F m) := fun m ↦
    ENNReal.measurable_ofReal.comp (hstep m).1.measurable
  have hF_mono : Monotone F := fun m₁ m₂ hm x ↦ ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone
      (sub_le_sub_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm)
        (norm_nonneg _)) 1))
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))
  have hset_g := setIntegral_eq_of_vanish_tsupport hu (f := fun x ↦ ‖horGrad u x‖ ^ p)
    fun _ hx ↦ by simp [horGrad_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  let B : ℝ := (p ^ p / ((horDim G : ℝ) - p) ^ p) * ∫ x in D, ‖horGrad u x‖ ^ p ∂μ
  have hFm_le : ∀ m : ℕ, ∫⁻ x in D, F m x ∂μ ≤ ENNReal.ofReal B := fun m ↦ by
    have hset_wm := setIntegral_eq_of_vanish_tsupport hu (f := wSeq m) fun _ hx ↦ by
      simp [wSeq, image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
    have hwm_nn : 0 ≤ᵐ[μ.restrict D] wSeq m := Eventually.of_forall fun _ ↦
      mul_nonneg (Real.smoothTransition.nonneg _)
        (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))
    rw [← ofReal_integral_eq_lintegral_ofReal (hstep m).2.1.integrableOn hwm_nn]
    apply ENNReal.ofReal_le_ofReal
    have hcp_pos : 0 < ((horDim G : ℝ) - p) ^ p := Real.rpow_pos_of_pos hc_pos p
    have hpp_pos : 0 < p ^ p := Real.rpow_pos_of_pos hp0 p
    dsimp [B]; rw [hset_wm, hset_g]
    calc ∫ x, wSeq m x ∂μ
      _ = (p ^ p / ((horDim G : ℝ) - p) ^ p) *
            ((((horDim G : ℝ) - p) ^ p / p ^ p) * ∫ x, wSeq m x ∂μ) := by
          rw [← mul_assoc, div_mul_div_cancel₀ hcp_pos.ne', div_self hpp_pos.ne', one_mul]
      _ ≤ (p ^ p / ((horDim G : ℝ) - p) ^ p) * ∫ x, ‖horGrad u x‖ ^ p ∂μ :=
          mul_le_mul_of_nonneg_left (hstep m).2.2 (div_nonneg hpp_pos.le hcp_pos.le)
  have hsup_pt : ∀ x : G, piOne x ≠ 0 →
      (⨆ m : ℕ, F m x) = ENNReal.ofReal (|u x| ^ p / ‖piOne x‖ ^ p) := fun x hpi ↦ by
    refine le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal <| mul_le_of_le_one_left
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))
      (Real.smoothTransition.le_one _)) ?_
    have hr : 0 < ‖piOne x‖ := norm_pos_iff.mpr hpi
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge (2 / ‖piOne x‖)
    have hχ1 : χ m₀ ‖piOne x‖ = 1 := Real.smoothTransition.one_of_one_le <| by
      linarith [(div_le_iff₀ hr).mp hm₀,
        mul_le_mul_of_nonneg_right (nat_cast_le_two_pow m₀) hr.le]
    exact (show F m₀ x = ENNReal.ofReal (|u x| ^ p / ‖piOne x‖ ^ p) by
      dsimp [F, wSeq]; rw [hχ1, one_mul]) ▸ le_iSup (fun m ↦ F m x) m₀
  have hae : ∀ᵐ x ∂μ.restrict D,
      ENNReal.ofReal (|u x| ^ p / ‖piOne x‖ ^ p) = ⨆ m : ℕ, F m x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le D _).trans_eq (haarMeasure_piOne_eq_zero (G := G))))
    by_contra hpi; exact hx (hsup_pt x hpi).symm
  rw [lintegral_congr_ae hae, lintegral_iSup hF_meas hF_mono]
  exact iSup_le hFm_le

/-- **Subcritical Hardy integrability across `{piOne = 0}`**: for `1 < p < horDim G` and
`IsC1CompactSupport D u` (without requiring `u` to vanish near `{piOne = 0}`),
`x ↦ |u x| ^ p / ‖piOne x‖ ^ p` is Haar-integrable on `D`. -/
theorem integrableOn_hardy_subcritical {D : Set G} {p : ℝ} (hp : 1 < p)
    (hpN : p < (horDim G : ℝ)) {u : G → ℝ} (hu : IsC1CompactSupport D u) :
    IntegrableOn (fun x ↦ |u x| ^ p / ‖piOne x‖ ^ p) D (HomogeneousGroup.haarMeasure G) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨((((hu.continuous.abs).rpow_const fun _ ↦ Or.inr hp0.le).measurable).div
    (((continuous_piOne.norm).rpow_const fun _ ↦ Or.inr hp0.le).measurable)).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))]
  exact (subcritical_lintegral_hardy_bound hp hpN hu).trans_lt ENNReal.ofReal_lt_top

/-- **Subcritical unpunctured horizontal $L^p$ Hardy inequality**: for `1 < p < horDim G` and
every `u ∈ C_c^1(D)` (with no vanishing condition near `{piOne = 0}`),
`(|horDim G - p| ^ p / p ^ p) * ∫_D |u| ^ p / ‖piOne‖ ^ p ≤ ∫_D ‖horGrad u‖ ^ p`. -/
theorem horizontal_hardy_subcritical {D : Set G} {p : ℝ} (hp : 1 < p)
    (hpN : p < (horDim G : ℝ)) {u : G → ℝ} (hu : IsC1CompactSupport D u) :
    (|(horDim G : ℝ) - p| ^ p / p ^ p) *
        ∫ x in D, |u x| ^ p / ‖piOne x‖ ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc_pos : 0 < (horDim G : ℝ) - p := sub_pos.mpr hpN
  have hcp_pos : 0 < ((horDim G : ℝ) - p) ^ p := Real.rpow_pos_of_pos hc_pos p
  have hpp_pos : 0 < p ^ p := Real.rpow_pos_of_pos hp0 p
  have hl := subcritical_lintegral_hardy_bound hp hpN hu
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_hardy_subcritical hp hpN hu)
    (Eventually.of_forall fun _ ↦
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))] at hl
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hpp_pos.le hcp_pos.le)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))).mp hl
  rw [abs_of_pos hc_pos]
  refine (mul_le_mul_of_nonneg_left hreal (div_nonneg hcp_pos.le hpp_pos.le)).trans_eq ?_
  rw [← mul_assoc, div_mul_div_cancel₀ hpp_pos.ne', div_self hcp_pos.ne', one_mul]

end HorizontalHardy

/-! ### 3. Directional Horizontal Poincaré Inequality on Bounded Open Domains -/

section DirectionalPoincare

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private lemma rpow_setIntegral_Icc_le {R p : ℝ} (hR : 0 < R) (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ s, 0 ≤ f s) :
    (∫ s in Icc 0 R, f s) ^ p ≤ R ^ (p - 1) * ∫ s in Icc 0 R, f s ^ p := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp [Real.rpow_one]
  · have hp0 : 0 < p := zero_lt_one.trans hp1
    let A : ℝ := ∫ s in Icc 0 R, f s
    have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun s _ ↦ hf_nn s
    let α : ℝ := A / R
    have hα_nn : 0 ≤ α := div_nonneg hA_nn hR.le
    have hpt : ∀ s : ℝ, α ^ (p - 1) * f s ≤ (p - 1) / p * α ^ p + 1 / p * f s ^ p := fun s ↦ by
      have ham := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (sub_pos.mpr hp1).le hp0.le)
        (one_div_nonneg.mpr hp0.le) (Real.rpow_nonneg hα_nn p) (Real.rpow_nonneg (hf_nn s) p)
        (by field_simp; ring)
      rwa [← Real.rpow_mul hα_nn, mul_div_cancel₀ _ hp0.ne', ← Real.rpow_mul (hf_nn s),
        mul_one_div_cancel hp0.ne', Real.rpow_one] at ham
    have hf_int : IntegrableOn f (Icc 0 R) volume :=
      hf_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hfp_int : IntegrableOn (fun s ↦ f s ^ p) (Icc 0 R) volume :=
      ((hf_cont.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).integrableOn_compact isCompact_Icc
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (p - 1) / p * α ^ p) (Icc 0 R) volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    have hint_le : α ^ (p - 1) * A ≤
        R * ((p - 1) / p * α ^ p) + 1 / p * ∫ s in Icc 0 R, f s ^ p := by
      rw [show α ^ (p - 1) * A = ∫ s in Icc 0 R, α ^ (p - 1) * f s from
        (integral_const_mul _ _).symm]
      refine (setIntegral_mono (hf_int.const_mul _) (hconst_int.add (hfp_int.const_mul _))
        hpt).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add hconst_int (hfp_int.const_mul _), setIntegral_const,
        Real.volume_real_Icc_of_le hR.le, sub_zero, smul_eq_mul, integral_const_mul]
    have hαA : α ^ (p - 1) * A = R * α ^ p := by
      by_cases hA0 : A = 0
      · simp [α, hA0, Real.zero_rpow hp0.ne']
      · have hα_pos : 0 < α := div_pos (lt_of_le_of_ne hA_nn (Ne.symm hA0)) hR
        calc α ^ (p - 1) * A
          _ = R * (α ^ (p - 1) * α) := by dsimp [α]; field_simp
          _ = R * α ^ p := by rw [← Real.rpow_add_one hα_pos.ne' (p - 1)]; ring_nf
    have hdiff : R * α ^ p - R * ((p - 1) / p * α ^ p) = 1 / p * (R * α ^ p) := by
      field_simp; ring
    have h1p : R * α ^ p ≤ ∫ s in Icc 0 R, f s ^ p :=
      le_of_mul_le_mul_left (by linarith) (one_div_pos.mpr hp0)
    have hRα : R * α ^ p = A ^ p / R ^ (p - 1) := by
      dsimp [α]
      rw [Real.div_rpow hA_nn hR.le p, mul_div_assoc',
        show R ^ p = R ^ (p - 1) * R by rw [← Real.rpow_add_one hR.ne' (p - 1)]; ring_nf,
        mul_comm (R ^ (p - 1)) R, mul_div_mul_left _ _ hR.ne']
    rw [hRα] at h1p
    exact (div_le_iff₀' (Real.rpow_pos_of_pos hR (p - 1))).mp h1p

private lemma piOne_horFlow_same (k : Fin (horDim G)) (τ : ℝ) (x : G) :
    piOne (horFlow k τ x) k = piOne x k + τ := by rw [piOne_horFlow]; simp

private lemma halfSpace_lintegral_poincare (k : Fin (horDim G)) {D S : Set G} (hS : MeasurableSet S)
    {R p σ : ℝ} (hR : 0 < R) (hp : 1 ≤ p) (hσ : |σ| = 1) {u : G → ℝ}
    (hu : IsC1CompactSupport D u)
    (hS_inv : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → horFlow k (σ * s) x ∈ S)
    (hvanish : ∀ x ∈ S, ∃ t : ℝ, (t ≤ 0 → u x = 0) ∧
      (0 < t → t ≤ R ∧ u (horFlow k (σ * t) x) = 0)) :
    ∫⁻ x in S, ENNReal.ofReal (|u x| ^ p) ∂HomogeneousGroup.haarMeasure G ≤
      ENNReal.ofReal (R ^ p) *
        ∫⁻ y in S, ENNReal.ofReal (|horDeriv k u y| ^ p) ∂HomogeneousGroup.haarMeasure G := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hu_raw := isC1CompactSupport_iff.mp hu
  let g : G → ℝ := fun y ↦ |horDeriv k u y| ^ p
  have hdu_cont : Continuous (horDeriv k u) := (hasCompactSupport_horDeriv k hu).1
  have hg_cont : Continuous g := (hdu_cont.abs).rpow_const fun _ ↦ Or.inr hp0.le
  have hpt_enn : ∀ x ∈ S, ENNReal.ofReal (|u x| ^ p) ≤
      ENNReal.ofReal (R ^ (p - 1)) *
        ∫⁻ s in Icc 0 R, ENNReal.ofReal (g (horFlow k (σ * s) x)) ∂volume := fun x hxS ↦ by
    obtain ⟨t, ht_nonpos, ht_pos⟩ := hvanish x hxS
    have hray_cont : Continuous (fun s : ℝ ↦ horDeriv k u (horFlow k (σ * s) x)) :=
      hdu_cont.comp ((continuous_uncurry_horFlow k).comp
        ((continuous_const.mul continuous_id).prodMk continuous_const))
    have hpt : |u x| ^ p ≤ R ^ (p - 1) * ∫ s in Icc 0 R, g (horFlow k (σ * s) x) := by
      by_cases ht : t ≤ 0
      · rw [ht_nonpos ht, abs_zero, Real.zero_rpow hp0.ne']
        exact mul_nonneg (Real.rpow_nonneg hR.le _)
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      · push Not at ht
        obtain ⟨htR, hut0⟩ := ht_pos ht
        have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun τ ↦ u (horFlow k (σ * τ) x))
            (σ * horDeriv k u (horFlow k (σ * s) x)) s := fun s _ ↦ by
          simpa [Function.comp_def, mul_comm, mul_one] using
            (hasDerivAt_horFlow k (x := x) (τ := σ * s)
              (hu_raw.1.differentiable one_ne_zero _)).comp s ((hasDerivAt_id s).const_mul σ)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_const.mul hray_cont).intervalIntegrable 0 t)
        rw [hut0, mul_zero, horFlow_zero, zero_sub] at hftc
        have habs_u : |u x| ≤ ∫ s in Icc 0 R, |horDeriv k u (horFlow k (σ * s) x)| := by
          rw [show |u x| = ‖∫ s in Ioc 0 t, σ * horDeriv k u (horFlow k (σ * s) x)‖ by
            rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le ht.le, hftc, abs_neg]]
          refine (norm_integral_le_integral_norm _).trans ?_
          rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, hσ, one_mul]]
          exact setIntegral_mono_set (hray_cont.abs.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun s hs ↦ ⟨hs.1.le, hs.2.trans htR⟩)
        exact (Real.rpow_le_rpow (abs_nonneg _) habs_u hp0.le).trans
          (rpow_setIntegral_Icc_le hR hp hray_cont.abs fun _ ↦ abs_nonneg _)
    have hgs_int : IntegrableOn (fun s : ℝ ↦ g (horFlow k (σ * s) x)) (Icc 0 R) volume :=
      ((hray_cont.abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).integrableOn_compact
        isCompact_Icc
    exact (ENNReal.ofReal_le_ofReal hpt).trans_eq <| by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        ofReal_integral_eq_lintegral_ofReal hgs_int
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  have hjoint_meas : Measurable (fun q : G × ℝ ↦ ENNReal.ofReal (g (horFlow k (σ * q.2) q.1))) :=
    ENNReal.measurable_ofReal.comp (hg_cont.comp ((continuous_uncurry_horFlow k).comp
      ((continuous_const.mul continuous_snd).prodMk continuous_fst))).measurable
  have hslice_le : ∀ s ∈ Icc (0 : ℝ) R,
      ∫⁻ x in S, ENNReal.ofReal (g (horFlow k (σ * s) x)) ∂μ ≤
        ∫⁻ y in S, ENNReal.ofReal (g y) ∂μ := fun s hs ↦ by
    let Φ : G → G := horFlow k (σ * s)
    let H : G → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
    have hmp : MeasurePreserving Φ μ μ := measurePreserving_horFlow k (σ * s)
    have hH_meas : Measurable H := ENNReal.measurable_ofReal.comp hg_cont.measurable
    calc ∫⁻ x in S, H (Φ x) ∂μ
      _ ≤ ∫⁻ x in Φ ⁻¹' S, H (Φ x) ∂μ := lintegral_mono_set fun x hxS ↦ hS_inv x hxS s hs.1
      _ = ∫⁻ x, (S.indicator H) (Φ x) ∂μ := by
          rw [← lintegral_indicator (hS.preimage hmp.measurable)]; rfl
      _ = ∫⁻ y in S, H y ∂μ :=
          (hmp.lintegral_comp (hH_meas.indicator hS)).trans (lintegral_indicator hS H)
  have hRp : ENNReal.ofReal (R ^ (p - 1)) * ENNReal.ofReal R = ENNReal.ofReal (R ^ p) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add_one hR.ne' (p - 1)]
    ring_nf
  calc ∫⁻ x in S, ENNReal.ofReal (|u x| ^ p) ∂μ
    _ ≤ ENNReal.ofReal (R ^ (p - 1)) *
          ∫⁻ s in Icc 0 R, (∫⁻ x in S, ENNReal.ofReal (g (horFlow k (σ * s) x)) ∂μ) ∂volume := by
        refine (setLIntegral_mono' hS hpt_enn).trans_eq ?_
        rw [lintegral_const_mul _ hjoint_meas.lintegral_prod_right',
          lintegral_lintegral_swap hjoint_meas.aemeasurable]
    _ ≤ ENNReal.ofReal (R ^ (p - 1)) *
          ∫⁻ _s in Icc (0 : ℝ) R, (∫⁻ y in S, ENNReal.ofReal (g y) ∂μ) ∂volume :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Icc hslice_le) bot_le
    _ = ENNReal.ofReal (R ^ p) * ∫⁻ y in S, ENNReal.ofReal (g y) ∂μ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero,
          mul_comm (∫⁻ y in S, ENNReal.ofReal (g y) ∂μ) (ENNReal.ofReal R), ← mul_assoc, hRp]

/-- **Directional horizontal $L^p$ Poincaré inequality**: on any nonempty bounded open subset
`D ⊆ G`, for every horizontal direction `k : Fin (horDim G)`, exponent `1 ≤ p`, and
`u ∈ C_c^1(D)`,
`(1 / horRadius D ^ p) * ∫_D |u| ^ p ≤ ∫_D |horDeriv k u| ^ p ≤ ∫_D ‖horGrad u‖ ^ p`. -/
theorem directional_poincare_c1CompactSupport (k : Fin (horDim G)) {D : Set G}
    (hopen : IsOpen D) (hne : D.Nonempty) (hbdd : IsBounded D) {p : ℝ} (hp : 1 ≤ p)
    {u : G → ℝ} (hu : IsC1CompactSupport D u) :
    (1 / horRadius D ^ p) * ∫ x in D, |u x| ^ p ∂HomogeneousGroup.haarMeasure G ≤
        ∫ x in D, |horDeriv k u x| ^ p ∂HomogeneousGroup.haarMeasure G ∧
      ∫ x in D, |horDeriv k u x| ^ p ∂HomogeneousGroup.haarMeasure G ≤
        ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  let R : ℝ := horRadius D
  have hR : 0 < R := horRadius_pos hopen hne hbdd
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨?_, setIntegral_mono (hu.integrableOn_abs_horDeriv_rpow k hp0)
    (hu.integrableOn_norm_horGrad_rpow hp0) fun x ↦
      Real.rpow_le_rpow (abs_nonneg _) (abs_horDeriv_le_norm_horGrad k u x) hp0.le⟩
  let Spos : Set G := {x : G | 0 ≤ piOne x k}
  have hSpos_meas : MeasurableSet Spos :=
    (isClosed_le continuous_const
      ((PiLp.continuous_apply 2 _ k).comp continuous_piOne)).measurableSet
  have hu_out : ∀ z : G, R ≤ |piOne z k| → u z = 0 := fun z hz ↦
    hu.eq_zero_of_notMem fun hzD ↦
      (not_lt_of_ge hz) (abs_piOne_apply_lt_horRadius k hopen hbdd hzD)
  have hpos := halfSpace_lintegral_poincare k hSpos_meas hR hp (σ := 1) abs_one hu
    (fun x (hx : 0 ≤ piOne x k) s hs ↦ by
      change 0 ≤ piOne (horFlow k (1 * s) x) k; rw [one_mul, piOne_horFlow_same]; linarith)
    (fun x (hx : 0 ≤ piOne x k) ↦ ⟨R - piOne x k,
      fun ht ↦ hu_out x (le_trans (by linarith) (le_abs_self _)),
      fun _ ↦ ⟨by linarith, hu_out _ <| by
        rw [one_mul, piOne_horFlow_same, add_sub_cancel, abs_of_pos hR]⟩⟩)
  have hneg := halfSpace_lintegral_poincare k hSpos_meas.compl hR hp (σ := -1)
    (by rw [abs_neg, abs_one]) hu
    (fun x (hx : ¬ 0 ≤ piOne x k) s hs ↦ by
      change ¬ 0 ≤ piOne (horFlow k (-1 * s) x) k; rw [neg_one_mul, piOne_horFlow_same]; linarith)
    (fun x (hx : ¬ 0 ≤ piOne x k) ↦ ⟨R + piOne x k,
      fun ht ↦ hu_out x (le_trans (by linarith) (neg_le_abs _)),
      fun _ ↦ ⟨by linarith, hu_out _ <| by
        rw [neg_one_mul, piOne_horFlow_same, show piOne x k + -(R + piOne x k) = -R by ring,
          abs_neg, abs_of_pos hR]⟩⟩)
  have htot : ∫⁻ x, ENNReal.ofReal (|u x| ^ p) ∂μ ≤
      ENNReal.ofReal (R ^ p) * ∫⁻ y, ENNReal.ofReal (|horDeriv k u y| ^ p) ∂μ := by
    rw [← lintegral_add_compl (fun x ↦ ENNReal.ofReal (|u x| ^ p)) hSpos_meas,
      ← lintegral_add_compl (fun y ↦ ENNReal.ofReal (|horDeriv k u y| ^ p)) hSpos_meas, mul_add]
    exact add_le_add hpos hneg
  rw [← ofReal_integral_eq_lintegral_ofReal (hu.integrable_abs_rpow hp0)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← ofReal_integral_eq_lintegral_ofReal (hu.integrable_abs_horDeriv_rpow k hp0)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le p)] at htot
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hR.le p)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))).mp htot
  rw [setIntegral_eq_of_vanish_tsupport hu (fun _ hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']),
    setIntegral_eq_of_vanish_tsupport hu (fun _ hx ↦ by
      simp [horDeriv_eq_zero_of_notMem_tsupport k hx, Real.zero_rpow hp0.ne']), one_div]
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hR p)).mpr hreal

/-- Horizontal $L^p$ Poincaré inequality with constant `1 / horRadius D ^ p` valid across all
`1 ≤ p` (including `p = 1` and `p = horDim G`) on nonempty bounded open domains. -/
theorem poincare_inv_horRadius_c1CompactSupport {D : Set G} (hopen : IsOpen D)
    (hne : D.Nonempty) (hbdd : IsBounded D) {p : ℝ} (hp : 1 ≤ p) {u : G → ℝ}
    (hu : IsC1CompactSupport D u) :
    (1 / horRadius D ^ p) * ∫ x in D, |u x| ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  have hd := directional_poincare_c1CompactSupport ⟨0, horDim_pos (G := G)⟩ hopen hne hbdd hp hu
  exact hd.1.trans hd.2

end DirectionalPoincare

/-! ### 4. Ruzhansky–Suragan Horizontal Poincaré Inequality and Whole-Group Sharpness -/

section HorizontalPoincareAndSharpness

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- **Punctured Ruzhansky–Suragan horizontal $L^p$ Poincaré inequality**: for a bounded domain
`D ⊆ G` with `0 < horRadius D`, `1 < p`, `p ≠ horDim G`, and `u ∈ C_c^∞(D \ {piOne = 0})`,
`horPoincareConst (horDim G) p (horRadius D) * ∫_D |u| ^ p ≤ ∫_D ‖horGrad u‖ ^ p`. -/
theorem horizontal_poincare_punctured {D : Set G} (hbdd : IsBounded D)
    (hR : 0 < horRadius D) {p : ℝ} (hp : 1 < p) (hne_p : p ≠ (horDim G : ℝ)) {u : G → ℝ}
    (hu : IsSmoothCompactSupport (D \ {x : G | piOne x = 0}) u) :
    horPoincareConst (horDim G) p (horRadius D) *
        ∫ x in D, |u x| ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have huC1 := hu.isC1CompactSupport
  have hpt : ∀ x : G, (1 / horRadius D ^ p) * |u x| ^ p ≤ |u x| ^ p / ‖piOne x‖ ^ p := fun x ↦ by
    by_cases hmem : x ∈ tsupport u
    · have hx0 := (isC1CompactSupport_iff.mp huC1).2.2 hmem
      have hpn : 0 < ‖piOne x‖ := norm_pos_iff.mpr hx0.2
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_pos_of_pos hpn p)
        (Real.rpow_le_rpow hpn.le (norm_piOne_le_horRadius hbdd hx0.1) hp0.le)
    · simp [image_eq_zero_of_notMem_tsupport hmem, Real.zero_rpow hp0.ne']
  have hint_le : (1 / horRadius D ^ p) * ∫ x in D, |u x| ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, |u x| ^ p / ‖piOne x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
    rw [← integral_const_mul]
    exact setIntegral_mono (((huC1.mono sdiff_subset).integrableOn_abs_rpow hp0).const_mul _)
      (integrableOn_hardy_punctured hp0 huC1) hpt
  rw [horPoincareConst_eq_div_mul_inv_rpow (horDim G) hp0.le hR.le, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hint_le
    (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hp0.le p))).trans
    (horizontal_hardy_smooth_punctured hp hne_p hu)

/-- **Unpunctured Ruzhansky–Suragan horizontal $L^p$ Poincaré inequality**: on any nonempty
bounded open set `D ⊆ G`, for `1 < p`, `p ≠ horDim G`, and every `u ∈ C_c^1(D)` (with no
vanishing requirement near `{piOne = 0}`),
`horPoincareConst (horDim G) p (horRadius D) * ∫_D |u| ^ p ≤ ∫_D ‖horGrad u‖ ^ p`. -/
theorem horizontal_poincare_c1CompactSupport {D : Set G} (hopen : IsOpen D) (hne : D.Nonempty)
    (hbdd : IsBounded D) {p : ℝ} (hp : 1 < p) (hne_p : p ≠ (horDim G : ℝ)) {u : G → ℝ}
    (hu : IsC1CompactSupport D u) :
    horPoincareConst (horDim G) p (horRadius D) *
        ∫ x in D, |u x| ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hR : 0 < horRadius D := horRadius_pos hopen hne hbdd
  rcases hne_p.lt_or_gt with hlt | hgt
  · have hne0 : ∀ᵐ x ∂μ.restrict D, piOne x ≠ 0 := by
      rw [ae_iff, show {a : G | ¬ piOne a ≠ 0} = {x : G | piOne x = 0} by ext a; simp]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le D _).trans_eq (haarMeasure_piOne_eq_zero (G := G)))
    have hae : ∀ᵐ x ∂μ.restrict D,
        (1 / horRadius D ^ p) * |u x| ^ p ≤ |u x| ^ p / ‖piOne x‖ ^ p := by
      filter_upwards [ae_restrict_mem hopen.measurableSet, hne0] with x hxD hpi
      have hpn : 0 < ‖piOne x‖ := norm_pos_iff.mpr hpi
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_pos_of_pos hpn p)
        (Real.rpow_le_rpow hpn.le (norm_piOne_le_horRadius hbdd hxD) hp0.le)
    have hint_le : (1 / horRadius D ^ p) * ∫ x in D, |u x| ^ p ∂μ ≤
        ∫ x in D, |u x| ^ p / ‖piOne x‖ ^ p ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono_ae ((hu.integrableOn_abs_rpow hp0).const_mul _)
        (integrableOn_hardy_subcritical hp hlt hu) hae
    rw [horPoincareConst_eq_div_mul_inv_rpow (horDim G) hp0.le hR.le, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hint_le
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hp0.le p))).trans
      (horizontal_hardy_subcritical hp hlt hu)
  · exact (mul_le_mul_of_nonneg_right
      (horPoincareConst_le_inv_rpow_of_lt (horDim_pos (G := G)) hgt hR)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)).trans
      (poincare_inv_horRadius_c1CompactSupport hopen hne hbdd hp.le hu)

/-- Smooth specialization of `PaperLib.CarnotGroup.horizontal_poincare_c1CompactSupport` for
`u ∈ C_c^∞(D)` on any nonempty bounded open domain `D ⊆ G`. -/
theorem horizontal_poincare_smoothCompactSupport {D : Set G} (hopen : IsOpen D)
    (hne : D.Nonempty) (hbdd : IsBounded D) {p : ℝ} (hp : 1 < p)
    (hne_p : p ≠ (horDim G : ℝ)) {u : G → ℝ} (hu : IsSmoothCompactSupport D u) :
    horPoincareConst (horDim G) p (horRadius D) *
        ∫ x in D, |u x| ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G :=
  horizontal_poincare_c1CompactSupport hopen hne hbdd hp hne_p hu.isC1CompactSupport

/-- Closure of `IsSmoothCompactSupport Set.univ` under composition with positive Carnot dilations.
-/
theorem IsSmoothCompactSupport.comp_dilation {r : ℝ} (hr : 0 < r) {u : G → ℝ}
    (hu : IsSmoothCompactSupport Set.univ u) :
    IsSmoothCompactSupport Set.univ (fun x ↦ u (HomogeneousGroup.dilation r x)) := by
  rw [isSmoothCompactSupport_iff] at hu ⊢
  let L : (Fin (HomogeneousGroup.dim G) → ℝ) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun v i ↦ r ^ HomogeneousGroup.weights (G := G) i * v i
  have hL_cd : ContDiff ℝ (⊤ : ℕ∞) L := contDiff_pi.mpr fun i ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ) i)
  have hcomp : (fun x : G ↦ u (HomogeneousGroup.dilation r x)) ∘
      (HomogeneousGroup.coords (G := G)).symm =
      (u ∘ (HomogeneousGroup.coords (G := G)).symm) ∘ L := by
    ext v; simp only [Function.comp_apply]; congr 1
    rw [← show HomogeneousGroup.coords
        (HomogeneousGroup.dilation r ((HomogeneousGroup.coords (G := G)).symm v)) = L v by
      ext i; simp [L, HomogeneousGroup.coords_dilation], Homeomorph.symm_apply_apply]
  exact ⟨hcomp ▸ hu.1.comp hL_cd, hu.2.1.comp_homeomorph (HomogeneousGroup.dilationHomeomorph r hr),
    subset_univ _⟩

/-- **Whole-group sharpness of the horizontal Poincaré inequality**: on `D = Set.univ`, for every
`1 ≤ p`, no positive constant `c > 0` satisfies `c * ∫ |u| ^ p ≤ ∫ ‖horGrad u‖ ^ p` across all
`u ∈ C_c^∞(G)`. -/
theorem not_exists_horizontal_poincare_univ {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ u : G → ℝ, IsSmoothCompactSupport Set.univ u →
      c * ∫ x, |u x| ^ p ∂HomogeneousGroup.haarMeasure G ≤
        ∫ x, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  rintro ⟨c, hc, hineq⟩
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨u₀, hu₀, _, hu₀_pos⟩ := exists_isSmoothCompactSupport_univ_pos_integral (G := G)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G, u₀ x₀ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hu₀_pos
  have hu₀_c1 := hu₀.isC1CompactSupport
  have hup_cont : Continuous (fun x ↦ |u₀ x| ^ p) :=
    (hu₀_c1.continuous.abs).rpow_const fun _ ↦ Or.inr hp0.le
  have hup_supp : HasCompactSupport (fun x ↦ |u₀ x| ^ p) :=
    HasCompactSupport.of_support_subset_isCompact (isC1CompactSupport_iff.mp hu₀_c1).2.1
      fun _ hx ↦ by
        by_contra hm
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hm, Real.zero_rpow hp0.ne'])
  let A : ℝ := ∫ x, |u₀ x| ^ p ∂μ
  have hA_pos : 0 < A := hup_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hup_supp
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p).ne'
  let B : ℝ := ∫ x, ‖horGrad u₀ x‖ ^ p ∂μ
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  let r : ℝ := min 1 ((c * A) / (2 * (B + 1)))
  have hr : 0 < r := lt_min zero_lt_one (div_pos (mul_pos hc hA_pos) (by positivity))
  let ur : G → ℝ := fun x ↦ u₀ (HomogeneousGroup.dilation r x)
  have hint_u : ∫ x, |ur x| ^ p ∂μ = r ^ (-HomogeneousGroup.homDim G) * A := by
    simpa [ur, A, smul_eq_mul] using
      HomogeneousGroup.integral_comp_dilation hr (fun x : G ↦ |u₀ x| ^ p)
  have hint_g : ∫ x, ‖horGrad ur x‖ ^ p ∂μ = r ^ p * (r ^ (-HomogeneousGroup.homDim G) * B) := by
    rw [show (fun x : G ↦ ‖horGrad ur x‖ ^ p) =
        fun x : G ↦ r ^ p * ‖horGrad u₀ (HomogeneousGroup.dilation r x)‖ ^ p by
      ext x; dsimp [ur]
      rw [horGrad_comp_dilation hr u₀ x, norm_smul, Real.norm_of_nonneg hr.le,
        Real.mul_rpow hr.le (norm_nonneg _)], integral_const_mul,
      HomogeneousGroup.integral_comp_dilation hr (fun x : G ↦ ‖horGrad u₀ x‖ ^ p), smul_eq_mul]
  have hscaled := hineq ur (hu₀.comp_dilation hr)
  rw [hint_u, hint_g] at hscaled
  have hcancel : c * A ≤ r ^ p * B := le_of_mul_le_mul_left
    (by linarith : r ^ (-HomogeneousGroup.homDim G) * (c * A) ≤
      r ^ (-HomogeneousGroup.homDim G) * (r ^ p * B))
    (Real.rpow_pos_of_pos hr _)
  have hrp_le_r : r ^ p ≤ r := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr (min_le_left _ _) hp
  have hstrict : r ^ p * B < c * A := by
    calc r ^ p * B
      _ ≤ r * (B + 1) := (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hr.le p)).trans
          (mul_le_mul_of_nonneg_right hrp_le_r (by positivity))
      _ ≤ ((c * A) / (2 * (B + 1))) * (B + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (c * A) / 2 := by
          have hB1 : B + 1 ≠ 0 := by positivity
          field_simp
      _ < c * A := half_lt_self (mul_pos hc hA_pos)
  linarith

end HorizontalPoincareAndSharpness

/-! ### 5. Non-Abelian Heisenberg Model Benchmarks -/

section ConcreteModels

/-- On the step-`2` first Heisenberg group `HeisenbergGroupN 1` (`horDim = 2`), the horizontal
radius of the Korányi ball `Metric.ball 1 r` (`0 < r`) equals `r` and the Ruzhansky–Suragan
Poincaré constant is strictly positive for all `p > 0` with `p ≠ 2`. -/
theorem horPoincareConst_ball_heisenbergGroupNOne_pos {p r : ℝ} (hp : 0 < p) (hne : p ≠ 2)
    (hr : 0 < r) :
    horRadius (Metric.ball (1 : HeisenbergGroupN 1) r) = r ∧
      0 < horPoincareConst (horDim (HeisenbergGroupN 1)) p
        (horRadius (Metric.ball (1 : HeisenbergGroupN 1) r)) := by
  have hrad := horRadius_ball_one (G := HeisenbergGroupN 1) hr
  refine ⟨hrad, ?_⟩
  rw [hrad, horDim_heisenbergGroupNOne]
  exact horPoincareConst_pos hp (by simpa using hne) hr

/-- Explicit evaluation `horPoincareConst (horDim (HeisenbergGroupN 1)) 3 1 = 1 / 27` on the unit
Korányi ball of `HeisenbergGroupN 1`. -/
theorem horPoincareConst_heisenbergGroupNOne_three_one :
    horPoincareConst (horDim (HeisenbergGroupN 1)) 3
        (horRadius (Metric.ball (1 : HeisenbergGroupN 1) 1)) = 1 / 27 := by
  rw [horRadius_ball_one zero_lt_one, horDim_heisenbergGroupNOne, horPoincareConst_def]
  norm_num

end ConcreteModels

end PaperLib.CarnotGroup
