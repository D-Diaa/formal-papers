module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.MollifiedFlow
public import PaperLib.MeasureTheory.Geometric.MetricCurrent.TrajectorySpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Cylinder Localization and Diagonal Prokhorov Extraction on Trajectory Space

Combining the Cauchy-regularized solenoidal ODE flow approximations on $(\mathbb{R}^{n+1},
\|\cdot\|_\infty)$ with radial-tent cylinder localization and Prokhorov subsequential convergence on
`MeasureTheory.CoordLipTrajectory`, this module constructs for any boundaryless $1$-current
$T \in \mathcal{M}_1(E)$ on a nonempty separable metric space $E$ a shift-invariant finite Borel
measure $\hat{\eta}$ on `CoordLipTrajectory` that recovers every finite-dimensional Kuratowski
pushforward $(P_{d_0})_\# T$ in normalized Riemann-Stieltjes pairing.

## Main results

- `PaperLib.MeasureTheory.MetricCurrent1.exists_limitTrajectoryMeasure`.

## References

- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390,
  <https://doi.org/10.1016/j.jfa.2012.08.009>.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, New York,
  1999, <https://doi.org/10.1002/9780470316962>.
-/

universe u

namespace PaperLib.MeasureTheory

public section

open _root_.MeasureTheory Filter Set ContinuousLinearMap
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Cylinder localization and bounded-Lipschitz smoothing -/

private def projFin {d₀ d : ℕ} (h : d₀ ≤ d) (y : Fin d → ℝ) : Fin d₀ → ℝ :=
  fun i ↦ y ⟨i.val, i.isLt.trans_le h⟩

@[simp]
private lemma projFin_apply {d₀ d : ℕ} (h : d₀ ≤ d) (y : Fin d → ℝ) (i : Fin d₀) :
    projFin h y i = y ⟨i.val, i.isLt.trans_le h⟩ := rfl

private lemma dist_projFin_le {d₀ d : ℕ} (h : d₀ ≤ d) (x y : Fin d → ℝ) :
    dist (projFin h x) (projFin h y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist x y ⟨i.val, i.isLt.trans_le h⟩

private noncomputable def projFinCLM {d₀ d : ℕ} (h : d₀ ≤ d) :
    (Fin d → ℝ) →L[ℝ] (Fin d₀ → ℝ) :=
  LinearMap.mkContinuous
    { toFun := projFin h
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
    1 (fun x ↦ by
      have h0 : projFin h 0 = 0 := funext fun _ ↦ rfl
      have hd := dist_projFin_le h x 0
      rwa [h0, dist_zero_right, dist_zero_right, ← one_mul ‖x‖] at hd)

@[simp]
private lemma projFinCLM_apply {d₀ d : ℕ} (h : d₀ ≤ d) (y : Fin d → ℝ) :
    projFinCLM h y = projFin h y := rfl

private noncomputable def radialTent {d : ℕ} (R : ℝ) (y : Fin d → ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - ‖y‖))

private lemma radialTent_nonneg {d : ℕ} (R : ℝ) (y : Fin d → ℝ) : 0 ≤ radialTent R y :=
  le_max_left 0 _

private lemma radialTent_le_one {d : ℕ} (R : ℝ) (y : Fin d → ℝ) : radialTent R y ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma radialTent_eq_one_of_norm_le {d : ℕ} {R : ℝ} {y : Fin d → ℝ} (hy : ‖y‖ ≤ R) :
    radialTent R y = 1 := by
  dsimp only [radialTent]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma radialTent_eq_zero_of_le_norm {d : ℕ} {R : ℝ} {y : Fin d → ℝ} (hy : R + 1 ≤ ‖y‖) :
    radialTent R y = 0 := by
  dsimp only [radialTent]
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma hasCompactSupport_radialTent {d : ℕ} (R : ℝ) :
    HasCompactSupport (radialTent (d := d) R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin d → ℝ) (max (R + 1) 0)) fun y hy ↦ ?_
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  have hle : R + 1 ≤ ‖y‖ := le_trans (le_max_left _ _) (le_of_lt (not_le.mp hgt))
  exact hy (radialTent_eq_zero_of_le_norm hle)

private lemma abs_min_one_max_zero_sub_le (u v : ℝ) :
    |min 1 (max 0 u) - min 1 (max 0 v)| ≤ |u - v| := by
  refine (abs_min_sub_min_le_max 1 (max 0 u) 1 (max 0 v)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_max_sub_max_le_max 0 u 0 v).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

private lemma radialTent_eq_min_max {d : ℕ} (R : ℝ) (y : Fin d → ℝ) :
    radialTent R y = min 1 (max 0 (R + 1 - ‖y‖)) := by
  dsimp only [radialTent]
  cases le_total 0 (R + 1 - ‖y‖) with
  | inl h0 =>
    rw [max_eq_right h0]
    cases le_total 1 (R + 1 - ‖y‖) with
    | inl h1 => simp [min_eq_left h1]
    | inr h1 => rw [min_eq_right h1, max_eq_right h0]
  | inr h0 =>
    have h1 : R + 1 - ‖y‖ ≤ 1 := by linarith
    rw [min_eq_right h1, max_eq_left h0, min_eq_right zero_le_one]

private lemma isBoundedLip_radialTent {d : ℕ} (R : ℝ) :
    IsBoundedLip (radialTent (d := d) R) ∧
      lipConst (radialTent (d := d) R) ≤ 1 ∧
      supNorm (radialTent (d := d) R) ≤ 1 := by
  have hlip : ∀ x y : Fin d → ℝ, |radialTent R x - radialTent R y| ≤ 1 * dist x y :=
    fun x y ↦ by
      rw [one_mul, radialTent_eq_min_max, radialTent_eq_min_max]
      refine (abs_min_one_max_zero_sub_le _ _).trans ?_
      rw [show (R + 1 - ‖x‖) - (R + 1 - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
      exact (abs_norm_sub_norm_le x y).trans_eq (dist_eq_norm x y).symm
  have hsup : ∀ y : Fin d → ℝ, |radialTent R y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (radialTent_nonneg R y)]; exact radialTent_le_one R y
  exact ⟨⟨⟨1, zero_le_one, hlip⟩, 1, zero_le_one, hsup⟩,
    lipConst_le zero_le_one hlip, supNorm_le zero_le_one hsup⟩

private lemma lipConst_mul_radialTent_le {d : ℕ} (R : ℝ) {H : (Fin d → ℝ) → ℝ}
    (hH : IsBoundedLip H) :
    lipConst (fun y ↦ radialTent R y * H y) ≤ lipConst H + supNorm H := by
  refine lipConst_le (add_nonneg (lipConst_nonneg H) (supNorm_nonneg H)) fun x y ↦ ?_
  rw [show radialTent R x * H x - radialTent R y * H y =
    radialTent R x * (H x - H y) + H y * (radialTent R x - radialTent R y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (radialTent_nonneg R x)]
  have h1 := mul_le_mul (radialTent_le_one R x) (abs_sub_le_lipConst_mul_dist hH.isLip x y)
    (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul (hH.abs_le_supNorm y)
    ((abs_sub_le_lipConst_mul_dist (isBoundedLip_radialTent R).1.isLip x y).trans
      (mul_le_mul_of_nonneg_right (isBoundedLip_radialTent R).2.1 dist_nonneg))
    (abs_nonneg _) (supNorm_nonneg H)
  linarith

private noncomputable def bumpBall (d : ℕ) {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Fin d → ℝ) where
  rIn := R
  rOut := R + 1
  rIn_pos := hR
  rIn_lt_rOut := by linarith

private lemma norm_le_norm_add_dist {V : Type*} [SeminormedAddCommGroup V] (u v : V) :
    ‖u‖ ≤ ‖v‖ + dist u v := by
  calc ‖u‖ = ‖v + (u - v)‖ := by abel_nf
    _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le v (u - v)
    _ = ‖v‖ + dist u v := by rw [dist_eq_norm]

private lemma embedFlow_evalFin {d : ℕ} {Ψ : (Fin d → ℝ) → ℝ → (Fin d → ℝ)}
    (hΨ_lip : ∀ x t₁ t₂, dist (Ψ x t₁) (Ψ x t₂) ≤ |t₁ - t₂|) :
    ∃ embed : (Fin d → ℝ) → CoordLipTrajectory,
      (Continuous (fun p : (Fin d → ℝ) × ℝ ↦ Ψ p.1 p.2) → Continuous embed) ∧
      (∀ (x : Fin d → ℝ) (k : ℕ) (t : ℝ),
        evalCoord k t (embed x) = if hk : k < d then Ψ x t ⟨k, hk⟩ else 0) := by
  let embed : (Fin d → ℝ) → CoordLipTrajectory := fun x ↦
    ⟨fun p ↦ if hp : p.1 < d then Ψ x (p.2 : ℝ) ⟨p.1, hp⟩ else 0, fun k q₁ q₂ ↦ by
      dsimp only
      split_ifs with hk
      · rw [← Real.dist_eq]
        exact (dist_le_pi_dist _ _ ⟨k, hk⟩).trans (hΨ_lip x _ _)
      · simp⟩
  refine ⟨embed, fun hΨ_cont ↦ Continuous.subtype_mk
    (continuous_pi fun p : ℕ × ℚ ↦ ?_) _, fun x k t ↦ ?_⟩
  · split_ifs with hp
    · exact (continuous_apply ⟨p.1, hp⟩).comp
        (hΨ_cont.comp (continuous_id.prodMk continuous_const))
    · exact continuous_const
  · have h1 := tendsto_evalCoord k t (embed x)
    split_ifs with hk
    · have h_eq : (fun n : ℕ ↦ (embed x).1 (k, approxRat t n)) =
          fun n : ℕ ↦ Ψ x (approxRat t n) ⟨k, hk⟩ := by ext n; simp [embed, hk]
      rw [h_eq] at h1
      have h2 : Tendsto (fun n : ℕ ↦ Ψ x (approxRat t n) ⟨k, hk⟩) atTop (𝓝 (Ψ x t ⟨k, hk⟩)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact ((dist_le_pi_dist _ _ ⟨k, hk⟩).trans (hΨ_lip x _ _)).trans
          (abs_approxRat_sub_le t n)
      exact tendsto_nhds_unique h1 h2
    · have h_eq : (fun n : ℕ ↦ (embed x).1 (k, approxRat t n)) = fun _ ↦ 0 := by
        ext n; simp [embed, hk]
      rw [h_eq] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma abs_cylinder_rs_sub_eval_le {d₀ d : ℕ} (h_le : d₀ ≤ d)
    (S : MetricCurrent1 (Fin d → ℝ))
    {μ₀ : Measure (Fin d → ℝ)} (hμ₀ : IsMassDominatingMeasure1 S μ₀)
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Ψ : (Fin d → ℝ) → ℝ → (Fin d → ℝ)}
    (hΨ_cont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ Ψ p.1 p.2))
    (hΨ_zero : ∀ x, Ψ x 0 = x)
    (hΨ_lip : ∀ x t₁ t₂, dist (Ψ x t₁) (Ψ x t₂) ≤ |t₁ - t₂|)
    {ε : ℝ} (hε : 0 < ε)
    (hRS_smooth : ∀ (F g : (Fin d → ℝ) → ℝ) (hF : IsBoundedLip F)
      (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (l : ℝ),
      0 < l →
      |(1 / l) * (∫ x, riemannStieltjesIntegral (fun t ↦ F (Ψ x t))
          (fun t ↦ g (Ψ x t)) 0 l ∂ν) -
        S ⟨F, hF, g, (isBoundedLip_of_contDiff_hasCompactSupport
          (hg.of_le one_le_two) hgc).isLip⟩| ≤
        ε * (∑ j : Fin d, lipConst (fun y ↦ F y * fderiv ℝ g y (Pi.single j 1))) *
          μ₀.real univ)
    {F₀ g₀ : (Fin d₀ → ℝ) → ℝ} (hF₀ : IsBoundedLip F₀)
    (hg₀ : ContDiff ℝ 2 g₀) (hg₀c : HasCompactSupport g₀)
    {l : ℝ} (hl : 0 < l) :
    |(1 / l) * (∫ x, riemannStieltjesIntegral (fun t ↦ F₀ (projFin h_le (Ψ x t)))
        (fun t ↦ g₀ (projFin h_le (Ψ x t))) 0 l ∂ν) -
      (S.map (projFin h_le) (dist_projFin_le h_le))
        ⟨F₀, hF₀, g₀, (isBoundedLip_of_contDiff_hasCompactSupport
          (hg₀.of_le one_le_two) hg₀c).isLip⟩| ≤
      ε * (∑ i : Fin d₀,
        (lipConst (fun z ↦ F₀ z * fderiv ℝ g₀ z (Pi.single i 1)) +
          supNorm (fun z ↦ F₀ z * fderiv ℝ g₀ z (Pi.single i 1)))) * μ₀.real univ := by
  have := hμ₀.1
  let F : (Fin d → ℝ) → ℝ := fun y ↦ F₀ (projFin h_le y)
  let g : (Fin d → ℝ) → ℝ := fun y ↦ g₀ (projFin h_le y)
  have hg₀_bl : IsBoundedLip g₀ :=
    isBoundedLip_of_contDiff_hasCompactSupport (hg₀.of_le one_le_two) hg₀c
  have hF : IsBoundedLip F := ⟨⟨lipConst F₀, lipConst_nonneg F₀, fun x y ↦
    (abs_sub_le_lipConst_mul_dist hF₀.isLip _ _).trans
      (mul_le_mul_of_nonneg_left (dist_projFin_le h_le x y) (lipConst_nonneg F₀))⟩,
    supNorm F₀, supNorm_nonneg F₀, fun x ↦ hF₀.abs_le_supNorm _⟩
  have hg_bl : IsBoundedLip g := ⟨⟨lipConst g₀, lipConst_nonneg g₀, fun x y ↦
    (abs_sub_le_lipConst_mul_dist hg₀_bl.isLip _ _).trans
      (mul_le_mul_of_nonneg_left (dist_projFin_le h_le x y) (lipConst_nonneg g₀))⟩,
    supNorm g₀, supNorm_nonneg g₀, fun x ↦ hg₀_bl.abs_le_supNorm _⟩
  have hg_cd : ContDiff ℝ 2 g := hg₀.comp (projFinCLM h_le).contDiff
  let C_sum : ℝ := ∑ i : Fin d₀,
    (lipConst (fun z ↦ F₀ z * fderiv ℝ g₀ z (Pi.single i 1)) +
      supNorm (fun z ↦ F₀ z * fderiv ℝ g₀ z (Pi.single i 1)))
  have hdist_flow : ∀ (x : Fin d → ℝ) (t : ℝ), t ∈ Icc 0 l → dist (Ψ x t) x ≤ l :=
    fun x t ht ↦ calc
      dist (Ψ x t) x = dist (Ψ x t) (Ψ x 0) := by rw [hΨ_zero]
      _ ≤ |t - 0| := hΨ_lip x t 0
      _ ≤ l := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
  have hR_bound : ∀ R : ℕ,
      |(1 / l) * (∫ x, riemannStieltjesIntegral
          (fun t ↦ radialTent (R : ℝ) (Ψ x t) * F (Ψ x t))
          (fun t ↦ g (Ψ x t)) 0 l ∂ν) -
        S ⟨fun y ↦ radialTent (R : ℝ) y * F y,
          (isBoundedLip_radialTent (R : ℝ)).1.mul hF, g, hg_bl.isLip⟩| ≤
        ε * C_sum * μ₀.real univ := fun R ↦ by
    let F_R : (Fin d → ℝ) → ℝ := fun y ↦ radialTent (R : ℝ) y * F y
    have hF_R : IsBoundedLip F_R := (isBoundedLip_radialTent (R : ℝ)).1.mul hF
    let R_big : ℝ := (R : ℝ) + 3 * l + 3
    have hR_big_pos : 0 < R_big := by positivity
    let χ_big : (Fin d → ℝ) → ℝ := bumpBall d hR_big_pos
    let g_R : (Fin d → ℝ) → ℝ := fun y ↦ χ_big y * g y
    have hg_R_cd : ContDiff ℝ 2 g_R := (bumpBall d hR_big_pos).contDiff.mul hg_cd
    have hg_R_cs : HasCompactSupport g_R := (bumpBall d hR_big_pos).hasCompactSupport.mul_right
    have hg_R_eq : ∀ y : Fin d → ℝ, ‖y‖ ≤ R_big → g_R y = g y := fun y hy ↦ by
      have hmem : y ∈ Metric.closedBall (0 : Fin d → ℝ) R_big := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      dsimp only [g_R, χ_big]
      rw [(bumpBall d hR_big_pos).one_of_mem_closedBall hmem, one_mul]
    have hrs_eq_R : ∀ x : Fin d → ℝ,
        riemannStieltjesIntegral (fun t ↦ F_R (Ψ x t)) (fun t ↦ g_R (Ψ x t)) 0 l =
          riemannStieltjesIntegral (fun t ↦ F_R (Ψ x t)) (fun t ↦ g (Ψ x t)) 0 l := fun x ↦ by
      by_cases hx : ‖x‖ ≤ (R : ℝ) + 2 * l + 2
      · refine riemannStieltjesIntegral_congr (fun _ _ ↦ rfl) fun t ht ↦ ?_
        have hxt : ‖Ψ x t‖ ≤ R_big := by
          have hd_xt := hdist_flow x t ht
          have htri := norm_le_norm_add_dist (Ψ x t) x
          dsimp only [R_big]; linarith
        exact hg_R_eq (Ψ x t) hxt
      · have hzero_t : ∀ t ∈ Icc 0 l, F_R (Ψ x t) = 0 := fun t ht ↦ by
          have hd_xt := hdist_flow x t ht
          have htri : ‖x‖ ≤ ‖Ψ x t‖ + dist (Ψ x t) x := by
            simpa [dist_comm] using norm_le_norm_add_dist x (Ψ x t)
          have hnorm_ge : (R : ℝ) + 1 ≤ ‖Ψ x t‖ := by linarith
          dsimp only [F_R]
          rw [radialTent_eq_zero_of_le_norm hnorm_ge, zero_mul]
        rw [riemannStieltjesIntegral_congr (f₂ := fun _ ↦ 0) (g₂ := fun t ↦ g_R (Ψ x t)) hzero_t
            (fun _ _ ↦ rfl),
          riemannStieltjesIntegral_congr (f₂ := fun _ ↦ 0) (g₂ := fun t ↦ g (Ψ x t)) hzero_t
            (fun _ _ ↦ rfl),
          riemannStieltjesIntegral_zero_left, riemannStieltjesIntegral_zero_left]
    have hS_eq_R : S ⟨F_R, hF_R, g_R,
        (isBoundedLip_of_contDiff_hasCompactSupport (hg_R_cd.of_le one_le_two) hg_R_cs).isLip⟩ =
        S ⟨F_R, hF_R, g, hg_bl.isLip⟩ := by
      have hgR_lip := (isBoundedLip_of_contDiff_hasCompactSupport
        (hg_R_cd.of_le one_le_two) hg_R_cs).isLip
      have hloc : S ⟨F_R, hF_R, fun y ↦ g_R y - g y, hgR_lip.sub hg_bl.isLip⟩ = 0 :=
        S.locality _ 0 fun y hy ↦ by
          have hy_lt : ‖y‖ < (R : ℝ) + 1 := by
            by_contra hge
            exact hy (by dsimp [F_R]; rw [radialTent_eq_zero_of_le_norm (not_lt.mp hge), zero_mul])
          dsimp only
          rw [hg_R_eq y (by dsimp [R_big]; linarith), sub_self]
      have hadd := S.map_add_right F_R hF_R (fun y ↦ g_R y - g y) g
        (hgR_lip.sub hg_bl.isLip) hg_bl.isLip
      rw [hloc, zero_add] at hadd
      have hform : (⟨F_R, hF_R, g_R, hgR_lip⟩ : MetricForm1 (Fin d → ℝ)) =
          ⟨F_R, hF_R, fun y ↦ (g_R y - g y) + g y,
            (hgR_lip.sub hg_bl.isLip).add hg_bl.isLip⟩ :=
        MetricForm1.ext rfl (funext fun y ↦ by dsimp only; ring)
      exact (congrArg S hform).trans hadd
    have hfderiv_eq : ∀ (j : Fin d) (y : Fin d → ℝ),
        F_R y * fderiv ℝ g_R y (Pi.single j 1) = F_R y * fderiv ℝ g y (Pi.single j 1) :=
      fun j y ↦ by
        by_cases hy : (R : ℝ) + 1 ≤ ‖y‖
        · simp [F_R, radialTent_eq_zero_of_le_norm hy]
        · have hev : g_R =ᶠ[𝓝 y] g := by
            filter_upwards [Metric.isOpen_ball.mem_nhds
              (show y ∈ Metric.ball (0 : Fin d → ℝ) ((R : ℝ) + 2) by
                rw [Metric.mem_ball, dist_zero_right]; linarith)] with z hz
            rw [Metric.mem_ball, dist_zero_right] at hz
            exact hg_R_eq z (by dsimp [R_big]; linarith)
          rw [hev.fderiv_eq]
    have hsum_lip_le : (∑ j : Fin d, lipConst (fun y ↦ F_R y * fderiv ℝ g_R y (Pi.single j 1))) ≤
        C_sum := by
      simp_rw [fun j ↦ (show (fun y ↦ F_R y * fderiv ℝ g_R y (Pi.single j 1)) =
          fun y ↦ F_R y * fderiv ℝ g y (Pi.single j 1) from funext (hfderiv_eq j))]
      have hfderiv_g : ∀ (j : Fin d) (y : Fin d → ℝ),
          fderiv ℝ g y (Pi.single j 1) =
            if hj : j.val < d₀ then
              fderiv ℝ g₀ (projFin h_le y) (Pi.single ⟨j.val, hj⟩ 1)
            else 0 := fun j y ↦ by
        have hd1 : HasFDerivAt (projFin h_le) (projFinCLM h_le) y :=
          (projFinCLM h_le).hasFDerivAt
        have hd2 : HasFDerivAt g₀ (fderiv ℝ g₀ (projFin h_le y)) (projFin h_le y) :=
          ((hg₀.of_le one_le_two).differentiable one_ne_zero).differentiableAt.hasFDerivAt
        have hcomp := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
          (hd2.comp y hd1).fderiv
        change (fderiv ℝ (g₀ ∘ projFin h_le) y) (Pi.single j 1) = _
        rw [hcomp, ContinuousLinearMap.comp_apply, projFinCLM_apply]
        split_ifs with hj
        · congr 1; ext i; simp [Pi.single_apply, Fin.ext_iff]
        · have h0 : projFin h_le (Pi.single j 1) = 0 := by
            ext i
            rw [projFin_apply, Pi.zero_apply, Pi.single_apply]
            have hne : (⟨i.val, i.isLt.trans_le h_le⟩ : Fin d) ≠ j := by
              intro heq
              have hv : i.val = j.val := congrArg Fin.val heq
              omega
            simp [hne]
          rw [h0, map_zero]
      let emb : Fin d₀ ↪ Fin d := Fin.castLEEmb h_le
      have hvanish : ∀ j ∈ (Finset.univ : Finset (Fin d)), j ∉ Finset.map emb Finset.univ →
          lipConst (fun y ↦ F_R y * fderiv ℝ g y (Pi.single j 1)) = 0 := fun j _ hj_not ↦ by
        have hj_ge : ¬ j.val < d₀ := fun hj_lt ↦
          hj_not (Finset.mem_map.mpr ⟨⟨j.val, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hzero_fn : (fun y ↦ F_R y * fderiv ℝ g y (Pi.single j 1)) = fun _ ↦ 0 := by
          ext y; rw [hfderiv_g j y]; simp [hj_ge]
        rw [hzero_fn]; exact lipConst_const 0
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.map emb Finset.univ)) hvanish,
        Finset.sum_map]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_fn : (fun y ↦ F_R y * fderiv ℝ g y (Pi.single (emb i) 1)) =
          fun y ↦ radialTent (R : ℝ) y *
            (F₀ (projFin h_le y) * fderiv ℝ g₀ (projFin h_le y) (Pi.single i 1)) := by
        ext y
        have hemb : emb i = ⟨i.val, i.isLt.trans_le h_le⟩ := rfl
        dsimp only [F_R, F]
        rw [hemb, hfderiv_g ⟨i.val, i.isLt.trans_le h_le⟩ y]
        simp only [i.isLt, ↓reduceDIte]
        ring
      rw [hi_fn]
      let H_i : (Fin d₀ → ℝ) → ℝ := fun z ↦ F₀ z * fderiv ℝ g₀ z (Pi.single i 1)
      have hH_i : IsBoundedLip H_i :=
        hF₀.mul (isBoundedLip_partial_of_contDiff_hasCompactSupport hg₀ hg₀c i)
      have hH_comp : IsBoundedLip (fun y ↦ H_i (projFin h_le y)) :=
        ⟨⟨lipConst H_i, lipConst_nonneg H_i, fun x y ↦
          (abs_sub_le_lipConst_mul_dist hH_i.isLip _ _).trans
            (mul_le_mul_of_nonneg_left (dist_projFin_le h_le x y) (lipConst_nonneg H_i))⟩,
          supNorm H_i, supNorm_nonneg H_i, fun y ↦ hH_i.abs_le_supNorm _⟩
      have hlip_comp : lipConst (fun y ↦ H_i (projFin h_le y)) ≤ lipConst H_i :=
        lipConst_le (lipConst_nonneg H_i) fun x y ↦
          (abs_sub_le_lipConst_mul_dist hH_i.isLip _ _).trans
            (mul_le_mul_of_nonneg_left (dist_projFin_le h_le x y) (lipConst_nonneg H_i))
      have hsup_comp : supNorm (fun y ↦ H_i (projFin h_le y)) ≤ supNorm H_i :=
        supNorm_le (supNorm_nonneg H_i) fun y ↦ hH_i.abs_le_supNorm _
      exact (lipConst_mul_radialTent_le (R : ℝ) hH_comp).trans (add_le_add hlip_comp hsup_comp)
    have hmain := hRS_smooth F_R g_R hF_R hg_R_cd hg_R_cs l hl
    simp_rw [hrs_eq_R] at hmain
    rw [hS_eq_R] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_lip_le hε.le) ENNReal.toReal_nonneg)
  have htend_S : Tendsto (fun R : ℕ ↦
      S ⟨fun y ↦ radialTent (R : ℝ) y * F y,
        (isBoundedLip_radialTent (R : ℝ)).1.mul hF, g, hg_bl.isLip⟩)
      atTop (𝓝 (S ⟨F, hF, g, hg_bl.isLip⟩)) := by
    have h_int_zero : Tendsto (fun R : ℕ ↦ ∫ y, |radialTent (R : ℝ) y * F y - F y| ∂μ₀)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : Fin d → ℝ, (0 : ℝ) ∂μ₀ by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ supNorm F₀)
        (fun R ↦ (((isBoundedLip_radialTent (R : ℝ)).1.mul hF).sub
          hF).continuous.abs.aestronglyMeasurable)
        (integrable_const _)
        (fun R ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_abs,
            show radialTent (R : ℝ) y * F y - F y = (radialTent (R : ℝ) y - 1) * F y by ring,
            abs_mul]
          have hrt : |radialTent (R : ℝ) y - 1| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [radialTent_nonneg (R : ℝ) y],
              by linarith [radialTent_le_one (R : ℝ) y]⟩
          exact (mul_le_of_le_one_left (abs_nonneg _) hrt).trans (hF₀.abs_le_supNorm _))
        (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
          ⟨⌈‖y‖⌉₊, fun R hR ↦ by
            have hyR : ‖y‖ ≤ (R : ℝ) := (Nat.le_ceil ‖y‖).trans (Nat.cast_le.mpr hR)
            simp [radialTent_eq_one_of_norm_le hyR]⟩))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun R ↦ ?_) ((h_int_zero.const_mul (lipConst g)).trans_eq (by simp)))
    rw [Real.norm_eq_abs,
      ← S.map_sub_left ((isBoundedLip_radialTent (R : ℝ)).1.mul hF) hF hg_bl.isLip]
    let diffForm : MetricForm1 (Fin d → ℝ) :=
      ⟨fun x ↦ radialTent (R : ℝ) x * F x - F x,
        ((isBoundedLip_radialTent (R : ℝ)).1.mul hF).sub hF, g, hg_bl.isLip⟩
    exact hμ₀.2 diffForm
  obtain ⟨embedΨ, hembed_cont_fn, heval_embed_coord⟩ := embedFlow_evalFin hΨ_lip
  have hembed_cont := hembed_cont_fn hΨ_cont
  have heval_embed : ∀ x t, evalFin d t (embedΨ x) = Ψ x t := fun x t ↦ by
    ext i
    rw [evalFin_apply, heval_embed_coord x i.val t]
    simp only [i.isLt, ↓reduceDIte]
  have htend_RS : Tendsto (fun R : ℕ ↦
      ∫ x, riemannStieltjesIntegral (fun t ↦ radialTent (R : ℝ) (Ψ x t) * F (Ψ x t))
        (fun t ↦ g (Ψ x t)) 0 l ∂ν)
      atTop (𝓝 (∫ x, riemannStieltjesIntegral (fun t ↦ F (Ψ x t))
        (fun t ↦ g (Ψ x t)) 0 l ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ supNorm F₀ * lipConst g * l)
      (fun R ↦ by
        have heq : (fun x ↦ riemannStieltjesIntegral
            (fun t ↦ radialTent (R : ℝ) (Ψ x t) * F (Ψ x t)) (fun t ↦ g (Ψ x t)) 0 l) =
            fun x ↦ rsPairingTraj d (fun y ↦ radialTent (R : ℝ) y * F y) g l (embedΨ x) := by
          ext x; simp only [rsPairingTraj_apply, heval_embed]
        rw [heq]
        exact ((continuous_rsPairingTraj ((isBoundedLip_radialTent (R : ℝ)).1.mul hF)
          hg_bl.isLip hl.le).comp hembed_cont).aestronglyMeasurable)
      (integrable_const _)
      (fun R ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_riemannStieltjesIntegral_le_of_lipschitzOn hl.le
          (L_F := lipConst (fun y ↦ radialTent (R : ℝ) y * F y))
          (fun t _ ↦ by
            rw [abs_mul, abs_of_nonneg (radialTent_nonneg _ _)]
            exact (mul_le_of_le_one_left (abs_nonneg _) (radialTent_le_one _ _)).trans
              (hF₀.abs_le_supNorm _))
          (fun t₁ _ t₂ _ ↦ (abs_sub_le_lipConst_mul_dist
            ((isBoundedLip_radialTent (R : ℝ)).1.mul hF).isLip _ _).trans
            (mul_le_mul_of_nonneg_left (hΨ_lip x t₁ t₂) (lipConst_nonneg _)))
          (fun t₁ _ t₂ _ ↦ (abs_sub_le_lipConst_mul_dist hg_bl.isLip _ _).trans
            (mul_le_mul_of_nonneg_left (hΨ_lip x t₁ t₂) (lipConst_nonneg _)))).trans_eq (by ring))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨⌈‖x‖ + l⌉₊, fun R hR ↦ by
          refine (riemannStieltjesIntegral_congr (fun t ht ↦ ?_) (fun _ _ ↦ rfl)).symm
          have hxt : ‖Ψ x t‖ ≤ (R : ℝ) := by
            have hd_xt := hdist_flow x t ht
            have htri := norm_le_norm_add_dist (Ψ x t) x
            have hceil : ‖x‖ + l ≤ (R : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hR)
            linarith
          rw [radialTent_eq_one_of_norm_le hxt, one_mul]⟩))
  have hmap_eq : (S.map (projFin h_le) (dist_projFin_le h_le)) ⟨F₀, hF₀, g₀, hg₀_bl.isLip⟩ =
      S ⟨F, hF, g, hg_bl.isLip⟩ := by
    rw [MetricCurrent1.map_apply]
    exact congrArg S (MetricForm1.ext (MetricForm1.comap_f _ _ _) (MetricForm1.comap_π _ _ _))
  rw [hmap_eq]
  exact le_of_tendsto ((continuous_abs.tendsto _).comp
    (((htend_RS.const_mul (1 / l)).sub htend_S)))
    (Eventually.of_forall hR_bound)

private lemma pairing_ext_lip_of_contDiff {d₀ : ℕ}
    (S₀ : MetricCurrent1 (Fin d₀ → ℝ))
    {ηHat : Measure CoordLipTrajectory} [IsFiniteMeasure ηHat]
    {l : ℝ} (hl : 0 < l)
    (h_smooth : ∀ (F g : (Fin d₀ → ℝ) → ℝ) (hF : IsBoundedLip F)
      (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g),
      S₀ ⟨F, hF, g, (isBoundedLip_of_contDiff_hasCompactSupport
        (hg.of_le one_le_two) hgc).isLip⟩ =
        (1 / l) * ∫ w, rsPairingTraj d₀ F g l w ∂ηHat)
    (F₀ g₀ : (Fin d₀ → ℝ) → ℝ) (hF₀ : IsBoundedLip F₀) (hg₀ : IsBoundedLip g₀) :
    S₀ ⟨F₀, hF₀, g₀, hg₀.isLip⟩ = (1 / l) * ∫ w, rsPairingTraj d₀ F₀ g₀ l w ∂ηHat := by
  have h_cs : ∀ (F g : (Fin d₀ → ℝ) → ℝ) (hF : IsBoundedLip F) (hg : IsBoundedLip g),
      HasCompactSupport g →
      S₀ ⟨F, hF, g, hg.isLip⟩ = (1 / l) * ∫ w, rsPairingTraj d₀ F g l w ∂ηHat :=
    fun F g hF hg hgc ↦ by
      let δ_m : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
      have hδ_pos : ∀ m, 0 < δ_m m := fun m ↦ by dsimp [δ_m]; positivity
      let g_m : ℕ → (Fin d₀ → ℝ) → ℝ := fun m ↦ convBump d₀ (hδ_pos m) g
      have hgm_cd : ∀ m, ContDiff ℝ 2 (g_m m) :=
        fun m ↦ contDiff_convBump d₀ (hδ_pos m) hg.continuous
      have hgm_cs : ∀ m, HasCompactSupport (g_m m) := fun m ↦
        hasCompactSupport_convBump d₀ (hδ_pos m) hgc
      have hgm_lip : ∀ m, lipConst (g_m m) ≤ lipConst g := fun m ↦
        (isBoundedLip_convBump d₀ (hδ_pos m) hg).2.1
      have h_eq_m : ∀ m : ℕ,
          S₀ ⟨F, hF, g_m m, (isBoundedLip_convBump d₀ (hδ_pos m) hg).1.isLip⟩ =
            (1 / l) * ∫ w, rsPairingTraj d₀ F (g_m m) l w ∂ηHat := fun m ↦ by
        have h1 := h_smooth F (g_m m) hF (hgm_cd m) (hgm_cs m)
        exact (congrArg S₀ (MetricForm1.ext rfl rfl)).trans h1
      have htend_lhs : Tendsto (fun m : ℕ ↦
          S₀ ⟨F, hF, g_m m, (isBoundedLip_convBump d₀ (hδ_pos m) hg).1.isLip⟩)
          atTop (𝓝 (S₀ ⟨F, hF, g, hg.isLip⟩)) :=
        S₀.continuous_of_tendsto F hF g_m
          (fun m ↦ (isBoundedLip_convBump d₀ (hδ_pos m) hg).1.isLip) g hg.isLip (lipConst g) hgm_lip
          fun y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun m ↦ by
              rw [Real.norm_eq_abs]
              exact abs_convBump_sub_le d₀ (hδ_pos m) hg y)
            (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (lipConst g)).trans_eq
              (by simp)))
      have htend_rhs : Tendsto (fun m : ℕ ↦
          (1 / l) * ∫ w, rsPairingTraj d₀ F (g_m m) l w ∂ηHat)
          atTop (𝓝 ((1 / l) * ∫ w, rsPairingTraj d₀ F g l w ∂ηHat)) := by
        refine Tendsto.const_mul (1 / l) <|
          tendsto_integral_of_dominated_convergence
            (fun _ ↦ supNorm F * lipConst g * l)
            (fun m ↦ (continuous_rsPairingTraj hF
              (isBoundedLip_convBump d₀ (hδ_pos m) hg).1.isLip hl.le).aestronglyMeasurable)
            (integrable_const _)
            (fun m ↦ Eventually.of_forall fun w ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_rsPairingTraj_le hF
                (isBoundedLip_convBump d₀ (hδ_pos m) hg).1.isLip hl.le w).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hgm_lip m) (supNorm_nonneg F)) hl.le))
            (Eventually.of_forall fun w ↦ by
              simp_rw [rsPairingTraj_apply]
              exact tendsto_riemannStieltjesIntegral_of_tendsto_uniform
                (L_F := lipConst F) (K := lipConst g)
                (fun t₁ _ t₂ _ ↦ (abs_sub_le_lipConst_mul_dist hF.isLip _ _).trans
                  (mul_le_mul_of_nonneg_left (dist_evalFin_le d₀ t₁ t₂ w) (lipConst_nonneg F)))
                (Eventually.of_forall fun m t₁ _ t₂ _ ↦
                  ((abs_sub_le_lipConst_mul_dist
                    (isBoundedLip_convBump d₀ (hδ_pos m) hg).1.isLip _ _).trans
                    (mul_le_mul_of_nonneg_left (dist_evalFin_le d₀ t₁ t₂ w)
                      (lipConst_nonneg _))).trans
                    (mul_le_mul_of_nonneg_right (hgm_lip m) (abs_nonneg _)))
                (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
                  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((lipConst g + 1) / ε)
                  refine eventually_atTop.mpr ⟨N, fun m hm t _ ↦ ?_⟩
                  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
                  have hN_le : (N : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hm
                  rw [Real.dist_eq, abs_sub_comm]
                  have hbd := abs_convBump_sub_le d₀ (hδ_pos m) hg (evalFin d₀ t w)
                  have hlt : (lipConst g + 1) * (1 / ((m : ℝ) + 1)) < ε := by
                    rw [mul_one_div, div_lt_iff₀ hm_pos]
                    nlinarith [(div_lt_iff₀ hε).mp hN_gt]
                  exact (hbd.trans (mul_le_mul_of_nonneg_right (by linarith)
                    (by dsimp [δ_m]; positivity))).trans_lt hlt))
      exact tendsto_nhds_unique (htend_lhs.congr h_eq_m) htend_rhs
  obtain ⟨μ₀, hμ₀⟩ := S₀.exists_massDominatingMeasure
  have := hμ₀.1
  have h_eq_R : ∀ R : ℕ,
      S₀ ⟨fun y ↦ radialTent (R : ℝ) y * F₀ y,
          (isBoundedLip_radialTent (R : ℝ)).1.mul hF₀, g₀, hg₀.isLip⟩ =
        (1 / l) * ∫ w, rsPairingTraj d₀ (fun y ↦ radialTent (R : ℝ) y * F₀ y) g₀ l w ∂ηHat :=
    fun R ↦ by
      let F_R : (Fin d₀ → ℝ) → ℝ := fun y ↦ radialTent (R : ℝ) y * F₀ y
      have hF_R : IsBoundedLip F_R := (isBoundedLip_radialTent (R : ℝ)).1.mul hF₀
      let R_big : ℝ := (R : ℝ) + 3 * l + 3
      let g_R : (Fin d₀ → ℝ) → ℝ := fun y ↦ radialTent R_big y * g₀ y
      have hg_R : IsBoundedLip g_R := (isBoundedLip_radialTent R_big).1.mul hg₀
      have hg_R_cs : HasCompactSupport g_R := (hasCompactSupport_radialTent R_big).mul_right
      have h1 := h_cs F_R g_R hF_R hg_R hg_R_cs
      have hS_loc : S₀ ⟨F_R, hF_R, g_R, hg_R.isLip⟩ = S₀ ⟨F_R, hF_R, g₀, hg₀.isLip⟩ := by
        have hloc : S₀ ⟨F_R, hF_R, fun y ↦ g_R y - g₀ y, hg_R.isLip.sub hg₀.isLip⟩ = 0 :=
          S₀.locality _ 0 fun y hy ↦ by
            have hy_lt : ‖y‖ < (R : ℝ) + 1 := by
              by_contra hge
              exact hy
                (by dsimp [F_R]; rw [radialTent_eq_zero_of_le_norm (not_lt.mp hge), zero_mul])
            dsimp only [g_R]
            rw [radialTent_eq_one_of_norm_le (by dsimp [R_big]; linarith), one_mul, sub_self]
        have hadd := S₀.map_add_right F_R hF_R (fun y ↦ g_R y - g₀ y) g₀
          (hg_R.isLip.sub hg₀.isLip) hg₀.isLip
        rw [hloc, zero_add] at hadd
        have hform : (⟨F_R, hF_R, g_R, hg_R.isLip⟩ : MetricForm1 (Fin d₀ → ℝ)) =
            ⟨F_R, hF_R, fun y ↦ (g_R y - g₀ y) + g₀ y,
              (hg_R.isLip.sub hg₀.isLip).add hg₀.isLip⟩ :=
          MetricForm1.ext rfl (funext fun y ↦ by dsimp only; ring)
        exact (congrArg S₀ hform).trans hadd
      have hrs_loc : ∀ w : CoordLipTrajectory,
          rsPairingTraj d₀ F_R g_R l w = rsPairingTraj d₀ F_R g₀ l w := fun w ↦ by
        rw [rsPairingTraj_apply, rsPairingTraj_apply]
        by_cases hw : ‖evalFin d₀ 0 w‖ ≤ (R : ℝ) + 2 * l + 2
        · refine riemannStieltjesIntegral_congr (fun _ _ ↦ rfl) fun t ht ↦ ?_
          have hwt : ‖evalFin d₀ t w‖ ≤ R_big := by
            have hd_wt : dist (evalFin d₀ t w) (evalFin d₀ 0 w) ≤ l :=
              (dist_evalFin_le d₀ t 0 w).trans
                (by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2)
            have htri := norm_le_norm_add_dist (evalFin d₀ t w) (evalFin d₀ 0 w)
            dsimp only [R_big]; linarith
          dsimp only [g_R]
          rw [radialTent_eq_one_of_norm_le hwt, one_mul]
        · have hzero_t : ∀ t ∈ Icc 0 l, F_R (evalFin d₀ t w) = 0 := fun t ht ↦ by
            have hd_wt : dist (evalFin d₀ t w) (evalFin d₀ 0 w) ≤ l :=
              (dist_evalFin_le d₀ t 0 w).trans
                (by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2)
            have htri : ‖evalFin d₀ 0 w‖ ≤ ‖evalFin d₀ t w‖ +
                dist (evalFin d₀ t w) (evalFin d₀ 0 w) := by
              simpa [dist_comm] using norm_le_norm_add_dist (evalFin d₀ 0 w) (evalFin d₀ t w)
            have hnorm_ge : (R : ℝ) + 1 ≤ ‖evalFin d₀ t w‖ := by linarith
            dsimp only [F_R]
            rw [radialTent_eq_zero_of_le_norm hnorm_ge, zero_mul]
          rw [riemannStieltjesIntegral_congr (f₂ := fun _ ↦ 0) (g₂ := fun t ↦ g_R (evalFin d₀ t w))
              hzero_t (fun _ _ ↦ rfl),
            riemannStieltjesIntegral_congr (f₂ := fun _ ↦ 0) (g₂ := fun t ↦ g₀ (evalFin d₀ t w))
              hzero_t (fun _ _ ↦ rfl),
            riemannStieltjesIntegral_zero_left, riemannStieltjesIntegral_zero_left]
      rw [hS_loc] at h1
      simp_rw [hrs_loc] at h1
      exact h1
  have htend_lhs : Tendsto (fun R : ℕ ↦
      S₀ ⟨fun y ↦ radialTent (R : ℝ) y * F₀ y,
        (isBoundedLip_radialTent (R : ℝ)).1.mul hF₀, g₀, hg₀.isLip⟩)
      atTop (𝓝 (S₀ ⟨F₀, hF₀, g₀, hg₀.isLip⟩)) := by
    have h_int_zero : Tendsto (fun R : ℕ ↦ ∫ y, |radialTent (R : ℝ) y * F₀ y - F₀ y| ∂μ₀)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : Fin d₀ → ℝ, (0 : ℝ) ∂μ₀ by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ supNorm F₀)
        (fun R ↦ (((isBoundedLip_radialTent (R : ℝ)).1.mul hF₀).sub
          hF₀).continuous.abs.aestronglyMeasurable)
        (integrable_const _)
        (fun R ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_abs,
            show radialTent (R : ℝ) y * F₀ y - F₀ y = (radialTent (R : ℝ) y - 1) * F₀ y by ring,
            abs_mul]
          have hrt : |radialTent (R : ℝ) y - 1| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [radialTent_nonneg (R : ℝ) y],
              by linarith [radialTent_le_one (R : ℝ) y]⟩
          exact (mul_le_of_le_one_left (abs_nonneg _) hrt).trans (hF₀.abs_le_supNorm _))
        (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
          ⟨⌈‖y‖⌉₊, fun R hR ↦ by
            have hyR : ‖y‖ ≤ (R : ℝ) := (Nat.le_ceil ‖y‖).trans (Nat.cast_le.mpr hR)
            simp [radialTent_eq_one_of_norm_le hyR]⟩))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun R ↦ ?_) ((h_int_zero.const_mul (lipConst g₀)).trans_eq (by simp)))
    rw [Real.norm_eq_abs,
      ← S₀.map_sub_left ((isBoundedLip_radialTent (R : ℝ)).1.mul hF₀) hF₀ hg₀.isLip]
    let diffForm : MetricForm1 (Fin d₀ → ℝ) :=
      ⟨fun x ↦ radialTent (R : ℝ) x * F₀ x - F₀ x,
        ((isBoundedLip_radialTent (R : ℝ)).1.mul hF₀).sub hF₀, g₀, hg₀.isLip⟩
    exact hμ₀.2 diffForm
  have htend_rhs : Tendsto (fun R : ℕ ↦
      (1 / l) * ∫ w, rsPairingTraj d₀ (fun y ↦ radialTent (R : ℝ) y * F₀ y) g₀ l w ∂ηHat)
      atTop (𝓝 ((1 / l) * ∫ w, rsPairingTraj d₀ F₀ g₀ l w ∂ηHat)) := by
    refine Tendsto.const_mul (1 / l) <|
      tendsto_integral_of_dominated_convergence
        (fun _ ↦ supNorm F₀ * lipConst g₀ * l)
        (fun R ↦ (continuous_rsPairingTraj ((isBoundedLip_radialTent (R : ℝ)).1.mul hF₀)
          hg₀.isLip hl.le).aestronglyMeasurable)
        (integrable_const _)
        (fun R ↦ Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_rsPairingTraj_le ((isBoundedLip_radialTent (R : ℝ)).1.mul hF₀)
            hg₀.isLip hl.le w).trans ?_
          have hsup_le : supNorm (fun y ↦ radialTent (R : ℝ) y * F₀ y) ≤ supNorm F₀ :=
            supNorm_le (supNorm_nonneg F₀) fun y ↦ by
              rw [abs_mul, abs_of_nonneg (radialTent_nonneg _ _)]
              exact (mul_le_of_le_one_left (abs_nonneg _) (radialTent_le_one _ _)).trans
                (hF₀.abs_le_supNorm _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsup_le (lipConst_nonneg g₀)) hl.le)
        (Eventually.of_forall fun w ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
          ⟨⌈‖evalFin d₀ 0 w‖ + l⌉₊, fun R hR ↦ by
            dsimp only
            rw [rsPairingTraj_apply, rsPairingTraj_apply]
            refine (riemannStieltjesIntegral_congr (fun t ht ↦ ?_) (fun _ _ ↦ rfl)).symm
            have hwt : ‖evalFin d₀ t w‖ ≤ (R : ℝ) := by
              have hd_wt : dist (evalFin d₀ t w) (evalFin d₀ 0 w) ≤ l :=
                (dist_evalFin_le d₀ t 0 w).trans
                  (by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2)
              have htri := norm_le_norm_add_dist (evalFin d₀ t w) (evalFin d₀ 0 w)
              have hceil : ‖evalFin d₀ 0 w‖ + l ≤ (R : ℝ) :=
                (Nat.le_ceil _).trans (Nat.cast_le.mpr hR)
              linarith
            rw [radialTent_eq_one_of_norm_le hwt, one_mul]⟩))
  exact tendsto_nhds_unique (htend_lhs.congr h_eq_R) htend_rhs

/-! ### Diagonal Prokhorov extraction of the shift-invariant trajectory measure -/

private lemma exists_nat_measure_gt_lt {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] {f : X → ℝ} (hf : Measurable f) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r : ℕ, m.real {x | (r : ℝ) < |f x|} ≤ τ := by
  let A : ℕ → Set X := fun r ↦ {x | (r : ℝ) < |f x|}
  have hA_meas : ∀ r, MeasurableSet (A r) :=
    fun r ↦ measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hA_anti : Antitone A := fun r₁ r₂ hr x hx ↦ by
    change (r₁ : ℝ) < |f x|
    change (r₂ : ℝ) < |f x| at hx
    exact lt_of_le_of_lt (Nat.cast_le.mpr hr) hx
  have hA_inter : (⋂ r : ℕ, A r) = ∅ := by
    ext x
    simp only [mem_iInter, A, mem_ofPred, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge |f x|
  have htend_enn : Tendsto (fun r : ℕ ↦ m (A r)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun r ↦ (hA_meas r).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top m (A 0)⟩
    rwa [hA_inter, measure_empty] at h
  have htend_real : Tendsto (fun r : ℕ ↦ m.real (A r)) atTop (𝓝 0) := by
    simpa only [Measure.real_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
  obtain ⟨r, hr⟩ := Metric.tendsto_atTop.mp htend_real τ hτ
  refine ⟨r, ?_⟩
  have hlt := hr r le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
  exact hlt.le

private def coordTailRamp {d : ℕ} (r : ℝ) (i : Fin d) (y : Fin d → ℝ) : ℝ :=
  min 1 (max 0 (|y i| - r))

private lemma isBoundedLip_coordTailRamp {d : ℕ} (r : ℝ) (i : Fin d) :
    IsBoundedLip (coordTailRamp r i) ∧
      (∀ y, 0 ≤ coordTailRamp r i y) ∧
      lipConst (coordTailRamp r i) ≤ 1 ∧
      supNorm (coordTailRamp r i) ≤ 1 := by
  have hnn : ∀ y, 0 ≤ coordTailRamp r i y := fun y ↦ le_min zero_le_one (le_max_left 0 _)
  have hle1 : ∀ y, coordTailRamp r i y ≤ 1 := fun y ↦ min_le_left 1 _
  have hlip : ∀ x y : Fin d → ℝ, |coordTailRamp r i x - coordTailRamp r i y| ≤ 1 * dist x y :=
    fun x y ↦ by
      rw [one_mul]
      dsimp only [coordTailRamp]
      refine (abs_min_one_max_zero_sub_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right]
      exact (abs_abs_sub_abs_le_abs_sub (x i) (y i)).trans
        (Real.dist_eq (x i) (y i) ▸ dist_le_pi_dist x y i)
  have hsup : ∀ y : Fin d → ℝ, |coordTailRamp r i y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hnn y)]; exact hle1 y
  exact ⟨⟨⟨1, zero_le_one, hlip⟩, 1, zero_le_one, hsup⟩, hnn,
    lipConst_le zero_le_one hlip, supNorm_le zero_le_one hsup⟩

/-- **Diagonal Prokhorov extraction of a shift-invariant trajectory measure**:
for any boundaryless $1$-current $T \in \mathcal{M}_1(E)$ on a nonempty separable metric space $E$,
there exists a finite Borel measure $\hat{\eta}$ on `CoordLipTrajectory` with total mass at most
$\mathbb{M}(T)$, invariant under all real time translations, dominating finite-dimensional
Kuratowski marginals, and representing every finite-dimensional pushforward $(P_{d_0})_\# T$ in
normalized Riemann-Stieltjes pairing. -/
theorem MetricCurrent1.exists_limitTrajectoryMeasure
    {E : Type u} [MetricSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E]
    (T : MetricCurrent1 E) (hT : T.IsBoundaryless) :
    ∃ ηHat : Measure CoordLipTrajectory,
      IsFiniteMeasure ηHat ∧
      ηHat.real univ ≤ T.totalMass ∧
      (∀ s : ℝ, Measure.map (shiftTraj s) ηHat = ηHat) ∧
      (∀ (t : ℝ) (d : ℕ), 0 < d →
        ∀ (μ : Measure E), IsMassDominatingMeasure1 T μ →
          ∀ (ψ : (Fin d → ℝ) → ℝ), IsBoundedLip ψ → (∀ y, 0 ≤ ψ y) →
            ∫ w, ψ (evalFin d t w) ∂ηHat ≤ ∫ x, ψ (kuratowskiFin E d x) ∂μ) ∧
      (∀ (d₀ : ℕ), 0 < d₀ →
        ∀ (F g : (Fin d₀ → ℝ) → ℝ) (hF : IsBoundedLip F) (hg : IsBoundedLip g) (l : ℝ),
          0 < l →
          (T.map (kuratowskiFin E d₀) (dist_kuratowskiFin_le E d₀)) ⟨F, hF, g, hg.isLip⟩ =
            (1 / l) * ∫ w, rsPairingTraj d₀ F g l w ∂ηHat) := by
  obtain ⟨μ_star, hμ_star⟩ := T.exists_massDominatingMeasure
  have := hμ_star.1
  let dSeq : ℕ → ℕ := fun n ↦ n + 1
  let SSeq : ∀ n, MetricCurrent1 (Fin (dSeq n) → ℝ) :=
    fun n ↦ T.map (kuratowskiFin E (dSeq n)) (dist_kuratowskiFin_le E (dSeq n))
  let μ0Seq : ∀ n, Measure (Fin (dSeq n) → ℝ) :=
    fun n ↦ Measure.map (kuratowskiFin E (dSeq n)) μ_star
  have hμ0_dom : ∀ n, IsMassDominatingMeasure1 (SSeq n) (μ0Seq n) := fun n ↦ by
    have hfn : ((SSeq n : MetricCurrent1 (Fin (dSeq n) → ℝ)) : MetricForm1 _ → ℝ) =
        fun ω ↦ T (ω.comap _ (dist_kuratowskiFin_le E (dSeq n))) :=
      funext (T.map_apply _ _)
    rw [hfn]
    exact T.isMassDominatingMeasure1_map (dist_kuratowskiFin_le E (dSeq n)) hμ_star
  have hμ0_univ : ∀ n, (μ0Seq n).real univ = μ_star.real univ := fun n ↦ by
    dsimp only [μ0Seq]
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply (continuous_kuratowskiFin E (dSeq n)).measurable MeasurableSet.univ,
      preimage_univ]
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
  let ηSeq : ℕ → ℝ := fun n ↦
    1 / (((n : ℝ) + 1) * (Real.log (2 * (dSeq n : ℝ)) + 1) * (μ_star.real univ + 1))
  have hlog_nn : ∀ n, 0 ≤ Real.log (2 * (dSeq n : ℝ)) := fun n ↦ by
    have hd1 : (1 : ℝ) ≤ (dSeq n : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact Real.log_nonneg (by linarith)
  have hη_pos : ∀ n, 0 < ηSeq n := fun n ↦ by
    have := hlog_nn n; dsimp [ηSeq]; positivity
  have hη_prod_le : ∀ n,
      ηSeq n * Real.log (2 * (dSeq n : ℝ)) * ((μ0Seq n).real univ + 1) ≤ εSeq n := fun n ↦ by
    rw [hμ0_univ n]
    have h1 : 0 < (n : ℝ) + 1 := by positivity
    have h2 : 0 < Real.log (2 * (dSeq n : ℝ)) + 1 := by linarith [hlog_nn n]
    have h3 : 0 < μ_star.real univ + 1 := by positivity
    dsimp only [ηSeq, εSeq]
    have h_eq : 1 / (((n : ℝ) + 1) * (Real.log (2 * (dSeq n : ℝ)) + 1) *
        (μ_star.real univ + 1)) * Real.log (2 * (dSeq n : ℝ)) * (μ_star.real univ + 1) =
        (Real.log (2 * (dSeq n : ℝ)) / (Real.log (2 * (dSeq n : ℝ)) + 1)) *
          (1 / ((n : ℝ) + 1)) := by
      field_simp [h1.ne', h2.ne', h3.ne']
    rw [h_eq]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one h2).mpr (by linarith))
  have hex_n : ∀ n : ℕ, _ := fun n ↦
    (SSeq n).exists_mollifiedFlowApprox (Nat.succ_pos n)
      (hT.map (kuratowskiFin E (dSeq n)) (dist_kuratowskiFin_le E (dSeq n)))
      (hμ0_dom n) (hε_pos n) (hη_pos n)
  let νSeq : ∀ n, Measure (Fin (dSeq n) → ℝ) := fun n ↦ (hex_n n).choose
  let ΨSeq : ∀ n, (Fin (dSeq n) → ℝ) → ℝ → (Fin (dSeq n) → ℝ) :=
    fun n ↦ (hex_n n).choose_spec.choose
  have hν_fin : ∀ n, IsFiniteMeasure (νSeq n) := fun n ↦ (hex_n n).choose_spec.choose_spec.1
  have hΨ_cont : ∀ n, Continuous (fun p : (Fin (dSeq n) → ℝ) × ℝ ↦ ΨSeq n p.1 p.2) :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.2.1
  have hΨ_zero : ∀ n x, ΨSeq n x 0 = x := fun n ↦ (hex_n n).choose_spec.choose_spec.2.2.1
  have hΨ_add : ∀ n x t s, ΨSeq n x (t + s) = ΨSeq n (ΨSeq n x t) s :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.2.2.2.1
  have hΨ_lip : ∀ n x t₁ t₂, dist (ΨSeq n x t₁) (ΨSeq n x t₂) ≤ |t₁ - t₂| :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.2.2.2.2.1
  have hν_inv : ∀ n t, Measure.map (fun x ↦ ΨSeq n x t) (νSeq n) = νSeq n :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.2.2.2.2.2.1
  have hν_mass : ∀ n, (νSeq n).real univ ≤ T.totalMass + εSeq n := fun n ↦
    ((hex_n n).choose_spec.choose_spec.2.2.2.2.2.2.1).trans
      (add_le_add (T.totalMass_map_le _ _) (hη_prod_le n))
  have hν_dom : ∀ n (μ : Measure (Fin (dSeq n) → ℝ)), IsMassDominatingMeasure1 (SSeq n) μ →
      ∀ (ψ : (Fin (dSeq n) → ℝ) → ℝ), IsBoundedLip ψ → (∀ x, 0 ≤ ψ x) →
        ∫ x, ψ x ∂(νSeq n) ≤ ∫ y, ψ y ∂μ + εSeq n * lipConst ψ * μ.real univ +
          ηSeq n * Real.log (2 * (dSeq n : ℝ)) * supNorm ψ * ((μ0Seq n).real univ + 1) :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.2.2.2.2.2.2.2.1
  have hν_rs : ∀ n (F g : (Fin (dSeq n) → ℝ) → ℝ) (hF : IsBoundedLip F)
      (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (l : ℝ), 0 < l →
      |(1 / l) * (∫ x, riemannStieltjesIntegral (fun t ↦ F (ΨSeq n x t))
          (fun t ↦ g (ΨSeq n x t)) 0 l ∂(νSeq n)) -
        (SSeq n) ⟨F, hF, g, (isBoundedLip_of_contDiff_hasCompactSupport
          (hg.of_le one_le_two) hgc).isLip⟩| ≤
        εSeq n * (∑ j : Fin (dSeq n), lipConst (fun y ↦ F y * fderiv ℝ g y (Pi.single j 1))) *
          (μ0Seq n).real univ :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.2.2.2.2.2.2.2.2
  let embedSeq : ∀ n, (Fin (dSeq n) → ℝ) → CoordLipTrajectory :=
    fun n ↦ (embedFlow_evalFin (hΨ_lip n)).choose
  have hembed_cont : ∀ n, Continuous (embedSeq n) :=
    fun n ↦ (embedFlow_evalFin (hΨ_lip n)).choose_spec.1 (hΨ_cont n)
  have hembed_eval : ∀ n x k t,
      evalCoord k t (embedSeq n x) = if hk : k < dSeq n then ΨSeq n x t ⟨k, hk⟩ else 0 :=
    fun n ↦ (embedFlow_evalFin (hΨ_lip n)).choose_spec.2
  let σ : ℕ → Measure CoordLipTrajectory := fun n ↦ Measure.map (embedSeq n) (νSeq n)
  have hσ_fin : ∀ n, IsFiniteMeasure (σ n) := fun n ↦ by
    have := hν_fin n
    exact Measure.isFiniteMeasure_map (νSeq n) (embedSeq n)
  let C_mass : ℝ≥0 := Real.toNNReal (T.totalMass + 1)
  have hσ_mass_real : ∀ n, (σ n).real univ ≤ T.totalMass + εSeq n := fun n ↦ by
    have := hν_fin n
    dsimp only [σ]
    rw [Measure.real_def, Measure.map_apply (hembed_cont n).measurable MeasurableSet.univ,
      preimage_univ, ← Measure.real_def]
    exact hν_mass n
  have hσ_mass : ∀ n, σ n univ ≤ (C_mass : ℝ≥0∞) := fun n ↦ by
    have := hσ_fin n
    have hε1 : εSeq n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hle : (σ n).real univ ≤ (C_mass : ℝ) := by
      rw [Real.coe_toNNReal _ (add_nonneg T.totalMass_nonneg zero_le_one)]
      linarith [hσ_mass_real n]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (σ n) univ), ← Measure.real_def,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  have hσ_shift : ∀ n (s : ℝ), Measure.map (shiftTraj s) (σ n) = σ n := fun n s ↦ by
    have hcomp_eq : shiftTraj s ∘ embedSeq n = embedSeq n ∘ (fun x ↦ ΨSeq n x s) := by
      ext x : 1
      refine Subtype.ext (funext fun ⟨k, q⟩ ↦ ?_)
      rw [Function.comp_apply, Function.comp_apply, shiftTraj_coe_apply,
        ← evalCoord_coe_rat k q (embedSeq n (ΨSeq n x s)),
        hembed_eval n x k ((q : ℝ) + s), hembed_eval n (ΨSeq n x s) k (q : ℝ)]
      split_ifs with hk
      · rw [add_comm (q : ℝ) s, hΨ_add n x s (q : ℝ)]
      · rfl
    calc Measure.map (shiftTraj s) (σ n)
        = Measure.map (shiftTraj s ∘ embedSeq n) (νSeq n) :=
          Measure.map_map (continuous_shiftTraj s).measurable (hembed_cont n).measurable
      _ = Measure.map (embedSeq n ∘ (fun x ↦ ΨSeq n x s)) (νSeq n) := by rw [hcomp_eq]
      _ = Measure.map (embedSeq n) (Measure.map (fun x ↦ ΨSeq n x s) (νSeq n)) :=
          (Measure.map_map (hembed_cont n).measurable
            ((hΨ_cont n).comp (continuous_id.prodMk continuous_const)).measurable).symm
      _ = σ n := by rw [hν_inv n s]
  have hTight : IsTightMeasureSet (Set.range σ) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro δ_enn hδ_enn
    by_cases htop : δ_enn = ⊤
    · exact ⟨trajBox (fun _ ↦ 0), isCompact_trajBox _, fun _ _ ↦ htop ▸ le_top⟩
    have hδ_pos : 0 < δ_enn.toReal := ENNReal.toReal_pos hδ_enn.ne' htop
    let δ : ℝ := δ_enn.toReal
    have hex_R : ∀ k : ℕ, ∃ R_k : ℝ, 0 ≤ R_k ∧
        ∀ n : ℕ, (σ n).real {w | R_k < |w.1 (k, 0)|} ≤ δ / 2 / (2 : ℝ) ^ k := fun k ↦ by
      let δ_k : ℝ := δ / 2 / (2 : ℝ) ^ k
      have hδk_pos : 0 < δ_k := by dsimp [δ_k]; positivity
      obtain ⟨r_star, hr_star⟩ := exists_nat_measure_gt_lt μ_star
        (continuous_kuratowskiCoord E k).measurable (half_pos hδk_pos)
      obtain ⟨N_k, hNk_gt⟩ := exists_nat_gt ((μ_star.real univ + 1) / (δ_k / 2))
      have hex_fin : ∀ n : ℕ, ∃ r : ℕ,
          (σ n).real {w : CoordLipTrajectory | (r : ℝ) < |w.1 (k, 0)|} ≤ δ_k := fun n ↦ by
        have := hσ_fin n
        exact exists_nat_measure_gt_lt (σ n)
          ((continuous_apply (k, 0)).comp continuous_subtype_val).measurable hδk_pos
      let r_fin : ℕ → ℕ := fun n ↦ (hex_fin n).choose
      let R_nat : ℕ := r_star + 1 + (Finset.range N_k).sup r_fin
      refine ⟨(R_nat : ℝ), Nat.cast_nonneg R_nat, fun n ↦ ?_⟩
      have := hσ_fin n
      have := hν_fin n
      by_cases hn : n < N_k
      · have hle_r : (r_fin n : ℝ) ≤ (R_nat : ℝ) := by
          exact_mod_cast le_trans (Finset.le_sup (f := r_fin) (Finset.mem_range.mpr hn))
            (Nat.le_add_left _ _)
        exact (measureReal_mono (fun w hw ↦ lt_of_le_of_lt hle_r hw)
          (measure_ne_top (σ n) _)).trans (hex_fin n).choose_spec
      · have hn_ge : N_k ≤ n := not_lt.mp hn
        by_cases hk_lt : k < dSeq n
        · let ik : Fin (dSeq n) := ⟨k, hk_lt⟩
          let ψ_ramp := coordTailRamp (r_star : ℝ) ik
          obtain ⟨hψ_bl, hψ_nn, hψ_lip, hψ_sup⟩ := isBoundedLip_coordTailRamp (r_star : ℝ) ik
          have hpre_sub : (embedSeq n) ⁻¹' {w : CoordLipTrajectory | (R_nat : ℝ) < |w.1 (k, 0)|} ⊆
              {y : Fin (dSeq n) → ℝ | (r_star : ℝ) + 1 ≤ |y ik|} := fun y hy ↦ by
            have hy_eq : (embedSeq n y).1 (k, 0) = y ik := by
              rw [← evalCoord_coe_rat k 0, Rat.cast_zero, hembed_eval n y k 0]
              simp only [hk_lt, ↓reduceDIte]
              exact congrArg (fun z ↦ z ik) (hΨ_zero n y)
            rw [mem_preimage, mem_ofPred, hy_eq] at hy
            have hR_ge : (r_star : ℝ) + 1 ≤ (R_nat : ℝ) := by
              exact_mod_cast Nat.le_add_right (r_star + 1) _
            exact hR_ge.trans hy.le
          have hmeas_w : MeasurableSet {w : CoordLipTrajectory | (R_nat : ℝ) < |w.1 (k, 0)|} :=
            measurableSet_lt measurable_const
              (continuous_abs.measurable.comp
                ((continuous_apply (k, 0)).comp continuous_subtype_val).measurable)
          have hmeas_y : MeasurableSet {y : Fin (dSeq n) → ℝ | (r_star : ℝ) + 1 ≤ |y ik|} :=
            measurableSet_le measurable_const
              (continuous_abs.measurable.comp (continuous_apply ik).measurable)
          have h1 : (σ n).real {w | (R_nat : ℝ) < |w.1 (k, 0)|} ≤ ∫ y, ψ_ramp y ∂(νSeq n) := by
            have hmap_r : (σ n).real {w | (R_nat : ℝ) < |w.1 (k, 0)|} =
                (νSeq n).real ((embedSeq n) ⁻¹' {w | (R_nat : ℝ) < |w.1 (k, 0)|}) := by
              dsimp only [σ]
              rw [Measure.real_def, Measure.real_def,
                Measure.map_apply (hembed_cont n).measurable hmeas_w]
            rw [hmap_r]
            refine (measureReal_mono hpre_sub (measure_ne_top (νSeq n) _)).trans ?_
            have hind_eq : (νSeq n).real {y | (r_star : ℝ) + 1 ≤ |y ik|} =
                ∫ y, ({y : Fin (dSeq n) → ℝ | (r_star : ℝ) + 1 ≤ |y ik|}.indicator
                  (fun _ ↦ (1 : ℝ)) y) ∂(νSeq n) := by
              rw [integral_indicator hmeas_y, setIntegral_const, smul_eq_mul, mul_one]
            rw [hind_eq]
            refine integral_mono ((integrable_const 1).indicator hmeas_y)
              (Integrable.of_bound hψ_bl.continuous.aestronglyMeasurable 1
                (Eventually.of_forall fun y ↦ by
                  rw [Real.norm_eq_abs]; exact (hψ_bl.abs_le_supNorm y).trans hψ_sup))
              fun y ↦ ?_
            by_cases hy : (r_star : ℝ) + 1 ≤ |y ik|
            · rw [Set.indicator_of_mem hy]
              dsimp only [ψ_ramp, coordTailRamp]
              rw [max_eq_right (by linarith), min_eq_left (by linarith)]
            · rw [Set.indicator_of_notMem hy]; exact hψ_nn y
          have h2 := hν_dom n (μ0Seq n) (hμ0_dom n) ψ_ramp hψ_bl hψ_nn
          have h3 : ∫ y, ψ_ramp y ∂(μ0Seq n) ≤ δ_k / 2 := by
            have hmeas_x : MeasurableSet {x : E | (r_star : ℝ) < |kuratowskiCoord E k x|} :=
              measurableSet_lt measurable_const
                (continuous_abs.measurable.comp (continuous_kuratowskiCoord E k).measurable)
            rw [integral_map (continuous_kuratowskiFin E (dSeq n)).measurable.aemeasurable
              hψ_bl.continuous.aestronglyMeasurable]
            have hind_le : ∫ x, ψ_ramp (kuratowskiFin E (dSeq n) x) ∂μ_star ≤
                ∫ x, ({x : E | (r_star : ℝ) < |kuratowskiCoord E k x|}.indicator
                  (fun _ ↦ (1 : ℝ)) x) ∂μ_star := by
              refine integral_mono
                (Integrable.of_bound
                  (hψ_bl.continuous.comp (continuous_kuratowskiFin E (dSeq n))).aestronglyMeasurable
                  1 (Eventually.of_forall fun x ↦ by
                    rw [Real.norm_eq_abs]; exact (hψ_bl.abs_le_supNorm _).trans hψ_sup))
                ((integrable_const 1).indicator hmeas_x) fun x ↦ ?_
              dsimp only [ψ_ramp, coordTailRamp, ik]
              rw [kuratowskiFin_apply]
              by_cases hx : (r_star : ℝ) < |kuratowskiCoord E k x|
              · rw [Set.indicator_of_mem hx]; exact min_le_left 1 _
              · rw [Set.indicator_of_notMem hx, max_eq_left (by linarith), min_eq_right zero_le_one]
            rw [integral_indicator hmeas_x, setIntegral_const, smul_eq_mul, mul_one] at hind_le
            exact hind_le.trans hr_star
          have h4 : εSeq n * lipConst ψ_ramp * (μ0Seq n).real univ +
              ηSeq n * Real.log (2 * (dSeq n : ℝ)) * supNorm ψ_ramp *
                ((μ0Seq n).real univ + 1) ≤ δ_k / 2 := by
            rw [hμ0_univ n]
            have ht1 : εSeq n * lipConst ψ_ramp * μ_star.real univ ≤
                εSeq n * μ_star.real univ := by
              have : εSeq n * lipConst ψ_ramp ≤ εSeq n * 1 :=
                mul_le_mul_of_nonneg_left hψ_lip (hε_pos n).le
              rw [mul_one] at this
              exact mul_le_mul_of_nonneg_right this ENNReal.toReal_nonneg
            have ht2 : ηSeq n * Real.log (2 * (dSeq n : ℝ)) * supNorm ψ_ramp *
                (μ_star.real univ + 1) ≤ εSeq n := by
              have hsup_mul : ηSeq n * Real.log (2 * (dSeq n : ℝ)) * supNorm ψ_ramp *
                  (μ_star.real univ + 1) ≤
                  ηSeq n * Real.log (2 * (dSeq n : ℝ)) * ((μ0Seq n).real univ + 1) := by
                rw [hμ0_univ n]
                have h_nn : 0 ≤ ηSeq n * Real.log (2 * (dSeq n : ℝ)) * (μ_star.real univ + 1) :=
                  mul_nonneg (mul_nonneg (hη_pos n).le (hlog_nn n)) (by positivity)
                calc ηSeq n * Real.log (2 * (dSeq n : ℝ)) * supNorm ψ_ramp *
                      (μ_star.real univ + 1)
                    = (ηSeq n * Real.log (2 * (dSeq n : ℝ)) * (μ_star.real univ + 1)) *
                        supNorm ψ_ramp := by ring
                  _ ≤ (ηSeq n * Real.log (2 * (dSeq n : ℝ)) * (μ_star.real univ + 1)) * 1 :=
                        mul_le_mul_of_nonneg_left hψ_sup h_nn
                  _ = ηSeq n * Real.log (2 * (dSeq n : ℝ)) * (μ_star.real univ + 1) := mul_one _
              exact hsup_mul.trans (hη_prod_le n)
            have htot_n : εSeq n * μ_star.real univ + εSeq n =
                (μ_star.real univ + 1) / ((n : ℝ) + 1) := by
              dsimp only [εSeq]; ring
            have hn_r : (N_k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
              exact_mod_cast Nat.add_le_add_right hn_ge 1
            have hNk_lt : (μ_star.real univ + 1) / ((N_k : ℝ) + 1) < δ_k / 2 :=
              (div_lt_iff₀ (by positivity)).mpr
                (by nlinarith [(div_lt_iff₀ (half_pos hδk_pos)).mp hNk_gt,
                  show (N_k : ℝ) < (N_k : ℝ) + 1 by linarith])
            have hn_le : (μ_star.real univ + 1) / ((n : ℝ) + 1) ≤
                (μ_star.real univ + 1) / ((N_k : ℝ) + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hn_r
            linarith
          linarith
        · have hempty : (embedSeq n) ⁻¹' {w : CoordLipTrajectory | (R_nat : ℝ) < |w.1 (k, 0)|} =
              ∅ := by
            ext y
            simp only [mem_preimage, mem_ofPred, mem_empty_iff_false, iff_false, not_lt]
            have hy0 : (embedSeq n y).1 (k, 0) = 0 := by
              rw [← evalCoord_coe_rat k 0, Rat.cast_zero, hembed_eval n y k 0]
              simp only [hk_lt, ↓reduceDIte]
            rw [hy0, abs_zero]
            exact Nat.cast_nonneg R_nat
          have hmeas_w : MeasurableSet {w : CoordLipTrajectory | (R_nat : ℝ) < |w.1 (k, 0)|} :=
            measurableSet_lt measurable_const
              (continuous_abs.measurable.comp
                ((continuous_apply (k, 0)).comp continuous_subtype_val).measurable)
          dsimp only [σ]
          rw [Measure.real_def, Measure.map_apply (hembed_cont n).measurable hmeas_w, hempty,
            measure_empty, ENNReal.toReal_zero]
          exact hδk_pos.le
    let R_fn : ℕ → ℝ := fun k ↦ (hex_R k).choose
    refine ⟨trajBox R_fn, isCompact_trajBox R_fn, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := hσ_fin n
    have hcompl_sub : (trajBox R_fn)ᶜ ⊆
        ⋃ k : ℕ, {w : CoordLipTrajectory | R_fn k < |w.1 (k, 0)|} := by
      intro w hw
      rw [mem_compl_iff, mem_trajBox_iff, not_forall] at hw
      obtain ⟨k, hk⟩ := hw
      exact mem_iUnion.mpr ⟨k, not_le.mp hk⟩
    calc σ n (trajBox R_fn)ᶜ
        ≤ σ n (⋃ k : ℕ, {w : CoordLipTrajectory | R_fn k < |w.1 (k, 0)|}) :=
          measure_mono hcompl_sub
      _ ≤ ∑' k : ℕ, σ n {w : CoordLipTrajectory | R_fn k < |w.1 (k, 0)|} :=
          measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ / 2 / (2 : ℝ) ^ k) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top (σ n) _), ← Measure.real_def]
          exact ENNReal.ofReal_le_ofReal ((hex_R k).choose_spec.2 n)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
            (summable_geometric_two' δ), tsum_geometric_two' δ]
      _ = δ_enn := ENNReal.ofReal_toReal htop
  have : TopologicalSpace.PseudoMetrizableSpace CoordLipTrajectory :=
    (Topology.IsInducing.mk (f := (Subtype.val : CoordLipTrajectory → ℕ × ℚ → ℝ))
      rfl).pseudoMetrizableSpace
  obtain ⟨ηHat, φ, hηHat_fin, hφ_mono, _, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit σ C_mass hσ_mass hTight
  have htend_εφ : Tendsto (fun m : ℕ ↦ εSeq (φ m)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have hηHat_mass : ηHat.real univ ≤ T.totalMass := by
    let oneBCF : CoordLipTrajectory →ᵇ ℝ := BoundedContinuousFunction.const _ 1
    have hw1 := hweak oneBCF
    have h_int_eq : ∀ μ : Measure CoordLipTrajectory, [IsFiniteMeasure μ] →
        ∫ w, oneBCF w ∂μ = μ.real univ := fun μ _ ↦ by
      simp [oneBCF]
    rw [h_int_eq ηHat] at hw1
    have h_ub : Tendsto (fun m : ℕ ↦ T.totalMass + εSeq (φ m)) atTop (𝓝 T.totalMass) := by
      simpa using tendsto_const_nhds.add htend_εφ
    refine le_of_tendsto_of_tendsto hw1 h_ub (Eventually.of_forall fun m ↦ ?_)
    have := hσ_fin (φ m)
    dsimp only
    rw [h_int_eq (σ (φ m))]
    exact hσ_mass_real (φ m)
  have hηHat_shift : ∀ s : ℝ, Measure.map (shiftTraj s) ηHat = ηHat := fun s ↦ by
    have : IsFiniteMeasure (Measure.map (shiftTraj s) ηHat) :=
      Measure.isFiniteMeasure_map ηHat (shiftTraj s)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g_bcf ↦ ?_
    let g_shift : CoordLipTrajectory →ᵇ ℝ :=
      g_bcf.compContinuous ⟨shiftTraj s, continuous_shiftTraj s⟩
    have hw_s := hweak g_shift
    have hw_0 := hweak g_bcf
    have h_eq_m : ∀ m : ℕ, ∫ w, g_shift w ∂(σ (φ m)) = ∫ w, g_bcf w ∂(σ (φ m)) := fun m ↦ by
      have hmap := integral_map (continuous_shiftTraj s).measurable.aemeasurable
        g_bcf.continuous.aestronglyMeasurable (μ := σ (φ m))
      rw [hσ_shift (φ m) s] at hmap
      exact hmap.symm
    have hlim_eq : ∫ w, g_shift w ∂ηHat = ∫ w, g_bcf w ∂ηHat :=
      tendsto_nhds_unique (hw_s.congr h_eq_m) hw_0
    rw [integral_map (continuous_shiftTraj s).measurable.aemeasurable
      g_bcf.continuous.aestronglyMeasurable]
    exact hlim_eq
  have hηHat_dom0 : ∀ (d : ℕ), 0 < d →
      ∀ (μ : Measure E), IsMassDominatingMeasure1 T μ →
        ∀ (ψ : (Fin d → ℝ) → ℝ), IsBoundedLip ψ → (∀ y, 0 ≤ ψ y) →
          ∫ w, ψ (evalFin d 0 w) ∂ηHat ≤ ∫ x, ψ (kuratowskiFin E d x) ∂μ :=
    fun d _ μ hμ ψ hψ hψ_nn ↦ by
      have := hμ.1
      let ψ_bcf : CoordLipTrajectory →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun w ↦ ψ (evalFin d 0 w))
          (hψ.continuous.comp ((continuous_evalFin d).comp
            (continuous_const.prodMk continuous_id)))
          (supNorm ψ)
          (fun w ↦ by rw [Real.norm_eq_abs]; exact hψ.abs_le_supNorm _)
      have hw_ψ := hweak ψ_bcf
      let C_err : ℝ := lipConst ψ * μ.real univ + supNorm ψ
      have h_ub : Tendsto (fun m : ℕ ↦
          (∫ x, ψ (kuratowskiFin E d x) ∂μ) + C_err * εSeq (φ m))
          atTop (𝓝 (∫ x, ψ (kuratowskiFin E d x) ∂μ)) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := ∫ x, ψ (kuratowskiFin E d x) ∂μ)).add
            (htend_εφ.const_mul C_err)
      refine le_of_tendsto_of_tendsto hw_ψ h_ub (eventually_atTop.mpr ⟨d, fun m hm ↦ ?_⟩)
      have h_le_d : d ≤ dSeq (φ m) := le_trans hm (Nat.le_succ_of_le (hφ_mono.id_le m))
      let n := φ m
      have := hν_fin n
      have h_int_map : ∫ w, ψ_bcf w ∂(σ n) =
          ∫ y, ψ (projFin h_le_d y) ∂(νSeq n) := by
        dsimp only [σ]
        rw [integral_map (hembed_cont n).measurable.aemeasurable
          ψ_bcf.continuous.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        change ψ (evalFin d 0 (embedSeq n y)) = ψ (projFin h_le_d y)
        congr 1; ext i
        have hi_lt : i.val < dSeq n := i.isLt.trans_le h_le_d
        rw [evalFin_apply, projFin_apply, hembed_eval n y i.val 0]
        simp only [hi_lt, ↓reduceDIte]
        exact congrArg (fun z ↦ z ⟨i.val, hi_lt⟩) (hΨ_zero n y)
      dsimp only
      change ∫ w, ψ_bcf w ∂(σ n) ≤ _
      rw [h_int_map]
      let ψ_n : (Fin (dSeq n) → ℝ) → ℝ := fun y ↦ ψ (projFin h_le_d y)
      have hψ_n : IsBoundedLip ψ_n :=
        ⟨⟨lipConst ψ, lipConst_nonneg ψ, fun x y ↦
          (abs_sub_le_lipConst_mul_dist hψ.isLip _ _).trans
            (mul_le_mul_of_nonneg_left (dist_projFin_le h_le_d x y) (lipConst_nonneg ψ))⟩,
          supNorm ψ, supNorm_nonneg ψ, fun y ↦ hψ.abs_le_supNorm _⟩
      have hlip_n : lipConst ψ_n ≤ lipConst ψ :=
        lipConst_le (lipConst_nonneg ψ) fun x y ↦
          (abs_sub_le_lipConst_mul_dist hψ.isLip _ _).trans
            (mul_le_mul_of_nonneg_left (dist_projFin_le h_le_d x y) (lipConst_nonneg ψ))
      have hsup_n : supNorm ψ_n ≤ supNorm ψ :=
        supNorm_le (supNorm_nonneg ψ) fun y ↦ hψ.abs_le_supNorm _
      let μ_n : Measure (Fin (dSeq n) → ℝ) := Measure.map (kuratowskiFin E (dSeq n)) μ
      have hμ_n_dom : IsMassDominatingMeasure1 (SSeq n) μ_n := by
        have hfn : ((SSeq n : MetricCurrent1 (Fin (dSeq n) → ℝ)) : MetricForm1 _ → ℝ) =
            fun ω ↦ T (ω.comap _ (dist_kuratowskiFin_le E (dSeq n))) :=
          funext (T.map_apply _ _)
        rw [hfn]
        exact T.isMassDominatingMeasure1_map (dist_kuratowskiFin_le E (dSeq n)) hμ
      have hμ_n_univ : μ_n.real univ = μ.real univ := by
        dsimp only [μ_n]
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply (continuous_kuratowskiFin E (dSeq n)).measurable MeasurableSet.univ,
          preimage_univ]
      have hdom_step := hν_dom n μ_n hμ_n_dom ψ_n hψ_n (fun _ ↦ hψ_nn _)
      have h_mu_int : ∫ y, ψ_n y ∂μ_n = ∫ x, ψ (kuratowskiFin E d x) ∂μ := by
        rw [integral_map (continuous_kuratowskiFin E (dSeq n)).measurable.aemeasurable
          hψ_n.continuous.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [ψ_n]
        congr 1; ext i
        rw [projFin_apply, kuratowskiFin_apply, kuratowskiFin_apply]
      rw [h_mu_int, hμ_n_univ] at hdom_step
      have herr1 : εSeq n * lipConst ψ_n * μ.real univ ≤ εSeq n * lipConst ψ * μ.real univ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlip_n (hε_pos n).le) ENNReal.toReal_nonneg
      have herr2 : ηSeq n * Real.log (2 * (dSeq n : ℝ)) * supNorm ψ_n *
          ((μ0Seq n).real univ + 1) ≤ supNorm ψ * εSeq n := by
        calc ηSeq n * Real.log (2 * (dSeq n : ℝ)) * supNorm ψ_n * ((μ0Seq n).real univ + 1)
            = supNorm ψ_n * (ηSeq n * Real.log (2 * (dSeq n : ℝ)) * ((μ0Seq n).real univ + 1)) :=
              by ring
          _ ≤ supNorm ψ * εSeq n :=
              mul_le_mul hsup_n (hη_prod_le n)
                (mul_nonneg (mul_nonneg (hη_pos n).le (hlog_nn n)) (by positivity))
                (supNorm_nonneg ψ)
      dsimp only [C_err]; linarith
  have hηHat_dom : ∀ (t : ℝ) (d : ℕ), 0 < d →
      ∀ (μ : Measure E), IsMassDominatingMeasure1 T μ →
        ∀ (ψ : (Fin d → ℝ) → ℝ), IsBoundedLip ψ → (∀ y, 0 ≤ ψ y) →
          ∫ w, ψ (evalFin d t w) ∂ηHat ≤ ∫ x, ψ (kuratowskiFin E d x) ∂μ :=
    fun t d hd μ hμ ψ hψ hψ_nn ↦ by
      have hshift_eq : ∫ w, ψ (evalFin d t w) ∂ηHat = ∫ w, ψ (evalFin d 0 w) ∂ηHat := by
        have hcont_0 : Continuous (fun w : CoordLipTrajectory ↦ ψ (evalFin d 0 w)) :=
          hψ.continuous.comp ((continuous_evalFin d).comp
            ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))
        have hmap : ∫ w, ψ (evalFin d 0 w) ∂(Measure.map (shiftTraj t) ηHat) =
            ∫ w, ψ (evalFin d 0 (shiftTraj t w)) ∂ηHat :=
          integral_map (continuous_shiftTraj t).measurable.aemeasurable
            hcont_0.aestronglyMeasurable
        rw [hηHat_shift t] at hmap
        refine (integral_congr_ae (Eventually.of_forall fun w ↦ ?_)).trans hmap.symm
        rw [evalFin_shiftTraj, zero_add]
      rw [hshift_eq]
      exact hηHat_dom0 d hd μ hμ ψ hψ hψ_nn
  have hηHat_pair : ∀ (d₀ : ℕ), 0 < d₀ →
      ∀ (F₀ g₀ : (Fin d₀ → ℝ) → ℝ) (hF₀ : IsBoundedLip F₀) (hg₀ : IsBoundedLip g₀) (l : ℝ),
        0 < l →
        (T.map (kuratowskiFin E d₀) (dist_kuratowskiFin_le E d₀)) ⟨F₀, hF₀, g₀, hg₀.isLip⟩ =
          (1 / l) * ∫ w, rsPairingTraj d₀ F₀ g₀ l w ∂ηHat :=
    fun d₀ _ F₀ g₀ hF₀ hg₀ l hl ↦ by
      let S₀ : MetricCurrent1 (Fin d₀ → ℝ) :=
        T.map (kuratowskiFin E d₀) (dist_kuratowskiFin_le E d₀)
      refine pairing_ext_lip_of_contDiff S₀ hl (fun F g hF hg hgc ↦ ?_) F₀ g₀ hF₀ hg₀
      let hg_bl := isBoundedLip_of_contDiff_hasCompactSupport (hg.of_le one_le_two) hgc
      let rs_bcf : CoordLipTrajectory →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (rsPairingTraj d₀ F g l)
          (continuous_rsPairingTraj hF hg_bl.isLip hl.le)
          (supNorm F * lipConst g * l)
          (fun w ↦ by rw [Real.norm_eq_abs]; exact abs_rsPairingTraj_le hF hg_bl.isLip hl.le w)
      have hw_rs := (hweak rs_bcf).const_mul (1 / l)
      let C_fg : ℝ := (∑ i : Fin d₀,
        (lipConst (fun z ↦ F z * fderiv ℝ g z (Pi.single i 1)) +
          supNorm (fun z ↦ F z * fderiv ℝ g z (Pi.single i 1)))) * μ_star.real univ
      have htend_lhs : Tendsto (fun m : ℕ ↦ (1 / l) * ∫ w, rs_bcf w ∂(σ (φ m)))
          atTop (𝓝 (S₀ ⟨F, hF, g, hg_bl.isLip⟩)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_atTop.mpr ⟨d₀, fun m hm ↦ ?_⟩)
          ((htend_εφ.const_mul C_fg).trans_eq (by simp)))
        have h_le_d : d₀ ≤ dSeq (φ m) := le_trans hm (Nat.le_succ_of_le (hφ_mono.id_le m))
        let n := φ m
        have := hν_fin n
        have h_int_map : ∫ w, rs_bcf w ∂(σ n) =
            ∫ x, riemannStieltjesIntegral (fun t ↦ F (projFin h_le_d (ΨSeq n x t)))
              (fun t ↦ g (projFin h_le_d (ΨSeq n x t))) 0 l ∂(νSeq n) := by
          dsimp only [σ]
          rw [integral_map (hembed_cont n).measurable.aemeasurable
            rs_bcf.continuous.aestronglyMeasurable]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          change rsPairingTraj d₀ F g l (embedSeq n x) = _
          rw [rsPairingTraj_apply]
          refine riemannStieltjesIntegral_congr (fun t _ ↦ ?_) (fun t _ ↦ ?_)
          · congr 1; ext i
            have hi_lt : i.val < dSeq n := i.isLt.trans_le h_le_d
            rw [evalFin_apply, projFin_apply, hembed_eval n x i.val t]
            simp only [hi_lt, ↓reduceDIte]
          · congr 1; ext i
            have hi_lt : i.val < dSeq n := i.isLt.trans_le h_le_d
            rw [evalFin_apply, projFin_apply, hembed_eval n x i.val t]
            simp only [hi_lt, ↓reduceDIte]
        have h_map_S : ((SSeq n).map (projFin h_le_d) (dist_projFin_le h_le_d))
            ⟨F, hF, g, hg_bl.isLip⟩ = S₀ ⟨F, hF, g, hg_bl.isLip⟩ := by
          dsimp only [SSeq, S₀]
          rw [MetricCurrent1.map_apply, MetricCurrent1.map_apply, MetricCurrent1.map_apply]
          refine congrArg T (MetricForm1.ext ?_ ?_)
          · rw [MetricForm1.comap_f, MetricForm1.comap_f, MetricForm1.comap_f]
            ext x; dsimp only [Function.comp_apply]
            congr 1; ext i
            rw [projFin_apply, kuratowskiFin_apply, kuratowskiFin_apply]
          · rw [MetricForm1.comap_π, MetricForm1.comap_π, MetricForm1.comap_π]
            ext x; dsimp only [Function.comp_apply]
            congr 1; ext i
            rw [projFin_apply, kuratowskiFin_apply, kuratowskiFin_apply]
        rw [Real.norm_eq_abs, h_int_map, ← h_map_S]
        have hbd := abs_cylinder_rs_sub_eval_le h_le_d (SSeq n) (hμ0_dom n)
          (hΨ_cont n) (hΨ_zero n) (hΨ_lip n) (hε_pos n) (hν_rs n) hF hg hgc hl
        rw [hμ0_univ n] at hbd
        exact hbd.trans_eq (by dsimp [C_fg]; ring)
      simp only [rs_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hw_rs
      exact tendsto_nhds_unique htend_lhs hw_rs
  exact ⟨ηHat, hηHat_fin, hηHat_mass, hηHat_shift, hηHat_dom, hηHat_pair⟩

end

end PaperLib.MeasureTheory
