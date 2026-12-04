module

public import PaperLib.Probability.JumpDirichletHeatKernel.EllipticOscillation
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Canonical Pointwise Representative of the Dirichlet Heat Semigroup

Constructs the canonical Lebesgue-differentiation representative `dirichletSemigroupRep hadm hD t f`
for $t > 0$ on any open Euclidean domain $D \subseteq \mathbb{R}^d$, proves that it equals
`((dirichletSemigroup hadm hD).op t f).1` almost everywhere, satisfies uniform $L^2 \to L^\infty$
pointwise bounds, local Hölder spatial continuity, joint continuity on $(0, \infty) \times D$,
and preserves linearity, positivity, constant bounds, monotonicity, and domain monotonicity.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section SemigroupRep

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Canonical pointwise representative of `((dirichletSemigroup hadm hD).op t f).1` on an open
domain $D \subseteq \mathbb{R}^d$ for $t > 0$, defined as the limit of dyadic closed-ball averages
inside $D$ and $0$ outside $D$ or for $t \le 0$. -/
noncomputable def dirichletSemigroupRep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (t : ℝ) (f : ↥(dirichletL2Submodule d D)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite _ (0 < t ∧ x ∈ D) (Classical.propDecidable _)
    (limUnder atTop (fun k : ℕ ↦
      ⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k),
        (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) y))
    0

lemma dirichletSemigroupRep_eq_zero_of_not_mem (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (t : ℝ) (f : ↥(dirichletL2Submodule d D)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    dirichletSemigroupRep hadm hD t f x = 0 := by
  simp only [dirichletSemigroupRep, hx, and_false, ↓reduceIte]

lemma dirichletSemigroupRep_eq_zero_of_nonpos (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : t ≤ 0) (f : ↥(dirichletL2Submodule d D)) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD t f x = 0 := by
  simp only [dirichletSemigroupRep, not_lt.mpr ht, false_and, ↓reduceIte]

private lemma setAverage_mem_Icc_of_ae {u u_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs_meas : MeasurableSet s)
    (hs_pos : 0 < volume s) (hs_lt : volume s < ⊤)
    (hu_ae : u_fn =ᵐ[volume] u) (hu_int : IntegrableOn u s volume)
    {m M : ℝ} (hmM : ∀ᵐ y ∂volume, y ∈ s → m ≤ u_fn y ∧ u_fn y ≤ M) :
    m ≤ ⨍ y in s, u y ∂volume ∧ ⨍ y in s, u y ∂volume ≤ M := by
  have hreal_pos : 0 < volume.real s := ENNReal.toReal_pos hs_pos.ne' hs_lt.ne
  rw [setAverage_eq, smul_eq_mul]
  have hlo : ∫ y in s, m ∂volume ≤ ∫ y in s, u y ∂volume := by
    refine setIntegral_mono_ae_restrict (integrableOn_const hs_lt.ne) hu_int ?_
    filter_upwards [ae_restrict_mem hs_meas, ae_restrict_of_ae hu_ae,
      ae_restrict_of_ae hmM] with y hys h1 h2
    rw [← h1]
    exact (h2 hys).1
  have hhi : ∫ y in s, u y ∂volume ≤ ∫ y in s, M ∂volume := by
    refine setIntegral_mono_ae_restrict hu_int (integrableOn_const hs_lt.ne) ?_
    filter_upwards [ae_restrict_mem hs_meas, ae_restrict_of_ae hu_ae,
      ae_restrict_of_ae hmM] with y hys h1 h2
    rw [← h1]
    exact (h2 hys).2
  rw [setIntegral_const, smul_eq_mul] at hlo hhi
  constructor
  · calc m = (volume.real s)⁻¹ * (volume.real s * m) := by field_simp [hreal_pos.ne']
      _ ≤ (volume.real s)⁻¹ * ∫ y in s, u y ∂volume :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hreal_pos.le)
  · calc (volume.real s)⁻¹ * ∫ y in s, u y ∂volume
        ≤ (volume.real s)⁻¹ * (volume.real s * M) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hreal_pos.le)
      _ = M := by field_simp [hreal_pos.ne']

/-- Uniform local Hölder oscillation, dyadic-average convergence at every point $x \in D$,
uniform $L^2 \to L^\infty$ bound, and local Hölder bound for `dirichletSemigroupRep`. -/
theorem exists_dirichletSemigroupRep_holder_and_tendsto
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ θ_H ∈ Set.Ioo (0 : ℝ) 1, ∃ C_osc > 0, ∃ C_inf > 0,
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
        {t : ℝ}, 0 < t → ∀ (f : ↥(dirichletL2Submodule d D)),
        let u_lp := (((dirichletSemigroup hadm hD).op t f).1 :
          EuclideanSpace ℝ (Fin d) → ℝ)
        let M_u : ℝ := C_inf * jumpUltraL1L2 β α d t * ‖f‖
        let M_g : ℝ := C_inf * jumpUltraL1L2 β α d (t / 2) * (t / 2)⁻¹ * ‖f‖
        (∀ x ∈ D, Tendsto (fun k : ℕ ↦
            ⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k), u_lp y)
            atTop (nhds (dirichletSemigroupRep hadm hD t f x))) ∧
        (∀ x, |dirichletSemigroupRep hadm hD t f x| ≤ M_u) ∧
        (∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R₀ : ℝ}, 0 < R₀ → Metric.ball x₀ R₀ ⊆ D →
          ∀ {r : ℝ}, 0 < r → r ≤ R₀ → ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
            |dirichletSemigroupRep hadm hD t f x - dirichletSemigroupRep hadm hD t f y| ≤
              C_osc * (r / R₀) ^ θ_H * (M_u + stableLikeScale β α R₀ * M_g)) := by
  obtain ⟨θ_H, hθH, C_H, hCH, hosc⟩ := exists_elliptic_holder_oscillation hadm
  obtain ⟨C_inf, hCinf, hweak⟩ := exists_dirichletSemigroup_isEllipticWeakSol hadm
  refine ⟨θ_H, hθH, C_H, hCH, C_inf, hCinf, fun {D} hD {t} ht f ↦ ?_⟩
  dsimp only
  obtain ⟨u_fn, g_fn, hu_ae, hu_zero, _, hsol⟩ := hweak hD ht f
  let u_lp : EuclideanSpace ℝ (Fin d) → ℝ :=
    (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ)
  let M_u : ℝ := C_inf * jumpUltraL1L2 β α d t * ‖f‖
  let M_g : ℝ := C_inf * jumpUltraL1L2 β α d (t / 2) * (t / 2)⁻¹ * ‖f‖
  have hu_loc : LocallyIntegrable u_lp volume :=
    (Lp.memLp ((dirichletSemigroup hadm hD).op t f).1).locallyIntegrable one_le_two
  have havg_bounds : ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R₀ : ℝ},
      0 < R₀ → Metric.ball x₀ R₀ ⊆ D →
      ∀ {r : ℝ}, 0 < r → r ≤ R₀ →
      ∃ m M : ℝ, m ≤ M ∧
        M - m ≤ C_H * (r / R₀) ^ θ_H * (M_u + stableLikeScale β α R₀ * M_g) ∧
        ∀ x ∈ Metric.ball x₀ r,
          ∀ᶠ k in atTop,
            m ≤ (⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k), u_lp y) ∧
            (⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k), u_lp y) ≤ M := by
    intro x₀ R₀ hR₀ hball r hr hrR
    obtain ⟨m, M, hmM, hdiff, hae⟩ := hosc hsol hR₀ hball hr hrR
    refine ⟨m, M, hmM, hdiff, fun x hx ↦ ?_⟩
    have hdx : 0 < r - dist x x₀ := sub_pos.mpr (Metric.mem_ball.mp hx)
    have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hpow_lim.eventually (gt_mem_nhds hdx)] with k hk
    have hcb_sub : Metric.closedBall x ((1 / 2 : ℝ) ^ k) ⊆ Metric.ball x₀ r := fun z hz ↦ by
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith [dist_triangle z x x₀]
    have hcb_pos : 0 < volume (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) :=
      Metric.measure_closedBall_pos volume x (pow_pos (by norm_num) k)
    have hcb_lt : volume (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) < ⊤ :=
      Metric.isBounded_closedBall.measure_lt_top
    have hcb_int : IntegrableOn u_lp (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) volume :=
      hu_loc.integrableOn_isCompact (isCompact_closedBall x ((1 / 2 : ℝ) ^ k))
    exact setAverage_mem_Icc_of_ae measurableSet_closedBall hcb_pos hcb_lt hu_ae hcb_int
      (hae.mono fun y hy hys ↦ hy (hcb_sub hys))
  have hconv : ∀ x ∈ D,
      Tendsto (fun k : ℕ ↦ ⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k), u_lp y)
        atTop (nhds (dirichletSemigroupRep hadm hD t f x)) := fun x hx ↦ by
    obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hD x hx
    let seq : ℕ → ℝ := fun k ↦ ⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k), u_lp y
    have hcauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let K_val : ℝ := C_H * (M_u + stableLikeScale β α R₀ * M_g) + 1
      have hK_pos : 0 < K_val := by
        have hMu := hsol.M_u_nonneg; have hMg := hsol.M_g_nonneg
        have hΦ := stableLikeScale_nonneg β α R₀
        dsimp only [K_val]; positivity
      have hratio_lim : Tendsto (fun r : ℝ ↦ (r / R₀) ^ θ_H) (nhdsWithin 0 (Ioi 0))
          (nhds 0) := by
        have hdiv : Tendsto (fun r : ℝ ↦ r / R₀) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          simpa using
            ((tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).div_const R₀).mono_left
              nhdsWithin_le_nhds
        have hrp := (Real.continuous_rpow_const (le_of_lt hθH.1)).tendsto 0
        rw [Real.zero_rpow hθH.1.ne'] at hrp
        exact hrp.comp hdiv
      have hr_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), (r / R₀) ^ θ_H < ε / K_val :=
        hratio_lim.eventually (gt_mem_nhds (div_pos hε hK_pos))
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp hr_ev
      let r : ℝ := min (δ / 2) R₀
      have hr_pos : 0 < r := lt_min (half_pos hδ) hR₀
      have hr_le : r ≤ R₀ := min_le_right _ _
      have hpow_lt : (r / R₀) ^ θ_H < ε / K_val := by
        refine hδ_lt ⟨Metric.mem_ball.mpr ?_, hr_pos⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      obtain ⟨m, M, _, hdiff, hev⟩ := havg_bounds hR₀ hball hr_pos hr_le
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hev x (Metric.mem_ball_self hr_pos))
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      obtain ⟨hjm, hjM⟩ := hN j hj
      obtain ⟨hkm, hkM⟩ := hN k hk
      rw [Real.dist_eq]
      have habs : |seq j - seq k| ≤ M - m := abs_le.mpr ⟨by linarith, by linarith⟩
      refine habs.trans_lt (hdiff.trans_lt ?_)
      have hlt : C_H * (r / R₀) ^ θ_H * (M_u + stableLikeScale β α R₀ * M_g) <
          (ε / K_val) * K_val := by
        have hsum_nn : 0 ≤ M_u + stableLikeScale β α R₀ * M_g := by
          have := hsol.M_u_nonneg; have := hsol.M_g_nonneg
          have := stableLikeScale_nonneg β α R₀; positivity
        calc C_H * (r / R₀) ^ θ_H * (M_u + stableLikeScale β α R₀ * M_g)
            = (r / R₀) ^ θ_H * (C_H * (M_u + stableLikeScale β α R₀ * M_g)) := by ring
          _ ≤ (r / R₀) ^ θ_H * K_val :=
              mul_le_mul_of_nonneg_left (by dsimp only [K_val]; linarith)
                (Real.rpow_nonneg (div_nonneg hr_pos.le hR₀.le) _)
          _ < (ε / K_val) * K_val := mul_lt_mul_of_pos_right hpow_lt hK_pos
      simpa only [div_mul_cancel₀ _ hK_pos.ne'] using hlt
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hrep_eq : dirichletSemigroupRep hadm hD t f x = L := by
      simp only [dirichletSemigroupRep, ht, hx, and_self, ↓reduceIte]
      exact hL.limUnder_eq
    rwa [hrep_eq]
  refine ⟨hconv, fun x ↦ ?_, fun {x₀ R₀} hR₀ hball {r} hr hrR x hx y hy ↦ ?_⟩
  · by_cases hxD : x ∈ D
    · have hpow_lim : ∀ k : ℕ, |⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k), u_lp y| ≤ M_u :=
        fun k ↦ by
        have hcb_pos : 0 < volume (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) :=
          Metric.measure_closedBall_pos volume x (pow_pos (by norm_num) k)
        have hcb_lt : volume (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) < ⊤ :=
          Metric.isBounded_closedBall.measure_lt_top
        have hcb_int : IntegrableOn u_lp (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) volume :=
          hu_loc.integrableOn_isCompact (isCompact_closedBall x ((1 / 2 : ℝ) ^ k))
        have hIcc := setAverage_mem_Icc_of_ae measurableSet_closedBall hcb_pos hcb_lt hu_ae hcb_int
          (ae_of_all _ fun y _ ↦ abs_le.mp (hsol.u_bound y))
        exact abs_le.mpr hIcc
      exact le_of_tendsto ((continuous_abs.tendsto _).comp (hconv x hxD))
        (Eventually.of_forall hpow_lim)
    · rw [dirichletSemigroupRep_eq_zero_of_not_mem hadm hD t f hxD, abs_zero]
      exact hsol.M_u_nonneg
  · obtain ⟨m, M, _, hdiff, hev⟩ := havg_bounds hR₀ hball hr hrR
    have hxD : x ∈ D := hball (Metric.ball_subset_ball hrR hx)
    have hyD : y ∈ D := hball (Metric.ball_subset_ball hrR hy)
    have hev_xy := (hev x hx).and (hev y hy)
    have hdiff_lim : Tendsto (fun k : ℕ ↦
        |(⨍ z in Metric.closedBall x ((1 / 2 : ℝ) ^ k), u_lp z) -
         (⨍ z in Metric.closedBall y ((1 / 2 : ℝ) ^ k), u_lp z)|)
        atTop (nhds |dirichletSemigroupRep hadm hD t f x - dirichletSemigroupRep hadm hD t f y|) :=
      ((hconv x hxD).sub (hconv y hyD)).abs
    have hle_diff : |dirichletSemigroupRep hadm hD t f x -
        dirichletSemigroupRep hadm hD t f y| ≤ M - m := by
      refine le_of_tendsto hdiff_lim ?_
      filter_upwards [hev_xy] with k ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact hle_diff.trans hdiff

/-- Pointwise a.e. equality `dirichletSemigroupRep hadm hD t f =ᵐ ((T_t^D f).1 : ...)`. -/
theorem dirichletSemigroupRep_ae_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (f : ↥(dirichletL2Submodule d D)) :
    dirichletSemigroupRep hadm hD t f =ᵐ[volume]
      (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  obtain ⟨_, _, _, _, _, _, hmain⟩ := exists_dirichletSemigroupRep_holder_and_tendsto hadm
  have hconv := (hmain hD ht f).1
  let u_lp : EuclideanSpace ℝ (Fin d) → ℝ :=
    (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hu_loc : LocallyIntegrable u_lp volume :=
    (Lp.memLp ((dirichletSemigroup hadm hD).op t f).1).locallyIntegrable one_le_two
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hu_loc 1
  have hu_zero : ∀ᵐ x ∂volume, x ∉ D → u_lp x = 0 :=
    (mem_dirichletL2Submodule_iff d D).mp ((dirichletSemigroup hadm hD).op t f).2
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun k ↦ pow_pos (by norm_num) k⟩
  filter_upwards [hleb, hu_zero] with x hx_leb hx0
  by_cases hxD : x ∈ D
  · have hmem : ∀ᶠ k : ℕ in atTop,
        x ∈ Metric.closedBall x (1 * ((1 / 2 : ℝ) ^ k)) :=
      Eventually.of_forall fun k ↦ by
        rw [one_mul, Metric.mem_closedBall, dist_self]; exact pow_nonneg (by norm_num) k
    have h1 := hx_leb (fun _ ↦ x) (fun k ↦ (1 / 2 : ℝ) ^ k) hpow_lim hmem
    exact tendsto_nhds_unique (hconv x hxD) h1
  · dsimp only [u_lp] at hx0
    rw [dirichletSemigroupRep_eq_zero_of_not_mem hadm hD t f hxD, hx0 hxD]

/-- Uniform pointwise $L^2 \to L^\infty$ bound for `dirichletSemigroupRep`. -/
theorem exists_dirichletSemigroupRep_abs_le (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_inf > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
      {t : ℝ}, 0 < t → ∀ (f : ↥(dirichletL2Submodule d D)) (x : EuclideanSpace ℝ (Fin d)),
        |dirichletSemigroupRep hadm hD t f x| ≤ C_inf * jumpUltraL1L2 β α d t * ‖f‖ := by
  obtain ⟨_, _, _, _, C_inf, hCinf, hmain⟩ := exists_dirichletSemigroupRep_holder_and_tendsto hadm
  exact ⟨C_inf, hCinf, fun {D} hD {t} ht f x ↦ (hmain hD ht f).2.1 x⟩

/-- Spatial continuity of `dirichletSemigroupRep hadm hD t f` on $D$ for every $t > 0$. -/
theorem continuousOn_dirichletSemigroupRep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (f : ↥(dirichletL2Submodule d D)) :
    ContinuousOn (dirichletSemigroupRep hadm hD t f) D := by
  obtain ⟨θ_H, hθH, C_osc, _, C_inf, _, hmain⟩ :=
    exists_dirichletSemigroupRep_holder_and_tendsto hadm
  have hprop := hmain hD ht f
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  let M_u : ℝ := C_inf * jumpUltraL1L2 β α d t * ‖f‖
  let M_g : ℝ := C_inf * jumpUltraL1L2 β α d (t / 2) * (t / 2)⁻¹ * ‖f‖
  let K_osc : ℝ := C_osc * (M_u + stableLikeScale β α R₀ * M_g) + 1
  have hK_pos : 0 < K_osc := by
    have hMu : 0 ≤ M_u := mul_nonneg (mul_nonneg (by positivity)
      (jumpUltraL1L2_nonneg β α d ht.le)) (norm_nonneg f)
    have hMg : 0 ≤ M_g := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (jumpUltraL1L2_nonneg β α d (half_pos ht).le)) (inv_nonneg.mpr (half_pos ht).le))
      (norm_nonneg f)
    have hΦ := stableLikeScale_nonneg β α R₀
    have hCosc : 0 < C_osc := by linarith
    dsimp only [K_osc]; positivity
  have hratio_lim : Tendsto (fun r : ℝ ↦ (r / R₀) ^ θ_H) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hdiv : Tendsto (fun r : ℝ ↦ r / R₀) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using
        ((tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).div_const R₀).mono_left
          nhdsWithin_le_nhds
    have hrp := (Real.continuous_rpow_const hθH.1.le).tendsto 0
    rw [Real.zero_rpow hθH.1.ne'] at hrp
    exact hrp.comp hdiv
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp
    (hratio_lim.eventually (gt_mem_nhds (div_pos hε hK_pos)))
  let r : ℝ := min (δ / 2) R₀
  have hr_pos : 0 < r := lt_min (half_pos hδ) hR₀
  have hr_le : r ≤ R₀ := min_le_right _ _
  have hpow_lt : (r / R₀) ^ θ_H < ε / K_osc := by
    refine hδ_lt ⟨Metric.mem_ball.mpr ?_, hr_pos⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨r, hr_pos, fun x _ hx ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd := hprop.2.2 hR₀ hball hr_pos hr_le x hx x₀ (Metric.mem_ball_self hr_pos)
  refine hbd.trans_lt ?_
  have hsum_nn : 0 ≤ M_u + stableLikeScale β α R₀ * M_g := by
    have hMu : 0 ≤ M_u := mul_nonneg (mul_nonneg (by positivity)
      (jumpUltraL1L2_nonneg β α d ht.le)) (norm_nonneg f)
    have hMg : 0 ≤ M_g := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (jumpUltraL1L2_nonneg β α d (half_pos ht).le)) (inv_nonneg.mpr (half_pos ht).le))
      (norm_nonneg f)
    have hΦ := stableLikeScale_nonneg β α R₀
    positivity
  calc C_osc * (r / R₀) ^ θ_H * (M_u + stableLikeScale β α R₀ * M_g)
      = (r / R₀) ^ θ_H * (C_osc * (M_u + stableLikeScale β α R₀ * M_g)) := by ring
    _ ≤ (r / R₀) ^ θ_H * K_osc :=
        mul_le_mul_of_nonneg_left (by dsimp only [K_osc]; linarith)
          (Real.rpow_nonneg (div_nonneg hr_pos.le hR₀.le) _)
    _ < (ε / K_osc) * K_osc := mul_lt_mul_of_pos_right hpow_lt hK_pos
    _ = ε := div_mul_cancel₀ _ hK_pos.ne'

/-- Additivity of `dirichletSemigroupRep` in $f$. -/
lemma dirichletSemigroupRep_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (f g : ↥(dirichletL2Submodule d D)) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD t (f + g) x =
      dirichletSemigroupRep hadm hD t f x + dirichletSemigroupRep hadm hD t g x := by
  by_cases hxD : x ∈ D
  · obtain ⟨_, _, _, _, _, _, hmain⟩ := exists_dirichletSemigroupRep_holder_and_tendsto hadm
    have h1 := (hmain hD ht f).1 x hxD
    have h2 := (hmain hD ht g).1 x hxD
    have h3 := (hmain hD ht (f + g)).1 x hxD
    have hadd_ev : (fun k : ℕ ↦ ⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k),
          (((dirichletSemigroup hadm hD).op t (f + g)).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) y) =
        fun k : ℕ ↦ (⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k),
            (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) y) +
          (⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k),
            (((dirichletSemigroup hadm hD).op t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) y) := by
      ext k
      have hif : IntegrableOn (((dirichletSemigroup hadm hD).op t f).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) volume :=
        ((Lp.memLp _).locallyIntegrable one_le_two).integrableOn_isCompact
          (isCompact_closedBall x ((1 / 2 : ℝ) ^ k))
      have hig : IntegrableOn (((dirichletSemigroup hadm hD).op t g).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) volume :=
        ((Lp.memLp _).locallyIntegrable one_le_two).integrableOn_isCompact
          (isCompact_closedBall x ((1 / 2 : ℝ) ^ k))
      have hae : (((dirichletSemigroup hadm hD).op t (f + g)).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          fun y ↦ (((dirichletSemigroup hadm hD).op t f).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) y +
            (((dirichletSemigroup hadm hD).op t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) y := by
        rw [map_add]
        exact Lp.coeFn_add ((dirichletSemigroup hadm hD).op t f).1
          ((dirichletSemigroup hadm hD).op t g).1
      rw [setAverage_congr_fun measurableSet_closedBall (hae.mono fun y hy _ ↦ hy)]
      exact average_add hif hig
    rw [hadd_ev] at h3
    exact tendsto_nhds_unique h3 (h1.add h2)
  · simp [dirichletSemigroupRep_eq_zero_of_not_mem, hxD]

/-- Scalar homogeneity of `dirichletSemigroupRep` in $f$. -/
lemma dirichletSemigroupRep_smul (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (c : ℝ) (f : ↥(dirichletL2Submodule d D))
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD t (c • f) x =
      c * dirichletSemigroupRep hadm hD t f x := by
  by_cases hxD : x ∈ D
  · obtain ⟨_, _, _, _, _, _, hmain⟩ := exists_dirichletSemigroupRep_holder_and_tendsto hadm
    have h1 := (hmain hD ht f).1 x hxD
    have h2 := (hmain hD ht (c • f)).1 x hxD
    have hsmul_ev : (fun k : ℕ ↦ ⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k),
          (((dirichletSemigroup hadm hD).op t (c • f)).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) y) =
        fun k : ℕ ↦ c * (⨍ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k),
            (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) y) := by
      ext k
      have hae : (((dirichletSemigroup hadm hD).op t (c • f)).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          fun y ↦ c • (((dirichletSemigroup hadm hD).op t f).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) y := by
        rw [map_smul]
        exact Lp.coeFn_smul c ((dirichletSemigroup hadm hD).op t f).1
      rw [setAverage_congr_fun measurableSet_closedBall (hae.mono fun y hy _ ↦ hy),
        setAverage_eq, setAverage_eq, integral_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsmul_ev] at h2
    exact tendsto_nhds_unique h2 (h1.const_mul c)
  · simp [dirichletSemigroupRep_eq_zero_of_not_mem, hxD]

/-- Subtraction of `dirichletSemigroupRep` in $f$. -/
lemma dirichletSemigroupRep_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (f g : ↥(dirichletL2Submodule d D)) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD t (f - g) x =
      dirichletSemigroupRep hadm hD t f x - dirichletSemigroupRep hadm hD t g x := by
  rw [sub_eq_add_neg, show -g = (-1 : ℝ) • g by simp,
    dirichletSemigroupRep_add hadm hD ht, dirichletSemigroupRep_smul hadm hD ht]
  ring

/-- Nonnegativity of `dirichletSemigroupRep` for a.e. nonnegative $f$. -/
lemma dirichletSemigroupRep_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) {f : ↥(dirichletL2Submodule d D)}
    (hf : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dirichletSemigroupRep hadm hD t f x := by
  by_cases hxD : x ∈ D
  · obtain ⟨_, _, _, _, _, _, hmain⟩ := exists_dirichletSemigroupRep_holder_and_tendsto hadm
    have hconv := (hmain hD ht f).1 x hxD
    have hnn := dirichletSemigroup_nonneg hadm hD ht.le hf
    refine ge_of_tendsto hconv (Eventually.of_forall fun k ↦ ?_)
    rw [setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
    exact setIntegral_nonneg_of_ae hnn
  · rw [dirichletSemigroupRep_eq_zero_of_not_mem hadm hD t f hxD]

/-- Pointwise upper bound $P_t^D f(x) \le c$ when $f \le c$ a.e. ($c \ge 0$). -/
lemma dirichletSemigroupRep_le_const (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) {f : ↥(dirichletL2Submodule d D)}
    (hf : (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD t f x ≤ c := by
  by_cases hxD : x ∈ D
  · obtain ⟨_, _, _, _, _, _, hmain⟩ := exists_dirichletSemigroupRep_holder_and_tendsto hadm
    have hconv := (hmain hD ht f).1 x hxD
    have hle := dirichletSemigroup_le_const hadm hD ht.le hc hf
    refine le_of_tendsto hconv (Eventually.of_forall fun k ↦ ?_)
    have hcb_pos : 0 < volume (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) :=
      Metric.measure_closedBall_pos volume x (pow_pos (by norm_num) k)
    have hcb_lt : volume (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) < ⊤ :=
      Metric.isBounded_closedBall.measure_lt_top
    have hreal_pos : 0 < volume.real (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) :=
      ENNReal.toReal_pos hcb_pos.ne' hcb_lt.ne
    have hcb_int : IntegrableOn (((dirichletSemigroup hadm hD).op t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) volume :=
      ((Lp.memLp _).locallyIntegrable one_le_two).integrableOn_isCompact
        (isCompact_closedBall x ((1 / 2 : ℝ) ^ k))
    have hint_le : ∫ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k),
        (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) y ≤
        ∫ _ in Metric.closedBall x ((1 / 2 : ℝ) ^ k), c :=
      setIntegral_mono_ae hcb_int (integrableOn_const hcb_lt.ne) hle
    rw [setIntegral_const, smul_eq_mul] at hint_le
    rw [setAverage_eq, smul_eq_mul]
    calc (volume.real (Metric.closedBall x ((1 / 2 : ℝ) ^ k)))⁻¹ *
          ∫ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k),
            (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) y
        ≤ (volume.real (Metric.closedBall x ((1 / 2 : ℝ) ^ k)))⁻¹ *
            (volume.real (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) * c) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hreal_pos.le)
      _ = c := by field_simp [hreal_pos.ne']
  · rw [dirichletSemigroupRep_eq_zero_of_not_mem hadm hD t f hxD]; exact hc

/-- Monotonicity of `dirichletSemigroupRep` in $f$. -/
lemma dirichletSemigroupRep_mono (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) {f₁ f₂ : ↥(dirichletL2Submodule d D)}
    (hle : (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f₂.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD t f₁ x ≤ dirichletSemigroupRep hadm hD t f₂ x := by
  have hdiff : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((f₂ - f₁).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [Lp.coeFn_sub f₂.1 f₁.1, hle] with y hsub hy
    change 0 ≤ ((f₂.1 - f₁.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) y
    rw [hsub, Pi.sub_apply]; exact sub_nonneg.mpr hy
  have hnn := dirichletSemigroupRep_nonneg hadm hD ht hdiff x
  rw [dirichletSemigroupRep_sub hadm hD ht] at hnn
  linarith

/-- Domain monotonicity of `dirichletSemigroupRep`. -/
lemma dirichletSemigroupRep_mono_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {t : ℝ} (ht : 0 < t)
    {f₁ : ↥(dirichletL2Submodule d D₁)} {f₂ : ↥(dirichletL2Submodule d D₂)}
    (hf₂_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f₂.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hle : (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f₂.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD₁ t f₁ x ≤ dirichletSemigroupRep hadm hD₂ t f₂ x := by
  by_cases hxD₁ : x ∈ D₁
  · obtain ⟨_, _, _, _, _, _, hmain⟩ := exists_dirichletSemigroupRep_holder_and_tendsto hadm
    have h1 := (hmain hD₁ ht f₁).1 x hxD₁
    have h2 := (hmain hD₂ ht f₂).1 x (hsub hxD₁)
    have hle_op := dirichletSemigroup_mono_domain hadm hD₁ hD₂ hsub ht.le hf₂_nn hle
    refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ ?_)
    have hcb_int₁ : IntegrableOn (((dirichletSemigroup hadm hD₁).op t f₁).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) volume :=
      ((Lp.memLp _).locallyIntegrable one_le_two).integrableOn_isCompact
        (isCompact_closedBall x ((1 / 2 : ℝ) ^ k))
    have hcb_int₂ : IntegrableOn (((dirichletSemigroup hadm hD₂).op t f₂).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) (Metric.closedBall x ((1 / 2 : ℝ) ^ k)) volume :=
      ((Lp.memLp _).locallyIntegrable one_le_two).integrableOn_isCompact
        (isCompact_closedBall x ((1 / 2 : ℝ) ^ k))
    dsimp only
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_ae hcb_int₁ hcb_int₂ hle_op)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  · rw [dirichletSemigroupRep_eq_zero_of_not_mem hadm hD₁ t f₁ hxD₁]
    exact dirichletSemigroupRep_nonneg hadm hD₂ ht hf₂_nn x

/-- Semigroup property for `dirichletSemigroupRep`: $P_{s+t}^D f(x) = P_s^D (T_t^D f)(x)$. -/
lemma dirichletSemigroupRep_chapman (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (f : ↥(dirichletL2Submodule d D))
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD (s + t) f x =
      dirichletSemigroupRep hadm hD s ((dirichletSemigroup hadm hD).op t f) x := by
  have hst : 0 < s + t := add_pos_of_pos_of_nonneg hs ht
  by_cases hxD : x ∈ D <;>
    simp only [dirichletSemigroupRep, hst, hs, hxD, and_self, and_false, ↓reduceIte,
      (dirichletSemigroup hadm hD).op_add_apply hs.le ht]

/-- Joint continuity of $(t, x) \mapsto \mathrm{dirichletSemigroupRep}\,(t, f, x)$ on
$(0, \infty) \times D$. -/
theorem continuousOn_prod_dirichletSemigroupRep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (f : ↥(dirichletL2Submodule d D)) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      dirichletSemigroupRep hadm hD q.1 f q.2) (Ioi 0 ×ˢ D) := by
  obtain ⟨C_inf, hCinf, hbd⟩ := exists_dirichletSemigroupRep_abs_le hadm
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  have ht02 : 0 < t₀ / 2 := half_pos ht₀
  have hcont_x : ContinuousWithinAt
      (dirichletSemigroupRep hadm hD t₀ f) D x₀ :=
    continuousOn_dirichletSemigroupRep hadm hD ht₀ f x₀ hx₀
  have hcont_t : ContinuousAt
      (fun t : ℝ ↦ (dirichletSemigroup hadm hD).op (t - t₀ / 2) f) t₀ := by
    have horb := (dirichletSemigroup hadm hD).continuousOn_orbit f (t₀ / 2) ht02.le
    have hsub_t : Tendsto (fun t : ℝ ↦ t - t₀ / 2) (nhds t₀) (nhds (t₀ / 2)) := by
      have h := (continuous_sub_right (t₀ / 2)).tendsto t₀
      rwa [show t₀ - t₀ / 2 = t₀ / 2 by ring] at h
    have hmem : ∀ᶠ t in nhds t₀, t - t₀ / 2 ∈ Ici (0 : ℝ) := by
      filter_upwards [lt_mem_nhds (half_lt_self ht₀)] with t ht
      change 0 ≤ t - t₀ / 2; linarith
    have hev : Tendsto (fun t : ℝ ↦ t - t₀ / 2) (nhds t₀) (nhdsWithin (t₀ / 2) (Ici 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub_t, hmem⟩
    have hrew : (dirichletSemigroup hadm hD).op (t₀ - t₀ / 2) f =
        (dirichletSemigroup hadm hD).op (t₀ / 2) f := by
      rw [show t₀ - t₀ / 2 = t₀ / 2 by ring]
    rw [ContinuousAt, hrew]
    exact horb.tendsto.comp hev
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont_x (ε / 2) (half_pos hε)
  let K_t : ℝ := C_inf * jumpUltraL1L2 β α d (t₀ / 2) + 1
  have hK_pos : 0 < K_t := by
    have := jumpUltraL1L2_nonneg β α d ht02.le; dsimp only [K_t]; positivity
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hcont_t
    ((ε / 2) / K_t) (div_pos (half_pos hε) hK_pos)
  refine ⟨min (t₀ / 2) (min δ₁ δ₂), lt_min ht02 (lt_min hδ₁ hδ₂), fun ⟨t, x⟩ ⟨_, hxD⟩ hdist ↦ ?_⟩
  have hdt : |t - t₀| < min (t₀ / 2) (min δ₁ δ₂) := by
    simpa only [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hdist).1
  have hdx : dist x x₀ < min (t₀ / 2) (min δ₁ δ₂) := by
    simpa only [Prod.dist_eq] using (max_lt_iff.mp hdist).2
  have hdt0 : |t - t₀| < t₀ / 2 := hdt.trans_le (min_le_left _ _)
  have ht_pos : 0 < t := by linarith [(abs_lt.mp hdt0).1]
  have ht_sub_nn : 0 ≤ t - t₀ / 2 := by linarith [(abs_lt.mp hdt0).1]
  have ht_split : t = t₀ / 2 + (t - t₀ / 2) := by ring
  have hrep_split : dirichletSemigroupRep hadm hD t f x =
      dirichletSemigroupRep hadm hD (t₀ / 2)
        ((dirichletSemigroup hadm hD).op (t - t₀ / 2) f) x := by
    conv_lhs => rw [ht_split]
    exact dirichletSemigroupRep_chapman hadm hD ht02 ht_sub_nn f x
  have hrep0_split : dirichletSemigroupRep hadm hD t₀ f x =
      dirichletSemigroupRep hadm hD (t₀ / 2)
        ((dirichletSemigroup hadm hD).op (t₀ / 2) f) x := by
    conv_lhs => rw [show t₀ = t₀ / 2 + t₀ / 2 by ring]
    exact dirichletSemigroupRep_chapman hadm hD ht02 ht02.le f x
  have hterm1 : |dirichletSemigroupRep hadm hD t f x - dirichletSemigroupRep hadm hD t₀ f x| <
      ε / 2 := by
    rw [hrep_split, hrep0_split, ← dirichletSemigroupRep_sub hadm hD ht02]
    have hbd1 := hbd hD ht02
      ((dirichletSemigroup hadm hD).op (t - t₀ / 2) f -
        (dirichletSemigroup hadm hD).op (t₀ / 2) f) x
    have hnorm : ‖(dirichletSemigroup hadm hD).op (t - t₀ / 2) f -
        (dirichletSemigroup hadm hD).op (t₀ / 2) f‖ < (ε / 2) / K_t := by
      have hd2 := hδ₂_bd (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [dist_eq_norm, show t₀ - t₀ / 2 = t₀ / 2 by ring] at hd2
      exact hd2
    refine hbd1.trans_lt ?_
    have h1 : C_inf * jumpUltraL1L2 β α d (t₀ / 2) < K_t := by dsimp only [K_t]; linarith
    have h2 : (C_inf * jumpUltraL1L2 β α d (t₀ / 2)) *
        ‖(dirichletSemigroup hadm hD).op (t - t₀ / 2) f -
          (dirichletSemigroup hadm hD).op (t₀ / 2) f‖ <
        K_t * ((ε / 2) / K_t) := by
      have hnn1 : 0 ≤ C_inf * jumpUltraL1L2 β α d (t₀ / 2) :=
        mul_nonneg hCinf.le (jumpUltraL1L2_nonneg β α d ht02.le)
      exact mul_lt_mul' h1.le hnorm (norm_nonneg _) hK_pos
    simpa only [mul_div_cancel₀ _ hK_pos.ne'] using h2
  have hterm2 : |dirichletSemigroupRep hadm hD t₀ f x - dirichletSemigroupRep hadm hD t₀ f x₀| <
      ε / 2 := by
    have := hδ₁_bd hxD (hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq] at this
  rw [Real.dist_eq]
  calc |dirichletSemigroupRep hadm hD t f x - dirichletSemigroupRep hadm hD t₀ f x₀|
      = |(dirichletSemigroupRep hadm hD t f x - dirichletSemigroupRep hadm hD t₀ f x) +
          (dirichletSemigroupRep hadm hD t₀ f x - dirichletSemigroupRep hadm hD t₀ f x₀)| := by
        ring_nf
    _ ≤ |dirichletSemigroupRep hadm hD t f x - dirichletSemigroupRep hadm hD t₀ f x| +
        |dirichletSemigroupRep hadm hD t₀ f x - dirichletSemigroupRep hadm hD t₀ f x₀| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

end SemigroupRep

end ProbabilityTheory
