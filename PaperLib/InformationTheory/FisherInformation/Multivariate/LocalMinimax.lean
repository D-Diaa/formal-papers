module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.VanTrees
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Local Asymptotic Minimax Lower Bounds over Kullback–Leibler Neighborhoods

This module derives the Hájek–Le Cam / Gill–Levit / Duchi–Ruan local asymptotic minimax lower bound
for Hilbert-space parameter functionals over shrinking Kullback–Leibler balls from the
finite-sample multivariate Van Trees inequality (`van_trees_product_linearTilt`):

- `localMinimaxKLRisk`: worst-case `N`-scaled quadratic risk over shrinking Kullback–Leibler
  neighborhoods `{P : klDiv P P₀ ≤ ENNReal.ofReal (c / N)}`, valued in `EReal` via the extended
  Lebesgue integral so estimators with infinite second moment evaluate to `⊤` rather than `0`.
- `local_asymptotic_minimax_linearTilt_le`: local asymptotic minimax lower bound along a bounded
  zero-mean linear tilt direction `Δ`.
- `local_asymptotic_minimax_influence_le`: general `L²(P₀)` influence-function local asymptotic
  minimax lower bound `∫ ‖ψ ω‖ ^ 2 ∂P₀ ≤ liminf_{c → ∞} liminf_{N → ∞} localMinimaxKLRisk`,
  established via radial ball clipping `ballClip` and dominated convergence without requiring
  bounded scores.
- Concrete examples (`local_asymptotic_minimax_influence_zero` and
  `exists_localMinimaxKLRisk_pos_fin2` on `EuclideanSpace ℝ (Fin 2)`).

## Main declarations

- `InformationTheory.localMinimaxKLRisk`
- `InformationTheory.le_localMinimaxKLRisk_self`
- `InformationTheory.zero_le_localMinimaxKLRisk`
- `InformationTheory.local_asymptotic_minimax_linearTilt_le`
- `InformationTheory.local_asymptotic_minimax_influence_le`
- `InformationTheory.local_asymptotic_minimax_influence_zero`
- `InformationTheory.exists_localMinimaxKLRisk_pos_fin2`
-/

open Filter MeasureTheory Asymptotics
open scoped ENNReal Topology InnerProductSpace

namespace InformationTheory

/-! ### Local Minimax Quadratic Risk over Kullback–Leibler Neighborhoods -/

section RiskDefs

/-- Local worst-case `N`-scaled quadratic risk over the shrinking Kullback–Leibler neighborhood
`{P : klDiv P P₀ ≤ ENNReal.ofReal (c / N)}`, valued in `EReal` via the extended Lebesgue integral
so estimators with infinite second moment evaluate to `⊤` rather than `0`. -/
@[expose]
public noncomputable def localMinimaxKLRisk {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P₀ : Measure Ω) (θ : Measure Ω → E)
    (T_hat : (N : ℕ) → (Fin N → Ω) → E) (c : ℝ) (N : ℕ) : EReal :=
  ⨆ (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (_ : klDiv P P₀ ≤ ENNReal.ofReal (c / (N : ℝ))),
    ((((N : ℝ≥0∞) * ∫⁻ z : Fin N → Ω,
      ENNReal.ofReal (‖T_hat N z - θ P‖ ^ 2) ∂(Measure.pi fun _ : Fin N ↦ P)) : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `localMinimaxKLRisk`. -/
public lemma localMinimaxKLRisk_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P₀ : Measure Ω) (θ : Measure Ω → E) (T_hat : (N : ℕ) → (Fin N → Ω) → E)
    (c : ℝ) (N : ℕ) :
    localMinimaxKLRisk P₀ θ T_hat c N =
      ⨆ (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : klDiv P P₀ ≤ ENNReal.ofReal (c / (N : ℝ))),
        ((((N : ℝ≥0∞) * ∫⁻ z : Fin N → Ω,
          ENNReal.ofReal (‖T_hat N z - θ P‖ ^ 2) ∂(Measure.pi fun _ : Fin N ↦ P)) : ℝ≥0∞) :
          EReal) := rfl

/-- Since `klDiv P₀ P₀ = 0`, `localMinimaxKLRisk` dominates the `N`-scaled risk at `P₀`. -/
public theorem le_localMinimaxKLRisk_self {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (θ : Measure Ω → E)
    (T_hat : (N : ℕ) → (Fin N → Ω) → E) (c : ℝ) (N : ℕ) :
    ((((N : ℝ≥0∞) * ∫⁻ z : Fin N → Ω,
        ENNReal.ofReal (‖T_hat N z - θ P₀‖ ^ 2) ∂(Measure.pi fun _ : Fin N ↦ P₀)) : ℝ≥0∞) :
        EReal) ≤
      localMinimaxKLRisk P₀ θ T_hat c N := by
  have hkl : klDiv P₀ P₀ ≤ ENNReal.ofReal (c / (N : ℝ)) := by simp
  exact le_iSup_of_le P₀ (le_iSup_of_le inferInstance (le_iSup_of_le hkl le_rfl))

/-- Nonnegativity `0 ≤ localMinimaxKLRisk P₀ θ T_hat c N` when `P₀` is a probability measure. -/
public theorem zero_le_localMinimaxKLRisk {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (θ : Measure Ω → E)
    (T_hat : (N : ℕ) → (Fin N → Ω) → E) (c : ℝ) (N : ℕ) :
    (0 : EReal) ≤ localMinimaxKLRisk P₀ θ T_hat c N :=
  (EReal.coe_ennreal_nonneg _).trans (le_localMinimaxKLRisk_self P₀ θ T_hat c N)

/-- At sample size `N = 0`, `localMinimaxKLRisk P₀ θ T_hat c 0 = 0` for any probability measure
`P₀`. -/
@[simp, grind =]
public theorem localMinimaxKLRisk_zero_right {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (θ : Measure Ω → E)
    (T_hat : (N : ℕ) → (Fin N → Ω) → E) (c : ℝ) :
    localMinimaxKLRisk P₀ θ T_hat c 0 = 0 := by
  refine le_antisymm ?_ (zero_le_localMinimaxKLRisk P₀ θ T_hat c 0)
  rw [localMinimaxKLRisk_def]
  refine iSup_le fun P ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  simp

end RiskDefs

/-! ### Bounded-Tilt and General `L²(P₀)` Local Asymptotic Minimax Theorems -/

section LocalMinimaxTheorems

private lemma tendsto_div_sqrt_natCast_atTop (C : ℝ) :
    Tendsto (fun N : ℕ ↦ C / √(N : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma norm_sum_cube_le_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {r : ℝ} (hr : 0 < r)
    {s : Fin d → ℝ} (hs : ∀ j : Fin d, s j ∈ Set.Icc (-r) r) :
    ‖∑ j : Fin d, s j • b j‖ ≤ √(d : ℝ) * r := by
  have hsum_norm : ‖∑ j : Fin d, s j • b j‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    have hparseval : ‖∑ j : Fin d, s j • b j‖ ^ 2 = ∑ j : Fin d, s j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    rw [hparseval]
    calc ∑ j : Fin d, s j ^ 2
        ≤ ∑ _ : Fin d, r ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hs j)) 2
      _ = (d : ℝ) * r ^ 2 := by simp
  have hsq_rhs : (√(d : ℝ) * r) ^ 2 = (d : ℝ) * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity)
    (by simpa only [sq] using hsum_norm.trans_eq hsq_rhs.symm)

private lemma coe_le_liminf_of_tendsto_eventually_le {α : Type*} {l : Filter α}
    {seq : α → ℝ} {L : ℝ} (htend : Tendsto seq l (𝓝 L))
    {u : α → EReal} (hle : ∀ᶠ x in l, (seq x : EReal) ≤ u x) :
    (L : EReal) ≤ l.liminf u := by
  rw [le_liminf_iff']
  intro y hy
  by_cases hbot : y = ⊥
  · subst hbot; exact Eventually.of_forall fun _ ↦ bot_le
  · have htop : y ≠ ⊤ := (hy.trans_le le_top).ne
    set y₀ : ℝ := y.toReal
    have hy_eq : (y₀ : EReal) = y := EReal.coe_toReal htop hbot
    rw [← hy_eq] at hy ⊢
    have hyL : y₀ < L := EReal.coe_lt_coe_iff.mp hy
    have hev_seq : ∀ᶠ x in l, y₀ < seq x := (tendsto_order.mp htend).1 y₀ hyL
    filter_upwards [hev_seq, hle] with x hx1 hx2
    exact (EReal.coe_le_coe_iff.mpr hx1.le).trans hx2

/-- **Local Asymptotic Minimax Lower Bound along a Bounded Linear Density Tilt**: if `Δ : Ω → E`
is bounded (`∀ ω, ‖Δ ω‖ ≤ B`) and zero-mean under `P₀`, `u ↦ θ (linearTiltMeasure P₀ Δ u)` has
Fréchet derivative `A : E →L[ℝ] E` at `0`, `T_hat N` is eventually `(P₀ ^ N)`-a.e. strongly
measurable, and `g : Fin d → E` has positive score energy
`0 < ∑ m, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀`, then `liminf_{c → ∞} liminf_{N → ∞} localMinimaxKLRisk`
dominates `(∑ m, ⟪b m, A (g m)⟫_ℝ) ^ 2 / ∑ m, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀`. -/
public theorem local_asymptotic_minimax_linearTilt_le {Ω E : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {Δ : Ω → E} (hΔ_meas : AEStronglyMeasurable Δ P₀)
    {B : ℝ} (hB : ∀ ω, ‖Δ ω‖ ≤ B) (hΔ_zero : ∫ ω, Δ ω ∂P₀ = 0)
    {θ : Measure Ω → E} {A : E →L[ℝ] E}
    (hθ : HasFDerivAt (fun u ↦ θ (linearTiltMeasure P₀ Δ u)) A 0)
    {T_hat : (N : ℕ) → (Fin N → Ω) → E}
    (hT_meas : ∀ᶠ N in atTop, AEStronglyMeasurable (T_hat N) (Measure.pi fun _ : Fin N ↦ P₀))
    {g : Fin d → E} (hg_pos : 0 < ∑ m : Fin d, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀) :
    (((∑ m : Fin d, ⟪b m, A (g m)⟫_ℝ) ^ 2 /
        (∑ m : Fin d, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀) : ℝ) : EReal) ≤
      atTop.liminf fun c : ℝ ↦ atTop.liminf fun N : ℕ ↦ localMinimaxKLRisk P₀ θ T_hat c N := by
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hB'_bdd : ∀ ω, ‖Δ ω‖ ≤ B' := fun ω ↦ (hB ω).trans (le_max_left B 1)
  set Num : ℝ := (∑ m : Fin d, ⟪b m, A (g m)⟫_ℝ) ^ 2
  set S_score : ℝ := ∑ m : Fin d, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀
  set G_norm : ℝ := ∑ m : Fin d, ‖g m‖ ^ 2
  have hg_norm_pos : 0 < G_norm := by
    by_contra hle
    have h0 : ∀ m : Fin d, ‖g m‖ ^ 2 = 0 := fun m ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖g k‖).mp
        (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖g k‖))
        m (Finset.mem_univ m)
    have hS0 : S_score = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hgm0 : g m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 m))
      simp [hgm0]
    linarith
  have h_fixed_r_c : ∀ {r c : ℝ}, 0 < r → B' ^ 2 * (d : ℝ) * r ^ 2 ≤ c →
      ((Num / (S_score + (Real.pi ^ 2 / r ^ 2) * G_norm) : ℝ) : EReal) ≤
        atTop.liminf fun N : ℕ ↦ localMinimaxKLRisk P₀ θ T_hat c N := by
    intro r c hr hc
    set S_prior : ℝ := (Real.pi ^ 2 / r ^ 2) * G_norm
    have hS_prior_pos : 0 < S_prior := mul_pos (by positivity) hg_norm_pos
    set R_T : ℝ := ‖A‖ * (√(d : ℝ) * r) + 1
    have hRT_pos : 0 < R_T := by positivity
    have h_delta : ∀ {δ : ℝ}, 0 < δ → δ * (√(d : ℝ) * r) ≤ 1 →
        ((Num / (S_score + S_prior) - (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) : ℝ) : EReal) ≤
          atTop.liminf fun N : ℕ ↦ localMinimaxKLRisk P₀ θ T_hat c N := by
      intro δ hδ hδ_le
      have hlo : (fun u ↦ θ (linearTiltMeasure P₀ Δ u) - θ P₀ - A u) =o[𝓝 0] id := by
        have ho := hθ.isLittleO
        simp only [linearTiltMeasure_zero, sub_zero] at ho
        exact ho.congr_right fun _ ↦ rfl
      have hev_u : ∀ᶠ u : E in 𝓝 0,
          ‖θ (linearTiltMeasure P₀ Δ u) - θ P₀ - A u‖ ≤ δ * ‖u‖ :=
        isLittleO_iff.mp hlo hδ
      rw [Metric.eventually_nhds_iff_ball] at hev_u
      obtain ⟨ρ, hρ_pos, hρ⟩ := hev_u
      have htend_eps : Tendsto (fun N : ℕ ↦ √(d : ℝ) * r / √(N : ℝ)) atTop (𝓝 0) :=
        tendsto_div_sqrt_natCast_atTop (√(d : ℝ) * r)
      have htend_Beps : Tendsto (fun N : ℕ ↦ B' * (√(d : ℝ) * r / √(N : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using htend_eps.const_mul B'
      have hev_N : ∀ᶠ N : ℕ in atTop,
          1 ≤ N ∧
          AEStronglyMeasurable (T_hat N) (Measure.pi fun _ : Fin N ↦ P₀) ∧
          B' * (√(d : ℝ) * r / √(N : ℝ)) ≤ 1 / 2 ∧
          √(d : ℝ) * r / √(N : ℝ) < ρ :=
        (eventually_ge_atTop 1).and (hT_meas.and ((htend_Beps.eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
          (htend_eps.eventually (Iio_mem_nhds hρ_pos))))
      let seq : ℕ → ℝ := fun N ↦
        if B' * (√(d : ℝ) * r / √(N : ℝ)) ≤ 1 / 2 then
          Num / ((1 / (1 - B' * (√(d : ℝ) * r / √(N : ℝ)))) * S_score + S_prior) -
            (4 * R_T + 1) * (δ * (√(d : ℝ) * r))
        else 0
      have hseq_le : ∀ᶠ N : ℕ in atTop,
          (seq N : EReal) ≤ localMinimaxKLRisk P₀ θ T_hat c N := by
        filter_upwards [hev_N] with N ⟨hN1, hTN_meas, hBeps, heps_lt⟩
        rw [show seq N =
            Num / ((1 / (1 - B' * (√(d : ℝ) * r / √(N : ℝ)))) * S_score + S_prior) -
              (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) from ite_eq_left hBeps]
        by_cases htop : localMinimaxKLRisk P₀ θ T_hat c N = ⊤
        · rw [htop]; exact le_top
        · have hbot : localMinimaxKLRisk P₀ θ T_hat c N ≠ ⊥ := by
            intro hb
            have h0 := zero_le_localMinimaxKLRisk P₀ θ T_hat c N
            rw [hb] at h0
            exact not_le_of_gt EReal.bot_lt_zero h0
          set M_N : ℝ := (localMinimaxKLRisk P₀ θ T_hat c N).toReal
          have hMN_eq : (M_N : EReal) = localMinimaxKLRisk P₀ θ T_hat c N :=
            EReal.coe_toReal htop hbot
          have hMN_nn : 0 ≤ M_N := by
            have h0 := zero_le_localMinimaxKLRisk P₀ θ T_hat c N
            rw [← hMN_eq] at h0
            exact EReal.coe_nonneg.mp h0
          rw [← hMN_eq, EReal.coe_le_coe_iff]
          let T_clip : (Fin N → Ω) → E := fun z ↦
            ballClip R_T (√(N : ℝ) • (T_hat N z - θ P₀))
          have hTclip_meas : AEStronglyMeasurable T_clip (Measure.pi fun _ : Fin N ↦ P₀) :=
            (continuous_ballClip hRT_pos.le).comp_aestronglyMeasurable
              ((hTN_meas.sub aestronglyMeasurable_const).const_smul √(N : ℝ))
          have hTclip_bdd : ∀ z, ‖T_clip z‖ ≤ R_T := fun z ↦ norm_ballClip_le hRT_pos.le _
          have hvt := van_trees_product_linearTilt b hΔ_meas hB'_bdd hΔ_zero hN1 hr hBeps
            hTclip_meas hTclip_bdd 0 A g
          simp only [zero_add] at hvt
          set Den_N : ℝ := (1 / (1 - B' * (√(d : ℝ) * r / √(N : ℝ)))) * S_score + S_prior
          have hDen_pos : 0 < Den_N := by
            have h1pos : 0 < 1 - B' * (√(d : ℝ) * r / √(N : ℝ)) := by linarith
            positivity
          have hbayes_le : ∫ s, (∫ z, ‖T_clip z - A (∑ j : Fin d, s j • b j)‖ ^ 2
                ∂Measure.pi (fun _ : Fin N ↦
                  linearTiltMeasure P₀ Δ ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j)))
              ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r) ≤
                M_N + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) := by
            have : IsProbabilityMeasure (cosSqPriorMeasure r) :=
              isProbabilityMeasure_cosSqPriorMeasure hr
            have hae_cube : ∀ᵐ s ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r),
                ∀ k : Fin d, s k ∈ Set.Icc (-r) r := by
              rw [pi_cosSqPriorMeasure_eq_withDensity d hr]
              exact (withDensity_absolutelyContinuous _ _).ae_le (ae_mem_cube_cubeLebesgue d r)
            have hs_bound : ∀ᵐ s ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r),
                (∫ z, ‖T_clip z - A (∑ j : Fin d, s j • b j)‖ ^ 2
                  ∂Measure.pi (fun _ : Fin N ↦
                    linearTiltMeasure P₀ Δ ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j))) ≤
                  M_N + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) := by
              filter_upwards [hae_cube] with s hs
              let w_s : E := ∑ j : Fin d, s j • b j
              let u_s : E := (√(N : ℝ))⁻¹ • w_s
              have hu_norm : ‖u_s‖ ≤ √(d : ℝ) * r / √(N : ℝ) := by
                rw [norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_inv_mul]
                exact mul_le_mul_of_nonneg_left (norm_sum_cube_le_aux b hr hs)
                  (inv_nonneg.mpr (Real.sqrt_nonneg _))
              have hu_half : B' * ‖u_s‖ ≤ 1 / 2 :=
                (mul_le_mul_of_nonneg_left hu_norm hB'_pos.le).trans hBeps
              set P_s := linearTiltMeasure P₀ Δ u_s
              have hprob_s : IsProbabilityMeasure P_s :=
                isProbabilityMeasure_linearTiltMeasure hΔ_meas hB'_bdd hΔ_zero hu_half
              have hkl_s : klDiv P_s P₀ ≤ ENNReal.ofReal (c / (N : ℝ)) := by
                refine (klDiv_linearTiltMeasure_le hΔ_meas hB'_bdd hΔ_zero hu_half).trans ?_
                refine ENNReal.ofReal_le_ofReal ?_
                have hsq_u : ‖u_s‖ ^ 2 ≤ (d : ℝ) * r ^ 2 / (N : ℝ) := by
                  calc ‖u_s‖ ^ 2 ≤ (√(d : ℝ) * r / √(N : ℝ)) ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
                    _ = (d : ℝ) * r ^ 2 / (N : ℝ) := by
                        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
                          Real.sq_sqrt (Nat.cast_nonneg N)]
                have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
                calc B' ^ 2 * ‖u_s‖ ^ 2
                    ≤ B' ^ 2 * ((d : ℝ) * r ^ 2 / (N : ℝ)) :=
                      mul_le_mul_of_nonneg_left hsq_u (sq_nonneg B')
                  _ = (B' ^ 2 * (d : ℝ) * r ^ 2) / (N : ℝ) := by ring
                  _ ≤ c / (N : ℝ) := div_le_div_of_nonneg_right hc hN_pos.le
              have hsup_s : ((((N : ℝ≥0∞) * ∫⁻ z : Fin N → Ω,
                    ENNReal.ofReal (‖T_hat N z - θ P_s‖ ^ 2)
                      ∂(Measure.pi fun _ : Fin N ↦ P_s)) : ℝ≥0∞) : EReal) ≤
                  (M_N : EReal) := by
                rw [hMN_eq]
                exact le_iSup_of_le P_s (le_iSup_of_le hprob_s (le_iSup_of_le hkl_s le_rfl))
              let y₁ : E := A w_s
              let y₂ : E := √(N : ℝ) • (θ P_s - θ P₀)
              have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
              have hsqrtN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
              have hy_diff : y₂ - y₁ = √(N : ℝ) • (θ P_s - θ P₀ - A u_s) := by
                dsimp [y₁, y₂, u_s]
                rw [smul_sub (√(N : ℝ)) (θ P_s - θ P₀), map_smul, smul_smul,
                  mul_inv_cancel₀ hsqrtN_pos.ne', one_smul]
              have hu_mem : u_s ∈ Metric.ball (0 : E) ρ := by
                rw [Metric.mem_ball, dist_zero_right]
                exact hu_norm.trans_lt heps_lt
              have herr_norm : ‖y₂ - y₁‖ ≤ δ * (√(d : ℝ) * r) := by
                rw [hy_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hsqrtN_pos]
                calc √(N : ℝ) * ‖θ P_s - θ P₀ - A u_s‖
                    ≤ √(N : ℝ) * (δ * ‖u_s‖) :=
                      mul_le_mul_of_nonneg_left (hρ u_s hu_mem) hsqrtN_pos.le
                  _ ≤ √(N : ℝ) * (δ * (√(d : ℝ) * r / √(N : ℝ))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm hδ.le)
                        hsqrtN_pos.le
                  _ = δ * (√(d : ℝ) * r) := by field_simp [hsqrtN_pos.ne']
              have hy₁_le : ‖y₁‖ ≤ ‖A‖ * (√(d : ℝ) * r) :=
                (A.le_opNorm w_s).trans
                  (mul_le_mul_of_nonneg_left (norm_sum_cube_le_aux b hr hs) (norm_nonneg A))
              have hy₂_le : ‖y₂‖ ≤ R_T := by
                have htri : ‖y₂‖ ≤ ‖y₁‖ + ‖y₂ - y₁‖ := by
                  simpa using norm_add_le y₁ (y₂ - y₁)
                dsimp [R_T]
                linarith
              have hac_s : Measure.pi (fun _ : Fin N ↦ P_s) ≪ Measure.pi (fun _ : Fin N ↦ P₀) := by
                rw [pi_linearTiltMeasure hΔ_meas hB'_bdd hu_half N]
                exact withDensity_absolutelyContinuous _ _
              have hTclip_meas_s : AEStronglyMeasurable T_clip
                  (Measure.pi fun _ : Fin N ↦ P_s) := hTclip_meas.mono_ac hac_s
              have hTN_meas_s : AEStronglyMeasurable (T_hat N)
                  (Measure.pi fun _ : Fin N ↦ P_s) := hTN_meas.mono_ac hac_s
              have hint_y2 : Integrable (fun z ↦ ‖T_clip z - y₂‖ ^ 2)
                  (Measure.pi fun _ : Fin N ↦ P_s) :=
                Integrable.of_bound
                  (((hTclip_meas_s.sub aestronglyMeasurable_const).norm).pow 2)
                  ((2 * R_T) ^ 2) (ae_of_all _ fun z ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                    have hle2 : ‖T_clip z - y₂‖ ≤ 2 * R_T :=
                      (norm_sub_le _ _).trans (by linarith [hTclip_bdd z])
                    exact pow_le_pow_left₀ (norm_nonneg _) hle2 2)
              have hint_y1 : Integrable (fun z ↦ ‖T_clip z - y₁‖ ^ 2)
                  (Measure.pi fun _ : Fin N ↦ P_s) :=
                Integrable.of_bound
                  (((hTclip_meas_s.sub aestronglyMeasurable_const).norm).pow 2)
                  ((2 * R_T) ^ 2) (ae_of_all _ fun z ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                    have hle1 : ‖T_clip z - y₁‖ ≤ 2 * R_T :=
                      (norm_sub_le _ _).trans (by dsimp [R_T]; linarith [hTclip_bdd z])
                    exact pow_le_pow_left₀ (norm_nonneg _) hle1 2)
              have hy2_int_le : ∫ z, ‖T_clip z - y₂‖ ^ 2
                  ∂Measure.pi (fun _ : Fin N ↦ P_s) ≤ M_N := by
                have hpt : ∀ z : Fin N → Ω,
                    ENNReal.ofReal (‖T_clip z - y₂‖ ^ 2) ≤
                      (N : ℝ≥0∞) * ENNReal.ofReal (‖T_hat N z - θ P_s‖ ^ 2) := fun z ↦ by
                  have hclip : ‖T_clip z - y₂‖ ≤ √(N : ℝ) * ‖T_hat N z - θ P_s‖ := by
                    have h1 := norm_ballClip_sub_le hy₂_le (√(N : ℝ) • (T_hat N z - θ P₀))
                    have hsub : √(N : ℝ) • (T_hat N z - θ P₀) - y₂ =
                        √(N : ℝ) • (T_hat N z - θ P_s) := by
                      dsimp [y₂]; rw [← smul_sub, sub_sub_sub_cancel_right]
                    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hsqrtN_pos] at h1
                    exact h1
                  have hsq : ‖T_clip z - y₂‖ ^ 2 ≤ (N : ℝ) * ‖T_hat N z - θ P_s‖ ^ 2 := by
                    calc ‖T_clip z - y₂‖ ^ 2
                        ≤ (√(N : ℝ) * ‖T_hat N z - θ P_s‖) ^ 2 :=
                          pow_le_pow_left₀ (norm_nonneg _) hclip 2
                      _ = (N : ℝ) * ‖T_hat N z - θ P_s‖ ^ 2 := by
                          rw [mul_pow, Real.sq_sqrt hN_pos.le]
                  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
                  exact ENNReal.ofReal_le_ofReal hsq
                have h_aemeas : AEMeasurable
                    (fun z ↦ ENNReal.ofReal (‖T_hat N z - θ P_s‖ ^ 2))
                    (Measure.pi fun _ : Fin N ↦ P_s) :=
                  ENNReal.measurable_ofReal.comp_aemeasurable
                    (((hTN_meas_s.sub aestronglyMeasurable_const).norm).pow 2).aemeasurable
                have hlint : ENNReal.ofReal
                    (∫ z, ‖T_clip z - y₂‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P_s)) ≤
                    (N : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖T_hat N z - θ P_s‖ ^ 2)
                      ∂Measure.pi (fun _ : Fin N ↦ P_s) := by
                  rw [ofReal_integral_eq_lintegral_ofReal hint_y2 (ae_of_all _ fun _ ↦ sq_nonneg _),
                    ← lintegral_const_mul'' (N : ℝ≥0∞) h_aemeas]
                  exact lintegral_mono hpt
                have hereal : ((((ENNReal.ofReal
                    (∫ z, ‖T_clip z - y₂‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P_s))) : ℝ≥0∞) :
                      EReal)) ≤ (M_N : EReal) :=
                  (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint).trans hsup_s
                have hint_nn : 0 ≤ ∫ z, ‖T_clip z - y₂‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P_s) :=
                  integral_nonneg fun _ ↦ sq_nonneg _
                rw [EReal.coe_ennreal_ofReal, max_eq_left hint_nn] at hereal
                exact EReal.coe_le_coe_iff.mp hereal
              have hpt_y1 : ∀ z : Fin N → Ω,
                  ‖T_clip z - y₁‖ ^ 2 ≤
                    ‖T_clip z - y₂‖ ^ 2 + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) := fun z ↦ by
                have htri : ‖T_clip z - y₁‖ ≤ ‖T_clip z - y₂‖ + ‖y₂ - y₁‖ :=
                  norm_sub_le_norm_sub_add_norm_sub (T_clip z) y₂ y₁
                have hle2 : ‖T_clip z - y₂‖ ≤ 2 * R_T :=
                  (norm_sub_le _ _).trans (by linarith [hTclip_bdd z])
                have herr1 : ‖y₂ - y₁‖ ≤ 1 := herr_norm.trans hδ_le
                calc ‖T_clip z - y₁‖ ^ 2
                    ≤ (‖T_clip z - y₂‖ + ‖y₂ - y₁‖) ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) htri 2
                  _ = ‖T_clip z - y₂‖ ^ 2 + 2 * ‖T_clip z - y₂‖ * ‖y₂ - y₁‖ + ‖y₂ - y₁‖ ^ 2 := by
                      ring
                  _ ≤ ‖T_clip z - y₂‖ ^ 2 + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) := by
                      nlinarith [norm_nonneg (y₂ - y₁), norm_nonneg (T_clip z - y₂)]
              calc ∫ z, ‖T_clip z - y₁‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P_s)
                  ≤ ∫ z, (‖T_clip z - y₂‖ ^ 2 + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)))
                      ∂Measure.pi (fun _ : Fin N ↦ P_s) :=
                    integral_mono hint_y1 (hint_y2.add (integrable_const _)) hpt_y1
                _ = (∫ z, ‖T_clip z - y₂‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P_s)) +
                      (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) := by
                    rw [integral_add hint_y2 (integrable_const _), integral_const, probReal_univ,
                      one_smul]
                _ ≤ M_N + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) :=
                    add_le_add hy2_int_le le_rfl
            by_cases hint_outer : Integrable
                (fun s ↦ ∫ z, ‖T_clip z - A (∑ j : Fin d, s j • b j)‖ ^ 2
                  ∂Measure.pi (fun _ : Fin N ↦
                    linearTiltMeasure P₀ Δ ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j)))
                (Measure.pi fun _ : Fin d ↦ cosSqPriorMeasure r)
            · calc _ ≤ ∫ _, (M_N + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)))
                    ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r) :=
                  integral_mono_ae hint_outer (integrable_const _) hs_bound
                _ = M_N + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) := by
                  rw [integral_const, probReal_univ, one_smul]
            · rw [integral_undef hint_outer]
              positivity
          have hdiv : Num / Den_N ≤ M_N + (4 * R_T + 1) * (δ * (√(d : ℝ) * r)) := by
            rw [div_le_iff₀ hDen_pos]
            exact hvt.trans (mul_le_mul_of_nonneg_right hbayes_le hDen_pos.le)
          linarith
      have htend_seq : Tendsto seq atTop
          (𝓝 (Num / (S_score + S_prior) - (4 * R_T + 1) * (δ * (√(d : ℝ) * r)))) := by
        have htend_inv : Tendsto (fun N : ℕ ↦ 1 / (1 - B' * (√(d : ℝ) * r / √(N : ℝ))))
            atTop (𝓝 1) := by
          have hsub : Tendsto (fun N : ℕ ↦ 1 - B' * (√(d : ℝ) * r / √(N : ℝ)))
              atTop (𝓝 1) := by
            simpa only [sub_zero] using tendsto_const_nhds.sub htend_Beps
          simpa only [one_div, inv_one] using hsub.inv₀ one_ne_zero
        have htend_den : Tendsto
            (fun N : ℕ ↦ (1 / (1 - B' * (√(d : ℝ) * r / √(N : ℝ)))) * S_score + S_prior)
            atTop (𝓝 (S_score + S_prior)) := by
          simpa using (htend_inv.mul_const S_score).add_const S_prior
        have htend_main : Tendsto
            (fun N : ℕ ↦
              Num / ((1 / (1 - B' * (√(d : ℝ) * r / √(N : ℝ)))) * S_score + S_prior) -
                (4 * R_T + 1) * (δ * (√(d : ℝ) * r)))
            atTop
            (𝓝 (Num / (S_score + S_prior) - (4 * R_T + 1) * (δ * (√(d : ℝ) * r)))) :=
          (tendsto_const_nhds.div htend_den (by positivity)).sub_const _
        refine htend_main.congr' ?_
        filter_upwards [htend_Beps.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
          with N hBeps
        exact (ite_eq_left hBeps).symm
      exact coe_le_liminf_of_tendsto_eventually_le htend_seq hseq_le
    let δ_seq : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * (√(d : ℝ) * r + 1))⁻¹
    have htend_δ : Tendsto
        (fun k : ℕ ↦
          ((Num / (S_score + S_prior) - (4 * R_T + 1) * (δ_seq k * (√(d : ℝ) * r)) : ℝ) : EReal))
        atTop (𝓝 ((Num / (S_score + S_prior) : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto _).comp ?_
      have h0 : Tendsto (fun k : ℕ ↦ δ_seq k * (√(d : ℝ) * r)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have heq : (fun k : ℕ ↦ δ_seq k * (√(d : ℝ) * r)) =
            fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ((√(d : ℝ) * r + 1)⁻¹ * (√(d : ℝ) * r)) := by
          ext k; dsimp [δ_seq]; rw [mul_inv]; ring
        rw [heq]
        simpa using hinv.mul_const _
      simpa using tendsto_const_nhds.sub (h0.const_mul (4 * R_T + 1))
    refine le_of_tendsto htend_δ (Eventually.of_forall fun k ↦ h_delta (by positivity) ?_)
    dsimp [δ_seq]
    rw [inv_mul_le_one₀ (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc √(d : ℝ) * r ≤ √(d : ℝ) * r + 1 := by linarith
      _ = 1 * (√(d : ℝ) * r + 1) := (one_mul _).symm
      _ ≤ ((k : ℝ) + 1) * (√(d : ℝ) * r + 1) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
  have h_fixed_r : ∀ {r : ℝ}, 0 < r →
      ((Num / (S_score + (Real.pi ^ 2 / r ^ 2) * G_norm) : ℝ) : EReal) ≤
        atTop.liminf fun c : ℝ ↦ atTop.liminf fun N : ℕ ↦ localMinimaxKLRisk P₀ θ T_hat c N := by
    intro r hr
    refine coe_le_liminf_of_tendsto_eventually_le tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop (B' ^ 2 * (d : ℝ) * r ^ 2)] with c hc
    exact h_fixed_r_c hr hc
  have htend_r : Tendsto
      (fun k : ℕ ↦
        ((Num / (S_score + (Real.pi ^ 2 / ((k : ℝ) + 1) ^ 2) * G_norm) : ℝ) : EReal))
      atTop (𝓝 ((Num / S_score : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have hinv_sq : Tendsto (fun k : ℕ ↦ Real.pi ^ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hden : Tendsto
        (fun k : ℕ ↦ S_score + (Real.pi ^ 2 / ((k : ℝ) + 1) ^ 2) * G_norm)
        atTop (𝓝 S_score) := by
      simpa using tendsto_const_nhds.add (hinv_sq.mul_const G_norm)
    exact tendsto_const_nhds.div hden hg_pos.ne'
  exact le_of_tendsto htend_r (Eventually.of_forall fun k ↦ h_fixed_r (by positivity))

/-- **Hájek–Le Cam / Duchi–Ruan Local Asymptotic Minimax Theorem for `L²(P₀)` Influence Functions**:
for any zero-mean square-integrable influence function `ψ : Ω → E` (`AEStronglyMeasurable ψ P₀`,
`Integrable (fun ω ↦ ‖ψ ω‖ ^ 2) P₀`, `∫ ω, ψ ω ∂P₀ = 0`), if along every bounded zero-mean linear
tilt `Δ : Ω → E` the parameter map `u ↦ θ (linearTiltMeasure P₀ Δ u)` has Fréchet derivative
`A : E →L[ℝ] E` at `0` given by `A u = ∫ ω, ⟪u, Δ ω⟫_ℝ • ψ ω ∂P₀`, then for every eventually
`(P₀ ^ N)`-a.e. strongly measurable estimator sequence `T_hat`,
`∫ ω, ‖ψ ω‖ ^ 2 ∂P₀ ≤ liminf_{c → ∞} liminf_{N → ∞} localMinimaxKLRisk P₀ θ T_hat c N`. -/
public theorem local_asymptotic_minimax_influence_le {Ω E : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : Ω → E} (hψ_meas : AEStronglyMeasurable ψ P₀)
    (hψ_sq : Integrable (fun ω ↦ ‖ψ ω‖ ^ 2) P₀) (hψ_zero : ∫ ω, ψ ω ∂P₀ = 0)
    {θ : Measure Ω → E}
    (hθ : ∀ (Δ : Ω → E) (B : ℝ), AEStronglyMeasurable Δ P₀ → (∀ ω, ‖Δ ω‖ ≤ B) →
      ∫ ω, Δ ω ∂P₀ = 0 →
      ∃ A : E →L[ℝ] E, HasFDerivAt (fun u ↦ θ (linearTiltMeasure P₀ Δ u)) A 0 ∧
        ∀ u : E, A u = ∫ ω, ⟪u, Δ ω⟫_ℝ • ψ ω ∂P₀)
    {T_hat : (N : ℕ) → (Fin N → Ω) → E}
    (hT_meas : ∀ᶠ N in atTop, AEStronglyMeasurable (T_hat N) (Measure.pi fun _ : Fin N ↦ P₀)) :
    ((∫ ω, ‖ψ ω‖ ^ 2 ∂P₀ : ℝ) : EReal) ≤
      atTop.liminf fun c : ℝ ↦ atTop.liminf fun N : ℕ ↦ localMinimaxKLRisk P₀ θ T_hat c N := by
  set I_ψ : ℝ := ∫ ω, ‖ψ ω‖ ^ 2 ∂P₀
  have hI_nn : 0 ≤ I_ψ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · rw [← hI0, EReal.coe_zero]
    refine coe_le_liminf_of_tendsto_eventually_le (seq := fun _ : ℝ ↦ (0 : ℝ))
      tendsto_const_nhds (Eventually.of_forall fun c ↦ ?_)
    exact coe_le_liminf_of_tendsto_eventually_le (seq := fun _ : ℕ ↦ (0 : ℝ))
      tendsto_const_nhds (Eventually.of_forall fun N ↦ zero_le_localMinimaxKLRisk P₀ θ T_hat c N)
  · have hψ_int : Integrable ψ P₀ := by
      refine Integrable.mono ((integrable_const (1 : ℝ)).add hψ_sq) hψ_meas
        (ae_of_all _ fun ω ↦ ?_)
      have hsq : 0 ≤ (‖ψ ω‖ - 1) ^ 2 := sq_nonneg _
      dsimp
      have h1pos : 0 ≤ (1 : ℝ) + ‖ψ ω‖ ^ 2 := by positivity
      rw [abs_of_nonneg h1pos]
      nlinarith [norm_nonneg (ψ ω)]
    let b := stdOrthonormalBasis ℝ E
    let clip_k : ℕ → Ω → E := fun k ω ↦ ballClip ((k : ℝ) + 1) (ψ ω)
    let μ_k : ℕ → E := fun k ↦ ∫ ω, clip_k k ω ∂P₀
    let Δ_k : ℕ → Ω → E := fun k ω ↦ clip_k k ω - μ_k k
    have hclip_meas : ∀ k, AEStronglyMeasurable (clip_k k) P₀ := fun k ↦
      (continuous_ballClip (by positivity)).comp_aestronglyMeasurable hψ_meas
    have hclip_int : ∀ k, Integrable (clip_k k) P₀ := fun k ↦
      Integrable.mono' hψ_int.norm (hclip_meas k)
        (ae_of_all _ fun ω ↦ norm_ballClip_le_norm (by positivity) (ψ ω))
    have hμ_tend : Tendsto μ_k atTop (𝓝 0) := by
      rw [← hψ_zero]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖ψ ω‖)
        hclip_meas hψ_int.norm
        (fun k ↦ ae_of_all _ fun ω ↦ norm_ballClip_le_norm (by positivity) (ψ ω))
        (ae_of_all _ fun ω ↦ ?_)
      exact (tendsto_ballClip_atTop (ψ ω)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hμ_bdd : ∀ k, ‖μ_k k‖ ≤ ∫ ω, ‖ψ ω‖ ∂P₀ := fun k ↦
      (norm_integral_le_integral_norm _).trans
        (integral_mono (hclip_int k).norm hψ_int.norm
          fun ω ↦ norm_ballClip_le_norm (by positivity) (ψ ω))
    have hΔ_meas : ∀ k, AEStronglyMeasurable (Δ_k k) P₀ := fun k ↦
      (hclip_meas k).sub aestronglyMeasurable_const
    have hΔ_bdd : ∀ k ω, ‖Δ_k k ω‖ ≤ 2 * ((k : ℝ) + 1) := fun k ω ↦ by
      have hc : ‖clip_k k ω‖ ≤ (k : ℝ) + 1 := norm_ballClip_le (by positivity) (ψ ω)
      have hm : ‖μ_k k‖ ≤ (k : ℝ) + 1 :=
        (norm_integral_le_integral_norm _).trans
          ((integral_mono (hclip_int k).norm (integrable_const _)
            fun ω' ↦ norm_ballClip_le (by positivity) (ψ ω')).trans_eq
            (by rw [integral_const, probReal_univ, one_smul]))
      exact (norm_sub_le _ _).trans (by linarith)
    have hΔ_zero : ∀ k, ∫ ω, Δ_k k ω ∂P₀ = 0 := fun k ↦ by
      dsimp [Δ_k]
      rw [integral_sub (hclip_int k) (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self]
    set C_dom : ℝ := ∫ ω, ‖ψ ω‖ ∂P₀
    have hΔ_dom : ∀ k ω, ‖Δ_k k ω‖ ≤ ‖ψ ω‖ + C_dom := fun k ω ↦
      (norm_sub_le _ _).trans (add_le_add
        (norm_ballClip_le_norm (by positivity) (ψ ω)) (hμ_bdd k))
    have hΔ_tend : ∀ ω, Tendsto (fun k ↦ Δ_k k ω) atTop (𝓝 (ψ ω)) := fun ω ↦ by
      have h1 : Tendsto (fun k : ℕ ↦ clip_k k ω) atTop (𝓝 (ψ ω)) :=
        (tendsto_ballClip_atTop (ψ ω)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using h1.sub hμ_tend
    have hdom_sq_int : Integrable (fun ω ↦ (‖ψ ω‖ + C_dom) ^ 2) P₀ := by
      have hexp : (fun ω ↦ (‖ψ ω‖ + C_dom) ^ 2) =
          fun ω ↦ (‖ψ ω‖ ^ 2 + 2 * C_dom * ‖ψ ω‖) + C_dom ^ 2 := by ext ω; ring
      rw [hexp]
      exact (hψ_sq.add (hψ_int.norm.const_mul _)).add (integrable_const _)
    have hinner_tend : Tendsto (fun k ↦ ∫ ω, ⟪Δ_k k ω, ψ ω⟫_ℝ ∂P₀) atTop (𝓝 I_ψ) := by
      have heq : I_ψ = ∫ ω, ⟪ψ ω, ψ ω⟫_ℝ ∂P₀ :=
        integral_congr_ae (ae_of_all _ fun ω ↦ (real_inner_self_eq_norm_sq (ψ ω)).symm)
      rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (‖ψ ω‖ + C_dom) ^ 2)
        (fun k ↦ (hΔ_meas k).inner hψ_meas) hdom_sq_int
        (fun k ↦ ae_of_all _ fun ω ↦ ?_)
        (ae_of_all _ fun ω ↦ (hΔ_tend ω).inner tendsto_const_nhds)
      rw [Real.norm_eq_abs]
      calc |⟪Δ_k k ω, ψ ω⟫_ℝ|
          ≤ ‖Δ_k k ω‖ * ‖ψ ω‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖ψ ω‖ + C_dom) * (‖ψ ω‖ + C_dom) :=
            mul_le_mul (hΔ_dom k ω)
              (le_add_of_nonneg_right (integral_nonneg fun _ ↦ norm_nonneg _))
              (norm_nonneg _) (by positivity)
        _ = (‖ψ ω‖ + C_dom) ^ 2 := (sq _).symm
    have hnorm_tend : Tendsto (fun k ↦ ∫ ω, ‖Δ_k k ω‖ ^ 2 ∂P₀) atTop (𝓝 I_ψ) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (‖ψ ω‖ + C_dom) ^ 2)
        (fun k ↦ ((hΔ_meas k).norm).pow 2) hdom_sq_int
        (fun k ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hΔ_dom k ω) 2)
        (ae_of_all _ fun ω ↦ ((hΔ_tend ω).norm).pow 2)
    have hev_pos : ∀ᶠ k in atTop, 0 < ∫ ω, ‖Δ_k k ω‖ ^ 2 ∂P₀ :=
      (tendsto_order.mp hnorm_tend).1 0 hI_pos
    have hratio_le : ∀ᶠ k in atTop,
        ((((∫ ω, ⟪Δ_k k ω, ψ ω⟫_ℝ ∂P₀) ^ 2 / (∫ ω, ‖Δ_k k ω‖ ^ 2 ∂P₀) : ℝ) : EReal)) ≤
          atTop.liminf fun c : ℝ ↦ atTop.liminf fun N : ℕ ↦ localMinimaxKLRisk P₀ θ T_hat c N := by
      filter_upwards [hev_pos] with k hk_pos
      obtain ⟨A_k, hA_deriv, hA_eq⟩ :=
        hθ (Δ_k k) (2 * ((k : ℝ) + 1)) (hΔ_meas k) (hΔ_bdd k) (hΔ_zero k)
      have hden_eq : ∑ m : Fin (Module.finrank ℝ E), ∫ ω, ⟪b m, Δ_k k ω⟫_ℝ ^ 2 ∂P₀ =
          ∫ ω, ‖Δ_k k ω‖ ^ 2 ∂P₀ := by
        have hint_m : ∀ m, Integrable (fun ω ↦ ⟪b m, Δ_k k ω⟫_ℝ ^ 2) P₀ := fun m ↦
          Integrable.of_bound
            ((((innerSL ℝ (b m)).continuous.comp_aestronglyMeasurable (hΔ_meas k)).pow 2))
            ((2 * ((k : ℝ) + 1)) ^ 2) (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              have hcs : |⟪b m, Δ_k k ω⟫_ℝ| ≤ 2 * ((k : ℝ) + 1) := by
                calc |⟪b m, Δ_k k ω⟫_ℝ| ≤ ‖b m‖ * ‖Δ_k k ω‖ := abs_real_inner_le_norm _ _
                  _ = ‖Δ_k k ω‖ := by rw [b.norm_eq_one m, one_mul]
                  _ ≤ 2 * ((k : ℝ) + 1) := hΔ_bdd k ω
              exact pow_le_pow_left₀ (abs_nonneg _) hcs 2)
        rw [← integral_finsetSum _ fun m _ ↦ hint_m m]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simpa only [real_inner_comm (b _)] using b.sum_sq_inner_left (Δ_k k ω)
      have hnum_eq : ∑ m : Fin (Module.finrank ℝ E), ⟪b m, A_k (b m)⟫_ℝ =
          ∫ ω, ⟪Δ_k k ω, ψ ω⟫_ℝ ∂P₀ := by
        have hm_eq : ∀ m, ⟪b m, A_k (b m)⟫_ℝ = ∫ ω, ⟪b m, Δ_k k ω⟫_ℝ * ⟪b m, ψ ω⟫_ℝ ∂P₀ := by
          intro m
          rw [hA_eq (b m)]
          have hsmul_int : Integrable (fun ω ↦ ⟪b m, Δ_k k ω⟫_ℝ • ψ ω) P₀ := by
            refine Integrable.mono' (hψ_int.norm.const_mul (2 * ((k : ℝ) + 1)))
              (((innerSL ℝ (b m)).continuous.comp_aestronglyMeasurable (hΔ_meas k)).smul hψ_meas)
              (ae_of_all _ fun ω ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs]
            have hcs : |⟪b m, Δ_k k ω⟫_ℝ| ≤ 2 * ((k : ℝ) + 1) := by
              calc |⟪b m, Δ_k k ω⟫_ℝ| ≤ ‖b m‖ * ‖Δ_k k ω‖ := abs_real_inner_le_norm _ _
                _ = ‖Δ_k k ω‖ := by rw [b.norm_eq_one m, one_mul]
                _ ≤ 2 * ((k : ℝ) + 1) := hΔ_bdd k ω
            exact mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
          have hlin := (innerSL ℝ (b m)).integral_comp_comm hsmul_int
          change ∫ ω, ⟪b m, ⟪b m, Δ_k k ω⟫_ℝ • ψ ω⟫_ℝ ∂P₀ =
            ⟪b m, ∫ ω, ⟪b m, Δ_k k ω⟫_ℝ • ψ ω ∂P₀⟫_ℝ at hlin
          simpa only [real_inner_smul_right] using hlin.symm
        simp_rw [hm_eq]
        have hint_prod : ∀ m, Integrable (fun ω ↦ ⟪b m, Δ_k k ω⟫_ℝ * ⟪b m, ψ ω⟫_ℝ) P₀ := by
          intro m
          refine Integrable.mono' (hψ_int.norm.const_mul (2 * ((k : ℝ) + 1)))
            ((((innerSL ℝ (b m)).continuous.comp_aestronglyMeasurable (hΔ_meas k)).mul
              ((innerSL ℝ (b m)).continuous.comp_aestronglyMeasurable hψ_meas)))
            (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |⟪b m, Δ_k k ω⟫_ℝ| ≤ 2 * ((k : ℝ) + 1) := by
            calc |⟪b m, Δ_k k ω⟫_ℝ| ≤ ‖b m‖ * ‖Δ_k k ω‖ := abs_real_inner_le_norm _ _
              _ = ‖Δ_k k ω‖ := by rw [b.norm_eq_one m, one_mul]
              _ ≤ 2 * ((k : ℝ) + 1) := hΔ_bdd k ω
          have h2 : |⟪b m, ψ ω⟫_ℝ| ≤ ‖ψ ω‖ := by
            calc |⟪b m, ψ ω⟫_ℝ| ≤ ‖b m‖ * ‖ψ ω‖ := abs_real_inner_le_norm _ _
              _ = ‖ψ ω‖ := by rw [b.norm_eq_one m, one_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        rw [← integral_finsetSum _ fun m _ ↦ hint_prod m]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simpa only [real_inner_comm (Δ_k k ω)] using b.sum_inner_mul_inner (Δ_k k ω) (ψ ω)
      have hlam := local_asymptotic_minimax_linearTilt_le b (hΔ_meas k) (hΔ_bdd k) (hΔ_zero k)
        hA_deriv hT_meas (g := fun m ↦ b m) (by rwa [hden_eq])
      rwa [hnum_eq, hden_eq] at hlam
    have hratio_tend : Tendsto
        (fun k ↦ ((((∫ ω, ⟪Δ_k k ω, ψ ω⟫_ℝ ∂P₀) ^ 2 / (∫ ω, ‖Δ_k k ω‖ ^ 2 ∂P₀) : ℝ) : EReal)))
        atTop (𝓝 ((I_ψ : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto _).comp ?_
      have hlim : (I_ψ ^ 2) / I_ψ = I_ψ := by field_simp [hI_pos.ne']
      rw [← hlim]
      exact (hinner_tend.pow 2).div hnorm_tend hI_pos.ne'
    exact le_of_tendsto hratio_tend hratio_le

/-- Base-case specialization of `local_asymptotic_minimax_influence_le` for a constant target
functional `θ = fun _ ↦ θ₀` (`ψ = 0`), verifying sharpness at zero asymptotic variance. -/
public theorem local_asymptotic_minimax_influence_zero {Ω E : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (θ₀ : E) {T_hat : (N : ℕ) → (Fin N → Ω) → E}
    (hT_meas : ∀ᶠ N in atTop, AEStronglyMeasurable (T_hat N) (Measure.pi fun _ : Fin N ↦ P₀)) :
    (0 : EReal) ≤
      atTop.liminf fun c : ℝ ↦ atTop.liminf fun N : ℕ ↦
        localMinimaxKLRisk P₀ (fun _ ↦ θ₀) T_hat c N := by
  have h := local_asymptotic_minimax_influence_le (P₀ := P₀) (ψ := (0 : Ω → E))
    aestronglyMeasurable_const (by simp) (integral_zero Ω E)
    (θ := fun _ ↦ θ₀)
    (fun _ _ _ _ _ ↦ ⟨0, hasFDerivAt_const θ₀ 0, fun _ ↦ by simp⟩) hT_meas
  simpa using h

end LocalMinimaxTheorems

/-! ### Two-Parameter Rademacher Example on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete example on `EuclideanSpace ℝ (Fin 2)` illustrating
`local_asymptotic_minimax_influence_le`: for the mean functional `θ P = ∫ ω, ψ ω ∂P` of an
isotropic 2D Rademacher vector on `Bool × Bool`, every sequence of eventually `(P₀ ^ N)`-a.e.
strongly measurable estimators has local asymptotic minimax quadratic risk at least `2 > 0`. -/
public theorem exists_localMinimaxKLRisk_pos_fin2 :
    ∃ (P₀ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P₀)
      (θ : Measure (Bool × Bool) → EuclideanSpace ℝ (Fin 2)),
      θ P₀ = 0 ∧
      ∀ T_hat : (N : ℕ) → (Fin N → Bool × Bool) → EuclideanSpace ℝ (Fin 2),
        (∀ᶠ N in atTop,
          AEStronglyMeasurable (T_hat N) (Measure.pi fun _ : Fin N ↦ P₀)) →
        ((2 : ℝ) : EReal) ≤
          atTop.liminf fun c : ℝ ↦ atTop.liminf fun N : ℕ ↦
            localMinimaxKLRisk P₀ θ T_hat c N := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let P_half : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hP_half : IsProbabilityMeasure P_half := by
    refine ⟨?_⟩
    simp only [P_half, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  let P₀ : Measure (Bool × Bool) := P_half.prod P_half
  have hP₀_prob : IsProbabilityMeasure P₀ := inferInstance
  let ψ : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    (if ω.1 then (1 : ℝ) else -1) • b 0 + (if ω.2 then (1 : ℝ) else -1) • b 1
  let θ : Measure (Bool × Bool) → EuclideanSpace ℝ (Fin 2) := fun P ↦ ∫ ω, ψ ω ∂P
  have hψ_meas : AEStronglyMeasurable ψ P₀ := by
    refine (((stronglyMeasurable_const.ite (MeasurableSet.of_discrete)
      stronglyMeasurable_const).smul_const (b 0)).add
      ((stronglyMeasurable_const.ite (MeasurableSet.of_discrete)
        stronglyMeasurable_const).smul_const (b 1))).aestronglyMeasurable
  have hψ_norm_sq : ∀ ω : Bool × Bool, ‖ψ ω‖ ^ 2 = 2 := by
    intro ⟨ω1, ω2⟩
    have horth : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide)
    have horth' : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.2 (by decide)
    rw [← real_inner_self_eq_norm_sq]
    cases ω1 <;> cases ω2 <;> simp only [ψ, Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, b.norm_eq_one, horth, horth'] <;> norm_num
  have hψ_sq_int : Integrable (fun ω ↦ ‖ψ ω‖ ^ 2) P₀ := Integrable.of_finite
  have hP₀_apply : ∀ x : Bool × Bool, (P₀.real {x}) = 1 / 4 := by
    rintro ⟨x1, x2⟩
    have hsing : ({(x1, x2)} : Set (Bool × Bool)) = {x1} ×ˢ {x2} := by ext ⟨y1, y2⟩; simp
    have h1 : P_half {x1} = 2⁻¹ := by
      cases x1 <;> simp [P_half, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    have h2 : P_half {x2} = 2⁻¹ := by
      cases x2 <;> simp [P_half, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    rw [Measure.real_def, hsing, Measure.prod_prod, h1, h2, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    norm_num
  have hθ_zero : θ P₀ = 0 := by
    dsimp [θ]
    rw [integral_fintype Integrable.of_finite]
    have hsum : (∑ x : Bool × Bool, P₀.real {x} • ψ x) =
        (1 / 4 : ℝ) • (ψ (true, true) + ψ (true, false) + ψ (false, true) + ψ (false, false)) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hP₀_apply, ← smul_add]
      congr 1; abel
    rw [hsum]
    simp only [ψ]
    ext i; fin_cases i <;> simp [b]
  refine ⟨P₀, hP₀_prob, θ, hθ_zero, ?_⟩
  intro T_hat hT_meas
  have hI_eq : ∫ ω, ‖ψ ω‖ ^ 2 ∂P₀ = 2 := by
    simp_rw [hψ_norm_sq]
    rw [integral_const, probReal_univ, one_smul]
  rw [← hI_eq]
  refine local_asymptotic_minimax_influence_le hψ_meas hψ_sq_int hθ_zero (fun Δ B _ hB _ ↦ ?_)
    hT_meas
  let A_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ ∫ ω, ⟪u, Δ ω⟫_ℝ • ψ ω ∂P₀
      map_add' := fun u v ↦ by
        simp_rw [inner_add_left, add_smul]
        exact integral_add (Integrable.of_finite) (Integrable.of_finite)
      map_smul' := fun c u ↦ by
        simp_rw [real_inner_smul_left, RingHom.id_apply, mul_smul]
        exact integral_smul c _ }
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := A_lin.toContinuousLinearMap
  refine ⟨A, ?_, fun _ ↦ rfl⟩
  have h0B : 0 ≤ B := le_trans (norm_nonneg (Δ (true, true))) (hB (true, true))
  have hev_eq : (fun u ↦ θ (linearTiltMeasure P₀ Δ u)) =ᶠ[𝓝 0] fun u ↦ θ P₀ + A u := by
    by_cases hB0 : B = 0
    · refine Eventually.of_forall fun u ↦ ?_
      have hΔ0 : Δ = 0 := funext fun ω ↦ norm_le_zero_iff.mp (hB0 ▸ hB ω)
      subst hΔ0
      simp [A, A_lin]
    · have hB_pos : 0 < B := lt_of_le_of_ne h0B (Ne.symm hB0)
      have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((2 * B)⁻¹) ∈ 𝓝 0 :=
        Metric.ball_mem_nhds 0 (by positivity)
      filter_upwards [hball] with u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hu_le : B * ‖u‖ ≤ 1 / 2 := by
        have h1 : B * ‖u‖ < B * (2 * B)⁻¹ := mul_lt_mul_of_pos_left hu hB_pos
        have h2 : B * (2 * B)⁻¹ = 1 / 2 := by field_simp [hB_pos.ne']
        linarith
      dsimp [θ]
      rw [linearTiltMeasure_def, integral_withDensity_eq_integral_toReal_smul
        Measurable.of_discrete (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hcongr : ∀ ω : Bool × Bool,
          (ENNReal.ofReal (linearTiltWeight Δ u ω)).toReal • ψ ω =
            ψ ω + ⟪u, Δ ω⟫_ℝ • ψ ω := fun ω ↦ by
        have hnn : 0 ≤ linearTiltWeight Δ u ω := by linarith [half_le_linearTiltWeight hB hu_le ω]
        rw [ENNReal.toReal_ofReal hnn, linearTiltWeight_def, add_smul, one_smul]
      simp_rw [hcongr]
      exact integral_add (Integrable.of_finite) (Integrable.of_finite)
  have hderiv0 : HasFDerivAt (fun u ↦ θ P₀ + A u) A 0 :=
    A.hasFDerivAt.const_add (θ P₀)
  exact hderiv0.congr_of_eventuallyEq hev_eq

end Witness

end InformationTheory
