module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.DirichletThouless
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Thouless Formula for Analytic Quasiperiodic Schrödinger Operators

This module completes the proof of the Thouless–Avron–Simon–Craig–Simon formula relating the
Lyapunov exponent $L(\alpha, A^{(E, v)}_0)$ of an analytic $1$-periodic quasiperiodic Schrödinger
transfer cocycle to the logarithmic potential of its Integrated Density of States measure
$dN_{\alpha, v}$ for all complex energies $E \in \mathbb{C}$.

Building on the off-real-axis formula (`Dynamics.thouless_lyapunov_ids_formula_im_ne_zero` in
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.DirichletThouless`), the extension to real
energies ($\mathrm{Im}\, E = 0$) follows Craig–Simon (1983):

1. Monotone convergence along vertical approximations $E_0 + i / (n + 1)$ simultaneously shows
   that $dN_{\alpha, v}(\{E_0\}) = 0$, that $t \mapsto \log \|E_0 - t\|$ is integrable, and that
   $\int \log \|E_0 - t\|\, dN_{\alpha, v}(t) \le L(\alpha, A^{(E_0, v)}_0)$.
2. Jensen's formula applied to entire $\mathrm{SL}(2, \mathbb{C})$ matrix-entry functions gives
   circle-average subharmonicity $L(E_0) \le \frac{1}{2\pi} \int_0^{2\pi} L(E_0 + r e^{i\theta})\,
   d\theta$, which by Tonelli's theorem and the exact circle average of $\log \|w - t\|$ equals
   $\int \log(\max(r, \|E_0 - t\|))\, dN_{\alpha, v}(t)$. Dominated convergence as $r \downarrow 0$
   yields the matching upper bound.

## Main declarations

- `Dynamics.thouless_lyapunov_ids_formula_proof`: complete proof of the Thouless formula for all
  complex energies $E \in \mathbb{C}$.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PaperLib.Dynamics
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Craig–Simon Extension to the Real Axis (`Im E = 0`) -/

section RealAxis

private lemma exists_support_bound_idsMeasure {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) :
    ∃ R : ℝ, 0 ≤ R ∧ idsMeasure α v (Icc (-R) R)ᶜ = 0 := by
  obtain ⟨M, hM0, hM⟩ := analyticPotential_norm_bound hv
  exact ⟨2 + M, by linarith, idsMeasure_compl_Icc_eq_zero hα hv hM0 hM⟩

private lemma integrable_log_norm_and_tendsto_vertical {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E₀ : ℝ) :
    idsMeasure α v {E₀} = 0 ∧
      Integrable (fun t : ℝ ↦ Real.log ‖(E₀ : ℂ) - (t : ℂ)‖) (idsMeasure α v) ∧
      Tendsto (fun n : ℕ ↦
        TransferCocycle.complexifiedLyapunov α
          (qpSchrodingerCocycle ((E₀ : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) v) 0)
        atTop (𝓝 (∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂(idsMeasure α v))) := by
  let μ := idsMeasure α v
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_idsMeasure hv α
  obtain ⟨R, hR0, hcomp⟩ := exists_support_bound_idsMeasure hα hv
  let K : ℝ := |E₀| + R + 2
  have hK_gt1 : 1 < K := by dsimp [K]; linarith [abs_nonneg E₀]
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK_gt1
  let η : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by dsimp [η]; positivity
  have hη_le1 : ∀ n : ℕ, η n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let w : ℕ → ℂ := fun n ↦ (E₀ : ℂ) + (η n : ℂ) * Complex.I
  have hw_im : ∀ n : ℕ, (w n).im = η n := fun n ↦ by simp [w]
  have hw_im_ne : ∀ n : ℕ, (w n).im ≠ 0 := fun n ↦ by rw [hw_im]; exact (hη_pos n).ne'
  have hnorm_sq : ∀ (n : ℕ) (t : ℝ), ‖w n - (t : ℂ)‖ ^ 2 = (E₀ - t) ^ 2 + η n ^ 2 := fun n t ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (w n - (t : ℂ)).re = E₀ - t := by simp [w]
    have him : (w n - (t : ℂ)).im = η n := by simp [w]
    rw [hre, him]; ring
  have hnorm_pos : ∀ (n : ℕ) (t : ℝ), 0 < ‖w n - (t : ℂ)‖ := fun n t ↦ by
    have h1 : η n ≤ ‖w n - (t : ℂ)‖ := by
      simpa [w, abs_of_pos (hη_pos n)] using Complex.abs_im_le_norm (w n - (t : ℂ))
    exact (hη_pos n).trans_le h1
  have hnorm_lt_K : ∀ (n : ℕ), ∀ t ∈ Icc (-R) R, ‖w n - (t : ℂ)‖ < K := fun n t ht ↦ by
    have ht_abs : |t| ≤ R := abs_le.mpr ht
    rw [show w n - (t : ℂ) = ((E₀ - t : ℝ) : ℂ) + (η n : ℂ) * Complex.I by
      dsimp [w]; push_cast; ring]
    calc ‖((E₀ - t : ℝ) : ℂ) + (η n : ℂ) * Complex.I‖
        ≤ ‖((E₀ - t : ℝ) : ℂ)‖ + ‖(η n : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |E₀ - t| + η n := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hη_pos n)]
      _ < K := by dsimp [K]; linarith [abs_sub E₀ t, ht_abs, hη_le1 n]
  let g : ℕ → ℝ → ℝ := fun n t ↦ if t ∈ Icc (-R) R then Real.log K - Real.log ‖w n - (t : ℂ)‖ else 0
  have hg_nonneg : ∀ n t, 0 ≤ g n t := fun n t ↦ by
    dsimp [g]
    split_ifs with ht
    · exact sub_nonneg.mpr (Real.log_le_log (hnorm_pos n t) (hnorm_lt_K n t ht).le)
    · exact le_rfl
  have hg_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ t : ℝ, g m t ≤ g n t := fun m n hmn t ↦ by
    dsimp [g]
    split_ifs with ht
    · have hη_le : η n ≤ η m := inv_anti₀ (by positivity) (by gcongr)
      have hsq : ‖w n - (t : ℂ)‖ ^ 2 ≤ ‖w m - (t : ℂ)‖ ^ 2 := by
        rw [hnorm_sq, hnorm_sq]
        nlinarith [hη_pos n, hη_pos m]
      have hle : ‖w n - (t : ℂ)‖ ≤ ‖w m - (t : ℂ)‖ := by
        nlinarith [norm_nonneg (w n - (t : ℂ)), norm_nonneg (w m - (t : ℂ))]
      linarith [Real.log_le_log (hnorm_pos n t) hle]
    · exact le_rfl
  let G : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (g n t)
  have hG_meas : ∀ n : ℕ, Measurable (G n) := fun n ↦ by
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.ite measurableSet_Icc ?_ measurable_const
    exact measurable_const.sub
      (Real.measurable_log.comp (continuous_norm.measurable.comp
        (measurable_const.sub Complex.continuous_ofReal.measurable)))
  have hG_mono : Monotone G := fun _ _ hmn t ↦ ENNReal.ofReal_le_ofReal (hg_mono hmn t)
  let Glim : ℝ → ℝ≥0∞ := fun t ↦
    if t ∈ Icc (-R) R then
      (if t = E₀ then ⊤ else ENNReal.ofReal (Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖))
    else 0
  have hGlim_eq : Glim = fun t ↦ ⨆ n : ℕ, G n t := by
    ext t
    dsimp [Glim]
    split_ifs with ht htE
    · subst htE
      symm
      rw [eq_top_iff]
      refine le_of_forall_lt fun b hb ↦ ?_
      let n : ℕ := ⌈Real.exp b.toReal⌉₊
      refine lt_of_lt_of_le ?_ (le_iSup (fun k ↦ G k t) n)
      have hgn : g n t = Real.log K + Real.log ((n : ℝ) + 1) := by
        dsimp [g, w, η]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), add_sub_cancel_left, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity), Real.log_inv]
        ring
      have hgt : b.toReal < g n t := by
        rw [hgn]
        have h1 : Real.exp b.toReal < (n : ℝ) + 1 :=
          lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
        have h2 : b.toReal < Real.log ((n : ℝ) + 1) := by
          rw [← Real.log_exp b.toReal]
          exact Real.log_lt_log (Real.exp_pos _) h1
        linarith
      rw [show G n t = ENNReal.ofReal (g n t) from rfl, ← ENNReal.ofReal_toReal hb.ne]
      exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hgt) |>.mpr hgt
    · have ht_ne : ‖(E₀ : ℂ) - (t : ℂ)‖ ≠ 0 := by
        rw [norm_ne_zero_iff, sub_ne_zero]
        exact fun h ↦ htE (Complex.ofReal_injective h).symm
      have hη_t0 : Tendsto η atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have hw_t : Tendsto (fun n : ℕ ↦ w n - (t : ℂ)) atTop (𝓝 ((E₀ : ℂ) - (t : ℂ))) := by
        have h1 : Tendsto w atTop (𝓝 ((E₀ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
          tendsto_const_nhds.add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hη_t0).mul tendsto_const_nhds)
        simpa using h1.sub tendsto_const_nhds
      have hgt : Tendsto (fun n : ℕ ↦ g n t) atTop
          (𝓝 (Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖)) := by
        have h1 := (tendsto_const_nhds (x := Real.log K)).sub
          ((Real.continuousAt_log ht_ne).tendsto.comp
            (continuous_norm.continuousAt.tendsto.comp hw_t))
        exact h1.congr fun n ↦ by simp only [g, ht, ↓reduceIte, Function.comp_apply]
      have hGt : Tendsto (fun n : ℕ ↦ G n t) atTop
          (𝓝 (ENNReal.ofReal (Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgt
      exact tendsto_nhds_unique hGt (tendsto_atTop_iSup fun m n hmn ↦ hG_mono hmn t)
    · simp only [G, g, ht, ↓reduceIte, ENNReal.ofReal_zero, ciSup_const]
  have hint_g : ∀ n : ℕ, Integrable (g n) μ ∧
      ∫ t : ℝ, g n t ∂μ = Real.log K -
        TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0 := fun n ↦ by
    obtain ⟨hint_w, hthou_w⟩ := thouless_lyapunov_ids_formula_im_ne_zero hα hv (hw_im_ne n)
    have hae : g n =ᵐ[μ] fun t : ℝ ↦ Real.log K - Real.log ‖w n - (t : ℂ)‖ := by
      filter_upwards [ae_iff.mpr hcomp] with t ht
      simp only [g, ht, ↓reduceIte]
    have hint' : Integrable (fun t : ℝ ↦ Real.log K - Real.log ‖w n - (t : ℂ)‖) μ :=
      (integrable_const (Real.log K)).sub hint_w
    refine ⟨hint'.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_sub (integrable_const _) hint_w, integral_const,
      probReal_univ, one_smul, ← hthou_w]
  have hlint_G : ∀ n : ℕ, ∫⁻ t : ℝ, G n t ∂μ =
      ENNReal.ofReal (Real.log K -
        TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_g n).1 (Eventually.of_forall (hg_nonneg n)),
      (hint_g n).2]
  have hlint_Glim : ∫⁻ t : ℝ, Glim t ∂μ =
      ⨆ n : ℕ, ENNReal.ofReal (Real.log K -
        TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0) := by
    rw [hGlim_eq, lintegral_iSup hG_meas hG_mono]
    exact iSup_congr hlint_G
  have hlint_le : ∫⁻ t : ℝ, Glim t ∂μ ≤ ENNReal.ofReal (Real.log K) := by
    rw [hlint_Glim]
    refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
    have hLnn : 0 ≤ TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0 := by
      rw [TransferCocycle.complexifiedLyapunov_apply]
      exact TransferCocycle.qpLyapunov_nonneg α _
    linarith
  have hlint_lt_top : ∫⁻ t : ℝ, Glim t ∂μ < ⊤ := hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hμ_sing : μ {E₀} = 0 := by
    by_cases hE_mem : E₀ ∈ Icc (-R) R
    · by_contra hne
      have htop : ∫⁻ t : ℝ, Glim t ∂μ = ⊤ := by
        rw [eq_top_iff]
        calc ⊤ = ⊤ * μ {E₀} := (ENNReal.top_mul hne).symm
          _ = ∫⁻ _ in ({E₀} : Set ℝ), (⊤ : ℝ≥0∞) ∂μ := by rw [setLIntegral_const]
          _ = ∫⁻ t in ({E₀} : Set ℝ), Glim t ∂μ := by
              refine setLIntegral_congr_fun (measurableSet_singleton E₀) fun t ht ↦ ?_
              rw [mem_singleton_iff.mp ht]; simp only [Glim, hE_mem, ↓reduceIte]
          _ ≤ ∫⁻ t : ℝ, Glim t ∂μ := setLIntegral_le_lintegral _ _
      exact hlint_lt_top.ne htop
    · exact measure_mono_null (singleton_subset_iff.mpr hE_mem) hcomp
  have hae_good : ∀ᵐ t : ℝ ∂μ, t ∈ Icc (-R) R ∧ t ≠ E₀ := by
    refine (ae_iff.mpr hcomp).and ?_
    rw [ae_iff]
    simpa [not_not] using hμ_sing
  have hsub_nonneg : ∀ t ∈ Icc (-R) R, t ≠ E₀ → 0 ≤ Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ :=
    fun t ht hne ↦ by
      have hpos : 0 < ‖(E₀ : ℂ) - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        hne (Complex.ofReal_injective h).symm)
      have hlt : ‖(E₀ : ℂ) - (t : ℂ)‖ < K := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have ht_abs : |t| ≤ R := abs_le.mpr ht
        dsimp [K]; linarith [abs_sub E₀ t, ht_abs]
      exact sub_nonneg.mpr (Real.log_le_log hpos hlt.le)
  have hsub_int : Integrable (fun t : ℝ ↦ Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖) μ := by
    have hmeas : Measurable (fun t : ℝ ↦ Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖) :=
      measurable_const.sub (Real.measurable_log.comp
        (continuous_norm.measurable.comp
          (measurable_const.sub Complex.continuous_ofReal.measurable)))
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae_eq : (fun t : ℝ ↦ ‖Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖‖ₑ) =ᵐ[μ] Glim := by
      filter_upwards [hae_good] with t ⟨ht, hne⟩
      rw [Real.eNorm_eq_ofReal (hsub_nonneg t ht hne)]
      simp only [Glim, ht, hne, ↓reduceIte]
    rw [lintegral_congr_ae hae_eq]
    exact hlint_lt_top
  have hlog_int : Integrable (fun t : ℝ ↦ Real.log ‖(E₀ : ℂ) - (t : ℂ)‖) μ :=
    ((integrable_const (Real.log K)).sub hsub_int).congr
      (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
  have hGlim_ofReal : ∫⁻ t : ℝ, Glim t ∂μ =
      ENNReal.ofReal (Real.log K - ∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂μ) := by
    have hae_eq : Glim =ᵐ[μ]
        fun t : ℝ ↦ ENNReal.ofReal (Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖) := by
      filter_upwards [hae_good] with t ⟨ht, hne⟩
      simp only [Glim, ht, hne, ↓reduceIte]
    rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hsub_int
      (hae_good.mono fun t ⟨ht, hne⟩ ↦ hsub_nonneg t ht hne),
      integral_sub (integrable_const _) hlog_int, integral_const, probReal_univ, one_smul]
  have hmono_seq : Monotone (fun n : ℕ ↦
      ENNReal.ofReal (Real.log K -
        TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0)) :=
    fun m n hmn ↦ by
    dsimp only
    rw [← hlint_G m, ← hlint_G n]
    exact lintegral_mono fun t ↦ hG_mono hmn t
  have htend_enn : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.log K -
        TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0))
      atTop (𝓝 (ENNReal.ofReal (Real.log K - ∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂μ))) := by
    rw [← hGlim_ofReal, hlint_Glim]
    exact tendsto_atTop_iSup hmono_seq
  have htend_sub : Tendsto (fun n : ℕ ↦
      Real.log K - TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0)
      atTop (𝓝 (Real.log K - ∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂μ)) := by
    have hnn_lim : 0 ≤ Real.log K - ∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂μ := by
      rw [show Real.log K - ∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂μ =
          ∫ t : ℝ, (Real.log K - Real.log ‖(E₀ : ℂ) - (t : ℂ)‖) ∂μ by
        rw [integral_sub (integrable_const _) hlog_int, integral_const, probReal_univ, one_smul]]
      exact integral_nonneg_of_ae (hae_good.mono fun t ⟨ht, hne⟩ ↦ hsub_nonneg t ht hne)
    have hnn_n : ∀ n : ℕ, 0 ≤ Real.log K -
        TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0 := fun n ↦ by
      rw [← (hint_g n).2]
      exact integral_nonneg (hg_nonneg n)
    have htoReal := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp htend_enn
    rw [ENNReal.toReal_ofReal hnn_lim] at htoReal
    exact htoReal.congr fun n ↦ ENNReal.toReal_ofReal (hnn_n n)
  have htend_L : Tendsto (fun n : ℕ ↦
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (w n) v) 0)
      atTop (𝓝 (∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂μ)) := by
    have h1 := tendsto_const_nhds (x := Real.log K) |>.sub htend_sub
    simpa only [sub_sub_cancel] using h1
  exact ⟨hμ_sing, hlog_int, htend_L⟩

private lemma continuous_qpIterate_energy_phase {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) :
    ∀ m : ℕ, Continuous (fun p : ℂ × ℝ ↦
      (TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle p.1 v) 0) (m : ℤ) p.2 : Mat2ℂ))
  | 0 => continuous_const
  | m + 1 => by
    have hstep : Continuous (fun p : ℂ × ℝ ↦
        (qpSchrodingerCocycle p.1 v ((p.2 + (m : ℝ) * α : ℝ) : ℂ) : Mat2ℂ)) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp only [coe_qpSchrodingerCocycle, Matrix.of_apply]
      · exact continuous_fst.sub
          ((analyticPotential_continuous_real hv).comp (continuous_snd.add continuous_const))
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    have hrec : (fun p : ℂ × ℝ ↦
        (TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle p.1 v) 0)
          ((m + 1 : ℕ) : ℤ) p.2 : Mat2ℂ)) =
        fun p : ℂ × ℝ ↦
          (qpSchrodingerCocycle p.1 v ((p.2 + (m : ℝ) * α : ℝ) : ℂ) : Mat2ℂ) *
            (TransferCocycle.qpIterate α
              (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle p.1 v) 0)
              (m : ℤ) p.2 : Mat2ℂ) := by
      ext p i j
      rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul,
        TransferCocycle.complexifiedSlice_zero_apply]
    rw [hrec]
    exact hstep.mul (continuous_qpIterate_energy_phase hv α m)

private lemma differentiable_qpIterate_energy {v : ℂ → ℂ} (α x : ℝ) :
    ∀ m : ℕ, Differentiable ℂ (fun w : ℂ ↦
      (TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle w v) 0) (m : ℤ) x : Mat2ℂ))
  | 0 => differentiable_const _
  | m + 1 => by
    have hstep : Differentiable ℂ (fun w : ℂ ↦
        (qpSchrodingerCocycle w v ((x + (m : ℝ) * α : ℝ) : ℂ) : Mat2ℂ)) := by
      refine differentiable_pi.mpr fun i ↦ differentiable_pi.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp only [coe_qpSchrodingerCocycle, Matrix.of_apply]
      · exact differentiable_id.sub (differentiable_const _)
      · exact differentiable_const _
      · exact differentiable_const _
      · exact differentiable_const _
    have hmul : Differentiable ℂ (fun w : ℂ ↦
        (qpSchrodingerCocycle w v ((x + (m : ℝ) * α : ℝ) : ℂ) : Mat2ℂ) *
          (TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle w v) 0)
            (m : ℤ) x : Mat2ℂ)) := by
      refine differentiable_pi.mpr fun i ↦ differentiable_pi.mpr fun j ↦ ?_
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : ∀ a b : Fin 2, Differentiable ℂ (fun w : ℂ ↦
          (qpSchrodingerCocycle w v ((x + (m : ℝ) * α : ℝ) : ℂ) : Mat2ℂ) a b) := fun a b ↦
        (differentiable_pi.mp ((differentiable_pi.mp hstep) a)) b
      have h2 : ∀ a b : Fin 2, Differentiable ℂ (fun w : ℂ ↦
          (TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle w v) 0)
            (m : ℤ) x : Mat2ℂ) a b) := fun a b ↦
        (differentiable_pi.mp ((differentiable_pi.mp (differentiable_qpIterate_energy α x m)) a)) b
      exact ((h1 i 0).mul (h2 0 j)).add ((h1 i 1).mul (h2 1 j))
    have hrec : (fun w : ℂ ↦
        (TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle w v) 0)
          ((m + 1 : ℕ) : ℤ) x : Mat2ℂ)) =
        fun w : ℂ ↦
          (qpSchrodingerCocycle w v ((x + (m : ℝ) * α : ℝ) : ℂ) : Mat2ℂ) *
            (TransferCocycle.qpIterate α
              (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle w v) 0)
              (m : ℤ) x : Mat2ℂ) := by
      ext w i j
      rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul,
        TransferCocycle.complexifiedSlice_zero_apply]
    rw [hrec]
    exact hmul

private lemma integral_log_norm_le_lyapunov {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E₀ : ℝ) :
    ∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂(idsMeasure α v) ≤
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E₀ : ℂ) v) 0 := by
  have hvert := (integrable_log_norm_and_tendsto_vertical hα hv E₀).2.2
  rw [TransferCocycle.complexifiedLyapunov_apply, TransferCocycle.qpLyapunov_def]
  refine le_csInf ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  let Lm : ℂ → ℝ := fun w ↦
    (∫ x in (0 : ℝ)..1,
      Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle w v) 0)
        (m : ℤ) x : Mat2ℂ)‖) / (m : ℝ)
  have hLm_cont : Continuous Lm := by
    have hlog : Continuous (fun p : ℂ × ℝ ↦
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle p.1 v) 0)
          (m : ℤ) p.2 : Mat2ℂ)‖) :=
      (continuous_norm.comp (continuous_qpIterate_energy_phase hv α m)).log fun p ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hlog 0 1).div_const (m : ℝ)
  have hw_tendsto : Tendsto (fun n : ℕ ↦
      (E₀ : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) atTop (𝓝 (E₀ : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul tendsto_const_nhds)
  have hle_n : ∀ n : ℕ,
      TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle ((E₀ : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) v) 0 ≤
        Lm ((E₀ : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) := fun n ↦ by
    rw [TransferCocycle.complexifiedLyapunov_apply, TransferCocycle.qpLyapunov_def]
    refine csInf_le ⟨0, ?_⟩ ⟨m, hm, rfl⟩
    rintro _ ⟨k, _, rfl⟩
    exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) (Nat.cast_nonneg k)
  exact le_of_tendsto_of_tendsto hvert (hLm_cont.continuousAt.tendsto.comp hw_tendsto)
    (Eventually.of_forall hle_n)

private lemma exists_unit_vectors_inner_eq_norm (M : Mat2ℂ) (hM : 1 ≤ ‖M‖) :
    ∃ u v : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ⟪u, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v⟫_ℂ = (‖M‖ : ℂ) := by
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  have hT_norm : ‖T‖ = ‖M‖ := Matrix.l2_opNorm_toEuclideanCLM M
  obtain ⟨v, hvS, hvmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).exists_isMaxOn
    ⟨EuclideanSpace.single 0 1, by simp⟩ (continuous_norm.comp T.continuous).continuousOn
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
  have hTv_eq : ‖T v‖ = ‖M‖ := by
    refine le_antisymm (by simpa [hT_norm, hv_norm] using T.le_opNorm v) ?_
    rw [← hT_norm]; refine T.opNorm_le_bound (norm_nonneg (T v)) fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hy'S : (((‖y‖ : ℂ)⁻¹) • y) ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
      have hle : ‖T (((‖y‖ : ℂ)⁻¹) • y)‖ ≤ ‖T v‖ := isMaxOn_iff.mp hvmax _ hy'S
      rw [T.map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy_pos.le] at hle
      rw [mul_comm]; exact (inv_mul_le_iff₀ hy_pos).mp hle
  have hTv_pos : 0 < ‖T v‖ := by linarith
  let u : EuclideanSpace ℂ (Fin 2) := ((‖T v‖ : ℂ)⁻¹) • (T v)
  refine ⟨u, v, ?_, hv_norm, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTv_pos.le,
      inv_mul_cancel₀ hTv_pos.ne']
  · change ⟪((‖T v‖ : ℂ)⁻¹) • T v, T v⟫_ℂ = (‖M‖ : ℂ)
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
    have hne : (‖T v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTv_pos.ne'
    exact (by field_simp : (‖T v‖ : ℂ)⁻¹ * (‖T v‖ : ℂ) ^ 2 = (‖T v‖ : ℂ)).trans (by rw [hTv_eq])

private lemma log_norm_entire_sl2_le_circleAverage {F : ℂ → SL2ℂ}
    (hF : Differentiable ℂ (fun w : ℂ ↦ (F w : Mat2ℂ))) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.log ‖(F c : Mat2ℂ)‖ ≤ Real.circleAverage (fun w ↦ Real.log ‖(F w : Mat2ℂ)‖) c r := by
  have hM1 : 1 ≤ ‖(F c : Mat2ℂ)‖ := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _
  obtain ⟨u, v, hu, hv, huv⟩ := exists_unit_vectors_inner_eq_norm (F c : Mat2ℂ) hM1
  let g : ℂ → ℂ := fun w ↦ ⟪u, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F w : Mat2ℂ) v⟫_ℂ
  have hg_diff : Differentiable ℂ g := by
    have hg_eq : g = fun w : ℂ ↦
        ∑ i : Fin 2, starRingEnd ℂ (u i) * ∑ j : Fin 2, (F w : Mat2ℂ) i j * v j := by
      ext w
      simp only [g, PiLp.inner_apply, Matrix.toEuclideanCLM_apply_apply, RCLike.inner_apply']
    rw [hg_eq]
    have hentry : ∀ i j : Fin 2, Differentiable ℂ (fun w : ℂ ↦ (F w : Mat2ℂ) i j) := fun i j ↦
      (differentiable_pi.mp ((differentiable_pi.mp hF) i)) j
    simp only [Fin.sum_univ_two]
    exact ((differentiable_const _).mul
        (((hentry 0 0).mul (differentiable_const _)).add
          ((hentry 0 1).mul (differentiable_const _)))).add
      ((differentiable_const _).mul
        (((hentry 1 0).mul (differentiable_const _)).add
          ((hentry 1 1).mul (differentiable_const _))))
  have hg_an : AnalyticOnNhd ℂ g (closedBall c |r|) := fun z _ ↦ hg_diff.analyticAt z
  have hg_c : g c = (‖(F c : Mat2ℂ)‖ : ℂ) := huv
  have hg_c_ne : g c ≠ 0 := by rw [hg_c, Complex.ofReal_ne_zero]; linarith
  have hg_le : ∀ w : ℂ, ‖g w‖ ≤ ‖(F w : Mat2ℂ)‖ := fun w ↦ by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hu, one_mul, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F w : Mat2ℂ)]
    simpa [hv] using (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F w : Mat2ℂ)).le_opNorm v
  have hjensen := hg_an.circleAverage_log_norm hg_c_ne
  have hsum_nn : 0 ≤ ∑ᶠ x : ℂ,
      (MeromorphicOn.divisor g (closedBall c |r|) x : ℝ) * Real.log (r * ‖c - x‖⁻¹) := by
    refine finsum_nonneg fun x ↦ ?_
    by_cases hx : x ∈ closedBall c |r|
    · by_cases hxc : x = c
      · subst hxc
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an hx,
          (hg_an x hx).analyticOrderAt_eq_zero.mpr hg_c_ne]
        simp
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_an x) ?_
        have hpos : 0 < ‖c - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxc))
        have hle : ‖c - x‖ ≤ r := by
          rw [abs_of_pos hr, mem_closedBall, dist_eq_norm'] at hx
          exact hx
        exact Real.log_nonneg ((le_mul_inv_iff₀ hpos).mpr (by linarith))
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hx]
      simp
  have hlog_c : Real.log ‖(F c : Mat2ℂ)‖ ≤ Real.circleAverage (fun w ↦ Real.log ‖g w‖) c r := by
    rw [hjensen, hg_c, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hF_ci : CircleIntegrable (fun w ↦ Real.log ‖(F w : Mat2ℂ)‖) c r := by
    have hcont : Continuous (fun w : ℂ ↦ Real.log ‖(F w : Mat2ℂ)‖) :=
      (continuous_norm.comp hF.continuous).log fun w ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
    exact hcont.continuousOn.circleIntegrable hr.le
  have hg_ci : CircleIntegrable (fun w ↦ Real.log ‖g w‖) c r :=
    (hg_an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  refine hlog_c.trans (Real.circleAverage_mono hg_ci hF_ci fun w _ ↦ ?_)
  by_cases hgw : g w = 0
  · rw [hgw, norm_zero, Real.log_zero]
    exact Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  · exact Real.log_le_log (norm_pos_iff.mpr hgw) (hg_le w)

private lemma lyapunov_le_circleAverage {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α E₀ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E₀ : ℂ) v) 0 ≤
      Real.circleAverage (fun w : ℂ ↦
        TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle w v) 0) (E₀ : ℂ) r := by
  obtain ⟨M, hM0, hM⟩ := analyticPotential_norm_bound hv
  let L : ℂ → ℝ := fun w ↦ TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle w v) 0
  let Lm : ℕ → ℂ → ℝ := fun m w ↦
    (∫ x in (0 : ℝ)..1,
      Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle w v) 0)
        ((m + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) / ((m + 1 : ℕ) : ℝ)
  have hLm_tendsto : ∀ w : ℂ, Tendsto (fun m : ℕ ↦ Lm m w) atTop (𝓝 (L w)) := fun w ↦ by
    have hA := isAnalyticCocycle_qpSchrodingerCocycle hv w
    have h0 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ :=
      ⟨neg_lt_zero.mpr (isAnalyticPotential_iff.mp hv).1, (isAnalyticPotential_iff.mp hv).1⟩
    have ht := (TransferCocycle.tendsto_qpLyapunov α (hA.continuous_complexifiedSlice h0)
      (hA.periodic_complexifiedSlice h0)).comp (tendsto_add_atTop_nat 1)
    rw [← TransferCocycle.complexifiedLyapunov_apply] at ht
    exact ht.congr fun _ ↦ rfl
  have hLm_le : ∀ m : ℕ, Lm m (E₀ : ℂ) ≤ Real.circleAverage (Lm m) (E₀ : ℂ) r := fun m ↦ by
    let n := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let Ψ : ℝ → ℝ → ℝ := fun x θ ↦
      Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v) 0)
        (n : ℤ) x : Mat2ℂ)‖
    have hΨ_cont : Continuous (Function.uncurry Ψ) := by
      have hmat : Continuous (fun p : ℝ × ℝ ↦
          (TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice
              (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r p.2) v) 0)
            (n : ℤ) p.1 : Mat2ℂ)) :=
        (continuous_qpIterate_energy_phase hv α n).comp
          ((continuous_circleMap (E₀ : ℂ) r).comp continuous_snd |>.prodMk continuous_fst)
      exact (continuous_norm.comp hmat).log fun _ ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E₀ : ℂ) v) 0)
          (n : ℤ) x : Mat2ℂ)‖ ≤
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Ψ x θ := fun x _ ↦ by
      have h := log_norm_entire_sl2_le_circleAverage
        (F := fun w : ℂ ↦ TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle w v) 0) (n : ℤ) x)
        (differentiable_qpIterate_energy α x n) (E₀ : ℂ) hr0
      simpa only [Real.circleAverage_def, smul_eq_mul, Ψ] using h
    have hcont_lhs : Continuous (fun x : ℝ ↦
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E₀ : ℂ) v) 0)
          (n : ℤ) x : Mat2ℂ)‖) :=
      (continuous_norm.comp ((continuous_qpIterate_energy_phase hv α n).comp
        (continuous_const.prodMk continuous_id))).log fun _ ↦
          ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
    have hcont_rhs : Continuous (fun x : ℝ ↦
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Ψ x θ) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨ_cont
          0 (2 * Real.pi))
    have hint_le : (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E₀ : ℂ) v) 0)
          (n : ℤ) x : Mat2ℂ)‖) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (∫ x in (0 : ℝ)..1, Ψ x θ) := by
      refine (intervalIntegral.integral_mono_on zero_le_one (hcont_lhs.intervalIntegrable 0 1)
        (hcont_rhs.intervalIntegrable 0 1) hpt).trans_eq ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact MeasureTheory.intervalIntegral_intervalIntegral_swap <|
        (hΨ_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    dsimp only [Lm]
    rw [Real.circleAverage_def, smul_eq_mul]
    calc (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E₀ : ℂ) v) 0)
            (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ)
        ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (∫ x in (0 : ℝ)..1, Ψ x θ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hint_le hn_pos.le
      _ = (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, ((∫ x in (0 : ℝ)..1, Ψ x θ) / (n : ℝ)) := by
          rw [intervalIntegral.integral_div]; ring
  let C₀ : ℝ := |E₀| + M + 3
  have hC₀_ge : 1 ≤ C₀ := by dsimp [C₀]; linarith [abs_nonneg E₀]
  have hstep_bound : ∀ (θ x : ℝ),
      ‖(qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v (x : ℂ) : Mat2ℂ)‖ ≤ C₀ := fun θ x ↦ by
    have hsum := l2_opNorm_fin_two_le_sum
      (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v (x : ℂ) : Mat2ℂ)
    rw [coe_qpSchrodingerCocycle] at hsum ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_one,
      norm_zero, add_zero] at hsum
    have hcm : ‖circleMap (E₀ : ℂ) r θ‖ ≤ |E₀| + 1 := by
      have h1 : ‖circleMap (E₀ : ℂ) r θ - (E₀ : ℂ)‖ = r := by
        rw [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2 := norm_add_le (E₀ : ℂ) (circleMap (E₀ : ℂ) r θ - (E₀ : ℂ))
      rw [add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, h1] at h2
      linarith
    have hsub : ‖circleMap (E₀ : ℂ) r θ - v (x : ℂ)‖ ≤ |E₀| + 1 + M := by
      calc ‖circleMap (E₀ : ℂ) r θ - v (x : ℂ)‖
          ≤ ‖circleMap (E₀ : ℂ) r θ‖ + ‖v (x : ℂ)‖ := norm_sub_le _ _
        _ ≤ |E₀| + 1 + M := add_le_add hcm (hM x)
    dsimp [C₀]; linarith
  have hiter_bound : ∀ (n : ℕ) (θ x : ℝ),
      ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v) 0)
        (n : ℤ) x : Mat2ℂ)‖ ≤ C₀ ^ n := fun n θ x ↦ by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, TransferCocycle.qpIterate_zero, Matrix.SpecialLinearGroup.coe_one,
        pow_zero]
      exact Matrix.l2_opNorm_one_le
    | succ k ih =>
      rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul,
        TransferCocycle.complexifiedSlice_zero_apply, pow_succ']
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hstep_bound θ (x + (k : ℝ) * α)) ih (norm_nonneg _) (by positivity))
  have hLm_bound : ∀ (m : ℕ) (θ : ℝ), ‖Lm m (circleMap (E₀ : ℂ) r θ)‖ ≤ Real.log C₀ := fun m θ ↦ by
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hnn : 0 ≤ Lm m (circleMap (E₀ : ℂ) r θ) := div_nonneg
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) hn_pos.le
    rw [Real.norm_of_nonneg hnn]
    have hcont_x : Continuous (fun x : ℝ ↦
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v) 0)
          ((m + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) :=
      (continuous_norm.comp ((continuous_qpIterate_energy_phase hv α (m + 1)).comp
        (continuous_const.prodMk continuous_id))).log fun _ ↦
          ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
    have hint_le : (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v) 0)
          ((m + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) ≤ ((m + 1 : ℕ) : ℝ) * Real.log C₀ := by
      calc (∫ x in (0 : ℝ)..1,
            Real.log ‖(TransferCocycle.qpIterate α
              (TransferCocycle.complexifiedSlice
                (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v) 0)
              ((m + 1 : ℕ) : ℤ) x : Mat2ℂ)‖)
          ≤ ∫ _ in (0 : ℝ)..1, (((m + 1 : ℕ) : ℝ) * Real.log C₀) :=
            intervalIntegral.integral_mono_on zero_le_one (hcont_x.intervalIntegrable 0 1)
              (intervalIntegrable_const (μ := volume)) fun x _ ↦ by
                have hpos : 0 < ‖(TransferCocycle.qpIterate α
                    (TransferCocycle.complexifiedSlice
                      (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v) 0)
                    ((m + 1 : ℕ) : ℤ) x : Mat2ℂ)‖ :=
                  lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
                simpa [Real.log_pow] using
                  Real.log_le_log hpos (hiter_bound (m + 1) θ x)
        _ = ((m + 1 : ℕ) : ℝ) * Real.log C₀ := by simp
    exact (div_le_div_of_nonneg_right hint_le hn_pos.le).trans_eq
      (mul_div_cancel_left₀ (Real.log C₀) hn_pos.ne')
  have hLm_cont_θ : ∀ m : ℕ, Continuous (fun θ : ℝ ↦ Lm m (circleMap (E₀ : ℂ) r θ)) := fun m ↦ by
    have hlog : Continuous (fun p : ℝ × ℝ ↦
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r p.1) v) 0)
          ((m + 1 : ℕ) : ℤ) p.2 : Mat2ℂ)‖) :=
      (continuous_norm.comp ((continuous_qpIterate_energy_phase hv α (m + 1)).comp
        (((continuous_circleMap (E₀ : ℂ) r).comp continuous_fst).prodMk continuous_snd))).log
        fun _ ↦ ne_of_gt
          (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hlog 0 1).div_const _
  have havg_tendsto : Tendsto (fun m : ℕ ↦ Real.circleAverage (Lm m) (E₀ : ℂ) r)
      atTop (𝓝 (Real.circleAverage L (E₀ : ℂ) r)) := by
    simp only [Real.circleAverage_def]
    refine Filter.Tendsto.smul tendsto_const_nhds ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ Real.log C₀)
      (Eventually.of_forall fun m ↦ (hLm_cont_θ m).aestronglyMeasurable)
      (Eventually.of_forall fun m ↦ Eventually.of_forall fun θ _ ↦ hLm_bound m θ)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun θ _ ↦ hLm_tendsto (circleMap (E₀ : ℂ) r θ))
  exact le_of_tendsto_of_tendsto (hLm_tendsto (E₀ : ℂ)) havg_tendsto (Eventually.of_forall hLm_le)

private lemma circleAverage_lyapunov_eq_integral_log_max {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E₀ : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    Real.circleAverage (fun w : ℂ ↦
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle w v) 0) (E₀ : ℂ) r =
      ∫ t : ℝ, Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖) ∂(idsMeasure α v) := by
  let μ := idsMeasure α v
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_idsMeasure hv α
  obtain ⟨R, hR0, hcomp⟩ := exists_support_bound_idsMeasure hα hv
  let K : ℝ := |E₀| + R + 2
  have hK_gt1 : 1 < K := by dsimp [K]; linarith [abs_nonneg E₀]
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK_gt1
  let L : ℂ → ℝ := fun w ↦ TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle w v) 0
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hcircle_im : ∀ θ : ℝ, (circleMap (E₀ : ℂ) r θ).im = r * Real.sin θ := fun θ ↦ by
    rw [circleMap, Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_mul_I,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, Complex.sin_ofReal_im, Complex.I_re]
    ring
  have hzero_im : volume {θ : ℝ | (circleMap (E₀ : ℂ) r θ).im = 0} = 0 := by
    have hsub : {θ : ℝ | (circleMap (E₀ : ℂ) r θ).im = 0} ⊆
        Set.range (fun k : ℤ ↦ (k : ℝ) * Real.pi) := fun θ hθ ↦ by
      simp only [mem_ofPred_eq, hcircle_im, mul_eq_zero, hr0.ne', false_or] at hθ
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
      exact ⟨k, hk⟩
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  have hae_θ : ∀ᵐ θ : ℝ ∂ν, (circleMap (E₀ : ℂ) r θ).im ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun θ hθ ↦ not_not.mp hθ)
      (Measure.restrict_le_self _ |>.trans_eq hzero_im |> le_bot_iff.mp)
  have hnorm_lt_K : ∀ θ : ℝ, ∀ t ∈ Icc (-R) R, ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖ < K :=
    fun θ t ht ↦ by
      have ht_abs : |t| ≤ R := abs_le.mpr ht
      have h1 : ‖circleMap (E₀ : ℂ) r θ - (E₀ : ℂ)‖ = r := by
        rw [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖
          = ‖(circleMap (E₀ : ℂ) r θ - (E₀ : ℂ)) + ((E₀ : ℂ) - (t : ℂ))‖ := by ring_nf
        _ ≤ ‖circleMap (E₀ : ℂ) r θ - (E₀ : ℂ)‖ + ‖(E₀ : ℂ) - (t : ℂ)‖ := norm_add_le _ _
        _ = r + |E₀ - t| := by
            rw [h1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ < K := by dsimp [K]; linarith [abs_sub E₀ t, ht_abs, hr1]
  have hdiff_nonneg : ∀ θ : ℝ, ∀ t ∈ Icc (-R) R,
      0 ≤ Real.log K - Real.log ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖ := fun θ t ht ↦ by
    by_cases h0 : ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖ = 0
    · rw [h0, Real.log_zero, sub_zero]; exact hlogK_pos.le
    · exact sub_nonneg.mpr
        (Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) (hnorm_lt_K θ t ht).le)
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun θ t ↦
    ENNReal.ofReal (Real.log K - Real.log ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖)
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp ?_))
    exact continuous_norm.measurable.comp
      (((continuous_circleMap (E₀ : ℂ) r).comp continuous_fst).sub
        (Complex.continuous_ofReal.comp continuous_snd)).measurable
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := ν) (ν := μ) hΦ_meas.aemeasurable
  have hL_meas : Measurable (fun θ : ℝ ↦ L (circleMap (E₀ : ℂ) r θ)) := by
    let Lm : ℕ → ℝ → ℝ := fun m θ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r θ) v) 0)
          ((m + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) / ((m + 1 : ℕ) : ℝ)
    have hLm_cont : ∀ m : ℕ, Continuous (Lm m) := fun m ↦ by
      have hlog : Continuous (fun p : ℝ × ℝ ↦
          Real.log ‖(TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice
              (qpSchrodingerCocycle (circleMap (E₀ : ℂ) r p.1) v) 0)
            ((m + 1 : ℕ) : ℤ) p.2 : Mat2ℂ)‖) :=
        (continuous_norm.comp ((continuous_qpIterate_energy_phase hv α (m + 1)).comp
          (((continuous_circleMap (E₀ : ℂ) r).comp continuous_fst).prodMk continuous_snd))).log
          fun _ ↦ ne_of_gt
            (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hlog 0 1).div_const _
    refine measurable_of_tendsto_metrizable (fun m ↦ (hLm_cont m).measurable)
      (tendsto_pi_nhds.mpr fun θ ↦ ?_)
    have hA := isAnalyticCocycle_qpSchrodingerCocycle hv (circleMap (E₀ : ℂ) r θ)
    have h0 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ :=
      ⟨neg_lt_zero.mpr (isAnalyticPotential_iff.mp hv).1, (isAnalyticPotential_iff.mp hv).1⟩
    have ht := (TransferCocycle.tendsto_qpLyapunov α (hA.continuous_complexifiedSlice h0)
      (hA.periodic_complexifiedSlice h0)).comp (tendsto_add_atTop_nat 1)
    rw [← TransferCocycle.complexifiedLyapunov_apply] at ht
    exact ht.congr fun _ ↦ rfl
  have hL_ae_eq : ∀ᵐ θ : ℝ ∂ν,
      (∫⁻ t : ℝ, Φ θ t ∂μ) = ENNReal.ofReal (Real.log K - L (circleMap (E₀ : ℂ) r θ)) := by
    filter_upwards [hae_θ] with θ hθ
    obtain ⟨hint, hthou⟩ := thouless_lyapunov_ids_formula_im_ne_zero hα hv hθ
    have hsub_int : Integrable (fun t : ℝ ↦
        Real.log K - Real.log ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖) μ :=
      (integrable_const _).sub hint
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      ((ae_iff.mpr hcomp).mono fun t ht ↦ hdiff_nonneg θ t ht),
      integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul, ← hthou]
  have hL_le_logK : ∀ᵐ θ : ℝ ∂ν, 0 ≤ Real.log K - L (circleMap (E₀ : ℂ) r θ) := by
    filter_upwards [hae_θ] with θ hθ
    obtain ⟨hint, hthou⟩ := thouless_lyapunov_ids_formula_im_ne_zero hα hv hθ
    dsimp only [L]
    rw [hthou, show Real.log K - ∫ t : ℝ, Real.log ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖ ∂μ =
        ∫ t : ℝ, (Real.log K - Real.log ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖) ∂μ by
      rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]]
    exact integral_nonneg_of_ae ((ae_iff.mpr hcomp).mono fun t ht ↦ hdiff_nonneg θ t ht)
  have hL_int : Integrable (fun θ : ℝ ↦ Real.log K - L (circleMap (E₀ : ℂ) r θ)) ν := by
    refine Integrable.mono' (integrable_const (Real.log K))
      (measurable_const.sub hL_meas).aestronglyMeasurable ?_
    filter_upwards [hL_le_logK] with θ hθ
    rw [Real.norm_of_nonneg hθ]
    have hLnn : 0 ≤ L (circleMap (E₀ : ℂ) r θ) := by
      dsimp only [L]
      rw [TransferCocycle.complexifiedLyapunov_apply]
      exact TransferCocycle.qpLyapunov_nonneg α _
    linarith
  have hL_int' : Integrable (fun θ : ℝ ↦ L (circleMap (E₀ : ℂ) r θ)) ν :=
    ((integrable_const (Real.log K)).sub hL_int).congr
      (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
  have hLHS : (∫⁻ θ : ℝ, ∫⁻ t : ℝ, Φ θ t ∂μ ∂ν) =
      ENNReal.ofReal (2 * Real.pi * (Real.log K - Real.circleAverage L (E₀ : ℂ) r)) := by
    rw [lintegral_congr_ae hL_ae_eq, ← ofReal_integral_eq_lintegral_ofReal hL_int hL_le_logK]
    congr 1
    rw [integral_sub (integrable_const _) hL_int', integral_const, Measure.real_def,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
      Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    dsimp only [ν]
    field_simp [Real.two_pi_pos.ne']
  have hposLog_eq : ∀ t : ℝ,
      Real.log r + Real.posLog (r⁻¹ * ‖(E₀ : ℂ) - (t : ℂ)‖) =
        Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖) := fun t ↦ by
    rw [Real.posLog_eq_log_max_one (by positivity),
      ← Real.log_mul hr0.ne' (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne',
      mul_max_of_nonneg _ _ hr0.le, mul_one, mul_inv_cancel_left₀ hr0.ne']
  have hRHS_inner : ∀ t ∈ Icc (-R) R,
      (∫⁻ θ : ℝ, Φ θ t ∂ν) =
        ENNReal.ofReal (2 * Real.pi * (Real.log K - Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖))) :=
    fun t ht ↦ by
      have hci : CircleIntegrable (fun z : ℂ ↦ Real.log ‖z - (t : ℂ)‖) (E₀ : ℂ) r :=
        (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
      have hint_θ : Integrable (fun θ : ℝ ↦ Real.log ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖) ν :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hci
      have hsub_θ : Integrable
          (fun θ : ℝ ↦ Real.log K - Real.log ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖) ν :=
        (integrable_const _).sub hint_θ
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_θ
        (Eventually.of_forall fun θ ↦ hdiff_nonneg θ t ht)]
      congr 1
      have havg := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
        (a := (t : ℂ)) (c := (E₀ : ℂ)) (R := r) hr0.ne'
      rw [hposLog_eq t] at havg
      rw [integral_sub (integrable_const _) hint_θ, integral_const, Measure.real_def,
        Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hmul : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖circleMap (E₀ : ℂ) r θ - (t : ℂ)‖ =
          2 * Real.pi * Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖) := by
        rw [← havg, Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
      rw [hmul]; ring
  have hlogMax_cont : Continuous (fun t : ℝ ↦ Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖)) :=
    (continuous_const.max
      (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal))).log
      fun t ↦ (hr0.trans_le (le_max_left _ _)).ne'
  have hlogMax_int : Integrable (fun t : ℝ ↦ Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖)) μ :=
    integrable_of_continuous_idsMeasure hα hv hlogMax_cont
  have hlogMax_le_K : ∀ t ∈ Icc (-R) R,
      0 ≤ Real.log K - Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖) := fun t ht ↦ by
    have ht_abs : |t| ≤ R := abs_le.mpr ht
    have hlt : max r ‖(E₀ : ℂ) - (t : ℂ)‖ < K := by
      refine max_lt (by dsimp [K]; linarith [abs_nonneg E₀]) ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      dsimp [K]; linarith [abs_sub E₀ t, ht_abs]
    exact sub_nonneg.mpr (Real.log_le_log (hr0.trans_le (le_max_left _ _)) hlt.le)
  have hRHS : (∫⁻ t : ℝ, ∫⁻ θ : ℝ, Φ θ t ∂ν ∂μ) =
      ENNReal.ofReal (2 * Real.pi *
        (Real.log K - ∫ t : ℝ, Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖) ∂μ)) := by
    have hae_r : (fun t : ℝ ↦ ∫⁻ θ : ℝ, Φ θ t ∂ν) =ᵐ[μ]
        fun t : ℝ ↦ ENNReal.ofReal (2 * Real.pi *
          (Real.log K - Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖))) :=
      (ae_iff.mpr hcomp).mono hRHS_inner
    have hint_r : Integrable (fun t : ℝ ↦
        2 * Real.pi * (Real.log K - Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖))) μ :=
      ((integrable_const _).sub hlogMax_int).const_mul _
    rw [lintegral_congr_ae hae_r, ← ofReal_integral_eq_lintegral_ofReal hint_r
      ((ae_iff.mpr hcomp).mono fun t ht ↦ mul_nonneg Real.two_pi_pos.le (hlogMax_le_K t ht)),
      integral_const_mul, integral_sub (integrable_const _) hlogMax_int, integral_const,
      probReal_univ, one_smul]
  have heq_enn : ENNReal.ofReal (2 * Real.pi * (Real.log K - Real.circleAverage L (E₀ : ℂ) r)) =
      ENNReal.ofReal (2 * Real.pi *
        (Real.log K - ∫ t : ℝ, Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖) ∂μ)) := by
    rw [← hLHS, hswap, hRHS]
  have hnn1 : 0 ≤ 2 * Real.pi * (Real.log K - Real.circleAverage L (E₀ : ℂ) r) := by
    have h1 : 0 ≤ ∫ θ : ℝ, (Real.log K - L (circleMap (E₀ : ℂ) r θ)) ∂ν :=
      integral_nonneg_of_ae hL_le_logK
    rw [integral_sub (integrable_const _) hL_int', integral_const, Measure.real_def,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul] at h1
    have h2 : 2 * Real.pi * Real.circleAverage L (E₀ : ℂ) r =
        ∫ θ : ℝ, L (circleMap (E₀ : ℂ) r θ) ∂ν := by
      rw [Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne',
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
    linarith
  have hnn2 : 0 ≤ 2 * Real.pi *
      (Real.log K - ∫ t : ℝ, Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖) ∂μ) := by
    refine mul_nonneg Real.two_pi_pos.le ?_
    rw [show Real.log K - ∫ t : ℝ, Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖) ∂μ =
        ∫ t : ℝ, (Real.log K - Real.log (max r ‖(E₀ : ℂ) - (t : ℂ)‖)) ∂μ by
      rw [integral_sub (integrable_const _) hlogMax_int, integral_const, probReal_univ, one_smul]]
    exact integral_nonneg_of_ae ((ae_iff.mpr hcomp).mono hlogMax_le_K)
  have heq_real := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp heq_enn
  have hcancel := mul_left_cancel₀ Real.two_pi_pos.ne' heq_real
  linarith

private lemma lyapunov_le_integral_log_norm {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E₀ : ℝ) :
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E₀ : ℂ) v) 0 ≤
      ∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂(idsMeasure α v) := by
  let μ := idsMeasure α v
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_idsMeasure hv α
  obtain ⟨R, hR0, hcomp⟩ := exists_support_bound_idsMeasure hα hv
  obtain ⟨hμ_sing, hlog_int, _⟩ := integrable_log_norm_and_tendsto_vertical hα hv E₀
  let K : ℝ := |E₀| + R + 2
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by dsimp [K]; linarith [abs_nonneg E₀])
  let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hr_le1 : ∀ k : ℕ, r k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hle_k : ∀ k : ℕ,
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E₀ : ℂ) v) 0 ≤
        ∫ t : ℝ, Real.log (max (r k) ‖(E₀ : ℂ) - (t : ℂ)‖) ∂μ := fun k ↦
    (lyapunov_le_circleAverage hv α E₀ (hr_pos k) (hr_le1 k)).trans_eq
      (circleAverage_lyapunov_eq_integral_log_max hα hv E₀ (hr_pos k) (hr_le1 k))
  have hae_good : ∀ᵐ t : ℝ ∂μ, t ∈ Icc (-R) R ∧ t ≠ E₀ := by
    refine (ae_iff.mpr hcomp).and ?_
    rw [ae_iff]
    simpa [not_not] using hμ_sing
  have hbound_int : Integrable (fun t : ℝ ↦ |Real.log ‖(E₀ : ℂ) - (t : ℂ)‖| + Real.log K) μ :=
    hlog_int.abs.add (integrable_const _)
  have htend_int : Tendsto
      (fun k : ℕ ↦ ∫ t : ℝ, Real.log (max (r k) ‖(E₀ : ℂ) - (t : ℂ)‖) ∂μ)
      atTop (𝓝 (∫ t : ℝ, Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ |Real.log ‖(E₀ : ℂ) - (t : ℂ)‖| + Real.log K)
      (fun k ↦ ((continuous_const.max
        (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal))).log
        fun t ↦ ((hr_pos k).trans_le (le_max_left _ _)).ne').aestronglyMeasurable)
      hbound_int
      (fun k ↦ hae_good.mono fun t ⟨ht, hne⟩ ↦ ?_)
      (hae_good.mono fun t ⟨_, hne⟩ ↦ ?_)
    · have hpos : 0 < ‖(E₀ : ℂ) - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        hne (Complex.ofReal_injective h).symm)
      have hlow : Real.log ‖(E₀ : ℂ) - (t : ℂ)‖ ≤ Real.log (max (r k) ‖(E₀ : ℂ) - (t : ℂ)‖) :=
        Real.log_le_log hpos (le_max_right _ _)
      have hhigh : Real.log (max (r k) ‖(E₀ : ℂ) - (t : ℂ)‖) ≤ Real.log K := by
        refine Real.log_le_log ((hr_pos k).trans_le (le_max_left _ _)) ?_
        refine max_le (by dsimp [K]; linarith [abs_nonneg E₀, hr_le1 k]) ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have ht_abs : |t| ≤ R := abs_le.mpr ht
        dsimp [K]; linarith [abs_sub E₀ t, ht_abs]
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log ‖(E₀ : ℂ) - (t : ℂ)‖)],
        by linarith [abs_nonneg (Real.log ‖(E₀ : ℂ) - (t : ℂ)‖)]⟩
    · have hpos : 0 < ‖(E₀ : ℂ) - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        hne (Complex.ofReal_injective h).symm)
      have hmax : Tendsto (fun k : ℕ ↦ max (r k) ‖(E₀ : ℂ) - (t : ℂ)‖)
          atTop (𝓝 (max 0 ‖(E₀ : ℂ) - (t : ℂ)‖)) :=
        hr_tendsto.max tendsto_const_nhds
      rw [max_eq_right hpos.le] at hmax
      exact (Real.continuousAt_log hpos.ne').tendsto.comp hmax
  exact ge_of_tendsto htend_int (Eventually.of_forall hle_k)

end RealAxis

/-! ### 2. Complete Proof of the Thouless Formula -/

section MainTheorem

/-- **Complete Proof of the Thouless Formula**: for irrational `α`, analytic $1$-periodic real
potential `v`, and arbitrary complex energy `E : ℂ`, `E' ↦ log ‖E - E'‖` is integrable on
`qpSchrodingerSpectrum α v` against `idsMeasure α v` with integral equal to
$L(\alpha, A^{(E, v)}_0)$. -/
theorem thouless_lyapunov_ids_formula_proof {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℂ) :
    IntegrableOn (fun E' : ℝ ↦ Real.log ‖E - (E' : ℂ)‖)
      (qpSchrodingerSpectrum α v) (idsMeasure α v) ∧
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle E v) 0 =
      ∫ E' in qpSchrodingerSpectrum α v, Real.log ‖E - (E' : ℂ)‖ ∂(idsMeasure α v) := by
  have hrestrict : (idsMeasure α v).restrict (qpSchrodingerSpectrum α v) = idsMeasure α v :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (idsMeasure_compl_qpSchrodingerSpectrum_eq_zero hv hα))
  rw [IntegrableOn, hrestrict]
  by_cases hE : E.im = 0
  · have hE_eq : E = (E.re : ℂ) := Complex.ext rfl (by simp [hE])
    rw [hE_eq]
    refine ⟨(integrable_log_norm_and_tendsto_vertical hα hv E.re).2.1, ?_⟩
    exact le_antisymm
      (lyapunov_le_integral_log_norm hα hv E.re)
      (integral_log_norm_le_lyapunov hα hv E.re)
  · exact thouless_lyapunov_ids_formula_im_ne_zero hα hv hE

end MainTheorem

end Dynamics
