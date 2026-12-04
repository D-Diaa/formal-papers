module

public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.BlockiWeight
public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.CousinExtension
public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.PshSmoothing
public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.TwistedHormander

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Sharp Ohsawa–Takegoshi–Błocki `L²` Extension on Unit-Slice Pseudoconvex Domains

This module combines Błocki's sharp twisted weight (`BlockiWeight`), global holomorphic Cousin
extension (`CousinExtension`), smooth plurisubharmonic approximation (`PshSmoothing`), and the
twisted Hörmander `∂̄`-solver (`TwistedHormander`) to prove the sharp-constant $\pi$ Ohsawa–
Takegoshi–Błocki $L^2$ extension theorem on pseudoconvex open subsets
`Ω ⊆ Fin (n + 1) → ℂ` with `∀ z ∈ Ω, ‖z 0‖ < 1`.

## Main results

* `PaperLib.SeveralComplexVariables.exists_subdomain_sharp_extension`: sharp `(√(π I_f) + κ)²`
  holomorphic extension on an open neighborhood `U` of any compact `K ⊆ D` inside a smoothly
  exhausted subdomain `D ⋐ Ω`, obtained by solving Błocki's twisted `∂̄`-problem for `δ_k ↓ 0`
  and forcing vanishing on `{z 0 = 0}` via the logarithmic-pole criterion.
* `PaperLib.SeveralComplexVariables.exists_l2_extension_fin_unit`: sharp-constant $\pi$
  Ohsawa–Takegoshi–Błocki $L^2$ extension theorem on any pseudoconvex open `Ω ⊆ Fin (n + 1) → ℂ`
  with `∀ z ∈ Ω, ‖z 0‖ < 1`.

## References

* Z. Błocki, *Suita conjecture and the Ohsawa–Takegoshi extension theorem*, Invent. Math. **193**
  (2013), 149–158.
* B.-Y. Chen, *A simple proof of the Ohsawa–Takegoshi extension theorem*, arXiv:1105.2430 (2011).
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.SeveralComplexVariables

/-! ### 1. Local Analytic Helpers -/

section LocalHelpers

private lemma dbar_blockiCutoff_eq_zero_of_le {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) {w : ℂ}
    (hw : η ≤ ‖w‖) :
    TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1 = 0 := by
  have hsm : ContDiff ℝ 1 (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_blockiCutoff hε)).of_le (by simp)
  have hcont : Continuous fun y : ℂ ↦
      TauCeti.conjWirtingerDeriv (fun t : ℂ ↦ (blockiCutoff η ε t : ℂ)) y 1 := by
    have hfd := hsm.continuous_fderiv one_ne_zero
    simp only [TauCeti.conjWirtingerDeriv_apply]
    exact (((hfd.clm_apply continuous_const).add
      ((hfd.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)
  let seq (k : ℕ) : ℂ := ((1 + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * w
  have hseq_lim : Tendsto seq atTop (𝓝 w) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    simpa [seq] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const w
  have hseq_zero (k : ℕ) :
      TauCeti.conjWirtingerDeriv (fun t : ℂ ↦ (blockiCutoff η ε t : ℂ)) (seq k) 1 = 0 := by
    have hc_gt : 1 < (1 : ℝ) + ((k : ℝ) + 1)⁻¹ := by
      have : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hnorm_gt : η < ‖seq k‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc η ≤ ‖w‖ := hw
        _ = 1 * ‖w‖ := (one_mul _).symm
        _ < (1 + ((k : ℝ) + 1)⁻¹) * ‖w‖ := mul_lt_mul_of_pos_right hc_gt (lt_of_lt_of_le hη hw)
    have hopen : IsOpen {y : ℂ | η < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev : (fun t : ℂ ↦ (blockiCutoff η ε t : ℂ)) =ᶠ[𝓝 (seq k)] fun _ ↦ (0 : ℂ) :=
      Filter.mem_of_superset (hopen.mem_nhds hnorm_gt) fun y hy ↦ by
        simp [blockiCutoff_eq_zero_of_le hη (le_of_lt hy)]
    rw [hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply]
    simp
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hseq_lim)
    (by simpa only [Function.comp_def, hseq_zero] using tendsto_const_nhds)

private lemma l2_sub_norm_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {K : Set E}
    (hK : MeasurableSet K) {w : E → ℝ} (hw : ∀ z ∈ K, 0 ≤ w z) {a b : E → ℂ}
    {Ra Rb : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (ha_int : IntegrableOn (fun z ↦ ‖a z‖ ^ 2 * w z) K μ)
    (hb_int : IntegrableOn (fun z ↦ ‖b z‖ ^ 2 * w z) K μ)
    (ha_le : ∫ z in K, ‖a z‖ ^ 2 * w z ∂μ ≤ Ra ^ 2)
    (hb_le : ∫ z in K, ‖b z‖ ^ 2 * w z ∂μ ≤ Rb ^ 2) :
    ∫ z in K, ‖a z - b z‖ ^ 2 * w z ∂μ ≤ (Ra + Rb) ^ 2 := by
  have hab_dom : IntegrableOn (fun z ↦ 2 * (‖a z‖ ^ 2 * w z) + 2 * (‖b z‖ ^ 2 * w z)) K μ :=
    (ha_int.const_mul 2).add (hb_int.const_mul 2)
  have hsub_pt : ∀ z ∈ K, ‖a z - b z‖ ^ 2 * w z ≤
      2 * (‖a z‖ ^ 2 * w z) + 2 * (‖b z‖ ^ 2 * w z) := fun z hz ↦ by
    have htri : ‖a z - b z‖ ^ 2 ≤ 2 * ‖a z‖ ^ 2 + 2 * ‖b z‖ ^ 2 := by
      have h1 : ‖a z - b z‖ ≤ ‖a z‖ + ‖b z‖ := norm_sub_le (a z) (b z)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a z‖ - ‖b z‖)]
    have hmul := mul_le_mul_of_nonneg_right htri (hw z hz)
    linarith
  have hle_delta : ∀ t : ℝ, 0 < t →
      ∫ z in K, ‖a z - b z‖ ^ 2 * w z ∂μ ≤ (1 + t) * Ra ^ 2 + (1 + t⁻¹) * Rb ^ 2 := fun t ht ↦ by
    have hdom_t : IntegrableOn
        (fun z ↦ (1 + t) * (‖a z‖ ^ 2 * w z) + (1 + t⁻¹) * (‖b z‖ ^ 2 * w z)) K μ :=
      (ha_int.const_mul (1 + t)).add (hb_int.const_mul (1 + t⁻¹))
    have hmono := integral_mono_of_nonneg (μ := μ.restrict K)
      (f := fun z ↦ ‖a z - b z‖ ^ 2 * w z)
      (by filter_upwards [ae_restrict_mem hK] with z hz; exact mul_nonneg (sq_nonneg _) (hw z hz))
      hdom_t (by
        filter_upwards [ae_restrict_mem hK] with z hz
        have hy : ‖a z - b z‖ ^ 2 ≤ (1 + t) * ‖a z‖ ^ 2 + (1 + t⁻¹) * ‖b z‖ ^ 2 := by
          have h1 : ‖a z - b z‖ ≤ ‖a z‖ + ‖b z‖ := norm_sub_le (a z) (b z)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h3 : (1 + t) * ‖a z‖ ^ 2 + (1 + t⁻¹) * ‖b z‖ ^ 2 - (‖a z‖ + ‖b z‖) ^ 2 =
              t⁻¹ * (t * ‖a z‖ - ‖b z‖) ^ 2 := by field_simp [ht.ne']; ring
          have h4 : 0 ≤ t⁻¹ * (t * ‖a z‖ - ‖b z‖) ^ 2 := by positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_right hy (hw z hz)
        linarith)
    rw [integral_add (ha_int.const_mul _) (hb_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left ha_le (by positivity))
      (mul_le_mul_of_nonneg_left hb_le (by positivity)))
  rcases eq_or_lt_of_le hRa with rfl | hRa_pos
  · rcases eq_or_lt_of_le hRb with rfl | hRb_pos
    · have h1 := hle_delta 1 zero_lt_one; norm_num at h1; linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := hle_delta (Rb ^ 2 / ε) (div_pos (sq_pos_of_pos hRb_pos) hε)
      have halg : (1 + 0) * 0 ^ 2 + (1 + (Rb ^ 2 / ε)⁻¹) * Rb ^ 2 = Rb ^ 2 + ε := by
        field_simp [hRb_pos.ne', hε.ne']; ring
      have h0 : (1 + Rb ^ 2 / ε) * 0 ^ 2 + (1 + (Rb ^ 2 / ε)⁻¹) * Rb ^ 2 = Rb ^ 2 + ε := by
        field_simp [hRb_pos.ne', hε.ne']; ring
      linarith
  · rcases eq_or_lt_of_le hRb with rfl | hRb_pos
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := hle_delta (ε / Ra ^ 2) (div_pos hε (sq_pos_of_pos hRa_pos))
      have h0 : (1 + ε / Ra ^ 2) * Ra ^ 2 + (1 + (ε / Ra ^ 2)⁻¹) * 0 ^ 2 = Ra ^ 2 + ε := by
        field_simp [hRa_pos.ne']; ring
      linarith
    · have h := hle_delta (Rb / Ra) (div_pos hRb_pos hRa_pos)
      have h0 : (1 + Rb / Ra) * Ra ^ 2 + (1 + (Rb / Ra)⁻¹) * Rb ^ 2 = (Ra + Rb) ^ 2 := by
        field_simp [hRa_pos.ne', hRb_pos.ne']; ring
      linarith

private lemma volume_zero_slice_eq_zero {n : ℕ} :
    (volume : Measure (Fin (n + 1) → ℂ)) {z : Fin (n + 1) → ℂ | z 0 = 0} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1))
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
  have hpre : e ⁻¹' (({(0 : ℂ)} : Set ℂ) ×ˢ (Set.univ : Set (Fin n → ℂ))) =
      {z : Fin (n + 1) → ℂ | z 0 = 0} := by
    ext z; simp [e]
  rw [← hpre, hmp.measure_preimage
    ((measurableSet_singleton (0 : ℂ)).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, measure_singleton, zero_mul]

private lemma eq_zero_on_slice_of_lintegral_inv_norm_sq_lt_top {n : ℕ}
    {U : Set (Fin (n + 1) → ℂ)} {h : (Fin (n + 1) → ℂ) → ℂ}
    (hcont : ContinuousOn h U) {z₀' : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    (hcb : closedBall (Fin.cons (0 : ℂ) z₀') r ⊆ U)
    (hfin : ∫⁻ z in closedBall (Fin.cons (0 : ℂ) z₀') r,
      ENNReal.ofReal (‖h z‖ ^ 2 / ‖z 0‖ ^ 2) ∂volume < (∞ : ℝ≥0∞)) :
    h (Fin.cons 0 z₀') = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1))
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
  have hsymm (w : ℂ) (z' : Fin n → ℂ) : e.symm (w, z') = Fin.cons w z' := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
  have hpre_ball : e ⁻¹' (ball (0 : ℂ) r ×ˢ ball z₀' r) = ball (Fin.cons (0 : ℂ) z₀') r := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_succ]
    rfl
  have hball_lt : ∫⁻ z in ball (Fin.cons (0 : ℂ) z₀') r,
      ENNReal.ofReal (‖h z‖ ^ 2 / ‖z 0‖ ^ 2) ∂volume < (∞ : ℝ≥0∞) :=
    (lintegral_mono_set ball_subset_closedBall).trans_lt hfin
  let G : ℂ × (Fin n → ℂ) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖h (e.symm p)‖ ^ 2 / ‖p.1‖ ^ 2)
  have hcons_cont : Continuous (fun p : ℂ × (Fin n → ℂ) ↦ Fin.cons (α := fun _ ↦ ℂ) p.1 p.2) :=
    continuous_pi fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact continuous_fst
      · exact (continuous_apply j).comp continuous_snd
  have hball_sub_U :
      (fun p : ℂ × (Fin n → ℂ) ↦ Fin.cons (α := fun _ ↦ ℂ) p.1 p.2) ''
        (ball (0 : ℂ) r ×ˢ ball z₀' r) ⊆ U := by
    rintro _ ⟨⟨w, z'⟩, ⟨hw, hz'⟩, rfl⟩
    apply hcb
    rw [mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [mem_ball] using (mem_ball.mp hw).le
    · simpa [mem_ball] using (dist_le_pi_dist z' z₀' j).trans (mem_ball.mp hz').le
  have hG_meas : AEMeasurable G ((volume.restrict (ball (0 : ℂ) r)).prod
      (volume.restrict (ball z₀' r))) := by
    rw [Measure.prod_restrict]
    have hcomp_cont : ContinuousOn (fun p : ℂ × (Fin n → ℂ) ↦ h (e.symm p))
        (ball (0 : ℂ) r ×ˢ ball z₀' r) :=
      (hcont.comp hcons_cont.continuousOn (s := ball (0 : ℂ) r ×ˢ ball z₀' r) fun p hp ↦
        hball_sub_U ⟨p, hp, rfl⟩).congr fun p _ ↦ by
        rw [Function.comp_apply, hsymm p.1 p.2]
    have hnum : AEMeasurable (fun p : ℂ × (Fin n → ℂ) ↦ ‖h (e.symm p)‖ ^ 2)
        ((volume.prod volume).restrict (ball (0 : ℂ) r ×ˢ ball z₀' r)) :=
      (hcomp_cont.norm.pow 2).aemeasurable (measurableSet_ball.prod measurableSet_ball)
    have hden : AEMeasurable (fun p : ℂ × (Fin n → ℂ) ↦ ‖p.1‖ ^ 2)
        ((volume.prod volume).restrict (ball (0 : ℂ) r ×ˢ ball z₀' r)) :=
      (continuous_fst.norm.pow 2).aemeasurable
    exact (hnum.div hden).ennreal_ofReal
  have hprod_eq : ∫⁻ p in ball (0 : ℂ) r ×ˢ ball z₀' r, G p ∂(volume.prod volume) =
      ∫⁻ z in ball (Fin.cons (0 : ℂ) z₀') r, ENNReal.ofReal (‖h z‖ ^ 2 / ‖z 0‖ ^ 2) ∂volume := by
    have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding G
      (ball (0 : ℂ) r ×ˢ ball z₀' r)
    rw [hpre_ball] at h1
    rw [← h1]
    refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    simp [G, e]
  have htonelli :
      ∫⁻ z' in ball z₀' r, (∫⁻ w in ball (0 : ℂ) r,
          ENNReal.ofReal (‖h (Fin.cons w z')‖ ^ 2 / ‖w‖ ^ 2) ∂volume) ∂volume < (∞ : ℝ≥0∞) := by
    have hswap := MeasureTheory.lintegral_prod_symm G hG_meas
    rw [Measure.prod_restrict] at hswap
    have hcongr : ∫⁻ z' in ball z₀' r, (∫⁻ w in ball (0 : ℂ) r,
            ENNReal.ofReal (‖h (Fin.cons w z')‖ ^ 2 / ‖w‖ ^ 2) ∂volume) ∂volume =
        ∫⁻ z' in ball z₀' r, (∫⁻ w in ball (0 : ℂ) r, G (w, z') ∂volume) ∂volume :=
      lintegral_congr fun z' ↦ lintegral_congr fun w ↦ by simp [G, hsymm]
    rw [hcongr, ← hswap, hprod_eq]
    exact hball_lt
  have hae_fin : ∀ᵐ z' ∂(volume.restrict (ball z₀' r)),
      ∫⁻ w in ball (0 : ℂ) r, ENNReal.ofReal (‖h (Fin.cons w z')‖ ^ 2 / ‖w‖ ^ 2) ∂volume <
        (∞ : ℝ≥0∞) := by
    refine ae_lt_top' ?_ htonelli.ne
    have h1 := AEMeasurable.lintegral_prod_left' hG_meas
    refine h1.congr (.of_forall fun z' ↦ lintegral_congr fun w ↦ by simp [G, hsymm])
  have hae_zero : (fun z' : Fin n → ℂ ↦ h (Fin.cons 0 z')) =ᵐ[volume.restrict (ball z₀' r)] 0 := by
    filter_upwards [hae_fin, ae_restrict_mem measurableSet_ball] with z' hz'_fin hz'_ball
    have hslice_cont : ContinuousOn (fun w : ℂ ↦ h (Fin.cons w z')) (ball (0 : ℂ) r) :=
      hcont.comp (hcons_cont.comp (continuous_id.prodMk continuous_const)).continuousOn fun w hw ↦
        hball_sub_U ⟨(w, z'), ⟨hw, hz'_ball⟩, rfl⟩
    have hslice_int : IntegrableOn (fun w : ℂ ↦ ‖h (Fin.cons w z')‖ ^ 2 / ‖w‖ ^ 2)
        (ball (0 : ℂ) r) volume := by
      refine ⟨(((hslice_cont.norm.pow 2).aemeasurable measurableSet_ball).div
        (continuous_norm.pow 2).aemeasurable).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hcongr : ∫⁻ w in ball (0 : ℂ) r, ‖‖h (Fin.cons w z')‖ ^ 2 / ‖w‖ ^ 2‖ₑ ∂volume =
          ∫⁻ w in ball (0 : ℂ) r, ENNReal.ofReal (‖h (Fin.cons w z')‖ ^ 2 / ‖w‖ ^ 2) ∂volume :=
        lintegral_congr fun w ↦ Real.eNorm_eq_ofReal (by positivity)
      rw [hcongr]
      exact hz'_fin
    exact eq_zero_of_continuousOn_integrable_inv_norm_sq hr hslice_cont hslice_int
  have hcont_slice : ContinuousOn (fun z' : Fin n → ℂ ↦ h (Fin.cons 0 z')) (ball z₀' r) :=
    hcont.comp (hcons_cont.comp (continuous_const.prodMk continuous_id)).continuousOn fun z' hz' ↦
      hball_sub_U ⟨(0, z'), ⟨mem_ball_self hr, hz'⟩, rfl⟩
  exact Measure.eqOn_open_of_ae_eq hae_zero isOpen_ball hcont_slice continuousOn_const
    (mem_ball_self hr)

end LocalHelpers

/-! ### 2. Sharp Subdomain Extension via Błocki's Twisted Weight -/

section SubdomainExtension

private lemma exists_twisted_dbar_seq {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℂ)} (hΩ : IsOpen Ω)
    {φ : (Fin (n + 1) → ℂ) → ℝ}
    {f : (Fin n → ℂ) → ℂ}
    (hf_int : IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')))
      {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω} volume)
    {F_ext : (Fin (n + 1) → ℂ) → ℂ} (hF_ext_holo : DifferentiableOn ℂ F_ext Ω)
    (hF_ext_slice : ∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ Ω → F_ext (Fin.cons 0 z') = f z')
    {D : Set (Fin (n + 1) → ℂ)} (hD : IsOpen D)
    (hclD_Ω : closure D ⊆ Ω) (hclD_cpt : IsCompact (closure D))
    {η_exh : (Fin (n + 1) → ℂ) → ℝ} (hη_sm : ContDiffOn ℝ ∞ η_exh D)
    (hη_nn : ∀ z ∈ D, 0 ≤ η_exh z) {c_η : ℝ} (hc_η : 0 < c_η)
    (hη_levi : ∀ z ∈ D, ∀ v : Fin (n + 1) → ℂ,
      c_η * ∑ j : Fin (n + 1), ‖v j‖ ^ 2 ≤ (TauCeti.leviForm η_exh z v v).re)
    (hη_exh : ∀ r : ℝ, IsCompact {z ∈ D | η_exh z ≤ r})
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀)
    {r_D : ℝ} (hr_D : 0 < r_D)
    {L_D : Set (Fin (n + 1) → ℂ)} (hL_D_eq : L_D = cthickening (r_D / 2) (closure D))
    (hclD_L_D : closure D ⊆ L_D) (hL_D_Ω : L_D ⊆ Ω)
    {L' : Set (Fin n → ℂ)} (hL'_eq : L' = {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ L_D})
    (hL'_sub : L' ⊆ {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω}) (hL'_cpt : IsCompact L')
    {W : Set (Fin (n + 1) → ℂ)} (hL_D_W : L_D ⊆ W)
    {φ_sm : (Fin (n + 1) → ℂ) → ℝ} (hφ_sm_cinf : ContDiff ℝ ∞ φ_sm)
    (hφ_le_sm : ∀ z ∈ W, φ z ≤ φ_sm z)
    (hφ_sm_levi : ∀ z ∈ W, ∀ v : Fin (n + 1) → ℂ, 0 ≤ (TauCeti.leviForm φ_sm z v v).re)
    {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hblocki_energy : ∀ {η δ : ℝ}, 0 < η → η < 1 / 2 → 0 < δ → δ < η ^ 2 →
      let ε := η ^ 2
      IntegrableOn (fun w : ℂ ↦
        ‖TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1‖ ^ 2 *
          ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
          ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δ ^ 2))) (ball (0 : ℂ) η) volume ∧
      ∫ w in ball (0 : ℂ) η,
        ‖TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1‖ ^ 2 *
          ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
          ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δ ^ 2)) ∂volume ≤ Real.pi * (1 + C₀ * η))
    {α η_uc η ε_dbar : ℝ} (hα_pos : 0 < α) (hη_uc_pos : 0 < η_uc)
    (hη_uc : ∀ x ∈ L_D, ∀ y ∈ L_D, dist x y < η_uc →
      dist (‖F_ext x‖ ^ 2 * Real.exp (-φ_sm x)) (‖F_ext y‖ ^ 2 * Real.exp (-φ_sm y)) < α)
    (hη_pos : 0 < η) (hη_half : η < 1 / 2) (hη_rD : η ≤ r_D / 2) (hη_lt_uc : η < η_uc)
    (hs_lt_one : ∀ {z : Fin (n + 1) → ℂ}, z ∈ closure D → ‖z 0‖ ^ 2 + (η ^ 2) ^ 2 < 1)
    (hε_dbar_pos : 0 < ε_dbar) :
    let ε := η ^ 2
    let χF : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ (blockiCutoff η ε (z 0) : ℂ) * F_ext z
    let g : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ := fun j z ↦
      if j = 0 then
        TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) (z 0) 1 * F_ext z
      else 0
    let U : Set (Fin (n + 1) → ℂ) := {z ∈ D | η_exh z < M₀}
    let I_f := ∫ z' in {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω},
      ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')) ∂volume
    let B := (1 + ε_dbar) * (Real.pi * (1 + C₀ * η) * (I_f + α * volume.real L'))
    ContDiffOn ℝ 1 χF D ∧
      Complex.HasWeakDelBarOn volume D χF g ∧
      ∃ u_seq : ℕ → (Fin (n + 1) → ℂ) → ℂ, ∀ k : ℕ,
        AEStronglyMeasurable (u_seq k) (volume.restrict D) ∧
        Complex.HasWeakDelBarOn volume D (u_seq k) g ∧
        IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 2 *
          ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (ε / ((k : ℝ) + 2)) ^ 2)) *
          Real.exp (-φ_sm z)) U volume ∧
        ∫ z in U, ‖u_seq k z‖ ^ 2 *
          ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (ε / ((k : ℝ) + 2)) ^ 2)) *
          Real.exp (-φ_sm z) ∂volume ≤ B := by
  intro ε χF g U I_f B
  have hε_pos : 0 < ε := sq_pos_of_pos hη_pos
  have hU_open : IsOpen U := hη_sm.continuousOn.isOpen_inter_preimage hD isOpen_Iio
  have hUD : U ⊆ D := fun _ hz ↦ hz.1
  have hD_W : D ⊆ W := (subset_closure.trans hclD_L_D).trans hL_D_W
  have hχ_cinf : ContDiff ℝ ∞ (fun z : Fin (n + 1) → ℂ ↦ (blockiCutoff η ε (z 0) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_blockiCutoff hε_pos)).comp
      (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1)))
  have hχF_c1 : ContDiffOn ℝ 1 χF D := by
    have h1 : ContDiff ℝ 1 (fun z : Fin (n + 1) → ℂ ↦ (blockiCutoff η ε (z 0) : ℂ)) :=
      hχ_cinf.of_le (by simp)
    have h2 : ContDiffOn ℝ 1 F_ext D :=
      ((DifferentiableOn.contDiffOn_of_finiteDimensional hF_ext_holo hΩ
        (n := (1 : ℕ))).restrict_scalars ℝ).mono (subset_closure.trans hclD_Ω)
    exact h1.contDiffOn.mul h2
  have hχF_dbar : ∀ z ∈ D, ∀ j : Fin (n + 1),
      TauCeti.conjWirtingerDeriv χF z (Pi.single j 1) = g j z := by
    intro z hz j
    have hχ_d : DifferentiableAt ℝ (fun y : Fin (n + 1) → ℂ ↦ (blockiCutoff η ε (y 0) : ℂ)) z :=
      hχ_cinf.differentiable (by simp) z
    have hF_dC : DifferentiableAt ℂ F_ext z :=
      hF_ext_holo.differentiableAt (hΩ.mem_nhds (hclD_Ω (subset_closure hz)))
    have hprod := DFunLike.congr_fun
      (TauCeti.conjWirtingerDeriv_fun_mul hχ_d (hF_dC.restrictScalars ℝ)) (Pi.single j 1)
    have hF_zero : TauCeti.conjWirtingerDeriv F_ext z (Pi.single j 1) = 0 := by
      rw [hF_dC.conjWirtingerDeriv_eq_zero]
      rfl
    have hχ_comp :
        TauCeti.conjWirtingerDeriv (fun y : Fin (n + 1) → ℂ ↦ (blockiCutoff η ε (y 0) : ℂ))
          z (Pi.single j 1) =
        if j = 0 then
          TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) (z 0) 1
        else 0 := by
      let p0 : (Fin (n + 1) → ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1))
      have hb_d : DifferentiableAt ℝ (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) (z 0) :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_blockiCutoff hε_pos)).differentiable
          (by simp) (z 0)
      have hfd : HasFDerivAt (fun y : Fin (n + 1) → ℂ ↦ (blockiCutoff η ε (y 0) : ℂ))
          ((fderiv ℝ (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) (z 0)).comp p0) z :=
        hb_d.hasFDerivAt.comp z p0.hasFDerivAt
      rw [TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
      by_cases hj : j = 0
      · subst hj
        simp [p0, TauCeti.conjWirtingerDeriv_apply]
      · simp [p0, hj]
    rw [hprod]
    simp [hF_zero, hχ_comp, g]
    split_ifs <;> ring
  have hg0_cont : ContinuousOn (g 0) (closure D) := by
    have hsm : ContDiff ℝ 1 (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_blockiCutoff hε_pos)).of_le (by simp)
    have hd_cont : Continuous fun y : ℂ ↦
        TauCeti.conjWirtingerDeriv (fun t : ℂ ↦ (blockiCutoff η ε t : ℂ)) y 1 := by
      have hfd := hsm.continuous_fderiv one_ne_zero
      simp only [TauCeti.conjWirtingerDeriv_apply]
      exact (((hfd.clm_apply continuous_const).add
        ((hfd.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)
    exact (hd_cont.comp (continuous_apply 0)).continuousOn.mul
      (hF_ext_holo.continuousOn.mono hclD_Ω)
  have hg_cont (j : Fin (n + 1)) : ContinuousOn (g j) (closure D) := by
    by_cases hj : j = 0
    · subst hj; exact hg0_cont
    · exact (continuousOn_const (c := (0 : ℂ))).congr fun _ _ ↦ by simp [g, hj]
  have hχF_weak : Complex.HasWeakDelBarOn volume D χF g := by
    have hraw := Complex.hasWeakDelBarOn_of_contDiffOn (μ := volume) hD hχF_c1
    refine ⟨hraw.1, fun j ↦ ((hg_cont j).mono subset_closure).locallyIntegrableOn hD.measurableSet,
      fun ψ hψ hψc hψD j ↦ ?_⟩
    rw [hraw.2.2 ψ hψ hψc hψD j]
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ D
    · dsimp only
      rw [hχF_dbar z hz j]
    · have hψ0 : ψ z = 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hψD h)).eq_of_nhds
      simp [hψ0]
  have hg_closed : Complex.IsWeakDelBarClosedOn volume D g := hχF_weak.isWeakDelBarClosedOn
  let s_fn : (Fin (n + 1) → ℂ) → ℝ := fun z ↦ ‖z 0‖ ^ 2 + ε ^ 2
  have hs_c2 : ContDiff ℝ 2 s_fn :=
    ((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℂ) 0)).add contDiff_const
  have hs_cont : Continuous s_fn := ((continuous_apply 0).norm.pow 2).add continuous_const
  let τ : (Fin (n + 1) → ℂ) → ℝ := fun z ↦ blockiTau (s_fn z)
  let A : (Fin (n + 1) → ℂ) → ℝ := fun z ↦ blockiA (s_fn z)
  let c₀ : (Fin (n + 1) → ℂ) → ℝ := fun z ↦ ε ^ 2 / (s_fn z) ^ 2
  have hs_mem {z : Fin (n + 1) → ℂ} (hz : z ∈ closure D) : s_fn z ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [s_fn]; positivity, hs_lt_one hz⟩
  have hτ_c2 : ContDiffOn ℝ 2 τ D :=
    contDiffOn_blockiTau.comp hs_c2.contDiffOn fun _ hz ↦ hs_mem (subset_closure hz)
  have hτ_pos : ∀ z ∈ D, 0 < τ z := fun _ hz ↦ blockiTau_pos (hs_mem (subset_closure hz))
  have hA_cont : ContinuousOn A D :=
    continuousOn_blockiA.comp hs_cont.continuousOn fun _ hz ↦ hs_mem (subset_closure hz)
  have hA_pos : ∀ z ∈ D, 0 < A z := fun _ hz ↦ blockiA_pos (hs_mem (subset_closure hz))
  have hc₀_cont : ContinuousOn c₀ D :=
    continuousOn_const.div (hs_cont.continuousOn.pow 2) fun _ _ ↦ by
      dsimp [s_fn]; positivity
  have hc₀_pos : ∀ z ∈ D, 0 < c₀ z := fun _ _ ↦ by dsimp [c₀, s_fn]; positivity
  let δ_seq (k : ℕ) : ℝ := ε / ((k : ℝ) + 2)
  have hδ_pos (k : ℕ) : 0 < δ_seq k := by positivity
  have hδ_lt (k : ℕ) : δ_seq k < ε := by
    dsimp only [δ_seq]
    exact div_lt_self hε_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsolve (k : ℕ) :
      ∃ u : (Fin (n + 1) → ℂ) → ℂ,
        AEStronglyMeasurable u (volume.restrict D) ∧
        Complex.HasWeakDelBarOn volume D u g ∧
        IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (δ_seq k) ^ 2)) *
          Real.exp (-φ_sm z)) U volume ∧
        ∫ z in U, ‖u z‖ ^ 2 * ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (δ_seq k) ^ 2)) *
          Real.exp (-φ_sm z) ∂volume ≤ B := by
    let δk := δ_seq k
    have hδk_pos : 0 < δk := hδ_pos k
    let Φk : (Fin (n + 1) → ℂ) → ℝ :=
      fun z ↦ φ_sm z + Real.log (‖z 0‖ ^ 2 + δk ^ 2) + blockiG (s_fn z)
    have hlogδ_c2 : ContDiff ℝ 2 (fun z : Fin (n + 1) → ℂ ↦ Real.log (‖z 0‖ ^ 2 + δk ^ 2)) :=
      (((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℂ) 0)).add
        contDiff_const).log fun z ↦ show ‖z 0‖ ^ 2 + δk ^ 2 ≠ 0 by positivity
    have hlogδ_cont : Continuous (fun z : Fin (n + 1) → ℂ ↦ Real.log (‖z 0‖ ^ 2 + δk ^ 2)) :=
      (((continuous_apply 0).norm.pow 2).add continuous_const).log fun z ↦
        show ‖z 0‖ ^ 2 + δk ^ 2 ≠ 0 by positivity
    have hΦk_c2 : ContDiffOn ℝ 2 Φk D :=
      (((hφ_sm_cinf.of_le (by simp)).contDiffOn.add hlogδ_c2.contDiffOn).add
        (contDiffOn_blockiG.comp hs_c2.contDiffOn fun _ hz ↦ hs_mem (subset_closure hz)))
    have hΦk_levi : ∀ z ∈ D, ∀ v : Fin (n + 1) → ℂ,
        c₀ z * ‖v 0‖ ^ 2 +
            (A z)⁻¹ * ‖∑ j : Fin (n + 1),
              TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z (Pi.single j 1) * v j‖ ^ 2 ≤
          τ z * (TauCeti.leviForm Φk z v v).re - (TauCeti.leviForm τ z v v).re := fun z hz v ↦
      blocki_twisted_levi_lower_bound (hδ_pos k) hε_pos (0 : Fin (n + 1))
        (hs_lt_one (subset_closure hz))
        ((hφ_sm_cinf.of_le (by simp)).contDiffAt (x := z)) v (hφ_sm_levi z (hD_W hz) v)
    have hexpΦk {z : Fin (n + 1) → ℂ} (hz : z ∈ closure D) :
        Real.exp (-Φk z) = Real.exp (-φ_sm z) * ((1 - s_fn z) / (‖z 0‖ ^ 2 + δk ^ 2)) := by
      have hs1 : 0 < 1 - s_fn z := sub_pos.mpr (hs_lt_one hz)
      have hδ1 : 0 < ‖z 0‖ ^ 2 + δk ^ 2 := by positivity
      dsimp only [Φk]
      rw [blockiG_def, show -(φ_sm z + Real.log (‖z 0‖ ^ 2 + δk ^ 2) + -Real.log (1 - s_fn z)) =
          -φ_sm z + (Real.log (1 - s_fn z) - Real.log (‖z 0‖ ^ 2 + δk ^ 2)) by ring,
        Real.exp_add, Real.exp_sub, Real.exp_log hs1, Real.exp_log hδ1]
    have hΦk_cont_cl : ContinuousOn Φk (closure D) :=
      ((hφ_sm_cinf.continuous.continuousOn.add hlogδ_cont.continuousOn).add
        (contDiffOn_blockiG.continuousOn.comp hs_cont.continuousOn fun _ hz ↦ hs_mem hz))
    have hc₀_cont_cl : ContinuousOn c₀ (closure D) :=
      continuousOn_const.div (hs_cont.continuousOn.pow 2) fun _ _ ↦ by
        dsimp [s_fn]; positivity
    have hg_l2 (j : Fin (n + 1)) :
        IntegrableOn (fun z ↦ ‖g j z‖ ^ 2 * Real.exp (-Φk z)) D volume := by
      by_cases hj : j = 0
      · subst hj
        exact (((hg0_cont.norm.pow 2).mul
          (Real.continuous_exp.comp_continuousOn hΦk_cont_cl.neg)).integrableOn_compact
          hclD_cpt).mono_set subset_closure
      · have h0 : EqOn (fun z ↦ ‖g j z‖ ^ 2 * Real.exp (-Φk z)) 0 D := fun z _ ↦ by
          simp [g, hj]
        exact (integrableOn_zero : IntegrableOn 0 D volume).congr_fun (fun z hz ↦ (h0 hz).symm)
          hD.measurableSet
    have hg_var_int : IntegrableOn (fun z ↦ ‖g 0 z‖ ^ 2 / c₀ z * Real.exp (-Φk z)) D volume :=
      ((((hg0_cont.norm.pow 2).div hc₀_cont_cl fun _ _ ↦ by dsimp [c₀, s_fn]; positivity).mul
        (Real.continuous_exp.comp_continuousOn hΦk_cont_cl.neg)).integrableOn_compact
        hclD_cpt).mono_set subset_closure
    have hg_var_le : ∫ z in D, ‖g 0 z‖ ^ 2 / c₀ z * Real.exp (-Φk z) ∂volume ≤
        Real.pi * (1 + C₀ * η) * (I_f + α * volume.real L') := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1))
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
      let P1 : ℂ → ℝ := fun w ↦
        ‖TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1‖ ^ 2 *
          ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
          ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δk ^ 2))
      let P2 : (Fin n → ℂ) → ℝ := fun z' ↦
        ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')) + α
      obtain ⟨hP1_int, hP1_le⟩ := hblocki_energy hη_pos hη_half (hδ_pos k) (hδ_lt k)
      have hP2_int : IntegrableOn P2 L' volume :=
        (hf_int.mono_set hL'_sub).add (integrableOn_const hL'_cpt.measure_lt_top.ne)
      have hprod_int : IntegrableOn (fun p : ℂ × (Fin n → ℂ) ↦ P1 p.1 * P2 p.2)
          (ball (0 : ℂ) η ×ˢ L') (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact hP1_int.mul_prod hP2_int
      let S_prod : Set (Fin (n + 1) → ℂ) := e ⁻¹' (ball (0 : ℂ) η ×ˢ L')
      have hS_meas : MeasurableSet S_prod :=
        e.measurable (measurableSet_ball.prod hL'_cpt.isClosed.measurableSet)
      have hdom_int : IntegrableOn (fun z ↦ P1 (z 0) * P2 (Fin.tail z)) S_prod volume := by
        have h1 := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hprod_int
        exact h1.congr_fun (fun _ _ ↦ rfl) hS_meas
      have hpt_bound : ∀ z ∈ D, ‖g 0 z‖ ^ 2 / c₀ z * Real.exp (-Φk z) ≤
          S_prod.indicator (fun y ↦ P1 (y 0) * P2 (Fin.tail y)) z := fun z hz ↦ by
        by_cases hw : ‖z 0‖ < η
        · have hdist_z : dist (Fin.cons (0 : ℂ) (Fin.tail z)) z ≤ r_D / 2 := by
            rw [dist_pi_le_iff (half_pos hr_D).le]
            intro i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simpa [dist_eq_norm] using hw.le.trans hη_rD
            · simp [Fin.tail, (half_pos hr_D).le]
          have hcons_L : Fin.cons (0 : ℂ) (Fin.tail z) ∈ L_D := by
            rw [hL_D_eq]
            exact mem_cthickening_of_dist_le _ z (r_D / 2) (closure D) (subset_closure hz) hdist_z
          have hz_S : z ∈ S_prod := ⟨by simpa [e, mem_ball] using hw, by rwa [hL'_eq]⟩
          rw [indicator_of_mem hz_S]
          have hdist_uc : dist z (Fin.cons (0 : ℂ) (Fin.tail z)) < η_uc := by
            rw [dist_pi_lt_iff hη_uc_pos]
            intro i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simpa [dist_eq_norm] using hw.trans hη_lt_uc
            · simp [Fin.tail, hη_uc_pos]
          have hq_diff := hη_uc z (hclD_L_D (subset_closure hz))
            (Fin.cons 0 (Fin.tail z)) hcons_L hdist_uc
          rw [Real.dist_eq, abs_lt] at hq_diff
          have hq_le : ‖F_ext z‖ ^ 2 * Real.exp (-φ_sm z) ≤ P2 (Fin.tail z) := by
            have h1 : ‖F_ext (Fin.cons 0 (Fin.tail z))‖ ^ 2 *
                Real.exp (-φ_sm (Fin.cons 0 (Fin.tail z))) ≤
                ‖f (Fin.tail z)‖ ^ 2 * Real.exp (-φ (Fin.cons 0 (Fin.tail z))) := by
              rw [hF_ext_slice (Fin.tail z) (hL_D_Ω hcons_L)]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 (neg_le_neg (hφ_le_sm _ (hL_D_W hcons_L)))) (sq_nonneg _)
            dsimp only [P2]; linarith
          have hP1_nn : 0 ≤ P1 (z 0) := by
            have hs1 : 0 ≤ 1 - (‖z 0‖ ^ 2 + ε ^ 2) :=
              (sub_pos.mpr (hs_lt_one (subset_closure hz))).le
            dsimp only [P1]; positivity
          have hrew : ‖g 0 z‖ ^ 2 / c₀ z * Real.exp (-Φk z) =
              P1 (z 0) * (‖F_ext z‖ ^ 2 * Real.exp (-φ_sm z)) := by
            rw [hexpΦk (subset_closure hz)]
            dsimp only [g, c₀, s_fn, P1]
            simp only [↓reduceIte, norm_mul, mul_pow]
            field_simp [hε_pos.ne', (show ‖z 0‖ ^ 2 + ε ^ 2 ≠ 0 by positivity),
              (show ‖z 0‖ ^ 2 + δk ^ 2 ≠ 0 by positivity)]
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hq_le hP1_nn
        · have hd0 : g 0 z = 0 := by
            simp [g, dbar_blockiCutoff_eq_zero_of_le hη_pos hε_pos (not_lt.mp hw)]
          rw [hd0, norm_zero, zero_pow two_ne_zero, zero_div, zero_mul]
          by_cases hzS : z ∈ S_prod
          · rw [indicator_of_mem hzS]
            have hw' : ‖z 0‖ < η := by simpa [S_prod, e, mem_ball] using hzS.1
            exact False.elim (hw hw')
          · rw [indicator_of_notMem hzS]
      have hind_int : IntegrableOn (S_prod.indicator fun y ↦ P1 (y 0) * P2 (Fin.tail y)) D volume :=
        ((integrable_indicator_iff hS_meas).2 hdom_int).integrableOn
      have hmono := setIntegral_mono_on hg_var_int hind_int hD.measurableSet hpt_bound
      have hind_le :
          ∫ z in D, S_prod.indicator (fun y ↦ P1 (y 0) * P2 (Fin.tail y)) z ∂volume ≤
            ∫ z in S_prod, P1 (z 0) * P2 (Fin.tail z) ∂volume := by
        rw [← integral_indicator hS_meas]
        exact setIntegral_le_integral ((integrable_indicator_iff hS_meas).2 hdom_int)
          (.of_forall fun z ↦ by
            by_cases hz : z ∈ S_prod
            · rw [indicator_of_mem hz]
              have hw' : ‖z 0‖ < η := by simpa [S_prod, e, mem_ball] using hz.1
              have h1s : 0 ≤ 1 - (‖z 0‖ ^ 2 + ε ^ 2) := by
                have : ‖z 0‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
                  pow_lt_pow_left₀ (hw'.trans hη_half) (norm_nonneg _) two_ne_zero
                have : ε ^ 2 < (1 / 4 : ℝ) ^ 2 := by
                  dsimp only [ε]
                  have : η ^ 2 < (1 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hη_half hη_pos.le two_ne_zero
                  nlinarith
                nlinarith
              dsimp only [P1, P2]; positivity
            · rw [indicator_of_notMem hz]; exact le_rfl)
      have hS_val : ∫ z in S_prod, P1 (z 0) * P2 (Fin.tail z) ∂volume =
          (∫ w in ball (0 : ℂ) η, P1 w ∂volume) * ∫ z' in L', P2 z' ∂volume := by
        have heq : ∫ z in S_prod, P1 (z 0) * P2 (Fin.tail z) ∂volume =
            ∫ p in ball (0 : ℂ) η ×ˢ L', P1 p.1 * P2 p.2 ∂(volume.prod volume) :=
          hmp.setIntegral_preimage_emb e.measurableEmbedding
            (fun p : ℂ × (Fin n → ℂ) ↦ P1 p.1 * P2 p.2) (ball (0 : ℂ) η ×ˢ L')
        rw [heq, MeasureTheory.setIntegral_prod_mul P1 P2 (ball (0 : ℂ) η) L']
      have hP2_le : ∫ z' in L', P2 z' ∂volume ≤ I_f + α * volume.real L' := by
        rw [integral_add (hf_int.mono_set hL'_sub) (integrableOn_const hL'_cpt.measure_lt_top.ne),
          setIntegral_const, smul_eq_mul]
        have hsub_le : ∫ z' in L', ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')) ∂volume ≤ I_f :=
          setIntegral_mono_set hf_int (.of_forall fun _ ↦ by positivity) (.of_forall hL'_sub)
        linarith
      calc ∫ z in D, ‖g 0 z‖ ^ 2 / c₀ z * Real.exp (-Φk z) ∂volume
          ≤ (∫ w in ball (0 : ℂ) η, P1 w ∂volume) * ∫ z' in L', P2 z' ∂volume := by
            rw [← hS_val]; exact hmono.trans hind_le
        _ ≤ Real.pi * (1 + C₀ * η) * (I_f + α * volume.real L') :=
            mul_le_mul hP1_le hP2_le (setIntegral_nonneg hL'_cpt.isClosed.measurableSet
              fun _ _ ↦ by dsimp [P2]; positivity) (by positivity)
    obtain ⟨ρk, uk, _, _, hρk_zero, huk_meas, huk_weak, huk_int, huk_le⟩ :=
      exists_hasWeakDelBarOn_twisted_exhausted_domain (μ := volume) hD hη_sm hη_nn hc_η hη_levi
        hη_exh hΦk_c2 hτ_c2 hτ_pos hA_cont hA_pos hc₀_cont hc₀_pos (0 : Fin (n + 1)) hΦk_levi
        hM₀_nn hε_dbar_pos (fun j hj _ _ ↦ by simp [g, hj]) hg_closed hg_var_int hg_l2
    have huk_eq_U : ∀ z ∈ U,
        ‖uk z‖ ^ 2 / (τ z + A z) * Real.exp (-(Φk z + ρk z)) =
          ‖uk z‖ ^ 2 * ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + δk ^ 2)) * Real.exp (-φ_sm z) := by
      intro z hz
      have hzD : z ∈ D := hUD hz
      have hρ0 : ρk z = 0 := hρk_zero z hzD hz.2.le
      have hs := hs_mem (subset_closure hzD)
      have hsum : τ z + A z = (1 - s_fn z) / s_fn z := blockiTau_add_blockiA hs
      have hs_pos : 0 < s_fn z := hs.1
      have h1s_pos : 0 < 1 - s_fn z := sub_pos.mpr hs.2
      rw [hρ0, add_zero, hsum, hexpΦk (subset_closure hzD)]
      dsimp only [s_fn] at hs_pos h1s_pos ⊢
      field_simp [hs_pos.ne', h1s_pos.ne', (show ‖z 0‖ ^ 2 + δk ^ 2 ≠ 0 by positivity)]
    have huk_int_U : IntegrableOn (fun z ↦
        ‖uk z‖ ^ 2 * ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + δk ^ 2)) * Real.exp (-φ_sm z)) U volume :=
      (huk_int.mono_set hUD).congr_fun huk_eq_U hU_open.measurableSet
    have huk_le_U :
        ∫ z in U, ‖uk z‖ ^ 2 * ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + δk ^ 2)) *
          Real.exp (-φ_sm z) ∂volume ≤ B := by
      rw [← setIntegral_congr_fun hU_open.measurableSet huk_eq_U]
      have hmono_U :
          ∫ z in U, ‖uk z‖ ^ 2 / (τ z + A z) * Real.exp (-(Φk z + ρk z)) ∂volume ≤
            ∫ z in D, ‖uk z‖ ^ 2 / (τ z + A z) * Real.exp (-(Φk z + ρk z)) ∂volume :=
        setIntegral_mono_set huk_int ((ae_restrict_iff' hD.measurableSet).2 (.of_forall fun z hz ↦
          mul_nonneg (div_nonneg (sq_nonneg _) (by linarith [hτ_pos z hz, hA_pos z hz]))
            (Real.exp_nonneg _))) (.of_forall hUD)
      exact hmono_U.trans (huk_le.trans (mul_le_mul_of_nonneg_left hg_var_le (by positivity)))
    exact ⟨uk, huk_meas, huk_weak, huk_int_U, huk_le_U⟩
  choose u_seq hu_meas hu_weak hu_int hu_le using hsolve
  exact ⟨hχF_c1, hχF_weak, u_seq, fun k ↦ ⟨hu_meas k, hu_weak k, hu_int k, hu_le k⟩⟩

private lemma eq_zero_on_slice_of_weak_l2_pole {n : ℕ}
    {U : Set (Fin (n + 1) → ℂ)} {z₀' : Fin n → ℂ} {r ε B : ℝ}
    (hr : 0 < r) (hε_pos : 0 < ε) (hB_nn : 0 ≤ B)
    (hcb : closedBall (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) z₀') r ⊆ U)
    {φ_sm : (Fin (n + 1) → ℂ) → ℝ} (hφ_cont : Continuous φ_sm)
    {h : (Fin (n + 1) → ℂ) → ℂ} (hh_cont : ContinuousOn h U)
    (hh_mem_C : MemLp h 2 (volume.restrict (closedBall (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) z₀') r)))
    {u_seq : ℕ → (Fin (n + 1) → ℂ) → ℂ} {σ : ℕ → ℕ} (hσ_mono : StrictMono σ)
    (hu_meas : ∀ k, AEStronglyMeasurable (u_seq k) (volume.restrict U))
    (hu_mem_U : ∀ k, MemLp (u_seq k) 2 (volume.restrict U))
    (hu_int : ∀ k, IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 2 *
      ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (ε / ((k : ℝ) + 2)) ^ 2)) *
      Real.exp (-φ_sm z)) U volume)
    (hu_le : ∀ k, ∫ z in U, ‖u_seq k z‖ ^ 2 *
      ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (ε / ((k : ℝ) + 2)) ^ 2)) *
      Real.exp (-φ_sm z) ∂volume ≤ B)
    (hweak_C : ∀ g_test : (Fin (n + 1) → ℂ) → ℂ,
      MemLp g_test 2 (volume.restrict (closedBall (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) z₀') r)) →
      Tendsto (fun k ↦ ∫ z in closedBall (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) z₀') r,
        conj (g_test z) * u_seq (σ k) z ∂volume) atTop
        (𝓝 (∫ z in closedBall (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) z₀') r,
          conj (g_test z) * h z ∂volume))) :
    h (Fin.cons 0 z₀') = 0 := by
  let C := closedBall (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) z₀') r
  have hC_cpt : IsCompact C := isCompact_closedBall _ _
  let δ_seq (k : ℕ) : ℝ := ε / ((k : ℝ) + 2)
  have hδ_pos (k : ℕ) : 0 < δ_seq k := by positivity
  have hpole_j (j : ℕ) :
      let δj : ℝ := (ε / 2) / ((j : ℝ) + 1)
      ∫ z in C, ‖h z‖ ^ 2 * (ε ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2)) * Real.exp (-φ_sm z) ∂volume ≤ B := by
    intro δj
    have hδj_pos : 0 < δj := by positivity
    let ρj : (Fin (n + 1) → ℂ) → ℝ := fun z ↦ φ_sm z + Real.log ((‖z 0‖ ^ 2 + δj ^ 2) / ε ^ 2)
    have hρj_cont : ContinuousOn ρj C := by
      have h1 : Continuous (fun z : Fin (n + 1) → ℂ ↦ ‖z 0‖ ^ 2 + δj ^ 2) :=
        ((continuous_apply (0 : Fin (n + 1))).norm.pow 2).add continuous_const
      have h2 : Continuous (fun z : Fin (n + 1) → ℂ ↦ (‖z 0‖ ^ 2 + δj ^ 2) / ε ^ 2) :=
        h1.div_const (ε ^ 2)
      have h3 : Continuous (fun z : Fin (n + 1) → ℂ ↦ Real.log ((‖z 0‖ ^ 2 + δj ^ 2) / ε ^ 2)) :=
        h2.log fun z ↦ by positivity
      exact (hφ_cont.add h3).continuousOn
    have hexp_ρj (z : Fin (n + 1) → ℂ) :
        Real.exp (-ρj z) = (ε ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2)) * Real.exp (-φ_sm z) := by
      dsimp only [ρj]
      rw [show -(φ_sm z + Real.log ((‖z 0‖ ^ 2 + δj ^ 2) / ε ^ 2)) =
          -Real.log ((‖z 0‖ ^ 2 + δj ^ 2) / ε ^ 2) + (-φ_sm z) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (ε / δj)
    have hbdd_ev : ∀ᶠ k in atTop,
        ∑ _ : Unit, ∫ z in C, ‖u_seq (σ k) z‖ ^ 2 * Real.exp (-ρj z) ∂volume ≤ B :=
      (Filter.eventually_ge_atTop k₀).mono fun k hk ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]
        have hδ_le : δ_seq (σ k) ≤ δj := by
          have hk_lt : ε / δj < (σ k : ℝ) + 2 :=
            hk₀.trans_le (by
              have : (k₀ : ℝ) ≤ (σ k : ℝ) := Nat.cast_le.2 (hk.trans (hσ_mono.id_le k))
              linarith)
          dsimp only [δ_seq]
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (σ k : ℝ) + 2)]
          have h1 := (div_lt_iff₀ hδj_pos).1 hk_lt
          linarith
        have hle_pt (z : Fin (n + 1) → ℂ) :
            ‖u_seq (σ k) z‖ ^ 2 * Real.exp (-ρj z) ≤
              ‖u_seq (σ k) z‖ ^ 2 * ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (δ_seq (σ k)) ^ 2)) *
                Real.exp (-φ_sm z) := by
          rw [hexp_ρj, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h1 : ε ^ 2 ≤ ‖z 0‖ ^ 2 + ε ^ 2 := by linarith [sq_nonneg ‖z 0‖]
          have h2 : ‖z 0‖ ^ 2 + (δ_seq (σ k)) ^ 2 ≤ ‖z 0‖ ^ 2 + δj ^ 2 := by
            have : (δ_seq (σ k)) ^ 2 ≤ δj ^ 2 := pow_le_pow_left₀ (hδ_pos _).le hδ_le 2
            linarith
          exact div_le_div₀ (by positivity) h1 (by positivity) h2
        have hint_C : IntegrableOn (fun z ↦ ‖u_seq (σ k) z‖ ^ 2 * Real.exp (-ρj z)) C volume :=
          ((hu_int (σ k)).mono_set hcb).mono'
            (((((hu_meas (σ k)).mono_measure (Measure.restrict_mono hcb le_rfl)).norm.pow 2).mul
              ((Real.continuous_exp.comp_continuousOn hρj_cont.neg).aestronglyMeasurable
                hC_cpt.isClosed.measurableSet)))
            (.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
              exact hle_pt z)
        exact (setIntegral_mono_on hint_C ((hu_int (σ k)).mono_set hcb)
          hC_cpt.isClosed.measurableSet fun z _ ↦ hle_pt z).trans
          ((setIntegral_mono_set (hu_int (σ k)) (.of_forall fun _ ↦ by positivity)
            (.of_forall hcb)).trans (hu_le (σ k)))
    have hlsc := Complex.sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (α := Unit)
      (μ := volume) hC_cpt hρj_cont (ρ_seq := fun _ ↦ ρj) (.of_forall fun _ ↦ hρj_cont)
      (fun _ _ ↦ tendsto_const_nhds) (u_seq := fun k _ ↦ u_seq (σ k)) (u := fun _ ↦ h)
      (fun _ ↦ hh_mem_C)
      (.of_forall fun k _ ↦ (hu_mem_U (σ k)).mono_measure (Measure.restrict_mono hcb le_rfl))
      (fun _ ↦ hweak_C) hB_nn hbdd_ev
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] at hlsc
    exact (setIntegral_congr_fun hC_cpt.isClosed.measurableSet fun z _ ↦ by
      rw [hexp_ρj z]; ring).symm.trans_le hlsc
  have hC_ne : C.Nonempty := ⟨Fin.cons 0 z₀', mem_closedBall_self hr.le⟩
  obtain ⟨zc, _, hzc_min⟩ := hC_cpt.exists_isMinOn hC_ne
    (continuous_const.mul (Real.continuous_exp.comp hφ_cont.neg)).continuousOn
  let c_low : ℝ := ε ^ 2 * Real.exp (-φ_sm zc)
  have hc_low_pos : 0 < c_low := by positivity
  have hlint_j (j : ℕ) :
      let δj : ℝ := (ε / 2) / ((j : ℝ) + 1)
      ∫⁻ z in C, ENNReal.ofReal (‖h z‖ ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2)) ∂volume ≤
        ENNReal.ofReal (B / c_low) := by
    intro δj
    have hδj_pos : 0 < δj := by positivity
    have hden_cont : Continuous (fun z : Fin (n + 1) → ℂ ↦ ‖z 0‖ ^ 2 + δj ^ 2) :=
      ((continuous_apply (0 : Fin (n + 1))).norm.pow 2).add continuous_const
    have hcont_j : ContinuousOn (fun z : Fin (n + 1) → ℂ ↦ ‖h z‖ ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2)) C :=
      ((hh_cont.mono hcb).norm.pow 2).div hden_cont.continuousOn fun z _ ↦ by positivity
    have hint_j : IntegrableOn (fun z ↦ ‖h z‖ ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2)) C volume :=
      hcont_j.integrableOn_compact hC_cpt
    have hcont_w : ContinuousOn (fun z : Fin (n + 1) → ℂ ↦
        ‖h z‖ ^ 2 * (ε ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2)) * Real.exp (-φ_sm z)) C :=
      (((hh_cont.mono hcb).norm.pow 2).mul
        (continuousOn_const.div hden_cont.continuousOn fun z _ ↦ by positivity)).mul
        (Real.continuous_exp.comp hφ_cont.neg).continuousOn
    have hmono := setIntegral_mono_on (hint_j.const_mul c_low)
      (hcont_w.integrableOn_compact hC_cpt) hC_cpt.isClosed.measurableSet fun z hz ↦ by
        have hlow : c_low ≤ ε ^ 2 * Real.exp (-φ_sm z) := hzc_min hz
        have hrew : ‖h z‖ ^ 2 * (ε ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2)) * Real.exp (-φ_sm z) =
            (ε ^ 2 * Real.exp (-φ_sm z)) * (‖h z‖ ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hlow (by positivity)
    rw [integral_const_mul] at hmono
    have hdiv_le : ∫ z in C, ‖h z‖ ^ 2 / (‖z 0‖ ^ 2 + δj ^ 2) ∂volume ≤ B / c_low :=
      (le_div_iff₀' hc_low_pos).2 (hmono.trans (hpole_j j))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_j (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hdiv_le
  have hlint_fin :
      ∫⁻ z in C, ENNReal.ofReal (‖h z‖ ^ 2 / ‖z 0‖ ^ 2) ∂volume < (∞ : ℝ≥0∞) := by
    let fj (j : ℕ) (z : Fin (n + 1) → ℂ) : ℝ≥0∞ :=
      ENNReal.ofReal (‖h z‖ ^ 2 / (‖z 0‖ ^ 2 + ((ε / 2) / ((j : ℝ) + 1)) ^ 2))
    have hfj_meas (j : ℕ) : AEMeasurable (fj j) (volume.restrict C) :=
      (((hh_cont.mono hcb).norm.pow 2).div
        (((continuous_apply 0).norm.pow 2).add continuous_const).continuousOn
        fun z _ ↦ show ‖z 0‖ ^ 2 + ((ε / 2) / ((j : ℝ) + 1)) ^ 2 ≠ 0 by
          positivity).aemeasurable hC_cpt.isClosed.measurableSet |>.ennreal_ofReal
    have hfj_mono : ∀ᵐ z ∂(volume.restrict C), Monotone fun j ↦ fj j z :=
      .of_forall fun z i j hij ↦
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by
        have h1 : (ε / 2) / ((j : ℝ) + 1) ≤ (ε / 2) / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_left (half_pos hε_pos).le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hij 1)
        have h2 : ((ε / 2) / ((j : ℝ) + 1)) ^ 2 ≤ ((ε / 2) / ((i : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        linarith))
    have hae_ne0 : ∀ᵐ z ∂(volume.restrict C), z 0 ≠ 0 := by
      rw [ae_iff]
      have hsub : {z : Fin (n + 1) → ℂ | ¬z 0 ≠ 0} ⊆ {z : Fin (n + 1) → ℂ | z 0 = 0} :=
        fun _ hz ↦ not_not.mp hz
      exact measure_mono_null hsub
        (measure_mono_null Subset.rfl ((Measure.restrict_le_self _).trans_eq
          volume_zero_slice_eq_zero |>.antisymm zero_le))
    have hsup_eq : ∫⁻ z in C, ENNReal.ofReal (‖h z‖ ^ 2 / ‖z 0‖ ^ 2) ∂volume =
        ∫⁻ z in C, ⨆ j : ℕ, fj j z ∂volume := by
      refine lintegral_congr_ae (hae_ne0.mono fun z hz0 ↦ ?_)
      have hz_pos : 0 < ‖z 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
      have hlim_real : Tendsto
          (fun j : ℕ ↦ ‖h z‖ ^ 2 / (‖z 0‖ ^ 2 + ((ε / 2) / ((j : ℝ) + 1)) ^ 2))
          atTop (𝓝 (‖h z‖ ^ 2 / ‖z 0‖ ^ 2)) := by
        have hδ0 : Tendsto (fun j : ℕ ↦ ((ε / 2) / ((j : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun j : ℕ ↦ (ε / 2) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using h1.pow 2
        have hden : Tendsto (fun j : ℕ ↦ ‖z 0‖ ^ 2 + ((ε / 2) / ((j : ℝ) + 1)) ^ 2) atTop
            (𝓝 (‖z 0‖ ^ 2 + 0)) := tendsto_const_nhds.add hδ0
        rw [add_zero] at hden
        exact tendsto_const_nhds.div hden hz_pos.ne'
      have hlim_e : Tendsto (fun j : ℕ ↦ fj j z) atTop
          (𝓝 (ENNReal.ofReal (‖h z‖ ^ 2 / ‖z 0‖ ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
      have hmono_z : Monotone (fun j ↦ fj j z) := fun i j hij ↦
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by
          have h1 : (ε / 2) / ((j : ℝ) + 1) ≤ (ε / 2) / ((i : ℝ) + 1) :=
            div_le_div_of_nonneg_left (half_pos hε_pos).le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hij 1)
          have h2 : ((ε / 2) / ((j : ℝ) + 1)) ^ 2 ≤ ((ε / 2) / ((i : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          linarith))
      exact (tendsto_nhds_unique hlim_e (tendsto_atTop_iSup hmono_z))
    rw [hsup_eq, lintegral_iSup' hfj_meas hfj_mono]
    exact (iSup_le fun j ↦ hlint_j j).trans_lt ENNReal.ofReal_lt_top
  exact eq_zero_on_slice_of_lintegral_inv_norm_sq_lt_top hh_cont hr hcb hlint_fin

private lemma exists_holomorphic_limit_of_twisted_seq {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℂ)}
    {f : (Fin n → ℂ) → ℂ} {F_ext : (Fin (n + 1) → ℂ) → ℂ}
    (hF_ext_slice : ∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ Ω → F_ext (Fin.cons 0 z') = f z')
    {D U K : Set (Fin (n + 1) → ℂ)} (hU_open : IsOpen U) (hUD : U ⊆ D)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hclD_Ω : closure D ⊆ Ω) (hclD_cpt : IsCompact (closure D))
    {φ_sm : (Fin (n + 1) → ℂ) → ℝ} (hφ_sm_cinf : ContDiff ℝ ∞ φ_sm)
    {η ε B : ℝ} (hε_pos : 0 < ε) (hB_nn : 0 ≤ B)
    (hχF_c1 : ContDiffOn ℝ 1 (fun z : Fin (n + 1) → ℂ ↦ (blockiCutoff η ε (z 0) : ℂ) * F_ext z) D)
    {g : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ}
    (hχF_weak : Complex.HasWeakDelBarOn volume D
      (fun z : Fin (n + 1) → ℂ ↦ (blockiCutoff η ε (z 0) : ℂ) * F_ext z) g)
    {u_seq : ℕ → (Fin (n + 1) → ℂ) → ℂ}
    (hu_meas : ∀ k, AEStronglyMeasurable (u_seq k) (volume.restrict D))
    (hu_weak : ∀ k, Complex.HasWeakDelBarOn volume D (u_seq k) g)
    (hu_int : ∀ k, IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 2 *
      ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (ε / ((k : ℝ) + 2)) ^ 2)) *
      Real.exp (-φ_sm z)) U volume)
    (hu_le : ∀ k, ∫ z in U, ‖u_seq k z‖ ^ 2 *
      ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (ε / ((k : ℝ) + 2)) ^ 2)) *
      Real.exp (-φ_sm z) ∂volume ≤ B) :
    ∃ F : (Fin (n + 1) → ℂ) → ℂ,
      DifferentiableOn ℂ F U ∧
      (∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ U → F (Fin.cons 0 z') = f z') ∧
      ∫ z in K, ‖(blockiCutoff η ε (z 0) : ℂ) * F_ext z - F z‖ ^ 2 *
        Real.exp (-φ_sm z) ∂volume ≤ B := by
  let χF : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ (blockiCutoff η ε (z 0) : ℂ) * F_ext z
  let δ_seq (k : ℕ) : ℝ := ε / ((k : ℝ) + 2)
  have hδ_pos (k : ℕ) : 0 < δ_seq k := by positivity
  have hδ_lt (k : ℕ) : δ_seq k < ε := by
    dsimp only [δ_seq]
    exact div_lt_self hε_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hg_closed : Complex.IsWeakDelBarClosedOn volume D g := hχF_weak.isWeakDelBarClosedOn
  obtain ⟨C_exh, hC_mono, hC_cpt, hC_sub, _, hC_union, hC_cov⟩ :=
    Complex.exists_compact_exhaustion_open hU_open
  obtain ⟨Msm_raw, hMsm_raw⟩ := hclD_cpt.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hφ_sm_cinf.continuous).continuousOn
  let Msm : ℝ := max 0 Msm_raw
  have hu_bdd_U (k : ℕ) :
      IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 2 * Real.exp (-φ_sm z)) U volume ∧
        ∫ z in U, ‖u_seq k z‖ ^ 2 * Real.exp (-φ_sm z) ∂volume ≤ B ∧
        MemLp (u_seq k) 2 (volume.restrict U) ∧
        ∫ z in U, ‖u_seq k z‖ ^ 2 ∂volume ≤ Msm * B := by
    have hfrac_ge (z : Fin (n + 1) → ℂ) :
        1 ≤ (‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (δ_seq k) ^ 2) :=
      (one_le_div (by positivity)).2 (by
        have hlt := hδ_lt k
        nlinarith [hδ_pos k])
    have hint_sm : IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 2 * Real.exp (-φ_sm z)) U volume :=
      (hu_int k).mono' (((hu_meas k).mono_measure (Measure.restrict_mono hUD le_rfl)).norm.pow 2
        |>.mul (Real.continuous_exp.comp hφ_sm_cinf.continuous.neg).aestronglyMeasurable) (by
          filter_upwards [ae_restrict_mem hU_open.measurableSet] with z _
          rw [Real.norm_of_nonneg (by positivity)]
          calc ‖u_seq k z‖ ^ 2 * Real.exp (-φ_sm z)
              = ‖u_seq k z‖ ^ 2 * 1 * Real.exp (-φ_sm z) := by ring
            _ ≤ ‖u_seq k z‖ ^ 2 * ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (δ_seq k) ^ 2)) *
                  Real.exp (-φ_sm z) := by
                gcongr; exact hfrac_ge z)
    have hle_sm : ∫ z in U, ‖u_seq k z‖ ^ 2 * Real.exp (-φ_sm z) ∂volume ≤ B :=
      (setIntegral_mono_on hint_sm (hu_int k) hU_open.measurableSet fun z _ ↦ by
        calc ‖u_seq k z‖ ^ 2 * Real.exp (-φ_sm z)
            = ‖u_seq k z‖ ^ 2 * 1 * Real.exp (-φ_sm z) := by ring
          _ ≤ ‖u_seq k z‖ ^ 2 * ((‖z 0‖ ^ 2 + ε ^ 2) / (‖z 0‖ ^ 2 + (δ_seq k) ^ 2)) *
                Real.exp (-φ_sm z) := by
              gcongr; exact hfrac_ge z).trans (hu_le k)
    have hsq_int : IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 2) U volume :=
      (hint_sm.const_mul Msm).mono'
        (((hu_meas k).mono_measure (Measure.restrict_mono hUD le_rfl)).norm.pow 2) (by
          filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hexp : Real.exp (φ_sm z) ≤ Msm := by
            have hb := hMsm_raw z (subset_closure (hUD hz))
            dsimp only [Function.comp_apply] at hb
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hb
            exact hb.trans (le_max_right _ _)
          have h1 : ‖u_seq k z‖ ^ 2 =
              Real.exp (φ_sm z) * (‖u_seq k z‖ ^ 2 * Real.exp (-φ_sm z)) := by
            have he : Real.exp (φ_sm z) * Real.exp (-φ_sm z) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            linear_combination -‖u_seq k z‖ ^ 2 * he
          conv_lhs => rw [h1]
          exact mul_le_mul_of_nonneg_right hexp (by positivity))
    have hmem : MemLp (u_seq k) 2 (volume.restrict U) :=
      (memLp_two_iff_integrable_sq_norm
        ((hu_meas k).mono_measure (Measure.restrict_mono hUD le_rfl))).2 hsq_int
    have hsq_le : ∫ z in U, ‖u_seq k z‖ ^ 2 ∂volume ≤ Msm * B := by
      have hmono := setIntegral_mono_on hsq_int (hint_sm.const_mul Msm) hU_open.measurableSet
        fun z hz ↦ by
          have hexp : Real.exp (φ_sm z) ≤ Msm := by
            have hb := hMsm_raw z (subset_closure (hUD hz))
            dsimp only [Function.comp_apply] at hb
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hb
            exact hb.trans (le_max_right _ _)
          have h1 : ‖u_seq k z‖ ^ 2 =
              Real.exp (φ_sm z) * (‖u_seq k z‖ ^ 2 * Real.exp (-φ_sm z)) := by
            have he : Real.exp (φ_sm z) * Real.exp (-φ_sm z) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            linear_combination -‖u_seq k z‖ ^ 2 * he
          conv_lhs => rw [h1]
          exact mul_le_mul_of_nonneg_right hexp (by positivity)
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hle_sm (le_max_left _ _))
    exact ⟨hint_sm, hle_sm, hmem, hsq_le⟩
  obtain ⟨u_lim, σ, hσ_mono, hu_lim_loc, hu_lim_mem, hweak_Cm, hweak_test⟩ :=
    Complex.exists_weak_l2_loc_subseq (α := Unit) (μ := volume) hU_open hC_mono hC_cpt hC_sub
      hC_union hC_cov (u := fun k _ ↦ u_seq k) (M := fun _ ↦ Msm * B) (N := fun _ ↦ 0)
      fun m k _ _ ↦ ⟨(hu_bdd_U k).2.2.1.mono_measure (Measure.restrict_mono (hC_sub m) le_rfl),
        (setIntegral_mono_set
          ((memLp_two_iff_integrable_sq_norm (hu_bdd_U k).2.2.1.aestronglyMeasurable).1
            (hu_bdd_U k).2.2.1)
          (.of_forall fun _ ↦ sq_nonneg _) (.of_forall (hC_sub m))).trans (hu_bdd_U k).2.2.2⟩
  have hu_lim_weak : Complex.HasWeakDelBarOn volume U (u_lim ()) g := by
    refine ⟨hu_lim_loc (), fun j ↦ (hg_closed.locallyIntegrableOn j).mono_set hUD,
      fun ψ hψ hψc hψU j ↦ ?_⟩
    have hdbar_cont : Continuous fun z ↦ TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) := by
      have hdf := (hψ.of_le (by simp)).continuous_fderiv one_ne_zero
      simp only [TauCeti.conjWirtingerDeriv_apply]
      exact (((hdf.clm_apply continuous_const).add
        ((hdf.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)
    have hdbar_ts :
        tsupport (fun z ↦ TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1)) ⊆ tsupport ψ :=
      closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
        change TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) = 0
        rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq,
          TauCeti.conjWirtingerDeriv_apply]
        simp) (isClosed_tsupport ψ)
    have hdbar_cpt : HasCompactSupport fun z ↦ TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) :=
      HasCompactSupport.of_support_subset_isCompact hψc ((subset_tsupport _).trans hdbar_ts)
    have hlim := hweak_test () _ hdbar_cont hdbar_cpt (hdbar_ts.trans hψU)
    have hconst (k : ℕ) :
        ∫ z, u_seq (σ k) z * TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) ∂volume =
          -∫ z, g j z * ψ z ∂volume :=
      (hu_weak (σ k)).2.2 ψ hψ hψc (hψU.trans hUD) j
    exact tendsto_nhds_unique hlim (by simpa only [hconst] using tendsto_const_nhds)
  have hdiff_weak : Complex.HasWeakDelBarOn volume U (χF - u_lim ()) 0 := by
    have h1 : Complex.HasWeakDelBarOn volume U χF g :=
      ⟨hχF_weak.1.mono_set hUD, fun j ↦ (hχF_weak.2.1 j).mono_set hUD,
        fun ψ hψ hψc hψU j ↦ hχF_weak.2.2 ψ hψ hψc (hψU.trans hUD) j⟩
    simpa only [sub_self] using h1.sub hu_lim_weak
  obtain ⟨F, hF_holo, hF_ae⟩ := hdiff_weak.exists_differentiableOn_ae_eq hU_open
  let h : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ χF z - F z
  have hh_cont : ContinuousOn h U := (hχF_c1.continuousOn.mono hUD).sub hF_holo.continuousOn
  have hu_eq_h_ae : u_lim () =ᵐ[volume.restrict U] h :=
    hF_ae.mono fun z hz ↦ by
      dsimp only [Pi.sub_apply] at hz; dsimp only [h]; linear_combination -hz
  have hF_slice : ∀ z₀' : Fin n → ℂ, Fin.cons (0 : ℂ) z₀' ∈ U → F (Fin.cons 0 z₀') = f z₀' := by
    intro z₀' hz₀'
    obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hz₀')
    let C := closedBall (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) z₀') r
    have hC_cpt : IsCompact C := isCompact_closedBall _ _
    obtain ⟨m, hm⟩ := hC_cov C hcb hC_cpt
    have hweak_C (g_test : (Fin (n + 1) → ℂ) → ℂ) (hg_test : MemLp g_test 2 (volume.restrict C)) :
        Tendsto (fun k ↦ ∫ z in C, conj (g_test z) * u_seq (σ k) z ∂volume) atTop
          (𝓝 (∫ z in C, conj (g_test z) * h z ∂volume)) := by
      let g_ext := C.indicator g_test
      have hg_ext : MemLp g_ext 2 (volume.restrict (C_exh m)) :=
        (memLp_indicator_iff_restrict hC_cpt.isClosed.measurableSet.nullMeasurableSet).2
          (by rw [Measure.restrict_restrict_of_subset hm]; exact hg_test)
      have hpair (q : (Fin (n + 1) → ℂ) → ℂ) :
          ∫ z in C_exh m, conj (g_ext z) * q z ∂volume =
            ∫ z in C, conj (g_test z) * q z ∂volume := by
        have hind : (fun z ↦ conj (g_ext z) * q z) = C.indicator fun z ↦ conj (g_test z) * q z := by
          ext z; by_cases hz : z ∈ C <;> simp [g_ext, hz]
        rw [hind, integral_indicator hC_cpt.isClosed.measurableSet,
          Measure.restrict_restrict_of_subset hm]
      have huC : ∫ z in C, conj (g_test z) * u_lim () z ∂volume =
          ∫ z in C, conj (g_test z) * h z ∂volume :=
        integral_congr_ae ((hu_eq_h_ae.filter_mono
          (ae_mono (Measure.restrict_mono hcb le_rfl))).mono fun z hz ↦ by dsimp only; rw [hz])
      simpa only [hpair, huC] using hweak_Cm m () g_ext hg_ext
    have hh_mem_C : MemLp h 2 (volume.restrict C) :=
      ((hu_lim_mem m ()).mono_measure (Measure.restrict_mono hm le_rfl)).ae_eq
        (hu_eq_h_ae.filter_mono (ae_mono (Measure.restrict_mono hcb le_rfl)))
    have hh0 : h (Fin.cons 0 z₀') = 0 :=
      eq_zero_on_slice_of_weak_l2_pole hr hε_pos hB_nn hcb hφ_sm_cinf.continuous hh_cont hh_mem_C
        hσ_mono (fun k ↦ (hu_meas k).mono_measure (Measure.restrict_mono hUD le_rfl))
        (fun k ↦ (hu_bdd_U k).2.2.1) hu_int hu_le hweak_C
    have hχ0 : blockiCutoff η ε 0 = 1 := blockiCutoff_zero hε_pos
    have hF_ext0 : F_ext (Fin.cons 0 z₀') = f z₀' :=
      hF_ext_slice z₀' (hclD_Ω (subset_closure (hUD hz₀')))
    dsimp only [h, χF] at hh0
    simp only [Fin.cons_zero, hχ0, ofReal_one, one_mul, hF_ext0, sub_eq_zero] at hh0
    exact hh0.symm
  have hh_K_sm : ∫ z in K, ‖h z‖ ^ 2 * Real.exp (-φ_sm z) ∂volume ≤ B := by
    obtain ⟨m, hm⟩ := hC_cov K hKU hK
    have hh_mem_K : MemLp h 2 (volume.restrict K) :=
      ((hu_lim_mem m ()).mono_measure (Measure.restrict_mono hm le_rfl)).ae_eq
        (hu_eq_h_ae.filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl)))
    have hweak_K (g_test : (Fin (n + 1) → ℂ) → ℂ) (hg_test : MemLp g_test 2 (volume.restrict K)) :
        Tendsto (fun k ↦ ∫ z in K, conj (g_test z) * u_seq (σ k) z ∂volume) atTop
          (𝓝 (∫ z in K, conj (g_test z) * h z ∂volume)) := by
      let g_ext := K.indicator g_test
      have hg_ext : MemLp g_ext 2 (volume.restrict (C_exh m)) :=
        (memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet).2
          (by rw [Measure.restrict_restrict_of_subset hm]; exact hg_test)
      have hpair (q : (Fin (n + 1) → ℂ) → ℂ) :
          ∫ z in C_exh m, conj (g_ext z) * q z ∂volume =
            ∫ z in K, conj (g_test z) * q z ∂volume := by
        have hind : (fun z ↦ conj (g_ext z) * q z) = K.indicator fun z ↦ conj (g_test z) * q z := by
          ext z; by_cases hz : z ∈ K <;> simp [g_ext, hz]
        rw [hind, integral_indicator hK.isClosed.measurableSet,
          Measure.restrict_restrict_of_subset hm]
      have huK : ∫ z in K, conj (g_test z) * u_lim () z ∂volume =
          ∫ z in K, conj (g_test z) * h z ∂volume :=
        integral_congr_ae ((hu_eq_h_ae.filter_mono
          (ae_mono (Measure.restrict_mono hKU le_rfl))).mono fun z hz ↦ by dsimp only; rw [hz])
      simpa only [hpair, huK] using hweak_Cm m () g_ext hg_ext
    have hlsc := Complex.sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (α := Unit)
      (μ := volume) hK hφ_sm_cinf.continuous.continuousOn (ρ_seq := fun _ ↦ φ_sm)
      (.of_forall fun _ ↦ hφ_sm_cinf.continuous.continuousOn) (fun _ _ ↦ tendsto_const_nhds)
      (u_seq := fun k _ ↦ u_seq (σ k)) (u := fun _ ↦ h) (fun _ ↦ hh_mem_K)
      (.of_forall fun k _ ↦ (hu_bdd_U (σ k)).2.2.1.mono_measure (Measure.restrict_mono hKU le_rfl))
      (fun _ ↦ hweak_K) hB_nn
      (.of_forall fun k ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]
        exact (setIntegral_mono_set (hu_bdd_U (σ k)).1 (.of_forall fun _ ↦ by positivity)
          (.of_forall hKU)).trans (hu_bdd_U (σ k)).2.1)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] using hlsc
  exact ⟨F, hF_holo, hF_slice, hh_K_sm⟩

private lemma integral_cutoff_mul_ext_le {n : ℕ}
    {φ : (Fin (n + 1) → ℂ) → ℝ} {F_ext : (Fin (n + 1) → ℂ) → ℂ}
    {D K L_D : Set (Fin (n + 1) → ℂ)} {L' : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hKD : K ⊆ D)
    {r_D η ε M_φ : ℝ} (hr_D : 0 < r_D) (hη_pos : 0 < η) (hη_rD : η ≤ r_D / 2)
    (hM_φ_pos : 0 < M_φ)
    (hL_D_eq : L_D = cthickening (r_D / 2) (closure D))
    (hL'_eq : L' = {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ L_D})
    (hL'_cpt : IsCompact L')
    (hFφ_le : ∀ {z : Fin (n + 1) → ℂ}, z ∈ closure D →
      ‖F_ext z‖ ^ 2 * Real.exp (-φ z) ≤ M_φ)
    (hχF_K_int : IntegrableOn
      (fun z ↦ ‖(blockiCutoff η ε (z 0) : ℂ) * F_ext z‖ ^ 2 * Real.exp (-φ z)) K volume) :
    ∫ z in K, ‖(blockiCutoff η ε (z 0) : ℂ) * F_ext z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
      M_φ * (Real.pi * η ^ 2 * volume.real L') := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1))
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
  let S_prod : Set (Fin (n + 1) → ℂ) := e ⁻¹' (ball (0 : ℂ) η ×ˢ L')
  have hS_meas : MeasurableSet S_prod :=
    e.measurable (measurableSet_ball.prod hL'_cpt.isClosed.measurableSet)
  have hvol_S : volume.real S_prod = Real.pi * η ^ 2 * volume.real L' := by
    have hvol_ball : volume.real (ball (0 : ℂ) η) = Real.pi * η ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hη_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    rw [Measure.real, hmp.measure_preimage
      (measurableSet_ball.prod hL'_cpt.isClosed.measurableSet).nullMeasurableSet,
      Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real, hvol_ball]
  have hS_lt : volume S_prod < (∞ : ℝ≥0∞) := by
    rw [hmp.measure_preimage
      (measurableSet_ball.prod hL'_cpt.isClosed.measurableSet).nullMeasurableSet,
      Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top hL'_cpt.measure_lt_top
  have hind_int : IntegrableOn (S_prod.indicator fun _ ↦ M_φ) K volume :=
    ((integrable_indicator_iff hS_meas).2 (integrableOn_const hS_lt.ne)).integrableOn
  have hmono := setIntegral_mono_on hχF_K_int hind_int hK.isClosed.measurableSet fun z hz ↦ by
    by_cases hw : ‖z 0‖ < η
    · have hdist_z : dist (Fin.cons (0 : ℂ) (Fin.tail z)) z ≤ r_D / 2 := by
        rw [dist_pi_le_iff (half_pos hr_D).le]
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [dist_eq_norm] using hw.le.trans hη_rD
        · simp [Fin.tail, (half_pos hr_D).le]
      have hcons_L : Fin.cons (0 : ℂ) (Fin.tail z) ∈ L_D := by
        rw [hL_D_eq]
        exact mem_cthickening_of_dist_le _ z (r_D / 2) (closure D) (subset_closure (hKD hz)) hdist_z
      have hzS : z ∈ S_prod := ⟨by simpa [e, mem_ball] using hw, by rwa [hL'_eq]⟩
      rw [indicator_of_mem hzS]
      have hχ1 : ‖(blockiCutoff η ε (z 0) : ℂ)‖ ^ 2 ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (blockiCutoff_nonneg _)]
        have h0 := blockiCutoff_nonneg (η := η) (ε := ε) (z 0)
        have h1 := blockiCutoff_le_one (η := η) (ε := ε) (z 0)
        nlinarith
      rw [norm_mul, mul_pow, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hχ1).trans (hFφ_le (subset_closure (hKD hz)))
    · have h0 : blockiCutoff η ε (z 0) = 0 := blockiCutoff_eq_zero_of_le hη_pos (not_lt.mp hw)
      rw [h0, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero, zero_mul]
      by_cases hzS : z ∈ S_prod
      · rw [indicator_of_mem hzS]; exact hM_φ_pos.le
      · rw [indicator_of_notMem hzS]
  have hind_le :
      ∫ z in K, S_prod.indicator (fun _ ↦ M_φ) z ∂volume ≤
        M_φ * (Real.pi * η ^ 2 * volume.real L') := by
    calc ∫ z in K, S_prod.indicator (fun _ ↦ M_φ) z ∂volume
        ≤ ∫ z, S_prod.indicator (fun _ ↦ M_φ) z ∂volume :=
          setIntegral_le_integral
            ((integrable_indicator_iff hS_meas).2 (integrableOn_const hS_lt.ne))
            (.of_forall fun z ↦ by
              by_cases hz : z ∈ S_prod
              · rw [indicator_of_mem hz]; exact hM_φ_pos.le
              · rw [indicator_of_notMem hz]; exact le_rfl)
      _ = volume.real S_prod * M_φ := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
      _ = M_φ * (Real.pi * η ^ 2 * volume.real L') := by rw [hvol_S]; ring
  exact hmono.trans hind_le

/-- **Sharp subdomain $L^2$ extension on `Fin (n + 1) → ℂ`**: given a smoothly exhausted
subdomain `D ⋐ Ω`, a compact subset `K ⊆ D`, a global holomorphic extension `F_ext` of `f` on `Ω`,
and any tolerance `κ > 0`, there exist an open neighborhood `U` (`K ⊆ U ⊆ D`) and a holomorphic
function `F` on `U` agreeing with `f` on `{z' | Fin.cons 0 z' ∈ U}` with
`∫ z in K, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ (√(Real.pi * I_f) + κ) ^ 2`. -/
theorem exists_subdomain_sharp_extension {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℂ)} (hΩ : IsOpen Ω)
    (hΩ_slice : ∀ z ∈ Ω, ‖z 0‖ < 1)
    {φ : (Fin (n + 1) → ℂ) → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (hφ_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω)
    {f : (Fin n → ℂ) → ℂ}
    (hf_int : IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')))
      {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω} volume)
    {F_ext : (Fin (n + 1) → ℂ) → ℂ} (hF_ext_holo : DifferentiableOn ℂ F_ext Ω)
    (hF_ext_slice : ∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ Ω → F_ext (Fin.cons 0 z') = f z')
    {D K : Set (Fin (n + 1) → ℂ)} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hclD_Ω : closure D ⊆ Ω) (hclD_cpt : IsCompact (closure D))
    {η_exh : (Fin (n + 1) → ℂ) → ℝ} (hη_sm : ContDiffOn ℝ ∞ η_exh D)
    (hη_nn : ∀ z ∈ D, 0 ≤ η_exh z) {c_η : ℝ} (hc_η : 0 < c_η)
    (hη_levi : ∀ z ∈ D, ∀ v : Fin (n + 1) → ℂ,
      c_η * ∑ j : Fin (n + 1), ‖v j‖ ^ 2 ≤ (TauCeti.leviForm η_exh z v v).re)
    (hη_exh : ∀ r : ℝ, IsCompact {z ∈ D | η_exh z ≤ r})
    {κ : ℝ} (hκ : 0 < κ) :
    let I_f := ∫ z' in {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω},
      ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')) ∂volume
    ∃ (U : Set (Fin (n + 1) → ℂ)) (F : (Fin (n + 1) → ℂ) → ℂ),
      IsOpen U ∧ K ⊆ U ∧ U ⊆ D ∧
      DifferentiableOn ℂ F U ∧
      (∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ U → F (Fin.cons 0 z') = f z') ∧
      ∫ z in K, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ (√(Real.pi * I_f) + κ) ^ 2 := by
  intro I_f
  let Ω' : Set (Fin n → ℂ) := {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω}
  have hI_f_nn : 0 ≤ I_f := setIntegral_nonneg
    (hΩ.preimage (continuous_pi fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact continuous_const
      · exact continuous_apply j)).measurableSet
    fun _ _ ↦ by positivity
  by_cases hD_empty : D = ∅
  · subst hD_empty
    have hK_empty : K = ∅ := subset_empty_iff.mp hKD
    refine ⟨∅, 0, isOpen_empty, hK_empty ▸ Subset.rfl, Subset.rfl, differentiableOn_const 0,
      fun _ h ↦ False.elim h, ?_⟩
    rw [hK_empty, setIntegral_empty]
    positivity
  have hD_ne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hD_empty
  have hclD_ne : (closure D).Nonempty := hD_ne.mono subset_closure
  -- Step 1: Open sublevel `U = {z ∈ D | η_exh z < M₀}` containing `K`.
  obtain ⟨MK, hMK⟩ := hK.exists_bound_of_continuousOn (hη_sm.continuousOn.mono hKD)
  let M₀ : ℝ := max 0 MK + 1
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let U : Set (Fin (n + 1) → ℂ) := {z ∈ D | η_exh z < M₀}
  have hU_open : IsOpen U := hη_sm.continuousOn.isOpen_inter_preimage hD isOpen_Iio
  have hKU : K ⊆ U := fun z hz ↦ ⟨hKD hz, by
    have hb := hMK z hz
    rw [Real.norm_of_nonneg (hη_nn z (hKD hz))] at hb
    dsimp only [M₀]; linarith [le_max_right (0 : ℝ) MK]⟩
  have hUD : U ⊆ D := fun _ hz ↦ hz.1
  -- Step 2: Compact thickening `L_D ⊆ Ω` and slice projection `L' ⊆ Ω'`.
  obtain ⟨r_D, hr_D, hr_D_Ω⟩ := hclD_cpt.exists_cthickening_subset_open hΩ hclD_Ω
  let L_D : Set (Fin (n + 1) → ℂ) := cthickening (r_D / 2) (closure D)
  have hL_D_cpt : IsCompact L_D :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hclD_cpt.isBounded.cthickening
  have hclD_L_D : closure D ⊆ L_D := self_subset_cthickening (closure D)
  have hL_D_Ω : L_D ⊆ Ω := (cthickening_mono (by linarith : r_D / 2 ≤ r_D) (closure D)).trans hr_D_Ω
  let L' : Set (Fin n → ℂ) := {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ L_D}
  have hL'_sub : L' ⊆ Ω' := fun _ hz' ↦ hL_D_Ω hz'
  have hL'_cpt : IsCompact L' := by
    have himg : L' = Fin.tail '' (L_D ∩ {z : Fin (n + 1) → ℂ | z 0 = 0}) := by
      ext z'
      simp only [L', Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun h ↦ ⟨Fin.cons (0 : ℂ) z', ⟨h, rfl⟩, Fin.tail_cons (α := fun _ ↦ ℂ) 0 z'⟩, ?_⟩
      rintro ⟨z, ⟨hzL, hz0⟩, rfl⟩
      have heq : Fin.cons (0 : ℂ) (Fin.tail z) = z := by
        ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact hz0.symm
      rwa [heq]
    rw [himg]
    have htail_cont : Continuous (Fin.tail : (Fin (n + 1) → ℂ) → (Fin n → ℂ)) :=
      continuous_pi fun j ↦ continuous_apply j.succ
    exact (hL_D_cpt.inter_right
      (isClosed_eq (continuous_apply 0) continuous_const)).image htail_cont
  let V_L' : ℝ := volume.real L'
  have hV_L'_nn : 0 ≤ V_L' := ENNReal.toReal_nonneg
  -- Step 3: Uniform slice bound `r_max < 1` on `closure D`.
  obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
    hclD_cpt.exists_isMaxOn hclD_ne (continuous_apply (0 : Fin (n + 1))).norm.continuousOn
  let r_max : ℝ := ‖z_max 0‖
  have hr_max_lt : r_max < 1 := hΩ_slice z_max (hclD_Ω hz_max_mem)
  have hr_max_nn : 0 ≤ r_max := norm_nonneg _
  have hgap_pos : 0 < 1 - r_max ^ 2 := by nlinarith
  have hnorm0_le {z : Fin (n + 1) → ℂ} (hz : z ∈ closure D) : ‖z 0‖ ≤ r_max := hz_max hz
  -- Step 4: Quantitative parameter selection `(σ, φ_sm, α, η, ε_dbar)`.
  let S : ℝ := √(Real.pi * I_f)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  let Δ : ℝ := κ * S + κ ^ 2 / 4
  have hΔ_pos : 0 < Δ := by positivity
  have hS_sq : (S + κ / 2) ^ 2 = Real.pi * I_f + Δ := by
    have hsq : S ^ 2 = Real.pi * I_f := Real.sq_sqrt (mul_nonneg Real.pi_pos.le hI_f_nn)
    dsimp only [Δ]; linarith [show (S + κ / 2) ^ 2 = S ^ 2 + κ * S + κ ^ 2 / 4 by ring]
  let σ : ℝ := Real.log (1 + Δ / (4 * (Real.pi * I_f + 1)))
  have hσ_pos : 0 < σ := Real.log_pos (by
    have : 0 < Δ / (4 * (Real.pi * I_f + 1)) := by positivity
    linarith)
  have hexpσ_eq : Real.exp σ = 1 + Δ / (4 * (Real.pi * I_f + 1)) :=
    Real.exp_log (by positivity)
  have hterm1 : (Real.exp σ - 1) * (Real.pi * I_f) ≤ Δ / 4 := by
    rw [hexpσ_eq]
    have hden : 0 < 4 * (Real.pi * I_f + 1) := by positivity
    have h1 : Real.pi * I_f ≤ Real.pi * I_f + 1 := by linarith
    calc (1 + Δ / (4 * (Real.pi * I_f + 1)) - 1) * (Real.pi * I_f)
        = Δ / (4 * (Real.pi * I_f + 1)) * (Real.pi * I_f) := by ring
      _ ≤ Δ / (4 * (Real.pi * I_f + 1)) * (Real.pi * I_f + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Δ / 4 := by field_simp [show Real.pi * I_f + 1 ≠ 0 by positivity]
  obtain ⟨W, φ_sm, hW_open, hL_D_W, hW_Ω, hφ_sm_cinf, hφ_le_sm, hφ_sm_up, hφ_sm_levi⟩ :=
    exists_smooth_psh_approx_on_compact hΩ hL_D_cpt hL_D_Ω hφ_cont hφ_psh hσ_pos
  have hD_W : D ⊆ W := (subset_closure.trans hclD_L_D).trans hL_D_W
  -- Bounds and uniform continuity of `q(z) = ‖F_ext z‖² e^{-φ_sm z}` on `L_D`.
  let q : (Fin (n + 1) → ℂ) → ℝ := fun z ↦ ‖F_ext z‖ ^ 2 * Real.exp (-φ_sm z)
  have hq_cont : ContinuousOn q L_D :=
    ((hF_ext_holo.continuousOn.mono hL_D_Ω).norm.pow 2).mul
      (Real.continuous_exp.comp hφ_sm_cinf.continuous.neg).continuousOn
  have hq_uc : UniformContinuousOn q L_D := hL_D_cpt.uniformContinuousOn_of_continuous hq_cont
  have hFφ_cont : ContinuousOn (fun z ↦ ‖F_ext z‖ ^ 2 * Real.exp (-φ z)) (closure D) :=
    ((hF_ext_holo.continuousOn.mono hclD_Ω).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn (hφ_cont.mono hclD_Ω).neg)
  obtain ⟨M_φ_raw, hM_φ_raw⟩ := hclD_cpt.exists_bound_of_continuousOn hFφ_cont
  let M_φ : ℝ := max 1 M_φ_raw
  have hM_φ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hFφ_le {z : Fin (n + 1) → ℂ} (hz : z ∈ closure D) :
      ‖F_ext z‖ ^ 2 * Real.exp (-φ z) ≤ M_φ := by
    have hb := hM_φ_raw z hz
    rw [Real.norm_of_nonneg (by positivity)] at hb
    exact hb.trans (le_max_right _ _)
  obtain ⟨C₀, hC₀_pos, hblocki_energy⟩ := exists_blockiCutoff_energy_bound
  let α : ℝ := Δ / (4 * Real.exp σ * Real.pi * (V_L' + 1))
  have hα_pos : 0 < α := by positivity
  have hterm2 : Real.exp σ * Real.pi * (α * V_L') ≤ Δ / 4 := by
    dsimp only [α]
    have hV : V_L' ≤ V_L' + 1 := by linarith
    have hcoeff_nn : 0 ≤ Real.exp σ * Real.pi * (Δ / (4 * Real.exp σ * Real.pi * (V_L' + 1))) := by
      positivity
    calc Real.exp σ * Real.pi * (Δ / (4 * Real.exp σ * Real.pi * (V_L' + 1)) * V_L')
        = Real.exp σ * Real.pi * (Δ / (4 * Real.exp σ * Real.pi * (V_L' + 1))) * V_L' := by ring
      _ ≤ Real.exp σ * Real.pi * (Δ / (4 * Real.exp σ * Real.pi * (V_L' + 1))) * (V_L' + 1) :=
          mul_le_mul_of_nonneg_left hV hcoeff_nn
      _ = Δ / 4 := by
          field_simp [Real.pi_pos.ne', (Real.exp_pos σ).ne', (show V_L' + 1 ≠ 0 by positivity)]
  obtain ⟨η_uc, hη_uc_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.1 hq_uc α hα_pos
  let η1 : ℝ := min (1 / 4) (min (r_D / 2) (η_uc / 2))
  let η2 : ℝ := min (√(√((1 - r_max ^ 2) / 2)))
    (min (√((κ / 2) ^ 2 / (M_φ * Real.pi * (V_L' + 1))))
      (Δ / (4 * Real.exp σ * Real.pi * (I_f + α * V_L' + 1) * C₀)))
  let η : ℝ := min η1 η2
  have hη1_pos : 0 < η1 := lt_min (by norm_num) (lt_min (half_pos hr_D) (half_pos hη_uc_pos))
  have hη2_pos : 0 < η2 := lt_min (Real.sqrt_pos.2 (Real.sqrt_pos.2 (half_pos hgap_pos)))
    (lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity))
  have hη_pos : 0 < η := lt_min hη1_pos hη2_pos
  have hη_half : η < 1 / 2 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hη_rD : η ≤ r_D / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_lt_uc : η < η_uc :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      (half_lt_self hη_uc_pos)))
  let ε : ℝ := η ^ 2
  have hε_pos : 0 < ε := sq_pos_of_pos hη_pos
  have hε_sq_lt_gap : ε ^ 2 < 1 - r_max ^ 2 := by
    have hle : η ≤ √(√((1 - r_max ^ 2) / 2)) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq1 : η ^ 2 ≤ √((1 - r_max ^ 2) / 2) :=
      (pow_le_pow_left₀ hη_pos.le hle 2).trans_eq (Real.sq_sqrt (Real.sqrt_nonneg _))
    have hsq2 : ε ^ 2 ≤ (1 - r_max ^ 2) / 2 :=
      (pow_le_pow_left₀ hε_pos.le hsq1 2).trans_eq (Real.sq_sqrt (by linarith))
    linarith
  have hs_lt_one {z : Fin (n + 1) → ℂ} (hz : z ∈ closure D) : ‖z 0‖ ^ 2 + ε ^ 2 < 1 := by
    have hsq : ‖z 0‖ ^ 2 ≤ r_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm0_le hz) 2
    linarith
  have hχF_bound : M_φ * (Real.pi * η ^ 2 * V_L') ≤ (κ / 2) ^ 2 := by
    have hle : η ≤ √((κ / 2) ^ 2 / (M_φ * Real.pi * (V_L' + 1))) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsq : η ^ 2 ≤ (κ / 2) ^ 2 / (M_φ * Real.pi * (V_L' + 1)) :=
      (pow_le_pow_left₀ hη_pos.le hle 2).trans_eq (Real.sq_sqrt (by positivity))
    calc M_φ * (Real.pi * η ^ 2 * V_L')
        ≤ M_φ * (Real.pi * ((κ / 2) ^ 2 / (M_φ * Real.pi * (V_L' + 1))) * (V_L' + 1)) := by
          gcongr; linarith
      _ = (κ / 2) ^ 2 := by
          field_simp [hM_φ_pos.ne', Real.pi_pos.ne', (show V_L' + 1 ≠ 0 by positivity)]
  have hterm3 : Real.exp σ * (Real.pi * (I_f + α * V_L')) * (C₀ * η) ≤ Δ / 4 := by
    have hle : η ≤ Δ / (4 * Real.exp σ * Real.pi * (I_f + α * V_L' + 1) * C₀) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : I_f + α * V_L' ≤ I_f + α * V_L' + 1 := by linarith
    have h2 : Real.exp σ * (Real.pi * (I_f + α * V_L')) ≤
        Real.exp σ * (Real.pi * (I_f + α * V_L' + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) (Real.exp_pos σ).le
    have h3 : C₀ * η ≤ C₀ * (Δ / (4 * Real.exp σ * Real.pi * (I_f + α * V_L' + 1) * C₀)) :=
      mul_le_mul_of_nonneg_left hle hC₀_pos.le
    calc Real.exp σ * (Real.pi * (I_f + α * V_L')) * (C₀ * η)
        ≤ Real.exp σ * (Real.pi * (I_f + α * V_L' + 1)) *
            (C₀ * (Δ / (4 * Real.exp σ * Real.pi * (I_f + α * V_L' + 1) * C₀))) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = Δ / 4 := by
          field_simp [(Real.exp_pos σ).ne', Real.pi_pos.ne', hC₀_pos.ne',
            (show I_f + α * V_L' + 1 ≠ 0 by positivity)]
  let B₀ : ℝ := Real.pi * (1 + C₀ * η) * (I_f + α * V_L')
  have hB₀_nn : 0 ≤ B₀ := by positivity
  let ε_dbar : ℝ := Δ / (4 * (Real.exp σ * B₀ + 1))
  have hε_dbar_pos : 0 < ε_dbar := by positivity
  let B : ℝ := (1 + ε_dbar) * B₀
  have hB_nn : 0 ≤ B := by positivity
  have hterm4 : ε_dbar * (Real.exp σ * B₀) ≤ Δ / 4 := by
    dsimp only [ε_dbar]
    calc Δ / (4 * (Real.exp σ * B₀ + 1)) * (Real.exp σ * B₀)
        ≤ Δ / (4 * (Real.exp σ * B₀ + 1)) * (Real.exp σ * B₀ + 1) := by
          gcongr; linarith
      _ = Δ / 4 := by field_simp [show Real.exp σ * B₀ + 1 ≠ 0 by positivity]
  have hexpσB_le : Real.exp σ * B ≤ (S + κ / 2) ^ 2 := by
    rw [hS_sq]
    have hsplit : Real.exp σ * B - Real.pi * I_f =
        (Real.exp σ - 1) * (Real.pi * I_f) + Real.exp σ * Real.pi * (α * V_L') +
          Real.exp σ * (Real.pi * (I_f + α * V_L')) * (C₀ * η) + ε_dbar * (Real.exp σ * B₀) := by
      dsimp only [B, B₀]; ring
    linarith
  -- Steps 5–8: Solve the twisted `∂̄` sequence and pass to the weak limit `F` on `U`.
  let χF : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ (blockiCutoff η ε (z 0) : ℂ) * F_ext z
  obtain ⟨hχF_c1, hχF_weak, u_seq, hu⟩ :=
    exists_twisted_dbar_seq hΩ hf_int hF_ext_holo hF_ext_slice hD hclD_Ω hclD_cpt hη_sm hη_nn
      hc_η hη_levi hη_exh hM₀_nn hr_D rfl hclD_L_D hL_D_Ω rfl hL'_sub hL'_cpt hL_D_W hφ_sm_cinf
      hφ_le_sm hφ_sm_levi hC₀_pos hblocki_energy hα_pos hη_uc_pos hη_uc hη_pos hη_half hη_rD
      hη_lt_uc (fun hz ↦ hs_lt_one hz) hε_dbar_pos
  obtain ⟨F, hF_holo, hF_slice, hh_K_sm⟩ :=
    exists_holomorphic_limit_of_twisted_seq hF_ext_slice hU_open hUD hK hKU hclD_Ω hclD_cpt
      hφ_sm_cinf hε_pos hB_nn hχF_c1 hχF_weak (fun k ↦ (hu k).1) (fun k ↦ (hu k).2.1)
      (fun k ↦ (hu k).2.2.1) (fun k ↦ (hu k).2.2.2)
  let h : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ χF z - F z
  have hh_cont : ContinuousOn h U := (hχF_c1.continuousOn.mono hUD).sub hF_holo.continuousOn
  -- Step 9: Sharp weighted `L²` norm bound on `K` via Minkowski `F = χF - h`.
  have hh_K_int : IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) K volume :=
    (((hh_cont.mono hKU).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn
        (hφ_cont.mono (hKD.trans (subset_closure.trans hclD_Ω))).neg)).integrableOn_compact hK
  have hh_K_le : ∫ z in K, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ (S + κ / 2) ^ 2 := by
    have hh_sm_int : IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ_sm z)) K volume :=
      (((hh_cont.mono hKU).norm.pow 2).mul
        (Real.continuous_exp.comp hφ_sm_cinf.continuous.neg).continuousOn).integrableOn_compact hK
    have hmono := setIntegral_mono_on hh_K_int (hh_sm_int.const_mul (Real.exp σ))
      hK.isClosed.measurableSet fun z hz ↦ by
        have hup : φ_sm z ≤ φ z + σ := hφ_sm_up z (hclD_L_D (subset_closure (hKD hz)))
        have hexp : Real.exp (-φ z) ≤ Real.exp σ * Real.exp (-φ_sm z) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖h z‖)
        linarith
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hh_K_sm (Real.exp_nonneg σ)).trans hexpσB_le)
  have hχF_K_int : IntegrableOn (fun z ↦ ‖χF z‖ ^ 2 * Real.exp (-φ z)) K volume :=
    ((((hχF_c1.continuousOn.mono hKD).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn
        (hφ_cont.mono (hKD.trans (subset_closure.trans hclD_Ω))).neg)).integrableOn_compact hK)
  have hχF_K_le : ∫ z in K, ‖χF z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ (κ / 2) ^ 2 :=
    (integral_cutoff_mul_ext_le hK hKD hr_D hη_pos hη_rD hM_φ_pos rfl rfl hL'_cpt
      (fun hz ↦ hFφ_le hz) hχF_K_int).trans hχF_bound
  have hF_K_le : ∫ z in K, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ (S + κ) ^ 2 := by
    have hrew : ∫ z in K, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume =
        ∫ z in K, ‖χF z - h z‖ ^ 2 * Real.exp (-φ z) ∂volume :=
      setIntegral_congr_fun hK.isClosed.measurableSet fun z _ ↦ by
        simp [h]
    rw [hrew]
    have htri := l2_sub_norm_le hK.isClosed.measurableSet (fun _ _ ↦ Real.exp_nonneg _)
      (half_pos hκ).le (by positivity : 0 ≤ S + κ / 2) hχF_K_int hh_K_int hχF_K_le hh_K_le
    have hsum : κ / 2 + (S + κ / 2) = S + κ := by ring
    rwa [hsum] at htri
  exact ⟨U, F, hU_open, hKU, hUD, hF_holo, hF_slice, hF_K_le⟩

/-- **Sharp-constant $\pi$ Ohsawa–Takegoshi–Błocki $L^2$ extension on `Fin (n + 1) → ℂ`**:
for every pseudoconvex open set `Ω ⊆ Fin (n + 1) → ℂ` with `‖z 0‖ < 1` on `Ω`, continuous
plurisubharmonic `φ` on `Ω`, and holomorphic `f` on `Ω' = {z' | Fin.cons 0 z' ∈ Ω}` with
`∫_{Ω'} ‖f z'‖² e^{-φ(0, z')} < ∞`, there exists a holomorphic extension `F` on `Ω` with
`∫_Ω ‖F z‖² e^{-φ z} ∂volume ≤ Real.pi * ∫_{Ω'} ‖f z'‖² e^{-φ(0, z')} ∂volume`. -/
theorem exists_l2_extension_fin_unit {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℂ)} (hΩ : Complex.IsPseudoconvex Ω)
    (hΩ_slice : ∀ z ∈ Ω, ‖z 0‖ < 1)
    {φ : (Fin (n + 1) → ℂ) → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (hφ_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω)
    {f : (Fin n → ℂ) → ℂ}
    (hf_holo : DifferentiableOn ℂ f {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω})
    (hf_int : IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')))
      {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω} volume) :
    ∃ F : (Fin (n + 1) → ℂ) → ℂ,
      DifferentiableOn ℂ F Ω ∧
      (∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ Ω → F (Fin.cons 0 z') = f z') ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω volume ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
        Real.pi * ∫ z' in {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω},
          ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')) ∂volume := by
  obtain ⟨F_ext, hF_ext_holo, hF_ext_slice⟩ :=
    exists_differentiableOn_slice_extension_of_isPseudoconvex hΩ hf_holo
  obtain ⟨hΩ_open, ψ_exh, hψ_cont, hψ_psh, hψ_exh⟩ := hΩ
  let I_f : ℝ := ∫ z' in {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω},
    ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')) ∂volume
  have hI_f_nn : 0 ≤ I_f := setIntegral_nonneg
    (hΩ_open.preimage (continuous_pi fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact continuous_const
      · exact continuous_apply j)).measurableSet
    fun _ _ ↦ by positivity
  let V_seq (m : ℕ) : Set (Fin (n + 1) → ℂ) := {z ∈ Ω | ψ_exh z < (m : ℝ) + 1}
  let K_seq (m : ℕ) : Set (Fin (n + 1) → ℂ) := {z ∈ Ω | ψ_exh z ≤ (m : ℝ) + 1}
  have hV_open (m : ℕ) : IsOpen (V_seq m) := hψ_cont.isOpen_inter_preimage hΩ_open isOpen_Iio
  have hV_mono : Monotone V_seq := fun m₁ m₂ hle z ⟨hzΩ, hzlt⟩ ↦
    ⟨hzΩ, hzlt.trans_le (by exact_mod_cast Nat.add_le_add_right hle 1)⟩
  have hV_union : (⋃ m, V_seq m) = Ω := by
    refine Subset.antisymm (iUnion_subset fun _ _ hz ↦ hz.1) fun z hz ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (ψ_exh z)
    exact mem_iUnion.2 ⟨m, hz, by linarith⟩
  have hstep (m : ℕ) :
      ∃ F_m : (Fin (n + 1) → ℂ) → ℂ,
        DifferentiableOn ℂ F_m (V_seq m) ∧
        (∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ V_seq m → F_m (Fin.cons 0 z') = f z') ∧
        IntegrableOn (fun z ↦ ‖F_m z‖ ^ 2 * Real.exp (-φ z)) (K_seq m) volume ∧
        ∫ z in K_seq m, ‖F_m z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
          (√(Real.pi * I_f) + ((m : ℝ) + 1)⁻¹) ^ 2 := by
    obtain ⟨D, η_exh, c_η, hD_open, hKm_D, hclD_Ω, hclD_cpt, hη_sm, hη_nn, hc_η, hη_levi, hη_exh⟩ :=
      Complex.exists_smooth_strictlyPsh_exhausting_subdomain hΩ_open hψ_cont hψ_psh hψ_exh m
    obtain ⟨U, F_m, _, hKm_U, hUD, hF_m_holo, hF_m_slice, hF_m_le⟩ :=
      exists_subdomain_sharp_extension hΩ_open hΩ_slice hφ_cont hφ_psh hf_int hF_ext_holo
        hF_ext_slice hD_open (hψ_exh ((m : ℝ) + 1)) hKm_D hclD_Ω hclD_cpt hη_sm hη_nn hc_η
        hη_levi hη_exh (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)
    have hVm_Km : V_seq m ⊆ K_seq m := fun _ hz ↦ ⟨hz.1, hz.2.le⟩
    have hF_m_int : IntegrableOn (fun z ↦ ‖F_m z‖ ^ 2 * Real.exp (-φ z)) (K_seq m) volume :=
      (((hF_m_holo.continuousOn.mono hKm_U).norm.pow 2).mul
        (Real.continuous_exp.comp_continuousOn
          (hφ_cont.mono fun _ (hz : _ ∈ K_seq m) ↦ hz.1).neg)).integrableOn_compact
        (hψ_exh ((m : ℝ) + 1))
    exact ⟨F_m, hF_m_holo.mono (hVm_Km.trans hKm_U),
      fun z' hz' ↦ hF_m_slice z' (hKm_U (hVm_Km hz')), hF_m_int, hF_m_le⟩
  choose F_seq hF_holo hF_slice hF_int hF_le using hstep
  let B_seq (m : ℕ) : ℝ := (√(Real.pi * I_f) + ((m : ℝ) + 1)⁻¹) ^ 2
  have hB_lim : Tendsto B_seq atTop (𝓝 (Real.pi * I_f)) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsq : Tendsto (fun m : ℕ ↦ (√(Real.pi * I_f) + ((m : ℝ) + 1)⁻¹) ^ 2) atTop
        (𝓝 ((√(Real.pi * I_f) + 0) ^ 2)) := (tendsto_const_nhds.add hinv).pow 2
    simpa [B_seq, Real.sq_sqrt (mul_nonneg Real.pi_pos.le hI_f_nn)] using hsq
  have hF_bdd : ∀ C : Set (Fin (n + 1) → ℂ), IsCompact C → C ⊆ Ω →
      ∀ᶠ m in atTop, C ⊆ V_seq m ∧
        ∫ z in C, ‖F_seq m z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ B_seq m := by
    intro C hC hCΩ
    obtain ⟨M_C, hM_C⟩ := hC.exists_bound_of_continuousOn (hψ_cont.mono hCΩ)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt M_C
    refine (Filter.eventually_ge_atTop m₀).mono fun m hm ↦ ?_
    have hCV : C ⊆ V_seq m := fun z hz ↦ ⟨hCΩ hz, by
      have hb := (le_abs_self (ψ_exh z)).trans (Real.norm_eq_abs _ ▸ hM_C z hz)
      have hm_cast : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
      linarith⟩
    have hCK : C ⊆ K_seq m := hCV.trans fun _ hz ↦ ⟨hz.1, hz.2.le⟩
    exact ⟨hCV, (setIntegral_mono_set (hF_int m) (.of_forall fun _ ↦ by positivity)
      (.of_forall hCK)).trans (hF_le m)⟩
  exact exists_holomorphic_limit_of_weak_l2_bdd hΩ_open hV_open hV_mono hV_union hφ_cont hF_holo
    hF_slice (mul_nonneg Real.pi_pos.le hI_f_nn) hB_lim hF_bdd

end SubdomainExtension

end PaperLib.SeveralComplexVariables
