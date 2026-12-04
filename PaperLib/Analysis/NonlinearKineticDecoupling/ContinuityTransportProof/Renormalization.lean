module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.MollifiedTransport

import PaperLib.Analysis.NonlinearKineticDecoupling.TransportRenormalization
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# DiPerna–Lions Distributional Renormalization for the Continuity Equation

Proves `satisfies_renorm_continuity_of_weak`: every bounded-in-time $L^{p'}$ weak solution of
$\partial_t u + \mathrm{div}_x(b u) = 0$ with $b \in L^1((0, T); W^{1, p}_{\mathrm{loc}})$ and
$\mathrm{div}_x b \in L^1((0, T); L^\infty)$ satisfies the distributional renormalized continuity
equation for every admissible distributional renormalizer $\beta$.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.satisfies_renorm_continuity_of_weak`:
  DiPerna–Lions distributional renormalization for bounded-in-time $L^{p'}$ weak solutions of the
  continuity equation across all conjugate pairs $1 \le p, p' \le \infty$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Distributions Gradient InnerProductSpace
open scoped Pointwise Topology

namespace MeasureTheory.ContinuityTransportProof

section RenormalizationTheorem

private lemma ae_bound_uε_top {d : ℕ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ε : ℝ) (hε : 0 < ε),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ x : EuclideanSpace ℝ (Fin d),
        |mollifySpace volume ε hε (u t) x| ≤ M := by
  obtain ⟨M, hM0, hMt⟩ := hu_bdd
  refine ⟨M, hM0, fun ε hε ↦ hMt.mono fun t ht x ↦ ?_⟩
  have hule : ∀ᵐ y ∂volume, ‖u t y‖ ≤ M := by
    have h1 : ∀ᵐ y ∂volume, ‖u t y‖ₑ ≤ ENNReal.ofReal M :=
      (eNorm_ae_le_eLpNormEssSup (u t) volume).mono fun _ hx ↦
        hx.trans (eLpNorm_exponent_top
          (hu_meas.comp measurable_prodMk_left).aestronglyMeasurable ▸ ht)
    exact h1.mono fun y hy ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM0] at hy
      exact hy
  simpa [Real.norm_eq_abs] using norm_mollifySpace_le ε hε hM0 hule x

private lemma ae_bound_deriv_beta_uε {d : ℕ} {T : ℝ} {p' : ℝ≥0∞}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (ε : ℝ) (hε : 0 < ε),
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖deriv β (mollifySpace volume ε hε (u q.1) q.2)‖ ≤ C' := by
  by_cases htop : p' = ⊤
  · subst htop
    obtain ⟨M, _, hMε⟩ := ae_bound_uε_top hu_meas hu_bdd
    obtain ⟨B', hB'⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      (hβ_c1.continuous_deriv le_rfl).continuousOn
    refine ⟨max B' 0, le_max_right _ _, fun ε hε ↦ ?_⟩
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hqp : ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T)).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Set.univ),
        ∀ x, |mollifySpace volume ε hε (u q.1) x| ≤ M :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioo 0 T))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Set.univ)).ae (hMε ε hε)
    exact hqp.mono fun q hq ↦ (hB' _ (abs_le.mp (hq q.2))).trans (le_max_left _ _)
  · obtain ⟨C, hC0, hC⟩ := hβ_bd htop
    exact ⟨C, hC0, fun ε hε ↦ ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hC _⟩

private def renormContIntegrand {d : ℕ}
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (β : ℝ → ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  β (w q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
    fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (w q.1 q.2) • b q.1 q.2) -
    (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
      (w q.1 q.2 * deriv β (w q.1 q.2) - β (w q.1 q.2)) * φ q

private lemma mollified_renorm_continuity_identity {d : ℕ} {T : ℝ} (hT : 0 < T) {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let uε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ mollifySpace volume ε hε (u t) x
    let Rε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x ↦ contFriedrichsCommutator ε hε (b t) (Db t) (u t) x
    let K := Prod.snd '' tsupport φ
    ∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ uε q =
      -∫ q in Set.Ioo 0 T ×ˢ K, deriv β (uε q.1 q.2) * Rε q.1 q.2 * φ q := by
  intro uε Rε K
  have hK : IsCompact K := hφ.hasCompactSupport.image continuous_snd
  set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
  set gε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ -⟪b t x, ∇ (uε t) x⟫_ℝ - divb t x * uε t x + Rε t x
  set α₀ : ℝ → ℝ := fun t ↦ (mollifierBump (T / 4) (by linarith)).normed volume (t - T / 2)
  set Gε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ ∫ s in (0 : ℝ)..t, gε s x
  set cε : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∫ r in Set.Ioo 0 T, α₀ r * (uε r x - Gε r x)
  set vε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ cε x + Gε t x
  have huε_ae_vε := uε_ae_eq_primitive hT hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_meas hu_bdd hu_weak hε hε1
  have huε_ae_vε_K : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uε q.1 q.2) =ᵐ[
      volume.restrict (Set.Ioo 0 T ×ˢ K)] fun q ↦ vε q.1 q.2 :=
    ae_mono (Measure.restrict_mono (prod_mono le_rfl (subset_univ K)) le_rfl) huε_ae_vε
  have hgε_K := integrableOn_gε_compact hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_meas hu_bdd hε hε1 hK
  have huε_meas : Measurable (Function.uncurry uε) :=
    measurable_mollifySpace_spacetime hu_meas ε hε
  obtain ⟨M₀, hM₀0, hM₀t⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  have hm_uε : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (uε t) p' volume ≤ ENNReal.ofReal M₀ :=
    hM₀t.mono fun t ⟨hu_mem, hu_le⟩ ↦
      (mollifySpace_eLpNorm_le ε hε p' hpp'.symm.one_le hu_mem.aestronglyMeasurable).trans hu_le
  have huε_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (uε t) p' volume ≤ ENNReal.ofReal M := ⟨M₀, hM₀0, hm_uε⟩
  obtain ⟨Cφ, Cdt, Cdx, _, _, _, hCφ, hCdt, hCdx⟩ := exists_bounds_smoothCompactTest hφ
  obtain ⟨Cβ', hCβ'0, hCβ'_ae⟩ := ae_bound_deriv_beta_uε hu_meas hu_bdd hβ_c1 hβ_bd
  have hCβ'_K : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ K), ‖deriv β (uε q.1 q.2)‖ ≤ Cβ' :=
    ae_mono (Measure.restrict_mono (prod_mono le_rfl (subset_univ K)) le_rfl) (hCβ'_ae ε hε)
  have hβuε_dt_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_mul_of_continuous_bound
      (integrableOn_comp_renorm hpp' huε_meas huε_bdd hβ_c1 hβ_bd hK)
      (continuous_deriv_fst_smoothCompactTest hφ) hCdt
  have hβ'gε_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) (Set.Ioo 0 T ×ˢ K) volume := by
    have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      (((hβ_c1.continuous_deriv le_rfl).measurable.comp huε_meas).aestronglyMeasurable.mul
        hgε_K.aestronglyMeasurable).mul hφ.contDiff.continuous.aestronglyMeasurable
    refine (hgε_K.norm.const_mul (Cβ' * Cφ)).mono' hm ?_
    filter_upwards [hCβ'_K] with q hq
    rw [norm_mul, norm_mul]
    calc ‖deriv β (uε q.1 q.2)‖ * ‖gε q.1 q.2‖ * ‖φ q‖
        ≤ Cβ' * ‖gε q.1 q.2‖ * Cφ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (hCφ q)
            (norm_nonneg _) (mul_nonneg hCβ'0 (norm_nonneg _))
      _ = Cβ' * Cφ * ‖gε q.1 q.2‖ := by ring
  have htime : ∫ q in Set.Ioo 0 T ×ˢ K,
      (β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
        deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) = 0 := by
    have h_vε_eq : ∫ q in Set.Ioo 0 T ×ˢ K,
          (β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
            deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) =
        ∫ q in Set.Ioo 0 T ×ˢ K,
          (β (vε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
            deriv β (vε q.1 q.2) * gε q.1 q.2 * φ q) :=
      integral_congr_ae (huε_ae_vε_K.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
    rw [h_vε_eq]
    have hv1 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β (vε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) (Set.Ioo 0 T ×ˢ K) volume :=
      hβuε_dt_K.congr (huε_ae_vε_K.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
    have hv2 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv β (vε q.1 q.2) * gε q.1 q.2 * φ q) (Set.Ioo 0 T ×ˢ K) volume :=
      hβ'gε_K.congr (huε_ae_vε_K.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
    rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hv1 hv2 hgε_K
    rw [volume_prod_restrict_Ioo_compact, integral_add hv1 hv2, integral_prod_symm _ hv1,
      integral_prod_symm _ hv2, ← integral_add hv1.integral_prod_right hv2.integral_prod_right]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgε_K.prod_left_ae] with x hgx
    have hφ0 : φ (0, x) = 0 :=
      eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl 0 (hφ.tsupport_subset h).1.1
    have hφT : φ (T, x) = 0 :=
      eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl T (hφ.tsupport_subset h).1.2
    have h1d := integral_comp_primitive_mul_deriv_eq hT (c := cε x) (g := fun s ↦ gε s x) hgx
      hβ_c1 (hφ.contDiff.comp (contDiff_id.prodMk (contDiff_const (c := x)))) hφT
    simpa only [hφ0, mul_zero, add_zero, Function.comp_def, id_eq, Pi.zero_apply] using h1d
  obtain ⟨_, _, hgood⟩ := ae_good_slice hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_bdd
  have hR_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv β (uε q.1 q.2) * Rε q.1 q.2 * φ q) (Set.Ioo 0 T ×ˢ K) volume := by
    have hR0 := integrableOn_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas
      (hgood.mono fun _ ht ↦ ht.2.2.2.2.2.1) hDb_lp hu_meas hu_bdd hK hε hε1
    have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv β (uε q.1 q.2) * Rε q.1 q.2 * φ q) (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      (((hβ_c1.continuous_deriv le_rfl).measurable.comp huε_meas).aestronglyMeasurable.mul
        hR0.aestronglyMeasurable).mul hφ.contDiff.continuous.aestronglyMeasurable
    refine (hR0.norm.const_mul (Cβ' * Cφ)).mono' hm ?_
    filter_upwards [hCβ'_K] with q hq
    rw [norm_mul, norm_mul]
    calc ‖deriv β (uε q.1 q.2)‖ * ‖Rε q.1 q.2‖ * ‖φ q‖
        ≤ Cβ' * ‖Rε q.1 q.2‖ * Cφ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (hCφ q)
            (norm_nonneg _) (mul_nonneg hCβ'0 (norm_nonneg _))
      _ = Cβ' * Cφ * ‖Rε q.1 q.2‖ := by ring
  have hβb_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2))
      (Set.Ioo 0 T ×ˢ K) volume := by
    have hβb := integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp huε_meas huε_bdd hβ_c1 hβ_bd hK
    have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2))
        (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      ((continuous_fst : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
        (continuous_snd : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
        ).comp_aestronglyMeasurable
        ((continuous_fderiv_snd_smoothCompactTest hφ).aestronglyMeasurable.prodMk
          hβb.aestronglyMeasurable)
    refine (hβb.norm.const_mul Cdx).mono' hm (ae_of_all _ fun q ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hCdx q) (norm_nonneg _))
  have hdiv_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q)
      (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_mul_of_continuous_bound
      (integrableOn_div_mul_defect hpp' hDb_meas hdiv_lp huε_meas huε_bdd hβ_c1 hβ_bd hK)
      hφ.contDiff.continuous hCφ
  have hrem_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv β (uε q.1 q.2) * (-⟪b q.1 q.2, ∇ (uε q.1) q.2⟫_ℝ - divb q.1 q.2 * uε q.1 q.2) * φ q)
      (Set.Ioo 0 T ×ˢ K) volume :=
    (hβ'gε_K.sub hR_K).congr_fun (fun q _ ↦ by dsimp only [Pi.sub_apply, gε]; ring)
      (measurableSet_Ioo.prod hK.measurableSet)
  have hspatial_ibp :
      ∫ q in Set.Ioo 0 T ×ˢ K,
          deriv β (uε q.1 q.2) * (-⟪b q.1 q.2, ∇ (uε q.1) q.2⟫_ℝ - divb q.1 q.2 * uε q.1 q.2) *
            φ q =
        ∫ q in Set.Ioo 0 T ×ˢ K,
          (fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
            divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q) := by
    have hrem_p := hrem_K
    have hβb_p := hβb_K
    have hdiv_p := hdiv_K
    have hsub_p : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
          divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q)
        (Set.Ioo 0 T ×ˢ K) volume := hβb_K.sub hdiv_K
    rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hrem_p hβb_p hdiv_p hsub_p
    rw [volume_prod_restrict_Ioo_compact, integral_prod _ hrem_p, integral_prod _ hsub_p]
    refine integral_congr_ae ?_
    filter_upwards [hgood, hrem_p.prod_right_ae, hβb_p.prod_right_ae, hdiv_p.prod_right_ae]
      with t ⟨_, _, hu_tloc, _, _, htw, _, _, hdiv_t_lt⟩ h_ibp1 h_ibp2 h_ibp3
    set ft : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ β (uε t x) * φ (t, x)
    have huε_cd : ContDiff ℝ (⊤ : ℕ∞) (uε t) := mollifySpace_contDiff ε hε hu_tloc
    have hφt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ φ (t, x)) :=
      hφ.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hft_cd : ContDiff ℝ 1 ft :=
      (hβ_c1.comp (huε_cd.of_le (by simp))).mul (hφt_cd.of_le (by simp))
    have hft_cs : HasCompactSupport ft :=
      HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
        by_contra hxK
        have h0 : φ (t, x) = 0 := eq_zero_of_notMem_tsupport fun h ↦ hxK ⟨(t, x), h, rfl⟩
        exact hx (by simp [ft, h0])
    have hft_grad : ∀ x, ∇ ft x =
        (deriv β (uε t x) * φ (t, x)) • ∇ (uε t) x +
          β (uε t x) • ∇ (fun y ↦ φ (t, y)) x := fun x ↦ by
      have h1 := (huε_cd.differentiable (by simp) x).hasFDerivAt
      have h2 := (hφt_cd.differentiable (by simp) x).hasFDerivAt
      have h3 : HasFDerivAt ft
          (β (uε t x) • fderiv ℝ (fun y ↦ φ (t, y)) x +
            φ (t, x) • (deriv β (uε t x) • fderiv ℝ (uε t) x)) x :=
        ((hβ_c1.differentiable one_ne_zero (uε t x)).hasDerivAt.comp_hasFDerivAt x h1).mul h2
      rw [gradient, h3.fderiv, map_add, map_smul, map_smul, map_smul, add_comm]
      simp only [gradient, smul_smul, mul_comm (deriv β _)]
    have hibp := htw.integral_inner_gradient_eq_neg_trace_of_contDiff_one hft_cd hft_cs
    have hft_LHS : ∫ x, ⟪∇ ft x, b t x⟫_ℝ =
        ∫ x in K, (deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ +
          fderiv ℝ (fun y ↦ φ (t, y)) x (β (uε t x) • b t x)) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        obtain ⟨h0, _, h0'⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
          fun h ↦ hx ⟨(t, x), h, rfl⟩
        rw [hft_grad x]
        change ⟪(deriv β (uε t x) * φ (t, x)) • ∇ (uε t) x +
          β (uε t x) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
            (fderiv ℝ (fun y ↦ φ (t, y)) x), b t x⟫_ℝ = 0
        rw [h0, h0', mul_zero, zero_smul, zero_add, map_zero, smul_zero, inner_zero_left]]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
      rw [hft_grad x, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_comm (∇ (uε t) x)]
      congr 1
      rw [gradient, InnerProductSpace.toDual_symm_apply, map_smul, smul_eq_mul]
    have hft_RHS : -∫ x, ft x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db t x) =
        -∫ x in K, divb t x * β (uε t x) * φ (t, x) := by
      congr 1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        have h0 : φ (t, x) = 0 := eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t, x), h, rfl⟩
        simp [ft, h0]]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
      rw [trace_eq_renormalizedTransportSpatialDiv_sum]; dsimp only [ft, divb]; ring
    have hdiv_β_K : IntegrableOn (fun x ↦ divb t x * β (uε t x) * φ (t, x)) K volume := by
      obtain ⟨Cft, hCft⟩ := hft_cs.exists_bound_of_continuous hft_cd.continuous
      have hdiv_meas : Measurable (divb t) :=
        (measurable_spatialDiv hDb_meas).comp measurable_prodMk_left
      have hdiv_le : ∀ᵐ x ∂volume.restrict K,
          ‖divb t x‖ ≤ (eLpNorm (divb t) ⊤ volume).toReal := by
        refine ae_mono Measure.restrict_le_self ?_
        have h1 := (eNorm_ae_le_eLpNormEssSup (divb t) volume).mono fun x hx ↦
          hx.trans (eLpNorm_exponent_top hdiv_meas.aestronglyMeasurable).ge
        exact h1.mono fun x hx ↦ by
          rw [← ENNReal.ofReal_toReal hdiv_t_lt.ne, ← ofReal_norm,
            ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
          exact hx
      have h1K : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) K volume :=
        integrableOn_const hK.measure_lt_top.ne
      refine (h1K.const_mul ((eLpNorm (divb t) ⊤ volume).toReal * max Cft 0)).mono'
        ((hdiv_meas.aestronglyMeasurable.restrict.mul
          (hβ_c1.continuous.comp huε_cd.continuous).aestronglyMeasurable).mul
          (hφt_cd.continuous.aestronglyMeasurable)) ?_
      filter_upwards [hdiv_le] with x hx
      rw [mul_assoc, norm_mul, mul_one]
      exact mul_le_mul hx ((hCft x).trans (le_max_left _ _)) (norm_nonneg _)
        ENNReal.toReal_nonneg
    have hi_term1 : IntegrableOn (fun x ↦ deriv β (uε t x) * φ (t, x) *
        ⟪b t x, ∇ (uε t) x⟫_ℝ) K volume := by
      have hsum_int : IntegrableOn (fun x ↦
          -(deriv β (uε t x) * (-⟪b t x, ∇ (uε t) x⟫_ℝ - divb t x * uε t x) * φ (t, x)) -
          divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x) -
          divb t x * β (uε t x) * φ (t, x)) K volume :=
        (h_ibp1.neg.sub h_ibp3).sub hdiv_β_K
      refine hsum_int.congr_fun (fun x _ ↦ ?_) hK.measurableSet
      dsimp only [divb]; ring
    rw [hft_LHS, hft_RHS, integral_add hi_term1 h_ibp2] at hibp
    have h1_int : ∫ x in K, deriv β (uε t x) * (-⟪b t x, ∇ (uε t) x⟫_ℝ - divb t x * uε t x) *
          φ (t, x) =
        ((-∫ x in K, deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ) -
          ∫ x in K, divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x)) -
          ∫ x in K, divb t x * β (uε t x) * φ (t, x) := by
      have hi_neg : IntegrableOn
          (fun x ↦ -(deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ)) K volume := hi_term1.neg
      have hi_sub : IntegrableOn
          (fun x ↦ -(deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ) -
            divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x)) K volume :=
        hi_neg.sub h_ibp3
      calc ∫ x in K, deriv β (uε t x) * (-⟪b t x, ∇ (uε t) x⟫_ℝ - divb t x * uε t x) * φ (t, x)
          = ∫ x in K, (-(deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ) -
              divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x) -
              divb t x * β (uε t x) * φ (t, x)) :=
            setIntegral_congr_fun hK.measurableSet fun x _ ↦ by dsimp only [divb]; ring
        _ = ((-∫ x in K, deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ) -
              ∫ x in K, divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x)) -
              ∫ x in K, divb t x * β (uε t x) * φ (t, x) := by
            rw [integral_sub hi_sub hdiv_β_K, integral_sub hi_neg h_ibp3, integral_neg]
    have h2_int : ∫ x in K, (fderiv ℝ (fun y ↦ φ (t, y)) x (β (uε t x) • b t x) -
          divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x)) =
        (∫ x in K, fderiv ℝ (fun y ↦ φ (t, y)) x (β (uε t x) • b t x)) -
          ∫ x in K, divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x) :=
      integral_sub h_ibp2 h_ibp3
    linarith [hibp, h1_int, h2_int]
  have h1 : ∫ q in Set.Ioo 0 T ×ˢ K,
        (β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) =
      (∫ q in Set.Ioo 0 T ×ˢ K, β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) +
        (∫ q in Set.Ioo 0 T ×ˢ K,
          deriv β (uε q.1 q.2) * (-⟪b q.1 q.2, ∇ (uε q.1) q.2⟫_ℝ - divb q.1 q.2 * uε q.1 q.2) *
            φ q) +
        ∫ q in Set.Ioo 0 T ×ˢ K, deriv β (uε q.1 q.2) * Rε q.1 q.2 * φ q := by
    rw [integral_add hβuε_dt_K hβ'gε_K, add_assoc]
    congr 1
    rw [← integral_add hrem_K hR_K]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod hK.measurableSet) fun q _ ↦ ?_
    dsimp only [gε]; ring
  have h2 : ∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ uε q =
      (∫ q in Set.Ioo 0 T ×ˢ K, β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) +
        ∫ q in Set.Ioo 0 T ×ˢ K,
          (fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
            divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q) := by
    have hsub_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
          divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q)
        (Set.Ioo 0 T ×ˢ K) volume := hβb_K.sub hdiv_K
    rw [← integral_add hβuε_dt_K hsub_K]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod hK.measurableSet) fun q _ ↦ ?_
    dsimp only [renormContIntegrand, divb]; ring
  linarith [htime, hspatial_ibp, h1, h2]

private lemma tendstoInMeasure_mollifySpace_top {d : ℕ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoInMeasure ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K))
      (fun n : ℕ ↦ fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u q.1) q.2)
      atTop (Function.uncurry u) := by
  obtain ⟨M, hM0, hMt⟩ := hu_bdd
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  set F : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ∫⁻ x in K,
    ‖mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x - u t x‖ₑ
  have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (Set.Ioo 0 T)) := fun n ↦
    (((measurable_mollifySpace_spacetime hu_meas (mollifierScale n)
      (mollifierScale_pos n)).sub hu_meas).eNorm.lintegral_prod_right'
      (ν := volume.restrict K)).aemeasurable
  have hF_le : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      F n t ≤ ENNReal.ofReal (2 * M) * volume K := fun n ↦ by
    filter_upwards [hMt] with t ht
    have hule : ∀ᵐ y ∂volume, ‖u t y‖ ≤ M := by
      have h1 : ∀ᵐ y ∂volume, ‖u t y‖ₑ ≤ ENNReal.ofReal M :=
        (eNorm_ae_le_eLpNormEssSup (u t) volume).mono fun _ hx ↦
          hx.trans (eLpNorm_exponent_top
            (hu_meas.comp measurable_prodMk_left).aestronglyMeasurable ▸ ht)
      exact h1.mono fun y hy ↦ by
        rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM0] at hy
    calc ∫⁻ x in K, ‖mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x -
            u t x‖ₑ
        ≤ ∫⁻ _ in K, ENNReal.ofReal (2 * M) := by
          refine lintegral_mono_ae ((ae_restrict_of_ae hule).mono fun x hx ↦ ?_)
          have hm := norm_mollifySpace_le (mollifierScale n) (mollifierScale_pos n) hM0 hule x
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
      _ = ENNReal.ofReal (2 * M) * volume K := setLIntegral_const _ _
  have hG_fin : ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (2 * M) * volume K ≠ ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne)
      measure_Ioo_lt_top.ne
  have hF_lim : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
    filter_upwards [ae_slice_locallyIntegrable_of_memLp le_top ⟨M, hM0, hMt⟩] with t ht_loc
    exact tendsto_mollifySpace_setLIntegral_sub ht_loc hK
  have hlim : Tendsto (fun n ↦ ∫⁻ t in Set.Ioo 0 T, F n t) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence' _ hF_meas hF_le hG_fin hF_lim
  refine hlim.congr fun n ↦ ?_
  have hm : AEStronglyMeasurable
      ((fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u q.1) q.2) -
        Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) :=
    ((measurable_mollifySpace_spacetime hu_meas (mollifierScale n)
      (mollifierScale_pos n)).sub hu_meas).aestronglyMeasurable
  symm
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  exact lintegral_prod _ hm.eNorm

private lemma tendsto_lhs_renorm_top {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    (hpp' : p.HolderConjugate ⊤)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ) :
    let K := Prod.snd '' tsupport φ
    Tendsto (fun n : ℕ ↦
      ∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ
        (fun t x ↦ mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x) q)
      atTop
      (𝓝 (∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ u q)) := by
  intro K
  have hK : IsCompact K := hφ.hasCompactSupport.image continuous_snd
  obtain ⟨M, _, hMε⟩ := ae_bound_uε_top hu_meas hu_bdd
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hβ_c1.continuous.continuousOn
  obtain ⟨B', hB'⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    (hβ_c1.continuous_deriv le_rfl).continuousOn
  obtain ⟨Cφ, Cdt, Cdx, _, _, _, hCφ, hCdt, hCdx⟩ := exists_bounds_smoothCompactTest hφ
  set B0 := max B 0
  set B1 := M * max B' 0 + B0
  set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
  have hb_K : IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_b_compact hpp' hb_meas hb_lp hK
  have hdiv_K : IntegrableOn (Function.uncurry divb) (Set.Ioo 0 T ×ˢ K) volume := by
    set u_one : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
    have h1 := integrableOn_div_mul_defect hpp' hDb_meas hdiv_lp (u := u_one)
      (measurable_const (a := (1 : ℝ))) ⟨1, zero_le_one, ae_of_all _ fun _ ↦ by
        rw [eLpNorm_exponent_top aestronglyMeasurable_const, ENNReal.ofReal_one]
        exact essSup_le_of_ae_le 1 (ae_of_all _ fun _ ↦ by simp)⟩
      (contDiff_const (c := (-1 : ℝ))) (fun h ↦ (h rfl).elim) hK
    refine h1.congr_fun (fun q _ ↦ ?_) (measurableSet_Ioo.prod hK.measurableSet)
    simp [divb]
    rfl
  set dom : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    B0 * Cdt + B0 * Cdx * ‖b q.1 q.2‖ + ‖divb q.1 q.2‖ * B1 * Cφ
  have hdom_int : IntegrableOn dom (Set.Ioo 0 T ×ˢ K) volume := by
    have hc_int : IntegrableOn (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ B0 * Cdt)
        (Set.Ioo 0 T ×ˢ K) volume :=
      integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact (ENNReal.mul_lt_top measure_Ioo_lt_top hK.measure_lt_top).ne)
    have hb_term : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ B0 * Cdx * ‖b q.1 q.2‖)
        (Set.Ioo 0 T ×ˢ K) volume := hb_K.norm.const_mul (B0 * Cdx)
    have hdiv_norm : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        B1 * Cφ * ‖divb q.1 q.2‖) (Set.Ioo 0 T ×ˢ K) volume :=
      hdiv_K.norm.const_mul (B1 * Cφ)
    have hdiv_term : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖divb q.1 q.2‖ * B1 * Cφ) (Set.Ioo 0 T ×ˢ K) volume :=
      hdiv_norm.congr_fun (fun q _ ↦ by ring) (measurableSet_Ioo.prod hK.measurableSet)
    exact (hc_int.add hb_term).add hdiv_term
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hms_ae⟩ :=
    ((tendstoInMeasure_mollifySpace_top hu_meas hu_bdd hK).comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hdom_int
  rw [volume_prod_restrict_Ioo_compact]
  refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
  · intro k
    have hum := measurable_mollifySpace_spacetime hu_meas
      (mollifierScale (ns (ms k))) (mollifierScale_pos _)
    have hβu : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β (mollifySpace volume (mollifierScale (ns (ms k))) (mollifierScale_pos _) (u q.1) q.2))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) :=
      (hβ_c1.continuous.measurable.comp hum).aestronglyMeasurable
    have hβ'u : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv β (mollifySpace volume (mollifierScale (ns (ms k)))
          (mollifierScale_pos _) (u q.1) q.2))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) :=
      ((hβ_c1.continuous_deriv le_rfl).measurable.comp hum).aestronglyMeasurable
    have hdivm : AEStronglyMeasurable (Function.uncurry divb)
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) :=
      (measurable_spatialDiv hDb_meas).aestronglyMeasurable
    exact ((hβu.mul (continuous_deriv_fst_smoothCompactTest hφ).aestronglyMeasurable).add
      (((continuous_fst : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
        (continuous_snd : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
        ).comp_aestronglyMeasurable
        ((continuous_fderiv_snd_smoothCompactTest hφ).aestronglyMeasurable.prodMk
          (hβu.smul hb_meas.aestronglyMeasurable)))).sub
      ((hdivm.mul ((hum.aestronglyMeasurable.mul hβ'u).sub hβu)).mul
        hφ.contDiff.continuous.aestronglyMeasurable)
  · intro k
    have hle := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioo 0 T))
      (ν := volume.restrict K)).ae (hMε (mollifierScale (ns (ms k))) (mollifierScale_pos _))
    filter_upwards [hle] with q hq
    set w := mollifySpace volume (mollifierScale (ns (ms k))) (mollifierScale_pos _) (u q.1) q.2
    have hw_bd : |β w| ≤ B0 := (hB w (abs_le.mp (hq q.2))).trans (le_max_left _ _)
    have hw'_bd : |deriv β w| ≤ max B' 0 := (hB' w (abs_le.mp (hq q.2))).trans (le_max_left _ _)
    have hdef_bd : |w * deriv β w - β w| ≤ B1 := calc
        |w * deriv β w - β w| ≤ |w * deriv β w| + |β w| := abs_sub _ _
      _ = |w| * |deriv β w| + |β w| := by rw [abs_mul]
      _ ≤ M * max B' 0 + B0 :=
          add_le_add (mul_le_mul (hq q.2) hw'_bd (abs_nonneg _)
            (le_trans (abs_nonneg _) (hq q.2))) hw_bd
    calc ‖renormContIntegrand b Db β φ
            (fun t x ↦ mollifySpace volume (mollifierScale (ns (ms k)))
              (mollifierScale_pos _) (u t) x) q‖
        ≤ ‖β w * deriv (fun s ↦ φ (s, q.2)) q.1‖ +
            ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β w • b q.1 q.2)‖ +
            ‖divb q.1 q.2 * (w * deriv β w - β w) * φ q‖ := by
          dsimp only [renormContIntegrand, divb]
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ B0 * Cdt + B0 * Cdx * ‖b q.1 q.2‖ + ‖divb q.1 q.2‖ * B1 * Cφ := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [norm_mul]; exact mul_le_mul hw_bd (hCdt q) (norm_nonneg _) (le_max_right _ _)
          · calc ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β w • b q.1 q.2)‖
                ≤ ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2‖ * ‖β w • b q.1 q.2‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2‖ * (|β w| * ‖b q.1 q.2‖) := by
                  rw [norm_smul, Real.norm_eq_abs]
              _ ≤ Cdx * (B0 * ‖b q.1 q.2‖) :=
                  mul_le_mul (hCdx q) (mul_le_mul_of_nonneg_right hw_bd (norm_nonneg _))
                    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (le_trans (norm_nonneg _) (hCdx q))
              _ = B0 * Cdx * ‖b q.1 q.2‖ := by ring
          · rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul le_rfl hdef_bd (norm_nonneg _) (norm_nonneg _)) (hCφ q)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _)
                (le_trans (abs_nonneg _) hdef_bd))
  · filter_upwards [hms_ae] with q hq
    refine (((hβ_c1.continuous.tendsto _).comp hq).mul tendsto_const_nhds).add ?_ |>.sub ?_
    · have hsmul : Tendsto (fun k ↦ β (mollifySpace volume (mollifierScale (ns (ms k)))
          (mollifierScale_pos _) (u q.1) q.2) • b q.1 q.2) atTop (𝓝 (β (u q.1 q.2) • b q.1 q.2)) :=
        ((hβ_c1.continuous.tendsto _).comp hq).smul tendsto_const_nhds
      exact (fderiv ℝ (fun x ↦ φ (q.1, x)) q.2).continuous.tendsto _ |>.comp hsmul
    · have h1 : Tendsto (fun k ↦ mollifySpace volume (mollifierScale (ns (ms k)))
          (mollifierScale_pos _) (u q.1) q.2 *
            deriv β (mollifySpace volume (mollifierScale (ns (ms k)))
              (mollifierScale_pos _) (u q.1) q.2) -
          β (mollifySpace volume (mollifierScale (ns (ms k)))
            (mollifierScale_pos _) (u q.1) q.2)) atTop
          (𝓝 (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))) :=
        (hq.mul (((hβ_c1.continuous_deriv le_rfl).tendsto _).comp hq)).sub
          ((hβ_c1.continuous.tendsto _).comp hq)
      exact (tendsto_const_nhds.mul h1).mul tendsto_const_nhds

private lemma tendsto_lhs_renorm_lp {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p') (hp'_top : p' ≠ ⊤)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ) :
    let K := Prod.snd '' tsupport φ
    Tendsto (fun n : ℕ ↦
      ∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ
        (fun t x ↦ mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x) q)
      atTop
      (𝓝 (∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ u q)) := by
  intro K
  have hK : IsCompact K := hφ.hasCompactSupport.image continuous_snd
  obtain ⟨M, hM0, hMt⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  obtain ⟨C, hC0, hC⟩ := hβ_bd hp'_top
  obtain ⟨Cφ, Cdt, Cdx, _, _, _, hCφ, hCdt, hCdx⟩ := exists_bounds_smoothCompactTest hφ
  set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
  have hdiv_meas : Measurable (Function.uncurry divb) := measurable_spatialDiv hDb_meas
  set u_n : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n t x ↦ mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x
  have h_int_u : IntegrableOn (renormContIntegrand b Db β φ u) (Set.Ioo 0 T ×ˢ K) volume :=
    (integrableOn_renorm_cont_integrand hpp' hb_meas hDb_meas hb_lp hdiv_lp hu_meas
      ⟨M, hM0, hMt.mono fun _ h ↦ h.2⟩ hβ_c1 hβ_bd φ hφ).mono_set
      (prod_mono le_rfl (subset_univ K))
  have h_int_n : ∀ n : ℕ,
      IntegrableOn (renormContIntegrand b Db β φ (u_n n)) (Set.Ioo 0 T ×ˢ K) volume := fun n ↦ by
    have huε_meas : Measurable (Function.uncurry (u_n n)) :=
      measurable_mollifySpace_spacetime hu_meas (mollifierScale n) (mollifierScale_pos n)
    have hm_uε : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (u_n n t) p' volume ≤ ENNReal.ofReal M :=
      hMt.mono fun t ⟨hu_mem, hu_le⟩ ↦
        (mollifySpace_eLpNorm_le (mollifierScale n) (mollifierScale_pos n) p' hpp'.symm.one_le
          hu_mem.aestronglyMeasurable).trans hu_le
    exact (integrableOn_renorm_cont_integrand hpp' hb_meas hDb_meas hb_lp hdiv_lp huε_meas
      ⟨M, hM0, hm_uε⟩ hβ_c1 hβ_bd φ hφ).mono_set (prod_mono le_rfl (subset_univ K))
  have h_int_u_prod : Integrable (renormContIntegrand b Db β φ u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) := by
    simpa only [IntegrableOn, volume_prod_restrict_Ioo_compact] using h_int_u
  have h_int_n_prod : ∀ n : ℕ, Integrable (renormContIntegrand b Db β φ (u_n n))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) := fun n ↦ by
    simpa only [IntegrableOn, volume_prod_restrict_Ioo_compact] using h_int_n n
  have hdiff_eq : ∀ n : ℕ,
      (∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ (u_n n) q) =
      ∫ t in Set.Ioo 0 T, ∫ x in K, renormContIntegrand b Db β φ (u_n n) (t, x) := fun n ↦ by
    rw [volume_prod_restrict_Ioo_compact]
    exact integral_prod _ (h_int_n_prod n)
  have hu_eq :
      (∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ u q) =
      ∫ t in Set.Ioo 0 T, ∫ x in K, renormContIntegrand b Db β φ u (t, x) := by
    rw [volume_prod_restrict_Ioo_compact]
    exact integral_prod _ h_int_u_prod
  rw [show (fun n : ℕ ↦ ∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ (u_n n) q) =
    fun n ↦ ∫ t in Set.Ioo 0 T, ∫ x in K, renormContIntegrand b Db β φ (u_n n) (t, x)
    from funext hdiff_eq, hu_eq]
  set C1 : ℝ := (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K)).toReal
  set C2 : ℝ := (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p' (volume.restrict K)).toReal
  have hC1_fin : eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K) < ⊤ :=
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    (memLp_const (1 : ℝ)).eLpNorm_lt_top
  have hC2_fin : eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p' (volume.restrict K) < ⊤ :=
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    (memLp_const (1 : ℝ)).eLpNorm_lt_top
  have hb_int_t : IntegrableOn (fun t ↦ (eLpNorm (b t) p (volume.restrict K)).toReal)
      (Set.Ioo 0 T) volume :=
    integrable_toReal_of_lintegral_ne_top (measurable_eLpNorm_of_measurable p hb_meas).aemeasurable
      (hb_lp K hK).ne
  have hdiv_int_t : IntegrableOn (fun t ↦ (eLpNorm (divb t) ⊤ volume).toReal)
      (Set.Ioo 0 T) volume :=
    integrable_toReal_of_lintegral_ne_top
      (measurable_eLpNorm_of_measurable ⊤ hdiv_meas).aemeasurable hdiv_lp.ne
  set dom_t : ℝ → ℝ := fun t ↦
    (|β 0| * volume.real K + C * C1 * M) * Cdt +
      (|β 0| * C2 + C * M) * Cdx * (eLpNorm (b t) p (volume.restrict K)).toReal +
      (eLpNorm (divb t) ⊤ volume).toReal *
        (|β 0| * volume.real K + 2 * C * C1 * M) * Cφ
  have hdom_t_int : IntegrableOn dom_t (Set.Ioo 0 T) volume := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (|β 0| * volume.real K + C * C1 * M) * Cdt)
        (Set.Ioo 0 T) volume := integrableOn_const measure_Ioo_lt_top.ne
    have hb_t : IntegrableOn (fun t ↦
        (|β 0| * C2 + C * M) * Cdx * (eLpNorm (b t) p (volume.restrict K)).toReal)
        (Set.Ioo 0 T) volume := hb_int_t.const_mul _
    have hd_t : IntegrableOn (fun t ↦
        (|β 0| * volume.real K + 2 * C * C1 * M) * Cφ * (eLpNorm (divb t) ⊤ volume).toReal)
        (Set.Ioo 0 T) volume := hdiv_int_t.const_mul _
    exact ((hc.add hb_t).add hd_t).congr_fun
      (fun t _ ↦ by dsimp only [Pi.add_apply, dom_t]; ring) measurableSet_Ioo
  have h_slice_dom : ∀ (n : ℕ), ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ‖∫ x in K, renormContIntegrand b Db β φ (u_n n) (t, x)‖ ≤ dom_t t := fun n ↦ by
    have hdiv_ae := ae_eLpNorm_lt_top_of_lintegral_lt_top ⊤ hdiv_meas hdiv_lp
    have hb_ae := ae_eLpNorm_lt_top_of_lintegral_lt_top p hb_meas (hb_lp K hK)
    have h_int_slice := (h_int_n_prod n).prod_right_ae
    filter_upwards [hMt, hdiv_ae, hb_ae, h_int_slice] with t ⟨hu_mem, hu_le⟩ hdiv_lt hb_lt h_int_t
    set w : EuclideanSpace ℝ (Fin d) → ℝ := u_n n t
    have hw_meas : Measurable w :=
      (measurable_mollifySpace_spacetime hu_meas (mollifierScale n)
        (mollifierScale_pos n)).comp measurable_prodMk_left
    have hw_le : eLpNorm w p' volume ≤ ENNReal.ofReal M :=
      (mollifySpace_eLpNorm_le (mollifierScale n) (mollifierScale_pos n) p' hpp'.symm.one_le
        hu_mem.aestronglyMeasurable).trans hu_le
    have hw_L1_en : ∫⁻ x in K, ‖w x‖ₑ ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p
        (volume.restrict K) * ENNReal.ofReal M :=
      (lintegral_enorm_le_eLpNorm_mul_const hpp'.symm hw_meas.aestronglyMeasurable).trans
        (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hw_le) _)
    have hβ_L1_en : ∫⁻ x in K, ‖β (w x)‖ₑ ≤
        ENNReal.ofReal (|β 0| * volume.real K + C * C1 * M) := by
      have h1 : ∫⁻ x in K, ‖β (w x)‖ₑ ≤
          ENNReal.ofReal |β 0| * volume K +
            ENNReal.ofReal C * (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p
              (volume.restrict K) * ENNReal.ofReal M) := by
        calc ∫⁻ x in K, ‖β (w x)‖ₑ
            ≤ ∫⁻ x in K, (ENNReal.ofReal |β 0| + ENNReal.ofReal C * ‖w x‖ₑ) :=
              lintegral_mono fun x ↦ by
                rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
                  ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
                exact ENNReal.ofReal_le_ofReal (beta_linear_bound_of_deriv_le hβ_c1 hC (w x))
          _ = ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal C * ∫⁻ x in K, ‖w x‖ₑ := by
              rw [lintegral_add_left measurable_const _, setLIntegral_const,
                lintegral_const_mul _ hw_meas.eNorm]
          _ ≤ ENNReal.ofReal |β 0| * volume K +
                ENNReal.ofReal C * (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p
                  (volume.restrict K) * ENNReal.ofReal M) := by gcongr
      refine h1.trans_eq ?_
      have hC1_nn : 0 ≤ C1 := ENNReal.toReal_nonneg
      have hK_nn : 0 ≤ volume.real K := ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hK_nn) (by positivity),
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (mul_nonneg hC0 hC1_nn),
        ENNReal.ofReal_mul hC0, Measure.real, ENNReal.ofReal_toReal hK.measure_lt_top.ne,
        show ENNReal.ofReal C1 = eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p
          (volume.restrict K) from ENNReal.ofReal_toReal hC1_fin.ne, mul_assoc]
    have hβb_en : ∫⁻ x in K, ‖β (w x)‖ₑ * ‖b t x‖ₑ ≤
        ENNReal.ofReal ((|β 0| * C2 + C * M) * (eLpNorm (b t) p (volume.restrict K)).toReal) := by
      have hβ_lp : eLpNorm (fun x ↦ β (w x)) p' (volume.restrict K) ≤
          ENNReal.ofReal |β 0| * eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p'
            (volume.restrict K) + ENNReal.ofReal C * ENNReal.ofReal M := by
        have htri : eLpNorm (fun x ↦ |β 0| + C * ‖w x‖) p' (volume.restrict K) ≤
            eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ |β 0|) p' (volume.restrict K) +
              eLpNorm (fun x ↦ C * ‖w x‖) p' (volume.restrict K) :=
          eLpNorm_add_le hpp'.symm.one_le
        have hmo : eLpNorm (fun x ↦ β (w x)) p' (volume.restrict K) ≤
            eLpNorm (fun x ↦ |β 0| + C * ‖w x‖) p' (volume.restrict K) :=
          eLpNorm_mono_real (hβ_c1.continuous.measurable.comp hw_meas).aestronglyMeasurable
            fun x ↦ beta_linear_bound_of_deriv_le hβ_c1 hC (w x)
        refine hmo.trans (htri.trans (add_le_add ?_ ?_))
        · rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ |β 0|) = |β 0| • fun _ ↦ (1 : ℝ) by
              ext; simp, eLpNorm_const_smul, Real.eNorm_eq_ofReal (abs_nonneg _)]
        · rw [show (fun x ↦ C * ‖w x‖) = C • fun x ↦ ‖w x‖ from rfl, eLpNorm_const_smul,
            eLpNorm_norm w hw_meas.aestronglyMeasurable, Real.eNorm_eq_ofReal hC0]
          exact mul_le_mul_right ((eLpNorm_mono_measure w Measure.restrict_le_self).trans hw_le) _
      have hH : ∫⁻ x in K, ‖β (w x)‖ₑ * ‖b t x‖ₑ ≤
          (ENNReal.ofReal |β 0| * eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p'
            (volume.restrict K) + ENNReal.ofReal C * ENNReal.ofReal M) *
            eLpNorm (b t) p (volume.restrict K) :=
        (lintegral_enorm_mul_enorm_le hpp'.symm
          (hβ_c1.continuous.measurable.comp hw_meas).aestronglyMeasurable
          (hb_meas.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable).trans
          (mul_le_mul_left hβ_lp _)
      refine hH.trans_eq ?_
      rw [ENNReal.ofReal_mul (add_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
          (mul_nonneg hC0 hM0)),
        ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) (mul_nonneg hC0 hM0),
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hC0,
        ENNReal.ofReal_toReal hC2_fin.ne, ENNReal.ofReal_toReal hb_lt.ne]
    have hdef_en : ∫⁻ x in K, ‖w x * deriv β (w x) - β (w x)‖ₑ ≤
        ENNReal.ofReal (|β 0| * volume.real K + 2 * C * C1 * M) := by
      have h1 : ∫⁻ x in K, ‖w x * deriv β (w x) - β (w x)‖ₑ ≤
          ENNReal.ofReal |β 0| * volume K +
            ENNReal.ofReal (2 * C) * (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p
              (volume.restrict K) * ENNReal.ofReal M) := by
        calc ∫⁻ x in K, ‖w x * deriv β (w x) - β (w x)‖ₑ
            ≤ ∫⁻ x in K, (ENNReal.ofReal |β 0| + ENNReal.ofReal (2 * C) * ‖w x‖ₑ) :=
              lintegral_mono fun x ↦ by
                have hbd : |w x * deriv β (w x) - β (w x)| ≤ |β 0| + 2 * C * |w x| := by
                  have h1' := beta_linear_bound_of_deriv_le hβ_c1 hC (w x)
                  have h2' : |w x * deriv β (w x)| ≤ C * |w x| := by
                    rw [abs_mul, mul_comm C]
                    exact mul_le_mul_of_nonneg_left (hC (w x)) (abs_nonneg _)
                  linarith [abs_sub (w x * deriv β (w x)) (β (w x))]
                rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
                  ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
                exact ENNReal.ofReal_le_ofReal hbd
          _ = ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal (2 * C) * ∫⁻ x in K, ‖w x‖ₑ := by
              rw [lintegral_add_left measurable_const _, setLIntegral_const,
                lintegral_const_mul _ hw_meas.eNorm]
          _ ≤ ENNReal.ofReal |β 0| * volume K +
                ENNReal.ofReal (2 * C) * (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p
                  (volume.restrict K) * ENNReal.ofReal M) := by gcongr
      refine h1.trans_eq ?_
      have hC1_nn : 0 ≤ C1 := ENNReal.toReal_nonneg
      have hK_nn : 0 ≤ volume.real K := ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hK_nn) (by positivity),
        ENNReal.ofReal_mul (abs_nonneg _), Measure.real,
        ENNReal.ofReal_toReal hK.measure_lt_top.ne,
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) hC0) hC1_nn),
        ENNReal.ofReal_mul (mul_nonneg (by positivity) hC0),
        show ENNReal.ofReal C1 = eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p
          (volume.restrict K) from ENNReal.ofReal_toReal hC1_fin.ne, mul_assoc]
    have hdiv_le : ∀ᵐ x ∂volume.restrict K, ‖divb t x‖ₑ ≤ eLpNorm (divb t) ⊤ volume :=
      ae_mono Measure.restrict_le_self ((eNorm_ae_le_eLpNormEssSup (divb t) volume).mono fun _ hx ↦
        hx.trans (eLpNorm_exponent_top
          (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable).ge)
    have htot_en : ∫⁻ x in K, ‖renormContIntegrand b Db β φ (u_n n) (t, x)‖ₑ ≤
        ENNReal.ofReal (dom_t t) := by
      have hm1 : Measurable (fun x ↦ ENNReal.ofReal Cdt * ‖β (w x)‖ₑ) :=
        measurable_const.mul (hβ_c1.continuous.measurable.comp hw_meas).eNorm
      have hm2 : Measurable (fun x ↦ ENNReal.ofReal Cdx * (‖β (w x)‖ₑ * ‖b t x‖ₑ)) :=
        measurable_const.mul ((hβ_c1.continuous.measurable.comp hw_meas).eNorm.mul
          (hb_meas.comp measurable_prodMk_left).eNorm)
      calc ∫⁻ x in K, ‖renormContIntegrand b Db β φ (u_n n) (t, x)‖ₑ
          ≤ ∫⁻ x in K, (ENNReal.ofReal Cdt * ‖β (w x)‖ₑ +
              ENNReal.ofReal Cdx * (‖β (w x)‖ₑ * ‖b t x‖ₑ) +
              eLpNorm (divb t) ⊤ volume * ENNReal.ofReal Cφ *
                ‖w x * deriv β (w x) - β (w x)‖ₑ) := by
            refine lintegral_mono_ae (hdiv_le.mono fun x hx ↦ ?_)
            dsimp only [renormContIntegrand]
            refine (eNorm_sub_le.trans (add_le_add_left (eNorm_add_le _ _) _)).trans ?_
            refine add_le_add (add_le_add ?_ ?_) ?_
            · rw [eNorm_mul, mul_comm (ENNReal.ofReal Cdt)]
              exact mul_le_mul_right
                (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hCdt (t, x))) _
            · rw [← ofReal_norm]
              have hclm : ‖fderiv ℝ (fun y ↦ φ (t, y)) x (β (w x) • b t x)‖ ≤
                  Cdx * (‖β (w x)‖ * ‖b t x‖) :=
                (ContinuousLinearMap.le_opNorm _ _).trans (by
                  rw [norm_smul]
                  exact mul_le_mul_of_nonneg_right (hCdx (t, x))
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              exact (ENNReal.ofReal_le_ofReal hclm).trans_eq (by
                rw [ENNReal.ofReal_mul (le_trans (norm_nonneg _) (hCdx (t, x))),
                  ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm])
            · rw [eNorm_mul, eNorm_mul]
              calc ‖divb t x‖ₑ * ‖w x * deriv β (w x) - β (w x)‖ₑ * ‖φ (t, x)‖ₑ
                  ≤ eLpNorm (divb t) ⊤ volume * ‖w x * deriv β (w x) - β (w x)‖ₑ *
                      ENNReal.ofReal Cφ :=
                    mul_le_mul' (mul_le_mul_left hx _)
                      (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hCφ (t, x)))
                _ = eLpNorm (divb t) ⊤ volume * ENNReal.ofReal Cφ *
                      ‖w x * deriv β (w x) - β (w x)‖ₑ := by ring
        _ = ENNReal.ofReal Cdt * (∫⁻ x in K, ‖β (w x)‖ₑ) +
              ENNReal.ofReal Cdx * (∫⁻ x in K, ‖β (w x)‖ₑ * ‖b t x‖ₑ) +
              eLpNorm (divb t) ⊤ volume * ENNReal.ofReal Cφ *
                (∫⁻ x in K, ‖w x * deriv β (w x) - β (w x)‖ₑ) := by
            have hadd1 : ∫⁻ x in K, ((ENNReal.ofReal Cdt * ‖β (w x)‖ₑ +
                  ENNReal.ofReal Cdx * (‖β (w x)‖ₑ * ‖b t x‖ₑ)) +
                  eLpNorm (divb t) ⊤ volume * ENNReal.ofReal Cφ *
                    ‖w x * deriv β (w x) - β (w x)‖ₑ) =
                (∫⁻ x in K, (ENNReal.ofReal Cdt * ‖β (w x)‖ₑ +
                  ENNReal.ofReal Cdx * (‖β (w x)‖ₑ * ‖b t x‖ₑ))) +
                ∫⁻ x in K, eLpNorm (divb t) ⊤ volume * ENNReal.ofReal Cφ *
                  ‖w x * deriv β (w x) - β (w x)‖ₑ :=
              lintegral_add_left (hm1.add hm2) _
            have hadd2 : ∫⁻ x in K, (ENNReal.ofReal Cdt * ‖β (w x)‖ₑ +
                  ENNReal.ofReal Cdx * (‖β (w x)‖ₑ * ‖b t x‖ₑ)) =
                (∫⁻ x in K, ENNReal.ofReal Cdt * ‖β (w x)‖ₑ) +
                ∫⁻ x in K, ENNReal.ofReal Cdx * (‖β (w x)‖ₑ * ‖b t x‖ₑ) :=
              lintegral_add_left hm1 _
            have hcm1 : (∫⁻ x in K, ENNReal.ofReal Cdt * ‖β (w x)‖ₑ) =
                ENNReal.ofReal Cdt * ∫⁻ x in K, ‖β (w x)‖ₑ :=
              lintegral_const_mul _ (hβ_c1.continuous.measurable.comp hw_meas).eNorm
            have hcm2 : (∫⁻ x in K, ENNReal.ofReal Cdx * (‖β (w x)‖ₑ * ‖b t x‖ₑ)) =
                ENNReal.ofReal Cdx * ∫⁻ x in K, ‖β (w x)‖ₑ * ‖b t x‖ₑ :=
              lintegral_const_mul _ ((hβ_c1.continuous.measurable.comp hw_meas).eNorm.mul
                (hb_meas.comp (measurable_prodMk_left (x := t))).eNorm)
            have hcm3 : (∫⁻ x in K, eLpNorm (divb t) ⊤ volume * ENNReal.ofReal Cφ *
                  ‖w x * deriv β (w x) - β (w x)‖ₑ) =
                eLpNorm (divb t) ⊤ volume * ENNReal.ofReal Cφ *
                  ∫⁻ x in K, ‖w x * deriv β (w x) - β (w x)‖ₑ :=
              lintegral_const_mul _ (((hw_meas.mul ((hβ_c1.continuous_deriv le_rfl).measurable.comp
                hw_meas)).sub (hβ_c1.continuous.measurable.comp hw_meas)).eNorm)
            rw [hadd1, hadd2, hcm1, hcm2, hcm3]
        _ ≤ ENNReal.ofReal Cdt * ENNReal.ofReal (|β 0| * volume.real K + C * C1 * M) +
              ENNReal.ofReal Cdx * ENNReal.ofReal
                ((|β 0| * C2 + C * M) * (eLpNorm (b t) p (volume.restrict K)).toReal) +
              eLpNorm (divb t) ⊤ volume * ENNReal.ofReal Cφ *
                ENNReal.ofReal (|β 0| * volume.real K + 2 * C * C1 * M) := by gcongr
        _ = ENNReal.ofReal (dom_t t) := by
            rw [← ENNReal.ofReal_toReal hdiv_lt.ne]
            have h1nn : 0 ≤ |β 0| * volume.real K + C * C1 * M := by positivity
            have h2nn : 0 ≤ (|β 0| * C2 + C * M) * (eLpNorm (b t) p (volume.restrict K)).toReal :=
              mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
                (mul_nonneg hC0 hM0)) ENNReal.toReal_nonneg
            have h3nn : 0 ≤ |β 0| * volume.real K + 2 * C * C1 * M := by positivity
            rw [← ENNReal.ofReal_mul (le_trans (norm_nonneg _) (hCdt (t, 0))),
              ← ENNReal.ofReal_mul (le_trans (norm_nonneg _) (hCdx (t, 0))),
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg
                (le_trans (norm_nonneg _) (hCφ (t, 0)))),
              ← ENNReal.ofReal_add (mul_nonneg (le_trans (norm_nonneg _) (hCdt (t, 0))) h1nn)
                (mul_nonneg (le_trans (norm_nonneg _) (hCdx (t, 0))) h2nn),
              ← ENNReal.ofReal_add (add_nonneg
                (mul_nonneg (le_trans (norm_nonneg _) (hCdt (t, 0))) h1nn)
                (mul_nonneg (le_trans (norm_nonneg _) (hCdx (t, 0))) h2nn))
                (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
                  (le_trans (norm_nonneg _) (hCφ (t, 0)))) h3nn)]
            congr 1; dsimp only [dom_t]; ring
    calc ‖∫ x in K, renormContIntegrand b Db β φ (u_n n) (t, x)‖
        ≤ ∫ x in K, ‖renormContIntegrand b Db β φ (u_n n) (t, x)‖ :=
          norm_integral_le_integral_norm _
      _ = (∫⁻ x in K, ‖renormContIntegrand b Db β φ (u_n n) (t, x)‖ₑ).toReal :=
          integral_norm_eq_lintegral_eNorm h_int_t.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal (dom_t t)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_en
      _ = dom_t t := ENNReal.toReal_ofReal (by
          dsimp only [dom_t]
          have hCdt0 : 0 ≤ Cdt := le_trans (norm_nonneg _) (hCdt (t, 0))
          have hCdx0 : 0 ≤ Cdx := le_trans (norm_nonneg _) (hCdx (t, 0))
          have hCφ0 : 0 ≤ Cφ := le_trans (norm_nonneg _) (hCφ (t, 0))
          positivity)
  refine tendsto_integral_of_dominated_convergence dom_t
    (fun n ↦ (h_int_n_prod n).integral_prod_left.aestronglyMeasurable)
    hdom_t_int h_slice_dom ?_
  have hdiv_ae := ae_eLpNorm_lt_top_of_lintegral_lt_top ⊤ hdiv_meas hdiv_lp
  have hb_ae := ae_eLpNorm_lt_top_of_lintegral_lt_top p hb_meas (hb_lp K hK)
  have hu_loc_ae := ae_slice_locallyIntegrable_of_memLp hpp'.symm.one_le
    ⟨M, hM0, hMt.mono fun _ h ↦ h.2⟩
  have h_int_u_sl := h_int_u_prod.prod_right_ae
  have h_int_n_sl : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ n : ℕ,
      IntegrableOn (fun x ↦ renormContIntegrand b Db β φ (u_n n) (t, x)) K volume :=
    ae_all_iff.mpr fun n ↦ (h_int_n_prod n).prod_right_ae
  filter_upwards [hMt, hdiv_ae, hb_ae, hu_loc_ae, h_int_u_sl, h_int_n_sl]
    with t ⟨hu_mem, _⟩ hdiv_lt hb_lt hu_loc hint_u hint_n
  have : Fact (1 ≤ p') := ⟨hpp'.symm.one_le⟩
  have h_L1_lim : Tendsto (fun n : ℕ ↦ (∫⁻ x in K,
      ‖mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x - u t x‖ₑ).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_mollifySpace_setLIntegral_sub hu_loc hK)
  have h_Lp'_lim : Tendsto (fun n : ℕ ↦
      (eLpNorm (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) - u t) p'
        volume).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_mollifySpace_eLpNorm_sub hp'_top hu_mem)
  have h_def_lim : Tendsto (fun n : ℕ ↦
      ∫ x in K, ‖u t x‖ * ‖deriv β (mollifySpace volume (mollifierScale n) (mollifierScale_pos n)
        (u t) x) - deriv β (u t x)‖) atTop (𝓝 0) := by
    have hinm : TendstoInMeasure (volume.restrict K)
        (fun n ↦ mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t)) atTop (u t) :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (by
        refine (tendsto_mollifySpace_setLIntegral_sub hu_loc hK).congr fun n ↦ ?_
        have hmsub : AEStronglyMeasurable
            (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) - u t)
            (volume.restrict K) :=
          (((measurable_mollifySpace_spacetime hu_meas (mollifierScale n)
            (mollifierScale_pos n)).sub hu_meas).comp
              (measurable_prodMk_left (x := t))).aestronglyMeasurable
        exact (eLpNorm_one_eq_lintegral_eNorm hmsub).symm)
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, _, hms_ae⟩ := (hinm.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have huK_int : IntegrableOn (fun x ↦ 2 * C * ‖u t x‖) K volume :=
      (hu_loc.integrableOn_isCompact hK).norm.const_mul (2 * C)
    have h_meas_k : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦
        ‖u t x‖ * ‖deriv β (mollifySpace volume (mollifierScale (ns (ms k)))
          (mollifierScale_pos _) (u t) x) - deriv β (u t x)‖) (volume.restrict K) := fun k ↦
      (hu_mem.aestronglyMeasurable.restrict.norm).mul
        ((((hβ_c1.continuous_deriv le_rfl).measurable.comp
          ((measurable_mollifySpace_spacetime hu_meas (mollifierScale (ns (ms k)))
            (mollifierScale_pos _)).comp (measurable_prodMk_left (x := t)))).sub
          ((hβ_c1.continuous_deriv le_rfl).measurable.comp
            (hu_meas.comp (measurable_prodMk_left (x := t))))).aestronglyMeasurable.norm)
    rw [show (0 : ℝ) = ∫ _ in K, (0 : ℝ) by simp]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ 2 * C * ‖u t x‖) h_meas_k huK_int
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          mul_comm (2 * C)]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖deriv β _ - deriv β (u t x)‖ ≤ ‖deriv β _‖ + ‖deriv β (u t x)‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (by simpa [Real.norm_eq_abs] using hC _)
              (by simpa [Real.norm_eq_abs] using hC _)
          _ = 2 * C := by ring)
      (hms_ae.mono fun x hx ↦ by
        have h1 : Tendsto (fun k ↦ deriv β (mollifySpace volume (mollifierScale (ns (ms k)))
            (mollifierScale_pos _) (u t) x) - deriv β (u t x)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, sub_self] using
            (((hβ_c1.continuous_deriv le_rfl).tendsto (u t x)).comp hx).sub
              (tendsto_const_nhds (x := deriv β (u t x)))
        simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := ‖u t x‖)).mul h1.norm)
  have hβ_lip : ∀ a b : ℝ, ‖β a - β b‖ ≤ C * ‖a - b‖ := fun a b ↦
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hβ_c1.differentiable one_ne_zero x)
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hC x) convex_univ trivial trivial
  have hdiv_le : ∀ᵐ x ∂volume.restrict K, ‖divb t x‖ ≤ (eLpNorm (divb t) ⊤ volume).toReal := by
    refine ae_mono Measure.restrict_le_self ?_
    have hdiv_t_meas : AEStronglyMeasurable (divb t) volume :=
      (hdiv_meas.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable
    have h1 := (eNorm_ae_le_eLpNormEssSup (divb t) volume).mono fun _ hx ↦
      hx.trans (eLpNorm_exponent_top hdiv_t_meas).ge
    exact h1.mono fun x hx ↦ by
      rw [← ENNReal.ofReal_toReal hdiv_lt.ne, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
      exact hx
  rw [← tendsto_sub_nhds_zero_iff]
  have hbound_lim : Tendsto (fun n : ℕ ↦
      (C * Cdt + (eLpNorm (divb t) ⊤ volume).toReal * Cφ * (2 * C)) *
        (∫⁻ x in K, ‖mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x -
          u t x‖ₑ).toReal +
      (Cdx * C * (eLpNorm (b t) p (volume.restrict K)).toReal) *
        (eLpNorm (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) - u t) p'
          volume).toReal +
      ((eLpNorm (divb t) ⊤ volume).toReal * Cφ) *
        (∫ x in K, ‖u t x‖ * ‖deriv β (mollifySpace volume (mollifierScale n) (mollifierScale_pos n)
          (u t) x) - deriv β (u t x)‖)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((h_L1_lim.const_mul _).add (h_Lp'_lim.const_mul _)).add (h_def_lim.const_mul _)
  refine squeeze_zero_norm (fun n ↦ ?_) hbound_lim
  rw [← integral_sub (hint_n n) hint_u]
  set w := u_n n t
  have hw_meas : Measurable w :=
    (measurable_mollifySpace_spacetime hu_meas (mollifierScale n)
      (mollifierScale_pos n)).comp measurable_prodMk_left
  have hw_sub_int : IntegrableOn (fun x ↦ ‖w x - u t x‖) K volume :=
    ((mollifySpace_contDiff (mollifierScale n) (mollifierScale_pos n)
      hu_loc).continuous.continuousOn.integrableOn_compact hK).sub
      (hu_loc.integrableOn_isCompact hK) |>.norm
  have h1_int : IntegrableOn (fun x ↦ ‖w x - u t x‖ * ‖b t x‖) K volume := by
    have hm1 : AEStronglyMeasurable (fun x ↦ ‖w x - u t x‖ * ‖b t x‖) (volume.restrict K) :=
      ((hw_meas.sub (hu_meas.comp (measurable_prodMk_left (x := t)))).aestronglyMeasurable.norm).mul
        (hb_meas.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable.norm
    have hfin : ∫⁻ x in K, ‖‖w x - u t x‖ * ‖b t x‖‖ₑ < ⊤ := by
      have heq : ∫⁻ x in K, ‖‖w x - u t x‖ * ‖b t x‖‖ₑ = ∫⁻ x in K, ‖w x - u t x‖ₑ * ‖b t x‖ₑ :=
        lintegral_congr fun x ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      have hw_mem := mollifySpace_memLp (mollifierScale n) (mollifierScale_pos n) p'
        hpp'.symm.one_le hu_mem
      exact heq ▸ (lintegral_enorm_mul_enorm_le hpp'.symm
        (hw_mem.sub hu_mem).aestronglyMeasurable.restrict
        (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
          (hw_mem.sub hu_mem).eLpNorm_lt_top) hb_lt)
    exact ⟨hm1, hfin⟩
  have h1_le : ∫ x in K, ‖w x - u t x‖ * ‖b t x‖ ≤
      (eLpNorm (w - u t) p' volume).toReal * (eLpNorm (b t) p (volume.restrict K)).toReal := by
    have hw_mem := mollifySpace_memLp (mollifierScale n) (mollifierScale_pos n) p'
      hpp'.symm.one_le hu_mem
    have heq : ∫ x in K, ‖w x - u t x‖ * ‖b t x‖ =
        (∫⁻ x in K, ‖w x - u t x‖ₑ * ‖b t x‖ₑ).toReal := by
      calc ∫ x in K, ‖w x - u t x‖ * ‖b t x‖
          = ∫ x in K, ‖‖w x - u t x‖ * ‖b t x‖‖ :=
            setIntegral_congr_fun hK.measurableSet fun x _ ↦
              (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
        _ = (∫⁻ x in K, ‖‖w x - u t x‖ * ‖b t x‖‖ₑ).toReal :=
            integral_norm_eq_lintegral_eNorm h1_int.aestronglyMeasurable
        _ = (∫⁻ x in K, ‖w x - u t x‖ₑ * ‖b t x‖ₑ).toReal := by
            congr 1; refine lintegral_congr fun x ↦ ?_
            rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
              ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    have h_en : ∫⁻ x in K, ‖w x - u t x‖ₑ * ‖b t x‖ₑ ≤
        eLpNorm (w - u t) p' volume * eLpNorm (b t) p (volume.restrict K) :=
      (lintegral_enorm_mul_enorm_le hpp'.symm (hw_mem.sub hu_mem).aestronglyMeasurable.restrict
        (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable).trans
        (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    rw [heq, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (hw_mem.sub hu_mem).eLpNorm_lt_top.ne hb_lt.ne) h_en
  have h2_int : IntegrableOn (fun x ↦ ‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖) K volume :=
    ((hu_loc.integrableOn_isCompact hK).norm.const_mul (2 * C)).mono'
      (hu_mem.aestronglyMeasurable.restrict.norm.mul
        ((((hβ_c1.continuous_deriv le_rfl).measurable.comp hw_meas).sub
          ((hβ_c1.continuous_deriv le_rfl).measurable.comp
            (hu_meas.comp measurable_prodMk_left))).aestronglyMeasurable.norm))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          mul_comm (2 * C)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
          linarith [show ‖deriv β (w x)‖ ≤ C by simpa [Real.norm_eq_abs] using hC (w x),
            show ‖deriv β (u t x)‖ ≤ C by simpa [Real.norm_eq_abs] using hC (u t x)]))
          (norm_nonneg _))
  have h_pt : ∀ᵐ x ∂volume.restrict K,
      ‖renormContIntegrand b Db β φ (u_n n) (t, x) - renormContIntegrand b Db β φ u (t, x)‖ ≤
        (C * Cdt + (eLpNorm (divb t) ⊤ volume).toReal * Cφ * (2 * C)) * ‖w x - u t x‖ +
        (Cdx * C) * (‖w x - u t x‖ * ‖b t x‖) +
        ((eLpNorm (divb t) ⊤ volume).toReal * Cφ) *
          (‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖) := by
    filter_upwards [hdiv_le] with x hdx
    have hsplit :
        renormContIntegrand b Db β φ (u_n n) (t, x) - renormContIntegrand b Db β φ u (t, x) =
        (β (w x) - β (u t x)) * deriv (fun s ↦ φ (s, x)) t +
          fderiv ℝ (fun y ↦ φ (t, y)) x ((β (w x) - β (u t x)) • b t x) -
          divb t x * φ (t, x) *
            ((w x - u t x) * deriv β (w x) + u t x * (deriv β (w x) - deriv β (u t x)) -
              (β (w x) - β (u t x))) := by
      dsimp only [renormContIntegrand, divb]
      change (β (w x) * deriv (fun s ↦ φ (s, x)) t +
          fderiv ℝ (fun y ↦ φ (t, y)) x (β (w x) • b t x) -
          (∑ i, Db t x (EuclideanSpace.single i 1) i) * (w x * deriv β (w x) - β (w x)) *
            φ (t, x)) -
        (β (u t x) * deriv (fun s ↦ φ (s, x)) t +
          fderiv ℝ (fun y ↦ φ (t, y)) x (β (u t x) • b t x) -
          (∑ i, Db t x (EuclideanSpace.single i 1) i) * (u t x * deriv β (u t x) - β (u t x)) *
            φ (t, x)) = _
      rw [sub_smul, map_sub]; ring
    rw [hsplit]
    have h_t1 : ‖(β (w x) - β (u t x)) * deriv (fun s ↦ φ (s, x)) t‖ ≤ C * Cdt * ‖w x - u t x‖ := by
      rw [norm_mul]
      calc ‖β (w x) - β (u t x)‖ * ‖deriv (fun s ↦ φ (s, x)) t‖
          ≤ (C * ‖w x - u t x‖) * Cdt :=
            mul_le_mul (hβ_lip _ _) (hCdt (t, x)) (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
        _ = C * Cdt * ‖w x - u t x‖ := by ring
    have h_t2 : ‖fderiv ℝ (fun y ↦ φ (t, y)) x ((β (w x) - β (u t x)) • b t x)‖ ≤
        Cdx * C * (‖w x - u t x‖ * ‖b t x‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [norm_smul]
        calc ‖fderiv ℝ (fun y ↦ φ (t, y)) x‖ * (‖β (w x) - β (u t x)‖ * ‖b t x‖)
            ≤ Cdx * (C * ‖w x - u t x‖ * ‖b t x‖) :=
              mul_le_mul (hCdx (t, x))
                (mul_le_mul_of_nonneg_right (hβ_lip _ _) (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (le_trans (norm_nonneg _) (hCdx (t, x)))
          _ = Cdx * C * (‖w x - u t x‖ * ‖b t x‖) := by ring)
    have h_t3 : ‖divb t x * φ (t, x) * ((w x - u t x) * deriv β (w x) +
          u t x * (deriv β (w x) - deriv β (u t x)) - (β (w x) - β (u t x)))‖ ≤
        (eLpNorm (divb t) ⊤ volume).toReal * Cφ *
          (2 * C * ‖w x - u t x‖ + ‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul (mul_le_mul hdx (hCφ (t, x)) (norm_nonneg _) ENNReal.toReal_nonneg) ?_
        (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (le_trans (norm_nonneg _) (hCφ (t, x))))
      calc ‖(w x - u t x) * deriv β (w x) + u t x * (deriv β (w x) - deriv β (u t x)) -
              (β (w x) - β (u t x))‖
          ≤ ‖(w x - u t x) * deriv β (w x)‖ + ‖u t x * (deriv β (w x) - deriv β (u t x))‖ +
              ‖β (w x) - β (u t x)‖ :=
            (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ ‖w x - u t x‖ * C + ‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖ +
              C * ‖w x - u t x‖ := by
            rw [norm_mul, norm_mul]
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using hC (w x)) (norm_nonneg _)) le_rfl) (hβ_lip _ _)
        _ = 2 * C * ‖w x - u t x‖ + ‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖ := by ring
    calc ‖_‖ ≤ ‖(β (w x) - β (u t x)) * deriv (fun s ↦ φ (s, x)) t‖ +
            ‖fderiv ℝ (fun y ↦ φ (t, y)) x ((β (w x) - β (u t x)) • b t x)‖ +
            ‖divb t x * φ (t, x) * ((w x - u t x) * deriv β (w x) +
              u t x * (deriv β (w x) - deriv β (u t x)) - (β (w x) - β (u t x)))‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ C * Cdt * ‖w x - u t x‖ + Cdx * C * (‖w x - u t x‖ * ‖b t x‖) +
            (eLpNorm (divb t) ⊤ volume).toReal * Cφ *
              (2 * C * ‖w x - u t x‖ + ‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖) :=
          add_le_add (add_le_add h_t1 h_t2) h_t3
      _ = _ := by ring
  have hi_a : IntegrableOn (fun x ↦
      (C * Cdt + (eLpNorm (divb t) ⊤ volume).toReal * Cφ * (2 * C)) * ‖w x - u t x‖) K volume :=
    hw_sub_int.const_mul _
  have hi_b : IntegrableOn (fun x ↦ Cdx * C * (‖w x - u t x‖ * ‖b t x‖)) K volume :=
    h1_int.const_mul _
  have hi_c : IntegrableOn (fun x ↦
      (eLpNorm (divb t) ⊤ volume).toReal * Cφ * (‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖))
      K volume := h2_int.const_mul _
  have hi_ab : IntegrableOn (fun x ↦
      (C * Cdt + (eLpNorm (divb t) ⊤ volume).toReal * Cφ * (2 * C)) * ‖w x - u t x‖ +
        Cdx * C * (‖w x - u t x‖ * ‖b t x‖)) K volume := hi_a.add hi_b
  calc ‖∫ x in K, _‖
      ≤ ∫ x in K, ‖_‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K,
          ((C * Cdt + (eLpNorm (divb t) ⊤ volume).toReal * Cφ * (2 * C)) * ‖w x - u t x‖ +
            (Cdx * C) * (‖w x - u t x‖ * ‖b t x‖) +
            ((eLpNorm (divb t) ⊤ volume).toReal * Cφ) *
              (‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖)) :=
        integral_mono_ae ((hint_n n).sub hint_u).norm (hi_ab.add hi_c) h_pt
    _ = (C * Cdt + (eLpNorm (divb t) ⊤ volume).toReal * Cφ * (2 * C)) *
            (∫ x in K, ‖w x - u t x‖) +
          (Cdx * C) * (∫ x in K, ‖w x - u t x‖ * ‖b t x‖) +
          ((eLpNorm (divb t) ⊤ volume).toReal * Cφ) *
            (∫ x in K, ‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖) := by
        rw [integral_add hi_ab hi_c, integral_add hi_a hi_b,
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ (C * Cdt + (eLpNorm (divb t) ⊤ volume).toReal * Cφ * (2 * C)) *
            (∫⁻ x in K, ‖w x - u t x‖ₑ).toReal +
          (Cdx * C * (eLpNorm (b t) p (volume.restrict K)).toReal) *
            (eLpNorm (w - u t) p' volume).toReal +
          ((eLpNorm (divb t) ⊤ volume).toReal * Cφ) *
            (∫ x in K, ‖u t x‖ * ‖deriv β (w x) - deriv β (u t x)‖) := by
        have h_eq_L1 : ∫ x in K, ‖w x - u t x‖ = (∫⁻ x in K, ‖w x - u t x‖ₑ).toReal :=
          integral_norm_eq_lintegral_eNorm
            (hw_meas.sub (hu_meas.comp measurable_prodMk_left)).aestronglyMeasurable
        rw [h_eq_L1]
        have h_mul2 : Cdx * C * ∫ x in K, ‖w x - u t x‖ * ‖b t x‖ ≤
            Cdx * C * (eLpNorm (b t) p (volume.restrict K)).toReal *
              (eLpNorm (w - u t) p' volume).toReal := by
          calc Cdx * C * ∫ x in K, ‖w x - u t x‖ * ‖b t x‖
              ≤ Cdx * C * ((eLpNorm (w - u t) p' volume).toReal *
                  (eLpNorm (b t) p (volume.restrict K)).toReal) :=
                mul_le_mul_of_nonneg_left h1_le
                  (mul_nonneg (le_trans (norm_nonneg _) (hCdx (t, 0))) hC0)
            _ = Cdx * C * (eLpNorm (b t) p (volume.restrict K)).toReal *
                  (eLpNorm (w - u t) p' volume).toReal := by ring
        linarith

/-- **DiPerna–Lions Renormalization Theorem for the Continuity Equation**:
every bounded-in-time $L^{p'}$ weak solution of $\partial_t u + \mathrm{div}_x(b u) = 0$ with
$W^{1, p}_{\mathrm{loc}}$ velocity field $(b, Db)$ and $\mathrm{div}_x b \in L^1((0, T); L^\infty)$
satisfies the distributional renormalized continuity equation for every admissible $C^1$
renormalizer $\beta$. -/
theorem satisfies_renorm_continuity_of_weak {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
          (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
            (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q)
      (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
    (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
          (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
            (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q)) = 0 := by
  refine ⟨integrableOn_renorm_cont_integrand hpp' hb_meas hDb_meas hb_lp hdiv_lp hu_meas hu_bdd
    hβ_c1 hβ_bd φ hφ, ?_⟩
  set K : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport.image continuous_snd
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioo.prod MeasurableSet.univ)
      (prod_mono le_rfl (subset_univ K)) fun q ⟨hq, hqK⟩ ↦ by
        obtain ⟨h0, h1, h2⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
          fun h ↦ hqK ⟨hq.1, ⟨q, h, rfl⟩⟩
        simp [h0, h1, h2]]
  have hlhs : Tendsto (fun n : ℕ ↦
      ∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ
        (fun t x ↦ mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x) q)
      atTop
      (𝓝 (∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ u q)) := by
    by_cases htop : p' = ⊤
    · subst htop
      exact tendsto_lhs_renorm_top hpp' hb_meas hDb_meas hb_lp hdiv_lp hu_meas hu_bdd hβ_c1 hφ
    · exact tendsto_lhs_renorm_lp hpp' htop hb_meas hDb_meas hb_lp hdiv_lp hu_meas hu_bdd
        hβ_c1 hβ_bd hφ
  have hrhs : Tendsto (fun n : ℕ ↦
      -∫ q in Set.Ioo 0 T ×ˢ K,
        deriv β (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u q.1) q.2) *
          contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
            (b q.1) (Db q.1) (u q.1) q.2 * φ q)
      atTop (𝓝 0) := by
    obtain ⟨Cβ', hCβ'0, hCβ'_ae⟩ := ae_bound_deriv_beta_uε hu_meas hu_bdd hβ_c1 hβ_bd
    obtain ⟨Cφ, _, _, _, _, _, hCφ, _, _⟩ := exists_bounds_smoothCompactTest hφ
    obtain ⟨_, _, hgood⟩ := ae_good_slice hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
      hb_weak hdiv_lp hu_bdd
    have hcomm_lim := tendsto_integral_norm_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas
      (hgood.mono fun _ ht ↦ ht.2.2.2.2.2.1) hb_lp hDb_lp hu_meas hu_bdd hK
    have hrhs0 : Tendsto (fun n : ℕ ↦
        ∫ q in Set.Ioo 0 T ×ˢ K,
          deriv β (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u q.1) q.2) *
            contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              (b q.1) (Db q.1) (u q.1) q.2 * φ q)
        atTop (𝓝 0) := by
      have hcomm_scaled : Tendsto (fun n : ℕ ↦
          ∫ q in Set.Ioo 0 T ×ˢ K,
            Cβ' * Cφ * ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              (b q.1) (Db q.1) (u q.1) q.2‖) atTop (𝓝 0) := by
        have hc := hcomm_lim.const_mul (Cβ' * Cφ)
        rw [mul_zero] at hc
        exact hc.congr fun n ↦ (integral_const_mul _ _).symm
      refine squeeze_zero_norm ?_ hcomm_scaled
      intro n
      have hint_R := integrableOn_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas
        (hgood.mono fun _ ht ↦ ht.2.2.2.2.2.1) hDb_lp hu_meas hu_bdd hK
        (mollifierScale_pos n) (mollifierScale_le_one n)
      have hCβ'_K := ae_mono (Measure.restrict_mono (prod_mono le_rfl (subset_univ K)) le_rfl)
        (hCβ'_ae (mollifierScale n) (mollifierScale_pos n))
      calc ‖∫ q in Set.Ioo 0 T ×ˢ K,
              deriv β (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u q.1) q.2) *
                contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
                  (b q.1) (Db q.1) (u q.1) q.2 * φ q‖
          ≤ ∫ q in Set.Ioo 0 T ×ˢ K,
              ‖deriv β (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u q.1) q.2) *
                contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
                  (b q.1) (Db q.1) (u q.1) q.2 * φ q‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ q in Set.Ioo 0 T ×ˢ K,
              Cβ' * Cφ * ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
                (b q.1) (Db q.1) (u q.1) q.2‖ := by
            refine integral_mono_ae ?_ (hint_R.norm.const_mul _) ?_
            · refine (hint_R.norm.const_mul (Cβ' * Cφ)).mono'
                ((((hβ_c1.continuous_deriv le_rfl).measurable.comp
                  (measurable_mollifySpace_spacetime hu_meas (mollifierScale n)
                    (mollifierScale_pos n))).aestronglyMeasurable.mul
                  hint_R.aestronglyMeasurable).mul
                  hφ.contDiff.continuous.aestronglyMeasurable).norm ?_
              filter_upwards [hCβ'_K] with q hq
              rw [norm_norm, norm_mul, norm_mul]
              calc ‖deriv β _‖ * ‖contFriedrichsCommutator _ _ _ _ _ _‖ * ‖φ q‖
                  ≤ Cβ' * ‖contFriedrichsCommutator _ _ _ _ _ _‖ * Cφ :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (hCφ q)
                      (norm_nonneg _) (mul_nonneg hCβ'0 (norm_nonneg _))
                _ = Cβ' * Cφ * ‖contFriedrichsCommutator _ _ _ _ _ _‖ := by ring
            · filter_upwards [hCβ'_K] with q hq
              rw [norm_mul, norm_mul]
              calc ‖deriv β _‖ * ‖contFriedrichsCommutator _ _ _ _ _ _‖ * ‖φ q‖
                  ≤ Cβ' * ‖contFriedrichsCommutator _ _ _ _ _ _‖ * Cφ :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (hCφ q)
                      (norm_nonneg _) (mul_nonneg hCβ'0 (norm_nonneg _))
                _ = Cβ' * Cφ * ‖contFriedrichsCommutator _ _ _ _ _ _‖ := by ring
    simpa only [neg_zero] using hrhs0.neg
  have heq : ∀ n : ℕ,
      (∫ q in Set.Ioo 0 T ×ˢ K, renormContIntegrand b Db β φ
        (fun t x ↦ mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x) q) =
      -∫ q in Set.Ioo 0 T ×ˢ K,
        deriv β (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u q.1) q.2) *
          contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
            (b q.1) (Db q.1) (u q.1) q.2 * φ q := fun n ↦
    mollified_renorm_continuity_identity hT hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
      hb_weak hdiv_lp hu_meas hu_bdd hu_weak hβ_c1 hβ_bd hφ
      (mollifierScale_pos n) (mollifierScale_le_one n)
  exact tendsto_nhds_unique (hlhs.congr fun n ↦ heq n) hrhs

end RenormalizationTheorem

end MeasureTheory.ContinuityTransportProof
