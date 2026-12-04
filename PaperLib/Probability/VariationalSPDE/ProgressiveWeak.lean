module

public import PaperLib.Probability.VariationalSPDE.ReflexiveCompactness
public import PaperLib.Probability.VariationalSPDE.CylindricalStop
public import PaperLib.Probability.VariationalSPDE.CylindricalIto
public import PaperLib.Probability.VariationalSPDE.ItoEnergy

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Progressive-Preserving Weak Compactness and Hilbert Semimartingale `S^2` Upgrade

Provides foundational weak-compactness and semimartingale moment tools shared by the
finite-dimensional Galerkin SDE construction (`GalerkinSde`), the Krylov–Rozovskii variational
Itô formula (`VariationalIto`), and the variational SPDE existence proof (`VariationalExistence`):

1. `ProbabilityTheory.exists_subseq_tendsto_weak_bochner_prog` and
   `ProbabilityTheory.exists_subseq_tendsto_weak_bochner_dual_prog`: extract a **strongly
   progressive** weak limit converging against every ambient product test field in
   `L^q(prodAmbMeasure P T; E*)`, using Mazur's lemma (`Convex.mem_of_tendsto_weak`) on the
   closed convex subspace of progressively measurable `Lp` classes.
2. `ProbabilityTheory.hasContinuousSupMoment_of_hilbert_semimartingale`: upgrades any continuous
   strongly progressive Hilbert-space semimartingale with an integrable drift-pairing upper bound
   to `HasContinuousSupMoment ℱ P T 2` with an explicit quantitative BDG bound via stopping at
   `firstHitTime` and Fatou's lemma.
3. `ProbabilityTheory.tendsto_integral_setIntegral_inner_of_weak` and
   `ProbabilityTheory.ae_eq_of_forall_setIntegral_eq_real`: weak convergence of time-integrated
   Bochner drifts and a.e. equality from matching set integrals.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### Section 1: Ambient-product weak compactness preserving strong progressivity -/

section ProgressiveWeakCompactness

private lemma ennreal_holderConjugate_of_real_pw {p q : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by rw [hq]; exact div_pos hp_pos (by linarith)
  have hsum : p⁻¹ + q⁻¹ = 1 := by rw [hq]; field_simp; ring
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le)
    (inv_nonneg.mpr hq_pos.le), hsum, ENNReal.ofReal_one]

private lemma isClosed_progSubspace_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {pE : ℝ≥0∞} [Fact (1 ≤ pE)] (hpE_ne0 : pE ≠ 0) :
    IsClosed { f : Lp ℝ pE (prodAmbMeasure P T) |
      ∃ g : Set.Iic T × Ω → ℝ, StronglyMeasurable[progMeasurableSpace ℱ T] g ∧
        (f : Set.Iic T × Ω → ℝ) =ᵐ[prodAmbMeasure P T] g } := by
  let μa := prodAmbMeasure P T
  rw [← isSeqClosed_iff_isClosed]
  intro fn f hfn hlim
  choose gn hgn_sm hgn_ae using hfn
  have h_eLp : Tendsto
      (fun n ↦ eLpNorm ((fn n : Set.Iic T × Ω → ℝ) - (f : Set.Iic T × Ω → ℝ)) pE μa)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖fn n - f‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim
    have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (fn n - f))]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (fn n) f)
  have htm : TendstoInMeasure μa (fun n ↦ (fn n : Set.Iic T × Ω → ℝ)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hpE_ne0 h_eLp
  obtain ⟨ns, _, hns_ae⟩ := htm.exists_seq_tendsto_ae
  let g_pos : Set.Iic T × Ω → ℝ≥0∞ := fun q ↦
    limsup (fun k ↦ ENNReal.ofReal (max (gn (ns k) q) 0)) atTop
  let g_neg : Set.Iic T × Ω → ℝ≥0∞ := fun q ↦
    limsup (fun k ↦ ENNReal.ofReal (max (-gn (ns k) q) 0)) atTop
  let g : Set.Iic T × Ω → ℝ := fun q ↦ (g_pos q).toReal - (g_neg q).toReal
  have hg_pos_m : @Measurable (Set.Iic T × Ω) ℝ≥0∞ (progMeasurableSpace ℱ T) _ g_pos :=
    Measurable.limsup fun k ↦ ENNReal.measurable_ofReal.comp
      ((hgn_sm (ns k)).measurable.max measurable_const)
  have hg_neg_m : @Measurable (Set.Iic T × Ω) ℝ≥0∞ (progMeasurableSpace ℱ T) _ g_neg :=
    Measurable.limsup fun k ↦ ENNReal.measurable_ofReal.comp
      ((hgn_sm (ns k)).measurable.neg.max measurable_const)
  have hg_sm : StronglyMeasurable[progMeasurableSpace ℱ T] g :=
    (hg_pos_m.ennreal_toReal.sub hg_neg_m.ennreal_toReal).stronglyMeasurable
  refine ⟨g, hg_sm, ?_⟩
  have hgn_all : ∀ᵐ q ∂μa, ∀ k, (fn (ns k) : Set.Iic T × Ω → ℝ) q = gn (ns k) q :=
    ae_all_iff.mpr fun k ↦ hgn_ae (ns k)
  filter_upwards [hns_ae, hgn_all] with q hq hq_eq
  have hlim_g : Tendsto (fun k ↦ gn (ns k) q) atTop (𝓝 ((f : Set.Iic T × Ω → ℝ) q)) :=
    hq.congr fun k ↦ hq_eq k
  have hpos_lim : Tendsto (fun k ↦ ENNReal.ofReal (max (gn (ns k) q) 0)) atTop
      (𝓝 (ENNReal.ofReal (max ((f : Set.Iic T × Ω → ℝ) q) 0))) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_id.max continuous_const)).continuousAt.tendsto.comp hlim_g
  have hneg_lim : Tendsto (fun k ↦ ENNReal.ofReal (max (-gn (ns k) q) 0)) atTop
      (𝓝 (ENNReal.ofReal (max (-((f : Set.Iic T × Ω → ℝ) q)) 0))) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_neg.max continuous_const)).continuousAt.tendsto.comp hlim_g
  have hgp : g_pos q = ENNReal.ofReal (max ((f : Set.Iic T × Ω → ℝ) q) 0) :=
    hpos_lim.limsup_eq
  have hgn : g_neg q = ENNReal.ofReal (max (-((f : Set.Iic T × Ω → ℝ) q)) 0) :=
    hneg_lim.limsup_eq
  dsimp only [g]
  rw [hgp, hgn, ENNReal.toReal_ofReal (le_max_right _ _),
    ENNReal.toReal_ofReal (le_max_right _ _)]
  rcases le_total ((f : Set.Iic T × Ω → ℝ) q) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
  · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring

private lemma convex_progSubspace_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {pE : ℝ≥0∞} :
    Convex ℝ { f : Lp ℝ pE (prodAmbMeasure P T) |
      ∃ g : Set.Iic T × Ω → ℝ, StronglyMeasurable[progMeasurableSpace ℱ T] g ∧
        (f : Set.Iic T × Ω → ℝ) =ᵐ[prodAmbMeasure P T] g } := by
  rintro f₁ ⟨g₁, hg₁, hae₁⟩ f₂ ⟨g₂, hg₂, hae₂⟩ a b _ _ _
  refine ⟨fun q ↦ a * g₁ q + b * g₂ q, (hg₁.const_mul a).add (hg₂.const_mul b), ?_⟩
  filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂,
    hae₁, hae₂] with q hadd hs1 hs2 h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2 ⊢
  rw [hadd, hs1, hs2, h1, h2]

/-- Two real-valued integrable functions with equal integrals on every measurable set are equal
almost everywhere. -/
theorem ae_eq_of_forall_setIntegral_eq_real {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (heq : ∀ S : Set α, MeasurableSet S → ∫ x in S, f x ∂μ = ∫ x in S, g x ∂μ) :
    f =ᵐ[μ] g := by
  have hle : ∀ (u v : α → ℝ), Integrable u μ → Integrable v μ →
      (∀ S, MeasurableSet S → ∫ x in S, u x ∂μ ≤ ∫ x in S, v x ∂μ) → u ≤ᵐ[μ] v := by
    intro u v hu hv hS_le
    have hdiff : Integrable (fun x ↦ v x - u x) μ := hv.sub hu
    let m : α → ℝ := hdiff.aestronglyMeasurable.mk (fun x ↦ v x - u x)
    let A : Set α := {x | m x < 0}
    have hA : MeasurableSet A :=
      hdiff.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurableSet_Iio
    have hge0 : 0 ≤ ∫ x in A, (v x - u x) ∂μ := by
      rw [integral_sub hv.integrableOn hu.integrableOn]
      linarith [hS_le A hA]
    have hmk : (fun x ↦ v x - u x) =ᵐ[μ] m := hdiff.aestronglyMeasurable.ae_eq_mk
    have hneg_eq : ∫ x in A, (v x - u x) ∂μ = ∫ x in A, m x ∂μ :=
      setIntegral_congr_ae hA (hmk.mono fun _ hx _ ↦ hx)
    have hnonpos : ∫ x in A, m x ∂μ ≤ 0 := setIntegral_nonpos hA fun _ hx ↦ le_of_lt hx
    have hzero : ∫ x in A, (-m x) ∂μ = 0 := by rw [integral_neg]; linarith
    have hnn : ∀ᵐ x ∂(μ.restrict A), 0 ≤ -m x :=
      (ae_restrict_mem hA).mono fun _ hx ↦ neg_nonneg.mpr (le_of_lt hx)
    have h0_ae := (integral_eq_zero_iff_of_nonneg_ae hnn
      (hdiff.congr hmk).integrableOn.neg).mp hzero
    have hA_null : μ A = 0 := by
      have hf0 : ∀ᵐ x ∂(μ.restrict A), False := by
        filter_upwards [ae_restrict_mem hA, h0_ae] with x hx1 hx2
        dsimp only [Pi.zero_apply] at hx2
        linarith [show m x < 0 from hx1]
      rw [ae_restrict_iff' hA] at hf0
      have hsub : A ⊆ {x | ¬ (x ∈ A → False)} := fun _ hx h ↦ h hx
      exact measure_mono_null hsub (ae_iff.mp hf0)
    have hcompl : ∀ᵐ x ∂μ, x ∉ A := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hA_null
    filter_upwards [hmk, hcompl] with x hx hnx
    have hge : 0 ≤ m x := not_lt.mp hnx
    linarith
  filter_upwards [hle f g hf hg (fun S hS ↦ (heq S hS).le),
    hle g f hg hf (fun S hS ↦ (heq S hS).ge)] with _ h1 h2
  exact le_antisymm h1 h2

/-- Convert an `L^p([0, T] × Ω; E)` strongly progressive process (specified via iterated
`P`-expectation of `[0, T]` time integrals) into `MemLp` on both `progMeasure ℱ P T` and
`prodAmbMeasure P T`. -/
theorem memLp_prog_and_amb_of_iterated_rpow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {p : ℝ} (hp_pos : 0 < p) {u : ℝ≥0 → Ω → E}
    (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P) :
    @MemLp _ E (progMeasurableSpace ℱ T) _ _ (fun q : Set.Iic T × Ω ↦ u q.1.1 q.2)
        (ENNReal.ofReal p) (progMeasure ℱ P T) ∧
      MemLp (fun q : Set.Iic T × Ω ↦ u q.1.1 q.2) (ENNReal.ofReal p) (prodAmbMeasure P T) := by
  have he := eLpNorm_progMeasure_rpow hp_pos hu_prog hu_ae hu_int
  have hlp_p : @MemLp _ E (progMeasurableSpace ℱ T) _ _ (fun q : Set.Iic T × Ω ↦ u q.1.1 q.2)
      (ENNReal.ofReal p) (progMeasure ℱ P T) :=
    memLp_iff.mpr (he ▸ ENNReal.ofReal_lt_top)
  exact ⟨hlp_p, memLp_of_memLp_trim (progMeasurableSpace_le ℱ T) hlp_p⟩

/-- **Ambient-product weak compactness preserving strong progressivity**: for a separable reflexive
real Banach space `E` and `1 < p < ∞`, any `L^p([0, T] × Ω; E)`-bounded sequence of strongly
progressive processes admits a subsequence converging weakly against **every** ambient product
test field `ψ ∈ L^q(prodAmbMeasure P T; E*)` to a **strongly progressive** limit `u_lim`. -/
theorem exists_subseq_tendsto_weak_bochner_prog {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {p : ℝ} (hp : 1 < p) {M : ℝ} (hM_nn : 0 ≤ M)
    {u : ℕ → ℝ≥0 → Ω → E}
    (hu_prog : ∀ n, IsStronglyProgressiveOn ℱ T (u n))
    (hu_ae : ∀ n, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u n s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : ∀ n, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u n s.toNNReal ω‖ ^ p) P)
    (hu_bd : ∀ n, ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u n s.toNNReal ω‖ ^ p) ∂P ≤ M ^ p) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℝ≥0 → Ω → E), StrictMono φ ∧
      IsStronglyProgressiveOn ℱ T u_lim ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u_lim s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u_lim s.toNNReal ω‖ ^ p) P ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u_lim s.toNNReal ω‖ ^ p) ∂P ≤ M ^ p) ∧
      ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ E),
        MemLp ψ (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T) →
        Tendsto (fun n ↦ ∫ q, ψ q (u (φ n) q.1.1 q.2) ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ q, ψ q (u_lim q.1.1 q.2) ∂(prodAmbMeasure P T))) := by
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  let μp : @Measure (Set.Iic T × Ω) (progMeasurableSpace ℱ T) := progMeasure ℱ P T
  let _ : @IsFiniteMeasure _ (progMeasurableSpace ℱ T) μp := isFiniteMeasure_progMeasure ℱ P T
  have hp_pos : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq_gt : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hpE_gt : 1 < pE := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hqE_gt : 1 < qE := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq_gt
  let _ : Fact (1 ≤ pE) := ⟨hpE_gt.le⟩
  let _ : Fact (1 ≤ qE) := ⟨hqE_gt.le⟩
  let hconj_pq : pE.HolderConjugate qE := ennreal_holderConjugate_of_real_pw hp rfl
  let _ : qE.HolderConjugate pE := hconj_pq.symm
  let U : ℕ → Set.Iic T × Ω → E := fun n r ↦ u n r.1.1 r.2
  have hU_prog : ∀ n, StronglyMeasurable[progMeasurableSpace ℱ T] (U n) :=
    fun n ↦ (hu_prog n).stronglyMeasurable_prog
  have hU_amb : ∀ n, StronglyMeasurable (U n) :=
    fun n ↦ (hU_prog n).mono (progMeasurableSpace_le ℱ T)
  have hU_bd_prog : ∀ n,
      @eLpNorm _ E _ _ (progMeasurableSpace ℱ T) (U n) pE μp ≤ ENNReal.ofReal M := by
    intro n
    rw [eLpNorm_progMeasure_rpow hp_pos (hu_prog n) (hu_ae n) (hu_int n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnn : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u n s.toNNReal ω‖ ^ p) ∂P :=
      integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    calc (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u n s.toNNReal ω‖ ^ p) ∂P) ^ p⁻¹
        ≤ (M ^ p) ^ p⁻¹ := Real.rpow_le_rpow hnn (hu_bd n) (inv_nonneg.mpr hp_pos.le)
      _ = M := by
          rw [← Real.rpow_mul hM_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  have hU_bd_amb : ∀ n, eLpNorm (U n) pE μa ≤ ENNReal.ofReal M := fun n ↦ by
    have htr := eLpNorm_trim (progMeasurableSpace_le ℱ T) (hU_prog n) (p := pE) (μ := μa)
    exact htr.symm.le.trans (hU_bd_prog n)
  obtain ⟨φ₁, f_prog, hφ₁, hf_prog_sm, hf_prog_bd, hf_prog_weak⟩ :=
    @exists_subseq_tendsto_weak_bochner (Set.Iic T × Ω) E (progMeasurableSpace ℱ T) μp
      (isFiniteMeasure_progMeasure ℱ P T) _ _ _ hrefl p hp M hM_nn U hU_prog hU_bd_prog
  obtain ⟨φ₂, f_amb, hφ₂, hf_amb_sm, hf_amb_bd, hf_amb_weak⟩ :=
    exists_subseq_tendsto_weak_bochner (μ := μa) hrefl hp hM_nn
      (fun n ↦ hU_amb (φ₁ n)) (fun n ↦ hU_bd_amb (φ₁ n))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hf_prog_lp_p : @MemLp _ E (progMeasurableSpace ℱ T) _ _ f_prog pE μp :=
    memLp_iff.mpr (hf_prog_bd.trans_lt ENNReal.ofReal_lt_top)
  have hf_amb_eq_prog : f_amb =ᵐ[μa] f_prog := by
    let _ : TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
      separableSpace_strongDual_of_reflexive hrefl
    let d : ℕ → StrongDual ℝ E := TopologicalSpace.denseSeq (StrongDual ℝ E)
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq (StrongDual ℝ E)
    have hcomp_lp : ∀ (ψ₀ : StrongDual ℝ E) (v : Set.Iic T × Ω → E),
        MemLp v pE μa → MemLp (fun r ↦ ψ₀ (v r)) pE μa := fun ψ₀ v hv ↦
      (hv.norm.const_mul ‖ψ₀‖).mono'
        (ψ₀.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ ψ₀.le_opNorm (v r))
    have hU_lp_a : ∀ n, MemLp (U n) pE μa := fun n ↦
      memLp_iff.mpr ((hU_bd_amb n).trans_lt ENNReal.ofReal_lt_top)
    have hf_amb_lp : MemLp f_amb pE μa :=
      memLp_iff.mpr (hf_amb_bd.trans_lt ENNReal.ofReal_lt_top)
    have hdj_eq : ∀ j : ℕ, (fun r ↦ d j (f_amb r)) =ᵐ[μa] (fun r ↦ d j (f_prog r)) := by
      intro j
      let hn : ℕ → Lp ℝ pE μa := fun n ↦
        (hcomp_lp (d j) (U (φ n)) (hU_lp_a (φ n))).toLp (fun r ↦ d j (U (φ n) r))
      let hamb : Lp ℝ pE μa := (hcomp_lp (d j) f_amb hf_amb_lp).toLp (fun r ↦ d j (f_amb r))
      have hweak_j : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ pE μa) (hn n)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ pE μa) hamb)) := by
        rw [tendsto_toWeakSpace_iff_forall_dual]
        intro Λ
        obtain ⟨g, rfl⟩ := MeasureTheory.Lp.toDual_surjective (𝕜 := ℝ) (μ := μa)
          (p := qE) (q := pE) hpE_gt ENNReal.ofReal_ne_top Λ
        let ψg : Set.Iic T × Ω → StrongDual ℝ E := fun r ↦ (g : Set.Iic T × Ω → ℝ) r • d j
        have hψg_lp : MemLp ψg qE μa := by
          have hg_lp : MemLp (g : Set.Iic T × Ω → ℝ) qE μa := Lp.memLp g
          exact (hg_lp.norm.mul_const ‖d j‖).mono'
            (hg_lp.aestronglyMeasurable.smul_const (d j))
            (Eventually.of_forall fun r ↦ by dsimp only [ψg]; rw [norm_smul])
        have hconv := hf_amb_weak ψg hψg_lp
        have hlhs : ∀ n, MeasureTheory.Lp.toDual ℝ μa qE pE g (hn n) =
            ∫ r, ψg r (U (φ n) r) ∂μa := fun n ↦ by
          rw [MeasureTheory.Lp.toDual_apply]
          refine integral_congr_ae ((MemLp.coeFn_toLp
            (hcomp_lp (d j) (U (φ n)) (hU_lp_a (φ n)))).mono fun r hr ↦ ?_)
          dsimp only [hn, ψg] at hr ⊢
          rw [hr, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hrhs : MeasureTheory.Lp.toDual ℝ μa qE pE g hamb =
            ∫ r, ψg r (f_amb r) ∂μa := by
          rw [MeasureTheory.Lp.toDual_apply]
          refine integral_congr_ae ((MemLp.coeFn_toLp
            (hcomp_lp (d j) f_amb hf_amb_lp)).mono fun r hr ↦ ?_)
          dsimp only [hamb, ψg] at hr ⊢
          rw [hr, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        simpa only [φ, Function.comp_apply, hlhs, hrhs] using hconv
      have hmem_K : ∀ n, hn n ∈ { f : Lp ℝ pE μa |
          ∃ g : Set.Iic T × Ω → ℝ, StronglyMeasurable[progMeasurableSpace ℱ T] g ∧
            (f : Set.Iic T × Ω → ℝ) =ᵐ[μa] g } := fun n ↦
        ⟨fun r ↦ d j (U (φ n) r), (d j).continuous.comp_stronglyMeasurable (hU_prog (φ n)),
          MemLp.coeFn_toLp (hcomp_lp (d j) (U (φ n)) (hU_lp_a (φ n)))⟩
      have hamb_K := (convex_progSubspace_lp (ℱ := ℱ) (P := P) (T := T)
        (pE := pE)).mem_of_tendsto_weak (isClosed_progSubspace_lp (ℱ := ℱ) (P := P) (T := T)
          (pE := pE) (ENNReal.ofReal_pos.mpr hp_pos).ne') hmem_K hweak_j
      rcases hamb_K with ⟨gj, hgj_sm, hgj_ae⟩
      have hdj_amb_gj : (fun r ↦ d j (f_amb r)) =ᵐ[μa] gj :=
        (MemLp.coeFn_toLp (hcomp_lp (d j) f_amb hf_amb_lp)).symm.trans hgj_ae
      have hgj_int_a : Integrable gj μa :=
        ((hcomp_lp (d j) f_amb hf_amb_lp).integrable hpE_gt.le).congr hdj_amb_gj
      have hμp_eq : μp = μa.trim (progMeasurableSpace_le ℱ T) := rfl
      have hgj_int_p : Integrable[progMeasurableSpace ℱ T] gj μp := by
        refine ⟨hgj_sm.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, hμp_eq, lintegral_trim (progMeasurableSpace_le ℱ T) hgj_sm.eNorm]
        exact hgj_int_a.2
      have hfp_sm : StronglyMeasurable[progMeasurableSpace ℱ T] (fun r ↦ d j (f_prog r)) :=
        (d j).continuous.comp_stronglyMeasurable hf_prog_sm
      have hfp_int_p : Integrable[progMeasurableSpace ℱ T] (fun r ↦ d j (f_prog r)) μp := by
        have hlp : @MemLp _ ℝ (progMeasurableSpace ℱ T) _ _ (fun r ↦ d j (f_prog r)) pE μp :=
          (hf_prog_lp_p.norm.const_mul ‖d j‖).mono' hfp_sm.aestronglyMeasurable
            (Eventually.of_forall fun r ↦ (d j).le_opNorm (f_prog r))
        exact hlp.integrable hpE_gt.le
      have hset_eq : ∀ S : Set (Set.Iic T × Ω), MeasurableSet[progMeasurableSpace ℱ T] S →
          ∫ r in S, gj r ∂μp = ∫ r in S, d j (f_prog r) ∂μp := by
        intro S hS
        let ψS : Set.Iic T × Ω → StrongDual ℝ E := S.indicator (fun _ ↦ d j)
        have hψS_sm : StronglyMeasurable[progMeasurableSpace ℱ T] ψS :=
          stronglyMeasurable_const.indicator hS
        have hψS_lp_p : @MemLp _ (StrongDual ℝ E) (progMeasurableSpace ℱ T) _ _ ψS qE μp :=
          (memLp_top_of_bound hψS_sm.aestronglyMeasurable ‖d j‖
            (Eventually.of_forall fun r ↦ by
              by_cases hr : r ∈ S <;> simp [ψS, hr])).mono_exponent le_top
        have hψS_lp_a : MemLp ψS qE μa :=
          memLp_of_memLp_trim (progMeasurableSpace_le ℱ T) hψS_lp_p
        have hlim_a := hf_amb_weak ψS hψS_lp_a
        have hlim_p := (hf_prog_weak ψS hψS_lp_p).comp hφ₂.tendsto_atTop
        have hterm_eq : ∀ n, ∫ r, ψS r (U (φ n) r) ∂μa = ∫ r, ψS r (U (φ n) r) ∂μp := fun n ↦ by
          have hsm_n : StronglyMeasurable[progMeasurableSpace ℱ T]
              (fun r ↦ ψS r (U (φ n) r)) := by
            have h1 : (fun r ↦ ψS r (U (φ n) r)) = S.indicator (fun r ↦ d j (U (φ n) r)) := by
              ext r; by_cases hr : r ∈ S <;> simp [ψS, hr]
            rw [h1]
            exact ((d j).continuous.comp_stronglyMeasurable (hU_prog (φ n))).indicator hS
          rw [hμp_eq]
          exact integral_trim (progMeasurableSpace_le ℱ T) hsm_n
        have hlim_eq : ∫ r, ψS r (f_amb r) ∂μa = ∫ r, ψS r (f_prog r) ∂μp :=
          tendsto_nhds_unique (hlim_a.congr hterm_eq) hlim_p
        have hL : ∫ r in S, gj r ∂μp = ∫ r, ψS r (f_amb r) ∂μa := by
          rw [← integral_indicator hS, hμp_eq,
            ← integral_trim (progMeasurableSpace_le ℱ T) (hgj_sm.indicator hS)]
          refine integral_congr_ae (hdj_amb_gj.mono fun r hr ↦ ?_)
          by_cases h : r ∈ S <;> simp [ψS, h, hr]
        have hR : ∫ r in S, d j (f_prog r) ∂μp = ∫ r, ψS r (f_prog r) ∂μp := by
          rw [← integral_indicator hS]
          refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
          by_cases h : r ∈ S <;> simp [ψS, h]
        rw [hL, hR, hlim_eq]
      have hgj_eq_fp : gj =ᵐ[μp] fun r ↦ d j (f_prog r) :=
        @ae_eq_of_forall_setIntegral_eq_real (Set.Iic T × Ω) (progMeasurableSpace ℱ T) μp
          gj (fun r ↦ d j (f_prog r)) hgj_int_p hfp_int_p hset_eq
      exact hdj_amb_gj.trans (ae_of_ae_trim (progMeasurableSpace_le ℱ T) hgj_eq_fp)
    have hall : ∀ᵐ r ∂μa, ∀ j : ℕ, d j (f_amb r) = d j (f_prog r) := ae_all_iff.mpr hdj_eq
    filter_upwards [hall] with r hr
    by_contra hne
    obtain ⟨ψ₀, _, hψ₀⟩ := exists_dual_vector'' ℝ (f_amb r - f_prog r)
    have hpos : 0 < ‖f_amb r - f_prog r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd ψ₀ (1 / 2 : ℝ) (by norm_num)
    rw [dist_eq_norm] at hj
    have hdj0 : d j (f_amb r - f_prog r) = 0 := by rw [map_sub, hr j, sub_self]
    have hval : ‖f_amb r - f_prog r‖ = |(ψ₀ - d j) (f_amb r - f_prog r)| := by
      rw [FunLike.coe_sub, Pi.sub_apply, hdj0, sub_zero, hψ₀]
      simp only [RCLike.ofReal_real_eq_id, id_eq, abs_of_pos hpos]
    have hle : |(ψ₀ - d j) (f_amb r - f_prog r)| ≤ (1 / 2 : ℝ) * ‖f_amb r - f_prog r‖ := by
      have h1 : ‖(ψ₀ - d j) (f_amb r - f_prog r)‖ ≤ ‖ψ₀ - d j‖ * ‖f_amb r - f_prog r‖ :=
        (ψ₀ - d j).le_opNorm (f_amb r - f_prog r)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hj.le (norm_nonneg _))
    linarith
  let u_lim : ℝ≥0 → Ω → E := fun t ω ↦ if h : t ≤ T then f_prog (⟨t, h⟩, ω) else 0
  have hu_lim_prog : IsStronglyProgressiveOn ℱ T u_lim :=
    isStronglyProgressiveOn_of_stronglyMeasurable_prog hf_prog_sm
  have hpair := integrable_of_memLp_progMeasure hp_pos hf_prog_sm hf_prog_lp_p
  have hu_lim_eq : (fun r : Set.Iic T × Ω ↦ u_lim r.1.1 r.2) = f_prog := by
    ext r; exact dite_eq_left (Set.mem_Iic.mp r.1.2)
  have hu_lim_bd : ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u_lim s.toNNReal ω‖ ^ p) ∂P ≤ M ^ p := by
    have he := eLpNorm_progMeasure_rpow hp_pos hu_lim_prog hpair.1 hpair.2
    rw [hu_lim_eq] at he
    have hnn : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u_lim s.toNNReal ω‖ ^ p) ∂P :=
      integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hrpow : (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u_lim s.toNNReal ω‖ ^ p) ∂P) ^ p⁻¹ ≤ M := by
      rw [he] at hf_prog_bd
      exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hf_prog_bd
    calc ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u_lim s.toNNReal ω‖ ^ p) ∂P
        = ((∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u_lim s.toNNReal ω‖ ^ p) ∂P) ^ p⁻¹) ^ p := by
          rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      _ ≤ M ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hrpow hp_pos.le
  refine ⟨φ, u_lim, hφ, hu_lim_prog, hpair.1, hpair.2, hu_lim_bd, fun ψ hψ ↦ ?_⟩
  have hlim := hf_amb_weak ψ hψ
  have heq : ∫ r, ψ r (f_amb r) ∂μa = ∫ r, ψ r (u_lim r.1.1 r.2) ∂μa := by
    refine integral_congr_ae (hf_amb_eq_prog.mono fun r hr ↦ ?_)
    dsimp only
    have hr' : f_prog r = u_lim r.1.1 r.2 := (congr_fun hu_lim_eq r).symm
    rw [hr, hr']
  simpa only [φ, Function.comp_apply, U, heq] using hlim

/-- Dual specialization of `exists_subseq_tendsto_weak_bochner_prog`: extracts a strongly
progressive weak limit `η_lim ∈ L^q([0, T] × Ω; V*)` converging weakly against all ambient
product test fields `v ∈ L^p(prodAmbMeasure P T; V)`. -/
theorem exists_subseq_tendsto_weak_bochner_dual_prog {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {p : ℝ} (hp : 1 < p) {M : ℝ} (hM_nn : 0 ≤ M)
    {η : ℕ → ℝ≥0 → Ω → StrongDual ℝ V}
    (hη_prog : ∀ n, IsStronglyProgressiveOn ℱ T (η n))
    (hη_ae : ∀ n, ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖η n s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : ∀ n, Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η n s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hη_bd : ∀ n, ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η n s.toNNReal ω‖ ^ (p / (p - 1))) ∂P ≤
      M ^ (p / (p - 1))) :
    ∃ (φ : ℕ → ℕ) (η_lim : ℝ≥0 → Ω → StrongDual ℝ V), StrictMono φ ∧
      IsStronglyProgressiveOn ℱ T η_lim ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖η_lim s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η_lim s.toNNReal ω‖ ^ (p / (p - 1))) P ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η_lim s.toNNReal ω‖ ^ (p / (p - 1))) ∂P ≤
        M ^ (p / (p - 1))) ∧
      ∀ (v : Set.Iic T × Ω → V),
        MemLp v (ENNReal.ofReal p) (prodAmbMeasure P T) →
        Tendsto (fun n ↦ ∫ q, η (φ n) q.1.1 q.2 (v q) ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ q, η_lim q.1.1 q.2 (v q) ∂(prodAmbMeasure P T))) := by
  let _ : TopologicalSpace.SeparableSpace (StrongDual ℝ V) :=
    separableSpace_strongDual_of_reflexive hrefl
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hq_conj : (p / (p - 1)) / (p / (p - 1) - 1) = p := by field_simp; ring
  have hdual_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ V)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl
  obtain ⟨φ, η_lim, hφ, hprog, hae, hint, hbd, hweak⟩ :=
    exists_subseq_tendsto_weak_bochner_prog hdual_refl hq hM_nn hη_prog hη_ae hη_int hη_bd
  refine ⟨φ, η_lim, hφ, hprog, hae, hint, hbd, fun v hv ↦ ?_⟩
  let J : V →L[ℝ] StrongDual ℝ (StrongDual ℝ V) := NormedSpace.inclusionInDoubleDual ℝ V
  have hJv : MemLp (fun r ↦ J (v r))
      (ENNReal.ofReal ((p / (p - 1)) / (p / (p - 1) - 1))) (prodAmbMeasure P T) := by
    rw [hq_conj]
    exact (hv.norm.const_mul ‖J‖).mono'
      (J.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ J.le_opNorm (v r))
  simpa only [J, NormedSpace.dual_def] using hweak (fun r ↦ J (v r)) hJv

/-- Weak convergence of time-integrated Bochner drifts against bounded `Ω`-measurable test
vectors: if `b n ⇀ b_lim` weakly against ambient `L^p(prodAmbMeasure P T; H'*)` test fields,
then for every `t ≤ T` and every `Y ∈ L^p(P; H')`,
`E[⟪∫_0^t b n, Y⟫] → E[⟪∫_0^t b_lim, Y⟫]`. -/
theorem tendsto_integral_setIntegral_inner_of_weak {Ω H' : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {p : ℝ} (hp : 1 < p)
    {b : ℕ → ℝ≥0 → Ω → H'} {b_lim : ℝ≥0 → Ω → H'}
    (hb_ae : ∀ n, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b n s.toNNReal ω) (Icc (0 : ℝ) T))
    (hbl_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b_lim s.toNNReal ω) (Icc (0 : ℝ) T))
    (hb_sm : ∀ n, StronglyMeasurable (fun q : Set.Iic T × Ω ↦ b n q.1.1 q.2))
    (hbl_sm : StronglyMeasurable (fun q : Set.Iic T × Ω ↦ b_lim q.1.1 q.2))
    (hb_lp : ∀ n, MemLp (fun q : Set.Iic T × Ω ↦ b n q.1.1 q.2)
      (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T))
    (hbl_lp : MemLp (fun q : Set.Iic T × Ω ↦ b_lim q.1.1 q.2)
      (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T))
    (hweak : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ H'),
      MemLp ψ (ENNReal.ofReal p) (prodAmbMeasure P T) →
      Tendsto (fun n ↦ ∫ q, ψ q (b n q.1.1 q.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, ψ q (b_lim q.1.1 q.2) ∂(prodAmbMeasure P T))))
    {t : ℝ≥0} (ht : t ≤ T) {Y : Ω → H'} (hY_lp : MemLp Y (ENNReal.ofReal p) P) :
    Tendsto (fun n ↦ ∫ ω, ⟪∫ s in Icc (0 : ℝ) t, b n s.toNNReal ω, Y ω⟫_ℝ ∂P) atTop
      (𝓝 (∫ ω, ⟪∫ s in Icc (0 : ℝ) t, b_lim s.toNNReal ω, Y ω⟫_ℝ ∂P)) := by
  let μa := prodAmbMeasure P T
  have hp_pos : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq_gt : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hconj : pE.HolderConjugate qE := ennreal_holderConjugate_of_real_pw hp rfl
  let _ : Fact (1 ≤ pE) := ⟨by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_le_ofReal_iff hp_pos.le).mpr hp.le⟩
  let A : Set (Set.Iic T × Ω) := {r | r.1.1 ≤ t}
  have hA : MeasurableSet A :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_Iic
  let ψ : Set.Iic T × Ω → StrongDual ℝ H' :=
    A.indicator fun r ↦ innerSL ℝ (Y r.2)
  have hmap_snd : Measure.map Prod.snd μa = volume (Icc (0 : ℝ) T) • P := by
    ext s hs
    dsimp only [μa]
    rw [prodAmbMeasure_eq_map P T, Measure.map_apply measurable_snd hs,
      Measure.map_apply ((measurable_toIic T).prodMap measurable_id) (measurable_snd hs)]
    have hpre : Prod.map (toIic T) id ⁻¹' (Prod.snd ⁻¹' s) = univ ×ˢ s := by
      ext ⟨_, _⟩; simp
    rw [hpre, Measure.prod_prod, Measure.restrict_apply_univ, smul_apply, smul_eq_mul]
  have hqmp : QuasiMeasurePreserving Prod.snd μa P := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [hmap_snd]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hψ_lp : MemLp ψ pE μa := by
    have hinner_sm : AEStronglyMeasurable
        (fun r : Set.Iic T × Ω ↦ innerSL ℝ (Y r.2)) μa :=
      ((innerSL ℝ : H' →L[ℝ] StrongDual ℝ H').continuous.comp_aestronglyMeasurable
        hY_lp.aestronglyMeasurable).comp_quasiMeasurePreserving hqmp
    have hY_prod : MemLp (fun r : Set.Iic T × Ω ↦ innerSL ℝ (Y r.2)) pE μa := by
      refine memLp_iff.mpr ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top hinner_sm]
      have hrew : (∫⁻ r, ‖innerSL ℝ (Y r.2)‖ₑ ^ pE.toReal ∂μa) ≤
          volume (Icc (0 : ℝ) T) * ∫⁻ ω, ‖Y ω‖ₑ ^ pE.toReal ∂P := by
        have hle_pt : ∀ r : Set.Iic T × Ω,
            ‖innerSL ℝ (Y r.2)‖ₑ ^ pE.toReal ≤ ‖Y r.2‖ₑ ^ pE.toReal := fun r ↦ by
          refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
            rw [innerSL_apply_apply, Real.norm_eq_abs]
            exact abs_real_inner_le_norm (Y r.2) x)
        refine (lintegral_mono hle_pt).trans_eq ?_
        have hmeas_y : AEMeasurable (fun r : Set.Iic T × Ω ↦ ‖Y r.2‖ₑ ^ pE.toReal) μa :=
          (hY_lp.aestronglyMeasurable.eNorm.pow_const pE.toReal).comp_quasiMeasurePreserving hqmp
        dsimp only [μa] at hmeas_y ⊢
        rw [prodAmbMeasure_eq_map P T] at hmeas_y ⊢
        rw [lintegral_map' hmeas_y
          ((measurable_toIic T).prodMap measurable_id).aemeasurable]
        have hconst : (fun z : ℝ × Ω ↦ ‖Y (Prod.map (toIic T) id z).2‖ₑ ^ pE.toReal) =
            fun z : ℝ × Ω ↦ ‖Y z.2‖ₑ ^ pE.toReal := rfl
        rw [hconst, lintegral_prod_symm _
          (hY_lp.aestronglyMeasurable.eNorm.pow_const pE.toReal).comp_snd]
        simp only [lintegral_const, Measure.restrict_apply_univ]
        rw [lintegral_mul_const'' _ (hY_lp.aestronglyMeasurable.eNorm.pow_const pE.toReal),
          mul_comm]
      refine (ENNReal.rpow_le_rpow hrew (by positivity)).trans_lt ?_
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      refine ENNReal.mul_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) ?_
      have hYlt := hY_lp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top hY_lp.aestronglyMeasurable] at hYlt
      have hrp : 0 < 1 / pE.toReal := by
        rw [ENNReal.toReal_ofReal hp_pos.le]; positivity
      by_contra htop
      rw [htop, ENNReal.top_rpow_of_pos hrp] at hYlt
      exact lt_irrefl ∞ hYlt
    exact hY_prod.indicator hA.nullMeasurableSet
  have hrewrite : ∀ (f : ℝ≥0 → Ω → H'),
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Icc (0 : ℝ) T)) →
      StronglyMeasurable (fun r : Set.Iic T × Ω ↦ f r.1.1 r.2) →
      MemLp (fun r : Set.Iic T × Ω ↦ f r.1.1 r.2) qE μa →
      ∫ r, ψ r (f r.1.1 r.2) ∂μa =
        ∫ ω, ⟪∫ s in Icc (0 : ℝ) t, f s.toNNReal ω, Y ω⟫_ℝ ∂P := by
    intro f hf_ae hf_sm hf_lp
    have hpair_sm : AEStronglyMeasurable (fun r : Set.Iic T × Ω ↦ ψ r (f r.1.1 r.2)) μa := by
      have heq : (fun r : Set.Iic T × Ω ↦ ψ r (f r.1.1 r.2)) =
          A.indicator (fun r ↦ ⟪Y r.2, f r.1.1 r.2⟫_ℝ) := by
        ext r; by_cases hr : r ∈ A <;> simp [ψ, hr, innerSL_apply_apply]
      rw [heq]
      exact ((hY_lp.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).inner
        hf_sm.aestronglyMeasurable).indicator hA
    have hpair_int : Integrable (fun r : Set.Iic T × Ω ↦ ψ r (f r.1.1 r.2)) μa :=
      (hψ_lp.norm.integrable_mul hf_lp.norm).mono' hpair_sm
        (Eventually.of_forall fun r ↦ (ψ r).le_opNorm (f r.1.1 r.2))
    dsimp only [μa] at hpair_int hpair_sm ⊢
    rw [integral_prodAmbMeasure hpair_sm]
    have hprod_int : Integrable (fun z : ℝ × Ω ↦ ψ (toIic T z.1, z.2) (f (toIic T z.1).1 z.2))
        ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
      rw [prodAmbMeasure_eq_map P T] at hpair_int hpair_sm
      exact (integrable_map_measure hpair_sm
        ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hpair_int
    rw [integral_prod_symm _ hprod_int]
    refine integral_congr_ae (hf_ae.mono fun ω hω ↦ ?_)
    dsimp only
    have hcongr : ∀ s ∈ Icc (0 : ℝ) T,
        ψ (toIic T s, ω) (f (toIic T s).1 ω) =
          (Icc (0 : ℝ) t).indicator (fun s : ℝ ↦ ⟪f s.toNNReal ω, Y ω⟫_ℝ) s := by
      intro s hs
      have hto : (toIic T s).1 = s.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      have hmem : (toIic T s, ω) ∈ A ↔ s ∈ Icc (0 : ℝ) t := by
        simp only [A, mem_ofPred_eq, hto, mem_Icc]
        exact ⟨fun h ↦ ⟨hs.1, (Real.coe_toNNReal s hs.1) ▸ NNReal.coe_le_coe.mpr h⟩,
          fun h ↦ Real.toNNReal_le_iff_le_coe.mpr h.2⟩
      by_cases h : s ∈ Icc (0 : ℝ) t
      · rw [Set.indicator_of_mem h]
        dsimp only [ψ]
        rw [Set.indicator_of_mem (hmem.mpr h), hto, innerSL_apply_apply, real_inner_comm]
      · rw [Set.indicator_of_notMem h]
        dsimp only [ψ]
        rw [Set.indicator_of_notMem (mt hmem.mp h), zero_apply]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))]
    have hsub : IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Icc (0 : ℝ) t) :=
      hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
    have hcomm := (innerSL ℝ (Y ω)).integral_comp_comm hsub
    simp only [innerSL_apply_apply] at hcomm
    rw [real_inner_comm (Y ω) (∫ s in Icc (0 : ℝ) t, f s.toNNReal ω), ← hcomm]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ real_inner_comm _ _
  have hconv := hweak ψ hψ_lp
  have h1 : ∀ n, ∫ q, ψ q (b n q.1.1 q.2) ∂(prodAmbMeasure P T) =
      ∫ ω, ⟪∫ s in Icc (0 : ℝ) t, b n s.toNNReal ω, Y ω⟫_ℝ ∂P :=
    fun n ↦ hrewrite (b n) (hb_ae n) (hb_sm n) (hb_lp n)
  have h2 : ∫ q, ψ q (b_lim q.1.1 q.2) ∂(prodAmbMeasure P T) =
      ∫ ω, ⟪∫ s in Icc (0 : ℝ) t, b_lim s.toNNReal ω, Y ω⟫_ℝ ∂P :=
    hrewrite b_lim hbl_ae hbl_sm hbl_lp
  simpa only [h1, h2] using hconv

end ProgressiveWeakCompactness

/-! ### Section 2: Hilbert-space semimartingale `S^2` upgrade -/

section SemimartingaleS2Upgrade

private lemma sSup_norm_image_Iic_nonneg_pw {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (f : ℝ≥0 → E) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma stronglyMeasurable_eval_of_progressive_pw {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance
      (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      measurable_const
  have hsm : StronglyMeasurable (fun s : ℝ ↦ f (min s.toNNReal T) ω) :=
    (hf T le_rfl).comp_measurable hφ
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

private lemma setIntegral_Icc_min_eq_pw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t τ : ℝ≥0} :
    ∫ s in Icc (0 : ℝ) (min t τ : ℝ≥0), g s =
      ∫ s in Icc (0 : ℝ) t, (if s.toNNReal ≤ τ then g s else 0) := by
  have hsub : Icc (0 : ℝ) (min t τ : ℝ≥0) ⊆ Icc (0 : ℝ) t :=
    Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_left t τ))
  have hcongr : ∀ s ∈ Icc (0 : ℝ) t,
      (if s.toNNReal ≤ τ then g s else 0) =
        (Icc (0 : ℝ) (min t τ : ℝ≥0)).indicator g s := by
    intro s hs
    have hiff : s.toNNReal ≤ τ ↔ s ∈ Icc (0 : ℝ) (min t τ : ℝ≥0) := by
      constructor
      · intro hle
        refine ⟨hs.1, ?_⟩
        rw [NNReal.coe_min]
        exact le_min hs.2 ((Real.coe_toNNReal s hs.1) ▸ NNReal.coe_le_coe.mpr hle)
      · intro hm
        exact Real.toNNReal_le_iff_le_coe.mpr
          (hm.2.trans (NNReal.coe_le_coe.mpr (min_le_right t τ)))
    by_cases h : s.toNNReal ≤ τ
    · simp only [h, ↓reduceIte, Set.indicator_of_mem (hiff.mp h)]
    · simp only [h, ↓reduceIte, Set.indicator_of_notMem (mt hiff.mpr h)]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr,
    setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]

/-- **Hilbert-space semimartingale `S^2` upgrade**: if `X` is a continuous strongly progressive
Hilbert-space semimartingale `X_t = ξ + ∫_0^t b_s ds + I_t` with `ξ ∈ L^2(ℱ 0; H')` and an
integrable nonnegative upper bound `g ∈ L^1(P)` on `∫_0^t ⟪b_s, X_s⟫ ds` for all `t ≤ T`, then
`HasContinuousSupMoment ℱ P T 2 X` holds with the explicit quantitative bound
`E[sup_{t ≤ T} ‖X_t‖^2] ≤ 2 E[‖ξ‖^2] + 4 E[g] + 326 E[∫_0^T ‖Φ_s‖_HS^2 ds]`. -/
theorem hasContinuousSupMoment_of_hilbert_semimartingale {Ω κ U H' : Type*}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {ξ : Ω → H'} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {X b : ℝ≥0 → Ω → H'} (hX_prog : IsStronglyProgressiveOn ℱ T X)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) (Iic T))
    (hb_prog : IsStronglyProgressiveOn ℱ T b)
    (hb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T))
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H')} {I : ℝ≥0 → Ω → H'}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hrep : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = ξ ω + (∫ s in Icc (0 : ℝ) t, b s.toNNReal ω) + I t ω)
    {g : Ω → ℝ} (hg_nn : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P)
    (hdrift_le : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ∫ s in Icc (0 : ℝ) t, ⟪b s.toNNReal ω, X s.toNNReal ω⟫_ℝ ≤ g ω) :
    HasContinuousSupMoment ℱ P T 2 X ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 ∂P ≤
        2 * (∫ ω, ‖ξ ω‖ ^ 2 ∂P) + 4 * (∫ ω, g ω ∂P) +
          326 * (∫ ω, (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ := hξ_meas
  have hX_adapt : ∀ s ≤ T, StronglyMeasurable[ℱ s] (X s) := fun s hs ↦
    (hX_prog s hs).comp_measurable
      ((measurable_const (a := (⟨s, le_rfl⟩ : Iic s))).prodMk measurable_id)
  have hX0_ae : ∀ᵐ ω ∂P, X 0 ω = ξ ω := hrep.mono fun ω hω ↦ by
    have h0 := hω 0 zero_le
    rw [NNReal.coe_zero, Icc_self, Measure.restrict_eq_zero.mpr Real.volume_singleton,
      integral_zero_measure, add_zero, hI.eval_zero ω, add_zero] at h0
    exact h0
  let C_bd : ℝ := 2 * (∫ ω, ‖ξ ω‖ ^ 2 ∂P) + 4 * (∫ ω, g ω ∂P) +
    326 * (∫ ω, (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)
  have hC_nn : 0 ≤ C_bd := by
    have h1 : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ ω, g ω ∂P := integral_nonneg_of_ae hg_nn
    have h3 : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
      integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    dsimp only [C_bd]; positivity
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)
  have hS_meas : Measurable S :=
    measurable_sSup_norm_image_Iic (fun s hs ↦ (hX_adapt s hs).mono (ℱ.le s)) hX_cont
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ sSup_norm_image_Iic_nonneg_pw _
  have hstep : ∀ k : ℕ, ∃ (Sk : Ω → ℝ), Measurable Sk ∧ (∀ ω, 0 ≤ Sk ω) ∧
      Integrable (fun ω ↦ (Sk ω) ^ 2) P ∧
      (∀ ω, S ω < (k + 1 : ℝ) → Sk ω = S ω) ∧
      ∫ ω, (Sk ω) ^ 2 ∂P ≤ C_bd := by
    intro k
    let R : ℝ := (k + 1 : ℝ)
    have hR_pos : 0 < R := by positivity
    let τ : Ω → ℝ≥0 := firstHitTime T R X
    have hτ_le : ∀ ω, τ ω ≤ T := fun ω ↦ firstHitTime_le T R X ω
    have hτ_stop : ∀ s ≤ T, MeasurableSet[ℱ s] {ω | τ ω ≤ s} := fun s hs ↦
      measurableSet_firstHitTime_le hs R hX_adapt hX_cont
    let Xk : ℝ≥0 → Ω → H' := fun t ω ↦ X (min t (τ ω)) ω
    have hXk_cont : ∀ ω, ContinuousOn (fun t ↦ Xk t ω) (Iic T) := fun ω ↦
      (hX_cont ω).comp (continuous_id.min continuous_const).continuousOn
        fun t _ ↦ (min_le_right t (τ ω)).trans (hτ_le ω)
    have hXk_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Xk t) := fun t ht ↦ by
      have hmin_meas : @Measurable Ω (Iic t) (ℱ t) _
          (fun ω ↦ ⟨min t (τ ω), min_le_left _ _⟩) := by
        refine Measurable.subtype_mk ?_
        refine measurable_of_Iic fun r ↦ ?_
        by_cases hrt : t ≤ r
        · have heq : {ω | min t (τ ω) ≤ r} = univ :=
            eq_univ_of_forall fun ω ↦ (min_le_left t (τ ω)).trans hrt
          rw [show (fun ω ↦ min t (τ ω)) ⁻¹' Iic r = {ω | min t (τ ω) ≤ r} from rfl, heq]
          exact MeasurableSet.univ
        · have hlt : r < t := not_le.mp hrt
          have heq : (fun ω ↦ min t (τ ω)) ⁻¹' Iic r = {ω | τ ω ≤ r} := by
            ext ω; simp only [mem_preimage, mem_Iic, mem_ofPred_eq, min_le_iff]
            exact ⟨fun h ↦ h.resolve_left hrt, Or.inr⟩
          rw [heq]
          exact ℱ.mono hlt.le _ (hτ_stop r (hlt.le.trans ht))
      exact (hX_prog t ht).comp_measurable (hmin_meas.prodMk measurable_id)
    have hXk_norm_le : ∀ ω, ∀ t ≤ T, ‖Xk t ω‖ ≤ R + ‖X 0 ω‖ := by
      intro ω t _
      by_cases h0 : 0 < τ ω
      · exact (norm_le_of_le_firstHitTime_of_pos (hX_cont ω) h0 (min_le_right t (τ ω))).trans
          (by linarith [norm_nonneg (X 0 ω)])
      · have hτ0 : τ ω = 0 := le_antisymm (not_lt.mp h0) zero_le
        dsimp only [Xk]
        rw [hτ0, min_eq_right zero_le]
        linarith
    let Sk : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Xk t ω‖) '' Iic T)
    have hSk_meas : Measurable Sk :=
      measurable_sSup_norm_image_Iic (fun s hs ↦ (hXk_adapt s hs).mono (ℱ.le s)) hXk_cont
    have hSk_nn : ∀ ω, 0 ≤ Sk ω := fun ω ↦ sSup_norm_image_Iic_nonneg_pw _
    have hSk_le_ae : ∀ᵐ ω ∂P, ‖Sk ω‖ ≤ R + ‖ξ ω‖ := by
      filter_upwards [hX0_ae] with ω h0
      rw [Real.norm_of_nonneg (hSk_nn ω)]
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact (hXk_norm_le ω t ht).trans_eq (by rw [h0])
    have hSk_lp : MemLp Sk 2 P :=
      ((memLp_const R).add hξ_lp.norm).mono' hSk_meas.aestronglyMeasurable hSk_le_ae
    have hXk_hcs : HasContinuousSupMoment ℱ P T 2 Xk := ⟨hXk_adapt, hXk_cont, hSk_lp⟩
    let Φk : ℝ≥0 → Ω → (U →L[ℝ] H') := fun s ω ↦ if s ≤ τ ω then Φ s ω else 0
    let Ik : ℝ≥0 → Ω → H' := fun t ω ↦ I (min t (τ ω)) ω
    have hIk : IsCylindricalHSWienerIntegral ℱ P β e T Φk Ik :=
      hI.stopped hβ hτ_le hτ_stop
    let bk : ℝ≥0 → Ω → H' := fun s ω ↦ if s ≤ τ ω then b s ω else 0
    have hbk_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ bk s.toNNReal ω) (Icc (0 : ℝ) T) := by
      filter_upwards [hb_ae] with ω hbω
      have hsm : AEStronglyMeasurable (fun s : ℝ ↦ bk s.toNNReal ω)
          (volume.restrict (Icc (0 : ℝ) T)) :=
        stronglyMeasurable_eval_of_progressive_pw
          (isStronglyProgressiveOn_indicator_le_stop hb_prog hτ_stop) ω
      refine hbω.norm.mono' hsm (Eventually.of_forall fun s ↦ ?_)
      by_cases h : s.toNNReal ≤ τ ω <;> simp [bk, h]
    have hXk_rep : ∀ᵐ ω ∂P, ∀ t ≤ T,
        Xk t ω = Xk 0 ω + (∫ s in Icc (0 : ℝ) t, bk s.toNNReal ω) + Ik t ω := by
      filter_upwards [hrep, hX0_ae] with ω hω h0 t ht
      have hmin_le : min t (τ ω) ≤ T := (min_le_left t (τ ω)).trans ht
      have heq := hω (min t (τ ω)) hmin_le
      dsimp only [Xk, Ik, bk]
      rw [min_eq_left zero_le, h0, heq, setIntegral_Icc_min_eq_pw]
    obtain ⟨Mk, hMk⟩ := hβ.exists_isCylindricalInnerIntegral e T hXk_hcs hIk.isStronglyProgressiveOn
      (fun _ hr ↦ hIk.isHilbertSchmidt hr) hIk.ae_integrableOn_hilbertSchmidtNorm_sq
      hIk.integrable_integral_hilbertSchmidtNorm_sq
    have hito := ito_norm_sq_hilbert hβ hXk_hcs hbk_ae hIk hMk hXk_rep
    let MkSup : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T)
    let Q : Ω → ℝ := fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
    let Qk : Ω → ℝ := fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φk s.toNNReal ω).hilbertSchmidtNorm ^ 2
    have hQk_le : ∀ᵐ ω ∂P, Qk ω ≤ Q ω := by
      filter_upwards [hIk.ae_integrableOn_hilbertSchmidtNorm_sq,
        hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω h1 h2
      refine setIntegral_mono_on h1 h2 measurableSet_Icc fun s _ ↦ ?_
      by_cases h : s.toNNReal ≤ τ ω <;> simp [Φk, h, sq_nonneg]
    have hSk_sq_le : ∀ᵐ ω ∂P, (Sk ω) ^ 2 ≤ ‖ξ ω‖ ^ 2 + (2 * g ω + Q ω) + 2 * MkSup ω := by
      filter_upwards [hito, hX0_ae, hdrift_le, hI.ae_integrableOn_hilbertSchmidtNorm_sq,
        hIk.ae_integrableOn_hilbertSchmidtNorm_sq, hQk_le] with
        ω hitoω h0 hdrvω hQω hQkω hQkQ
      have hbd_t : ∀ t ≤ T, ‖Xk t ω‖ ^ 2 ≤ ‖ξ ω‖ ^ 2 + (2 * g ω + Q ω) + 2 * MkSup ω := by
        intro t ht
        have hi := hitoω t ht
        have hXk0 : Xk 0 ω = ξ ω := by dsimp only [Xk]; rw [min_eq_left zero_le, h0]
        have hdrv_eq : ∫ s in Icc (0 : ℝ) t, ⟪bk s.toNNReal ω, Xk s.toNNReal ω⟫_ℝ =
            ∫ s in Icc (0 : ℝ) (min t (τ ω) : ℝ≥0), ⟪b s.toNNReal ω, X s.toNNReal ω⟫_ℝ := by
          rw [setIntegral_Icc_min_eq_pw]
          refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
          by_cases hs : s.toNNReal ≤ τ ω
          · simp only [bk, Xk, hs, ↓reduceIte, min_eq_left hs]
          · simp only [bk, hs, ↓reduceIte, inner_zero_left]
        have hdrv_le_t : ∫ s in Icc (0 : ℝ) t, ⟪bk s.toNNReal ω, Xk s.toNNReal ω⟫_ℝ ≤ g ω := by
          rw [hdrv_eq]
          exact hdrvω (min t (τ ω)) ((min_le_left t (τ ω)).trans ht)
        have hQt_le : ∫ s in Icc (0 : ℝ) t, (Φk s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤ Q ω :=
          (setIntegral_mono_set hQkω (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Icc_subset_Icc_right (by exact_mod_cast ht)))).trans hQkQ
        have hMk_le : Mk t ω ≤ MkSup ω :=
          (le_abs_self _).trans (abs_le_sSup_image_Iic ht
            (hMk.hasContinuousSupMoment.continuousOn_path ω))
        rw [hXk0] at hi
        linarith
      have hRhs_nn : 0 ≤ ‖ξ ω‖ ^ 2 + (2 * g ω + Q ω) + 2 * MkSup ω :=
        (sq_nonneg ‖Xk 0 ω‖).trans (hbd_t 0 zero_le)
      have hSk_le_sqrt : Sk ω ≤ Real.sqrt (‖ξ ω‖ ^ 2 + (2 * g ω + Q ω) + 2 * MkSup ω) := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact Real.le_sqrt_of_sq_le (hbd_t t ht)
      simpa only [Real.sq_sqrt hRhs_nn] using
        pow_le_pow_left₀ (hSk_nn ω) hSk_le_sqrt 2
    have hSk_sq_int : Integrable (fun ω ↦ (Sk ω) ^ 2) P := hSk_lp.integrable_sq
    have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P := hξ_lp.norm.integrable_sq
    have hQ_int : Integrable Q P := hI.integrable_integral_hilbertSchmidtNorm_sq
    have hMkSup_int : Integrable MkSup P := by
      have h := hMk.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl
      simpa only [MkSup, Real.norm_eq_abs] using h
    have h2gQ_int : Integrable (fun ω ↦ 2 * g ω + Q ω) P :=
      (hg_int.const_mul 2).fun_add hQ_int
    have hbase_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2 + (2 * g ω + Q ω)) P :=
      hξ_sq_int.fun_add h2gQ_int
    have hint_le : ∫ ω, (Sk ω) ^ 2 ∂P ≤ (∫ ω, ‖ξ ω‖ ^ 2 ∂P) +
        (∫ ω, (2 * g ω + Q ω) ∂P) + 2 * ∫ ω, MkSup ω ∂P := by
      have hrhs_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2 + (2 * g ω + Q ω) + 2 * MkSup ω) P :=
        hbase_int.fun_add (hMkSup_int.const_mul 2)
      have hmono := integral_mono_ae hSk_sq_int hrhs_int hSk_sq_le
      rw [integral_add hbase_int (hMkSup_int.const_mul 2),
        integral_add hξ_sq_int h2gQ_int, integral_const_mul] at hmono
      exact hmono
    have hbdg := hMk.integral_sSup_abs_le_bdg hβ
    have hbdg_Q : ∫ ω, Sk ω * Real.sqrt (Qk ω) ∂P ≤
        ∫ ω, Real.sqrt ((Sk ω) ^ 2 * Q ω) ∂P := by
      have h1 : Integrable (fun ω ↦ Sk ω * Real.sqrt (Qk ω)) P :=
        integrable_sSup_mul_sqrt_hs hXk_hcs hIk.integrable_integral_hilbertSchmidtNorm_sq
      have h2 : Integrable (fun ω ↦ Real.sqrt ((Sk ω) ^ 2 * Q ω)) P :=
        integrable_sqrt_mul_of_nonneg hSk_sq_int hQ_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      refine integral_mono_ae h1 h2 ?_
      filter_upwards [hQk_le] with ω hle
      rw [Real.sqrt_mul (sq_nonneg (Sk ω)), Real.sqrt_sq (hSk_nn ω)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (hSk_nn ω)
    have hbdg_comb : ∫ ω, (Sk ω) ^ 2 ∂P ≤ (∫ ω, ‖ξ ω‖ ^ 2 ∂P) +
        (∫ ω, (2 * g ω + Q ω) ∂P) + 18 * ∫ ω, Real.sqrt ((Sk ω) ^ 2 * Q ω) ∂P := by
      have h1 : ∫ ω, MkSup ω ∂P ≤ 9 * ∫ ω, Real.sqrt ((Sk ω) ^ 2 * Q ω) ∂P :=
        hbdg.trans (mul_le_mul_of_nonneg_left hbdg_Q (by norm_num))
      linarith
    have habs := (integral_le_two_mul_add_sq_mul_of_bdg hSk_sq_int hξ_sq_int
      h2gQ_int hQ_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 18) hbdg_comb).2.2.2
    rw [integral_add (hg_int.const_mul 2) hQ_int, integral_const_mul] at habs
    refine ⟨Sk, hSk_meas, hSk_nn, hSk_sq_int, fun ω hlt ↦ ?_, by dsimp only [C_bd, Q]; linarith⟩
    have hτT : τ ω = T := firstHitTime_eq_of_sSup_lt (hX_cont ω) hlt
    have heq : (fun t : ℝ≥0 ↦ ‖Xk t ω‖) '' Iic T = (fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T := by
      ext y; constructor <;> rintro ⟨t, ht, rfl⟩ <;>
        exact ⟨t, ht, by dsimp only [Xk]; rw [hτT, min_eq_left (Set.mem_Iic.mp ht)]⟩
    dsimp only [Sk, S]; rw [heq]
  choose Sk hSk_meas hSk_nn hSk_int hSk_eq hSk_bd using hstep
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((S ω) ^ 2) ∂P ≤ ENNReal.ofReal C_bd := by
    have hliminf : ∀ ω, ENNReal.ofReal ((S ω) ^ 2) =
        liminf (fun k ↦ ENNReal.ofReal ((Sk k ω) ^ 2)) atTop := by
      intro ω
      obtain ⟨N, hN⟩ := exists_nat_gt (S ω)
      have hev : (fun k ↦ ENNReal.ofReal ((Sk k ω) ^ 2)) =ᶠ[atTop]
          fun _ ↦ ENNReal.ofReal ((S ω) ^ 2) := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hlt : S ω < (k + 1 : ℝ) := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
        rw [hSk_eq k ω hlt]
      exact (tendsto_const_nhds.congr' hev.symm).liminf_eq.symm
    calc ∫⁻ ω, ENNReal.ofReal ((S ω) ^ 2) ∂P
        = ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal ((Sk k ω) ^ 2)) atTop ∂P :=
          lintegral_congr hliminf
      _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal ((Sk k ω) ^ 2) ∂P) atTop :=
          lintegral_liminf_le fun k ↦ (ENNReal.measurable_ofReal.comp ((hSk_meas k).pow_const 2))
      _ ≤ ENNReal.ofReal C_bd := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ ?_).frequently
          rw [← ofReal_integral_eq_lintegral_ofReal (hSk_int k)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hSk_bd k)
  have hS_sq_int : Integrable (fun ω ↦ (S ω) ^ 2) P := by
    refine ⟨(hS_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ω ↦ ‖(S ω) ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal ((S ω) ^ 2) := by
      ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hS_lp : MemLp S 2 P :=
    (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mpr hS_sq_int
  have hS_bd : ∫ ω, (S ω) ^ 2 ∂P ≤ C_bd := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
      ofReal_integral_eq_lintegral_ofReal hS_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hfatou
  exact ⟨⟨hX_adapt, hX_cont, hS_lp⟩, hS_bd⟩

end SemimartingaleS2Upgrade

end ProbabilityTheory
