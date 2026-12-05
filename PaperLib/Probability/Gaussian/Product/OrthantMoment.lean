module

public import PaperLib.Probability.Gaussian.Product.OrthantDependence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Multivariate Survival-Function Product Moment Inequalities and Separation Witnesses

This module proves distribution-free product moment inequalities for nonnegative and negative real
exponents under positive and strong positive upper and lower orthant dependence, together with
three-variable Boolean separation witnesses:

1. **Nonnegative-Exponent Product Moment Inequalities (PUOD & SPUOD)**: Nonnegative real power
   stability (`PaperLib.ProbabilityTheory.IsPosUpperOrthantDep.rpow`,
   `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep.rpow`), weak product moment inequalities
   in `ℝ≥0∞` (with zero integrability assumptions) and in `ℝ` (requiring only integrability of the
   joint product), and strong partitioned product moment inequalities under
   `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep`.
2. **Negative-Exponent Product Moment Inequalities (PLOD & SPLOD on `(0, ∞)`)**: Inversion
   duality between lower orthant dependence on `(0, ∞)^ι` and upper orthant dependence of negative
   powers `Y i ω ^ (-n i)` (`0 < n i`) for almost-everywhere strictly positive random variables,
   yielding weak and partitioned negative-moment inequalities and automatic integrability of
   marginal and partial negative-power products from joint product integrability.
3. **Separation Witnesses on `Fin 3 → Bool`**: Non-vacuity witness for
   `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep` on `Fin 3 → Bool`
   (`PaperLib.ProbabilityTheory.exists_isStrongPosUpperOrthantDep_bool`), and an eight-atom
   distribution (`PaperLib.ProbabilityTheory.puodNotSpuodPMF`) whose coordinate vector
   `PaperLib.ProbabilityTheory.puodNotSpuodVec` satisfies
   `PaperLib.ProbabilityTheory.IsPosUpperOrthantDep` yet violates
   `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep` and the partitioned first-moment
   inequality (`1 / 8 < 5 / 32`,
   `PaperLib.ProbabilityTheory.exists_isPosUpperOrthantDep_not_strong_moment`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Product Moment Inequalities for Nonnegative Exponents -/

section NonnegMoments

variable {ι Ω : Type*} [MeasurableSpace Ω]

private abbrev posLeb : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

private lemma volume_restrict_pi_Ioi_eq_pi (κ : Type*) [Fintype κ] :
    (volume : Measure (κ → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) =
      Measure.pi (fun _ : κ ↦ posLeb) :=
  Measure.restrict_pi_pi (fun _ : κ ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioi (0 : ℝ))

private lemma lintegral_fin_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {ν : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (ν i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi ν) = ∏ i, ∫⁻ x, f i x ∂(ν i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove ν 0).symm.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove E 0).symm.measurableEmbedding]
    have hfun : ∀ p : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)),
        (∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove E 0).symm p) i)) =
          f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j) := fun ⟨a, g⟩ ↦ Fin.prod_univ_succ _
    simp_rw [hfun]
    have htail : Measurable (fun g : (j : Fin n) → E (Fin.succAbove 0 j) ↦
        ∏ j, f (Fin.succAbove 0 j) (g j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable,
      ih (fun j ↦ hf (Fin.succAbove 0 j)), Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]; rfl

private lemma lintegral_fintype_prod_eq_prod {κ : Type*} [Fintype κ] {E : κ → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {ν : (i : κ) → Measure (E i)} [∀ i, SigmaFinite (ν i)]
    {f : (i : κ) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : κ) → E i, ∏ i, f i (x i) ∂(Measure.pi ν) = ∏ i, ∫⁻ x, f i x ∂(ν i) := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  rw [← (measurePreserving_piCongrLeft ν e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft E e).measurableEmbedding]
  have hfun : ∀ x : (k : Fin (Fintype.card κ)) → E (e k),
      (∏ i : κ, f i ((MeasurableEquiv.piCongrLeft E e x) i)) =
        ∏ k : Fin (Fintype.card κ), f (e k) (x k) := fun x ↦ by
    rw [← e.prod_comp]; exact Finset.prod_congr rfl fun k _ ↦ by simp [MeasurableEquiv.piCongrLeft]
  simp_rw [hfun]; rw [lintegral_fin_prod_eq_prod (fun k ↦ hf (e k))]
  exact e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂(ν i))

private lemma measurableSet_forall_le {α κ : Type*} [MeasurableSpace α] [Countable κ]
    {g h : κ → α → ℝ} (hg : ∀ i, Measurable (g i)) (hh : ∀ i, Measurable (h i)) :
    MeasurableSet {x : α | ∀ i, g i x ≤ h i x} := by
  rw [show {x : α | ∀ i, g i x ≤ h i x} = ⋂ i, {x : α | g i x ≤ h i x} by ext x; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (hg i) (hh i)

private lemma measurable_measure_ge_family {κ : Type*} [Finite κ]
    (μ : Measure Ω) [SFinite μ] {Y : κ → Ω → ℝ} (hY : ∀ i, AEMeasurable (Y i) μ) :
    Measurable (fun t : κ → ℝ ↦ μ {ω | ∀ i, t i ≤ Y i ω}) := by
  let Z : κ → Ω → ℝ := fun i ↦ (hY i).mk (Y i)
  have hZ (i : κ) : Measurable (Z i) := (hY i).measurable_mk
  have hS : MeasurableSet {p : Ω × (κ → ℝ) | ∀ i, p.2 i ≤ Z i p.1} :=
    measurableSet_forall_le (fun i ↦ (measurable_pi_apply i).comp measurable_snd)
      (fun i ↦ (hZ i).comp measurable_fst)
  have heq : (fun t : κ → ℝ ↦ μ {ω | ∀ i, t i ≤ Y i ω}) =
      fun t ↦ ∫⁻ ω, {p : Ω × (κ → ℝ) | ∀ i, p.2 i ≤ Z i p.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (ω, t) ∂μ := by
    funext t
    have hae : {ω | ∀ i, t i ≤ Y i ω} =ᵐ[μ] {ω | ∀ i, t i ≤ Z i ω} := by
      filter_upwards [ae_all_iff.mpr fun i ↦ (hY i).ae_eq_mk] with ω hω
      exact forall_congr' fun i ↦ by rw [hω i]
    rw [measure_congr hae]
    exact ((lintegral_indicator (measurableSet_forall_le (fun _ ↦ measurable_const) hZ) _).trans
      ((setLIntegral_const _ 1).trans (one_mul _))).symm
  rw [heq]; exact (measurable_const.indicator hS).lintegral_prod_left'

private lemma lintegral_ofReal_eq_lintegral_posLeb_ge (μ : Measure Ω) [SFinite μ]
    {f : Ω → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ ω ∂μ, 0 ≤ f ω) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ r : ℝ, μ {ω | r ≤ f ω} ∂posLeb := by
  let Y1 : Unit → Ω → ℝ := fun _ ↦ f
  have h1 := lintegral_prod_eq_lintegral_measure_ge μ (Y := Y1) (fun _ ↦ hf_meas) (fun _ ↦ hf_nn)
  rw [show ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ ω, (∏ u : Unit, ENNReal.ofReal (Y1 u ω)) ∂μ by
    simp [Y1], h1, volume_restrict_pi_Ioi_eq_pi,
    ← (measurePreserving_funUnique posLeb Unit).symm.lintegral_comp_emb
      (MeasurableEquiv.funUnique Unit ℝ).symm.measurableEmbedding]
  refine lintegral_congr fun r ↦ ?_; congr 1; ext ω; simp [Y1]

private lemma measurable_measure_ge_single (μ : Measure Ω) [SFinite μ]
    {f : Ω → ℝ} (hf_meas : AEMeasurable f μ) :
    Measurable (fun r : ℝ ↦ μ {ω | r ≤ f ω}) := by
  rw [show (fun r : ℝ ↦ μ {ω | r ≤ f ω}) =
    (fun t : Unit → ℝ ↦ μ {ω | ∀ i : Unit, t i ≤ f ω}) ∘ fun r _ ↦ r by ext r; simp]
  exact (measurable_measure_ge_family μ (Y := fun _ : Unit ↦ f) (fun _ ↦ hf_meas)).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_id)

private lemma ofReal_integral_le_lintegral_ofReal_of_aemeasurable {μ : Measure Ω}
    {f : Ω → ℝ} (hf_nn : ∀ᵐ ω ∂μ, 0 ≤ f ω) :
    ENNReal.ofReal (∫ ω, f ω ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ := by
  by_cases hint : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hint hf_nn]
  · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le

private lemma prod_nonneg_ae [Finite ι] {Z : ι → Ω → ℝ} {μ : Measure Ω}
    (hZ_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Z i ω) (S : Finset ι) :
    ∀ᵐ ω ∂μ, 0 ≤ ∏ i ∈ S, Z i ω := by
  let := Fintype.ofFinite ι
  filter_upwards [ae_all_iff.mpr hZ_nn] with ω hω
  exact Finset.prod_nonneg fun i _ ↦ hω i

private lemma prod_ofReal_ae [Finite ι] {Z : ι → Ω → ℝ} {μ : Measure Ω}
    (hZ_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Z i ω) (S : Finset ι) :
    (fun ω ↦ ENNReal.ofReal (∏ i ∈ S, Z i ω)) =ᵐ[μ] fun ω ↦ ∏ i ∈ S, ENNReal.ofReal (Z i ω) := by
  let := Fintype.ofFinite ι
  filter_upwards [ae_all_iff.mpr hZ_nn] with ω hω
  exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hω i

private lemma rpow_nn_ae {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) (n : ι → ℝ) (i : ι) :
    ∀ᵐ ω ∂μ, 0 ≤ Y i ω ^ n i := by
  filter_upwards [hY_nn i] with ω hω; exact Real.rpow_nonneg hω _

private lemma prod_integral_le_of_prod_lintegral_le [Fintype ι] {Z : ι → Ω → ℝ}
    {μ : Measure Ω} (hZ_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Z i ω)
    (hint : Integrable (fun ω ↦ ∏ i, Z i ω) μ)
    (hlin : (∏ i : ι, ∫⁻ ω, ENNReal.ofReal (Z i ω) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (Z i ω)) ∂μ) :
    (∏ i : ι, ∫ ω, Z i ω ∂μ) ≤ ∫ ω, (∏ i, Z i ω) ∂μ := by
  have hprod_nn := prod_nonneg_ae hZ_nn Finset.univ
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hprod_nn)).mp ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg_of_ae (hZ_nn i)]
  calc ∏ i : ι, ENNReal.ofReal (∫ ω, Z i ω ∂μ)
      ≤ ∏ i : ι, ∫⁻ ω, ENNReal.ofReal (Z i ω) ∂μ := Finset.prod_le_prod fun i _ ↦
        ofReal_integral_le_lintegral_ofReal_of_aemeasurable (hZ_nn i)
    _ ≤ ∫⁻ ω, (∏ i, ENNReal.ofReal (Z i ω)) ∂μ := hlin
    _ = ENNReal.ofReal (∫ ω, (∏ i, Z i ω) ∂μ) := by
        rw [← lintegral_congr_ae (prod_ofReal_ae hZ_nn Finset.univ),
          ← ofReal_integral_eq_lintegral_ofReal hint hprod_nn]

private lemma integral_mul_le_of_lintegral_mul_le [Fintype ι] [DecidableEq ι]
    {Z : ι → Ω → ℝ} {μ : Measure Ω} (hZ_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Z i ω)
    (hint : Integrable (fun ω ↦ ∏ i, Z i ω) μ) (I : Finset ι)
    (hlin : (∫⁻ ω, (∏ i ∈ I, ENNReal.ofReal (Z i ω)) ∂μ) *
        (∫⁻ ω, (∏ i ∈ Iᶜ, ENNReal.ofReal (Z i ω)) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (Z i ω)) ∂μ) :
    (∫ ω, (∏ i ∈ I, Z i ω) ∂μ) * (∫ ω, (∏ i ∈ Iᶜ, Z i ω) ∂μ) ≤
      ∫ ω, (∏ i, Z i ω) ∂μ := by
  have hprod_nn := prod_nonneg_ae hZ_nn Finset.univ
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hprod_nn)).mp ?_
  rw [ENNReal.ofReal_mul (integral_nonneg_of_ae (prod_nonneg_ae hZ_nn I))]
  calc ENNReal.ofReal (∫ ω, (∏ i ∈ I, Z i ω) ∂μ) * ENNReal.ofReal (∫ ω, (∏ i ∈ Iᶜ, Z i ω) ∂μ)
      ≤ (∫⁻ ω, ENNReal.ofReal (∏ i ∈ I, Z i ω) ∂μ) *
          (∫⁻ ω, ENNReal.ofReal (∏ i ∈ Iᶜ, Z i ω) ∂μ) :=
        mul_le_mul' (ofReal_integral_le_lintegral_ofReal_of_aemeasurable (prod_nonneg_ae hZ_nn I))
          (ofReal_integral_le_lintegral_ofReal_of_aemeasurable (prod_nonneg_ae hZ_nn Iᶜ))
    _ = (∫⁻ ω, (∏ i ∈ I, ENNReal.ofReal (Z i ω)) ∂μ) *
          (∫⁻ ω, (∏ i ∈ Iᶜ, ENNReal.ofReal (Z i ω)) ∂μ) := by
        rw [lintegral_congr_ae (prod_ofReal_ae hZ_nn I),
          lintegral_congr_ae (prod_ofReal_ae hZ_nn Iᶜ)]
    _ ≤ ∫⁻ ω, (∏ i, ENNReal.ofReal (Z i ω)) ∂μ := hlin
    _ = ∫⁻ ω, ENNReal.ofReal (∏ i, Z i ω) ∂μ :=
        (lintegral_congr_ae (prod_ofReal_ae hZ_nn _)).symm
    _ = ENNReal.ofReal (∫ ω, (∏ i, Z i ω) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint hprod_nn).symm

private def piFinsetSplitEquiv [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    ((I → ℝ) × ((Iᶜ : Finset ι) → ℝ)) ≃ᵐ (ι → ℝ) where
  toFun p i := if hi : i ∈ I then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
  invFun t := (fun j ↦ t j.1, fun j ↦ t j.1)
  left_inv p := by ext i <;> simp [Finset.mem_compl.mp]
  right_inv t := by ext i; change (if hi : i ∈ I then t i else t i) = t i; split_ifs <;> rfl
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ I
    · convert (measurable_pi_apply (⟨i, hi⟩ : I)).comp measurable_fst using 1; ext p; simp [hi]
    · convert (measurable_pi_apply (⟨i, Finset.mem_compl.mpr hi⟩ : (Iᶜ : Finset ι))).comp
        measurable_snd using 1; ext p; simp [hi]
  measurable_invFun :=
    Measurable.prodMk (Measurable.of_eval fun j : I ↦ measurable_pi_apply j.1)
      (Measurable.of_eval fun j : (Iᶜ : Finset ι) ↦ measurable_pi_apply j.1)

private lemma piFinsetSplitEquiv_apply [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (p : (I → ℝ) × ((Iᶜ : Finset ι) → ℝ)) (i : ι) :
    piFinsetSplitEquiv I p i =
      if hi : i ∈ I then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩ := rfl

private lemma measurePreserving_piFinsetSplit [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    MeasurePreserving (piFinsetSplitEquiv I)
      ((Measure.pi fun _ : I ↦ posLeb).prod (Measure.pi fun _ : (Iᶜ : Finset ι) ↦ posLeb))
      (Measure.pi fun _ : ι ↦ posLeb) := by
  refine ⟨(piFinsetSplitEquiv I).measurable, Eq.symm (Measure.pi_eq fun s hs ↦ ?_)⟩
  have hpre : (piFinsetSplitEquiv I) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun j : I ↦ s j.1) ×ˢ (Set.univ.pi fun j : (Iᶜ : Finset ι) ↦ s j.1) := by
    ext ⟨t₁, t₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      piFinsetSplitEquiv_apply]
    refine ⟨fun h ↦ ⟨fun j ↦ by simpa [j.2] using h j.1, fun j ↦ ?_⟩, fun ⟨h₁, h₂⟩ i ↦ ?_⟩
    · have hj : (j : ι) ∉ I := Finset.mem_compl.mp j.2; simpa [hj] using h j.1
    · by_cases hi : i ∈ I <;> simp only [hi, ↓reduceDIte]
      · exact h₁ ⟨i, hi⟩
      · exact h₂ ⟨i, Finset.mem_compl.mpr hi⟩
  rw [Measure.map_apply (piFinsetSplitEquiv I).measurable (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Finset.prod_coe_sort I fun i ↦ posLeb (s i),
    Finset.prod_coe_sort Iᶜ fun i ↦ posLeb (s i), Finset.prod_mul_prod_compl]

private lemma rpow_orthant_event_iff_of_le_one {y t n : ℝ} (hy : 0 ≤ y) (hn : 0 ≤ n)
    (ht0 : n = 0 → t ≤ 1) :
    t ≤ y ^ n ↔ (if t ≤ 0 then (0 : ℝ) else if n = 0 then 0 else t ^ n⁻¹) ≤ y := by
  by_cases hti : t ≤ 0
  · simp only [hti, ↓reduceIte]; exact ⟨fun _ ↦ hy, fun _ ↦ hti.trans (Real.rpow_nonneg hy n)⟩
  · have ht_pos : 0 < t := not_le.mp hti; simp only [hti, ↓reduceIte]
    by_cases hn0 : n = 0
    · subst hn0; simp only [Real.rpow_zero, ↓reduceIte]; exact ⟨fun _ ↦ hy, fun _ ↦ ht0 rfl⟩
    · have hn_pos : 0 < n := hn.lt_of_ne' hn0; simp only [hn0, ↓reduceIte]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hr := Real.rpow_le_rpow ht_pos.le h (inv_nonneg.mpr hn_pos.le)
        rwa [← Real.rpow_mul hy, mul_inv_cancel₀ hn0, Real.rpow_one] at hr
      · have hr := Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) h hn_pos.le
        rwa [← Real.rpow_mul ht_pos.le, inv_mul_cancel₀ hn0, Real.rpow_one] at hr

private lemma rpow_orthant_event_ae {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i)
    {t : ι → ℝ} (ht_all : ∀ i, n i = 0 → t i ≤ 1) (i : ι) :
    ∀ᵐ ω ∂μ, t i ≤ Y i ω ^ n i ↔
      (if t i ≤ 0 then (0 : ℝ) else if n i = 0 then 0 else t i ^ (n i)⁻¹) ≤ Y i ω := by
  filter_upwards [hY_nn i] with ω hω
  exact rpow_orthant_event_iff_of_le_one hω (hn i) (ht_all i)

/-- Nonnegative power stability of `IsPosUpperOrthantDep`. -/
theorem IsPosUpperOrthantDep.rpow [Fintype ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (hY : IsPosUpperOrthantDep Y μ) (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) : IsPosUpperOrthantDep (fun i ω ↦ Y i ω ^ n i) μ := by
  intro t
  by_cases ht_all : ∀ i, n i = 0 → t i ≤ 1
  · let u : ι → ℝ := fun i ↦ if t i ≤ 0 then 0 else if n i = 0 then 0 else t i ^ (n i)⁻¹
    have hiff := rpow_orthant_event_ae hY_nn hn ht_all
    calc ∏ i : ι, μ {ω | t i ≤ Y i ω ^ n i}
        = ∏ i : ι, μ {ω | u i ≤ Y i ω} := Finset.prod_congr rfl fun i _ ↦
          measure_congr (by filter_upwards [hiff i] with ω hω; exact hω)
      _ ≤ μ {ω | ∀ i, u i ≤ Y i ω} := hY u
      _ = μ {ω | ∀ i, t i ≤ Y i ω ^ n i} :=
          (measure_congr (by filter_upwards [ae_all_iff.mpr hiff] with ω hω
                             exact forall_congr' fun i ↦ hω i)).symm
  · push Not at ht_all; obtain ⟨i₀, hi₀_eq, hi₀_gt⟩ := ht_all
    have hempty : {ω | t i₀ ≤ Y i₀ ω ^ n i₀} = ∅ := by
      ext ω; simp only [hi₀_eq, Real.rpow_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]; exact hi₀_gt
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hempty])]; exact zero_le

/-- Nonnegative power stability of `IsStrongPosUpperOrthantDep`. -/
theorem IsStrongPosUpperOrthantDep.rpow [Finite ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (hY : IsStrongPosUpperOrthantDep Y μ) (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) : IsStrongPosUpperOrthantDep (fun i ω ↦ Y i ω ^ n i) μ := by
  intro I t
  by_cases ht_all : ∀ i, n i = 0 → t i ≤ 1
  · let u : ι → ℝ := fun i ↦ if t i ≤ 0 then 0 else if n i = 0 then 0 else t i ^ (n i)⁻¹
    have hall : ∀ᵐ ω ∂μ, ∀ i, t i ≤ Y i ω ^ n i ↔ u i ≤ Y i ω :=
      ae_all_iff.mpr (rpow_orthant_event_ae hY_nn hn ht_all)
    have hsub (S : Set ι) :
        {ω | ∀ i ∈ S, t i ≤ Y i ω ^ n i} =ᵐ[μ] {ω | ∀ i ∈ S, u i ≤ Y i ω} := by
      filter_upwards [hall] with ω hω; exact forall₂_congr fun i _ ↦ hω i
    calc μ {ω | ∀ i ∈ I, t i ≤ Y i ω ^ n i} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ Y i ω ^ n i}
        = μ {ω | ∀ i ∈ I, u i ≤ Y i ω} * μ {ω | ∀ i ∈ Iᶜ, u i ≤ Y i ω} := by
          rw [measure_congr (hsub I), measure_congr (hsub Iᶜ)]
      _ ≤ μ {ω | ∀ i, u i ≤ Y i ω} := hY I u
      _ = μ {ω | ∀ i, t i ≤ Y i ω ^ n i} :=
          (measure_congr (by filter_upwards [hall] with ω hω
                             exact forall_congr' fun i ↦ hω i)).symm
  · push Not at ht_all; obtain ⟨i₀, hi₀_eq, hi₀_gt⟩ := ht_all
    have hempty : ∀ S : Set ι, i₀ ∈ S → {ω | ∀ i ∈ S, t i ≤ Y i ω ^ n i} = ∅ := fun S hiS ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hiS, by simpa [hi₀_eq] using hi₀_gt⟩
    by_cases hi₀I : i₀ ∈ I
    · rw [hempty I hi₀I, measure_empty, zero_mul]; exact zero_le
    · have hi₀Ic : i₀ ∈ Iᶜ := hi₀I
      rw [hempty Iᶜ hi₀Ic, measure_empty, mul_zero]; exact zero_le

/-- **Weak product moment inequality in `ℝ≥0∞` under PUOD (unit exponents)**. -/
theorem IsPosUpperOrthantDep.prod_lintegral_le [Fintype ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    [SFinite μ] (hY : IsPosUpperOrthantDep Y μ) (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) :
    (∏ i : ι, ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ) ≤ ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω)) ∂μ := by
  simp_rw [fun i ↦ lintegral_ofReal_eq_lintegral_posLeb_ge μ (hY_meas i) (hY_nn i)]
  rw [← lintegral_fintype_prod_eq_prod fun i ↦ measurable_measure_ge_single μ (hY_meas i)]
  calc ∫⁻ t : ι → ℝ, (∏ i : ι, μ {ω | t i ≤ Y i ω}) ∂(Measure.pi fun _ : ι ↦ posLeb)
      ≤ ∫⁻ t : ι → ℝ, μ {ω | ∀ i, t i ≤ Y i ω} ∂(Measure.pi fun _ : ι ↦ posLeb) :=
        lintegral_mono fun t ↦ hY t
    _ = ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω)) ∂μ := by
        rw [← volume_restrict_pi_Ioi_eq_pi,
          ← lintegral_prod_eq_lintegral_measure_ge μ hY_meas hY_nn]

/-- **Weak product moment inequality in `ℝ` under PUOD (unit exponents)** whenever the joint
product `∏ i, Y i` is `μ`-integrable. -/
theorem IsPosUpperOrthantDep.prod_integral_le [Fintype ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    [SFinite μ] (hY : IsPosUpperOrthantDep Y μ) (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) (hint : Integrable (fun ω ↦ ∏ i, Y i ω) μ) :
    (∏ i : ι, ∫ ω, Y i ω ∂μ) ≤ ∫ ω, (∏ i, Y i ω) ∂μ :=
  prod_integral_le_of_prod_lintegral_le hY_nn hint (hY.prod_lintegral_le hY_meas hY_nn)

/-- **Weak product moment inequality in `ℝ≥0∞` under PUOD (nonnegative real exponents)**. -/
theorem IsPosUpperOrthantDep.prod_lintegral_rpow_le [Fintype ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    [SFinite μ] (hY : IsPosUpperOrthantDep Y μ) (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) :
    (∏ i : ι, ∫⁻ ω, ENNReal.ofReal (Y i ω ^ n i) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω ^ n i)) ∂μ :=
  (hY.rpow hY_nn hn).prod_lintegral_le (fun i ↦ (hY_meas i).pow_const (n i)) (rpow_nn_ae hY_nn n)

/-- **Weak product moment inequality in `ℝ` under PUOD (nonnegative real exponents)** whenever the
joint product `∏ i, Y i ω ^ n i` is `μ`-integrable. -/
theorem IsPosUpperOrthantDep.prod_integral_rpow_le [Fintype ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    [SFinite μ] (hY : IsPosUpperOrthantDep Y μ) (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i)
    (hint : Integrable (fun ω ↦ ∏ i, Y i ω ^ n i) μ) :
    (∏ i : ι, ∫ ω, Y i ω ^ n i ∂μ) ≤ ∫ ω, (∏ i, Y i ω ^ n i) ∂μ :=
  (hY.rpow hY_nn hn).prod_integral_le (fun i ↦ (hY_meas i).pow_const (n i))
    (rpow_nn_ae hY_nn n) hint

/-- **Weak absolute-moment product inequality in `ℝ≥0∞` under PUOD**. -/
theorem IsPosUpperOrthantDep.prod_lintegral_abs_rpow_le [Fintype ι] {X : ι → Ω → ℝ}
    {μ : Measure Ω} [SFinite μ] (hX : IsPosUpperOrthantDep (fun i ω ↦ |X i ω|) μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) :
    (∏ i : ι, ∫⁻ ω, ENNReal.ofReal (|X i ω| ^ n i) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (|X i ω| ^ n i)) ∂μ :=
  hX.prod_lintegral_rpow_le (fun i ↦ (hX_meas i).norm)
    (fun _ ↦ ae_of_all _ fun _ ↦ abs_nonneg _) hn

/-- **Weak absolute-moment product inequality in `ℝ` under PUOD** whenever `∏ i, |X i ω| ^ n i`
is `μ`-integrable. -/
theorem IsPosUpperOrthantDep.prod_integral_abs_rpow_le [Fintype ι] {X : ι → Ω → ℝ}
    {μ : Measure Ω} [SFinite μ] (hX : IsPosUpperOrthantDep (fun i ω ↦ |X i ω|) μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i)
    (hint : Integrable (fun ω ↦ ∏ i, |X i ω| ^ n i) μ) :
    (∏ i : ι, ∫ ω, |X i ω| ^ n i ∂μ) ≤ ∫ ω, (∏ i, |X i ω| ^ n i) ∂μ :=
  hX.prod_integral_rpow_le (fun i ↦ (hX_meas i).norm)
    (fun _ ↦ ae_of_all _ fun _ ↦ abs_nonneg _) hn hint

/-- **Strong partitioned product moment inequality in `ℝ≥0∞` under SPUOD (unit exponents)**. -/
theorem IsStrongPosUpperOrthantDep.lintegral_prod_mul_le [Fintype ι] [DecidableEq ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω} [SFinite μ] (hY : IsStrongPosUpperOrthantDep Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) (I : Finset ι) :
    (∫⁻ ω, (∏ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ) *
      (∫⁻ ω, (∏ i ∈ Iᶜ, ENNReal.ofReal (Y i ω)) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω)) ∂μ := by
  have hsub (S : Finset ι) : ∫⁻ ω, (∏ i ∈ S, ENNReal.ofReal (Y i ω)) ∂μ =
      ∫⁻ t : S → ℝ, μ {ω | ∀ j : S, t j ≤ Y j.1 ω} ∂(Measure.pi fun _ : S ↦ posLeb) := by
    rw [show (fun ω ↦ ∏ i ∈ S, ENNReal.ofReal (Y i ω)) =
        fun ω ↦ ∏ j : S, ENNReal.ofReal (Y j.1 ω) by
          ext ω; exact (Finset.prod_coe_sort S fun i ↦ ENNReal.ofReal (Y i ω)).symm,
      lintegral_prod_eq_lintegral_measure_ge μ (Y := fun (j : S) ω ↦ Y j.1 ω)
        (fun j ↦ hY_meas j.1) (fun j ↦ hY_nn j.1), volume_restrict_pi_Ioi_eq_pi]
  rw [hsub I, hsub Iᶜ, ← lintegral_prod_mul
    (measurable_measure_ge_family μ fun j : I ↦ hY_meas j.1).aemeasurable
    (measurable_measure_ge_family μ fun j : (Iᶜ : Finset ι) ↦ hY_meas j.1).aemeasurable]
  have hpt : ∀ p : (I → ℝ) × ((Iᶜ : Finset ι) → ℝ),
      μ {ω | ∀ j : I, p.1 j ≤ Y j.1 ω} * μ {ω | ∀ j : (Iᶜ : Finset ι), p.2 j ≤ Y j.1 ω} ≤
        μ {ω | ∀ i, piFinsetSplitEquiv I p i ≤ Y i ω} := by
    rintro ⟨t₁, t₂⟩
    have hset1 : {ω | ∀ j : I, t₁ j ≤ Y j.1 ω} =
        {ω | ∀ i ∈ (I : Set ι), piFinsetSplitEquiv I (t₁, t₂) i ≤ Y i ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_coe, piFinsetSplitEquiv_apply]
      exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, hi⟩, fun h j ↦ by simpa [j.2] using h j.1 j.2⟩
    have hset2 : {ω | ∀ j : (Iᶜ : Finset ι), t₂ j ≤ Y j.1 ω} =
        {ω | ∀ i ∈ (I : Set ι)ᶜ, piFinsetSplitEquiv I (t₁, t₂) i ≤ Y i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, piFinsetSplitEquiv_apply]
      refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
      · simpa [hi] using h ⟨i, Finset.mem_compl.mpr hi⟩
      · have hj : (j : ι) ∉ I := Finset.mem_compl.mp j.2; simpa [hj] using h j.1 hj
    rw [hset1, hset2]; exact hY (I : Set ι) (piFinsetSplitEquiv I (t₁, t₂))
  calc ∫⁻ p : (I → ℝ) × ((Iᶜ : Finset ι) → ℝ),
        μ {ω | ∀ j : I, p.1 j ≤ Y j.1 ω} * μ {ω | ∀ j : (Iᶜ : Finset ι), p.2 j ≤ Y j.1 ω}
        ∂((Measure.pi fun _ : I ↦ posLeb).prod (Measure.pi fun _ : (Iᶜ : Finset ι) ↦ posLeb))
      ≤ ∫⁻ p : (I → ℝ) × ((Iᶜ : Finset ι) → ℝ), μ {ω | ∀ i, piFinsetSplitEquiv I p i ≤ Y i ω}
          ∂((Measure.pi fun _ : I ↦ posLeb).prod (Measure.pi fun _ : (Iᶜ : Finset ι) ↦ posLeb)) :=
        lintegral_mono hpt
    _ = ∫⁻ t : ι → ℝ, μ {ω | ∀ i, t i ≤ Y i ω} ∂(Measure.pi fun _ : ι ↦ posLeb) :=
        (measurePreserving_piFinsetSplit I).lintegral_comp_emb
          (piFinsetSplitEquiv I).measurableEmbedding (fun t : ι → ℝ ↦ μ {ω | ∀ i, t i ≤ Y i ω})
    _ = ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω)) ∂μ := by
        rw [← volume_restrict_pi_Ioi_eq_pi,
          ← lintegral_prod_eq_lintegral_measure_ge μ hY_meas hY_nn]

/-- **Strong partitioned product moment inequality in `ℝ` under SPUOD (unit exponents)** whenever
the joint product `∏ i, Y i` is `μ`-integrable. -/
theorem IsStrongPosUpperOrthantDep.integral_prod_mul_le [Fintype ι] [DecidableEq ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω} [SFinite μ] (hY : IsStrongPosUpperOrthantDep Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω)
    (hint : Integrable (fun ω ↦ ∏ i, Y i ω) μ) (I : Finset ι) :
    (∫ ω, (∏ i ∈ I, Y i ω) ∂μ) * (∫ ω, (∏ i ∈ Iᶜ, Y i ω) ∂μ) ≤ ∫ ω, (∏ i, Y i ω) ∂μ :=
  integral_mul_le_of_lintegral_mul_le hY_nn hint I (hY.lintegral_prod_mul_le hY_meas hY_nn I)

/-- **Strong partitioned product moment inequality in `ℝ≥0∞` under SPUOD (nonnegative real
exponents)**. -/
theorem IsStrongPosUpperOrthantDep.lintegral_rpow_mul_le [Fintype ι] [DecidableEq ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω} [SFinite μ] (hY : IsStrongPosUpperOrthantDep Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) (I : Finset ι) :
    (∫⁻ ω, (∏ i ∈ I, ENNReal.ofReal (Y i ω ^ n i)) ∂μ) *
      (∫⁻ ω, (∏ i ∈ Iᶜ, ENNReal.ofReal (Y i ω ^ n i)) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω ^ n i)) ∂μ :=
  (hY.rpow hY_nn hn).lintegral_prod_mul_le (fun i ↦ (hY_meas i).pow_const (n i))
    (rpow_nn_ae hY_nn n) I

/-- **Strong partitioned product moment inequality in `ℝ` under SPUOD (nonnegative real
exponents)** whenever the joint product is `μ`-integrable. -/
theorem IsStrongPosUpperOrthantDep.integral_rpow_mul_le [Fintype ι] [DecidableEq ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω} [SFinite μ] (hY : IsStrongPosUpperOrthantDep Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) (hint : Integrable (fun ω ↦ ∏ i, Y i ω ^ n i) μ)
    (I : Finset ι) :
    (∫ ω, (∏ i ∈ I, Y i ω ^ n i) ∂μ) * (∫ ω, (∏ i ∈ Iᶜ, Y i ω ^ n i) ∂μ) ≤
      ∫ ω, (∏ i, Y i ω ^ n i) ∂μ :=
  (hY.rpow hY_nn hn).integral_prod_mul_le (fun i ↦ (hY_meas i).pow_const (n i))
    (rpow_nn_ae hY_nn n) hint I

/-- **Strong partitioned absolute-moment product inequality in `ℝ≥0∞` under SPUOD**. -/
theorem IsStrongPosUpperOrthantDep.lintegral_abs_rpow_mul_le [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} {μ : Measure Ω} [SFinite μ]
    (hX : IsStrongPosUpperOrthantDep (fun i ω ↦ |X i ω|) μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) (I : Finset ι) :
    (∫⁻ ω, (∏ i ∈ I, ENNReal.ofReal (|X i ω| ^ n i)) ∂μ) *
      (∫⁻ ω, (∏ i ∈ Iᶜ, ENNReal.ofReal (|X i ω| ^ n i)) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (|X i ω| ^ n i)) ∂μ :=
  hX.lintegral_rpow_mul_le (fun i ↦ (hX_meas i).norm)
    (fun _ ↦ ae_of_all _ fun _ ↦ abs_nonneg _) hn I

/-- **Strong partitioned absolute-moment product inequality in `ℝ` under SPUOD** whenever
`∏ i, |X i ω| ^ n i` is `μ`-integrable. -/
theorem IsStrongPosUpperOrthantDep.integral_abs_rpow_mul_le [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} {μ : Measure Ω} [SFinite μ]
    (hX : IsStrongPosUpperOrthantDep (fun i ω ↦ |X i ω|) μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i)
    (hint : Integrable (fun ω ↦ ∏ i, |X i ω| ^ n i) μ) (I : Finset ι) :
    (∫ ω, (∏ i ∈ I, |X i ω| ^ n i) ∂μ) * (∫ ω, (∏ i ∈ Iᶜ, |X i ω| ^ n i) ∂μ) ≤
      ∫ ω, (∏ i, |X i ω| ^ n i) ∂μ :=
  hX.integral_rpow_mul_le (fun i ↦ (hX_meas i).norm)
    (fun _ ↦ ae_of_all _ fun _ ↦ abs_nonneg _) hn hint I

end NonnegMoments

/-! ### 2. Negative-Exponent Product Moment Inequalities under Lower Orthant Dependence -/

section NegMoments

variable {ι Ω : Type*} [MeasurableSpace Ω]

private lemma rpow_neg_orthant_event_iff {y t n : ℝ} (hy : 0 < y) (ht : 0 < t) (hn : 0 < n) :
    t ≤ y ^ (-n) ↔ y ≤ t ^ (-n⁻¹) := by
  have hyn : 0 < y ^ n := Real.rpow_pos_of_pos hy n
  have htn : 0 < t ^ n⁻¹ := Real.rpow_pos_of_pos ht n⁻¹
  rw [Real.rpow_neg hy.le, le_inv_comm₀ ht hyn, Real.rpow_neg ht.le, le_inv_comm₀ hy htn]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr := Real.rpow_le_rpow hyn.le h (inv_nonneg.mpr hn.le)
    rw [← Real.rpow_mul hy.le, mul_inv_cancel₀ hn.ne', Real.rpow_one, Real.inv_rpow ht.le] at hr
    exact (le_inv_comm₀ hy htn).mp hr
  · have hr := Real.rpow_le_rpow htn.le h hn.le
    rw [← Real.rpow_mul ht.le, inv_mul_cancel₀ hn.ne', Real.rpow_one, Real.inv_rpow hy.le] at hr
    exact (le_inv_comm₀ ht hyn).mp hr

private lemma tendsto_lower_orthant_rpow_neg [Finite ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω) {n : ι → ℝ} (hn : ∀ i, 0 < n i) (t : ι → ℝ)
    (S : Set ι) : Tendsto
      (fun m : ℕ ↦ μ {ω | ∀ i ∈ S, Y i ω ≤ if 0 < t i then t i ^ (-(n i)⁻¹) else (m : ℝ) + 1})
      atTop (𝓝 (μ {ω | ∀ i ∈ S, t i ≤ Y i ω ^ (-n i)})) := by
  let := Fintype.ofFinite ι
  let u : ℕ → ι → ℝ := fun m i ↦ if 0 < t i then t i ^ (-(n i)⁻¹) else (m : ℝ) + 1
  have h_mono : Monotone fun m : ℕ ↦ {ω | ∀ i ∈ S, Y i ω ≤ u m i} := by
    intro m k hmk ω hω i hi
    by_cases hti : 0 < t i
    · simpa [u, hti] using hω i hi
    · have hle := hω i hi; simp only [u, hti, ↓reduceIte] at hle ⊢
      exact hle.trans (by exact_mod_cast Nat.add_le_add_right hmk 1)
  have h_union :
      (⋃ m : ℕ, {ω | ∀ i ∈ S, Y i ω ≤ u m i}) =ᵐ[μ] {ω | ∀ i ∈ S, t i ≤ Y i ω ^ (-n i)} := by
    filter_upwards [ae_all_iff.mpr hY_pos] with ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨m, hm⟩ i hi ↦ ?_, fun h ↦ ?_⟩
    · by_cases hti : 0 < t i
      · exact (rpow_neg_orthant_event_iff (hω i) hti (hn i)).mpr (by simpa [u, hti] using hm i hi)
      · exact (not_lt.mp hti).trans (Real.rpow_pos_of_pos (hω i) _).le
    · obtain ⟨m, hm⟩ := exists_nat_ge ((Finset.sup Finset.univ fun i : ι ↦ Real.toNNReal (Y i ω) :
        NNReal) : ℝ)
      refine ⟨m, fun i hi ↦ ?_⟩
      by_cases hti : 0 < t i
      · simp only [u, hti, ↓reduceIte]
        exact (rpow_neg_orthant_event_iff (hω i) hti (hn i)).mp (h i hi)
      · simp only [u, hti, ↓reduceIte]
        have hle : Y i ω ≤ (m : ℝ) := (Real.le_coe_toNNReal (Y i ω)).trans (le_trans
          (NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun i : ι ↦ Real.toNNReal (Y i ω)) (Finset.mem_univ i))) hm)
        linarith
  rw [← measure_congr h_union]; exact tendsto_measure_iUnion_atTop h_mono

private lemma integrable_of_lintegral_ofReal_ne_top {μ : Measure Ω} {f : Ω → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ ω ∂μ, 0 ≤ f ω)
    (hfin : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≠ ⊤) : Integrable f μ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun ω ↦ ‖f ω‖ₑ) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (f ω) := by
    filter_upwards [hf_nn] with ω hω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
  rw [lintegral_congr_ae heq]; exact hfin.lt_top

private lemma measure_pos_of_mem_ae {μ : Measure Ω} (hμ : μ ≠ 0) {s : Set Ω}
    (hs : s ∈ ae μ) : 0 < μ s := by
  refine pos_iff_ne_zero.mpr fun hs0 ↦ hμ ?_
  rw [← Measure.measure_univ_eq_zero]
  have huniv : μ Set.univ ≤ μ s + μ sᶜ :=
    (by rw [Set.union_compl_self] : μ Set.univ = μ (s ∪ sᶜ)).trans_le (measure_union_le s sᶜ)
  rw [hs0, mem_ae_iff.mp hs, add_zero] at huniv; exact le_antisymm huniv zero_le

private lemma rpow_neg_nn_ae {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω) (n : ι → ℝ) (i : ι) : ∀ᵐ ω ∂μ, 0 ≤ Y i ω ^ (-n i) := by
  filter_upwards [hY_pos i] with ω hω; exact Real.rpow_nonneg hω.le _

private lemma rpow_neg_threshold_pos (t n : ι → ℝ) (m : ℕ) (i : ι) :
    0 < if 0 < t i then t i ^ (-(n i)⁻¹) else (m : ℝ) + 1 := by
  split_ifs with hti <;> [exact Real.rpow_pos_of_pos hti _; positivity]

private lemma tendsto_lower_orthant_rpow_neg_univ [Finite ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω) {n : ι → ℝ} (hn : ∀ i, 0 < n i) (t : ι → ℝ) : Tendsto
      (fun m : ℕ ↦ μ {ω | ∀ i, Y i ω ≤ if 0 < t i then t i ^ (-(n i)⁻¹) else (m : ℝ) + 1})
      atTop (𝓝 (μ {ω | ∀ i, t i ≤ Y i ω ^ (-n i)})) := by
  simpa only [Set.mem_univ, forall_true_left] using
    tendsto_lower_orthant_rpow_neg hY_pos hn t Set.univ

private lemma lintegral_ofReal_prod_rpow_neg_lt_top [Fintype ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω) (n : ι → ℝ)
    (hint : Integrable (fun ω ↦ ∏ i, Y i ω ^ (-n i)) μ) :
    ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω ^ (-n i))) ∂μ < ⊤ := by
  have hnn := rpow_neg_nn_ae hY_pos n
  rw [← lintegral_congr_ae (prod_ofReal_ae hnn Finset.univ),
    ← ofReal_integral_eq_lintegral_ofReal hint (prod_nonneg_ae hnn Finset.univ)]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_prod_ofReal_rpow_neg_ne_zero [Finite ι] {Y : ι → Ω → ℝ}
    {μ : Measure Ω} (hμ : μ ≠ 0) (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω) (n : ι → ℝ) (S : Finset ι) :
    (∫⁻ ω, (∏ i ∈ S, ENNReal.ofReal (Y i ω ^ (-n i))) ∂μ) ≠ 0 := by
  let := Fintype.ofFinite ι
  have hm : AEMeasurable (fun ω ↦ ∏ i ∈ S, ENNReal.ofReal (Y i ω ^ (-n i))) μ :=
    Finset.aemeasurable_fun_prod S fun i _ ↦
      ENNReal.measurable_ofReal.comp_aemeasurable ((hY_meas i).pow_const (-n i))
  rw [lintegral_congr_ae hm.ae_eq_mk]
  refine ((lintegral_pos_iff_support hm.measurable_mk).mpr ?_).ne'
  have hsupp : Function.support (hm.mk _) ∈ ae μ := by
    filter_upwards [ae_all_iff.mpr hY_pos, hm.ae_eq_mk] with ω hω hmk
    rw [Function.mem_support, ← hmk]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hω i) _)).ne'
  exact measure_pos_of_mem_ae hμ hsupp

/-- **PLOD-to-PUOD inversion duality for negative powers**. -/
theorem IsPosLowerOrthantDepPos.isPosUpperOrthantDep_rpow_neg [Fintype ι] {Y : ι → Ω → ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hY : IsPosLowerOrthantDepPos Y μ)
    (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω) {n : ι → ℝ} (hn : ∀ i, 0 < n i) :
    IsPosUpperOrthantDep (fun i ω ↦ Y i ω ^ (-n i)) μ := by
  classical
  intro t
  let u : ℕ → ι → ℝ := fun m i ↦ if 0 < t i then t i ^ (-(n i)⁻¹) else (m : ℝ) + 1
  have h_marg (i : ι) :
      Tendsto (fun m : ℕ ↦ μ {ω | Y i ω ≤ u m i}) atTop (𝓝 (μ {ω | t i ≤ Y i ω ^ (-n i)})) := by
    simpa using tendsto_lower_orthant_rpow_neg hY_pos hn t {i}
  have h_prod : Tendsto (fun m : ℕ ↦ ∏ i : ι, μ {ω | Y i ω ≤ u m i}) atTop
      (𝓝 (∏ i : ι, μ {ω | t i ≤ Y i ω ^ (-n i)})) := by
    have hsub (S : Finset ι) : Tendsto (fun m : ℕ ↦ ∏ i ∈ S, μ {ω | Y i ω ≤ u m i}) atTop
        (𝓝 (∏ i ∈ S, μ {ω | t i ≤ Y i ω ^ (-n i)})) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ENNReal.Tendsto.mul (h_marg a)
          (Or.inr (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top μ _))
          ih (Or.inr (measure_ne_top μ _))
    exact hsub Finset.univ
  exact le_of_tendsto_of_tendsto h_prod (tendsto_lower_orthant_rpow_neg_univ hY_pos hn t)
    (Eventually.of_forall fun m ↦ hY (u m) (rpow_neg_threshold_pos t n m))

/-- **SPLOD-to-SPUOD inversion duality for negative powers**. -/
theorem IsStrongPosLowerOrthantDepPos.isStrongPosUpperOrthantDep_rpow_neg [Finite ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] (hY : IsStrongPosLowerOrthantDepPos Y μ)
    (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω) {n : ι → ℝ} (hn : ∀ i, 0 < n i) :
    IsStrongPosUpperOrthantDep (fun i ω ↦ Y i ω ^ (-n i)) μ := by
  classical
  intro I t
  let u : ℕ → ι → ℝ := fun m i ↦ if 0 < t i then t i ^ (-(n i)⁻¹) else (m : ℝ) + 1
  have h_mul :
      Tendsto (fun m : ℕ ↦ μ {ω | ∀ i ∈ I, Y i ω ≤ u m i} * μ {ω | ∀ i ∈ Iᶜ, Y i ω ≤ u m i})
        atTop (𝓝 (μ {ω | ∀ i ∈ I, t i ≤ Y i ω ^ (-n i)} *
          μ {ω | ∀ i ∈ Iᶜ, t i ≤ Y i ω ^ (-n i)})) :=
    ENNReal.Tendsto.mul (tendsto_lower_orthant_rpow_neg hY_pos hn t I)
      (Or.inr (measure_ne_top μ _))
      (tendsto_lower_orthant_rpow_neg hY_pos hn t Iᶜ) (Or.inr (measure_ne_top μ _))
  exact le_of_tendsto_of_tendsto h_mul (tendsto_lower_orthant_rpow_neg_univ hY_pos hn t)
    (Eventually.of_forall fun m ↦ hY I (u m) (rpow_neg_threshold_pos t n m))

/-- **Strong partitioned negative-exponent product moment inequality in `ℝ≥0∞` under SPLOD**. -/
theorem IsStrongPosLowerOrthantDepPos.lintegral_rpow_neg_mul_le [Fintype ι] [DecidableEq ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] (hY : IsStrongPosLowerOrthantDepPos Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 < n i) (I : Finset ι) :
    (∫⁻ ω, (∏ i ∈ I, ENNReal.ofReal (Y i ω ^ (-n i))) ∂μ) *
      (∫⁻ ω, (∏ i ∈ Iᶜ, ENNReal.ofReal (Y i ω ^ (-n i))) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω ^ (-n i))) ∂μ :=
  (hY.isStrongPosUpperOrthantDep_rpow_neg hY_pos hn).lintegral_prod_mul_le
    (fun i ↦ (hY_meas i).pow_const (-n i)) (rpow_neg_nn_ae hY_pos n) I

/-- **Automatic subproduct integrability for negative powers under SPLOD**: if `0 < Y i` almost
everywhere and `∏ i, Y i ω ^ (-n i)` (`0 < n i`) is `μ`-integrable under an SPLOD finite
measure `μ`, then every partial product `∏ i ∈ I, Y i ω ^ (-n i)` is `μ`-integrable. -/
theorem IsStrongPosLowerOrthantDepPos.integrable_prod_rpow_neg_of_integrable [Fintype ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] (hY : IsStrongPosLowerOrthantDepPos Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 < n i) (hint : Integrable (fun ω ↦ ∏ i, Y i ω ^ (-n i)) μ)
    (I : Finset ι) : Integrable (fun ω ↦ ∏ i ∈ I, Y i ω ^ (-n i)) μ := by
  classical
  by_cases hμ : μ = 0
  · subst hμ; exact integrable_zero_measure
  · have hnn := rpow_neg_nn_ae hY_pos n
    have h_mul_lt_top := lt_of_le_of_lt (hY.lintegral_rpow_neg_mul_le hY_meas hY_pos hn I)
      (lintegral_ofReal_prod_rpow_neg_lt_top hY_pos n hint)
    have h_ne_top : (∫⁻ ω, ENNReal.ofReal (∏ i ∈ I, Y i ω ^ (-n i)) ∂μ) ≠ ⊤ := by
      rw [lintegral_congr_ae (prod_ofReal_ae hnn I)]; intro htop
      rw [htop, ENNReal.top_mul
        (lintegral_prod_ofReal_rpow_neg_ne_zero hμ hY_meas hY_pos n Iᶜ)] at h_mul_lt_top
      exact lt_irrefl ⊤ h_mul_lt_top
    exact integrable_of_lintegral_ofReal_ne_top
      (Finset.aemeasurable_fun_prod I fun i _ ↦ (hY_meas i).pow_const (-n i))
      (prod_nonneg_ae hnn I) h_ne_top

/-- **Strong partitioned negative-exponent product moment inequality in `ℝ` under SPLOD** whenever
the joint negative-power product is `μ`-integrable. -/
theorem IsStrongPosLowerOrthantDepPos.integral_rpow_neg_mul_le [Fintype ι] [DecidableEq ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] (hY : IsStrongPosLowerOrthantDepPos Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 < n i) (hint : Integrable (fun ω ↦ ∏ i, Y i ω ^ (-n i)) μ)
    (I : Finset ι) :
    (∫ ω, (∏ i ∈ I, Y i ω ^ (-n i)) ∂μ) * (∫ ω, (∏ i ∈ Iᶜ, Y i ω ^ (-n i)) ∂μ) ≤
      ∫ ω, (∏ i, Y i ω ^ (-n i)) ∂μ :=
  (hY.isStrongPosUpperOrthantDep_rpow_neg hY_pos hn).integral_prod_mul_le
    (fun i ↦ (hY_meas i).pow_const (-n i)) (rpow_neg_nn_ae hY_pos n) hint I

/-- **Weak negative-exponent product moment inequality in `ℝ≥0∞` under PLOD**. -/
theorem IsPosLowerOrthantDepPos.prod_lintegral_rpow_neg_le [Fintype ι] {Y : ι → Ω → ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hY : IsPosLowerOrthantDepPos Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 < n i) :
    (∏ i : ι, ∫⁻ ω, ENNReal.ofReal (Y i ω ^ (-n i)) ∂μ) ≤
      ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω ^ (-n i))) ∂μ :=
  (hY.isPosUpperOrthantDep_rpow_neg hY_pos hn).prod_lintegral_le
    (fun i ↦ (hY_meas i).pow_const (-n i)) (rpow_neg_nn_ae hY_pos n)

/-- **Automatic marginal integrability for negative powers under PLOD**: if `0 < Y i` almost
everywhere and `∏ i, Y i ω ^ (-n i)` (`0 < n i`) is `μ`-integrable under a PLOD finite
measure `μ`, then each factor `Y i ω ^ (-n i)` is `μ`-integrable. -/
theorem IsPosLowerOrthantDepPos.integrable_rpow_neg_of_integrable [Fintype ι] {Y : ι → Ω → ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hY : IsPosLowerOrthantDepPos Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 < n i) (hint : Integrable (fun ω ↦ ∏ i, Y i ω ^ (-n i)) μ)
    (i : ι) : Integrable (fun ω ↦ Y i ω ^ (-n i)) μ := by
  classical
  by_cases hμ : μ = 0
  · subst hμ; exact integrable_zero_measure
  · have hnn := rpow_neg_nn_ae hY_pos n
    have h_prod_lt_top := lt_of_le_of_lt (hY.prod_lintegral_rpow_neg_le hY_meas hY_pos hn)
      (lintegral_ofReal_prod_rpow_neg_lt_top hY_pos n hint)
    have h_rest_ne_zero :
        (∏ j ∈ Finset.univ.erase i, ∫⁻ ω, ENNReal.ofReal (Y j ω ^ (-n j)) ∂μ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        simpa using lintegral_prod_ofReal_rpow_neg_ne_zero hμ hY_meas hY_pos n {j}
    have h_ne_top : (∫⁻ ω, ENNReal.ofReal (Y i ω ^ (-n i)) ∂μ) ≠ ⊤ := fun htop ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), htop,
        ENNReal.top_mul h_rest_ne_zero] at h_prod_lt_top
      exact lt_irrefl ⊤ h_prod_lt_top
    exact integrable_of_lintegral_ofReal_ne_top ((hY_meas i).pow_const (-n i)) (hnn i) h_ne_top

/-- **Weak negative-exponent product moment inequality in `ℝ` under PLOD** whenever the joint
negative-power product is `μ`-integrable. -/
theorem IsPosLowerOrthantDepPos.prod_integral_rpow_neg_le [Fintype ι] {Y : ι → Ω → ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hY : IsPosLowerOrthantDepPos Y μ)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < Y i ω)
    {n : ι → ℝ} (hn : ∀ i, 0 < n i) (hint : Integrable (fun ω ↦ ∏ i, Y i ω ^ (-n i)) μ) :
    (∏ i : ι, ∫ ω, Y i ω ^ (-n i) ∂μ) ≤ ∫ ω, (∏ i, Y i ω ^ (-n i)) ∂μ :=
  (hY.isPosUpperOrthantDep_rpow_neg hY_pos hn).prod_integral_le
    (fun i ↦ (hY_meas i).pow_const (-n i)) (rpow_neg_nn_ae hY_pos n) hint

end NegMoments

/-! ### 3. Separation Witnesses on `Fin 3 → Bool` -/
section SeparationWitnesses
private def boolTripleEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun b := (b 0, b 1, b 2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv b := by ext i; fin_cases i <;> rfl

private lemma sum_fin3_bool_eq {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ b : Fin 3 → Bool, f b = f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] + f ![true, false, false] +
      f ![true, false, true] + f ![true, true, false] + f ![true, true, true] := by
  rw [← boolTripleEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolTripleEquiv, Equiv.coe_fn_mk]; abel

private def puodNotSpuodWeightRat (b : Fin 3 → Bool) : ℚ :=
  match b 0, b 1, b 2 with
  | false, false, false | true, true, false => 3 / 16
  | false, true, false | true, false, false => 1 / 16
  | _, _, true => 2 / 16

private lemma puodNotSpuodWeightRat_nonneg (b : Fin 3 → Bool) : 0 ≤ puodNotSpuodWeightRat b := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    simp [puodNotSpuodWeightRat, h0, h1, h2] <;> norm_num

private lemma sum_puodNotSpuodWeightRat : ∑ b : Fin 3 → Bool, puodNotSpuodWeightRat b = 1 := by
  rw [sum_fin3_bool_eq]; simp [puodNotSpuodWeightRat]; norm_num

/-- Atom probabilities on `Fin 3 → Bool` separating PUOD from SPUOD and partitioned moments:
`(3/16, 2/16, 1/16, 2/16, 1/16, 2/16, 3/16, 2/16)` lexicographically by `(b 0, b 1, b 2)`. -/
@[expose] def puodNotSpuodWeight (b : Fin 3 → Bool) : ℝ≥0∞ :=
  match b 0, b 1, b 2 with
  | false, false, false => 3 / 16 | false, false, true  => 2 / 16
  | false, true,  false => 1 / 16 | false, true,  true  => 2 / 16
  | true,  false, false => 1 / 16 | true,  false, true  => 2 / 16
  | true,  true,  false => 3 / 16 | true,  true,  true  => 2 / 16

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.puodNotSpuodWeight`. -/
theorem puodNotSpuodWeight_def : puodNotSpuodWeight = fun b : Fin 3 → Bool ↦
    match b 0, b 1, b 2 with
    | false, false, false => 3 / 16 | false, false, true  => 2 / 16
    | false, true,  false => 1 / 16 | false, true,  true  => 2 / 16
    | true,  false, false => 1 / 16 | true,  false, true  => 2 / 16
    | true,  true,  false => 3 / 16 | true,  true,  true  => 2 / 16 := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.puodNotSpuodWeight`. -/
@[simp, grind =] theorem puodNotSpuodWeight_apply (b : Fin 3 → Bool) :
    puodNotSpuodWeight b = match b 0, b 1, b 2 with
      | false, false, false => 3 / 16 | false, false, true  => 2 / 16
      | false, true,  false => 1 / 16 | false, true,  true  => 2 / 16
      | true,  false, false => 1 / 16 | true,  false, true  => 2 / 16
      | true,  true,  false => 3 / 16 | true,  true,  true  => 2 / 16 := rfl

private lemma puodNotSpuodWeight_eq_ofReal (b : Fin 3 → Bool) :
    puodNotSpuodWeight b = ENNReal.ofReal (puodNotSpuodWeightRat b : ℝ) := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    (rw [puodNotSpuodWeight_apply, h0, h1, h2]; dsimp only
     simp only [puodNotSpuodWeightRat, h0, h1, h2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
       ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 16),
       ENNReal.ofReal_ofNat, ENNReal.ofReal_one])

/-- Total mass of `PaperLib.ProbabilityTheory.puodNotSpuodWeight` on `Fin 3 → Bool`. -/
theorem sum_puodNotSpuodWeight : ∑ b : Fin 3 → Bool, puodNotSpuodWeight b = 1 := by
  simp_rw [puodNotSpuodWeight_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ Rat.cast_nonneg.mpr (puodNotSpuodWeightRat_nonneg b)]
  norm_cast; rw [sum_puodNotSpuodWeightRat]; simp

/-- Probability mass function on `Fin 3 → Bool` with weights
`(3/16, 2/16, 1/16, 2/16, 1/16, 2/16, 3/16, 2/16)`. -/
@[expose] def puodNotSpuodPMF : PMF (Fin 3 → Bool) :=
  PMF.ofFintype puodNotSpuodWeight sum_puodNotSpuodWeight

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.puodNotSpuodPMF`. -/
theorem puodNotSpuodPMF_def :
    puodNotSpuodPMF = PMF.ofFintype puodNotSpuodWeight sum_puodNotSpuodWeight := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.puodNotSpuodPMF`. -/
@[simp, grind =] theorem puodNotSpuodPMF_apply (b : Fin 3 → Bool) :
    puodNotSpuodPMF b = puodNotSpuodWeight b := PMF.ofFintype_apply sum_puodNotSpuodWeight b

/-- Probability measure on `Fin 3 → Bool` induced by
`PaperLib.ProbabilityTheory.puodNotSpuodPMF`. -/
@[expose] def puodNotSpuodMeasure : Measure (Fin 3 → Bool) := puodNotSpuodPMF.toMeasure

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.puodNotSpuodMeasure`. -/
theorem puodNotSpuodMeasure_def : puodNotSpuodMeasure = puodNotSpuodPMF.toMeasure := rfl

/-- `PaperLib.ProbabilityTheory.puodNotSpuodMeasure` is a probability measure. -/
theorem isProbabilityMeasure_puodNotSpuodMeasure : IsProbabilityMeasure puodNotSpuodMeasure :=
  PMF.toMeasure.isProbabilityMeasure puodNotSpuodPMF

/-- Coordinate indicator vector `V i b = 1_{b i = true}` on `Fin 3 → Bool`. -/
@[expose] def puodNotSpuodVec (i : Fin 3) (b : Fin 3 → Bool) : ℝ := if b i then 1 else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.puodNotSpuodVec`. -/
theorem puodNotSpuodVec_def :
    puodNotSpuodVec = fun (i : Fin 3) (b : Fin 3 → Bool) ↦ if b i then 1 else 0 := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.puodNotSpuodVec`. -/
@[simp, grind =] theorem puodNotSpuodVec_apply (i : Fin 3) (b : Fin 3 → Bool) :
    puodNotSpuodVec i b = if b i then 1 else 0 := rfl

/-- Measurability of each coordinate of `PaperLib.ProbabilityTheory.puodNotSpuodVec`. -/
theorem measurable_puodNotSpuodVec (i : Fin 3) : Measurable (puodNotSpuodVec i) :=
  Measurable.of_discrete

/-- Nonnegativity of each coordinate of `PaperLib.ProbabilityTheory.puodNotSpuodVec`. -/
theorem puodNotSpuodVec_nonneg (i : Fin 3) (b : Fin 3 → Bool) : 0 ≤ puodNotSpuodVec i b := by
  by_cases h : b i <;> simp [h]

private lemma puodNotSpuodMeasure_event_eq_ofReal_sum (p : (Fin 3 → Bool) → Prop)
    [DecidablePred p] : puodNotSpuodMeasure {b | p b} = ENNReal.ofReal
      ((∑ b : Fin 3 → Bool, if p b then puodNotSpuodWeightRat b else 0 : ℚ) : ℝ) := by
  rw [puodNotSpuodMeasure_def, PMF.toMeasure_apply_fintype]
  have hsum : (∑ b : Fin 3 → Bool, {b | p b}.indicator (⇑puodNotSpuodPMF) b) =
      ∑ b : Fin 3 → Bool,
        ENNReal.ofReal ((if p b then puodNotSpuodWeightRat b else 0 : ℚ) : ℝ) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : p b
    · have hb' : b ∈ {b | p b} := hb
      rw [Set.indicator_of_mem hb', puodNotSpuodPMF_apply, puodNotSpuodWeight_eq_ofReal]; simp [hb]
    · simp [hb]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg]
  · norm_cast
  · intro b _; split_ifs
    · exact Rat.cast_nonneg.mpr (puodNotSpuodWeightRat_nonneg b)
    · exact Rat.cast_nonneg.mpr le_rfl

private lemma puodNotSpuodMeasure_event_eq_rat (p : (Fin 3 → Bool) → Prop) [DecidablePred p]
    (q : ℚ) (hq : (∑ b : Fin 3 → Bool, if p b then puodNotSpuodWeightRat b else 0) = q) :
    puodNotSpuodMeasure {b | p b} = ENNReal.ofReal (q : ℝ) := by
  rw [puodNotSpuodMeasure_event_eq_ofReal_sum, hq]

private lemma ite_bool_le_iff (c : Bool) (r : ℝ) :
    r ≤ (if c then (1 : ℝ) else 0) ↔ (0 < r → c = true) ∧ r ≤ 1 := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h ↦ ⟨fun hlt ↦ absurd hlt (not_lt.mpr h), h.trans zero_le_one⟩,
      fun h ↦ not_lt.mp h.1⟩
  · simp only [↓reduceIte, implies_true, true_and]

/-- **PUOD holds for `PaperLib.ProbabilityTheory.puodNotSpuodVec` under `puodNotSpuodMeasure`**. -/
theorem isPosUpperOrthantDep_puodNotSpuodVec :
    IsPosUpperOrthantDep puodNotSpuodVec puodNotSpuodMeasure := by
  classical
  intro t
  by_cases hle1 : ∀ i, t i ≤ 1
  · let s : Fin 3 → Bool := fun i ↦ decide (0 < t i)
    have hm_eq (i : Fin 3) : puodNotSpuodMeasure {b | t i ≤ puodNotSpuodVec i b} =
        ENNReal.ofReal ((∑ b : Fin 3 → Bool,
          if s i = true → b i = true then puodNotSpuodWeightRat b else 0 : ℚ) : ℝ) := by
      rw [show {b | t i ≤ puodNotSpuodVec i b} = {b | s i = true → b i = true} by
        ext b; simp [s, ite_bool_le_iff, hle1 i], puodNotSpuodMeasure_event_eq_ofReal_sum]
    have hj_eq : puodNotSpuodMeasure {b | ∀ i, t i ≤ puodNotSpuodVec i b} =
        ENNReal.ofReal ((∑ b : Fin 3 → Bool,
          if ∀ i, (s i = true → b i = true) then puodNotSpuodWeightRat b else 0 : ℚ) : ℝ) := by
      rw [show {b | ∀ i, t i ≤ puodNotSpuodVec i b} = {b | ∀ i, (s i = true → b i = true)} by
        ext b; simp [s, ite_bool_le_iff, hle1], puodNotSpuodMeasure_event_eq_ofReal_sum]
    have hrat : (∏ i : Fin 3, ∑ b : Fin 3 → Bool,
          if s i = true → b i = true then puodNotSpuodWeightRat b else 0) ≤
        ∑ b : Fin 3 → Bool,
          if ∀ i, (s i = true → b i = true) then puodNotSpuodWeightRat b else 0 := by
      simp_rw [sum_fin3_bool_eq]; rw [Fin.prod_univ_three]
      cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
        simp [Fin.forall_fin_succ, puodNotSpuodWeightRat, h0, h1, h2] <;> norm_num
    have hnn (i : Fin 3) : (0 : ℝ) ≤ ((∑ b : Fin 3 → Bool,
        if s i = true → b i = true then puodNotSpuodWeightRat b else 0 : ℚ) : ℝ) := by
      exact_mod_cast Finset.sum_nonneg fun b _ ↦ by
        split_ifs <;> [exact puodNotSpuodWeightRat_nonneg b; exact le_rfl]
    simp_rw [hm_eq]; rw [hj_eq, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn i]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hrat)
  · push Not at hle1; obtain ⟨i₀, hi₀⟩ := hle1
    have hempty : {b | t i₀ ≤ puodNotSpuodVec i₀ b} = ∅ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (by by_cases h : b i₀ <;> simp [h]) hi₀
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hempty, measure_empty])]; exact zero_le

/-- **SPUOD fails for `PaperLib.ProbabilityTheory.puodNotSpuodVec` under `puodNotSpuodMeasure`**:
for `I = {0, 1}`, `Iᶜ = {2}`, and `t = (1, 1, 1)`, `5/16 * 1/2 = 5/32 > 1/8`. -/
theorem not_isStrongPosUpperOrthantDep_puodNotSpuodVec :
    ¬ IsStrongPosUpperOrthantDep puodNotSpuodVec puodNotSpuodMeasure := by
  classical
  intro hsp
  have h1 := hsp ({(0 : Fin 3), 1} : Set (Fin 3)) (fun _ ↦ 1)
  have hI : puodNotSpuodMeasure {b | ∀ i ∈ ({(0 : Fin 3), 1} : Set (Fin 3)),
      (1 : ℝ) ≤ puodNotSpuodVec i b} = ENNReal.ofReal ((5 / 16 : ℚ) : ℝ) := by
    rw [show {b | ∀ i ∈ ({(0 : Fin 3), 1} : Set (Fin 3)), (1 : ℝ) ≤ puodNotSpuodVec i b} =
      {b | b 0 = true ∧ b 1 = true} by ext b; simp [ite_bool_le_iff]]
    exact puodNotSpuodMeasure_event_eq_rat _ (5 / 16) (by
      rw [sum_fin3_bool_eq]; simp [puodNotSpuodWeightRat]; norm_num)
  have hIc : puodNotSpuodMeasure {b | ∀ i ∈ ({(0 : Fin 3), 1} : Set (Fin 3))ᶜ,
      (1 : ℝ) ≤ puodNotSpuodVec i b} = ENNReal.ofReal ((1 / 2 : ℚ) : ℝ) := by
    rw [show {b | ∀ i ∈ ({(0 : Fin 3), 1} : Set (Fin 3))ᶜ, (1 : ℝ) ≤ puodNotSpuodVec i b} =
        {b | b 2 = true} by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, puodNotSpuodVec_apply, ite_bool_le_iff, zero_lt_one,
        forall_true_left, le_refl, and_true]
      exact ⟨fun h ↦ h 2 (by decide), fun h i hi ↦ by fin_cases i <;> simp_all⟩]
    exact puodNotSpuodMeasure_event_eq_rat _ (1 / 2) (by
      rw [sum_fin3_bool_eq]; simp [puodNotSpuodWeightRat]; norm_num)
  have hall : puodNotSpuodMeasure {b | ∀ i : Fin 3, (1 : ℝ) ≤ puodNotSpuodVec i b} =
      ENNReal.ofReal ((1 / 8 : ℚ) : ℝ) := by
    rw [show {b | ∀ i : Fin 3, (1 : ℝ) ≤ puodNotSpuodVec i b} = {b | ∀ i : Fin 3, b i = true} by
      ext b; simp [ite_bool_le_iff]]
    exact puodNotSpuodMeasure_event_eq_rat _ (1 / 8) (by
      rw [sum_fin3_bool_eq]; simp [Fin.forall_fin_succ, puodNotSpuodWeightRat]; norm_num)
  rw [hI, hIc, hall, ← ENNReal.ofReal_mul (by norm_num)] at h1
  have hle := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1; norm_num at hle

private lemma integral_prod_puodNotSpuodVec_eq_rat (S : Finset (Fin 3)) :
    ∫ b, (∏ i ∈ S, puodNotSpuodVec i b) ∂puodNotSpuodMeasure = ((∑ b : Fin 3 → Bool,
      puodNotSpuodWeightRat b * ∏ i ∈ S, (if b i then (1 : ℚ) else 0) : ℚ) : ℝ) := by
  rw [puodNotSpuodMeasure_def, PMF.integral_eq_sum]
  have hterm (b : Fin 3 → Bool) : (puodNotSpuodPMF b).toReal • ∏ i ∈ S, puodNotSpuodVec i b =
      ((puodNotSpuodWeightRat b * ∏ i ∈ S, (if b i then (1 : ℚ) else 0) : ℚ) : ℝ) := by
    rw [puodNotSpuodPMF_apply, puodNotSpuodWeight_eq_ofReal,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (puodNotSpuodWeightRat_nonneg b)), smul_eq_mul,
      Rat.cast_mul, Rat.cast_prod]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by cases h : b i <;> simp [h]
  simp_rw [hterm]; norm_cast

/-- **Partitioned first-moment inequality fails for `PaperLib.ProbabilityTheory.puodNotSpuodVec`**:
for `I = {0, 1}`, `𝔼[V_0 V_1 V_2] = 1/8 < 5/32 = 𝔼[V_0 V_1] · 𝔼[V_2]`. -/
theorem integral_prod_puodNotSpuodVec_lt_mul :
    ∫ b, (∏ i, puodNotSpuodVec i b) ∂puodNotSpuodMeasure <
      (∫ b, (∏ i ∈ ({(0 : Fin 3), 1} : Finset (Fin 3)), puodNotSpuodVec i b) ∂puodNotSpuodMeasure) *
      (∫ b, (∏ i ∈ ({(0 : Fin 3), 1} : Finset (Fin 3))ᶜ, puodNotSpuodVec i b)
        ∂puodNotSpuodMeasure) := by
  rw [integral_prod_puodNotSpuodVec_eq_rat Finset.univ,
    integral_prod_puodNotSpuodVec_eq_rat ({(0 : Fin 3), 1} : Finset (Fin 3)),
    integral_prod_puodNotSpuodVec_eq_rat ({(0 : Fin 3), 1} : Finset (Fin 3))ᶜ]
  have hc : ({(0 : Fin 3), 1} : Finset (Fin 3))ᶜ = {2} := by decide
  rw [hc]; simp_rw [sum_fin3_bool_eq]; simp [Fin.prod_univ_three, puodNotSpuodWeightRat]; norm_num

/-- **Existential separation between PUOD and partitioned moment inequalities**. -/
theorem exists_isPosUpperOrthantDep_not_strong_moment :
    ∃ (μ : Measure (Fin 3 → Bool)) (V : Fin 3 → (Fin 3 → Bool) → ℝ) (I : Finset (Fin 3)),
      IsProbabilityMeasure μ ∧ (∀ i, Measurable (V i)) ∧ (∀ i ω, 0 ≤ V i ω) ∧
        IsPosUpperOrthantDep V μ ∧ ¬ IsStrongPosUpperOrthantDep V μ ∧
        ∫ ω, (∏ i, V i ω) ∂μ < (∫ ω, (∏ i ∈ I, V i ω) ∂μ) * (∫ ω, (∏ i ∈ Iᶜ, V i ω) ∂μ) :=
  ⟨puodNotSpuodMeasure, puodNotSpuodVec, {0, 1}, isProbabilityMeasure_puodNotSpuodMeasure,
    measurable_puodNotSpuodVec, puodNotSpuodVec_nonneg, isPosUpperOrthantDep_puodNotSpuodVec,
    not_isStrongPosUpperOrthantDep_puodNotSpuodVec, integral_prod_puodNotSpuodVec_lt_mul⟩

/-- **Non-vacuity witness for SPUOD on `Fin 3 → Bool`**. -/
theorem exists_isStrongPosUpperOrthantDep_bool :
    ∃ (μ : Measure (Fin 3 → Bool)) (V : Fin 3 → (Fin 3 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ (∀ i, Measurable (V i)) ∧ (∀ i ω, 0 ≤ V i ω) ∧
        IsStrongPosUpperOrthantDep V μ := by
  let x₀ : Fin 3 → Bool := fun _ ↦ true
  refine ⟨Measure.dirac x₀, puodNotSpuodVec, Measure.dirac.isProbabilityMeasure,
    measurable_puodNotSpuodVec, puodNotSpuodVec_nonneg, fun I t ↦ ?_⟩
  by_cases hall : ∀ i, t i ≤ puodNotSpuodVec i x₀
  · rw [Measure.dirac_apply_of_mem fun i _ ↦ hall i,
      Measure.dirac_apply_of_mem fun i _ ↦ hall i, Measure.dirac_apply_of_mem hall, one_mul]
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have h0 (S : Set (Fin 3)) (hiS : i₀ ∈ S) :
        (Measure.dirac x₀) {b | ∀ i ∈ S, t i ≤ puodNotSpuodVec i b} = 0 := by
      have hnot : x₀ ∉ {b | ∀ i ∈ S, t i ≤ puodNotSpuodVec i b} := by
        simp only [Set.mem_ofPred_eq, not_forall]; exact ⟨i₀, hiS, not_le.mpr hi₀⟩
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hnot]
    by_cases hi₀I : i₀ ∈ I
    · rw [h0 I hi₀I, zero_mul]; exact zero_le
    · rw [h0 Iᶜ hi₀I, mul_zero]; exact zero_le

end SeparationWitnesses

end PaperLib.ProbabilityTheory
