module

public import PaperLib.Probability.RandomMeasure.GammaRandomMeasure.Basic

import PaperLib.Probability.Moments.MarkovKrein.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Moments.Covariance
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Moments, Covariance Calculus, and Real-Line Witnesses for Gamma Random Measures

Campbell intensity and first-moment formulas, finite-order `L^p` integrability and exact
polynomial, variance, covariance, and disjoint product moments of set evaluations, linear-functional
`L^p` integrability, variance, and covariance calculus via uniqueness in law to the Poisson
Lévy–Itô jump-integral representation, and domain-authentic positive and negative witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.IsGammaRandomMeasure.bind_eq`,
  `ProbabilityTheory.IsGammaRandomMeasure.lintegral_lintegral_eq`,
  `ProbabilityTheory.IsGammaRandomMeasure.ae_integrable`,
  `ProbabilityTheory.IsGammaRandomMeasure.integrable_integral`,
  `ProbabilityTheory.IsGammaRandomMeasure.integral_integral_eq`
- `ProbabilityTheory.IsGammaRandomMeasure.memLp_real_apply`,
  `ProbabilityTheory.IsGammaRandomMeasure.integrable_real_apply`,
  `ProbabilityTheory.IsGammaRandomMeasure.integral_real_apply`,
  `ProbabilityTheory.IsGammaRandomMeasure.integral_pow_real_apply`,
  `ProbabilityTheory.IsGammaRandomMeasure.integral_sq_real_apply`,
  `ProbabilityTheory.IsGammaRandomMeasure.variance_real_apply`,
  `ProbabilityTheory.IsGammaRandomMeasure.covariance_real_apply_of_disjoint`,
  `ProbabilityTheory.IsGammaRandomMeasure.covariance_real_apply`,
  `ProbabilityTheory.IsGammaRandomMeasure.integral_mul_real_apply`,
  `ProbabilityTheory.IsGammaRandomMeasure.integral_prod_pow_real_apply`
- `ProbabilityTheory.IsGammaRandomMeasure.memLp_integral`,
  `ProbabilityTheory.IsGammaRandomMeasure.covariance_integral`,
  `ProbabilityTheory.IsGammaRandomMeasure.variance_integral`
- `ProbabilityTheory.isGammaRandomMeasure_gammaDirichletLaw_restrict_Icc_volume`,
  `ProbabilityTheory.isGammaRandomMeasure_levyItoJumpMeasure_restrict_Icc_volume`,
  `ProbabilityTheory.not_isGammaRandomMeasure_const_restrict_Icc_volume`,
  `ProbabilityTheory.IsDirichletProcess.not_isGammaRandomMeasure`
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Campbell formulas, moments, `L^p` integrability, and covariance calculus -/

section MomentsAndCovariance

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {G : Ω → Measure X} {α : Measure X}

private lemma memLp_id_gammaMeasure_of_ne_top {a : ℝ} (ha : 0 < a) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp id p (gammaMeasure a 1) := by
  let _ := isProbabilityMeasure_gammaMeasure ha one_pos
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  · have hint : Integrable (fun x : ℝ ↦ x ^ p.toReal) (gammaMeasure a 1) :=
      (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha one_pos p.toReal).mpr
        (by linarith [ENNReal.toReal_nonneg (a := p)])
    have hae : (fun x : ℝ ↦ ‖x‖ₑ ^ p.toReal) =ᵐ[gammaMeasure a 1] fun x ↦ ‖x ^ p.toReal‖ₑ :=
      (ae_pos_gammaMeasure a 1).mono fun x hx ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal hx.le, Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.le _),
          ENNReal.ofReal_rpow_of_nonneg hx.le ENNReal.toReal_nonneg]
    have hlt : ∫⁻ x : ℝ, ‖x‖ₑ ^ p.toReal ∂gammaMeasure a 1 < ∞ := by
      rw [lintegral_congr_ae hae]; exact hint.2
    exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp aestronglyMeasurable_id).mpr hlt

/-- For every measurable set `A` and finite exponent `p ≠ ⊤`, `ω ↦ (G ω).real A` belongs to
`L^p(P)`. -/
theorem IsGammaRandomMeasure.memLp_real_apply (h : IsGammaRandomMeasure P G α)
    {A : Set X} (hA : MeasurableSet A) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ (G ω).real A) p P := by
  let _ := h.isProbabilityMeasure
  let _ := h.isFiniteMeasure_base
  by_cases hαA : α A = 0
  · exact (MemLp.zero).ae_eq (h.ae_real_apply_eq_zero hA hαA).symm
  · have hpos : 0 < α.real A := ENNReal.toReal_pos hαA (measure_ne_top α A)
    exact (h.hasLaw_real_apply hA hpos).memLp (memLp_id_gammaMeasure_of_ne_top hpos hp)

/-- For every measurable set `A`, `ω ↦ (G ω).real A` is `P`-integrable. -/
theorem IsGammaRandomMeasure.integrable_real_apply (h : IsGammaRandomMeasure P G α)
    {A : Set X} (hA : MeasurableSet A) : Integrable (fun ω ↦ (G ω).real A) P :=
  memLp_one_iff_integrable.mp (h.memLp_real_apply hA 1 ENNReal.one_ne_top)

/-- **First moment of a gamma random measure evaluation.** For every measurable set `A`,
`∫ ω, (G ω).real A ∂P = α.real A`. -/
theorem IsGammaRandomMeasure.integral_real_apply (h : IsGammaRandomMeasure P G α)
    {A : Set X} (hA : MeasurableSet A) : ∫ ω, (G ω).real A ∂P = α.real A := by
  let _ := h.isFiniteMeasure_base
  by_cases hαA : α A = 0
  · rw [integral_congr_ae (h.ae_real_apply_eq_zero hA hαA)]; simp [measureReal_def, hαA]
  · have hpos : 0 < α.real A := ENNReal.toReal_pos hαA (measure_ne_top α A)
    have hm := (h.hasLaw_real_apply hA hpos).integral_comp
      (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    simpa only [Function.comp_def, TauCeti.Probability.integral_id_gammaMeasure hpos one_pos,
      div_one] using hm

/-- **Intensity measure of a gamma random measure.** The Giry mixture `P.bind G` equals `α`. -/
theorem IsGammaRandomMeasure.bind_eq (h : IsGammaRandomMeasure P G α) : P.bind G = α := by
  let _ := h.isFiniteMeasure_base
  ext A hA
  rw [Measure.bind_apply hA h.measurable.aemeasurable]
  have hae : (fun ω ↦ ENNReal.ofReal ((G ω).real A)) =ᵐ[P] fun ω ↦ G ω A :=
    (h.ae_apply_ne_top A).mono fun ω hω ↦ by
      dsimp only; rw [measureReal_def, ENNReal.ofReal_toReal hω]
  rw [← lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (h.integrable_real_apply hA)
      (ae_of_all _ fun _ ↦ measureReal_nonneg),
    h.integral_real_apply hA, ofReal_measureReal]

/-- **Campbell's formula for nonnegative measurable functions.** -/
theorem IsGammaRandomMeasure.lintegral_lintegral_eq (h : IsGammaRandomMeasure P G α)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂G ω ∂P = ∫⁻ x, f x ∂α := by
  rw [← Measure.lintegral_bind h.measurable.aemeasurable (h.bind_eq ▸ hf.aemeasurable), h.bind_eq]

/-- Every `α`-integrable Banach-valued function `f` is `G ω`-integrable for `P`-almost every `ω`. -/
theorem IsGammaRandomMeasure.ae_integrable {E : Type*} [NormedAddCommGroup E]
    (h : IsGammaRandomMeasure P G α) {f : X → E} (hf : Integrable f α) :
    ∀ᵐ ω ∂P, Integrable f (G ω) := by
  have hbind : Integrable f (P.bind G) := h.bind_eq ▸ hf
  exact ((Measure.integrable_bind_iff h.measurable hbind.1).mp hbind).1

/-- For every `α`-integrable Banach-valued function `f`, the random integral
`ω ↦ ∫ x, f x ∂G ω` is `P`-integrable. -/
theorem IsGammaRandomMeasure.integrable_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : IsGammaRandomMeasure P G α) {f : X → E} (hf : Integrable f α) :
    Integrable (fun ω ↦ ∫ x, f x ∂G ω) P :=
  Measure.integrable_integral_bind h.measurable (h.bind_eq ▸ hf)

/-- **Bochner Campbell formula for a gamma random measure.** For every `α`-integrable Banach-valued
function `f`, `∫ ω, (∫ x, f x ∂G ω) ∂P = ∫ x, f x ∂α`. -/
theorem IsGammaRandomMeasure.integral_integral_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : IsGammaRandomMeasure P G α) {f : X → E} (hf : Integrable f α) :
    ∫ ω, (∫ x, f x ∂G ω) ∂P = ∫ x, f x ∂α := by
  rw [← Measure.integral_bind h.measurable.aemeasurable (h.bind_eq ▸ hf), h.bind_eq]

private lemma gamma_add_nat_div_gamma {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) / Real.Gamma a = ∏ k ∈ Finset.range n, (a + k) := by
  induction n with
  | zero => simp [(Real.Gamma_pos_of_pos ha).ne']
  | succ n ih =>
    have hpos : 0 < a + (n : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', Finset.prod_range_succ,
      mul_div_assoc, mul_comm (a + (n : ℝ)), ih]

/-- **Raw polynomial moments of a gamma random measure evaluation.** For any measurable set `A` and
`n : ℕ`, `∫ ω, (G ω).real A ^ n ∂P = ∏ k ∈ Finset.range n, (α.real A + k)`. -/
theorem IsGammaRandomMeasure.integral_pow_real_apply (h : IsGammaRandomMeasure P G α)
    {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    ∫ ω, (G ω).real A ^ n ∂P = ∏ k ∈ Finset.range n, (α.real A + k) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isFiniteMeasure_base
  by_cases hαA : α A = 0
  · have hae : (fun ω ↦ (G ω).real A ^ n) =ᵐ[P] fun _ ↦ (0 : ℝ) ^ n :=
      (h.ae_real_apply_eq_zero hA hαA).mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    have hAr : α.real A = 0 := by simp [measureReal_def, hαA]
    cases n with
    | zero => simp
    | succ m =>
      rw [zero_pow (Nat.succ_ne_zero m), hAr]
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) (by simp)).symm
  · have hpos : 0 < α.real A := ENNReal.toReal_pos hαA (measure_ne_top α A)
    have hm := (h.hasLaw_real_apply hA hpos).integral_comp
      (f := fun x : ℝ ↦ x ^ n) (continuous_pow n).measurable.aestronglyMeasurable
    simp only [Function.comp_def, TauCeti.Probability.integral_pow_gammaMeasure hpos one_pos n,
      one_pow, mul_one] at hm
    exact hm.trans (gamma_add_nat_div_gamma hpos n)

/-- **Second raw moment of a gamma random measure evaluation.** -/
theorem IsGammaRandomMeasure.integral_sq_real_apply (h : IsGammaRandomMeasure P G α)
    {A : Set X} (hA : MeasurableSet A) :
    ∫ ω, (G ω).real A ^ 2 ∂P = α.real A * (α.real A + 1) := by
  have h2 := h.integral_pow_real_apply hA 2
  simpa [Finset.prod_range_succ] using h2

/-- **Variance of a gamma random measure evaluation.** For every measurable set `A`,
`Var[fun ω ↦ (G ω).real A; P] = α.real A`. -/
theorem IsGammaRandomMeasure.variance_real_apply (h : IsGammaRandomMeasure P G α)
    {A : Set X} (hA : MeasurableSet A) :
    Var[fun ω ↦ (G ω).real A; P] = α.real A := by
  let _ := h.isProbabilityMeasure
  rw [variance_eq_sub (h.memLp_real_apply hA 2 ENNReal.ofNat_ne_top)]
  change (∫ ω, (G ω).real A ^ 2 ∂P) - (∫ ω, (G ω).real A ∂P) ^ 2 = α.real A
  rw [h.integral_sq_real_apply hA, h.integral_real_apply hA]
  ring

/-- **Disjoint covariance of a gamma random measure.** Disjoint measurable sets have zero
covariance. -/
theorem IsGammaRandomMeasure.covariance_real_apply_of_disjoint (h : IsGammaRandomMeasure P G α)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    cov[fun ω ↦ (G ω).real A, fun ω ↦ (G ω).real B; P] = 0 :=
  ((h.isCompletelyRandomMeasure.indepFun hA hB hAB).comp
    ENNReal.measurable_toReal ENNReal.measurable_toReal).covariance_eq_zero
    (h.memLp_real_apply hA 2 ENNReal.ofNat_ne_top)
    (h.memLp_real_apply hB 2 ENNReal.ofNat_ne_top)

/-- **General covariance of a gamma random measure.** For any measurable sets `A, B`,
`cov[fun ω ↦ (G ω).real A, fun ω ↦ (G ω).real B; P] = α.real (A ∩ B)`. -/
theorem IsGammaRandomMeasure.covariance_real_apply (h : IsGammaRandomMeasure P G α)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[fun ω ↦ (G ω).real A, fun ω ↦ (G ω).real B; P] = α.real (A ∩ B) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isFiniteMeasure_base
  have hAs : MeasurableSet (A \ B) := hA.diff hB
  have hBs : MeasurableSet (B \ A) := hB.diff hA
  have hAB : MeasurableSet (A ∩ B) := hA.inter hB
  have haeA : (fun ω ↦ (G ω).real A) =ᵐ[P]
      ((fun ω ↦ (G ω).real (A \ B)) + fun ω ↦ (G ω).real (A ∩ B)) :=
    h.ae_isFiniteMeasure.mono fun ω hωfin ↦ by
      let _ := hωfin; exact (measureReal_sdiff_add_inter hB).symm
  have haeB : (fun ω ↦ (G ω).real B) =ᵐ[P]
      ((fun ω ↦ (G ω).real (B \ A)) + fun ω ↦ (G ω).real (A ∩ B)) :=
    h.ae_isFiniteMeasure.mono fun ω hωfin ↦ by
      let _ := hωfin; rw [inter_comm]; exact (measureReal_sdiff_add_inter hA).symm
  have hmAs := h.memLp_real_apply hAs 2 ENNReal.ofNat_ne_top
  have hmBs := h.memLp_real_apply hBs 2 ENNReal.ofNat_ne_top
  have hmAB := h.memLp_real_apply hAB 2 ENNReal.ofNat_ne_top
  rw [TauCeti.covariance_congr_ae haeA haeB,
    covariance_add_left hmAs hmAB (hmBs.add hmAB),
    covariance_add_right hmAs hmBs hmAB, covariance_add_right hmAB hmBs hmAB,
    covariance_self hmAB.aemeasurable,
    h.covariance_real_apply_of_disjoint hAs hBs disjoint_sdiff_sdiff,
    h.covariance_real_apply_of_disjoint hAs hAB (disjoint_sdiff_left.mono_right inter_subset_right),
    h.covariance_real_apply_of_disjoint hAB hBs (disjoint_sdiff_right.mono_left inter_subset_left),
    h.variance_real_apply hAB, zero_add, zero_add, zero_add]

/-- **Mixed second moment of a gamma random measure.** For any measurable sets `A, B`,
`∫ ω, (G ω).real A * (G ω).real B ∂P = α.real A * α.real B + α.real (A ∩ B)`. -/
theorem IsGammaRandomMeasure.integral_mul_real_apply (h : IsGammaRandomMeasure P G α)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ ω, (G ω).real A * (G ω).real B ∂P = α.real A * α.real B + α.real (A ∩ B) := by
  let _ := h.isProbabilityMeasure
  have hcov := covariance_eq_sub (h.memLp_real_apply hA 2 ENNReal.ofNat_ne_top)
    (h.memLp_real_apply hB 2 ENNReal.ofNat_ne_top)
  simp only [Pi.mul_apply] at hcov
  rw [h.covariance_real_apply hA hB, h.integral_real_apply hA, h.integral_real_apply hB] at hcov
  linarith

/-- **Joint polynomial moments over pairwise disjoint measurable sets.** -/
theorem IsGammaRandomMeasure.integral_prod_pow_real_apply {ι : Type*} [Fintype ι]
    (h : IsGammaRandomMeasure P G α) {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (k : ι → ℕ) :
    ∫ ω, (∏ i, (G ω).real (A i) ^ k i) ∂P =
      ∏ i, ∏ j ∈ Finset.range (k i), (α.real (A i) + j) := by
  let _ := h.isProbabilityMeasure
  let e := Fintype.equivFin ι
  have hind : iIndepFun (fun i ω ↦ (G ω).real (A i)) P :=
    ((h.isCompletelyRandomMeasure.iIndepFun (A := fun j ↦ A (e.symm j)) (fun j ↦ hA _)
      fun _ _ hij ↦ hd (e.symm.injective.ne hij)).of_precomp e.symm.surjective).comp
      (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)
  rw [hind.integral_fun_prod_comp (f := fun i x ↦ x ^ k i)
    (fun i ↦ (h.measurable_real_apply (hA i)).aemeasurable)
    (fun i ↦ (continuous_pow (k i)).measurable.aestronglyMeasurable)]
  exact Finset.prod_congr rfl fun i _ ↦ h.integral_pow_real_apply (hA i) (k i)

/-- **`L^p(P)` integrability of bounded measurable linear functionals.** For any bounded measurable
function `f : X → ℝ` and any finite `p ≠ ⊤`, `ω ↦ ∫ x, f x ∂G ω` belongs to `L^p(P)`. -/
theorem IsGammaRandomMeasure.memLp_integral (h : IsGammaRandomMeasure P G α)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ ∫ x, f x ∂G ω) p P := by
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hmeas : Measurable fun ω ↦ ∫ x, f x ∂G ω :=
    (PaperLib.ProbabilityTheory.measurable_integral_real hf).comp h.measurable
  refine ((h.memLp_real_apply MeasurableSet.univ p hp).const_mul M).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [h.ae_isFiniteMeasure] with ω hω
  let _ := hω
  have hfi : Integrable f (G ω) := Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hfb x).trans (le_max_left C 0))
  have hle : ‖∫ x, f x ∂G ω‖ ≤ ∫ x, M ∂G ω :=
    (norm_integral_le_integral_norm f).trans
      (integral_mono hfi.norm (integrable_const M) fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hfb x).trans (le_max_left C 0))
  rw [integral_const, smul_eq_mul, mul_comm] at hle
  simpa [Real.norm_of_nonneg (mul_nonneg hM measureReal_nonneg)] using hle

private lemma integrable_id_standardGammaLevyMeasure :
    Integrable (fun y : ℝ ↦ y) standardGammaLevyMeasure := by
  let _ := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  rw [standardGammaLevyMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    measurable_standardGammaLevyDensity.aemeasurable
    (ae_of_all _ standardGammaLevyDensity_nonneg)]
  have hgamma1 : Integrable (gammaPDFReal 1 1) volume := by
    have h1 := (TauCeti.Probability.integrable_gammaMeasure_iff zero_lt_one zero_lt_one
      (g := fun _ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
    simpa only [smul_eq_mul, mul_one] using h1
  refine hgamma1.congr ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy
  rcases lt_or_gt_of_ne hy with hy0 | hy0
  · simp [gammaPDFReal, standardGammaLevyDensity_of_nonpos hy0.le, hy0.not_ge]
  · simp only [gammaPDFReal_of_nonneg hy0.le,
      standardGammaLevyDensity_of_pos hy0, smul_eq_mul, Real.one_rpow,
      Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul]
    field_simp [hy0.ne']

private lemma integrable_and_integral_sq_standardGammaLevyMeasure :
    Integrable (fun y : ℝ ↦ y ^ 2) standardGammaLevyMeasure ∧
      ∫ y : ℝ, y ^ 2 ∂standardGammaLevyMeasure = 1 := by
  let _ := isProbabilityMeasure_gammaMeasure two_pos one_pos
  have hgamma2 : Integrable (gammaPDFReal 2 1) volume := by
    have h1 := (TauCeti.Probability.integrable_gammaMeasure_iff two_pos one_pos
      (g := fun _ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
    simpa only [smul_eq_mul, mul_one] using h1
  have hae : gammaPDFReal 2 1 =ᵐ[volume] fun y : ℝ ↦ standardGammaLevyDensity y • y ^ 2 := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy
    rcases lt_or_gt_of_ne hy with hy0 | hy0
    · simp [gammaPDFReal, standardGammaLevyDensity_of_nonpos hy0.le, hy0.not_ge]
    · simp only [gammaPDFReal_of_nonneg hy0.le,
        standardGammaLevyDensity_of_pos hy0, smul_eq_mul]
      rw [Real.one_rpow, Real.Gamma_two, div_one,
        one_mul, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      field_simp [hy0.ne']
  rw [standardGammaLevyMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      measurable_standardGammaLevyDensity.aemeasurable
      (ae_of_all _ standardGammaLevyDensity_nonneg),
    TauCeti.Probability.integral_withDensity_ofReal
      measurable_standardGammaLevyDensity.aemeasurable
      (ae_of_all _ standardGammaLevyDensity_nonneg)]
  refine ⟨hgamma2.congr hae, (integral_congr_ae hae.symm).trans ?_⟩
  have hint2 := TauCeti.Probability.integral_gammaMeasure_eq two_pos one_pos (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at hint2
  exact hint2.symm

private lemma integrable_and_integral_sq_map_toNNReal :
    Integrable (fun y : ℝ≥0 ↦ (y : ℝ)) (standardGammaLevyMeasure.map Real.toNNReal) ∧
      Integrable (fun y : ℝ≥0 ↦ (y : ℝ) ^ 2) (standardGammaLevyMeasure.map Real.toNNReal) ∧
      ∫ y : ℝ≥0, (y : ℝ) ^ 2 ∂(standardGammaLevyMeasure.map Real.toNNReal) = 1 := by
  have hpos_ae : ∀ᵐ y ∂standardGammaLevyMeasure, 0 < y := by
    rw [ae_iff]; exact measure_mono_null (fun y hy ↦ not_lt.mp hy) standardGammaLevyMeasure_Iic_zero
  have hm1 : Measurable fun y : ℝ≥0 ↦ (y : ℝ) := NNReal.continuous_coe.measurable
  have hm2 : Measurable fun y : ℝ≥0 ↦ (y : ℝ) ^ 2 := (continuous_pow 2).measurable.comp hm1
  have hae1 : (fun y : ℝ ↦ (y.toNNReal : ℝ)) =ᵐ[standardGammaLevyMeasure] fun y ↦ y :=
    hpos_ae.mono fun y hy ↦ Real.coe_toNNReal y hy.le
  have hae2 : (fun y : ℝ ↦ (y.toNNReal : ℝ) ^ 2) =ᵐ[standardGammaLevyMeasure] fun y ↦ y ^ 2 :=
    hpos_ae.mono fun y hy ↦ by dsimp only; rw [Real.coe_toNNReal y hy.le]
  have ⟨hi2, hint2⟩ := integrable_and_integral_sq_standardGammaLevyMeasure
  refine ⟨(integrable_map_measure hm1.aestronglyMeasurable
      measurable_real_toNNReal.aemeasurable).mpr
        (integrable_id_standardGammaLevyMeasure.congr hae1.symm),
    (integrable_map_measure hm2.aestronglyMeasurable
      measurable_real_toNNReal.aemeasurable).mpr (hi2.congr hae2.symm), ?_⟩
  rw [integral_map measurable_real_toNNReal.aemeasurable hm2.aestronglyMeasurable,
    integral_congr_ae hae2, hint2]

private lemma integrable_and_memLp_gammaPointIntensity {α : Measure X} [IsFiniteMeasure α]
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) :
    Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * f p.1) (gammaPointIntensity α) ∧
      MemLp (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * f p.1) 2 (gammaPointIntensity α) := by
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hmeas : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * f p.1 :=
    (NNReal.continuous_coe.measurable.comp measurable_snd).mul (hf.comp measurable_fst)
  obtain ⟨hρ1, hρ2, _⟩ := integrable_and_integral_sq_map_toNNReal
  rw [gammaPointIntensity_def]
  refine ⟨((integrable_const M).mul_prod hρ1).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_),
    (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
      (((integrable_const (M ^ 2)).mul_prod hρ2).mono'
        (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_))⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg p.2.coe_nonneg, mul_comm (p.2 : ℝ)]
    exact mul_le_mul_of_nonneg_right ((hfb p.1).trans (le_max_left C 0)) p.2.coe_nonneg
  · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm ((p.2 : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hfb p.1).trans (le_max_left C 0)) 2

/-- **Covariance formula for bounded measurable linear functionals.** For any bounded measurable
functions `f, g : X → ℝ`,
`cov[fun ω ↦ ∫ x, f x ∂G ω, fun ω ↦ ∫ x, g x ∂G ω; P] = ∫ x, f x * g x ∂α`. -/
theorem IsGammaRandomMeasure.covariance_integral (h : IsGammaRandomMeasure P G α)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Cf Cg : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hgb : ∀ x, |g x| ≤ Cg) :
    cov[fun ω ↦ ∫ x, f x ∂G ω, fun ω ↦ ∫ x, g x ∂G ω; P] = ∫ x, f x * g x ∂α := by
  let _ := h.isProbabilityMeasure
  let _ := h.isFiniteMeasure_base
  have hLI := isGammaRandomMeasure_levyItoJumpMeasure h.base_univ_ne_zero
  have hmap : P.map G =
      (gammaPointIntensity α).poissonLaw.map (Measure.levyItoJumpMeasure 0) :=
    h.map_eq hLI
  let If : Measure X → ℝ := fun μ ↦ ∫ x, f x ∂μ
  let Ig : Measure X → ℝ := fun μ ↦ ∫ x, g x ∂μ
  have hIf : Measurable If := PaperLib.ProbabilityTheory.measurable_integral_real hf
  have hIg : Measurable Ig := PaperLib.ProbabilityTheory.measurable_integral_real hg
  have hcov_eq : cov[fun ω ↦ ∫ x, f x ∂G ω, fun ω ↦ ∫ x, g x ∂G ω; P] =
      cov[fun ω ↦ ∫ x, f x ∂Measure.levyItoJumpMeasure 0 ω,
          fun ω ↦ ∫ x, g x ∂Measure.levyItoJumpMeasure 0 ω;
          (gammaPointIntensity α).poissonLaw] := by
    change cov[If ∘ G, Ig ∘ G; P] =
      cov[If ∘ Measure.levyItoJumpMeasure 0, Ig ∘ Measure.levyItoJumpMeasure 0;
        (gammaPointIntensity α).poissonLaw]
    rw [← covariance_map hIf.aestronglyMeasurable hIg.aestronglyMeasurable
        h.measurable.aemeasurable,
      hmap, covariance_map hIf.aestronglyMeasurable hIg.aestronglyMeasurable
        (Measure.measurable_levyItoJumpMeasure 0).aemeasurable]
  have hpois := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun u hu ↦ Measure.laplaceFunctional_poissonLaw (gammaPointIntensity α) hu
  obtain ⟨hf1, hf2⟩ := integrable_and_memLp_gammaPointIntensity (α := α) hf hfb
  obtain ⟨hg1, hg2⟩ := integrable_and_memLp_gammaPointIntensity (α := α) hg hgb
  have hcov_LI := hpois.covariance_integral_levyItoJumpMeasure (μ₀ := (0 : Measure X))
    hf hg (integrable_zero_measure) (integrable_zero_measure) hf1 hg1 hf2 hg2
  dsimp only [id_eq] at hcov_LI
  obtain ⟨_, _, hint_rho2⟩ := integrable_and_integral_sq_map_toNNReal
  rw [hcov_eq, hcov_LI, gammaPointIntensity_def,
    show (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) ^ 2 * f p.1 * g p.1) =
      fun p : X × ℝ≥0 ↦ (f p.1 * g p.1) * (p.2 : ℝ) ^ 2 from funext fun p ↦ by ring,
    integral_prod_mul (fun x ↦ f x * g x) (fun y : ℝ≥0 ↦ (y : ℝ) ^ 2),
    hint_rho2, mul_one]

/-- **Variance formula for bounded measurable linear functionals.** For any bounded measurable
function `f : X → ℝ`, `Var[fun ω ↦ ∫ x, f x ∂G ω; P] = ∫ x, f x ^ 2 ∂α`. -/
theorem IsGammaRandomMeasure.variance_integral (h : IsGammaRandomMeasure P G α)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) :
    Var[fun ω ↦ ∫ x, f x ∂G ω; P] = ∫ x, f x ^ 2 ∂α := by
  have hmeas : Measurable fun ω ↦ ∫ x, f x ∂G ω :=
    (PaperLib.ProbabilityTheory.measurable_integral_real hf).comp h.measurable
  rw [← covariance_self hmeas.aemeasurable, h.covariance_integral hf hf hfb hfb]
  simp_rw [sq]

end MomentsAndCovariance

/-! ### Positive and negative domain-authentic witnesses on `ℝ` -/

section Witnesses

private lemma volume_restrict_Icc_zero_one_univ :
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- **Positive witness 1 on `ℝ`.** The canonical Tsilevich–Vershik–Yor law
`gammaDirichletLaw (volume|_[0, 1])` realizes a gamma random measure on `ℝ` with base measure
`volume.restrict (Icc 0 1)`. -/
theorem isGammaRandomMeasure_gammaDirichletLaw_restrict_Icc_volume :
    IsGammaRandomMeasure (gammaDirichletLaw ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)))
      id ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
  isGammaRandomMeasure_id_gammaDirichletLaw
    (by rw [volume_restrict_Icc_zero_one_univ]; exact one_ne_zero)
    (by rw [volume_restrict_Icc_zero_one_univ]; exact ENNReal.one_lt_top)

/-- **Positive witness 2 on `ℝ`.** The Poisson Lévy–Itô jump-integral law under
`(gammaPointIntensity (volume|_[0, 1])).poissonLaw` realizes a gamma random measure on `ℝ` with
base measure `volume.restrict (Icc 0 1)`. -/
theorem isGammaRandomMeasure_levyItoJumpMeasure_restrict_Icc_volume :
    IsGammaRandomMeasure
      (gammaPointIntensity ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).poissonLaw
      (Measure.levyItoJumpMeasure 0)
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [volume_restrict_Icc_zero_one_univ]; exact ENNReal.one_lt_top⟩
  exact isGammaRandomMeasure_levyItoJumpMeasure
    (by rw [volume_restrict_Icc_zero_one_univ]; exact one_ne_zero)

/-- **Negative witness on `ℝ`.** On any probability space `(Ω, P)`, the deterministic constant
random measure `ω ↦ volume.restrict (Icc 0 1)` is not a gamma random measure with base measure
`volume.restrict (Icc 0 1)`. -/
theorem not_isGammaRandomMeasure_const_restrict_Icc_volume {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsGammaRandomMeasure P (fun _ : Ω ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  intro h
  have hvar := h.variance_real_apply MeasurableSet.univ
  have hconst : Var[fun _ : Ω ↦ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).real univ; P] =
      0 := by
    rw [variance_eq_integral aemeasurable_const]; simp
  rw [hconst, measureReal_def, volume_restrict_Icc_zero_one_univ, ENNReal.toReal_one] at hvar
  exact zero_ne_one hvar

/-- **Separation from Dirichlet processes.** No Dirichlet process `D ~ DP(β)` on any measurable
space is ever a gamma random measure with base measure `β`. -/
theorem IsDirichletProcess.not_isGammaRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {D : Ω → Measure X} {β : Measure X}
    (h : IsDirichletProcess P D β) :
    ¬ IsGammaRandomMeasure P D β := by
  intro hG
  let _ := h.isProbabilityMeasure
  have hae : (fun ω ↦ (D ω).real univ) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    h.ae_isProbabilityMeasure.mono fun ω hωP ↦ by
      let _ := hωP; simp [measureReal_def]
  have hvar := hG.variance_real_apply MeasurableSet.univ
  have hconst : Var[fun _ : Ω ↦ (1 : ℝ); P] = 0 := by
    rw [variance_eq_integral aemeasurable_const]; simp
  rw [variance_congr hae, hconst] at hvar
  exact h.real_univ_pos.ne' hvar.symm

end Witnesses

end ProbabilityTheory
