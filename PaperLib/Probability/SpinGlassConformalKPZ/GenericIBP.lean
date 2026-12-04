module

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedParisiLower
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiEnvelope

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Envelope Derivative, Concentration, and Gaussian Integration by Parts for Mixed $p$-Spin

Proves Parisi envelope derivative wrt `β_p`, `L¹` Gibbs field concentration, and `ibp_full`.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

lemma aestronglyMeasurable_finset_prod_real {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ ∏ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | @insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
      (.of_forall fun ω ↦ (Finset.prod_insert (f := fun i ↦ f i ω) hi).symm)

private lemma hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert i s hi ih =>
    have hprod := (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine (hprod.congr_of_eventuallyEq (.of_forall fun t ↦ Finset.prod_insert hi)).congr_deriv ?_
    rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum, mul_comm (f' i)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    have hne : i ∉ s.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert hne]
    ring

section EnvelopeAndField

lemma parisiVariationalInf_update_eq_sq {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (h s : ℝ) :
    parisiVariationalInf (Function.update β p s) h =
      parisiVariationalInf (Function.update β p (Real.sqrt (s ^ 2))) h := by
  have h1 := parisiVariationalInf_update_sq_eq (isAdmissiblePSpinWeights_update hβ p s) hp h
  simpa only [Function.update_idem, Function.update_self] using h1.symm

lemma hasDerivAt_parisiVariationalInf_update {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (k : ℕ) (h : ℝ)
    {ζ₀ : ParisiMeasure} (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h) :
    HasDerivAt (fun s : ℝ ↦ parisiVariationalInf (Function.update β (k + 2) s) h)
      (β (k + 2) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
        ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))))
      (β (k + 2)) := by
  have hsq : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * β (k + 2)) Set.univ (β (k + 2)) :=
    ((hasDerivAt_pow 2 (β (k + 2))).congr_deriv (by ring)).hasDerivWithinAt
  have hV := hasDerivWithinAt_parisiVariationalInf_update_sq hβ hpos (by omega : 2 ≤ k + 2) h hζ₀
  have hcomp := hV.comp (β (k + 2)) (h := fun s : ℝ ↦ s ^ 2) hsq
    (fun s _ ↦ Set.mem_Ici.mpr (sq_nonneg s))
  have hcongr :
      ((fun t : ℝ ↦ parisiVariationalInf (Function.update β (k + 2) (Real.sqrt t)) h) ∘
        fun s : ℝ ↦ s ^ 2) =
        fun s : ℝ ↦ parisiVariationalInf (Function.update β (k + 2) s) h := by
    ext s; exact (parisiVariationalInf_update_eq_sq hβ (by omega : 2 ≤ k + 2) h s).symm
  rw [hcongr, hasDerivWithinAt_univ] at hcomp
  refine hcomp.congr_deriv ?_
  ring

/-- Infinite product standard Gaussian disorder measure on `PSpinCouplingIndex N → ℝ`. -/
noncomputable def pInf (N : ℕ) : Measure (PSpinCouplingIndex N → ℝ) :=
  Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1

instance instIsProbabilityMeasurePInf (N : ℕ) : IsProbabilityMeasure (pInf N) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Coordinate evaluation functional for the infinite-product Gaussian disorder. -/
noncomputable def gInf (N : ℕ) (idx : PSpinCouplingIndex N)
    (ω : PSpinCouplingIndex N → ℝ) : ℝ := ω idx

@[simp] lemma gInf_apply (N : ℕ) (idx : PSpinCouplingIndex N)
    (ω : PSpinCouplingIndex N → ℝ) : gInf N idx ω = ω idx := rfl

lemma isStandardGaussianDisorder_gInf (N : ℕ) :
    IsStandardGaussianDisorder (pInf N) (gInf N) :=
  isStandardGaussianDisorder_infinitePi N

/-- Single `(k + 2)`-spin interaction field with unit weight on the infinite-product space. -/
noncomputable def pSpinFieldK (N k : ℕ) (σ : Fin N → Bool)
    (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
  pSpinTerm (Function.update (0 : ℕ → ℝ) (k + 2) 1) (gInf N) k σ ω

lemma pSpinFieldK_def (N k : ℕ) (σ : Fin N → Bool) (ω : PSpinCouplingIndex N → ℝ) :
    pSpinFieldK N k σ ω = (1 / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
      ∑ idx : Fin (k + 2) → Fin N, ω ⟨k, idx⟩ * ∏ r : Fin (k + 2), isingSpin (σ (idx r)) := by
  simp [pSpinFieldK, pSpinTerm_def, gInf]

private lemma pSpinTerm_single_eq {N : ℕ} {Ω : Type*} (c : ℝ) (k : ℕ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (m : ℕ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinTerm (Function.update (0 : ℕ → ℝ) (k + 2) c) g m σ ω =
      if m = k then c * pSpinTerm (Function.update (0 : ℕ → ℝ) (k + 2) 1) g k σ ω else 0 := by
  by_cases hm : m = k
  · subst hm; simp [pSpinTerm_def]; ring
  · have hm2 : m + 2 ≠ k + 2 := by omega
    simp [hm, pSpinTerm_def]

private lemma pSpinHamiltonian_single_eq {N : ℕ} {Ω : Type*} (c : ℝ) (k : ℕ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinHamiltonian (Function.update (0 : ℕ → ℝ) (k + 2) c) g σ ω =
      c * pSpinTerm (Function.update (0 : ℕ → ℝ) (k + 2) 1) g k σ ω := by
  rw [pSpinHamiltonian_def, tsum_eq_single k (fun m hm ↦ by
    have hm2 : m + 2 ≠ k + 2 := by omega
    simp [pSpinTerm_def, Function.update_of_ne hm2])]
  simp [pSpinTerm_def, div_eq_mul_inv, mul_assoc]

private lemma isAdmissiblePSpinWeights_single (k : ℕ) (c : ℝ) :
    IsAdmissiblePSpinWeights (Function.update (0 : ℕ → ℝ) (k + 2) c) :=
  isAdmissiblePSpinWeights_update isAdmissiblePSpinWeights_zero (k + 2) c

private lemma memLp_pSpinTerm_inf (N : ℕ) (β : ℕ → ℝ) (k : ℕ) (σ : Fin N → Bool) :
    MemLp (pSpinTerm β (gInf N) k σ) 2 (pInf N) := by
  let β₁ := Function.update (0 : ℕ → ℝ) (k + 2) (β (k + 2))
  have hadm := isAdmissiblePSpinWeights_single k (β (k + 2))
  have hlaw := hasLaw_pSpinHamiltonian hadm (isStandardGaussianDisorder_gInf N) σ
  have hfn : pSpinHamiltonian β₁ (gInf N) σ = pSpinTerm β (gInf N) k σ := by
    ext ω; rw [pSpinHamiltonian_single_eq]; simp [pSpinTerm_def, gInf]; ring
  rw [hfn] at hlaw
  have hm2 : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞)
      (gaussianReal 0 (((N : ℝ) * pSpinCovSeries β₁ 1).toNNReal)) :=
    memLp_id_gaussianReal 2
  rw [← hlaw.map_eq] at hm2
  simpa using hm2.comp_of_map hlaw.aemeasurable

private lemma eLpNorm_pSpinTerm_inf (N : ℕ) (β : ℕ → ℝ) (k : ℕ) (σ : Fin N → Bool) :
    eLpNorm (pSpinTerm β (gInf N) k σ) 2 (pInf N) =
      ENNReal.ofReal (Real.sqrt N * |β (k + 2)|) := by
  let β₁ := Function.update (0 : ℕ → ℝ) (k + 2) (β (k + 2))
  have hadm := isAdmissiblePSpinWeights_single k (β (k + 2))
  have hlaw := hasLaw_pSpinHamiltonian hadm (isStandardGaussianDisorder_gInf N) σ
  have hfn : pSpinHamiltonian β₁ (gInf N) σ = pSpinTerm β (gInf N) k σ := by
    ext ω; rw [pSpinHamiltonian_single_eq]; simp [pSpinTerm_def, gInf]; ring
  rw [hfn] at hlaw
  have hcov : pSpinCovSeries β₁ 1 = (β (k + 2)) ^ 2 := by
    rw [pSpinCovSeries_one, tsum_eq_single k (fun m hm ↦ by
      simp [β₁, Function.update_of_ne (show m + 2 ≠ k + 2 by omega)])]
    simp [β₁]
  have hm := memLp_pSpinTerm_inf N β k σ
  have heq := hm.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hi : ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ pSpinTerm β (gInf N) k σ) ω ∂(pInf N) =
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (((N : ℝ) * (β (k + 2)) ^ 2).toNNReal) :=
    (hcov ▸ hlaw).integral_comp (continuous_pow 2).aestronglyMeasurable
  have hvar : Var[id; gaussianReal 0 (((N : ℝ) * (β (k + 2)) ^ 2).toNNReal)] =
      (((N : ℝ) * (β (k + 2)) ^ 2).toNNReal : ℝ) := variance_id_gaussianReal
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero,
    Real.coe_toNNReal _ (by positivity : 0 ≤ (N : ℝ) * (β (k + 2)) ^ 2)] at hvar
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at heq
  rw [heq, show (∫ ω, (pSpinTerm β (gInf N) k σ ω) ^ 2 ∂(pInf N)) =
      (N : ℝ) * (β (k + 2)) ^ 2 from hi.trans hvar,
    ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]

lemma ae_summable_pSpinTerm_inf {N : ℕ} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (k : ℕ) :
    ∀ᵐ ω ∂(pInf N), ∀ σ : Fin N → Bool,
      Summable fun m : ℕ ↦ pSpinTerm (Function.update β (k + 2) 0) (gInf N) m σ ω := by
  have hβ0 := isAdmissiblePSpinWeights_update hβ (k + 2) 0
  rw [ae_all_iff]
  intro σ
  have hne : ∑' m : ℕ, eLpNorm (pSpinTerm (Function.update β (k + 2) 0) (gInf N) m σ) 2 (pInf N) ≠
      ∞ := by
    simp_rw [eLpNorm_pSpinTerm_inf]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (hβ0.summable_abs.mul_left (Real.sqrt N))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hne]
    with ω hω using hω.of_norm

lemma measurable_pSpinFieldK (N k : ℕ) (σ : Fin N → Bool) :
    Measurable (pSpinFieldK N k σ) := by
  have heq : pSpinFieldK N k σ = fun ω ↦ (1 / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
      ∑ idx : Fin (k + 2) → Fin N, ω ⟨k, idx⟩ * ∏ r : Fin (k + 2), isingSpin (σ (idx r)) :=
    funext (pSpinFieldK_def N k σ)
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun idx _ ↦
    (measurable_pi_apply (⟨k, idx⟩ : PSpinCouplingIndex N)).mul measurable_const)

lemma integrable_sum_abs_pSpinFieldK (N k : ℕ) :
    Integrable (fun ω ↦ ∑ σ : Fin N → Bool, |pSpinFieldK N k σ ω|) (pInf N) :=
  integrable_finsetSum Finset.univ fun σ _ ↦
    ((memLp_pSpinTerm_inf N (Function.update (0 : ℕ → ℝ) (k + 2) 1) k σ).integrable
      one_le_two).norm

lemma pSpinHamiltonian_update_eq {N : ℕ} {β : ℕ → ℝ} (k : ℕ) (σ : Fin N → Bool)
    {ω : PSpinCouplingIndex N → ℝ}
    (hsumm : Summable fun m : ℕ ↦ pSpinTerm (Function.update β (k + 2) 0) (gInf N) m σ ω)
    (s : ℝ) :
    pSpinHamiltonian (Function.update β (k + 2) s) (gInf N) σ ω =
      pSpinHamiltonian (Function.update β (k + 2) 0) (gInf N) σ ω + s * pSpinFieldK N k σ ω := by
  have hterm : ∀ m : ℕ,
      pSpinTerm (Function.update β (k + 2) s) (gInf N) m σ ω =
        pSpinTerm (Function.update β (k + 2) 0) (gInf N) m σ ω +
          if m = k then s * pSpinFieldK N k σ ω else 0 := fun m ↦ by
    by_cases hm : m = k
    · subst hm; simp [pSpinFieldK_def, pSpinTerm_def, gInf]; ring
    · have hm2 : m + 2 ≠ k + 2 := by omega
      simp [hm, pSpinTerm_def]
  have hsingle : Summable fun m : ℕ ↦ if m = k then s * pSpinFieldK N k σ ω else 0 :=
    summable_of_ne_finset_zero (s := {k}) fun m hm ↦ by simp at hm; simp [hm]
  rw [pSpinHamiltonian_def, pSpinHamiltonian_def]
  simp_rw [hterm]
  rw [hsumm.tsum_add hsingle,
    tsum_eq_single k (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Normalized Gibbs expectation of the single `(k + 2)`-spin interaction field. -/
noncomputable def pSpinGibbsFieldK (N k : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ * pSpinFieldK N k σ ω

lemma aemeasurable_pSpinHamiltonian_inf {N : ℕ} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (σ : Fin N → Bool) :
    AEMeasurable (pSpinHamiltonian β (gInf N) σ) (pInf N) :=
  (hasLaw_pSpinHamiltonian hβ (isStandardGaussianDisorder_gInf N) σ).aemeasurable

lemma integrable_pSpinGibbsFieldK {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    Integrable (pSpinGibbsFieldK N k β h) (pInf N) := by
  have haeZ : AEMeasurable (pSpinPartition β (gInf N) h) (pInf N) :=
    Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
      Real.measurable_exp.comp_aemeasurable
        ((aemeasurable_pSpinHamiltonian_inf hβ σ).add_const _)
  have haeW (σ : Fin N → Bool) : AEMeasurable (fun ω ↦ pSpinGibbsWeight β (gInf N) h ω σ)
      (pInf N) :=
    (Real.measurable_exp.comp_aemeasurable
      ((aemeasurable_pSpinHamiltonian_inf hβ σ).add_const _)).div haeZ
  have haeD : AEMeasurable (pSpinGibbsFieldK N k β h) (pInf N) :=
    (Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
      (haeW σ).mul (measurable_pSpinFieldK N k σ).aemeasurable).const_mul _
  refine ((integrable_sum_abs_pSpinFieldK N k).const_mul (1 / (N : ℝ))).mono'
    haeD.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, pSpinGibbsFieldK, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun σ _ ↦ ?_)) (by positivity)
  rw [abs_mul, abs_of_nonneg (pSpinGibbsWeight_nonneg β (gInf N) h ω σ)]
  have hw1 : pSpinGibbsWeight β (gInf N) h ω σ ≤ 1 := by
    simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
      (f := fun τ ↦ pSpinGibbsWeight β (gInf N) h ω τ)
      (fun τ _ ↦ pSpinGibbsWeight_nonneg β (gInf N) h ω τ) (Finset.mem_univ σ)
  exact mul_le_of_le_one_left (abs_nonneg _) hw1

end EnvelopeAndField

section ConvexDerivativeConc

private lemma logSumExp_linear_deriv_bounds {N : ℕ} (hN : 1 ≤ N)
    (a b : (Fin N → Bool) → ℝ) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let φ : ℝ → ℝ := fun u ↦ (1 / (N : ℝ)) * Real.log (∑ σ, Real.exp (a σ + u * b σ))
    let w : ℝ → (Fin N → Bool) → ℝ := fun u σ ↦
      Real.exp (a σ + u * b σ) / ∑ τ, Real.exp (a τ + u * b τ)
    let φ' : ℝ → ℝ := fun u ↦ (1 / (N : ℝ)) * ∑ σ, w u σ * b σ
    (φ s - φ (s - δ)) / δ ≤ φ' s ∧ φ' s ≤ (φ (s + δ) - φ s) / δ := by
  intro φ w φ'
  have hZ_pos (u : ℝ) : 0 < ∑ τ : Fin N → Bool, Real.exp (a τ + u * b τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn (u : ℝ) (σ : Fin N → Bool) : 0 ≤ w u σ :=
    div_nonneg (Real.exp_pos _).le (hZ_pos u).le
  have hw_sum (u : ℝ) : ∑ σ : Fin N → Bool, w u σ = 1 := by
    simp only [w, ← Finset.sum_div]; exact div_self (hZ_pos u).ne'
  have hexp_d (σ : Fin N → Bool) (u : ℝ) :
      HasDerivAt (fun t ↦ Real.exp (a σ + t * b σ)) (Real.exp (a σ + u * b σ) * b σ) u := by
    have hl : HasDerivAt (fun t : ℝ ↦ a σ + t * b σ) (b σ) u := by
      simpa using ((hasDerivAt_id u).mul_const (b σ)).const_add (a σ)
    simpa only [mul_comm] using hl.exp
  have hZ_d (u : ℝ) :
      HasDerivAt (fun t ↦ ∑ σ : Fin N → Bool, Real.exp (a σ + t * b σ))
        (∑ σ : Fin N → Bool, Real.exp (a σ + u * b σ) * b σ) u :=
    HasDerivAt.fun_sum fun σ _ ↦ hexp_d σ u
  have hφ_d (u : ℝ) : HasDerivAt φ (φ' u) u := by
    refine (((hZ_d u).log (hZ_pos u).ne').const_mul (1 / (N : ℝ))).congr_deriv ?_
    dsimp only [φ', w]
    rw [Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; ring
  have hw_d (σ : Fin N → Bool) (u : ℝ) :
      HasDerivAt (fun t ↦ w t σ)
        (w u σ * (b σ - ∑ τ : Fin N → Bool, w u τ * b τ)) u := by
    refine ((hexp_d σ u).div (hZ_d u) (hZ_pos u).ne').congr_deriv ?_
    set Z := ∑ τ : Fin N → Bool, Real.exp (a τ + u * b τ)
    have hsum : (∑ τ : Fin N → Bool, w u τ * b τ) =
        (∑ τ : Fin N → Bool, Real.exp (a τ + u * b τ) * b τ) / Z := by
      simp only [w, Z, Finset.sum_div]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
    dsimp only [w]
    rw [hsum]
    dsimp only [Z]
    field_simp [(hZ_pos u).ne']
  have hφ'_d (u : ℝ) :
      HasDerivAt φ'
        ((1 / (N : ℝ)) *
          ∑ σ : Fin N → Bool, w u σ * (b σ - ∑ τ : Fin N → Bool, w u τ * b τ) ^ 2) u := by
    have hsum : HasDerivAt (fun t ↦ ∑ σ : Fin N → Bool, w t σ * b σ)
        (∑ σ : Fin N → Bool, (w u σ * (b σ - ∑ τ, w u τ * b τ)) * b σ) u :=
      HasDerivAt.fun_sum fun σ _ ↦ (hw_d σ u).mul_const (b σ)
    refine (hsum.const_mul (1 / (N : ℝ))).congr_deriv ?_
    congr 1
    set m : ℝ := ∑ τ : Fin N → Bool, w u τ * b τ
    have hid : ∑ σ : Fin N → Bool, (w u σ * (b σ - m)) * b σ -
        ∑ σ : Fin N → Bool, w u σ * (b σ - m) ^ 2 = 0 := by
      have hterm (σ : Fin N → Bool) :
          (w u σ * (b σ - m)) * b σ - w u σ * (b σ - m) ^ 2 =
            m * (w u σ * b σ) - m ^ 2 * w u σ := by ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum u, mul_one]
      change m * m - m ^ 2 = 0; ring
    linarith
  have hmono : Monotone φ' := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hφ'_d u).differentiableAt) fun u ↦ ?_
    rw [(hφ'_d u).deriv]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hw_nn u σ) (sq_nonneg _))
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : s - δ < s)
    (fun u _ ↦ (hφ_d u).continuousAt.continuousWithinAt)
    (fun u _ ↦ hφ_d u)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : s < s + δ)
    (fun u _ ↦ (hφ_d u).continuousAt.continuousWithinAt)
    (fun u _ ↦ hφ_d u)
  have h1 : (φ s - φ (s - δ)) / δ = φ' c₁ := by
    have : s - (s - δ) = δ := by ring
    simpa [this] using hslope₁.symm
  have h2 : (φ (s + δ) - φ s) / δ = φ' c₂ := by
    have : (s + δ) - s = δ := by ring
    simpa [this] using hslope₂.symm
  exact ⟨h1 ▸ hmono hc₁.2.le, h2 ▸ (hmono hc₂.1.le)⟩

lemma pSpinRandomFreeEnergy_deriv_bounds {N : ℕ} (hN : 1 ≤ N)
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (k : ℕ) (h : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let s := β (k + 2)
    ∀ᵐ ω ∂(pInf N),
      (pSpinRandomFreeEnergy β (gInf N) h ω -
          pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω) / δ ≤
        pSpinGibbsFieldK N k β h ω ∧
      pSpinGibbsFieldK N k β h ω ≤
        (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          pSpinRandomFreeEnergy β (gInf N) h ω) / δ := by
  intro s
  filter_upwards [ae_summable_pSpinTerm_inf (N := N) hβ k] with ω hω
  let a : (Fin N → Bool) → ℝ := fun σ ↦
    pSpinHamiltonian (Function.update β (k + 2) 0) (gInf N) σ ω + h * ∑ i : Fin N, isingSpin (σ i)
  let b : (Fin N → Bool) → ℝ := fun σ ↦ pSpinFieldK N k σ ω
  have hφ_eq (u : ℝ) :
      pSpinRandomFreeEnergy (Function.update β (k + 2) u) (gInf N) h ω =
        (1 / (N : ℝ)) * Real.log (∑ σ : Fin N → Bool, Real.exp (a σ + u * b σ)) := by
    simp only [pSpinRandomFreeEnergy_def, pSpinPartition_def]
    congr 2
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [pSpinHamiltonian_update_eq k σ (hω σ) u]
    dsimp only [a, b]; ring_nf
  have hupd_self : Function.update β (k + 2) s = β := by simp [s]
  have hw_eq (σ : Fin N → Bool) :
      pSpinGibbsWeight β (gInf N) h ω σ =
        Real.exp (a σ + s * b σ) / ∑ τ : Fin N → Bool, Real.exp (a τ + s * b τ) := by
    simp only [pSpinGibbsWeight_def, pSpinPartition_def]
    have hH (τ : Fin N → Bool) :
        pSpinHamiltonian β (gInf N) τ ω + h * ∑ i : Fin N, isingSpin (τ i) = a τ + s * b τ := by
      have hs := pSpinHamiltonian_update_eq k τ (hω τ) s
      rw [hupd_self] at hs
      rw [hs]; dsimp only [a, b]; ring
    simp_rw [hH]
  have hbd := logSumExp_linear_deriv_bounds hN a b s hδ
  have hφ_s := hφ_eq s
  rw [hupd_self] at hφ_s
  dsimp only at hbd; rw [← hφ_s, ← hφ_eq (s - δ), ← hφ_eq (s + δ)] at hbd
  simpa only [pSpinGibbsFieldK, ← hw_eq] using hbd

private lemma abs_integral_pSpinGibbsFieldK_bounds {N : ℕ} (hN : 1 ≤ N)
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (k : ℕ) (h : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let s := β (k + 2)
    let FN (u : ℝ) : ℝ := pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h
    let D := pSpinGibbsFieldK N k β h
    let mN := ∫ ω, D ω ∂(pInf N)
    (FN s - FN (s - δ)) / δ ≤ mN ∧ mN ≤ (FN (s + δ) - FN s) / δ ∧
      ∫ ω, |D ω - mN| ∂(pInf N) ≤
        (2 / δ) * (
          (∫ ω, |pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
            FN (s + δ)| ∂(pInf N)) +
          (∫ ω, |pSpinRandomFreeEnergy β (gInf N) h ω - FN s| ∂(pInf N))) +
        2 * ((FN (s + δ) - FN s) / δ - (FN s - FN (s - δ)) / δ) := by
  intro s FN D mN
  have hdis := isStandardGaussianDisorder_gInf N
  have hβ_plus := isAdmissiblePSpinWeights_update hβ (k + 2) (s + δ)
  have hβ_minus := isAdmissiblePSpinWeights_update hβ (k + 2) (s - δ)
  have hupd_self : Function.update β (k + 2) s = β := by simp [s]
  have hf_int (u : ℝ) (hu : IsAdmissiblePSpinWeights (Function.update β (k + 2) u)) :
      Integrable (pSpinRandomFreeEnergy (Function.update β (k + 2) u) (gInf N) h) (pInf N) :=
    (memLp_pSpinRandomFreeEnergy hu hdis h).integrable one_le_two
  have hfs := hf_int s (isAdmissiblePSpinWeights_update hβ (k + 2) s)
  have hfp := hf_int (s + δ) hβ_plus
  have hfm := hf_int (s - δ) hβ_minus
  have hD := integrable_pSpinGibbsFieldK hN k hβ h
  have hbd := pSpinRandomFreeEnergy_deriv_bounds hN hβ k h hδ
  have hL_int : Integrable (fun ω ↦
      (pSpinRandomFreeEnergy β (gInf N) h ω -
        pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω) / δ)
      (pInf N) :=
    ((hupd_self ▸ hfs).sub hfm).div_const δ
  have hR_int : Integrable (fun ω ↦
      (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
        pSpinRandomFreeEnergy β (gInf N) h ω) / δ) (pInf N) :=
    (hfp.sub (hupd_self ▸ hfs)).div_const δ
  have hL_eq : (∫ ω, (pSpinRandomFreeEnergy β (gInf N) h ω -
      pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω) / δ ∂(pInf N)) =
      (FN s - FN (s - δ)) / δ := by
    rw [integral_div, integral_sub (hupd_self ▸ hfs) hfm]
    simp only [FN, hupd_self, integral_pSpinRandomFreeEnergy]
  have hR_eq : (∫ ω, (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
      pSpinRandomFreeEnergy β (gInf N) h ω) / δ ∂(pInf N)) =
      (FN (s + δ) - FN s) / δ := by
    rw [integral_div, integral_sub hfp (hupd_self ▸ hfs)]
    simp only [FN, hupd_self, integral_pSpinRandomFreeEnergy]
  have hm_lo : (FN s - FN (s - δ)) / δ ≤ mN := by
    rw [← hL_eq]
    exact integral_mono_ae hL_int hD (hbd.mono fun _ hw ↦ hw.1)
  have hm_hi : mN ≤ (FN (s + δ) - FN s) / δ := by
    rw [← hR_eq]
    exact integral_mono_ae hD hR_int (hbd.mono fun _ hw ↦ hw.2)
  refine ⟨hm_lo, hm_hi, ?_⟩
  let X : (PSpinCouplingIndex N → ℝ) → ℝ := fun ω ↦ D ω - mN
  let Y : (PSpinCouplingIndex N → ℝ) → ℝ := fun ω ↦
    (|pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω - FN (s + δ)| +
      |pSpinRandomFreeEnergy β (gInf N) h ω - FN s|) / δ +
    ((FN (s + δ) - FN s) / δ - (FN s - FN (s - δ)) / δ)
  have hX_int : Integrable X (pInf N) := hD.sub (integrable_const mN)
  have hX_zero : ∫ ω, X ω ∂(pInf N) = 0 := by
    dsimp only [X]
    rw [integral_sub hD (integrable_const mN), integral_const, probReal_univ, one_smul, sub_self]
  have hY_int : Integrable Y (pInf N) :=
    (((hfp.sub (integrable_const _)).abs.add
      ((hupd_self ▸ hfs).sub (integrable_const _)).abs).div_const δ).add (integrable_const _)
  have hXY_ae : ∀ᵐ ω ∂(pInf N), max (X ω) 0 ≤ Y ω := by
    filter_upwards [hbd] with ω hω
    refine max_le ?_ ?_
    · have h1 : D ω ≤ (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          pSpinRandomFreeEnergy β (gInf N) h ω) / δ := hω.2
      have h2 : (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          FN (s + δ)) - (pSpinRandomFreeEnergy β (gInf N) h ω - FN s) ≤
          |pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω - FN (s + δ)| +
          |pSpinRandomFreeEnergy β (gInf N) h ω - FN s| := by
        linarith [le_abs_self
          (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω - FN (s + δ)),
          neg_abs_le (pSpinRandomFreeEnergy β (gInf N) h ω - FN s)]
      have h3 : (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          pSpinRandomFreeEnergy β (gInf N) h ω) / δ - (FN (s + δ) - FN s) / δ ≤
          (|pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω - FN (s + δ)| +
            |pSpinRandomFreeEnergy β (gInf N) h ω - FN s|) / δ := by
        rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ hδ.le
        linarith
      dsimp only [X, Y]
      linarith
    · exact add_nonneg (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hδ.le)
        (by linarith)
  have habs_eq : (fun ω ↦ |X ω|) = fun ω ↦ 2 * max (X ω) 0 - X ω := by
    ext ω
    rcases le_total (X ω) 0 with hle | hge
    · rw [abs_of_nonpos hle, max_eq_right hle]; ring
    · rw [abs_of_nonneg hge, max_eq_left hge]; ring
  have hmax_int : Integrable (fun ω ↦ max (X ω) 0) (pInf N) :=
    ((hX_int.abs.add hX_int).div_const 2).congr (.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]
      rcases le_total (X ω) 0 with hle | hge
      · rw [abs_of_nonpos hle, max_eq_right hle]; ring
      · rw [abs_of_nonneg hge, max_eq_left hge]; ring)
  have hI_le : ∫ ω, |X ω| ∂(pInf N) ≤ 2 * ∫ ω, Y ω ∂(pInf N) := by
    rw [habs_eq, integral_sub (hmax_int.const_mul 2) hX_int, hX_zero, sub_zero,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae hmax_int hY_int hXY_ae) zero_le_two
  have hY_eq : 2 * ∫ ω, Y ω ∂(pInf N) =
      (2 / δ) * (
        (∫ ω, |pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          FN (s + δ)| ∂(pInf N)) +
        (∫ ω, |pSpinRandomFreeEnergy β (gInf N) h ω - FN s| ∂(pInf N))) +
      2 * ((FN (s + δ) - FN s) / δ - (FN s - FN (s - δ)) / δ) := by
    dsimp only [Y]
    have h1 : Integrable (fun ω ↦
        |pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          FN (s + δ)|) (pInf N) := (hfp.sub (integrable_const (FN (s + δ)))).abs
    have h2 : Integrable (fun ω ↦
        |pSpinRandomFreeEnergy β (gInf N) h ω - FN s|) (pInf N) :=
      ((hupd_self ▸ hfs).sub (integrable_const (FN s))).abs
    have h12 : Integrable (fun ω ↦
        (|pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω - FN (s + δ)| +
          |pSpinRandomFreeEnergy β (gInf N) h ω - FN s|) / δ) (pInf N) :=
      (h1.add h2).div_const δ
    rw [integral_add h12 (integrable_const _), integral_div, integral_add h1 h2,
      integral_const, probReal_univ, one_smul]
    ring
  exact hI_le.trans_eq hY_eq

lemma tendsto_integral_abs_pSpinGibbsFieldK_sub {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (k : ℕ) (h : ℝ)
    {ζ₀ : ParisiMeasure} (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h) :
    Tendsto (fun N ↦ ∫ ω, |pSpinGibbsFieldK N k β h ω -
        ∫ ω', pSpinGibbsFieldK N k β h ω' ∂(pInf N)| ∂(pInf N))
      atTop (𝓝 0) := by
  let s := β (k + 2)
  let Φ (u : ℝ) : ℝ := parisiVariationalInf (Function.update β (k + 2) u) h
  let L : ℝ := s * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
    ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
  have hΦ_deriv : HasDerivAt Φ L s := hasDerivAt_parisiVariationalInf_update hβ hpos k h hζ₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_d := hasDerivAt_iff_tendsto_slope.mp hΦ_deriv
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_d
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hlim_d (ε / 16) (by positivity)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have h_pos_d : |(Φ (s + δ) - Φ s) / δ - L| < ε / 16 := by
    have hne : s + δ ∈ ({s}ᶜ : Set ℝ) := by simp [hδ.ne']
    have hdt : dist (s + δ) s < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact half_lt_self hδ₀
    simpa [slope_def_field, Real.dist_eq] using hδ₀_spec hne hdt
  have h_neg_d : |(Φ s - Φ (s - δ)) / δ - L| < ε / 16 := by
    have hne : s - δ ∈ ({s}ᶜ : Set ℝ) := by simp [hδ.ne']
    have hdt : dist (s - δ) s < δ₀ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact half_lt_self hδ₀
    have hsl := hδ₀_spec hne hdt
    have hid : slope Φ s (s - δ) = (Φ s - Φ (s - δ)) / δ := by
      rw [slope_def_field]; field_simp [hδ.ne']; ring
    simpa [hid, Real.dist_eq] using hsl
  have hupd_self : Function.update β (k + 2) s = β := by simp [s]
  have hF_lim (u : ℝ) :
      Tendsto (fun N ↦ pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h)
        atTop (𝓝 (Φ u)) :=
    tendsto_pSpinFreeEnergy_seq_parisiVariationalInf.{0} (isAdmissiblePSpinWeights_update hβ _ u)
      h _ (fun N ↦ pInf N) (fun N ↦ gInf N) (fun N _ ↦ isStandardGaussianDisorder_gInf N)
  have hev_F (u : ℝ) : ∀ᶠ N in atTop,
      |pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h - Φ u| <
        ε * δ / 32 := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hF_lim u) (ε * δ / 32) (by positivity)
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN⟩
  have hconc_lim (u : ℝ) (hu : IsAdmissiblePSpinWeights (Function.update β (k + 2) u)) :
      ∀ᶠ N in atTop,
        ∫ ω, |pSpinRandomFreeEnergy (Function.update β (k + 2) u) (gInf N) h ω -
          pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h| ∂(pInf N) <
          ε * δ / 8 := by
    let C := pSpinCovSeries (Function.update β (k + 2) u) 1
    have h0 : Tendsto (fun N : ℕ ↦ Real.sqrt (C / (N : ℝ))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp hdiv
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h0 (ε * δ / 8) (by positivity)
    refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hbd := integral_abs_pSpinRandomFreeEnergy_sub_le (le_trans (le_max_right _ _) hN) hu
      (isStandardGaussianDisorder_gInf N) h
    have hlt : Real.sqrt (C / (N : ℝ)) < ε * δ / 8 := by
      have := hN₀ N (le_trans (le_max_left _ _) hN)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    exact hbd.trans_lt hlt
  have hev := (eventually_ge_atTop 1).and ((hev_F (s + δ)).and ((hev_F s).and ((hev_F (s - δ)).and
    ((hconc_lim (s + δ) (isAdmissiblePSpinWeights_update hβ (k + 2) (s + δ))).and
      (hconc_lim s (isAdmissiblePSpinWeights_update hβ (k + 2) s))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN1, hFp, hFs, hFm, hCp, hCs⟩ := hN₀ N hN
  rw [hupd_self] at hFs hCs
  have hbd := abs_integral_pSpinGibbsFieldK_bounds hN1 hβ k h hδ
  have hnonneg : 0 ≤ ∫ ω, |pSpinGibbsFieldK N k β h ω -
      ∫ ω', pSpinGibbsFieldK N k β h ω' ∂(pInf N)| ∂(pInf N) :=
    integral_nonneg fun _ ↦ abs_nonneg _
  let FN (u : ℝ) := pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h
  have hFs' : |FN s - Φ s| < ε * δ / 32 := by dsimp only [FN]; rwa [hupd_self]
  have hCs' : ∫ ω, |pSpinRandomFreeEnergy β (gInf N) h ω - FN s| ∂(pInf N) < ε * δ / 8 := by
    dsimp only [FN]; rwa [hupd_self]
  have hd_p : (FN (s + δ) - FN s) / δ ≤ (Φ (s + δ) - Φ s) / δ + ε / 16 := by
    rw [div_le_iff₀ hδ]
    have h1 : FN (s + δ) - FN s ≤ (Φ (s + δ) - Φ s) + ε * δ / 16 := by
      linarith [(abs_lt.mp hFp).2, (abs_lt.mp hFs').1]
    have h2 : ((Φ (s + δ) - Φ s) / δ + ε / 16) * δ = (Φ (s + δ) - Φ s) + ε * δ / 16 := by
      field_simp [hδ.ne']
    linarith
  have hd_m : (Φ s - Φ (s - δ)) / δ - ε / 16 ≤ (FN s - FN (s - δ)) / δ := by
    rw [le_div_iff₀ hδ]
    have h1 : (Φ s - Φ (s - δ)) - ε * δ / 16 ≤ FN s - FN (s - δ) := by
      linarith [(abs_lt.mp hFs').1, (abs_lt.mp hFm).2]
    have h2 : ((Φ s - Φ (s - δ)) / δ - ε / 16) * δ = (Φ s - Φ (s - δ)) - ε * δ / 16 := by
      field_simp [hδ.ne']
    linarith
  have hgap : (FN (s + δ) - FN s) / δ - (FN s - FN (s - δ)) / δ < ε / 4 := by
    linarith [(abs_lt.mp h_pos_d).2, (abs_lt.mp h_neg_d).1]
  have hterm1 :
      (2 / δ) * (
        (∫ ω, |pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          FN (s + δ)| ∂(pInf N)) +
        (∫ ω, |pSpinRandomFreeEnergy β (gInf N) h ω - FN s| ∂(pInf N))) < ε / 2 := by
    have hsum : (∫ ω, |pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          FN (s + δ)| ∂(pInf N)) +
        (∫ ω, |pSpinRandomFreeEnergy β (gInf N) h ω - FN s| ∂(pInf N)) < ε * δ / 4 := by
      linarith [hCp, hCs']
    have hpos : (0 : ℝ) < 2 / δ := div_pos zero_lt_two hδ
    calc (2 / δ) * _ < (2 / δ) * (ε * δ / 4) := mul_lt_mul_of_pos_left hsum hpos
      _ = ε / 2 := by field_simp [hδ.ne']; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  change _ < ε
  linarith [hbd.2.2]

lemma tendsto_integral_pSpinGibbsFieldK {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (k : ℕ) (h : ℝ)
    {ζ₀ : ParisiMeasure} (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h) :
    Tendsto (fun N ↦ ∫ ω, pSpinGibbsFieldK N k β h ω ∂(pInf N))
      atTop (𝓝 (β (k + 2) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
        ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))))) := by
  let s := β (k + 2)
  let Φ (u : ℝ) : ℝ := parisiVariationalInf (Function.update β (k + 2) u) h
  let L : ℝ := s * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
    ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
  have hΦ_deriv : HasDerivAt Φ L s := hasDerivAt_parisiVariationalInf_update hβ hpos k h hζ₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_d := hasDerivAt_iff_tendsto_slope.mp hΦ_deriv
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_d
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hlim_d (ε / 2) (by positivity)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have h_pos_d : |(Φ (s + δ) - Φ s) / δ - L| < ε / 2 := by
    have hne : s + δ ∈ ({s}ᶜ : Set ℝ) := by simp [hδ.ne']
    have hdt : dist (s + δ) s < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact half_lt_self hδ₀
    simpa [slope_def_field, Real.dist_eq] using hδ₀_spec hne hdt
  have h_neg_d : |(Φ s - Φ (s - δ)) / δ - L| < ε / 2 := by
    have hne : s - δ ∈ ({s}ᶜ : Set ℝ) := by simp [hδ.ne']
    have hdt : dist (s - δ) s < δ₀ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact half_lt_self hδ₀
    have hsl := hδ₀_spec hne hdt
    have hid : slope Φ s (s - δ) = (Φ s - Φ (s - δ)) / δ := by
      rw [slope_def_field]; field_simp [hδ.ne']; ring
    simpa [hid, Real.dist_eq] using hsl
  have hF_lim (u : ℝ) :
      Tendsto (fun N ↦ pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h)
        atTop (𝓝 (Φ u)) :=
    tendsto_pSpinFreeEnergy_seq_parisiVariationalInf.{0} (isAdmissiblePSpinWeights_update hβ _ u)
      h _ (fun N ↦ pInf N) (fun N ↦ gInf N) (fun N _ ↦ isStandardGaussianDisorder_gInf N)
  have hev_F (u : ℝ) : ∀ᶠ N in atTop,
      |pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h - Φ u| <
        ε * δ / 4 := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hF_lim u) (ε * δ / 4) (by positivity)
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and ((hev_F (s + δ)).and ((hev_F s).and (hev_F (s - δ)))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN1, hFp, hFs, hFm⟩ := hN₀ N hN
  have hbd := abs_integral_pSpinGibbsFieldK_bounds hN1 hβ k h hδ
  let FN (u : ℝ) := pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h
  have hd_p : (FN (s + δ) - FN s) / δ < (Φ (s + δ) - Φ s) / δ + ε / 2 := by
    rw [div_lt_iff₀ hδ]
    have h1 : FN (s + δ) - FN s < (Φ (s + δ) - Φ s) + ε * δ / 2 := by
      linarith [(abs_lt.mp hFp).2, (abs_lt.mp hFs).1]
    have h2 : ((Φ (s + δ) - Φ s) / δ + ε / 2) * δ = (Φ (s + δ) - Φ s) + ε * δ / 2 := by
      field_simp [hδ.ne']
    linarith
  have hd_m : (Φ s - Φ (s - δ)) / δ - ε / 2 < (FN s - FN (s - δ)) / δ := by
    rw [lt_div_iff₀ hδ]
    have h1 : (Φ s - Φ (s - δ)) - ε * δ / 2 < FN s - FN (s - δ) := by
      linarith [(abs_lt.mp hFs).1, (abs_lt.mp hFm).2]
    have h2 : ((Φ s - Φ (s - δ)) / δ - ε / 2) * δ = (Φ s - Φ (s - δ)) - ε * δ / 2 := by
      field_simp [hδ.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hbd.1, hbd.2.1, (abs_lt.mp h_pos_d).2, (abs_lt.mp h_neg_d).1]

end ConvexDerivativeConc

section GaussianIBP

private noncomputable def truncGibbsWeight (N M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx N M → ℝ) (σ : Fin N → Bool) : ℝ :=
  Real.exp (pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
      if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M σ g +
    h * ∑ i : Fin N, isingSpin (σ i)) /
    ∑ τ : Fin N → Bool,
      Real.exp (pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
          if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ g +
        h * ∑ i : Fin N, isingSpin (τ i))

private lemma truncGibbsWeight_eq_pSpinGibbsWeight {N M : ℕ} (β : ℕ → ℝ) (h : ℝ)
    (ω : PSpinCouplingIndex N → ℝ) (σ : Fin N → Bool) :
    truncGibbsWeight N M β h (fun p ↦ ω ⟨p.1.1, p.2⟩) σ =
      pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ := by
  have hham (τ : Fin N → Bool) :
      pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
          if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ (fun p ↦ ω ⟨p.1.1, p.2⟩) =
        pSpinHamiltonian (pSpinTruncWeights M β) (gInf N) τ ω := by
    rw [pSpinHamiltonian_def, tsum_eq_sum (s := Finset.range M) fun m hm ↦ by
      simp only [Finset.mem_range, not_lt] at hm
      simp [pSpinTerm_def, pSpinTruncWeights_def, show ¬ m + 2 < M + 2 by omega]]
    rw [pSpinPartialSum_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < M := Finset.mem_range.mp hm
    simp [pSpinTerm_def, pSpinTruncWeights_def, show m + 2 < M + 2 by omega, hm', gInf]
  simp only [truncGibbsWeight, pSpinGibbsWeight_def, pSpinPartition_def, hham]

private lemma truncGibbsWeight_nonneg {N M : ℕ} (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx N M → ℝ) (σ : Fin N → Bool) :
    0 ≤ truncGibbsWeight N M β h g σ := by
  refine div_nonneg (Real.exp_pos _).le (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    Finset.univ_nonempty).le

private lemma sum_truncGibbsWeight {N M : ℕ} (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx N M → ℝ) :
    ∑ σ : Fin N → Bool, truncGibbsWeight N M β h g σ = 1 := by
  simp only [truncGibbsWeight, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma continuous_truncGibbsWeight {N M : ℕ} (β : ℕ → ℝ) (h : ℝ) (σ : Fin N → Bool) :
    Continuous (fun g : TruncCouplingIdx N M → ℝ ↦ truncGibbsWeight N M β h g σ) := by
  have hham (τ : Fin N → Bool) : Continuous fun g : TruncCouplingIdx N M → ℝ ↦
      pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
        if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ g +
        h * ∑ i : Fin N, isingSpin (τ i) := by
    have hheq :
        (fun g : TruncCouplingIdx N M → ℝ ↦
          pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
            if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ g) =
        fun g ↦ ∑ m : Fin M, (1 / (N : ℝ) ^ (((m.1 + 1 : ℕ) : ℝ) / 2)) *
          β (m.1 + 2) * ∑ idx : Fin (m.1 + 2) → Fin N,
            g ⟨m, idx⟩ * ∏ r, isingSpin (τ (idx r)) := by
      ext g; rw [pSpinPartialSum_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [pSpinTerm_def, one_div, m.2, ↓reduceDIte]; ring
    have hham_cont : Continuous (fun g : TruncCouplingIdx N M → ℝ ↦
        pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
          if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ g) :=
      hheq ▸ continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul
        (continuous_finsetSum Finset.univ fun idx _ ↦
          (continuous_apply (⟨m, idx⟩ : TruncCouplingIdx N M)).mul continuous_const)
    exact hham_cont.add continuous_const
  exact (Real.continuous_exp.comp (hham σ)).div
    (continuous_finsetSum Finset.univ fun τ _ ↦ Real.continuous_exp.comp (hham τ))
    fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma hasDerivAt_truncGibbsWeight_update {N M : ℕ} (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx N M → ℝ) {k : ℕ} (hk : k < M) (idx : Fin (k + 2) → Fin N)
    (σ : Fin N → Bool) (x : ℝ) :
    let q : TruncCouplingIdx N M := ⟨⟨k, hk⟩, idx⟩
    let c : (Fin N → Bool) → ℝ := fun τ ↦
      (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) * ∏ r : Fin (k + 2), isingSpin (τ (idx r))
    HasDerivAt (fun t ↦ truncGibbsWeight N M β h (Function.update g q t) σ)
      (truncGibbsWeight N M β h (Function.update g q x) σ *
        (c σ - ∑ τ : Fin N → Bool, truncGibbsWeight N M β h (Function.update g q x) τ * c τ))
      x := by
  intro q c
  let g_upd (t : ℝ) : TruncCouplingIdx N M → ℝ := Function.update g q t
  let H₀ (τ : Fin N → Bool) : ℝ :=
    pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
      if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ (Function.update g q 0) +
    h * ∑ i : Fin N, isingSpin (τ i)
  have hsplit (τ : Fin N → Bool) (t : ℝ) :
      pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
        if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ (g_upd t) +
        h * ∑ i : Fin N, isingSpin (τ i) = H₀ τ + c τ * t := by
    have hsum :
        pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
          if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ (g_upd t) -
        pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
          if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ (Function.update g q 0) =
          c τ * t := by
      simp only [pSpinPartialSum_def, pSpinTerm_def, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k (fun m hm hne ↦ by
        have hm' : m < M := Finset.mem_range.mp hm
        simp only [hm', ↓reduceDIte]
        have hsub :
            (∑ i : Fin (m + 2) → Fin N,
                g_upd t ⟨⟨m, hm'⟩, i⟩ * ∏ r, isingSpin (τ (i r))) -
              (∑ i : Fin (m + 2) → Fin N,
                Function.update g q 0 ⟨⟨m, hm'⟩, i⟩ * ∏ r, isingSpin (τ (i r))) = 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hqne : (⟨⟨m, hm'⟩, i⟩ : TruncCouplingIdx N M) ≠ q := by
            intro heq; exact hne (congrArg Fin.val (Sigma.mk.inj heq).1)
          simp [g_upd, Function.update_of_ne hqne]
        rw [← mul_sub, hsub, mul_zero]) (fun hmem ↦ (hmem (Finset.mem_range.mpr hk)).elim)]
      simp only [hk, ↓reduceDIte]
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single idx (fun i _ hne ↦ by
        have hqne : (⟨⟨k, hk⟩, i⟩ : TruncCouplingIdx N M) ≠ q := by
          intro heq
          obtain rfl := eq_of_heq (Sigma.mk.inj heq).2
          exact hne rfl
        simp [g_upd, Function.update_of_ne hqne]) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
      change _ * (g_upd t q * _ - Function.update g q 0 q * _) = _
      simp only [g_upd, Function.update_self, zero_mul, sub_zero]
      dsimp only [c]; ring
    dsimp only [H₀]; linarith
  have hnum (τ : Fin N → Bool) :
      HasDerivAt (fun t ↦ Real.exp (H₀ τ + c τ * t)) (Real.exp (H₀ τ + c τ * x) * c τ) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ H₀ τ + c τ * t) (c τ) x := by
      simpa using ((hasDerivAt_id x).const_mul (c τ)).const_add (H₀ τ)
    simpa only [mul_comm] using hl.exp
  have hden :
      HasDerivAt (fun t ↦ ∑ τ : Fin N → Bool,
          Real.exp (pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
            if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ (g_upd t) +
            h * ∑ i : Fin N, isingSpin (τ i)))
        (∑ τ : Fin N → Bool, Real.exp (H₀ τ + c τ * x) * c τ) x := by
    have hfun : (fun t ↦ ∑ τ : Fin N → Bool,
          Real.exp (pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
            if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ (g_upd t) +
            h * ∑ i : Fin N, isingSpin (τ i))) =
        fun t ↦ ∑ τ : Fin N → Bool, Real.exp (H₀ τ + c τ * t) := by
      ext t; refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [hsplit τ t]
    rw [hfun]; exact HasDerivAt.fun_sum fun τ _ ↦ hnum τ
  have hnum_σ :
      HasDerivAt (fun t ↦ Real.exp (pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
          if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M σ (g_upd t) +
          h * ∑ i : Fin N, isingSpin (σ i)))
        (Real.exp (H₀ σ + c σ * x) * c σ) x := by
    have hfun : (fun t ↦ Real.exp (pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
          if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M σ (g_upd t) +
          h * ∑ i : Fin N, isingSpin (σ i))) = fun t ↦ Real.exp (H₀ σ + c σ * t) :=
      funext fun t ↦ by rw [hsplit σ t]
    rw [hfun]; exact hnum σ
  have hz_pos : 0 < ∑ τ : Fin N → Bool, Real.exp (H₀ τ + c τ * x) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hdiv := hnum_σ.div hden (by
    simpa only [← hsplit] using (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      Finset.univ_nonempty).ne')
  refine hdiv.congr_deriv ?_
  set Z := ∑ τ : Fin N → Bool, Real.exp (H₀ τ + c τ * x)
  have hZ_eq : (∑ τ : Fin N → Bool,
      Real.exp (pSpinPartialSum β (fun p (v : TruncCouplingIdx N M → ℝ) ↦
        if hp : p.1 < M then v ⟨⟨p.1, hp⟩, p.2⟩ else 0) M τ (g_upd x) +
        h * ∑ i : Fin N, isingSpin (τ i))) = Z :=
    Finset.sum_congr rfl fun τ _ ↦ by rw [hsplit τ x]
  have hw_eq (τ : Fin N → Bool) :
      truncGibbsWeight N M β h (Function.update g q x) τ = Real.exp (H₀ τ + c τ * x) / Z := by
    change truncGibbsWeight N M β h (g_upd x) τ = _
    simp only [truncGibbsWeight, hsplit _ x, Z]
  rw [hZ_eq]
  simp_rw [hw_eq, hsplit σ x]
  have hsum_num :
      (∑ τ : Fin N → Bool, Real.exp (H₀ τ + c τ * x) / Z * c τ) =
        (∑ τ : Fin N → Bool, Real.exp (H₀ τ + c τ * x) * c τ) / Z := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [hsum_num]
  have hz0 : Z ≠ 0 := hz_pos.ne'
  field_simp [hz0]

private lemma measurePreserving_truncProj (N M : ℕ) :
    MeasurePreserving (fun (ω : PSpinCouplingIndex N → ℝ) (p : TruncCouplingIdx N M) ↦
        ω ⟨p.1.1, p.2⟩)
      (pInf N) (Measure.pi fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1) := by
  have hm : Measurable (fun (ω : PSpinCouplingIndex N → ℝ) (p : TruncCouplingIdx N M) ↦
      ω ⟨p.1.1, p.2⟩) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)
  refine ⟨hm, ?_⟩
  have hemb : Function.Injective (fun p : TruncCouplingIdx N M ↦
      (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)) := by
    rintro ⟨⟨k₁, hk₁⟩, idx₁⟩ ⟨⟨k₂, hk₂⟩, idx₂⟩ h
    obtain ⟨hk, hidx⟩ := Sigma.mk.inj h
    have hk' : k₁ = k₂ := hk
    subst hk'
    obtain rfl := eq_of_heq hidx
    rfl
  have hind := (iIndepFun_infinitePi
    (P := fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
    (X := fun (_ : PSpinCouplingIndex N) (x : ℝ) ↦ x) fun _ ↦ measurable_id).precomp hemb
  dsimp only [pInf]
  rw [hind.map_fun_eq_pi_map fun p ↦ (measurable_pi_apply _).aemeasurable]
  congr 1; funext p
  exact Measure.infinitePi_map_eval (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1) ⟨p.1.1, p.2⟩

private lemma ibp_trunc_single {N M : ℕ} (hN : 1 ≤ N) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (hk : k < M) (idx : Fin (k + 2) → Fin N) {n : ℕ} (hn : 1 ≤ n)
    (ψ : (Fin n → Fin N → Bool) → ℝ) :
    let a : (Fin N → Bool) → ℝ := fun σ ↦ ∏ r : Fin (k + 2), isingSpin (σ (idx r))
    let F : (PSpinCouplingIndex N → ℝ) → ℝ := fun ω ↦
      ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) *
          (a (σs ⟨0, hn⟩) * ψ σs)
    (∫ ω, ω ⟨k, idx⟩ * F ω ∂(pInf N)) =
      (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
        ∫ ω, (∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) * ψ σs *
            (∑ i : Fin n, a (σs ⟨0, hn⟩) * a (σs i) -
              (n : ℝ) * ∑ σ' : Fin N → Bool,
                pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
                  (a (σs ⟨0, hn⟩) * a σ'))) ∂(pInf N) := by
  intro a F
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Pπ : Measure (TruncCouplingIdx N M → ℝ) :=
    Measure.pi fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1
  let q : TruncCouplingIdx N M := ⟨⟨k, hk⟩, idx⟩
  let c : (Fin N → Bool) → ℝ := fun τ ↦
    (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) * a τ
  let G (g : TruncCouplingIdx N M → ℝ) : ℝ :=
    ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, truncGibbsWeight N M β h g (σs i)) * (a (σs ⟨0, hn⟩) * ψ σs)
  let DG (g : TruncCouplingIdx N M → ℝ) : ℝ :=
    ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, truncGibbsWeight N M β h g (σs i)) * (a (σs ⟨0, hn⟩) * ψ σs) *
        ∑ i : Fin n, (c (σs i) - ∑ τ : Fin N → Bool, truncGibbsWeight N M β h g τ * c τ)
  let Mψ : ℝ := ∑ σs : Fin n → Fin N → Bool, |ψ σs|
  let A : ℝ := |β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)|
  have ha_abs (τ : Fin N → Bool) : |a τ| = 1 := by
    dsimp only [a]; rw [Finset.abs_prod]; simp [abs_isingSpin]
  have ha_le (τ : Fin N → Bool) : |a τ| ≤ 1 := (ha_abs τ).le
  have hc_le (τ : Fin N → Bool) : |c τ| ≤ A := by
    dsimp only [c, A]; rw [abs_mul, ha_abs τ, mul_one]
  have hprod_le (g : TruncCouplingIdx N M → ℝ) (σs : Fin n → Fin N → Bool) :
      |∏ i : Fin n, truncGibbsWeight N M β h g (σs i)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ truncGibbsWeight_nonneg β h g (σs i))]
    exact Finset.prod_le_one₀ (fun i _ ↦ truncGibbsWeight_nonneg β h g (σs i)) fun i _ ↦ by
      simpa only [sum_truncGibbsWeight] using Finset.single_le_sum
        (f := fun τ ↦ truncGibbsWeight N M β h g τ)
        (fun τ _ ↦ truncGibbsWeight_nonneg β h g τ) (Finset.mem_univ (σs i))
  have hG_le (g : TruncCouplingIdx N M → ℝ) : |G g| ≤ Mψ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σs _ ↦ ?_)
    rw [abs_mul, abs_mul]
    calc |∏ i, truncGibbsWeight N M β h g (σs i)| * (|a (σs ⟨0, hn⟩)| * |ψ σs|)
        ≤ 1 * (1 * |ψ σs|) :=
          mul_le_mul (hprod_le g σs) (mul_le_mul (ha_le _) le_rfl (abs_nonneg _) zero_le_one)
            (by positivity) zero_le_one
      _ = |ψ σs| := by ring
  have hDG_le (g : TruncCouplingIdx N M → ℝ) : |DG g| ≤ Mψ * (2 * (n : ℝ) * A) := by
    have hdiff_le (σs : Fin n → Fin N → Bool) :
        |∑ i : Fin n, (c (σs i) - ∑ τ, truncGibbsWeight N M β h g τ * c τ)| ≤
          2 * (n : ℝ) * A := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (i : Fin n) :
          |c (σs i) - ∑ τ, truncGibbsWeight N M β h g τ * c τ| ≤ 2 * A := by
        have hsum_le : |∑ τ, truncGibbsWeight N M β h g τ * c τ| ≤ A := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ τ, |truncGibbsWeight N M β h g τ * c τ|
              ≤ ∑ τ, truncGibbsWeight N M β h g τ * A := Finset.sum_le_sum fun τ _ ↦ by
                rw [abs_mul, abs_of_nonneg (truncGibbsWeight_nonneg β h g τ)]
                exact mul_le_mul_of_nonneg_left (hc_le τ) (truncGibbsWeight_nonneg β h g τ)
            _ = A := by rw [← Finset.sum_mul, sum_truncGibbsWeight, one_mul]
        exact (abs_sub _ _).trans (by linarith [hc_le (σs i)])
      calc ∑ i : Fin n, |c (σs i) - ∑ τ, truncGibbsWeight N M β h g τ * c τ|
          ≤ ∑ _i : Fin n, 2 * A := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * (n : ℝ) * A := by simp [mul_assoc, mul_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σs : Fin n → Fin N → Bool,
          |(∏ i, truncGibbsWeight N M β h g (σs i)) * (a (σs ⟨0, hn⟩) * ψ σs) *
            ∑ i, (c (σs i) - ∑ τ, truncGibbsWeight N M β h g τ * c τ)|
        ≤ ∑ σs : Fin n → Fin N → Bool, |ψ σs| * (2 * (n : ℝ) * A) :=
          Finset.sum_le_sum fun σs _ ↦ by
            rw [abs_mul, abs_mul, abs_mul]
            calc |∏ i, truncGibbsWeight N M β h g (σs i)| * (|a (σs ⟨0, hn⟩)| * |ψ σs|) *
                    |∑ i, (c (σs i) - ∑ τ, truncGibbsWeight N M β h g τ * c τ)|
                ≤ 1 * (1 * |ψ σs|) * (2 * (n : ℝ) * A) :=
                  mul_le_mul (mul_le_mul (hprod_le g σs)
                    (mul_le_mul (ha_le _) le_rfl (abs_nonneg _) zero_le_one) (by positivity)
                    zero_le_one) (hdiff_le σs) (abs_nonneg _) (by positivity)
              _ = |ψ σs| * (2 * (n : ℝ) * A) := by ring
      _ = Mψ * (2 * (n : ℝ) * A) := by simp [Mψ, Finset.sum_mul]
  have hG_cont : Continuous G :=
    continuous_finsetSum Finset.univ fun σs _ ↦
      (continuous_finsetProd Finset.univ fun i _ ↦
        continuous_truncGibbsWeight β h (σs i)).mul continuous_const
  have hDG_cont : Continuous DG :=
    continuous_finsetSum Finset.univ fun σs _ ↦
      ((continuous_finsetProd Finset.univ fun i _ ↦
        continuous_truncGibbsWeight β h (σs i)).mul continuous_const).mul
        (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.sub (continuous_finsetSum Finset.univ fun τ _ ↦
            (continuous_truncGibbsWeight β h τ).mul continuous_const))
  have hL_int : Integrable (fun g : TruncCouplingIdx N M → ℝ ↦ g q * G g) Pπ := by
    have hq_mem : Integrable (fun g : TruncCouplingIdx N M → ℝ ↦ |g q|) Pπ :=
      (measurePreserving_eval (fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1) q
        ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    refine (hq_mem.const_mul Mψ).mono' ((continuous_apply q).mul hG_cont).aestronglyMeasurable
      (.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm Mψ]
    exact mul_le_mul_of_nonneg_left (hG_le g) (abs_nonneg _)
  have hR_int : Integrable DG Pπ :=
    Integrable.of_bound hDG_cont.aestronglyMeasurable (Mψ * (2 * (n : ℝ) * A))
      (.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hDG_le g)
  have hpi_ibp : ∫ g, g q * G g ∂Pπ = ∫ g, DG g ∂Pπ := by
    rw [← TauCeti.integral_integral_update_pi _ q hL_int,
      ← TauCeti.integral_integral_update_pi _ q hR_int]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    let φ : ℝ → ℝ := fun t ↦ G (Function.update g q t)
    have hφ_deriv (t : ℝ) : HasDerivAt φ (DG (Function.update g q t)) t := by
      have hd_sum : HasDerivAt (fun t' ↦ ∑ σs : Fin n → Fin N → Bool,
            (∏ i : Fin n, truncGibbsWeight N M β h (Function.update g q t') (σs i)) *
              (a (σs ⟨0, hn⟩) * ψ σs))
          (∑ σs : Fin n → Fin N → Bool,
            (∑ i : Fin n,
              ((∏ j ∈ Finset.univ.erase i,
                  truncGibbsWeight N M β h (Function.update g q t) (σs j)) *
                (truncGibbsWeight N M β h (Function.update g q t) (σs i) *
                  (c (σs i) - ∑ τ, truncGibbsWeight N M β h (Function.update g q t) τ * c τ)))) *
              (a (σs ⟨0, hn⟩) * ψ σs)) t := by
        refine HasDerivAt.fun_sum fun σs _ ↦ ?_
        refine (hasDerivAt_finset_prod_real Finset.univ fun i _ ↦
          hasDerivAt_truncGibbsWeight_update β h g hk idx (σs i) t).mul_const
            (a (σs ⟨0, hn⟩) * ψ σs)
      refine hd_sum.congr_deriv ?_
      dsimp only [DG]
      refine Finset.sum_congr rfl fun σs _ ↦ ?_
      have hprod_id : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.erase i,
            truncGibbsWeight N M β h (Function.update g q t) (σs j)) *
            truncGibbsWeight N M β h (Function.update g q t) (σs i) =
          ∏ j : Fin n, truncGibbsWeight N M β h (Function.update g q t) (σs j) := fun i ↦ by
        let wf := fun j ↦ truncGibbsWeight N M β h (Function.update g q t) (σs j)
        change (∏ j ∈ Finset.univ.erase i, wf j) * wf i = ∏ j : Fin n, wf j
        rw [mul_comm, Finset.mul_prod_erase Finset.univ wf (Finset.mem_univ i)]
      have hsum_id :
          (∑ i : Fin n,
            ((∏ j ∈ Finset.univ.erase i,
                truncGibbsWeight N M β h (Function.update g q t) (σs j)) *
              (truncGibbsWeight N M β h (Function.update g q t) (σs i) *
                (c (σs i) - ∑ τ, truncGibbsWeight N M β h (Function.update g q t) τ * c τ)))) =
          (∏ j : Fin n, truncGibbsWeight N M β h (Function.update g q t) (σs j)) *
            ∑ i : Fin n,
              (c (σs i) - ∑ τ, truncGibbsWeight N M β h (Function.update g q t) τ * c τ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, hprod_id i]
      rw [hsum_id]; ring
    have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
    have hφ_der : deriv φ = fun t ↦ DG (Function.update g q t) :=
      funext fun t ↦ (hφ_deriv t).deriv
    have hxφ_int : Integrable (fun t : ℝ ↦ t * φ t) (gaussianReal 0 1) := by
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul Mψ).mono'
        (continuous_id.mul hφ_diff.continuous).aestronglyMeasurable (.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm Mψ]
      exact mul_le_mul_of_nonneg_left (hG_le _) (abs_nonneg _)
    have hdφ_int : Integrable (deriv φ) (gaussianReal 0 1) := by
      rw [hφ_der]
      have hupd_cont : Continuous (fun t : ℝ ↦ Function.update g q t) := by
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j = q
        · subst hj; exact continuous_id.congr fun t ↦ (Function.update_self q t g).symm
        · exact continuous_const.congr fun t ↦ (Function.update_of_ne hj t g).symm
      exact Integrable.of_bound (hDG_cont.comp hupd_cont).aestronglyMeasurable
        (Mψ * (2 * (n : ℝ) * A)) (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hDG_le _)
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
      hxφ_int hdφ_int
    simpa only [φ, Function.update_self, hφ_der] using hibp
  have hmp := measurePreserving_truncProj N M
  have hL_pull : (∫ ω, ω ⟨k, idx⟩ * F ω ∂(pInf N)) = ∫ g, g q * G g ∂Pπ := by
    dsimp only [Pπ]
    rw [← hmp.map_eq, integral_map (f := fun g : TruncCouplingIdx N M → ℝ ↦ g q * G g)
      hmp.measurable.aemeasurable
      (((continuous_apply q).mul hG_cont) : Continuous fun g ↦ g q * G g).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, F, G, q]
    congr 1; refine Finset.sum_congr rfl fun σs _ ↦ ?_
    congr 1; exact Finset.prod_congr rfl fun i _ ↦
      (truncGibbsWeight_eq_pSpinGibbsWeight β h ω _).symm
  have hR_pull : (∫ ω, (∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) *
        (a (σs ⟨0, hn⟩) * ψ σs) *
        ∑ i : Fin n, (c (σs i) - ∑ τ : Fin N → Bool,
          pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω τ * c τ)) ∂(pInf N)) =
      ∫ g, DG g ∂Pπ := by
    dsimp only [Pπ]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hDG_cont.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, DG]
    refine Finset.sum_congr rfl fun σs _ ↦ ?_
    congr 1
    · congr 1; exact Finset.prod_congr rfl fun i _ ↦
        (truncGibbsWeight_eq_pSpinGibbsWeight β h ω _).symm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [truncGibbsWeight_eq_pSpinGibbsWeight]
  have hR_rewr : (∫ ω, (∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) *
        (a (σs ⟨0, hn⟩) * ψ σs) *
        ∑ i : Fin n, (c (σs i) - ∑ τ : Fin N → Bool,
          pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω τ * c τ)) ∂(pInf N)) =
      (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
        ∫ ω, (∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) * ψ σs *
            (∑ i : Fin n, a (σs ⟨0, hn⟩) * a (σs i) -
              (n : ℝ) * ∑ σ' : Fin N → Bool,
                pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
                  (a (σs ⟨0, hn⟩) * a σ'))) ∂(pInf N) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σs _ ↦ ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    congr 1
    · simp only [Finset.mul_sum, c]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · simp only [Finset.mul_sum, c]; refine Finset.sum_congr rfl fun τ _ ↦ ?_; ring
  rw [hL_pull, hpi_ibp, ← hR_pull, hR_rewr]

private lemma inv_pow_sum_prod_ising_eq {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (σ τ : Fin N → Bool) :
    ((N : ℝ) ^ (k + 2))⁻¹ * ∑ idx : Fin (k + 2) → Fin N,
        (∏ r : Fin (k + 2), isingSpin (σ (idx r))) * (∏ r : Fin (k + 2), isingSpin (τ (idx r))) =
      (pSpinOverlap σ τ) ^ (k + 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : ∑ idx : Fin (k + 2) → Fin N,
      (∏ r : Fin (k + 2), isingSpin (σ (idx r))) * (∏ r : Fin (k + 2), isingSpin (τ (idx r))) =
      (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ (k + 2) := by
    have h1 : ∀ idx : Fin (k + 2) → Fin N,
        (∏ r : Fin (k + 2), isingSpin (σ (idx r))) * (∏ r : Fin (k + 2), isingSpin (τ (idx r))) =
          ∏ r : Fin (k + 2), isingSpin (σ (idx r)) * isingSpin (τ (idx r)) := fun idx ↦ by
      rw [← Finset.prod_mul_distrib]
    simp_rw [h1, ← Fintype.prod_sum fun (_ : Fin (k + 2)) (i : Fin N) ↦
      isingSpin (σ i) * isingSpin (τ i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hov : ∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i) = (N : ℝ) * pSpinOverlap σ τ := by
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply]; field_simp [hN0]
  rw [hprod, hov, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hN0)]

lemma ibp_trunc_full {N M : ℕ} (hN : 1 ≤ N) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (hk : k < M) {n : ℕ} (hn : 1 ≤ n) (ψ : (Fin n → Fin N → Bool) → ℝ) :
    (∫ ω, (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) *
          pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs ∂(pInf N)) =
      β (k + 2) * ∫ ω, ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) * ψ σs *
          (∑ i : Fin n, (pSpinOverlap (σs ⟨0, hn⟩) (σs i)) ^ (k + 2) -
            (n : ℝ) * ∑ σ' : Fin N → Bool,
              pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
                (pSpinOverlap (σs ⟨0, hn⟩) σ') ^ (k + 2)) ∂(pInf N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c_N : ℝ := 1 / (N : ℝ) * (1 / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))
  let F_idx (idx : Fin (k + 2) → Fin N) (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
    ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) *
        ((∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) * ψ σs)
  have hL_rewr (ω : PSpinCouplingIndex N → ℝ) :
      (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) *
          pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs =
      c_N * ∑ idx : Fin (k + 2) → Fin N, ω ⟨k, idx⟩ * F_idx idx ω := by
    simp only [pSpinFieldK_def, c_N, F_idx, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun σs _ ↦ ?_
    ring
  let Mψ : ℝ := ∑ σs : Fin n → Fin N → Bool, |ψ σs|
  have hint_idx (idx : Fin (k + 2) → Fin N) :
      Integrable (fun ω ↦ ω ⟨k, idx⟩ * F_idx idx ω) (pInf N) := by
    have hmp_ev : MeasurePreserving (fun ω : PSpinCouplingIndex N → ℝ ↦ ω ⟨k, idx⟩)
        (pInf N) (gaussianReal 0 1) :=
      ⟨measurable_pi_apply (⟨k, idx⟩ : PSpinCouplingIndex N),
        Measure.infinitePi_map_eval _ (⟨k, idx⟩ : PSpinCouplingIndex N)⟩
    have hω_int : Integrable (fun ω : PSpinCouplingIndex N → ℝ ↦ |ω ⟨k, idx⟩|) (pInf N) :=
      hmp_ev.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    have hF_meas : Measurable (F_idx idx) := by
      have heq : F_idx idx = fun ω ↦ ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, truncGibbsWeight N M β h (fun p ↦ ω ⟨p.1.1, p.2⟩) (σs i)) *
            ((∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) * ψ σs) := by
        ext ω; refine Finset.sum_congr rfl fun σs _ ↦ ?_
        congr 1; exact Finset.prod_congr rfl fun i _ ↦
          (truncGibbsWeight_eq_pSpinGibbsWeight _ _ _ _).symm
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun σs _ ↦
        (Finset.measurable_prod Finset.univ fun i _ ↦
          (continuous_truncGibbsWeight β h (σs i)).measurable.comp
            (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _)).mul measurable_const
    refine (hω_int.const_mul Mψ).mono'
      ((measurable_pi_apply ⟨k, idx⟩).mul hF_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm Mψ]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σs _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
      pSpinGibbsWeight_nonneg _ _ _ _ _)]
    have hp1 : ∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) fun i _ ↦ by
        simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
          (f := fun τ ↦ pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω τ)
          (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) (Finset.mem_univ (σs i))
    have ha1 : |∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))| = 1 := by
      rw [Finset.abs_prod]; simp [abs_isingSpin]
    rw [ha1, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hp1
  have hRHS_int (idx : Fin (k + 2) → Fin N) :
      Integrable (fun ω ↦ ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) * ψ σs *
          (∑ i : Fin n,
              (∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                (∏ r : Fin (k + 2), isingSpin (σs i (idx r))) -
            (n : ℝ) * ∑ σ' : Fin N → Bool,
              pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
                ((∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                  (∏ r : Fin (k + 2), isingSpin (σ' (idx r)))))) (pInf N) := by
    have hm : Measurable (fun ω : PSpinCouplingIndex N → ℝ ↦ ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, truncGibbsWeight N M β h (fun p ↦ ω ⟨p.1.1, p.2⟩) (σs i)) * ψ σs *
          (∑ i : Fin n,
              (∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                (∏ r : Fin (k + 2), isingSpin (σs i (idx r))) -
            (n : ℝ) * ∑ σ' : Fin N → Bool,
              truncGibbsWeight N M β h (fun p ↦ ω ⟨p.1.1, p.2⟩) σ' *
                ((∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                  (∏ r : Fin (k + 2), isingSpin (σ' (idx r)))))) := by
      have hw (σ : Fin N → Bool) : Measurable fun ω : PSpinCouplingIndex N → ℝ ↦
          truncGibbsWeight N M β h (fun p ↦ ω ⟨p.1.1, p.2⟩) σ :=
        (continuous_truncGibbsWeight β h σ).measurable.comp
          (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _)
      exact Finset.measurable_sum Finset.univ fun σs _ ↦
        ((Finset.measurable_prod Finset.univ fun i _ ↦ hw (σs i)).mul measurable_const).mul
          (measurable_const.sub ((Finset.measurable_sum Finset.univ fun σ' _ ↦
            (hw σ').mul measurable_const).const_mul _))
    have hme : Measurable (fun ω : PSpinCouplingIndex N → ℝ ↦ ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) * ψ σs *
          (∑ i : Fin n,
              (∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                (∏ r : Fin (k + 2), isingSpin (σs i (idx r))) -
            (n : ℝ) * ∑ σ' : Fin N → Bool,
              pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
                ((∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                  (∏ r : Fin (k + 2), isingSpin (σ' (idx r)))))) := by
      have heq : (fun ω : PSpinCouplingIndex N → ℝ ↦ ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) * ψ σs *
            (∑ i : Fin n,
                (∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                  (∏ r : Fin (k + 2), isingSpin (σs i (idx r))) -
              (n : ℝ) * ∑ σ' : Fin N → Bool,
                pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
                  ((∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                    (∏ r : Fin (k + 2), isingSpin (σ' (idx r)))))) =
          (fun ω : PSpinCouplingIndex N → ℝ ↦ ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, truncGibbsWeight N M β h (fun p ↦ ω ⟨p.1.1, p.2⟩) (σs i)) * ψ σs *
            (∑ i : Fin n,
                (∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                  (∏ r : Fin (k + 2), isingSpin (σs i (idx r))) -
              (n : ℝ) * ∑ σ' : Fin N → Bool,
                truncGibbsWeight N M β h (fun p ↦ ω ⟨p.1.1, p.2⟩) σ' *
                  ((∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                    (∏ r : Fin (k + 2), isingSpin (σ' (idx r)))))) := by
        ext ω; refine Finset.sum_congr rfl fun σs _ ↦ ?_; congr 1
        · congr 1; exact Finset.prod_congr rfl fun i _ ↦
            (truncGibbsWeight_eq_pSpinGibbsWeight _ _ _ _).symm
        · congr 1; congr 1; refine Finset.sum_congr rfl fun σ' _ ↦ ?_
          rw [truncGibbsWeight_eq_pSpinGibbsWeight]
      rw [heq]; exact hm
    refine Integrable.of_bound hme.aestronglyMeasurable (Mψ * (2 * (n : ℝ))) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hterm (σs : Fin n → Fin N → Bool) :
        |(∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) * ψ σs *
            (∑ i : Fin n,
                (∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                  (∏ r : Fin (k + 2), isingSpin (σs i (idx r))) -
              (n : ℝ) * ∑ σ' : Fin N → Bool,
                pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
                  ((∏ r : Fin (k + 2), isingSpin (σs ⟨0, hn⟩ (idx r))) *
                    (∏ r : Fin (k + 2), isingSpin (σ' (idx r)))))| ≤
          |ψ σs| * (2 * (n : ℝ)) := by
      have ha1 (σ : Fin N → Bool) : |∏ r : Fin (k + 2), isingSpin (σ (idx r))| ≤ 1 := by
        rw [Finset.abs_prod]; simp [abs_isingSpin]
      have hp1 : |∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)| ≤
          1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) fun i _ ↦ by
          simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
            (f := fun τ ↦ pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω τ)
            (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) (Finset.mem_univ (σs i))
      have hbr : |∑ i : Fin n,
          (∏ r, isingSpin (σs ⟨0, hn⟩ (idx r))) * (∏ r, isingSpin (σs i (idx r))) -
          (n : ℝ) * ∑ σ', pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
            ((∏ r, isingSpin (σs ⟨0, hn⟩ (idx r))) *
              (∏ r, isingSpin (σ' (idx r))))| ≤ 2 * (n : ℝ) := by
        have hs1 : |∑ i : Fin n,
            (∏ r, isingSpin (σs ⟨0, hn⟩ (idx r))) * (∏ r, isingSpin (σs i (idx r)))| ≤ n := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ _i : Fin n, _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul]
                simpa only [one_mul] using mul_le_mul (ha1 _) (ha1 _) (abs_nonneg _) zero_le_one
            _ = n := by simp
        have hs2 : |∑ σ', pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
            ((∏ r, isingSpin (σs ⟨0, hn⟩ (idx r))) * (∏ r, isingSpin (σ' (idx r))))| ≤ 1 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ σ' : Fin N → Bool, _ ≤ ∑ σ',
                pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' * 1 :=
                Finset.sum_le_sum fun σ' _ ↦ by
                  rw [abs_mul, abs_of_nonneg (pSpinGibbsWeight_nonneg _ _ _ _ _)]
                  refine mul_le_mul_of_nonneg_left ?_ (pSpinGibbsWeight_nonneg _ _ _ _ _)
                  rw [abs_mul]
                  simpa only [one_mul] using mul_le_mul (ha1 _) (ha1 _) (abs_nonneg _) zero_le_one
            _ = 1 := by simp
        calc _ ≤ |∑ i : Fin n, _| + |(n : ℝ) * ∑ σ', _| := abs_sub _ _
          _ ≤ n + n * 1 := add_le_add hs1 (by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
              exact mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg n))
          _ = 2 * (n : ℝ) := by ring
      rw [abs_mul, abs_mul]
      calc _ ≤ (1 * |ψ σs|) * (2 * (n : ℝ)) :=
            mul_le_mul (mul_le_mul hp1 le_rfl (abs_nonneg _) zero_le_one) hbr (abs_nonneg _)
              (by positivity)
        _ = |ψ σs| * (2 * (n : ℝ)) := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ σs : Fin n → Fin N → Bool, |ψ σs| * (2 * (n : ℝ)) :=
        Finset.sum_le_sum fun σs _ ↦ hterm σs
      _ = Mψ * (2 * (n : ℝ)) := by rw [← Finset.sum_mul]
  simp_rw [hL_rewr]
  rw [integral_const_mul, integral_finset_sum_real Finset.univ fun idx _ ↦ hint_idx idx]
  dsimp only [F_idx]
  rw [Finset.sum_congr rfl fun idx _ ↦ ibp_trunc_single hN β h hk idx hn ψ,
    ← Finset.mul_sum, ← integral_finset_sum_real Finset.univ fun idx _ ↦ hRHS_int idx]
  have hc_fac : c_N * (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) =
      β (k + 2) * ((N : ℝ) ^ (k + 2))⁻¹ := by
    dsimp only [c_N]
    have hsq : (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) * (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) =
        (N : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_add hNpos, show (((k + 1 : ℕ) : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) / 2) =
        ((k + 1 : ℕ) : ℝ) by ring, Real.rpow_natCast]
    calc (1 / (N : ℝ) * (1 / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))) *
          (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))
        = β (k + 2) / ((N : ℝ) *
            ((N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) * (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))) := by
          ring
      _ = β (k + 2) / ((N : ℝ) * (N : ℝ) ^ (k + 1)) := by rw [hsq]
      _ = β (k + 2) * ((N : ℝ) ^ (k + 2))⁻¹ := by
          rw [pow_succ' (N : ℝ) (k + 1), div_eq_mul_inv]
  rw [← mul_assoc, hc_fac, mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σs _ ↦ ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℝ) ^ (k + 2))⁻¹ _, mul_assoc]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_comm, mul_sub]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ inv_pow_sum_prod_ising_eq hN k (σs ⟨0, hn⟩) (σs i)
  · calc ((N : ℝ) ^ (k + 2))⁻¹ * ∑ idx : Fin (k + 2) → Fin N,
            (n : ℝ) * ∑ σ' : Fin N → Bool,
              pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
                ((∏ r, isingSpin (σs ⟨0, hn⟩ (idx r))) * (∏ r, isingSpin (σ' (idx r))))
        = (n : ℝ) * ∑ σ' : Fin N → Bool,
            pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
              (((N : ℝ) ^ (k + 2))⁻¹ * ∑ idx : Fin (k + 2) → Fin N,
                (∏ r, isingSpin (σs ⟨0, hn⟩ (idx r))) * (∏ r, isingSpin (σ' (idx r)))) := by
          rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
          exact congrArg ((n : ℝ) * ·)
            (Finset.sum_congr rfl fun σ' _ ↦ by rw [← Finset.mul_sum, mul_left_comm])
      _ = ∑ σ' : Fin N → Bool, (n : ℝ) * (pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
              (pSpinOverlap (σs ⟨0, hn⟩) σ') ^ (k + 2)) := by
          simp_rw [inv_pow_sum_prod_ising_eq hN k]; rw [Finset.mul_sum]

lemma ae_tendsto_pSpinGibbsWeight_trunc {N : ℕ} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    ∀ᵐ ω ∂(pInf N), ∀ σ : Fin N → Bool,
      Tendsto (fun M ↦ pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ)
        atTop (𝓝 (pSpinGibbsWeight β (gInf N) h ω σ)) := by
  have hae_summ : ∀ᵐ ω ∂(pInf N), ∀ τ : Fin N → Bool,
      Summable fun m : ℕ ↦ pSpinTerm β (gInf N) m τ ω := by
    rw [ae_all_iff]
    intro τ
    have hne : ∑' m : ℕ, eLpNorm (pSpinTerm β (gInf N) m τ) 2 (pInf N) ≠ ∞ := by
      simp_rw [eLpNorm_pSpinTerm_inf]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (hβ.summable_abs.mul_left (Real.sqrt N))]
      exact ENNReal.ofReal_ne_top
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hne]
      with ω hω using hω.of_norm
  filter_upwards [hae_summ] with ω hω σ
  have hham (τ : Fin N → Bool) :
      Tendsto (fun M ↦ pSpinHamiltonian (pSpinTruncWeights M β) (gInf N) τ ω)
        atTop (𝓝 (pSpinHamiltonian β (gInf N) τ ω)) := by
    have heq (M : ℕ) : pSpinHamiltonian (pSpinTruncWeights M β) (gInf N) τ ω =
        ∑ m ∈ Finset.range M, pSpinTerm β (gInf N) m τ ω := by
      rw [pSpinHamiltonian_def, tsum_eq_sum (s := Finset.range M) fun m hm ↦ by
        simp only [Finset.mem_range, not_lt] at hm
        simp [pSpinTerm_def, pSpinTruncWeights_def, show ¬ m + 2 < M + 2 by omega]]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : m < M := Finset.mem_range.mp hm
      simp [pSpinTerm_def, pSpinTruncWeights_def, show m + 2 < M + 2 by omega]
    simp_rw [heq]
    exact (hω τ).hasSum.tendsto_sum_nat
  have hnum := (Real.continuous_exp.tendsto _).comp
    ((hham σ).add (tendsto_const_nhds (x := h * ∑ i, isingSpin (σ i))))
  have hden := tendsto_finset_sum_real Finset.univ fun τ _ ↦
    (Real.continuous_exp.tendsto _).comp
      ((hham τ).add (tendsto_const_nhds (x := h * ∑ i, isingSpin (τ i))))
  exact hnum.div hden (pSpinPartition_ne_zero β (gInf N) h ω)


end GaussianIBP

end ProbabilityTheory
