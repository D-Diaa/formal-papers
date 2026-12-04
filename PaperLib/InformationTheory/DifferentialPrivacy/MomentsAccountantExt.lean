module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Moments Accountant and Adaptive Differential Privacy Composition

Relational $(\varepsilon, \delta)$-approximate differential privacy, the moments accountant
$\alpha(\lambda) = \lambda^+ D_{\lambda + 1}(P \Vert Q)$ and its worst-case auxiliary supremum,
$T$-round adaptive Markov-kernel composition, tail-to-DP conversion, and univariate and
multivariate isotropic Gaussian subsampling mixture bounds (all proved under standard axioms).

## Main declarations

- `InformationTheory.IsApproxIndistinguishable.comp_right`, `InformationTheory.IsAdjacentApproxDP`,
  `InformationTheory.isDifferentiallyPrivate_iff_isAdjacentApproxDP`,
  `InformationTheory.IsAdjacentApproxDP.comp_right`
- `InformationTheory.momentsLogMgf`, `InformationTheory.momentsLogMgf_comp_right_le`,
  `InformationTheory.momentsLogMgf_finset_sum_smul_le`,
  `InformationTheory.momentsLogMgf_le_ofReal_iff_hellingerIntegral_le`,
  `InformationTheory.auxMomentsAccountant`
- `InformationTheory.hellingerIntegral_compProd_le`, `InformationTheory.momentsLogMgf_compProd_le`,
  `InformationTheory.adaptiveTranscript`, `InformationTheory.momentsLogMgf_adaptiveTranscript_le`
- `InformationTheory.measureReal_le_exp_mul_add_of_hellingerIntegral_le`,
  `InformationTheory.isApproxIndistinguishable_of_momentsLogMgf_le`,
  `InformationTheory.isAdjacentApproxDP_of_momentsLogMgf_le`,
  `InformationTheory.isAdjacentApproxDP_of_auxMomentsAccountant_le`
- `InformationTheory.gaussianMixtureReal`,
  `InformationTheory.renyiDiv_gaussianMixtureReal_anti_sigma`,
  `InformationTheory.momentsLogMgf_gaussianMixtureReal_anti_sigma`,
  `InformationTheory.momentsLogMgf_multivariateGaussian_mixture_le`
- `InformationTheory.momentsLogMgf_gaussianReal_same_var`,
  `InformationTheory.momentsLogMgf_gaussianReal_zero_one`,
  `InformationTheory.exists_bool_momentsLogMgf_pos_lt_top`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace InformationTheory

/-! ### Relational $(\varepsilon, \delta)$-approximate differential privacy -/

/-- Markov-kernel post-processing invariance for $(\varepsilon, \delta)$-approximate
indistinguishability between probability measures $P$ and $Q$. -/
theorem IsApproxIndistinguishable.comp_right {Y Y' : Type*} [MeasurableSpace Y]
    [MeasurableSpace Y'] {ε δ : ℝ} {P Q : Measure Y} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : IsApproxIndistinguishable ε δ P Q) (κ : Kernel Y Y')
    [IsMarkovKernel κ] : IsApproxIndistinguishable ε δ (κ ∘ₘ P) (κ ∘ₘ Q) := by
  have hcomp : ∀ μ : Measure Y, (μ.bind fun y ↦ (κ y).map (Prod.mk y)).map Prod.snd = κ ∘ₘ μ := by
    intro μ; ext E hE
    have hm : Measurable fun y : Y ↦ (κ y).map (Prod.mk y) :=
      Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp_rw [Measure.map_apply measurable_prodMk_left hs]
        exact Kernel.measurable_kernel_prodMk_left hs
    rw [Measure.map_apply measurable_snd hE, Measure.bind_apply (measurable_snd hE) hm.aemeasurable,
      Measure.bind_apply hE κ.aemeasurable]
    exact lintegral_congr fun y ↦ Measure.map_apply measurable_prodMk_left (measurable_snd hE)
  have hjoint := h.bindProd_of_isProbabilityMeasure κ.aemeasurable κ.aemeasurable
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (fun y ↦ isApproxIndistinguishable_zero_zero_refl (κ y))
  simpa only [add_zero, hcomp P, hcomp Q] using hjoint.map measurable_snd

/-- Relational $(\varepsilon, \delta)$-approximate differential privacy with respect to `Adj`. -/
def IsAdjacentApproxDP {D Y : Type*} [MeasurableSpace Y] (Adj : D → D → Prop)
    (M : D → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ ⦃d d' : D⦄, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d')

/-- Unfolding formula for `InformationTheory.IsAdjacentApproxDP`. -/
theorem isAdjacentApproxDP_def {D Y : Type*} [MeasurableSpace Y] (Adj : D → D → Prop)
    (M : D → Measure Y) (ε δ : ℝ) :
    IsAdjacentApproxDP Adj M ε δ =
      (∀ ⦃d d' : D⦄, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d')) := by rfl

/-- Characterization of `InformationTheory.IsAdjacentApproxDP`. -/
@[simp, grind =] theorem isAdjacentApproxDP_iff {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (M : D → Measure Y) (ε δ : ℝ) :
    IsAdjacentApproxDP Adj M ε δ ↔
      ∀ ⦃d d' : D⦄, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d') := by rfl

/-- Dataset-Hamming `IsDifferentiallyPrivate` coincides with `IsAdjacentApproxDP`. -/
theorem isDifferentiallyPrivate_iff_isAdjacentApproxDP {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (M : (Fin n → Z) → Measure Y) (ε δ : ℝ) :
    IsDifferentiallyPrivate M ε δ ↔ IsAdjacentApproxDP AdjacentDatasets M ε δ := by
  rw [isDifferentiallyPrivate_iff, isAdjacentApproxDP_iff]

/-- Parameter monotonicity for `InformationTheory.IsAdjacentApproxDP`. -/
theorem IsAdjacentApproxDP.mono {D Y : Type*} [MeasurableSpace Y] {Adj : D → D → Prop}
    {M : D → Measure Y} {ε₁ ε₂ δ₁ δ₂ : ℝ} (h : IsAdjacentApproxDP Adj M ε₁ δ₁)
    (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) : IsAdjacentApproxDP Adj M ε₂ δ₂ :=
  fun _ _ hadj ↦ (h hadj).mono hε hδ

/-- Deterministic measurable post-processing invariance for `IsAdjacentApproxDP`. -/
theorem IsAdjacentApproxDP.map {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {Adj : D → D → Prop} {M : D → Measure Y} {ε δ : ℝ} (h : IsAdjacentApproxDP Adj M ε δ)
    {f : Y → Y'} (hf : Measurable f) : IsAdjacentApproxDP Adj (fun d ↦ (M d).map f) ε δ :=
  fun _ _ hadj ↦ (h hadj).map hf

/-- Markov-kernel post-processing invariance for probability-measure `IsAdjacentApproxDP`. -/
theorem IsAdjacentApproxDP.comp_right {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {Adj : D → D → Prop} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)] {ε δ : ℝ}
    (h : IsAdjacentApproxDP Adj M ε δ) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsAdjacentApproxDP Adj (fun d ↦ κ ∘ₘ M d) ε δ :=
  fun _ _ hadj ↦ (h hadj).comp_right κ

/-! ### Moments accountant, mixture quasiconvexity, and Hellinger integral bridge -/

/-- Order-$\lambda$ log-moment generating functional
$\alpha(\lambda; P \Vert Q) = \lambda^+ D_{\lambda + 1}(P \Vert Q) \in [0, \infty]$. -/
noncomputable def momentsLogMgf {Y : Type*} [MeasurableSpace Y] (lam : ℝ)
    (P Q : Measure Y) : ℝ≥0∞ :=
  ENNReal.ofReal lam * renyiDiv (ENNReal.ofReal (lam + 1)) P Q

/-- Unfolding formula for `InformationTheory.momentsLogMgf`. -/
theorem momentsLogMgf_def {Y : Type*} [MeasurableSpace Y] (lam : ℝ) (P Q : Measure Y) :
    momentsLogMgf lam P Q = ENNReal.ofReal lam * renyiDiv (ENNReal.ofReal (lam + 1)) P Q := by rfl

/-- For any probability measure $P$, $\alpha(\lambda; P \Vert P) = 0$. -/
@[simp, grind =] theorem momentsLogMgf_self {Y : Type*} [MeasurableSpace Y] (lam : ℝ)
    (P : Measure Y) [IsProbabilityMeasure P] : momentsLogMgf lam P P = 0 := by
  rw [momentsLogMgf_def, renyiDiv_self, mul_zero]

/-- Data processing inequality for `momentsLogMgf` under a measurable map $g$. -/
theorem momentsLogMgf_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (lam : ℝ)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : X → Y}
    (hg : Measurable g) : momentsLogMgf lam (P.map g) (Q.map g) ≤ momentsLogMgf lam P Q :=
  mul_le_mul_right (renyiDiv_map_le _ hg) _

/-- Invariance of `momentsLogMgf` under a measurable equivalence $e : X \simeq_m Y$. -/
theorem momentsLogMgf_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (lam : ℝ) {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : X ≃ᵐ Y) :
    momentsLogMgf lam (P.map e) (Q.map e) = momentsLogMgf lam P Q := by
  rw [momentsLogMgf_def, momentsLogMgf_def, renyiDiv_map_measurableEquiv _ e]

/-- Data processing inequality for `momentsLogMgf` under Markov-kernel composition. -/
theorem momentsLogMgf_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (lam : ℝ) {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    momentsLogMgf lam (κ ∘ₘ P) (κ ∘ₘ Q) ≤ momentsLogMgf lam P Q :=
  mul_le_mul_right (renyiDiv_comp_right_le _ κ) _

/-- Joint quasiconvexity of `momentsLogMgf` on binary convex mixtures of probability measures. -/
theorem momentsLogMgf_smul_add_smul_le_max {Y : Type*} [MeasurableSpace Y]
    {P₁ P₂ Q₁ Q₂ : Measure Y} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (lam : ℝ) :
    momentsLogMgf lam (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
        (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) ≤
      max (momentsLogMgf lam P₁ Q₁) (momentsLogMgf lam P₂ Q₂) := by
  rw [momentsLogMgf_def, momentsLogMgf_def, momentsLogMgf_def]
  refine (mul_le_mul_right (renyiDiv_smul_add_smul_le_max ha hb hab _) _).trans ?_
  rcases le_total (renyiDiv (ENNReal.ofReal (lam + 1)) P₁ Q₁)
      (renyiDiv (ENNReal.ofReal (lam + 1)) P₂ Q₂) with hle | hge
  · rw [max_eq_right hle, max_eq_right (mul_le_mul_right hle _)]
  · rw [max_eq_left hge, max_eq_left (mul_le_mul_right hge _)]

private lemma isProbabilityMeasure_finset_sum_smul {ι Y : Type*} [MeasurableSpace Y]
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (P : ι → Measure Y) [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • P i) := by
  classical
  have huniv : (∑ i ∈ s, ENNReal.ofReal (w i) • P i) Set.univ = ∑ i ∈ s, ENNReal.ofReal (w i) := by
    clear hw hsum; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ih,
        Finset.sum_insert ha]
  exact ⟨by rw [huniv, ← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]⟩

/-- Joint quasiconvexity of `momentsLogMgf` on finite convex combinations of probability measures.
-/
theorem momentsLogMgf_finset_sum_smul_le {ι Y : Type*} [MeasurableSpace Y]
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (P Q : ι → Measure Y) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {lam : ℝ} {B : ℝ≥0∞} (hB : ∀ i ∈ s, momentsLogMgf lam (P i) (Q i) ≤ B) :
    momentsLogMgf lam (∑ i ∈ s, ENNReal.ofReal (w i) • P i)
      (∑ i ∈ s, ENNReal.ofReal (w i) • Q i) ≤ B := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hsum
  | @insert a s ha ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws_mem : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hws : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws_mem
    have hab : w a + ∑ i ∈ s, w i = 1 := by simpa [Finset.sum_insert ha] using hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rcases hws.eq_or_lt with hws0 | hws_pos
    · have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hws_mem).mp hws0.symm
      rw [Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi],
        Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi], show w a = 1 by linarith,
        ENNReal.ofReal_one, one_smul, one_smul, add_zero, add_zero]
      exact hB a (Finset.mem_insert_self a s)
    · let ws := ∑ i ∈ s, w i; let w' : ι → ℝ := fun i ↦ w i / ws
      have hw'_nn : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hws_mem i hi) hws_pos.le
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        dsimp [w']; rw [← Finset.sum_div]; exact div_self hws_pos.ne'
      have := isProbabilityMeasure_finset_sum_smul s hw'_nn hw'_sum P
      have := isProbabilityMeasure_finset_sum_smul s hw'_nn hw'_sum Q
      have hsmul : ∀ R : ι → Measure Y,
          ENNReal.ofReal ws • ∑ i ∈ s, ENNReal.ofReal (w' i) • R i =
            ∑ i ∈ s, ENNReal.ofReal (w i) • R i := fun R ↦ by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← ENNReal.ofReal_mul hws_pos.le, mul_div_cancel₀ _ hws_pos.ne']
      rw [← hsmul P, ← hsmul Q]
      exact (momentsLogMgf_smul_add_smul_le_max hwa hws_pos.le hab lam).trans
        (max_le (hB a (Finset.mem_insert_self a s))
          (ih hw'_nn hw'_sum fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)))

private lemma exp_momentsLogMgf {Y : Type*} [MeasurableSpace Y] {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) :
    EReal.exp (momentsLogMgf lam P Q : EReal) = hellingerIntegral (lam + 1) P Q := by
  have hα0 : ENNReal.ofReal (lam + 1) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hα1 : ENNReal.ofReal (lam + 1) ≠ 1 := fun h ↦ by
    have hto := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at hto; linarith
  have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) hα0 hα1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith), show lam + 1 - 1 = lam by ring] at hexp
  have hcoe : ((lam : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal (lam + 1)) P Q : EReal) =
      (momentsLogMgf lam P Q : EReal) := by
    rw [momentsLogMgf_def, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hlam.le]
  rwa [← hcoe]

/-- For probability measures $P, Q$ and $\lambda > 0$, $H_{\lambda + 1}(P \Vert Q) \le e^c$ implies
$\alpha(\lambda; P \Vert Q) \le c$. -/
theorem momentsLogMgf_le_of_hellingerIntegral_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {lam c : ℝ}
    (hlam : 0 < lam) (h : hellingerIntegral (lam + 1) P Q ≤ ENNReal.ofReal (Real.exp c)) :
    momentsLogMgf lam P Q ≤ ENNReal.ofReal c := by
  have h1 : ENNReal.ofReal (Real.exp 0) ≤ ENNReal.ofReal (Real.exp c) := by
    rw [Real.exp_zero, ENNReal.ofReal_one]
    exact (one_le_hellingerIntegral (μ := P) (ν := Q) (by linarith)).trans h
  have hc : 0 ≤ c := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos c).le).mp h1)
  rwa [← EReal.coe_ennreal_le_coe_ennreal_iff, ← EReal.exp_le_exp_iff, exp_momentsLogMgf hlam,
    EReal.coe_ennreal_ofReal, max_eq_left hc, EReal.exp_coe]

/-- For probability measures $P, Q$, $\lambda > 0$, and $c \ge 0$, $\alpha(\lambda; P \Vert Q) \le
c$ implies $H_{\lambda + 1}(P \Vert Q) \le e^c$. -/
theorem hellingerIntegral_le_of_momentsLogMgf_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) (h : momentsLogMgf lam P Q ≤ ENNReal.ofReal c) :
    hellingerIntegral (lam + 1) P Q ≤ ENNReal.ofReal (Real.exp c) := by
  rwa [← exp_momentsLogMgf hlam, ← EReal.exp_coe, ← max_eq_left hc, ← EReal.coe_ennreal_ofReal,
    EReal.exp_le_exp_iff, EReal.coe_ennreal_le_coe_ennreal_iff]

/-- Equivalence between $\alpha(\lambda; P \Vert Q) \le c$ and $H_{\lambda + 1}(P \Vert Q) \le e^c$
for $\lambda > 0$ and $c \ge 0$. -/
theorem momentsLogMgf_le_ofReal_iff_hellingerIntegral_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) :
    momentsLogMgf lam P Q ≤ ENNReal.ofReal c ↔
      hellingerIntegral (lam + 1) P Q ≤ ENNReal.ofReal (Real.exp c) :=
  ⟨hellingerIntegral_le_of_momentsLogMgf_le hlam hc, momentsLogMgf_le_of_hellingerIntegral_le hlam⟩

/-- Worst-case auxiliary moments accountant $\alpha_M(\lambda)$. -/
noncomputable def auxMomentsAccountant {Aux D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (M : Aux → D → Measure Y) (lam : ℝ) : ℝ≥0∞ :=
  ⨆ (aux : Aux) (d : D) (d' : D) (_ : Adj d d'), momentsLogMgf lam (M aux d) (M aux d')

/-- Unfolding formula for `InformationTheory.auxMomentsAccountant`. -/
theorem auxMomentsAccountant_def {Aux D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (M : Aux → D → Measure Y) (lam : ℝ) :
    auxMomentsAccountant Adj M lam =
      ⨆ (aux : Aux) (d : D) (d' : D) (_ : Adj d d'),
        momentsLogMgf lam (M aux d) (M aux d') := by rfl

/-- Pointwise upper bound by `auxMomentsAccountant` on adjacent inputs. -/
theorem momentsLogMgf_le_auxMomentsAccountant {Aux D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} (M : Aux → D → Measure Y) (lam : ℝ) (aux : Aux) {d d' : D}
    (hadj : Adj d d') :
    momentsLogMgf lam (M aux d) (M aux d') ≤ auxMomentsAccountant Adj M lam := by
  rw [auxMomentsAccountant_def]
  exact le_iSup_of_le aux (le_iSup_of_le d (le_iSup_of_le d' (le_iSup_of_le hadj le_rfl)))

/-- Supremum universal property for `InformationTheory.auxMomentsAccountant`. -/
@[simp, grind =] theorem auxMomentsAccountant_le_iff {Aux D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : Aux → D → Measure Y} {lam : ℝ} {B : ℝ≥0∞} :
    auxMomentsAccountant Adj M lam ≤ B ↔
      ∀ (aux : Aux) ⦃d d' : D⦄, Adj d d' → momentsLogMgf lam (M aux d) (M aux d') ≤ B := by
  simp [auxMomentsAccountant_def]

/-! ### Adaptive composition and tail-to-DP conversion -/

private lemma nonempty_of_prob {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] : Nonempty X := by
  by_contra h; rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h1; exact zero_ne_one h1

/-- Multiplicative two-step adaptive `compProd` bound for Hellinger integrals ($\lambda > 0$). -/
private theorem hellingerIntegral_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (κ η : Kernel X Y)
    [IsMarkovKernel κ] [IsMarkovKernel η] {lam : ℝ} (hlam : 0 < lam) {c₁ c₂ : ℝ≥0∞}
    (h₁ : hellingerIntegral (lam + 1) P Q ≤ c₁)
    (h₂ : ∀ x, hellingerIntegral (lam + 1) (κ x) (η x) ≤ c₂) :
    hellingerIntegral (lam + 1) (P ⊗ₘ κ) (Q ⊗ₘ η) ≤ c₁ * c₂ := by
  have hgt : 1 < lam + 1 := by linarith
  have hc₁_pos : 1 ≤ c₁ := (one_le_hellingerIntegral hgt).trans h₁
  have ⟨x₀⟩ := nonempty_of_prob P
  have hc₂_pos : 1 ≤ c₂ := (one_le_hellingerIntegral hgt).trans (h₂ x₀)
  rcases eq_or_ne c₁ ∞ with rfl | hc₁_fin
  · rw [ENNReal.top_mul (pos_iff_ne_zero.mp (zero_lt_one.trans_le hc₂_pos))]; exact le_top
  rcases eq_or_ne c₂ ∞ with rfl | hc₂_fin
  · rw [ENNReal.mul_top (pos_iff_ne_zero.mp (zero_lt_one.trans_le hc₁_pos))]; exact le_top
  have hPQ : P ≪ Q := fun E hE ↦ by
    by_contra hPE; apply hc₁_fin; apply top_unique
    rwa [← hellingerIntegral_of_one_lt_of_not_ac hgt fun hac ↦ hPE (hac hE)]
  have hκη : ∀ x, κ x ≪ η x := fun x E hE ↦ by
    by_contra hκE; apply hc₂_fin; apply top_unique
    exact (hellingerIntegral_of_one_lt_of_not_ac hgt fun hac ↦ hκE (hac hE)) ▸ h₂ x
  rw [hellingerIntegral_of_one_lt_of_ac hgt (hPQ.compProd (ae_of_all P hκη))]
  have hrn : ∀ᵐ p ∂(Q ⊗ₘ η), (P ⊗ₘ κ).rnDeriv (Q ⊗ₘ η) p ^ (lam + 1) =
      P.rnDeriv Q p.1 ^ (lam + 1) * κ.rnDeriv η p.1 p.2 ^ (lam + 1) :=
    (rnDeriv_measure_compProd P Q κ η).mono fun p hp ↦ by
      rw [hp, ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  have hm : Measurable fun p : X × Y ↦
      P.rnDeriv Q p.1 ^ (lam + 1) * κ.rnDeriv η p.1 p.2 ^ (lam + 1) :=
    (((P.measurable_rnDeriv Q).comp measurable_fst).pow_const (lam + 1)).mul
      ((κ.measurable_rnDeriv η).pow_const (lam + 1))
  rw [lintegral_congr_ae hrn, Measure.lintegral_compProd hm]
  have hinner : ∀ x : X, ∫⁻ y, P.rnDeriv Q x ^ (lam + 1) * κ.rnDeriv η x y ^ (lam + 1) ∂(η x) ≤
      P.rnDeriv Q x ^ (lam + 1) * c₂ := fun x ↦ by
    rw [lintegral_const_mul _ (((κ.measurable_rnDeriv η).of_uncurry_left).pow_const (lam + 1))]
    refine mul_le_mul_right ?_ _
    have hkern_eq : ∫⁻ y, κ.rnDeriv η x y ^ (lam + 1) ∂(η x) =
        ∫⁻ y, (κ x).rnDeriv (η x) y ^ (lam + 1) ∂(η x) :=
      lintegral_congr_ae ((κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := x)).mono fun y hy ↦ by
        dsimp only; rw [hy])
    rw [hkern_eq, ← hellingerIntegral_of_one_lt_of_ac hgt (hκη x)]; exact h₂ x
  exact (lintegral_mono hinner).trans ((lintegral_mul_const c₂
    ((P.measurable_rnDeriv Q).pow_const (lam + 1))).trans_le
      (hellingerIntegral_of_one_lt_of_ac hgt hPQ ▸ mul_le_mul_left h₁ c₂))

/-- Additive two-step adaptive `compProd` composition bound for `momentsLogMgf`. -/
theorem momentsLogMgf_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (κ η : Kernel X Y)
    [IsMarkovKernel κ] [IsMarkovKernel η] {lam : ℝ} (hlam : 0 < lam) {B₂ : ℝ≥0∞}
    (h₂ : ∀ x, momentsLogMgf lam (κ x) (η x) ≤ B₂) :
    momentsLogMgf lam (P ⊗ₘ κ) (Q ⊗ₘ η) ≤ momentsLogMgf lam P Q + B₂ := by
  set B₁ := momentsLogMgf lam P Q
  rcases eq_or_ne B₁ ∞ with hB₁ | hB₁; · simp [hB₁]
  rcases eq_or_ne B₂ ∞ with rfl | hB₂; · simp
  have hb₁_eq : ENNReal.ofReal B₁.toReal = B₁ := ENNReal.ofReal_toReal hB₁
  have hb₂_eq : ENNReal.ofReal B₂.toReal = B₂ := ENNReal.ofReal_toReal hB₂
  have hH₁ := hellingerIntegral_le_of_momentsLogMgf_le hlam ENNReal.toReal_nonneg hb₁_eq.symm.le
  have hH₂ := fun x ↦ hellingerIntegral_le_of_momentsLogMgf_le hlam ENNReal.toReal_nonneg
    ((h₂ x).trans_eq hb₂_eq.symm)
  have hH := (hellingerIntegral_compProd_le κ η hlam hH₁ hH₂).trans_eq <| by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine (momentsLogMgf_le_of_hellingerIntegral_le hlam hH).trans_eq ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hb₁_eq, hb₂_eq]

/-- Finite-horizon $T$-round adaptive transcript distribution on $\mathrm{Fin}\,T \to Y$. -/
noncomputable def adaptiveTranscript {Y : Type*} [MeasurableSpace Y] :
    (T : ℕ) → ((t : Fin T) → Kernel (Fin t → Y) Y) → Measure (Fin T → Y)
  | 0, _ => Measure.dirac Fin.elim0
  | T + 1, κ => ((adaptiveTranscript T (fun t ↦ κ t.castSucc)) ⊗ₘ (κ (Fin.last T))).map
      (fun p : (Fin T → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2)

/-- Base-case evaluation of `adaptiveTranscript` at $T = 0$. -/
@[simp, grind =] theorem adaptiveTranscript_zero {Y : Type*} [MeasurableSpace Y]
    (κ : (t : Fin 0) → Kernel (Fin t → Y) Y) :
    adaptiveTranscript 0 κ = Measure.dirac Fin.elim0 := by rfl

/-- Recursive step evaluation of `adaptiveTranscript` at $T + 1$. -/
theorem adaptiveTranscript_succ {Y : Type*} [MeasurableSpace Y] (T : ℕ)
    (κ : (t : Fin (T + 1)) → Kernel (Fin t → Y) Y) :
    adaptiveTranscript (T + 1) κ =
      ((adaptiveTranscript T (fun t ↦ κ t.castSucc)) ⊗ₘ (κ (Fin.last T))).map
        (fun p : (Fin T → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2) := by rfl

private lemma measurable_snoc_prod {Y : Type*} [MeasurableSpace Y] (T : ℕ) :
    Measurable fun p : (Fin T → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ i.lastCases ?_ fun j ↦ ?_
  · change Measurable fun p : (Fin T → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2 (Fin.last T)
    simp_rw [Fin.snoc_last]; exact measurable_snd
  · change Measurable fun p : (Fin T → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2 j.castSucc
    simp_rw [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

/-- When every round kernel $\kappa_t$ is Markov, `adaptiveTranscript T κ` is a probability
measure. -/
instance isProbabilityMeasure_adaptiveTranscript {Y : Type*} [MeasurableSpace Y] (T : ℕ)
    (κ : (t : Fin T) → Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ t)] :
    IsProbabilityMeasure (adaptiveTranscript T κ) := by
  induction T with
  | zero => rw [adaptiveTranscript_zero]; infer_instance
  | succ T ih =>
    rw [adaptiveTranscript_succ]; have := ih (fun t ↦ κ t.castSucc)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_snoc_prod T).aemeasurable).mpr
      inferInstance

/-- **Adaptive composition for the moments accountant**: across $T$ adaptive rounds on a countably
generated outcome space $Y$, uniform per-round bounds $B_t$ sum across rounds. -/
theorem momentsLogMgf_adaptiveTranscript_le {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {T : ℕ}
    (κ₁ κ₂ : (t : Fin T) → Kernel (Fin t → Y) Y)
    [∀ t, IsMarkovKernel (κ₁ t)] [∀ t, IsMarkovKernel (κ₂ t)]
    {lam : ℝ} (hlam : 0 < lam) {B : Fin T → ℝ≥0∞}
    (hB : ∀ (t : Fin T) (h : Fin t → Y), momentsLogMgf lam (κ₁ t h) (κ₂ t h) ≤ B t) :
    momentsLogMgf lam (adaptiveTranscript T κ₁) (adaptiveTranscript T κ₂) ≤ ∑ t : Fin T, B t := by
  induction T with
  | zero => simp [adaptiveTranscript_zero]
  | succ T ih =>
    rw [adaptiveTranscript_succ, adaptiveTranscript_succ, Fin.sum_univ_castSucc]
    exact (momentsLogMgf_map_le lam (measurable_snoc_prod T)).trans
      ((momentsLogMgf_compProd_le _ _ hlam (hB (Fin.last T))).trans
        (add_le_add (ih (fun t ↦ κ₁ t.castSucc) (fun t ↦ κ₂ t.castSucc)
          (fun t h ↦ hB t.castSucc h)) le_rfl))

/-- Eventwise privacy-loss tail conversion from $H_{\lambda + 1}(P \Vert Q) \le e^{\alpha}$
($\lambda > 0$) to $P(E) \le e^\varepsilon Q(E) + e^{\alpha - \lambda \varepsilon}$. -/
theorem measureReal_le_exp_mul_add_of_hellingerIntegral_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {lam ε α_bound : ℝ}
    (hlam : 0 < lam) (hH : hellingerIntegral (lam + 1) P Q ≤ ENNReal.ofReal (Real.exp α_bound))
    {E : Set Y} (hE : MeasurableSet E) :
    P.real E ≤ Real.exp ε * Q.real E + Real.exp (α_bound - lam * ε) := by
  have hgt : 1 < lam + 1 := by linarith
  have hPQ : P ≪ Q := fun S hS ↦ by
    by_contra hPS; apply ENNReal.ofReal_ne_top (r := Real.exp α_bound); apply top_unique
    rwa [← hellingerIntegral_of_one_lt_of_not_ac hgt fun hac ↦ hPS (hac hS)]
  let r := P.rnDeriv Q; let thr := ENNReal.ofReal (Real.exp ε)
  let G : Set Y := {y | r y ≤ thr}; let B : Set Y := {y | thr < r y}
  have hGm : MeasurableSet G := measurableSet_le (P.measurable_rnDeriv Q) measurable_const
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (P.measurable_rnDeriv Q)
  have hdisj : Disjoint (E ∩ G) (E ∩ B) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (Set.disjoint_left.mpr fun _ (hg : r _ ≤ thr) (hb : thr < r _) ↦ not_lt_of_ge hg hb)
  have hunion : (E ∩ G) ∪ (E ∩ B) = E := by
    ext y; simp only [Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hy ↦ (le_or_gt (r y) thr).imp (And.intro hy) (And.intro hy)⟩
  have hPE_split : P E = P (E ∩ G) + P (E ∩ B) := by
    conv_lhs => rw [← hunion]; exact measure_union hdisj (hE.inter hBm)
  have hwd : ∀ {S : Set Y}, MeasurableSet S → P S = ∫⁻ y in S, r y ∂Q := fun {S} hS ↦ by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P Q hPQ]; exact withDensity_apply r hS
  have hG_bound : P (E ∩ G) ≤ thr * Q E := by
    rw [hwd (hE.inter hGm)]
    exact (setLIntegral_mono' (hE.inter hGm) fun _ hy ↦ hy.2).trans
      (by simpa using mul_le_mul_right (measure_mono Set.inter_subset_left) thr)
  have hthr_pow : thr ^ lam = ENNReal.ofReal (Real.exp (lam * ε)) := by
    dsimp [thr]; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul, mul_comm ε lam]
  have hB_mul : ENNReal.ofReal (Real.exp (lam * ε)) * P B ≤ ENNReal.ofReal (Real.exp α_bound) := by
    rw [← hthr_pow, hwd hBm, ← lintegral_const_mul _ (P.measurable_rnDeriv Q)]
    refine (setLIntegral_mono' (g := fun y ↦ r y ^ (lam + 1)) hBm fun y (hy : thr < r y) ↦ ?_).trans
      ((setLIntegral_le_lintegral B _).trans
        ((hellingerIntegral_of_one_lt_of_ac hgt hPQ).symm ▸ hH))
    exact (mul_le_mul_left (ENNReal.rpow_le_rpow hy.le hlam.le) (r y)).trans_eq
      (by rw [ENNReal.rpow_add_of_nonneg lam 1 hlam.le zero_le_one, ENNReal.rpow_one])
  have hB_bound : P (E ∩ B) ≤ ENNReal.ofReal (Real.exp (α_bound - lam * ε)) := by
    calc P (E ∩ B) ≤ P B := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal (Real.exp (-(lam * ε))) *
          (ENNReal.ofReal (Real.exp (lam * ε)) * P B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(lam * ε))) * ENNReal.ofReal (Real.exp α_bound) :=
        mul_le_mul_right hB_mul _
      _ = ENNReal.ofReal (Real.exp (α_bound - lam * ε)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg, add_comm]
  have htot : P E ≤ thr * Q E + ENNReal.ofReal (Real.exp (α_bound - lam * ε)) :=
    hPE_split ▸ add_le_add hG_bound hB_bound
  have hmul_ne : thr * Q E ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E)
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top P E)
    (ENNReal.add_ne_top.mpr ⟨hmul_ne, ENNReal.ofReal_ne_top⟩)).mpr htot
  rwa [ENNReal.toReal_add hmul_ne ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos ε).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← measureReal_def, ← measureReal_def] at hreal

/-- Symmetric moments-accountant tail conversion to $(\varepsilon, \delta)$-approximate
indistinguishability. -/
theorem isApproxIndistinguishable_of_momentsLogMgf_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam ε δ α_bound : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α_bound)
    (hPQ : momentsLogMgf lam P Q ≤ ENNReal.ofReal α_bound)
    (hQP : momentsLogMgf lam Q P ≤ ENNReal.ofReal α_bound)
    (hδ : Real.exp (α_bound - lam * ε) ≤ δ) : IsApproxIndistinguishable ε δ P Q := by
  rw [isApproxIndistinguishable_iff_forall]
  have hHPQ := hellingerIntegral_le_of_momentsLogMgf_le hlam hα hPQ
  have hHQP := hellingerIntegral_le_of_momentsLogMgf_le hlam hα hQP
  exact fun E hE ↦
    ⟨(measureReal_le_exp_mul_add_of_hellingerIntegral_le hlam hHPQ hE).trans (add_le_add le_rfl hδ),
     (measureReal_le_exp_mul_add_of_hellingerIntegral_le hlam hHQP hE).trans (add_le_add le_rfl hδ)⟩

/-- Relational tail conversion from two-sided `momentsLogMgf` bounds to `IsAdjacentApproxDP`. -/
theorem isAdjacentApproxDP_of_momentsLogMgf_le {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    {lam ε δ α_bound : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α_bound)
    (hPQ : ∀ ⦃d d' : D⦄, Adj d d' → momentsLogMgf lam (M d) (M d') ≤ ENNReal.ofReal α_bound)
    (hQP : ∀ ⦃d d' : D⦄, Adj d d' → momentsLogMgf lam (M d') (M d) ≤ ENNReal.ofReal α_bound)
    (hδ : Real.exp (α_bound - lam * ε) ≤ δ) : IsAdjacentApproxDP Adj M ε δ :=
  fun _ _ hadj ↦ isApproxIndistinguishable_of_momentsLogMgf_le hlam hα (hPQ hadj) (hQP hadj) hδ

/-- Relational tail conversion from `auxMomentsAccountant` over a symmetric adjacency relation. -/
theorem isAdjacentApproxDP_of_auxMomentsAccountant_le {Aux D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} (hSymm : ∀ ⦃d d' : D⦄, Adj d d' → Adj d' d) {M : Aux → D → Measure Y}
    [∀ aux d, IsProbabilityMeasure (M aux d)] {lam ε δ α_bound : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α_bound)
    (hM : auxMomentsAccountant Adj M lam ≤ ENNReal.ofReal α_bound)
    (hδ : Real.exp (α_bound - lam * ε) ≤ δ) (aux : Aux) :
    IsAdjacentApproxDP Adj (M aux) ε δ :=
  isAdjacentApproxDP_of_momentsLogMgf_le hlam hα
    (fun _ _ hadj ↦ (momentsLogMgf_le_auxMomentsAccountant M lam aux hadj).trans hM)
    (fun _ _ hadj ↦ (momentsLogMgf_le_auxMomentsAccountant M lam aux (hSymm hadj)).trans hM) hδ

/-! ### Gaussian subsampling mixtures and multivariate isotropic shift reduction -/

/-- Univariate subsampled Gaussian mixture $(1 - q) \mathcal{N}(0, v) + q \mathcal{N}(m, v)$. -/
noncomputable def gaussianMixtureReal (q m : ℝ) (v : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • gaussianReal 0 v + ENNReal.ofReal q • gaussianReal m v

/-- Unfolding formula for `InformationTheory.gaussianMixtureReal`. -/
theorem gaussianMixtureReal_def (q m : ℝ) (v : ℝ≥0) :
    gaussianMixtureReal q m v =
      ENNReal.ofReal (1 - q) • gaussianReal 0 v + ENNReal.ofReal q • gaussianReal m v := by rfl

/-- For $q \in [0, 1]$, `gaussianMixtureReal q m v` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_gaussianMixtureReal {q : ℝ} (hq : q ∈ Set.Icc 0 1) (m : ℝ)
    (v : ℝ≥0) : IsProbabilityMeasure (gaussianMixtureReal q m v) :=
  ⟨by rw [gaussianMixtureReal_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hq.2) hq.1,
        sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma map_smul_add_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a b : ℝ≥0∞) (μ₁ μ₂ : Measure X) {f : X → Y} (hf : Measurable f) :
    (a • μ₁ + b • μ₂).map f = a • μ₁.map f + b • μ₂.map f := by
  ext s hs; simp [Measure.map_apply hf hs]

private lemma prod_smul_add_smul_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a b : ℝ≥0∞) (μ₁ μ₂ : Measure X) (ν : Measure Y) [SigmaFinite ν] :
    (a • μ₁ + b • μ₂).prod ν = a • (μ₁.prod ν) + b • (μ₂.prod ν) := by
  ext s hs
  rw [Measure.prod_apply hs, add_apply, smul_apply, smul_apply, Measure.prod_apply hs,
    Measure.prod_apply hs, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]

private lemma renyiDiv_conv_right_le {P Q ν : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure ν] (α : ℝ≥0∞) :
    renyiDiv α (P ∗ ν) (Q ∗ ν) ≤ renyiDiv α P Q := by
  unfold Measure.conv
  exact (renyiDiv_map_le α measurable_add).trans_eq (by rw [renyiDiv_prod, renyiDiv_self, add_zero])

/-- **Noise anti-monotonicity for Rényi divergence of scalar Gaussian mixtures**. -/
theorem renyiDiv_gaussianMixtureReal_anti_sigma {q m σ₁ σ₂ : ℝ} (hq : q ∈ Set.Icc 0 1)
    (hσ₁ : 0 ≤ σ₁) (hle : σ₁ ≤ σ₂) (α : ℝ≥0∞) :
    renyiDiv α (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)
        (gaussianMixtureReal q m ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) ≤
      renyiDiv α (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        (gaussianMixtureReal q m ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) ∧
    renyiDiv α (gaussianMixtureReal q m ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)
        (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) ≤
      renyiDiv α (gaussianMixtureReal q m ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) := by
  let v₁ : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg σ₁⟩; let v₂ : ℝ≥0 := ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let vd : ℝ≥0 := ⟨σ₂ ^ 2 - σ₁ ^ 2, sub_nonneg.mpr (pow_le_pow_left₀ hσ₁ hle 2)⟩
  have hv_sum : v₁ + vd = v₂ := Subtype.ext (add_sub_cancel (σ₁ ^ 2) (σ₂ ^ 2))
  have hconv_g : ∀ μ : ℝ, gaussianReal μ v₁ ∗ gaussianReal 0 vd = gaussianReal μ v₂ := fun μ ↦ by
    rw [gaussianReal_conv_gaussianReal, add_zero, hv_sum]
  have hconv_m : gaussianMixtureReal q m v₁ ∗ gaussianReal 0 vd = gaussianMixtureReal q m v₂ := by
    rw [gaussianMixtureReal_def, Measure.conv, prod_smul_add_smul_left,
      map_smul_add_smul _ _ _ _ measurable_add, ← Measure.conv, ← Measure.conv,
      hconv_g 0, hconv_g m, ← gaussianMixtureReal_def]
  have := isProbabilityMeasure_gaussianMixtureReal hq m v₁
  rw [← hconv_g 0, ← hconv_m]; exact ⟨renyiDiv_conv_right_le α, renyiDiv_conv_right_le α⟩

/-- **Noise anti-monotonicity for the moments accountant of scalar Gaussian mixtures**. -/
theorem momentsLogMgf_gaussianMixtureReal_anti_sigma {q m σ₁ σ₂ : ℝ} (hq : q ∈ Set.Icc 0 1)
    (hσ₁ : 0 ≤ σ₁) (hle : σ₁ ≤ σ₂) (lam : ℝ) :
    momentsLogMgf lam (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)
        (gaussianMixtureReal q m ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) ≤
      momentsLogMgf lam (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        (gaussianMixtureReal q m ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) ∧
    momentsLogMgf lam (gaussianMixtureReal q m ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)
        (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) ≤
      momentsLogMgf lam (gaussianMixtureReal q m ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) := by
  obtain ⟨h₁, h₂⟩ := renyiDiv_gaussianMixtureReal_anti_sigma (m := m) hq hσ₁ hle
    (ENNReal.ofReal (lam + 1))
  exact ⟨mul_le_mul_right h₁ _, mul_le_mul_right h₂ _⟩

private lemma proj_matrix_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (s : ℝ) :
    let A : Matrix ι (Unit ⊕ ι) ℝ := Matrix.of fun i o ↦
      match o with | .inl () => s * u i | .inr j => s * ((1 : Matrix ι ι ℝ) i j - u i * u j)
    A * (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) * A.transpose = (s ^ 2) • (1 : Matrix ι ι ℝ) := by
  intro A
  have hu_sum : ∑ j : ι, u j * u j = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
  rw [Matrix.mul_one]; ext i k; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [A, Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  have hexpand : ∑ j : ι, (s * ((1 : Matrix ι ι ℝ) i j - u i * u j)) *
        (s * ((1 : Matrix ι ι ℝ) k j - u k * u j)) =
      s ^ 2 * ((1 : Matrix ι ι ℝ) i k - 2 * (u i * u k) + u i * u k * ∑ j : ι, u j * u j) := by
    calc ∑ j : ι, (s * ((1 : Matrix ι ι ℝ) i j - u i * u j)) *
          (s * ((1 : Matrix ι ι ℝ) k j - u k * u j))
        = s ^ 2 * ∑ j : ι, (((1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k j -
            u k * ((1 : Matrix ι ι ℝ) i j * u j)) -
            u i * ((1 : Matrix ι ι ℝ) k j * u j) + (u i * u k) * (u j * u j)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = s ^ 2 * ((1 : Matrix ι ι ℝ) i k - 2 * (u i * u k) +
            u i * u k * ∑ j : ι, u j * u j) := by
          congr 1; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Matrix.one_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
          by_cases hik : i = k <;> [subst hik; simp [hik, Ne.symm hik]] <;> ring
  rw [hexpand, hu_sum]; ring

private lemma exists_map_proj_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (s : ℝ) :
    ∃ Ψ : ℝ × (ι → ℝ) → EuclideanSpace ℝ ι, Measurable Ψ ∧
      ∀ m : ℝ, ((gaussianReal m 1).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1)).map Ψ =
        multivariateGaussian (x + (s * m) • u) ((s ^ 2) • (1 : Matrix ι ι ℝ)) := by
  let e₁ : ℝ × (ι → ℝ) → (Unit ⊕ ι → ℝ) := fun p ↦
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ ι ↦ ℝ)).symm
      ((MeasurableEquiv.funUnique Unit ℝ).symm p.1, p.2)
  let A : Matrix ι (Unit ⊕ ι) ℝ := Matrix.of fun i o ↦
    match o with | .inl () => s * u i | .inr j => s * ((1 : Matrix ι ι ℝ) i j - u i * u j)
  have he₁_m : Measurable e₁ :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ ι ↦ ℝ)).symm.measurable.comp
      (((MeasurableEquiv.funUnique Unit ℝ).symm.measurable.comp measurable_fst).prodMk
        measurable_snd)
  have haff_m : Measurable fun v : EuclideanSpace ℝ (Unit ⊕ ι) ↦ A.toEuclideanLin v + x := by
    fun_prop
  have htoLp_m : Measurable (WithLp.toLp 2 : (Unit ⊕ ι → ℝ) → EuclideanSpace ℝ (Unit ⊕ ι)) := by
    fun_prop
  refine ⟨fun p ↦ A.toEuclideanLin (WithLp.toLp 2 (e₁ p)) + x,
    haff_m.comp (htoLp_m.comp he₁_m), fun m ↦ ?_⟩
  let μ_sum : Unit ⊕ ι → Measure ℝ := fun o ↦
    match o with | .inl () => gaussianReal m 1 | .inr _ => gaussianReal 0 1
  have : ∀ o : Unit ⊕ ι, SigmaFinite (μ_sum o) := fun o ↦ by
    cases o <;> dsimp [μ_sum] <;> infer_instance
  have hpi_eq : ((gaussianReal m 1).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1)).map e₁ =
      Measure.pi μ_sum := by
    have hprod := (measurePreserving_funUnique (gaussianReal m 1) Unit).symm.map_eq
    change (((gaussianReal m 1).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1)).map
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ ι ↦ ℝ)).symm ∘
        Prod.map (MeasurableEquiv.funUnique Unit ℝ).symm id)) = Measure.pi μ_sum
    rw [← Measure.map_map (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ ι ↦ ℝ)).symm.measurable
      ((MeasurableEquiv.funUnique Unit ℝ).symm.measurable.prodMap measurable_id),
      ← Measure.map_prod_map _ _ (MeasurableEquiv.funUnique Unit ℝ).symm.measurable measurable_id,
      Measure.map_id, hprod]
    exact (measurePreserving_sumPiEquivProdPi_symm μ_sum).map_eq
  let m_opt : EuclideanSpace ℝ (Unit ⊕ ι) := WithLp.toLp 2 fun o ↦
    match o with | .inl () => m | .inr _ => 0
  have hμ_sum : μ_sum = fun o ↦ gaussianReal (m_opt o) 1 := by ext o; cases o <;> rfl
  change (((gaussianReal m 1).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1)).map
    ((fun v ↦ A.toEuclideanLin v + x) ∘ WithLp.toLp 2 ∘ e₁)) = _
  rw [← Measure.map_map haff_m (htoLp_m.comp he₁_m), ← Measure.map_map htoLp_m he₁_m,
    hpi_eq, hμ_sum, ← TauCeti.Probability.multivariateGaussian_one_eq_map_pi m_opt,
    TauCeti.Probability.map_affine_multivariateGaussian m_opt Matrix.PosSemidef.one A x,
    proj_matrix_mul_transpose hu s]
  congr 1; ext i; simp [A, m_opt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring

/-- **Multivariate isotropic Gaussian subsampling mixture reduction**: bounded-norm shifts
$\lVert z \rVert_2 \le C$ under covariance $(C\sigma)^2 I_\iota$ reduce in both orders to the 1D
unit-shift Gaussian mixture at variance $\sigma^2$. -/
theorem momentsLogMgf_multivariateGaussian_mixture_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x z : EuclideanSpace ℝ ι)
    {C σ q : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hq : q ∈ Set.Icc 0 1) (hz : ‖z‖ ≤ C) (lam : ℝ) :
    let v_vec := ((C * σ) ^ 2) • (1 : Matrix ι ι ℝ)
    let v_1d : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P := multivariateGaussian x v_vec
    let Q := ENNReal.ofReal (1 - q) • multivariateGaussian x v_vec +
      ENNReal.ofReal q • multivariateGaussian (x + z) v_vec
    momentsLogMgf lam P Q ≤ momentsLogMgf lam (gaussianReal 0 v_1d) (gaussianMixtureReal q 1 v_1d) ∧
      momentsLogMgf lam Q P ≤
        momentsLogMgf lam (gaussianMixtureReal q 1 v_1d) (gaussianReal 0 v_1d) := by
  intro v_vec v_1d P Q
  by_cases hz0 : z = 0
  · have hQP_eq : Q = P := by
      dsimp [Q, P]; rw [hz0, add_zero, ← add_smul,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hq.2) hq.1, sub_add_cancel, ENNReal.ofReal_one,
        one_smul]
    rw [hQP_eq, momentsLogMgf_self]; exact ⟨bot_le, bot_le⟩
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hCσ_pos : 0 < C * σ := mul_pos hC hσ
    let u : EuclideanSpace ℝ ι := ‖z‖⁻¹ • z
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne']
    have hu_z : ‖z‖ • u = z := by simp [u, smul_smul, mul_inv_cancel₀ hz_pos.ne']
    let ν : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    obtain ⟨Ψ, hΨ_meas, hΨ⟩ := exists_map_proj_multivariateGaussian x hu_norm (C * σ)
    let m₀ : ℝ := ‖z‖ / (C * σ)
    have hΨ0 : ((gaussianReal 0 1).prod ν).map Ψ = P := by simpa [P, v_vec] using hΨ 0
    have hΨm : ((gaussianReal m₀ 1).prod ν).map Ψ = multivariateGaussian (x + z) v_vec := by
      simpa [ν, v_vec, m₀, mul_div_cancel₀ ‖z‖ hCσ_pos.ne', hu_z] using hΨ m₀
    have hΨmix : ((gaussianMixtureReal q m₀ 1).prod ν).map Ψ = Q := by
      rw [gaussianMixtureReal_def, prod_smul_add_smul_left, map_smul_add_smul _ _ _ _ hΨ_meas,
        hΨ0, hΨm]
    have := isProbabilityMeasure_gaussianMixtureReal hq m₀ 1
    have hdil : ∀ (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
        momentsLogMgf lam ((μ₁.prod ν).map Ψ) ((μ₂.prod ν).map Ψ) ≤ momentsLogMgf lam μ₁ μ₂ :=
      fun _ _ _ _ ↦ mul_le_mul_right ((renyiDiv_map_le _ hΨ_meas).trans_eq
        (by rw [renyiDiv_prod, renyiDiv_self, add_zero])) _
    let σ_eff : ℝ := C * σ / ‖z‖
    have hσ_le : σ ≤ σ_eff :=
      (le_div_iff₀ hz_pos).mpr (mul_comm C σ ▸ mul_le_mul_of_nonneg_left hz hσ.le)
    let e_scale : ℝ ≃ᵐ ℝ :=
      (Homeomorph.mulLeft₀ σ_eff (div_pos hCσ_pos hz_pos).ne').toMeasurableEquiv
    have he_coe : (e_scale : ℝ → ℝ) = fun t ↦ 0 + σ_eff * t := by ext t; simp [e_scale]
    let v_eff : ℝ≥0 := ⟨σ_eff ^ 2, sq_nonneg σ_eff⟩
    have he0 : (gaussianReal 0 1).map e_scale = gaussianReal 0 v_eff := by
      rw [he_coe, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1 <;> [ring; exact Subtype.ext (mul_one (σ_eff ^ 2))]
    have hem : (gaussianReal m₀ 1).map e_scale = gaussianReal 1 v_eff := by
      have hmul : σ_eff * m₀ = 1 := by dsimp [σ_eff, m₀]; field_simp [hz_pos.ne', hCσ_pos.ne']
      rw [he_coe, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1 <;> [linarith; exact Subtype.ext (mul_one (σ_eff ^ 2))]
    have hemix : (gaussianMixtureReal q m₀ 1).map e_scale = gaussianMixtureReal q 1 v_eff := by
      rw [gaussianMixtureReal_def, map_smul_add_smul _ _ _ _ e_scale.measurable, he0, hem,
        ← gaussianMixtureReal_def]
    obtain ⟨hanti₁, hanti₂⟩ :=
      momentsLogMgf_gaussianMixtureReal_anti_sigma (m := 1) hq hσ.le hσ_le lam
    refine ⟨?_, ?_⟩
    · rw [← hΨ0, ← hΨmix]; refine (hdil _ _).trans ?_
      rw [← momentsLogMgf_map_measurableEquiv lam e_scale, he0, hemix]; exact hanti₁
    · rw [← hΨmix, ← hΨ0]; refine (hdil _ _).trans ?_
      rw [← momentsLogMgf_map_measurableEquiv lam e_scale, hemix, he0]; exact hanti₂

/-! ### Closed-form Gaussian moments accountant and finite sharpness witness -/

/-- Closed-form moments accountant for equal-variance univariate Gaussians ($\lambda > 0$, $v \ne
0$). -/
theorem momentsLogMgf_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) :
    momentsLogMgf lam (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal (lam * (lam + 1) * (m₁ - m₂) ^ 2 / (2 * (v : ℝ))) := by
  rw [momentsLogMgf_def, renyiDiv_gaussianReal_same_var m₁ m₂ hv (by linarith),
    ← ENNReal.ofReal_mul hlam.le]
  congr 1; ring

/-- Unit-shift, unit-variance Gaussian moments accountant identity ($\lambda > 0$). -/
theorem momentsLogMgf_gaussianReal_zero_one {lam : ℝ} (hlam : 0 < lam) :
    momentsLogMgf lam (gaussianReal 0 1) (gaussianReal 1 1) =
      ENNReal.ofReal (lam * (lam + 1) / 2) := by
  rw [momentsLogMgf_gaussianReal_same_var 0 1 one_ne_zero hlam]; congr 1; norm_num

/-- Discrete sharpness and non-vacuity witness on `Bool`: distinct probability measures with
$0 < \alpha(1; P \Vert Q) < \infty$, whereas singular Diracs yield $\alpha(1; \delta_{\mathrm{true}}
\Vert \delta_{\mathrm{false}}) = \infty$. -/
theorem exists_bool_momentsLogMgf_pos_lt_top :
    (∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
      0 < momentsLogMgf 1 P Q ∧ momentsLogMgf 1 P Q < ∞) ∧
    momentsLogMgf 1 (Measure.dirac true) (Measure.dirac false) = ∞ := by
  obtain ⟨⟨P, Q, hP, hQ, hpos, hlt, _, _⟩, _⟩ := exists_bool_renyiDiv_pos_lt_top
  have h12 : ENNReal.ofReal ((1 : ℝ) + 1) = 2 := by norm_num
  refine ⟨⟨P, Q, hP, hQ, fun heq ↦ by subst heq; simp at hpos,
    by simpa [momentsLogMgf_def, h12] using hpos, by simpa [momentsLogMgf_def, h12] using hlt⟩, ?_⟩
  rw [momentsLogMgf_def, ENNReal.ofReal_one, one_mul, h12]
  have hnot_ac : ¬ (Measure.dirac true : Measure Bool) ≪ Measure.dirac false := fun hac ↦
    one_ne_zero ((by simp : (Measure.dirac true : Measure Bool) {true} = 1).symm.trans
      (hac (by simp : (Measure.dirac false : Measure Bool) {true} = 0)))
  rw [renyiDiv_of_ne two_ne_zero (by norm_num) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    hellingerIntegral_of_one_lt_of_not_ac one_lt_two hnot_ac, ENNReal.log_top,
    show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, EReal.coe_one, one_mul, EReal.toENNReal_top]

end InformationTheory
