module

public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Tao's Logarithmic Entropy-Decrement Reduction for Two-Point Correlations

Information-theoretic entropy-decrement engine and logarithmic prime-dilation reduction for
two-point logarithmic correlations of completely multiplicative $1$-bounded arithmetic functions:

* Mutual information subadditivity via multi-information
  (`Pretentious.sum_toReal_mutualInfoRV_le_add_multiInfo`).
* Pinsker correlation decoupling for bounded complex test functions
  (`Pretentious.norm_integral_sub_prod_le_sqrt_mutualInfoRV`).
* Normalized entropy rate, one-step entropy decrement, and multi-scale pigeonhole
  (`Pretentious.entropyRate`, `Pretentious.entropyRate_mul_le_sub_mutualInfo`,
  `Pretentious.exists_scale_mutualInfoRV_le`).
* Logarithmic probability measure and sharp harmonic shift invariance
  (`Pretentious.logHarmonicSum`, `Pretentious.logProbMeasure`,
  `Pretentious.isProbabilityMeasure_logProbMeasure`, `Pretentious.integral_logProbMeasure`,
  `Pretentious.norm_integral_shift_sub_logProbMeasure_le_harmonic`,
  `Pretentious.norm_integral_shift_sub_logProbMeasure_le`).
* Two-function logarithmic correlations, exact prime-dilation identity, and Tao's bilinear
  correlation reduction (`Pretentious.logCorrelationSumTwo`,
  `Pretentious.norm_mul_logCorrelationSumTwo_sub_divisible_le`,
  `Pretentious.norm_logCorrelationSumTwo_sub_avg_prime_dilation_le`,
  `Pretentious.norm_logCorrelationSumTwo_le_avg_short_prime_sum`,
  `Pretentious.norm_logCorrelationSum_le_avg_bilinear`).

All declarations are proved unconditionally from standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section
open Filter Topology MeasureTheory InformationTheory
open scoped BigOperators ENNReal NNReal
namespace Pretentious

/-! ### Part A: Information-theoretic subadditivity, Pinsker decoupling, and entropy decrement -/

section InformationSubadditivity
private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma multiInfo_ne_top_and_toReal_fin :
    ∀ (r : ℕ) {β : Fin r → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
      [∀ i, MeasurableSingletonClass (β i)]
      (μ : Measure (∀ i : Fin r, β i)) [IsProbabilityMeasure μ],
      multiInfo μ ≠ ∞ ∧
        (multiInfo μ).toReal =
          (∑ i : Fin r, shannonEntropyReal (μ.map (Function.eval i))) - shannonEntropyReal μ
  | 0, β, _, _, _, μ, _ => by
    have huniq : Unique (∀ i : Fin 0, β i) := inferInstance
    have heq_prob : ∀ ν : Measure (∀ i : Fin 0, β i), IsProbabilityMeasure ν → μ = ν :=
      fun ν _ ↦ by
        ext s _; rcases s.eq_empty_or_nonempty with rfl | hne
        · simp
        · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    have hdir : μ = Measure.dirac default := heq_prob _ inferInstance
    have hmi : multiInfo μ = 0 := multiInfo_eq_zero_iff.mpr (heq_prob _ inferInstance)
    refine ⟨by simp [hmi], ?_⟩
    rw [hmi, ENNReal.toReal_zero, Finset.univ_eq_empty, Finset.sum_empty, hdir,
      shannonEntropyReal_dirac, sub_self]
  | r + 1, β, _, _, _, μ, _ => by
    let e := MeasurableEquiv.piFinSuccAbove β 0
    let ρ := μ.map e
    have hfst : ρ.fst = μ.map (Function.eval 0) := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]; rfl
    have hsnd_eval : ∀ j : Fin r,
        ρ.snd.map (Function.eval j) = μ.map (Function.eval (Fin.succAbove 0 j)) := fun j ↦ by
      rw [Measure.snd, Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_map ((measurable_pi_apply j).comp measurable_snd) e.measurable]; rfl
    have hpi_μ : (Measure.pi fun i ↦ μ.map (Function.eval i)).map e =
        ρ.fst.prod (Measure.pi fun j : Fin r ↦ ρ.snd.map (Function.eval j)) := by
      rw [(measurePreserving_piFinSuccAbove (fun i ↦ μ.map (Function.eval i)) 0).map_eq, hfst]
      congr 2; funext j; exact (hsnd_eval j).symm
    have hmi_eq : multiInfo μ = mutualInfo ρ + multiInfo ρ.snd := by
      rw [multiInfo_def, ← klDiv_map_measurableEquiv μ _ e, hpi_μ,
        klDiv_fst_prod_eq_mutualInfo_add, ← multiInfo_def]
    have hfin_ρ : mutualInfo ρ ≠ ∞ := mutualInfo_ne_top_of_fintype ρ
    obtain ⟨hfin_snd, htoReal_snd⟩ := multiInfo_ne_top_and_toReal_fin r ρ.snd
    refine ⟨by rw [hmi_eq]; exact ENNReal.add_ne_top.mpr ⟨hfin_ρ, hfin_snd⟩, ?_⟩
    rw [hmi_eq, ENNReal.toReal_add hfin_ρ hfin_snd, toReal_mutualInfo_eq ρ, htoReal_snd, hfst,
      show shannonEntropyReal ρ = shannonEntropyReal μ from shannonEntropyReal_map_equiv e μ,
      Fin.sum_univ_succAbove _ 0]
    simp_rw [hsnd_eval]; ring

private lemma condEntropyRVReal_pi_fin_le_sum {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → α} (hZ : AEMeasurable Z P) :
    ∀ {r : ℕ} {β : Fin r → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
      [∀ i, MeasurableSingletonClass (β i)] {W : ∀ i : Fin r, Ω → β i}
      (_ : ∀ i, AEMeasurable (W i) P),
      condEntropyRVReal (fun ω i ↦ W i ω) Z P ≤ ∑ i : Fin r, condEntropyRVReal (W i) Z P
  | 0, β, _, _, _, W, _ => by
    have huniq : Unique (∀ i : Fin 0, β i) := inferInstance
    have hconst : (fun ω (i : Fin 0) ↦ W i ω) = fun _ ↦ (default : ∀ i : Fin 0, β i) :=
      funext fun _ ↦ Unique.eq_default _
    rw [hconst, condEntropyRVReal_const_left _ hZ, Finset.univ_eq_empty, Finset.sum_empty]
  | r + 1, β, _, _, _, W, hW => by
    let e : (∀ k : Fin (r + 1), β k) ≃ᵐ β (Fin.last r) × (∀ j : Fin r, β j.castSucc) :=
      ⟨(Fin.snocEquiv β).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hWvec : AEMeasurable (fun ω (k : Fin (r + 1)) ↦ W k ω) P := AEMeasurable.of_eval hW
    have hWprev : AEMeasurable (fun ω (j : Fin r) ↦ W j.castSucc ω) P :=
      AEMeasurable.of_eval fun j ↦ hW j.castSucc
    have heq : (fun ω ↦ (W (Fin.last r) ω, fun j : Fin r ↦ W j.castSucc ω)) =
        e ∘ fun ω (k : Fin (r + 1)) ↦ W k ω := by
      funext ω; ext1 <;> [rfl; (funext j; rfl)]
    have h1 : condEntropyRVReal (fun ω (k : Fin (r + 1)) ↦ W k ω) Z P =
        condEntropyRVReal (fun ω (j : Fin r) ↦ W j.castSucc ω) Z P +
          condEntropyRVReal (W (Fin.last r))
            (fun ω ↦ ((fun j : Fin r ↦ W j.castSucc ω), Z ω)) P := by
      rw [← condEntropyRVReal_comp_equiv_left e hWvec hZ, ← heq,
        condEntropyRVReal_prod_left (hW (Fin.last r)) hWprev hZ]
    have h2 : condEntropyRVReal (W (Fin.last r))
        (fun ω ↦ ((fun j : Fin r ↦ W j.castSucc ω), Z ω)) P ≤
        condEntropyRVReal (W (Fin.last r)) Z P :=
      condEntropyRVReal_le_comp_right (hW (Fin.last r)) (hWprev.prodMk hZ)
        (h := Prod.snd) measurable_snd
    have ih := condEntropyRVReal_pi_fin_le_sum hZ (W := fun j : Fin r ↦ W j.castSucc)
      (fun j ↦ hW j.castSucc)
    rw [h1, Fin.sum_univ_castSucc]; linarith

/-- **Mutual information subadditivity via multi-information**: for a finite family of
finite-valued measurable random variables $(W_i)_{i \in \mathrm{Fin}\,r}$ and $Z$,
$\sum_{i=1}^r I_P(Z; W_i) \le I_P(Z; (W_i)_i) + I_{\mathrm{tot}}((W_i)_i)$. -/
theorem sum_toReal_mutualInfoRV_le_add_multiInfo
    {Ω α : Type*} {r : ℕ} {β : Fin r → Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → α} {W : ∀ i : Fin r, Ω → β i}
    (hZ : Measurable Z) (hW : ∀ i, Measurable (W i)) :
    ∑ i : Fin r, (mutualInfoRV Z (W i) P).toReal ≤
      (mutualInfoRV Z (fun ω i ↦ W i ω) P).toReal +
        (multiInfo (P.map fun ω i ↦ W i ω)).toReal := by
  have : Fintype α := Fintype.ofFinite α
  have : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have hZa : AEMeasurable Z P := hZ.aemeasurable
  have hWa : ∀ i, AEMeasurable (W i) P := fun i ↦ (hW i).aemeasurable
  have hWvec_m : Measurable (fun ω i ↦ W i ω) := Measurable.of_eval hW
  have hmarg : ∀ i : Fin r, (P.map fun ω j ↦ W j ω).map (Function.eval i) = P.map (W i) :=
    fun i ↦ by rw [Measure.map_map (measurable_pi_apply i) hWvec_m]; rfl
  have hmi_tot : (multiInfo (P.map fun ω i ↦ W i ω)).toReal =
      (∑ i : Fin r, shannonEntropyRVReal (W i) P) -
        shannonEntropyRVReal (fun ω i ↦ W i ω) P := by
    have h := (multiInfo_ne_top_and_toReal_fin r (P.map fun ω i ↦ W i ω)).2
    simp_rw [hmarg, ← shannonEntropyRVReal_def] at h; exact h
  have hterm : ∀ i : Fin r, (mutualInfoRV Z (W i) P).toReal =
      shannonEntropyRVReal (W i) P - condEntropyRVReal (W i) Z P := fun i ↦ by
    rw [mutualInfoRV_comm hZa (hWa i), toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hWa i) hZa]
  have hjoint : (mutualInfoRV Z (fun ω i ↦ W i ω) P).toReal =
      shannonEntropyRVReal (fun ω i ↦ W i ω) P -
        condEntropyRVReal (fun ω i ↦ W i ω) Z P := by
    rw [mutualInfoRV_comm hZa hWvec_m.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hWvec_m.aemeasurable hZa]
  simp_rw [hterm, Finset.sum_sub_distrib]
  linarith [hmi_tot, hjoint, condEntropyRVReal_pi_fin_le_sum hZa hWa]

end InformationSubadditivity

section PinskerDecoupling

private lemma measureReal_finset_eq_sum {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsFiniteMeasure μ] (s : Finset γ) :
    μ.real (s : Set γ) = ∑ x ∈ s, μ.real {x} := by
  have hbi : (s : Set γ) = ⋃ x ∈ s, ({x} : Set γ) := by ext x; simp
  rw [hbi, measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x)]

private lemma sum_measureReal_singleton_univ {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsProbabilityMeasure μ] :
    ∑ x : γ, μ.real {x} = 1 := by
  rw [← measureReal_finset_eq_sum μ Finset.univ, Finset.coe_univ, probReal_univ]

private lemma sum_abs_measureReal_sub_le_sqrt_two_klDiv {γ : Type*} [Fintype γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρ σ : Measure γ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (hfin : klDiv ρ σ ≠ ∞) :
    ∑ x : γ, |ρ.real {x} - σ.real {x}| ≤ Real.sqrt (2 * (klDiv ρ σ).toReal) := by
  classical
  let s : Finset γ := Finset.univ.filter fun x ↦ σ.real {x} ≤ ρ.real {x}
  let s' : Finset γ := Finset.univ.filter fun x ↦ ¬ σ.real {x} ≤ ρ.real {x}
  have hsplit : ∑ x : γ, |ρ.real {x} - σ.real {x}| =
      2 * (ρ.real (s : Set γ) - σ.real (s : Set γ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : γ ↦ σ.real {x} ≤ ρ.real {x})]
    have hpos : ∑ x ∈ s, |ρ.real {x} - σ.real {x}| = ρ.real (s : Set γ) - σ.real (s : Set γ) := by
      rw [measureReal_finset_eq_sum ρ s, measureReal_finset_eq_sum σ s, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x hx ↦
        abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    have hneg : ∑ x ∈ s', |ρ.real {x} - σ.real {x}| = ρ.real (s : Set γ) - σ.real (s : Set γ) := by
      have hsub : ∑ x ∈ s', |ρ.real {x} - σ.real {x}| = ∑ x ∈ s', (σ.real {x} - ρ.real {x}) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hx).2)), neg_sub]
      have hρc : ∑ x ∈ s', ρ.real {x} = 1 - ρ.real (s : Set γ) := by
        have h := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : γ ↦ σ.real {x} ≤ ρ.real {x}) (f := fun x ↦ ρ.real {x})
        rw [sum_measureReal_singleton_univ ρ, ← measureReal_finset_eq_sum ρ s] at h; linarith
      have hσc : ∑ x ∈ s', σ.real {x} = 1 - σ.real (s : Set γ) := by
        have h := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : γ ↦ σ.real {x} ≤ ρ.real {x}) (f := fun x ↦ σ.real {x})
        rw [sum_measureReal_singleton_univ σ, ← measureReal_finset_eq_sum σ s] at h; linarith
      rw [hsub, Finset.sum_sub_distrib]; linarith
    change (∑ x ∈ s, |ρ.real {x} - σ.real {x}|) + (∑ x ∈ s', |ρ.real {x} - σ.real {x}|) = _
    linarith
  have hp := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := ρ) (ν := σ) (Finset.measurableSet s)
  have hp_real : 2 * (ρ.real (s : Set γ) - σ.real (s : Set γ)) ^ 2 ≤ (klDiv ρ σ).toReal := by
    have hmono := ENNReal.toReal_mono hfin hp
    rwa [ENNReal.toReal_ofReal (by positivity)] at hmono
  rw [hsplit]; exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Pinsker correlation decoupling bound**: for finite-valued measurable random variables
$U : \Omega \to \alpha$, $V : \Omega \to \beta$ on a probability space $(\Omega, P)$ and any
complex test function $\Phi : \alpha \times \beta \to \mathbb{C}$ bounded by $M \ge 0$,
$\left\|\int \Phi(U, V)\,dP - \int \Phi\,d((P_\# U) \otimes (P_\# V))\right\|
\le M \sqrt{2\,I_P(U; V)}$. -/
theorem norm_integral_sub_prod_le_sqrt_mutualInfoRV
    {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V)
    (Φ : α × β → ℂ) {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ a b, ‖Φ (a, b)‖ ≤ M) :
    ‖(∫ ω, Φ (U ω, V ω) ∂P) - (∫ p, Φ p ∂((P.map U).prod (P.map V)))‖ ≤
      M * Real.sqrt (2 * (mutualInfoRV U V P).toReal) := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  let ρ : Measure (α × β) := P.map fun ω ↦ (U ω, V ω)
  let σ : Measure (α × β) := (P.map U).prod (P.map V)
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV).aemeasurable).mpr inferInstance
  have hU_prob : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hV_prob : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hkl_eq : klDiv ρ σ = mutualInfoRV U V P := by
    rw [mutualInfoRV_def, mutualInfo_def]
    simp [σ, ρ, Measure.fst_map_prodMk hU hV, Measure.snd_map_prodMk hU hV]
  have hfin : klDiv ρ σ ≠ ∞ := hkl_eq ▸ mutualInfoRV_ne_top_of_fintype U V P
  have hint_joint : ∫ ω, Φ (U ω, V ω) ∂P = ∫ p, Φ p ∂ρ :=
    (integral_map (hU.prodMk hV).aemeasurable
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable).symm
  rw [hint_joint, integral_fintype (μ := ρ) Integrable.of_finite,
    integral_fintype (μ := σ) Integrable.of_finite, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  calc
    ‖∑ p : α × β, (ρ.real {p} - σ.real {p}) • Φ p‖
        ≤ ∑ p : α × β, ‖(ρ.real {p} - σ.real {p}) • Φ p‖ := norm_sum_le _ _
    _ = ∑ p : α × β, |ρ.real {p} - σ.real {p}| * ‖Φ p‖ :=
          Finset.sum_congr rfl fun p _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ p : α × β, |ρ.real {p} - σ.real {p}| * M :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hΦ p.1 p.2) (abs_nonneg _)
    _ = M * ∑ p : α × β, |ρ.real {p} - σ.real {p}| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ M * Real.sqrt (2 * (klDiv ρ σ).toReal) :=
          mul_le_mul_of_nonneg_left (sum_abs_measureReal_sub_le_sqrt_two_klDiv ρ σ hfin) hM
    _ = M * Real.sqrt (2 * (mutualInfoRV U V P).toReal) := by rw [hkl_eq]

end PinskerDecoupling

section EntropyRateDecrement

/-- The normalized Shannon entropy rate $H_P(X_0, \dots, X_{H-1}) / H$ of a discrete-valued
process $X : \mathbb{N} \to \Omega \to A$ at block length $H$. -/
noncomputable def entropyRate {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] (P : Measure Ω) (X : ℕ → Ω → A) (H : ℕ) : ℝ :=
  shannonEntropyRVReal (fun ω (j : Fin H) ↦ X j.1 ω) P / (H : ℝ)

/-- Definitional unfolding of `Pretentious.entropyRate`. -/
theorem entropyRate_def {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] (P : Measure Ω) (X : ℕ → Ω → A) (H : ℕ) :
    entropyRate P X H = shannonEntropyRVReal (fun ω (j : Fin H) ↦ X j.1 ω) P / (H : ℝ) := (rfl)

/-- `Pretentious.entropyRate` is always nonnegative on a probability space. -/
theorem entropyRate_nonneg {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → A)
    (hX : ∀ n, Measurable (X n)) (H : ℕ) : 0 ≤ entropyRate P X H := by
  rw [entropyRate_def, shannonEntropyRVReal_def]
  have hprob : IsProbabilityMeasure (P.map fun ω (j : Fin H) ↦ X j.1 ω) :=
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun j : Fin H ↦ hX j.1).aemeasurable).mpr inferInstance
  exact div_nonneg (shannonEntropyReal_nonneg _) (Nat.cast_nonneg H)

/-- On a probability space, the normalized entropy rate at scale $H \ge 1$ is bounded above by
$\log |A|$. -/
theorem entropyRate_le_log_card {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → A) (hX : ∀ n, Measurable (X n)) {H : ℕ} (hH : 1 ≤ H) :
    entropyRate P X H ≤ Real.log (Fintype.card A) := by
  rw [entropyRate_def, shannonEntropyRVReal_def]
  have hprob : IsProbabilityMeasure (P.map fun ω (j : Fin H) ↦ X j.1 ω) :=
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun j : Fin H ↦ hX j.1).aemeasurable).mpr inferInstance
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
  rw [div_le_iff₀ hHpos]
  calc
    shannonEntropyReal (P.map fun ω (j : Fin H) ↦ X j.1 ω)
        ≤ Real.log (Fintype.card (Fin H → A)) := shannonEntropyReal_le_log_card _
    _ = Real.log ((Fintype.card A : ℝ) ^ H) := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    _ = Real.log (Fintype.card A) * (H : ℝ) := by rw [Real.log_pow, mul_comm]

/-- **One-step entropy decrement**: if conditioning on a finite-valued variable $W$ is
approximately shift-invariant across the $m$ consecutive blocks of length $H$, then passing from
scale $H$ to scale $m H$ decreases the entropy rate by $I_P(X_{[0, H)}; W) / H$ up to
$H_P(W) / (m H) + \eta / H$. -/
theorem entropyRate_mul_le_sub_mutualInfo
    {Ω A Γ : Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → A) (hX : ∀ n, Measurable (X n))
    (W : Ω → Γ) (hW : Measurable W)
    {H m : ℕ} (hH : 1 ≤ H) (hm : 1 ≤ m) {η : ℝ}
    (hshift : ∀ j : Fin m,
      condEntropyRVReal (fun ω (i : Fin H) ↦ X (j.1 * H + i.1) ω) W P ≤
        condEntropyRVReal (fun ω (i : Fin H) ↦ X i.1 ω) W P + η) :
    entropyRate P X (m * H) ≤
      entropyRate P X H -
        (mutualInfoRV (fun ω (i : Fin H) ↦ X i.1 ω) W P).toReal / (H : ℝ) +
        shannonEntropyRVReal W P / ((m * H : ℕ) : ℝ) + η / (H : ℝ) := by
  let B : Fin m → Ω → (Fin H → A) := fun j ω i ↦ X (j.1 * H + i.1) ω
  let Ball : Ω → (Fin (m * H) → A) := fun ω k ↦ X k.1 ω
  have hB_meas : ∀ j : Fin m, Measurable (B j) :=
    fun j ↦ Measurable.of_eval fun i ↦ hX (j.1 * H + i.1)
  have hBall_meas : Measurable Ball := Measurable.of_eval fun k ↦ hX k.1
  have hBvec_meas : Measurable (fun ω j ↦ B j ω) := Measurable.of_eval hB_meas
  let e : (Fin (m * H) → A) ≃ᵐ (Fin m → Fin H → A) :=
    ⟨{ toFun := fun f j i ↦ f (finProdFinEquiv (j, i))
       invFun := fun g k ↦ g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
       left_inv := fun f ↦ by funext k; exact congrArg f (finProdFinEquiv.apply_symm_apply k)
       right_inv := fun g ↦ by funext j i; simp },
      Measurable.of_discrete, Measurable.of_discrete⟩
  have he_comp : (fun ω j ↦ B j ω) = e ∘ Ball := by
    funext ω j i
    change X (j.1 * H + i.1) ω = X (finProdFinEquiv (j, i)).1 ω
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; congr 1; ring
  have hH_eq : shannonEntropyRVReal Ball P = shannonEntropyRVReal (fun ω j ↦ B j ω) P := by
    rw [he_comp, shannonEntropyRVReal_comp_equiv e hBall_meas.aemeasurable]
  have hle_joint : shannonEntropyRVReal (fun ω j ↦ B j ω) P ≤
      shannonEntropyRVReal W P + condEntropyRVReal (fun ω j ↦ B j ω) W P := by
    rw [← shannonEntropyRVReal_prod_eq_right hBvec_meas.aemeasurable hW.aemeasurable]
    exact shannonEntropyRVReal_comp_le (U := fun ω ↦ ((fun j ↦ B j ω), W ω))
      (f := Prod.fst) (hBvec_meas.prodMk hW).aemeasurable measurable_fst
  have hsum_le : ∑ j : Fin m, condEntropyRVReal (B j) W P ≤
      (m : ℝ) * (condEntropyRVReal (fun ω (i : Fin H) ↦ X i.1 ω) W P + η) := by
    calc
      ∑ j : Fin m, condEntropyRVReal (B j) W P
          ≤ ∑ _j : Fin m, (condEntropyRVReal (fun ω (i : Fin H) ↦ X i.1 ω) W P + η) :=
            Finset.sum_le_sum fun j _ ↦ hshift j
      _ = (m : ℝ) * (condEntropyRVReal (fun ω (i : Fin H) ↦ X i.1 ω) W P + η) := by
            simp [nsmul_eq_mul]; ring
  have hB0_meas : Measurable (fun ω (i : Fin H) ↦ X i.1 ω) :=
    Measurable.of_eval fun i ↦ hX i.1
  have hmain : shannonEntropyRVReal Ball P ≤
      shannonEntropyRVReal W P +
        (m : ℝ) * (shannonEntropyRVReal (fun ω (i : Fin H) ↦ X i.1 ω) P -
          (mutualInfoRV (fun ω (i : Fin H) ↦ X i.1 ω) W P).toReal + η) := by
    have hsub := condEntropyRVReal_pi_fin_le_sum (P := P) hW.aemeasurable
      (W := B) (fun j ↦ (hB_meas j).aemeasurable)
    have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
      hB0_meas.aemeasurable hW.aemeasurable
    rw [show condEntropyRVReal (fun ω (i : Fin H) ↦ X i.1 ω) W P =
        shannonEntropyRVReal (fun ω (i : Fin H) ↦ X i.1 ω) P -
          (mutualInfoRV (fun ω (i : Fin H) ↦ X i.1 ω) W P).toReal by linarith] at hsum_le
    linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmHpos : (0 : ℝ) < ((m * H : ℕ) : ℝ) := by push_cast; positivity
  rw [entropyRate_def, entropyRate_def]
  refine (div_le_div_of_nonneg_right hmain hmHpos.le).trans_eq ?_
  push_cast; field_simp [hHpos.ne', hmpos.ne']; ring

/-- **Multi-scale telescoping entropy decrement pigeonhole**: along a tower of scales
$H_{k+1} = m_k H_k$ ($0 \le k < M$), if $\sum_{k < M} \gamma_k > \log |A|$, then there
exists a scale $k < M$ at which the normalized mutual information with $W_k$ is at most
$\gamma_k + H_P(W_k) / H_{k+1} + \eta_k / H_k$. -/
theorem exists_scale_mutualInfoRV_le
    {Ω A : Type*} {Γ : ℕ → Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [∀ k, Fintype (Γ k)] [∀ k, MeasurableSpace (Γ k)] [∀ k, MeasurableSingletonClass (Γ k)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → A) (hX : ∀ n, Measurable (X n))
    (H m : ℕ → ℕ) (M : ℕ)
    (hH0 : 1 ≤ H 0) (hm : ∀ k < M, 1 ≤ m k) (hHstep : ∀ k < M, H (k + 1) = m k * H k)
    (W : ∀ k, Ω → Γ k) (hW : ∀ k < M, Measurable (W k))
    (η γ : ℕ → ℝ)
    (hshift : ∀ k < M, ∀ j : Fin (m k),
      condEntropyRVReal (fun ω (i : Fin (H k)) ↦ X (j.1 * H k + i.1) ω) (W k) P ≤
        condEntropyRVReal (fun ω (i : Fin (H k)) ↦ X i.1 ω) (W k) P + η k)
    (hγ : Real.log (Fintype.card A) < ∑ k ∈ Finset.range M, γ k) :
    ∃ k < M,
      (mutualInfoRV (fun ω (i : Fin (H k)) ↦ X i.1 ω) (W k) P).toReal / (H k : ℝ) ≤
        γ k + shannonEntropyRVReal (W k) P / ((H (k + 1) : ℕ) : ℝ) + η k / (H k : ℝ) := by
  have hHk : ∀ k ≤ M, 1 ≤ H k := by
    intro k hk
    induction k with
    | zero => exact hH0
    | succ k ih =>
      have hkM : k < M := Nat.lt_of_succ_le hk
      rw [hHstep k hkM]; exact Nat.mul_le_mul (hm k hkM) (ih (Nat.le_of_lt hkM))
  by_contra hcontra
  push Not at hcontra
  rcases eq_or_ne M 0 with rfl | hMne
  · simp only [Finset.range_zero, Finset.sum_empty] at hγ
    have hΩne : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 : P Set.univ = 1 := measure_univ
      rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
      exact zero_ne_one h1
    have hAne : Nonempty A := ⟨X 0 (Classical.arbitrary Ω)⟩
    have hcard : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    linarith [Real.log_nonneg hcard]
  · have hstep_lt : ∀ k ∈ Finset.range M,
        γ k < entropyRate P X (H k) - entropyRate P X (H (k + 1)) := fun k hk ↦ by
      have hkM : k < M := Finset.mem_range.mp hk
      have hdec := entropyRate_mul_le_sub_mutualInfo X hX (W k) (hW k hkM)
        (hHk k hkM.le) (hm k hkM) (hshift k hkM)
      rw [← hHstep k hkM] at hdec; linarith [hcontra k hkM]
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hMne) hstep_lt
    have htele := Finset.sum_range_sub' (fun k ↦ entropyRate P X (H k)) M
    linarith [entropyRate_le_log_card (P := P) X hX hH0,
      entropyRate_nonneg (P := P) X hX (H M)]

end EntropyRateDecrement

/-! ### Part B: Logarithmic probability measure and two-point dilation reduction -/

section LogProbMeasure

/-- The logarithmic harmonic normalizing weight $\sum_{1 \le n \le x} \frac{1}{n}$. -/
noncomputable def logHarmonicSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ)

/-- Definitional unfolding of `Pretentious.logHarmonicSum`. -/
theorem logHarmonicSum_def (x : ℝ) :
    logHarmonicSum x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) := (rfl)

/-- `Pretentious.logHarmonicSum x` equals the `⌊x⌋₊`-th harmonic number cast to `ℝ`. -/
theorem logHarmonicSum_eq_harmonic (x : ℝ) : logHarmonicSum x = (harmonic ⌊x⌋₊ : ℝ) := by
  rw [logHarmonicSum_def, harmonic_eq_sum_Icc]; push_cast
  exact Finset.sum_congr rfl fun n _ ↦ one_div (n : ℝ)

/-- `Pretentious.logHarmonicSum x` vanishes for `x < 1`. -/
@[simp] theorem logHarmonicSum_of_lt_one {x : ℝ} (hx : x < 1) : logHarmonicSum x = 0 := by
  simp [logHarmonicSum_def, Nat.floor_eq_zero.mpr hx]

/-- `Pretentious.logHarmonicSum x` is always nonnegative. -/
theorem logHarmonicSum_nonneg (x : ℝ) : 0 ≤ logHarmonicSum x :=
  Finset.sum_nonneg fun n _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg n)

/-- For `1 ≤ x`, `Pretentious.logHarmonicSum x` is at least `1`. -/
theorem one_le_logHarmonicSum {x : ℝ} (hx : 1 ≤ x) : 1 ≤ logHarmonicSum x := by
  rw [logHarmonicSum_def]
  have h1 : 1 ∈ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff (by linarith)).mpr (by simpa using hx)⟩
  simpa using Finset.single_le_sum (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))
    (fun n _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg n)) h1

/-- For `1 ≤ x`, `Pretentious.logHarmonicSum x` is strictly positive. -/
theorem logHarmonicSum_pos {x : ℝ} (hx : 1 ≤ x) : 0 < logHarmonicSum x :=
  lt_of_lt_of_le zero_lt_one (one_le_logHarmonicSum hx)

/-- Harmonic lower bound: $\log x \le \sum_{1 \le n \le x} 1/n$ for $x \ge 0$. -/
theorem log_le_logHarmonicSum {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ logHarmonicSum x := by
  rw [logHarmonicSum_eq_harmonic]; exact log_le_harmonic_floor x hx

/-- Harmonic upper bound: $\sum_{1 \le n \le x} 1/n \le 1 + \log x$ for $x \ge 1$. -/
theorem logHarmonicSum_le_one_add_log {x : ℝ} (hx : 1 ≤ x) :
    logHarmonicSum x ≤ 1 + Real.log x := by
  rw [logHarmonicSum_eq_harmonic]; exact harmonic_floor_le_one_add_log x hx

/-- The logarithmic probability measure on $\mathbb{N}$ supported on
$\{1, \dots, \lfloor x \rfloor\}$ with mass $1 / (\mathrm{logHarmonicSum}(x) \cdot n)$ at $n$. -/
noncomputable def logProbMeasure (x : ℝ) : Measure ℕ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    ENNReal.ofReal (1 / (logHarmonicSum x * (n : ℝ))) • Measure.dirac n

/-- Definitional unfolding of `Pretentious.logProbMeasure`. -/
theorem logProbMeasure_def (x : ℝ) :
    logProbMeasure x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ENNReal.ofReal (1 / (logHarmonicSum x * (n : ℝ))) • Measure.dirac n := (rfl)

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_dirac {E : Type*} [NormedAddCommGroup E]
    (s : Finset ℕ) (w : ℕ → ℝ≥0∞) (hw : ∀ n ∈ s, w n ≠ ∞) (g : ℕ → E) :
    Integrable g (∑ n ∈ s, w n • Measure.dirac n) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Integrable.smul_measure (integrable_dirac (a := a) (by simp))
      (hw a (Finset.mem_insert_self a s))).add_measure
      (ih fun n hn ↦ hw n (Finset.mem_insert_of_mem hn))

private lemma integral_finset_sum_measure_dirac {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ℕ) (w : ℕ → ℝ≥0∞) (hw : ∀ n ∈ s, w n ≠ ∞) (g : ℕ → E) :
    ∫ n, g n ∂(∑ n ∈ s, w n • Measure.dirac n) = ∑ n ∈ s, (w n).toReal • g n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hws : ∀ n ∈ s, w n ≠ ∞ := fun n hn ↦ hw n (Finset.mem_insert_of_mem hn)
    have hint_a : Integrable g (w a • Measure.dirac a) :=
      Integrable.smul_measure (integrable_dirac (a := a) (by simp))
        (hw a (Finset.mem_insert_self a s))
    rw [Finset.sum_insert ha, integral_add_measure hint_a (integrable_finset_sum_dirac s w hws g),
      integral_smul_measure, integral_dirac, ih hws, Finset.sum_insert ha]

/-- For `1 ≤ x`, `Pretentious.logProbMeasure x` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_logProbMeasure {x : ℝ} (hx : 1 ≤ x) :
    IsProbabilityMeasure (logProbMeasure x) := by
  refine ⟨?_⟩
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  rw [logProbMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (logHarmonicSum x * (n : ℝ)) = 1 := by
    simp_rw [show ∀ n : ℕ, 1 / (logHarmonicSum x * (n : ℝ)) =
      (logHarmonicSum x)⁻¹ * ((1 : ℝ) / (n : ℝ)) from fun n ↦ by ring,
      ← Finset.mul_sum, ← logHarmonicSum_def]
    exact inv_mul_cancel₀ hL.ne'
  rw [hsum, ENNReal.ofReal_one]

/-- Integration against `Pretentious.logProbMeasure x` is the harmonic-normalized finite sum over
$1 \le n \le \lfloor x \rfloor$. -/
theorem integral_logProbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x : ℝ) (g : ℕ → E) :
    ∫ n, g n ∂(logProbMeasure x) =
      (logHarmonicSum x)⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (n : ℝ)) • g n := by
  rw [logProbMeasure_def,
    integral_finset_sum_measure_dirac _ _ (fun _ _ ↦ ENNReal.ofReal_ne_top), Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hL : 0 ≤ logHarmonicSum x := logHarmonicSum_nonneg x
  rw [ENNReal.toReal_ofReal (by positivity), smul_smul]; congr 1; ring

private lemma integral_logProbMeasure_complex (x : ℝ) (g : ℕ → ℂ) :
    ∫ n, g n ∂(logProbMeasure x) =
      ((logHarmonicSum x : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n / (n : ℂ) := by
  rw [integral_logProbMeasure, Complex.real_smul, Complex.ofReal_inv, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    one_div, mul_comm ((n : ℂ)⁻¹) (g n), div_eq_mul_inv]

private lemma norm_integral_sub_logProbMeasure_le {x : ℝ} (hx : 1 ≤ x) {f g : ℕ → ℂ} {C : ℝ}
    (hfg : ∀ n, ‖f n - g n‖ ≤ C) :
    ‖(∫ n, f n ∂(logProbMeasure x)) - (∫ n, g n ∂(logProbMeasure x))‖ ≤ C := by
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  rw [integral_logProbMeasure_complex, integral_logProbMeasure_complex, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL, inv_mul_eq_div, div_le_iff₀ hL]
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n / (n : ℂ) - g n / (n : ℂ))‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(f n - g n) / (n : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by rw [sub_div])
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, C * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_div, Complex.norm_natCast, mul_one_div]
          exact div_le_div_of_nonneg_right (hfg n) (Nat.cast_nonneg n)
    _ = C * logHarmonicSum x := by rw [← Finset.mul_sum, ← logHarmonicSum_def]

private lemma sum_Icc_inv_eq_harmonic (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast
  exact Finset.sum_congr rfl fun n _ ↦ one_div (n : ℝ)

private lemma harmonic_real_mono {a b : ℕ} (hab : a ≤ b) :
    (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  rw [← sum_Icc_inv_eq_harmonic, ← sum_Icc_inv_eq_harmonic]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun _ _ _ ↦ by positivity

private lemma harmonic_real_le_nat (a : ℕ) : (harmonic a : ℝ) ≤ (a : ℝ) := by
  rw [← sum_Icc_inv_eq_harmonic]
  calc
    ∑ n ∈ Finset.Icc 1 a, (1 : ℝ) / (n : ℝ) ≤ ∑ _n ∈ Finset.Icc 1 a, (1 : ℝ) :=
      Finset.sum_le_sum fun n hn ↦
        div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hn).1) (by positivity)
    _ = (a : ℝ) := by simp

private lemma norm_sum_shift_sub_le_two_mul_harmonic {N a : ℕ} {g : ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ n, ‖g n‖ ≤ M) :
    ‖(∑ n ∈ Finset.Icc 1 N, g (n + a) / (n : ℂ)) -
      (∑ n ∈ Finset.Icc 1 N, g n / (n : ℂ))‖ ≤ 2 * M * (harmonic a : ℝ) := by
  by_cases hNa : N ≤ a
  · have hbound : ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ M) →
        ‖∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ)‖ ≤ M * (harmonic N : ℝ) := fun f hf ↦ by
      rw [← sum_Icc_inv_eq_harmonic, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_div, Complex.norm_natCast, mul_one_div]
      exact div_le_div_of_nonneg_right (hf n) (Nat.cast_nonneg n)
    have hmono := harmonic_real_mono hNa
    have h1 := hbound (fun n ↦ g (n + a)) (fun n ↦ hg (n + a))
    have h2 := hbound g hg
    have htri := norm_sub_le (∑ n ∈ Finset.Icc 1 N, g (n + a) / (n : ℂ))
      (∑ n ∈ Finset.Icc 1 N, g n / (n : ℂ))
    nlinarith
  · push Not at hNa
    have hsplit1 : Finset.Icc 1 N = Finset.Icc 1 (N - a) ∪ Finset.Icc (N - a + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 (N - a)) (Finset.Icc (N - a + 1) N) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hsplit2 : Finset.Icc 1 N = Finset.Icc 1 a ∪ Finset.Icc (a + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) N) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hreindex : ∑ n ∈ Finset.Icc 1 (N - a), g (n + a) / (n : ℂ) =
        ∑ m ∈ Finset.Icc (a + 1) N, g m / ((m - a : ℕ) : ℂ) :=
      Finset.sum_nbij (fun n ↦ n + a)
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun n₁ _ n₂ _ h ↦ by dsimp at h; omega)
        (fun m hm ↦ by
          have hm' := Finset.mem_Icc.mp hm
          exact ⟨m - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩)
        (fun n _ ↦ by rw [Nat.add_sub_cancel])
    have hdiff : (∑ n ∈ Finset.Icc 1 N, g (n + a) / (n : ℂ)) -
        (∑ n ∈ Finset.Icc 1 N, g n / (n : ℂ)) =
        (∑ m ∈ Finset.Icc (a + 1) N,
          g m * ((1 : ℂ) / ((m - a : ℕ) : ℂ) - (1 : ℂ) / (m : ℂ))) +
        (∑ n ∈ Finset.Icc (N - a + 1) N, g (n + a) / (n : ℂ)) -
        (∑ m ∈ Finset.Icc 1 a, g m / (m : ℂ)) := by
      have hS1 : ∑ n ∈ Finset.Icc 1 N, g (n + a) / (n : ℂ) =
          (∑ m ∈ Finset.Icc (a + 1) N, g m / ((m - a : ℕ) : ℂ)) +
            ∑ n ∈ Finset.Icc (N - a + 1) N, g (n + a) / (n : ℂ) := by
        rw [hsplit1, Finset.sum_union hdisj1, hreindex]
      have hS2 : ∑ n ∈ Finset.Icc 1 N, g n / (n : ℂ) =
          (∑ m ∈ Finset.Icc 1 a, g m / (m : ℂ)) +
            ∑ m ∈ Finset.Icc (a + 1) N, g m / (m : ℂ) := by
        rw [hsplit2, Finset.sum_union hdisj2]
      have hcomb : (∑ m ∈ Finset.Icc (a + 1) N, g m / ((m - a : ℕ) : ℂ)) -
          (∑ m ∈ Finset.Icc (a + 1) N, g m / (m : ℂ)) =
          ∑ m ∈ Finset.Icc (a + 1) N,
            g m * ((1 : ℂ) / ((m - a : ℕ) : ℂ) - (1 : ℂ) / (m : ℂ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hS1, hS2]; linear_combination hcomb
    have hT1 : ‖∑ m ∈ Finset.Icc (a + 1) N,
        g m * ((1 : ℂ) / ((m - a : ℕ) : ℂ) - (1 : ℂ) / (m : ℂ))‖ ≤
        M * ∑ m ∈ Finset.Icc (a + 1) N,
          ((1 : ℝ) / ((m - a : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hma_pos : (0 : ℝ) < ((m - a : ℕ) : ℝ) := by
        have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show 0 < m - a by omega)
      have hsub_nn : 0 ≤ (1 : ℝ) / ((m - a : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hma_pos (by exact_mod_cast Nat.sub_le m a))
      have hcast : (1 : ℂ) / ((m - a : ℕ) : ℂ) - (1 : ℂ) / (m : ℂ) =
          (((1 : ℝ) / ((m - a : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_mul, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
      exact mul_le_mul_of_nonneg_right (hg m) hsub_nn
    have hT2 : ‖∑ n ∈ Finset.Icc (N - a + 1) N, g (n + a) / (n : ℂ)‖ ≤
        M * ∑ n ∈ Finset.Icc (N - a + 1) N, (1 : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_div, Complex.norm_natCast, mul_one_div]
      exact div_le_div_of_nonneg_right (hg (n + a)) (Nat.cast_nonneg n)
    have hT3 : ‖∑ m ∈ Finset.Icc 1 a, g m / (m : ℂ)‖ ≤
        M * ∑ m ∈ Finset.Icc 1 a, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_div, Complex.norm_natCast, mul_one_div]
      exact div_le_div_of_nonneg_right (hg m) (Nat.cast_nonneg m)
    have hreindex_real : ∑ m ∈ Finset.Icc (a + 1) N, (1 : ℝ) / ((m - a : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (N - a), (1 : ℝ) / (k : ℝ) :=
      (Finset.sum_nbij (fun n ↦ n + a)
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun n₁ _ n₂ _ h ↦ by dsimp at h; omega)
        (fun m hm ↦ by
          have hm' := Finset.mem_Icc.mp hm
          exact ⟨m - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩)
        (fun n _ ↦ by rw [Nat.add_sub_cancel])).symm
    have hsum1 : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) =
        (∑ k ∈ Finset.Icc 1 (N - a), (1 : ℝ) / (k : ℝ)) +
          ∑ n ∈ Finset.Icc (N - a + 1) N, (1 : ℝ) / (n : ℝ) := by
      rw [hsplit1, Finset.sum_union hdisj1]
    have hsum2 : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) =
        (∑ m ∈ Finset.Icc 1 a, (1 : ℝ) / (m : ℝ)) +
          ∑ m ∈ Finset.Icc (a + 1) N, (1 : ℝ) / (m : ℝ) := by
      rw [hsplit2, Finset.sum_union hdisj2]
    have htotal :
        (∑ m ∈ Finset.Icc (a + 1) N, ((1 : ℝ) / ((m - a : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ))) +
        (∑ n ∈ Finset.Icc (N - a + 1) N, (1 : ℝ) / (n : ℝ)) +
        (∑ m ∈ Finset.Icc 1 a, (1 : ℝ) / (m : ℝ)) = 2 * (harmonic a : ℝ) := by
      rw [Finset.sum_sub_distrib, hreindex_real, ← sum_Icc_inv_eq_harmonic a]; linarith
    rw [hdiff]
    have htri := (norm_sub_le
      ((∑ m ∈ Finset.Icc (a + 1) N,
          g m * ((1 : ℂ) / ((m - a : ℕ) : ℂ) - (1 : ℂ) / (m : ℂ))) +
        ∑ n ∈ Finset.Icc (N - a + 1) N, g (n + a) / (n : ℂ))
      (∑ m ∈ Finset.Icc 1 a, g m / (m : ℂ))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith

/-- **Sharp harmonic shift-invariance bound** for `Pretentious.logProbMeasure`: for `1 ≤ x`,
shift `a : ℕ`, and `g : ℕ → ℂ` bounded by `M ≥ 0`,
$\|\int g(n+a)\,dP_x - \int g(n)\,dP_x\| \le 2 M H_a / \mathrm{logHarmonicSum}(x)$. -/
theorem norm_integral_shift_sub_logProbMeasure_le_harmonic
    {x : ℝ} (hx : 1 ≤ x) (a : ℕ) (g : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ n, ‖g n‖ ≤ M) :
    ‖(∫ n, g (n + a) ∂(logProbMeasure x)) - (∫ n, g n ∂(logProbMeasure x))‖ ≤
      2 * M * (harmonic a : ℝ) / logHarmonicSum x := by
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  rw [integral_logProbMeasure_complex, integral_logProbMeasure_complex, ← mul_sub, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_sum_shift_sub_le_two_mul_harmonic hM hg) hL.le

/-- **Shift-invariance bound** for `Pretentious.logProbMeasure`: for `1 ≤ x`, shift `a : ℕ`, and
`g : ℕ → ℂ` bounded by `M ≥ 0`,
$\|\int g(n+a)\,dP_x - \int g(n)\,dP_x\| \le 2 M (a + 1) / \mathrm{logHarmonicSum}(x)$. -/
theorem norm_integral_shift_sub_logProbMeasure_le
    {x : ℝ} (hx : 1 ≤ x) (a : ℕ) (g : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ n, ‖g n‖ ≤ M) :
    ‖(∫ n, g (n + a) ∂(logProbMeasure x)) - (∫ n, g n ∂(logProbMeasure x))‖ ≤
      2 * M * ((a : ℝ) + 1) / logHarmonicSum x := by
  refine (norm_integral_shift_sub_logProbMeasure_le_harmonic hx a g hM hg).trans ?_
  refine div_le_div_of_nonneg_right ?_ (logHarmonicSum_pos hx).le
  have hle : (harmonic a : ℝ) ≤ (a : ℝ) + 1 :=
    (harmonic_real_le_nat a).trans (le_add_of_nonneg_right zero_le_one)
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end LogProbMeasure

section PrimeDilation

/-- The two-function logarithmic correlation sum
$\sum_{1 \le n \le x} \frac{f_1(n) \overline{f_2(n + h)}}{n}$. -/
noncomputable def logCorrelationSumTwo (f₁ f₂ : ℕ → ℂ) (h : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f₁ n * starRingEnd ℂ (f₂ (n + h)) / (n : ℂ)

/-- Definitional unfolding of `Pretentious.logCorrelationSumTwo`. -/
theorem logCorrelationSumTwo_def (f₁ f₂ : ℕ → ℂ) (h : ℕ) (x : ℝ) :
    logCorrelationSumTwo f₁ f₂ h x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f₁ n * starRingEnd ℂ (f₂ (n + h)) / (n : ℂ) := (rfl)

/-- When $f_1 = f_2 = f$, `Pretentious.logCorrelationSumTwo` recovers
`Pretentious.logCorrelationSum`. -/
@[simp] theorem logCorrelationSumTwo_self (f : ℕ → ℂ) (h : ℕ) (x : ℝ) :
    logCorrelationSumTwo f f h x = logCorrelationSum f h x := (rfl)

/-- `Pretentious.logCorrelationSumTwo` vanishes whenever `x < 1`. -/
@[simp] theorem logCorrelationSumTwo_of_lt_one (f₁ f₂ : ℕ → ℂ) (h : ℕ) {x : ℝ} (hx : x < 1) :
    logCorrelationSumTwo f₁ f₂ h x = 0 := by
  simp [logCorrelationSumTwo_def, Nat.floor_eq_zero.mpr hx]

/-- Normalized two-function logarithmic correlation equals an integral against
`Pretentious.logProbMeasure`. -/
theorem logCorrelationSumTwo_div_eq_integral (f₁ f₂ : ℕ → ℂ) (h : ℕ) (x : ℝ) :
    logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ) =
      ∫ n, f₁ n * starRingEnd ℂ (f₂ (n + h)) ∂(logProbMeasure x) := by
  rw [integral_logProbMeasure_complex, logCorrelationSumTwo_def, div_eq_inv_mul]

private lemma Icc_one_eq_union_Ioc (q N : ℕ) (hq : q ≤ N) :
    Finset.Icc 1 N = Finset.Icc 1 q ∪ Finset.Ioc q N := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega

/-- Harmonic tail bound: $\sum_{N/p < m \le N} 1/m \le \log p + 1$ for all $N \in \mathbb{N}$ and
$p \ge 1$. -/
theorem sum_Ioc_inv_le_log_add_one (N : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ m ∈ Finset.Ioc (N / p) N, (1 : ℝ) / (m : ℝ) ≤ Real.log p + 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Nat.zero_div, Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp)]
  · have hsplit := Icc_one_eq_union_Ioc (N / p) N (Nat.div_le_self N p)
    have hdisj : Disjoint (Finset.Icc 1 (N / p)) (Finset.Ioc (N / p) N) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hsum_eq : ∑ m ∈ Finset.Ioc (N / p) N, (1 : ℝ) / (m : ℝ) =
        (harmonic N : ℝ) - (harmonic (N / p) : ℝ) := by
      have htot := sum_Icc_inv_eq_harmonic N
      rw [hsplit, Finset.sum_union hdisj, sum_Icc_inv_eq_harmonic] at htot; linarith
    have hN_lt : N < p * (N / p + 1) := by
      have hmod := Nat.mod_lt N (lt_of_lt_of_le Nat.zero_lt_one hp)
      have hdiv := Nat.div_add_mod N p
      nlinarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
    have hqpos : (0 : ℝ) < ((N / p + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) + Real.log ((N / p + 1 : ℕ) : ℝ) := by
      rw [← Real.log_mul hppos.ne' hqpos.ne']
      exact Real.log_le_log hNpos (by exact_mod_cast hN_lt.le)
    rw [hsum_eq]
    linarith [harmonic_le_one_add_log N, log_add_one_le_harmonic (N / p)]

/-- **Exact prime-dilation identity** for completely multiplicative $1$-bounded arithmetic
functions: dilating $n \mapsto p n$ converts `logCorrelationSumTwo f₁ f₂ h x` into the
divisible-index correlation sum at shift $p h$, up to the harmonic tail
$\sum_{\lfloor x \rfloor / p < m \le \lfloor x \rfloor} 1/m$. -/
theorem norm_mul_logCorrelationSumTwo_sub_divisible_le
    {f₁ f₂ : ArithmeticFunction ℂ}
    (hm₁ : f₁.IsCompletelyMultiplicative) (hm₂ : f₂.IsCompletelyMultiplicative)
    (hb₁ : ∀ n, ‖f₁ n‖ ≤ 1) (hb₂ : ∀ n, ‖f₂ n‖ ≤ 1)
    (h : ℕ) {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (_hx : 1 ≤ x) :
    ‖f₁ p * starRingEnd ℂ (f₂ p) * logCorrelationSumTwo f₁ f₂ h x -
      (p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
        f₁ n * starRingEnd ℂ (f₂ (n + p * h)) / (n : ℂ)‖ ≤
      ∑ m ∈ Finset.Ioc (⌊x⌋₊ / p) ⌊x⌋₊, (1 : ℝ) / (m : ℝ) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbij : (p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
      f₁ n * starRingEnd ℂ (f₂ (n + p * h)) / (n : ℂ) =
      f₁ p * starRingEnd ℂ (f₂ p) *
        ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / p), f₁ m * starRingEnd ℂ (f₂ (m + h)) / (m : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_nbij (fun m ↦ p * m) (fun m hm ↦ ?_)
      (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left (by omega) heq)
      (fun n hn ↦ ?_) (fun m _ ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨⟨Nat.mul_pos (by omega) hm.1, ?_⟩, dvd_mul_right p m⟩
      exact (mul_comm p m).trans_le ((Nat.le_div_iff_mul_le (by omega)).mp hm.2)
    · have hn' := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Icc.mp hn'.1
      rcases hn'.2 with ⟨m, rfl⟩
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr
        (by linarith [hnI.2])⟩, rfl⟩
      by_contra hm0; have hm0' : m = 0 := by omega
      subst hm0'; omega
    · rw [← mul_add, hm₁.map_mul, hm₂.map_mul, map_mul, Nat.cast_mul]; field_simp [hpC]
  have hsplit := Icc_one_eq_union_Ioc (⌊x⌋₊ / p) ⌊x⌋₊ (Nat.div_le_self ⌊x⌋₊ p)
  have hdisj : Disjoint (Finset.Icc 1 (⌊x⌋₊ / p)) (Finset.Ioc (⌊x⌋₊ / p) ⌊x⌋₊) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hdiff : f₁ p * starRingEnd ℂ (f₂ p) * logCorrelationSumTwo f₁ f₂ h x -
      (p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
        f₁ n * starRingEnd ℂ (f₂ (n + p * h)) / (n : ℂ) =
      f₁ p * starRingEnd ℂ (f₂ p) *
        ∑ m ∈ Finset.Ioc (⌊x⌋₊ / p) ⌊x⌋₊, f₁ m * starRingEnd ℂ (f₂ (m + h)) / (m : ℂ) := by
    rw [hbij, logCorrelationSumTwo_def, hsplit, Finset.sum_union hdisj, mul_add,
      add_sub_cancel_left]
  rw [hdiff, norm_mul]
  have hfp : ‖f₁ p * starRingEnd ℂ (f₂ p)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    simpa only [mul_one] using mul_le_mul (hb₁ p) (hb₂ p) (norm_nonneg _) zero_le_one
  refine (mul_le_of_le_one_left (norm_nonneg _) hfp).trans ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  simpa only [mul_one] using mul_le_mul (hb₁ m) (hb₂ (m + h)) (norm_nonneg _) zero_le_one

/-- Logarithmic form of the prime-dilation bound: the dilation error is bounded by
$\log p + 1$. -/
theorem norm_mul_logCorrelationSumTwo_sub_divisible_le_log
    {f₁ f₂ : ArithmeticFunction ℂ}
    (hm₁ : f₁.IsCompletelyMultiplicative) (hm₂ : f₂.IsCompletelyMultiplicative)
    (hb₁ : ∀ n, ‖f₁ n‖ ≤ 1) (hb₂ : ∀ n, ‖f₂ n‖ ≤ 1)
    (h : ℕ) {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 1 ≤ x) :
    ‖f₁ p * starRingEnd ℂ (f₂ p) * logCorrelationSumTwo f₁ f₂ h x -
      (p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
        f₁ n * starRingEnd ℂ (f₂ (n + p * h)) / (n : ℂ)‖ ≤
      Real.log p + 1 :=
  (norm_mul_logCorrelationSumTwo_sub_divisible_le hm₁ hm₂ hb₁ hb₂ h hp hx).trans
    (sum_Ioc_inv_le_log_add_one ⌊x⌋₊ hp)

end PrimeDilation

section TaoEntropyReduction

/-- The joint length-$L$ alphabet block starting at $n$:
$j \mapsto (q_1(n + j), q_2(n + j))$. -/
def jointBlock {A₁ A₂ : Type*} (q₁ : ℕ → A₁) (q₂ : ℕ → A₂) (L : ℕ) (n : ℕ) :
    Fin L → A₁ × A₂ :=
  fun j ↦ (q₁ (n + j.1), q₂ (n + j.1))

/-- Definitional unfolding of `Pretentious.jointBlock`. -/
theorem jointBlock_def {A₁ A₂ : Type*} (q₁ : ℕ → A₁) (q₂ : ℕ → A₂) (L : ℕ) :
    jointBlock q₁ q₂ L = fun n j ↦ (q₁ (n + j.1), q₂ (n + j.1)) := (rfl)

/-- Pointwise evaluation of `Pretentious.jointBlock`. -/
@[simp] theorem jointBlock_apply {A₁ A₂ : Type*} (q₁ : ℕ → A₁) (q₂ : ℕ → A₂) (L n : ℕ)
    (j : Fin L) : jointBlock q₁ q₂ L n j = (q₁ (n + j.1), q₂ (n + j.1)) := (rfl)

/-- The residue class of $n$ modulo $\max(p, 1)$ valued in `Fin (max p 1)`. For $p \ge 1$ this is
canonically $n \bmod p \in \mathrm{Fin}\,p$. -/
def modResidue (p n : ℕ) : Fin (max p 1) :=
  ⟨n % max p 1, Nat.mod_lt n (lt_max_of_lt_right Nat.zero_lt_one)⟩

/-- Definitional unfolding of `Pretentious.modResidue`. -/
theorem modResidue_def (p : ℕ) :
    modResidue p = fun n ↦ ⟨n % max p 1, Nat.mod_lt n (lt_max_of_lt_right Nat.zero_lt_one)⟩ :=
  (rfl)

/-- For `1 ≤ p`, the underlying natural number of `Pretentious.modResidue p n` is `n % p`. -/
@[simp] theorem modResidue_val {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : (modResidue p n).1 = n % p := by
  simp [modResidue, max_eq_left hp]

private def residueShift (p : ℕ) (b : Fin (max p 1)) : ℕ :=
  if b.1 = 0 then 0 else max p 1 - b.1

private lemma residueShift_lt {p : ℕ} (hp : 1 ≤ p) (b : Fin (max p 1)) :
    residueShift p b < p := by
  have hmax : max p 1 = p := max_eq_left hp
  unfold residueShift; split_ifs <;> have := b.2 <;> omega

private lemma dvd_add_residueShift {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    p ∣ n + residueShift p (modResidue p n) := by
  have hmax : max p 1 = p := max_eq_left hp
  unfold residueShift; rw [modResidue_val hp n, hmax]
  split_ifs with hmod
  · rw [add_zero]; exact Nat.dvd_of_mod_eq_zero hmod
  · have hlt : n % p < p := Nat.mod_lt n (by omega)
    have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
    refine ⟨n / p + 1, ?_⟩
    rw [mul_add, mul_one]; omega

private lemma dvd_add_iff_eq_residueShift {p : ℕ} (hp : 1 ≤ p) (n : ℕ) {r : ℕ} (hr : r < p) :
    p ∣ n + r ↔ r = residueShift p (modResidue p n) := by
  constructor
  · intro hdvd
    obtain ⟨k₁, hk₁⟩ := hdvd
    obtain ⟨k₂, hk₂⟩ := dvd_add_residueShift hp n
    have hr₂ : residueShift p (modResidue p n) < p := residueShift_lt hp (modResidue p n)
    have hk : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have : p * k₁ + p ≤ p * k₂ := by nlinarith
        omega
      · rfl
      · have : p * k₂ + p ≤ p * k₁ := by nlinarith
        omega
    subst hk; omega
  · rintro rfl; exact dvd_add_residueShift hp n

private lemma norm_mul_conj_approx_sub_le {a b a' b' : ℂ} {δ : ℝ}
    (ha' : ‖a'‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hda : ‖a - a'‖ ≤ δ) (hdb : ‖b - b'‖ ≤ δ) :
    ‖a * starRingEnd ℂ b - a' * starRingEnd ℂ b'‖ ≤ 2 * δ := by
  have hsplit : a * starRingEnd ℂ b - a' * starRingEnd ℂ b' =
      (a - a') * starRingEnd ℂ b + a' * starRingEnd ℂ (b - b') := by rw [map_sub]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj]
  have h1 : ‖a - a'‖ * ‖b‖ ≤ δ := by
    simpa only [mul_one] using mul_le_mul hda hb (norm_nonneg _) (le_trans (norm_nonneg _) hda)
  have h2 : ‖a'‖ * ‖b - b'‖ ≤ δ := by
    simpa only [one_mul] using mul_le_mul ha' hdb (norm_nonneg _) zero_le_one
  linarith

private lemma norm_single_prime_entropy_reduction
    {A₁ A₂ : Type*}
    [Finite A₁] [MeasurableSpace A₁] [MeasurableSingletonClass A₁]
    [Finite A₂] [MeasurableSpace A₂] [MeasurableSingletonClass A₂]
    {f₁ f₂ : ArithmeticFunction ℂ}
    (hm₁ : f₁.IsCompletelyMultiplicative) (hm₂ : f₂.IsCompletelyMultiplicative)
    (hb₁ : ∀ n, ‖f₁ n‖ ≤ 1) (hb₂ : ∀ n, ‖f₂ n‖ ≤ 1)
    (q₁ : ℕ → A₁) (q₂ : ℕ → A₂) (v₁ : A₁ → ℂ) (v₂ : A₂ → ℂ)
    (hv₁ : ∀ s, ‖v₁ s‖ ≤ 1) (hv₂ : ∀ s, ‖v₂ s‖ ≤ 1)
    {δ : ℝ} (hδ₁ : ∀ n, ‖f₁ n - v₁ (q₁ n)‖ ≤ δ) (hδ₂ : ∀ n, ‖f₂ n - v₂ (q₂ n)‖ ≤ δ)
    {p : ℕ} (hp : 1 ≤ p) (hf₁p : ‖f₁ p‖ = 1) (hf₂p : ‖f₂ p‖ = 1)
    (h : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ) -
      (starRingEnd ℂ (f₁ p) * f₂ p) *
        (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ))‖ ≤
      4 * δ +
        Real.sqrt (2 * (mutualInfoRV (jointBlock q₁ q₂ (p * (h + 1))) (modResidue p)
          (logProbMeasure x)).toReal) +
        (2 * (p : ℝ) + 3) * (Real.log p + 1) / logHarmonicSum x := by
  have : Fintype A₁ := Fintype.ofFinite A₁
  have : Fintype A₂ := Fintype.ofFinite A₂
  have hP : IsProbabilityMeasure (logProbMeasure x) := isProbabilityMeasure_logProbMeasure hx
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  let c : ℂ := starRingEnd ℂ (f₁ p) * f₂ p
  have hc_norm : ‖c‖ = 1 := by simp [c, hf₁p, hf₂p]
  have hc_inv : c * (f₁ p * starRingEnd ℂ (f₂ p)) = 1 := by
    have h1 : starRingEnd ℂ (f₁ p) * f₁ p = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf₁p]; norm_num
    have h2 : f₂ p * starRingEnd ℂ (f₂ p) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf₂p]; norm_num
    calc
      c * (f₁ p * starRingEnd ℂ (f₂ p)) =
          (starRingEnd ℂ (f₁ p) * f₁ p) * (f₂ p * starRingEnd ℂ (f₂ p)) := by simp only [c]; ring
      _ = 1 := by rw [h1, h2, mul_one]
  let A : ℕ → ℂ := fun n ↦ f₁ n * starRingEnd ℂ (f₂ (n + p * h))
  have hA_norm : ∀ n, ‖A n‖ ≤ 1 := fun n ↦ by
    rw [norm_mul, Complex.norm_conj]
    simpa only [mul_one] using mul_le_mul (hb₁ n) (hb₂ (n + p * h)) (norm_nonneg _) zero_le_one
  let gDiv : ℕ → ℂ := fun n ↦ if p ∣ n then A n else 0
  have hgDiv_norm : ∀ n, ‖gDiv n‖ ≤ 1 := fun n ↦ by
    dsimp [gDiv]; split_ifs <;> [exact hA_norm n; simp]
  let U : ℕ → (Fin (p * (h + 1)) → A₁ × A₂) := jointBlock q₁ q₂ (p * (h + 1))
  let V : ℕ → Fin (max p 1) := modResidue p
  let Φ : (Fin (p * (h + 1)) → A₁ × A₂) × Fin (max p 1) → ℂ := fun z ↦
    let r := residueShift p z.2
    have hr1 : r < p * (h + 1) := lt_of_lt_of_le (residueShift_lt hp z.2)
      (Nat.le_mul_of_pos_right p (Nat.succ_pos h))
    have hr2 : r + p * h < p * (h + 1) := by have := residueShift_lt hp z.2; nlinarith
    v₁ (z.1 ⟨r, hr1⟩).1 * starRingEnd ℂ (v₂ (z.1 ⟨r + p * h, hr2⟩).2)
  have hΦ_norm : ∀ u b, ‖Φ (u, b)‖ ≤ 1 := fun u b ↦ by
    dsimp [Φ]; rw [norm_mul, Complex.norm_conj]
    simpa only [mul_one] using mul_le_mul (hv₁ _) (hv₂ _) (norm_nonneg _) zero_le_one
  have hΦ_eval : ∀ n b, Φ (U n, b) = v₁ (q₁ (n + residueShift p b)) *
      starRingEnd ℂ (v₂ (q₂ (n + residueShift p b + p * h))) := fun n b ↦ by
    dsimp [Φ, U, jointBlock]; rw [add_assoc]
  let T0 : ℂ := logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ)
  let T1 : ℂ := c * ((p : ℂ) * ∫ n, gDiv n ∂(logProbMeasure x))
  let T2 : ℂ := c * ∫ n, A (n + residueShift p (V n)) ∂(logProbMeasure x)
  let T3 : ℂ := c * ∫ n, Φ (U n, V n) ∂(logProbMeasure x)
  let T4 : ℂ := c * ∫ z, Φ z ∂(((logProbMeasure x).map U).prod ((logProbMeasure x).map V))
  let T5 : ℂ := c * (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ))
  have hStep1 : ‖T0 - T1‖ ≤ (Real.log p + 1) / logHarmonicSum x := by
    have hT1_eq : T1 = c * (((p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
        f₁ n * starRingEnd ℂ (f₂ (n + p * h)) / (n : ℂ)) / (logHarmonicSum x : ℂ)) := by
      simp only [T1, integral_logProbMeasure_complex, gDiv, A]
      have hfilt : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (if p ∣ n then f₁ n * starRingEnd ℂ (f₂ (n + p * h)) else 0) / (n : ℂ) =
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
            f₁ n * starRingEnd ℂ (f₂ (n + p * h)) / (n : ℂ) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hfilt, div_eq_inv_mul]; ring
    have hT0_eq : T0 = c * ((f₁ p * starRingEnd ℂ (f₂ p) * logCorrelationSumTwo f₁ f₂ h x) /
        (logHarmonicSum x : ℂ)) := by
      simp only [T0]; rw [← mul_div_assoc, ← mul_assoc, hc_inv, one_mul]
    rw [hT0_eq, hT1_eq, ← mul_sub, ← sub_div, norm_mul, hc_norm, one_mul, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact div_le_div_of_nonneg_right
      (norm_mul_logCorrelationSumTwo_sub_divisible_le_log hm₁ hm₂ hb₁ hb₂ h hp hx) hL.le
  have hStep2 : ‖T1 - T2‖ ≤ 2 * (p : ℝ) * (Real.log p + 1) / logHarmonicSum x := by
    have hdecomp : ∀ n : ℕ, A (n + residueShift p (V n)) = ∑ r : Fin p, gDiv (n + r.1) :=
      fun n ↦ by
        simp_rw [show ∀ r : Fin p, gDiv (n + r.1) =
          if r.1 = residueShift p (V n) then A (n + r.1) else 0 from
          fun r ↦ by simp only [gDiv, V, dvd_add_iff_eq_residueShift hp n r.2]]
        let r0 : Fin p := ⟨residueShift p (V n), residueShift_lt hp (V n)⟩
        rw [Finset.sum_eq_single r0]
        · simp [r0]
        · intro r _ hr; simp [show r.1 ≠ residueShift p (V n) from fun h ↦ hr (Fin.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ r0) hmem
    have hT2_sum : ∫ n, A (n + residueShift p (V n)) ∂(logProbMeasure x) =
        ∑ r : Fin p, ∫ n, gDiv (n + r.1) ∂(logProbMeasure x) := by
      simp_rw [hdecomp, integral_logProbMeasure_complex, Finset.sum_div, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    have hT12 : T1 - T2 = c * ∑ r : Fin p,
        ((∫ n, gDiv n ∂(logProbMeasure x)) - (∫ n, gDiv (n + r.1) ∂(logProbMeasure x))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [T1, T2, hT2_sum, mul_sub]
    rw [hT12, norm_mul, hc_norm, one_mul]
    have hsum_step : ∑ r : Fin p, ‖(∫ n, gDiv n ∂(logProbMeasure x)) -
        (∫ n, gDiv (n + r.1) ∂(logProbMeasure x))‖ ≤
        ∑ _r : Fin p, (2 * (Real.log p + 1) / logHarmonicSum x) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [norm_sub_rev]
      refine (norm_integral_shift_sub_logProbMeasure_le_harmonic hx r.1 gDiv zero_le_one
        hgDiv_norm).trans (div_le_div_of_nonneg_right ?_ hL.le)
      have hrp := harmonic_real_mono r.2.le
      linarith [harmonic_le_one_add_log p]
    refine (norm_sum_le _ _).trans (hsum_step.trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hStep3 : ‖T2 - T3‖ ≤ 2 * δ := by
    rw [show T2 - T3 = c * ((∫ n, A (n + residueShift p (V n)) ∂(logProbMeasure x)) -
        (∫ n, Φ (U n, V n) ∂(logProbMeasure x))) by simp only [T2, T3, ← mul_sub]]
    rw [norm_mul, hc_norm, one_mul]
    exact norm_integral_sub_logProbMeasure_le hx fun n ↦ by
      rw [hΦ_eval n (V n)]
      exact norm_mul_conj_approx_sub_le (hv₁ _) (hb₂ _) (hδ₁ _) (hδ₂ _)
  have hStep4 : ‖T3 - T4‖ ≤ Real.sqrt (2 * (mutualInfoRV U V (logProbMeasure x)).toReal) := by
    rw [show T3 - T4 = c * ((∫ n, Φ (U n, V n) ∂(logProbMeasure x)) -
        (∫ z, Φ z ∂(((logProbMeasure x).map U).prod ((logProbMeasure x).map V)))) by
      simp only [T3, T4, ← mul_sub]]
    rw [norm_mul, hc_norm, one_mul]
    simpa only [one_mul] using norm_integral_sub_prod_le_sqrt_mutualInfoRV
      (P := logProbMeasure x) Measurable.of_discrete Measurable.of_discrete Φ zero_le_one hΦ_norm
  have hStep5 : ‖T4 - T5‖ ≤ 2 * δ + 2 * (Real.log p + 1) / logHarmonicSum x := by
    let μU := (logProbMeasure x).map U
    let μV := (logProbMeasure x).map V
    have hμU : IsProbabilityMeasure μU :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    have hμV : IsProbabilityMeasure μV :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    have hprod_sum : ∫ z, Φ z ∂(μU.prod μV) =
        ∑ b : Fin (max p 1), μV.real {b} • ∫ n, Φ (U n, b) ∂(logProbMeasure x) := by
      rw [integral_fintype (μ := μU.prod μV) Integrable.of_finite, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hint_b : ∫ n, Φ (U n, b) ∂(logProbMeasure x) = ∑ u, μU.real {u} • Φ (u, b) := by
        rw [← integral_fintype (μ := μU) Integrable.of_finite]
        exact (integral_map (φ := U) (f := fun u ↦ Φ (u, b))
          Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable).symm
      rw [hint_b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [smul_smul, mul_comm (μV.real {b}) (μU.real {u}), Measure.real,
        ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]; rfl
    have hsum_V : ∑ b : Fin (max p 1), μV.real {b} = 1 := sum_measureReal_singleton_univ μV
    have hT5_eq : logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ) =
        ∑ b : Fin (max p 1), μV.real {b} • ∫ n, A n ∂(logProbMeasure x) := by
      rw [← Finset.sum_smul, hsum_V, one_smul, logCorrelationSumTwo_div_eq_integral]
    have hT45 : T4 - T5 = c * ∑ b : Fin (max p 1),
        μV.real {b} • ((∫ n, Φ (U n, b) ∂(logProbMeasure x)) -
          (∫ n, A n ∂(logProbMeasure x))) := by
      change c * (∫ z, Φ z ∂(μU.prod μV)) -
        c * (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ)) = _
      rw [hprod_sum, hT5_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
    rw [hT45, norm_mul, hc_norm, one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans_eq (by
      rw [← Finset.sum_mul, hsum_V, one_mul]))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    let r := residueShift p b
    have h1 : ‖(∫ n, Φ (U n, b) ∂(logProbMeasure x)) -
        (∫ n, A (n + r) ∂(logProbMeasure x))‖ ≤ 2 * δ :=
      norm_integral_sub_logProbMeasure_le hx fun n ↦ by
        rw [norm_sub_rev, hΦ_eval n b]
        exact norm_mul_conj_approx_sub_le (hv₁ _) (hb₂ _) (hδ₁ _) (hδ₂ _)
    have h2 : ‖(∫ n, A (n + r) ∂(logProbMeasure x)) -
        (∫ n, A n ∂(logProbMeasure x))‖ ≤ 2 * (Real.log p + 1) / logHarmonicSum x := by
      refine (norm_integral_shift_sub_logProbMeasure_le_harmonic hx r A zero_le_one
        hA_norm).trans (div_le_div_of_nonneg_right ?_ hL.le)
      have hrp := harmonic_real_mono (residueShift_lt hp b).le
      linarith [harmonic_le_one_add_log p]
    have htri := norm_sub_le_norm_sub_add_norm_sub (∫ n, Φ (U n, b) ∂(logProbMeasure x))
      (∫ n, A (n + r) ∂(logProbMeasure x)) (∫ n, A n ∂(logProbMeasure x))
    linarith
  have htri : ‖T0 - T5‖ ≤
      ‖T0 - T1‖ + ‖T1 - T2‖ + ‖T2 - T3‖ + ‖T3 - T4‖ + ‖T4 - T5‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub T0 T1 T5
    have h2 := norm_sub_le_norm_sub_add_norm_sub T1 T2 T5
    have h3 := norm_sub_le_norm_sub_add_norm_sub T2 T3 T5
    have h4 := norm_sub_le_norm_sub_add_norm_sub T3 T4 T5
    linarith
  have halg : (Real.log p + 1) / logHarmonicSum x +
      2 * (p : ℝ) * (Real.log p + 1) / logHarmonicSum x +
      2 * (Real.log p + 1) / logHarmonicSum x =
      (2 * (p : ℝ) + 3) * (Real.log p + 1) / logHarmonicSum x := by ring
  change ‖T0 - T5‖ ≤ 4 * δ + Real.sqrt (2 * (mutualInfoRV U V (logProbMeasure x)).toReal) +
    (2 * (p : ℝ) + 3) * (Real.log p + 1) / logHarmonicSum x
  linarith

/-- **Tao's logarithmic two-point entropy-decrement reduction**: averaging the prime-dilation
identity over a nonempty finite set of primes $\mathcal{P}$ and decoupling each residue class
$n \bmod p$ from the length-$p(h+1)$ alphabet block via Pinsker's inequality replaces the
logarithmic correlation at shift $h$ by the $\mathcal{P}$-average of twisted correlations at
shifts $p h$. -/
theorem norm_logCorrelationSumTwo_sub_avg_prime_dilation_le
    {A₁ A₂ : Type*}
    [Finite A₁] [MeasurableSpace A₁] [MeasurableSingletonClass A₁]
    [Finite A₂] [MeasurableSpace A₂] [MeasurableSingletonClass A₂]
    {f₁ f₂ : ArithmeticFunction ℂ}
    (hm₁ : f₁.IsCompletelyMultiplicative) (hm₂ : f₂.IsCompletelyMultiplicative)
    (hb₁ : ∀ n, ‖f₁ n‖ ≤ 1) (hb₂ : ∀ n, ‖f₂ n‖ ≤ 1)
    (q₁ : ℕ → A₁) (q₂ : ℕ → A₂) (v₁ : A₁ → ℂ) (v₂ : A₂ → ℂ)
    (hv₁ : ∀ s, ‖v₁ s‖ ≤ 1) (hv₂ : ∀ s, ‖v₂ s‖ ≤ 1)
    {δ : ℝ} (hδ₁ : ∀ n, ‖f₁ n - v₁ (q₁ n)‖ ≤ δ) (hδ₂ : ∀ n, ‖f₂ n - v₂ (q₂ n)‖ ≤ δ)
    {Pset : Finset ℕ} (hPne : Pset.Nonempty)
    (hP : ∀ p ∈ Pset, p.Prime ∧ ‖f₁ p‖ = 1 ∧ ‖f₂ p‖ = 1)
    (h : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ) -
      (1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
        (starRingEnd ℂ (f₁ p) * f₂ p) *
          (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ))‖ ≤
      4 * δ +
        (1 / (Pset.card : ℝ)) * ∑ p ∈ Pset,
          Real.sqrt (2 * (mutualInfoRV (jointBlock q₁ q₂ (p * (h + 1))) (modResidue p)
            (logProbMeasure x)).toReal) +
        (1 / ((Pset.card : ℝ) * logHarmonicSum x)) *
          ∑ p ∈ Pset, (2 * (p : ℝ) + 3) * (Real.log p + 1) := by
  have hcard_pos : (0 : ℝ) < (Pset.card : ℝ) := by exact_mod_cast hPne.card_pos
  have hcard_C : (Pset.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPne.card_pos.ne'
  have havg : logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ) -
      (1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
        (starRingEnd ℂ (f₁ p) * f₂ p) *
          (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ)) =
      (1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
        (logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ) -
          (starRingEnd ℂ (f₁ p) * f₂ p) *
            (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]; field_simp [hcard_C]
  have hsum_le : ∑ p ∈ Pset,
      ‖logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ) -
        (starRingEnd ℂ (f₁ p) * f₂ p) *
          (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ))‖ ≤
      ∑ p ∈ Pset, (4 * δ +
        Real.sqrt (2 * (mutualInfoRV (jointBlock q₁ q₂ (p * (h + 1))) (modResidue p)
          (logProbMeasure x)).toReal) +
        (2 * (p : ℝ) + 3) * (Real.log p + 1) / logHarmonicSum x) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases hP p hp with ⟨hprime, hf₁p, hf₂p⟩
    exact norm_single_prime_entropy_reduction hm₁ hm₂ hb₁ hb₂ q₁ q₂ v₁ v₂ hv₁ hv₂
      hδ₁ hδ₂ hprime.one_lt.le hf₁p hf₂p h hx
  rw [havg, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_le) (by positivity)).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
  field_simp [hcard_pos.ne']

/-- **Bilinear correlation reduction corollary**: the normalized two-function logarithmic
correlation is bounded by the logarithmic average over $1 \le n \le x$ of the short prime sum
$\left\|\frac{1}{|\mathcal{P}|} \sum_{p \in \mathcal{P}} \overline{f_1(p)} f_2(p)
\overline{f_2(n + p h)}\right\|$, plus the quantization, Pinsker mutual-information, and
shift/dilation errors. -/
theorem norm_logCorrelationSumTwo_le_avg_short_prime_sum
    {A₁ A₂ : Type*}
    [Finite A₁] [MeasurableSpace A₁] [MeasurableSingletonClass A₁]
    [Finite A₂] [MeasurableSpace A₂] [MeasurableSingletonClass A₂]
    {f₁ f₂ : ArithmeticFunction ℂ}
    (hm₁ : f₁.IsCompletelyMultiplicative) (hm₂ : f₂.IsCompletelyMultiplicative)
    (hb₁ : ∀ n, ‖f₁ n‖ ≤ 1) (hb₂ : ∀ n, ‖f₂ n‖ ≤ 1)
    (q₁ : ℕ → A₁) (q₂ : ℕ → A₂) (v₁ : A₁ → ℂ) (v₂ : A₂ → ℂ)
    (hv₁ : ∀ s, ‖v₁ s‖ ≤ 1) (hv₂ : ∀ s, ‖v₂ s‖ ≤ 1)
    {δ : ℝ} (hδ₁ : ∀ n, ‖f₁ n - v₁ (q₁ n)‖ ≤ δ) (hδ₂ : ∀ n, ‖f₂ n - v₂ (q₂ n)‖ ≤ δ)
    {Pset : Finset ℕ} (hPne : Pset.Nonempty)
    (hP : ∀ p ∈ Pset, p.Prime ∧ ‖f₁ p‖ = 1 ∧ ‖f₂ p‖ = 1)
    (h : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ)‖ ≤
      (∫ n, ‖(1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
          starRingEnd ℂ (f₁ p) * f₂ p * starRingEnd ℂ (f₂ (n + p * h))‖ ∂(logProbMeasure x)) +
        4 * δ +
        (1 / (Pset.card : ℝ)) * ∑ p ∈ Pset,
          Real.sqrt (2 * (mutualInfoRV (jointBlock q₁ q₂ (p * (h + 1))) (modResidue p)
            (logProbMeasure x)).toReal) +
        (1 / ((Pset.card : ℝ) * logHarmonicSum x)) *
          ∑ p ∈ Pset, (2 * (p : ℝ) + 3) * (Real.log p + 1) := by
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  have hred := norm_logCorrelationSumTwo_sub_avg_prime_dilation_le hm₁ hm₂ hb₁ hb₂ q₁ q₂ v₁ v₂
    hv₁ hv₂ hδ₁ hδ₂ hPne hP h hx
  have hswap : (1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
      (starRingEnd ℂ (f₁ p) * f₂ p) *
        (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ)) =
      ((logHarmonicSum x : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (f₁ n / (n : ℂ)) * ((1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
          starRingEnd ℂ (f₁ p) * f₂ p * starRingEnd ℂ (f₂ (n + p * h))) := by
    simp only [logCorrelationSumTwo_def]
    simp_rw [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbilin : ‖(1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
      (starRingEnd ℂ (f₁ p) * f₂ p) *
        (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ))‖ ≤
      ∫ n, ‖(1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
        starRingEnd ℂ (f₁ p) * f₂ p * starRingEnd ℂ (f₂ (n + p * h))‖ ∂(logProbMeasure x) := by
    rw [hswap, integral_logProbMeasure, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hL]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
      (inv_nonneg.mpr hL.le)
    rw [smul_eq_mul, norm_mul, norm_div, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hb₁ n) (Nat.cast_nonneg n))
      (norm_nonneg _)
  let lhs := logCorrelationSumTwo f₁ f₂ h x / (logHarmonicSum x : ℂ)
  let rhs := (1 / (Pset.card : ℂ)) * ∑ p ∈ Pset,
    (starRingEnd ℂ (f₁ p) * f₂ p) *
      (logCorrelationSumTwo f₁ f₂ (p * h) x / (logHarmonicSum x : ℂ))
  have htri : ‖lhs‖ ≤ ‖rhs‖ + ‖lhs - rhs‖ := by
    calc ‖lhs‖ = ‖rhs + (lhs - rhs)‖ := by congr 1; ring
      _ ≤ ‖rhs‖ + ‖lhs - rhs‖ := norm_add_le _ _
  change ‖lhs‖ ≤ _
  linarith

/-- **Single-function bilinear correlation reduction corollary** for
`Pretentious.logCorrelationSum`: when $f$ is completely multiplicative, $1$-bounded, and unimodular
on $\mathcal{P}$, the factors $\overline{f(p)} f(p) = 1$ cancel inside the short prime sum. -/
theorem norm_logCorrelationSum_le_avg_bilinear
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : ArithmeticFunction ℂ}
    (hm : f.IsCompletelyMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    (q : ℕ → A) (v : A → ℂ) (hv : ∀ s, ‖v s‖ ≤ 1)
    {δ : ℝ} (hδ : ∀ n, ‖f n - v (q n)‖ ≤ δ)
    {Pset : Finset ℕ} (hPne : Pset.Nonempty)
    (hP : ∀ p ∈ Pset, p.Prime ∧ ‖f p‖ = 1)
    (h : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖logCorrelationSum f h x / (logHarmonicSum x : ℂ)‖ ≤
      (∫ n, ‖(1 / (Pset.card : ℂ)) * ∑ p ∈ Pset, starRingEnd ℂ (f (n + p * h))‖
        ∂(logProbMeasure x)) +
        4 * δ +
        (1 / (Pset.card : ℝ)) * ∑ p ∈ Pset,
          Real.sqrt (2 * (mutualInfoRV (jointBlock q q (p * (h + 1))) (modResidue p)
            (logProbMeasure x)).toReal) +
        (1 / ((Pset.card : ℝ) * logHarmonicSum x)) *
          ∑ p ∈ Pset, (2 * (p : ℝ) + 3) * (Real.log p + 1) := by
  have h2 := norm_logCorrelationSumTwo_le_avg_short_prime_sum hm hm hb hb q q v v hv hv hδ hδ
    hPne (fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2, (hP p hp).2⟩) h hx
  rw [logCorrelationSumTwo_self] at h2
  have hcongr : ∀ n : ℕ,
      ∑ p ∈ Pset, starRingEnd ℂ (f p) * f p * starRingEnd ℂ (f (n + p * h)) =
      ∑ p ∈ Pset, starRingEnd ℂ (f (n + p * h)) := fun n ↦
    Finset.sum_congr rfl fun p hp ↦ by
      have hfp : starRingEnd ℂ (f p) * f p = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, (hP p hp).2]; norm_num
      rw [hfp, one_mul]
  simpa only [hcongr] using h2

end TaoEntropyReduction

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Concrete evaluation of `Pretentious.logHarmonicSum` at `x = 4`:
$1 + 1/2 + 1/3 + 1/4 = 25/12$. -/
theorem logHarmonicSum_four : logHarmonicSum 4 = 25 / 12 := by
  rw [logHarmonicSum_def, show ⌊(4 : ℝ)⌋₊ = 4 by norm_num,
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]; norm_num

private lemma shannonEntropyReal_uniformBoolMeasure :
    shannonEntropyReal uniformBoolMeasure = Real.log 2 := by
  rw [shannonEntropyReal_def, Fintype.sum_bool]
  simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Real.negMulLog, Real.log_inv]; ring

private lemma toReal_mutualInfoRV_bool_diag :
    (mutualInfoRV (id : Bool → Bool) (fun (ω : Bool) (_ : Fin 2) ↦ ω)
      uniformBoolMeasure).toReal = Real.log 2 := by
  have hW : Measurable (fun (ω : Bool) (_ : Fin 2) ↦ ω) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hcomp : (fun f : Fin 2 → Bool ↦ f 0) ∘ (fun (ω : Bool) (_ : Fin 2) ↦ ω) = id := rfl
  have hc : condEntropyRVReal (id : Bool → Bool) (fun (ω : Bool) (_ : Fin 2) ↦ ω)
      uniformBoolMeasure = 0 := by
    rw [← hcomp]; exact condEntropyRVReal_comp_self (measurable_pi_apply 0) hW.aemeasurable
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_id.aemeasurable hW.aemeasurable,
    hc, sub_zero, shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_uniformBoolMeasure]

private lemma toReal_multiInfo_bool_diag :
    (multiInfo (uniformBoolMeasure.map fun (ω : Bool) (_ : Fin 2) ↦ ω)).toReal = Real.log 2 := by
  have hW : Measurable (fun (ω : Bool) (_ : Fin 2) ↦ ω) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hcomp1 : (fun (b : Bool) (_ : Fin 2) ↦ b) ∘ (id : Bool → Bool) =
      fun (ω : Bool) (_ : Fin 2) ↦ ω := rfl
  have hcomp2 : (fun f : Fin 2 → Bool ↦ f 0) ∘ (fun (ω : Bool) (_ : Fin 2) ↦ ω) = id := rfl
  have hc1 : condEntropyRVReal (fun (ω : Bool) (_ : Fin 2) ↦ ω) (id : Bool → Bool)
      uniformBoolMeasure = 0 := by
    rw [← hcomp1]; exact condEntropyRVReal_comp_self hW measurable_id.aemeasurable
  have hc2 : condEntropyRVReal (id : Bool → Bool) (fun (ω : Bool) (_ : Fin 2) ↦ ω)
      uniformBoolMeasure = 0 := by
    rw [← hcomp2]; exact condEntropyRVReal_comp_self (measurable_pi_apply 0) hW.aemeasurable
  have hdiag : shannonEntropyReal (uniformBoolMeasure.map fun (ω : Bool) (_ : Fin 2) ↦ ω) =
      Real.log 2 := by
    have h1 := shannonEntropyRVReal_prod_eq_right (P := uniformBoolMeasure)
      hW.aemeasurable measurable_id.aemeasurable
    have h2 := shannonEntropyRVReal_prod_eq_left (P := uniformBoolMeasure)
      hW.aemeasurable measurable_id.aemeasurable
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, Measure.map_id,
      shannonEntropyReal_uniformBoolMeasure, hc1] at h1
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, hc2] at h2; linarith
  have h := (multiInfo_ne_top_and_toReal_fin 2
    (uniformBoolMeasure.map fun (ω : Bool) (_ : Fin 2) ↦ ω)).2
  have hmarg : ∀ i : Fin 2,
      (uniformBoolMeasure.map fun (ω : Bool) (_ : Fin 2) ↦ ω).map (Function.eval i) =
        uniformBoolMeasure := fun i ↦ by
    rw [Measure.map_map (measurable_pi_apply i) hW]; exact Measure.map_id
  simp_rw [hmarg, shannonEntropyReal_uniformBoolMeasure, hdiag] at h
  rw [Fin.sum_univ_two] at h; linarith

/-- Sharpness and non-vacuity witness for `sum_toReal_mutualInfoRV_le_add_multiInfo` on `Bool`:
taking $Z = W_0 = W_1 = \mathrm{id}$ under `uniformBoolMeasure` gives strictly positive
mutual information and multi-information attaining exact equality $2 \log 2 = \log 2 + \log 2$. -/
theorem exists_bool_sum_toReal_mutualInfoRV_witness :
    ∃ (P : Measure Bool) (Z : Bool → Bool) (W : Fin 2 → Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable Z ∧ (∀ i, Measurable (W i)) ∧
      0 < (mutualInfoRV Z (fun ω i ↦ W i ω) P).toReal ∧
      0 < (multiInfo (P.map fun ω i ↦ W i ω)).toReal ∧
      ∑ i : Fin 2, (mutualInfoRV Z (W i) P).toReal =
        (mutualInfoRV Z (fun ω i ↦ W i ω) P).toReal +
          (multiInfo (P.map fun ω i ↦ W i ω)).toReal := by
  have hpair : (mutualInfoRV (id : Bool → Bool) (id : Bool → Bool) uniformBoolMeasure).toReal =
      Real.log 2 := by
    have hfn : (fun ω : Bool ↦ ((id : Bool → Bool) ω, (id : Bool → Bool) ω)) =
        fun b ↦ (b, b) := rfl
    rw [mutualInfoRV_def, hfn, ← diagonalBoolMeasure_def, mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  have hfn2 : (fun (ω : Bool) (i : Fin 2) ↦ (fun _ : Fin 2 ↦ (id : Bool → Bool)) i ω) =
      fun (ω : Bool) (_ : Fin 2) ↦ ω := rfl
  refine ⟨uniformBoolMeasure, id, fun _ ↦ id, inferInstance, measurable_id,
    fun _ ↦ measurable_id, ?_, ?_, ?_⟩
  · rw [hfn2, toReal_mutualInfoRV_bool_diag]; exact Real.log_pos one_lt_two
  · rw [hfn2, toReal_multiInfo_bool_diag]; exact Real.log_pos one_lt_two
  · rw [hfn2, Fin.sum_univ_two, hpair, toReal_mutualInfoRV_bool_diag, toReal_multiInfo_bool_diag]

/-- Concrete non-vacuity witness for `norm_integral_sub_prod_le_sqrt_mutualInfoRV` on `Bool`:
for `U = V = id` under `uniformBoolMeasure` and `Φ(a, b) = if a = b then 1 else -1`, the
decoupling gap equals `1 > 0` and is bounded by $\sqrt{2 \log 2}$. -/
theorem exists_bool_pinsker_decoupling_witness :
    ∃ (P : Measure Bool) (U V : Bool → Bool) (Φ : Bool × Bool → ℂ),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧
      (∀ a b, ‖Φ (a, b)‖ ≤ 1) ∧
      ‖(∫ ω, Φ (U ω, V ω) ∂P) - (∫ p, Φ p ∂((P.map U).prod (P.map V)))‖ = 1 ∧
      (1 : ℝ) ≤ 1 * Real.sqrt (2 * (mutualInfoRV U V P).toReal) := by
  let Φ : Bool × Bool → ℂ := fun p ↦ if p.1 = p.2 then 1 else -1
  have hΦ : ∀ a b, ‖Φ (a, b)‖ ≤ 1 := fun a b ↦ by dsimp [Φ]; split_ifs <;> simp
  have h1 : ∫ ω, Φ (ω, ω) ∂uniformBoolMeasure = 1 := by
    simp only [Φ, ↓reduceIte, integral_const, probReal_univ, one_smul]
  have h2 : ∫ p, Φ p ∂((uniformBoolMeasure.map id).prod (uniformBoolMeasure.map id)) = 0 := by
    rw [Measure.map_id, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, Φ]; norm_num
  have hbound := norm_integral_sub_prod_le_sqrt_mutualInfoRV (P := uniformBoolMeasure)
    measurable_id measurable_id Φ zero_le_one hΦ
  have hgap : ‖(∫ ω, Φ ((id : Bool → Bool) ω, (id : Bool → Bool) ω) ∂uniformBoolMeasure) -
      (∫ p, Φ p ∂((uniformBoolMeasure.map id).prod (uniformBoolMeasure.map id)))‖ = 1 := by
    simp only [id_eq, h1, h2, sub_zero, norm_one]
  rw [hgap] at hbound
  exact ⟨uniformBoolMeasure, id, id, Φ, inferInstance, measurable_id, measurable_id, hΦ,
    hgap, hbound⟩
end Witnesses
end Pretentious
