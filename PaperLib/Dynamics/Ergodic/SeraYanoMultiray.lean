module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Dynamics.Ergodic.WanderingRate
public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Distributions.SeraYanoLaw

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Sera–Yano Multiray Joint Arcsine–Darling–Kac Limit Theorem

This module formalizes the multiray joint distributional limit theorem of infinite ergodic theory
due to Toru Sera and Kouji Yano (*Transactions of the American Mathematical Society* 372(5),
2019, 3191–3209, Theorem 2.5), together with its structural renewal reductions, base cases, and
hypothesis-sharpness counterexamples under standard Lean axioms.

Given an infinite $\sigma$-finite conservative ergodic measure-preserving system
$(X, \mathcal{B}, m, \tau)$, a finite-measure reference set $A$ dynamically separating $d \ge 1$
infinite-measure rays $A^{(0)}, \dots, A^{(d-1)}$ with $X = A \sqcup \bigsqcup_{j=0}^{d-1} A^{(j)}$,
regularly varying wandering rate $w_N(A) \sim N^{1 - \alpha} \psi(N)$ ($0 < \alpha < 1$), uniform
sweeping of the total renewal density $H$, $L^\infty(m|_A)$ ray-wise renewal convergence, and ray
asymmetry weights $w_N(A, A^{(j)}) / w_N(A) \to \beta_j > 0$ ($\sum_j \beta_j = 1$), the joint
observable
\[
  \Bigl(\bigl(N^{-1} \sum_{n=0}^{N-1} \mathbf{1}_{B^{(j)}} \circ \tau^n\bigr)_{j < d},
    \; \widehat{a}_N^{-1} \sum_{n=0}^{N-1} \mathbf{1}_E \circ \tau^n\Bigr),
  \qquad \widehat{a}_N \coloneqq \frac{1}{\Gamma(1 + \alpha)\,\Gamma(2 - \alpha)}\,
    \frac{N}{w_N(A)},
\]
for measurable sets $B^{(j)}$ with $m(B^{(j)} \triangle A^{(j)}) < \infty$ and $m(E) < \infty$,
converges strongly in distribution with respect to $m$ to $(v, y) \mapsto (v, m(E)\,y)$ pushed
forward from a Sera–Yano joint law `PaperLib.ProbabilityTheory.IsSeraYanoJointLaw α β ν`.

This single established published theorem strictly generalizes and unifies both one-dimensional
Thaler–Zweimüller limit laws in `PaperLib.Dynamics.Ergodic.ThalerZweimueller`:
1. specializing to $d = 2$, $E = \emptyset$, and taking the first ray coordinate yields the
   generalized arcsine law (`MeasureTheory.thaler_zweimueller_arcsine`, Thaler–Zweimüller 2006,
   Theorem 3.2);
2. specializing to $d = 1$, $\alpha = 1/2$, ray $A^{\mathrm{c}}$, and taking the local-time
   coordinate yields the Darling–Kac half-normal law
   (`MeasureTheory.thaler_zweimueller_darling_kac_half`, Thaler–Zweimüller 2006, Theorem 3.1).

## Main declarations

- `PaperLib.MeasureTheory.TendstoStronglyInDistributionIn`: strong distributional convergence in
  general topological measurable spaces, with continuous projection to `ℝ`
  (`TendstoStronglyInDistributionIn.continuous_comp_real`) and constant base case
  (`tendstoStronglyInDistributionIn_const`).
- `PaperLib.MeasureTheory.DynamicallySeparatesRays`: $d$-ray dynamical separation across a
  reference set $A$, with $d = 1$ (`dynamicallySeparatesRays_fin1`) and $d = 2$
  (`dynamicallySeparatesRays_fin2_of_dynamicallySeparates`) specializations.
- `PaperLib.MeasureTheory.wanderingRate_tendsto_atTop`: divergence $w_N(A) \to \infty$ from
  regular variation of index $1 - \alpha > 0$.
- `PaperLib.MeasureTheory.wanderingRate_eq_self_add_separated_compl` and
  `PaperLib.MeasureTheory.wanderingRate_eq_self_add_separated_two`: exact wandering-rate
  decompositions for $d = 1$ and $d = 2$.
- `PaperLib.MeasureTheory.tendsto_eLpNorm_top_compl_of_hC1` and
  `PaperLib.MeasureTheory.tendsto_eLpNorm_top_right_of_hC1_hC3`: $L^\infty(m|_A)$ renewal
  convergence reductions for the single complement ray and the complementary second ray.
- `PaperLib.MeasureTheory.sera_yano_multiray_joint_limit`: canonical published megatheorem
  (Sera & Yano 2019, Theorem 2.5).
- `PaperLib.MeasureTheory.not_sera_yano_multiray_joint_limit_int_add_one`: standard-Lean-axioms
  hypothesis-sharpness counterexample showing conservativity cannot be dropped.

## References

- Toru Sera and Kouji Yano, "Multiray generalization of the arcsine laws for occupation times of
  infinite ergodic transformations", *Transactions of the American Mathematical Society* 372
  (2019), no. 5, 3191–3209, Theorem 2.5, DOI: `10.1090/tran/7722`, MR3988607, zbMATH `1427.37006`.
- Martin T. Barlow, Jim Pitman, and Marc Yor, "Une extension multidimensionnelle de la loi de
  l'arc sinus", *Séminaire de Probabilités XXIII*, Lecture Notes in Mathematics 1372, Springer,
  Berlin, 1989, pp. 294–314, Theorem 1, DOI: `10.1007/BFb0083980`, MR1022917, zbMATH `0684.60072`.
- Maximilian Thaler and Roland Zweimüller, "Distributional limit theorems in infinite ergodic
  theory", *Probability Theory and Related Fields* 135 (2006), no. 1, 15–52, Theorems 3.1 and 3.2,
  DOI: `10.1007/s00440-005-0454-3`, MR2214150, zbMATH `1092.37004`.
- Jon Aaronson, *An Introduction to Infinite Ergodic Theory*, Mathematical Surveys and
  Monographs 50, American Mathematical Society, Providence, RI, 1997, ISBN `978-0-8218-0494-0`,
  MR1450400, zbMATH `0882.28013`.

- `\label{sec:erg-sera-yano}`: module overview and multiray infinite ergodic framework.
- `\label{def:erg-strong-dist-in}`: `PaperLib.MeasureTheory.TendstoStronglyInDistributionIn`,
  `PaperLib.MeasureTheory.tendstoStronglyInDistributionIn_def`,
  `PaperLib.MeasureTheory.tendstoStronglyInDistributionIn_iff`,
  `PaperLib.MeasureTheory.TendstoStronglyInDistributionIn.continuous_comp_real`,
  `PaperLib.MeasureTheory.tendstoStronglyInDistributionIn_const`.
- `\label{def:erg-sep-rays}`: `PaperLib.MeasureTheory.DynamicallySeparatesRays`,
  `PaperLib.MeasureTheory.dynamicallySeparatesRays_def`,
  `PaperLib.MeasureTheory.dynamicallySeparatesRays_iff`,
  `PaperLib.MeasureTheory.dynamicallySeparatesRays_fin1`,
  `PaperLib.MeasureTheory.dynamicallySeparatesRays_fin2_of_dynamicallySeparates`.
- `\label{prop:erg-sera-yano-renewal-reductions}`:
  `PaperLib.MeasureTheory.wanderingRate_tendsto_atTop`,
  `PaperLib.MeasureTheory.wanderingRate_eq_self_add_separated_compl`,
  `PaperLib.MeasureTheory.wanderingRate_eq_self_add_separated_two`,
  `PaperLib.MeasureTheory.tendsto_eLpNorm_top_compl_of_hC1`,
  `PaperLib.MeasureTheory.tendsto_eLpNorm_top_right_of_hC1_hC3`.
- `\label{thm:erg-sera-yano-multiray}`: `PaperLib.MeasureTheory.sera_yano_multiray_joint_limit`.
- `\label{prop:erg-sera-yano-sharpness}`:
  `PaperLib.MeasureTheory.not_sera_yano_multiray_joint_limit_int_add_one`.
-/

public section

universe u

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Strong Distributional Convergence in General Spaces -/

section StrongDistIn

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace Y] [OpensMeasurableSpace Y]

/-- A sequence of observables $L_N : X \to Y$ into a topological measurable space $Y$ converges
*strongly in distribution* to a Borel probability measure $\mu_{\mathrm{lim}}$ on $Y$ with respect
to a reference measure $m$ on $X$ if $\mu_{\mathrm{lim}}$ is a probability measure, each $L_N$ is
$m$-almost-everywhere measurable, and for every probability measure $m_1 \ll m$ the pushforward
laws $(L_N)_* m_1$ converge weakly to $\mu_{\mathrm{lim}}$ as $N \to \infty$. -/
def TendstoStronglyInDistributionIn (m : Measure X) (L : ℕ → X → Y) (μ_lim : Measure Y) : Prop :=
  ∃ hprob : IsProbabilityMeasure μ_lim,
    (∀ N, AEMeasurable (L N) m) ∧
    ∀ (m₁ : Measure X) [IsProbabilityMeasure m₁], m₁ ≪ m →
      Tendsto (fun N : ℕ ↦ (m₁.map (L N)).toProbabilityMeasure) atTop
        (𝓝 (⟨μ_lim, hprob⟩ : ProbabilityMeasure Y))

/-- Definitional formula for `PaperLib.MeasureTheory.TendstoStronglyInDistributionIn`. -/
lemma tendstoStronglyInDistributionIn_def (m : Measure X) (L : ℕ → X → Y) (μ_lim : Measure Y) :
    TendstoStronglyInDistributionIn m L μ_lim =
      (∃ hprob : IsProbabilityMeasure μ_lim,
        (∀ N, AEMeasurable (L N) m) ∧
        ∀ (m₁ : Measure X) [IsProbabilityMeasure m₁], m₁ ≪ m →
          Tendsto (fun N : ℕ ↦ (m₁.map (L N)).toProbabilityMeasure) atTop
            (𝓝 (⟨μ_lim, hprob⟩ : ProbabilityMeasure Y))) := by rfl

lemma tendstoStronglyInDistributionIn_iff {m : Measure X} {L : ℕ → X → Y} {μ_lim : Measure Y} :
    TendstoStronglyInDistributionIn m L μ_lim ↔
      ∃ hprob : IsProbabilityMeasure μ_lim,
        (∀ N, AEMeasurable (L N) m) ∧
        ∀ (m₁ : Measure X) [IsProbabilityMeasure m₁], m₁ ≪ m →
          Tendsto (fun N : ℕ ↦ (m₁.map (L N)).toProbabilityMeasure) atTop
            (𝓝 (⟨μ_lim, hprob⟩ : ProbabilityMeasure Y)) := by rfl

/-- **Continuous mapping theorem from $Y$ to $\mathbb{R}$**: if $L_N \to \mu_{\mathrm{lim}}$
strongly in distribution in $Y$ and $g : Y \to \mathbb{R}$ is continuous with
$g_* \mu_{\mathrm{lim}} = \mu_{\mathrm{out}}$, then $g \circ L_N \to \mu_{\mathrm{out}}$ strongly
in distribution in $\mathbb{R}$. -/
theorem TendstoStronglyInDistributionIn.continuous_comp_real
    {m : Measure X} {L : ℕ → X → Y} {μ_lim : Measure Y}
    (h : TendstoStronglyInDistributionIn m L μ_lim)
    {g : Y → ℝ} (hg : Continuous g)
    {μ_out : Measure ℝ} [IsProbabilityMeasure μ_out] (hmap : μ_lim.map g = μ_out) :
    TendstoStronglyInDistribution m (fun N x ↦ g (L N x)) μ_out := by
  rcases tendstoStronglyInDistributionIn_iff.mp h with ⟨hprob, hL, htend⟩
  rw [tendstoStronglyInDistribution_iff]
  refine ⟨fun N ↦ hg.measurable.comp_aemeasurable (hL N), fun m₁ _ hm₁ ↦ ?_⟩
  let p_lim : ProbabilityMeasure Y := ⟨μ_lim, hprob⟩
  have hcm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ p_lim (htend m₁ hm₁) hg
  have hlim : p_lim.map g = μ_out.toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    change μ_lim.map g = μ_out
    exact hmap
  rw [hlim] at hcm
  refine hcm.congr fun N ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  exact AEMeasurable.map_map_of_aemeasurable hg.aemeasurable ((hL N).mono_ac hm₁)

/-- Base case under standard Lean axioms: a constant sequence of $Y$-valued observables converges
strongly in distribution to the Dirac mass $\delta_{y_0}$. -/
theorem tendstoStronglyInDistributionIn_const (m : Measure X) (y₀ : Y) :
    TendstoStronglyInDistributionIn m (fun _ _ ↦ y₀) (Measure.dirac y₀) := by
  refine ⟨inferInstance, fun _ ↦ aemeasurable_const, fun m₁ _ _ ↦ ?_⟩
  refine tendsto_const_nhds.congr fun _ ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp [Measure.map_const]

end StrongDistIn

/-! ### 2. Multiray Dynamical Separation -/

section DynamicalSeparationRays

variable {X : Type*}

/-- A reference set $A \subseteq X$ *dynamically separates* a family of $d$ rays
$A^{(0)}, \dots, A^{(d-1)} \subseteq X$ under $\tau : X \to X$ if each ray is disjoint from $A$,
the rays are pairwise disjoint, and every forward orbit moving between two distinct rays
$A^{(i)}$ and $A^{(j)}$ ($i \ne j$) must visit $A$ at some strictly intermediate time. -/
def DynamicallySeparatesRays {d : ℕ} (τ : X → X) (A : Set X) (rays : Fin d → Set X) : Prop :=
  (∀ j : Fin d, Disjoint (rays j) A) ∧
    Pairwise (Disjoint on rays) ∧
    ∀ (x : X) (k l : ℕ) (i j : Fin d), i ≠ j →
      τ^[k] x ∈ rays i → τ^[l] x ∈ rays j →
      ∃ n : ℕ, ((k < n ∧ n < l) ∨ (l < n ∧ n < k)) ∧ τ^[n] x ∈ A

/-- Definitional formula for `PaperLib.MeasureTheory.DynamicallySeparatesRays`. -/
lemma dynamicallySeparatesRays_def {d : ℕ} (τ : X → X) (A : Set X) (rays : Fin d → Set X) :
    DynamicallySeparatesRays τ A rays =
      ((∀ j : Fin d, Disjoint (rays j) A) ∧
        Pairwise (Disjoint on rays) ∧
        ∀ (x : X) (k l : ℕ) (i j : Fin d), i ≠ j →
          τ^[k] x ∈ rays i → τ^[l] x ∈ rays j →
          ∃ n : ℕ, ((k < n ∧ n < l) ∨ (l < n ∧ n < k)) ∧ τ^[n] x ∈ A) := by rfl

lemma dynamicallySeparatesRays_iff {d : ℕ} {τ : X → X} {A : Set X} {rays : Fin d → Set X} :
    DynamicallySeparatesRays τ A rays ↔
      (∀ j : Fin d, Disjoint (rays j) A) ∧
        Pairwise (Disjoint on rays) ∧
        ∀ (x : X) (k l : ℕ) (i j : Fin d), i ≠ j →
          τ^[k] x ∈ rays i → τ^[l] x ∈ rays j →
          ∃ n : ℕ, ((k < n ∧ n < l) ∨ (l < n ∧ n < k)) ∧ τ^[n] x ∈ A := by rfl

/-- Unconditional $1$-ray dynamical separation: every set $A$ dynamically separates the single
complementary ray $A^{\mathrm{c}}$. -/
theorem dynamicallySeparatesRays_fin1 (τ : X → X) (A : Set X) :
    DynamicallySeparatesRays τ A ![Aᶜ] := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun _ _ _ i j hij _ _ ↦ (hij (Subsingleton.elim i j)).elim⟩
  fin_cases j
  exact disjoint_compl_left

/-- Equivalence with two-ray `MeasureTheory.DynamicallySeparates`: if $A$ dynamically separates
$A_-$ and $A_+$, then $A$ dynamically separates the two-ray family `![A_minus, A_plus]`. -/
theorem dynamicallySeparatesRays_fin2_of_dynamicallySeparates {τ : X → X}
    {A A_minus A_plus : Set X} (hsep : DynamicallySeparates τ A A_minus A_plus) :
    DynamicallySeparatesRays τ A ![A_minus, A_plus] := by
  rcases dynamicallySeparates_iff.mp hsep with ⟨hd_mA, hd_Ap, hd_mp, hbet⟩
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun x k l i j hij hi hj ↦ ?_⟩
  · fin_cases j
    · exact hd_mA
    · exact hd_Ap.symm
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd_mp
    · exact hd_mp.symm
    · exact (hij rfl).elim
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hbet x k l hi hj
    · rcases hbet x l k hj hi with ⟨n, hord, hnA⟩
      exact ⟨n, hord.symm, hnA⟩
    · exact (hij rfl).elim

end DynamicalSeparationRays

/-! ### 3. Renewal Decomposition and $L^\infty$ Reduction Helpers Under Standard Lean Axioms -/

section RenewalReductions

variable {X : Type*} [MeasurableSpace X]

private lemma iterate_transferOperator_indicator_ae_bounds {τ : X → X} {m : Measure X}
    [SigmaFinite m] (hmp : MeasurePreserving τ m m) {S : Set X} (hS : MeasurableSet S)
    (hmS : m S ≠ ⊤) (n : ℕ) :
    ∀ᵐ x ∂m, 0 ≤ (transferOperator τ m)^[n] (S.indicator (1 : X → ℝ)) x ∧
      (transferOperator τ m)^[n] (S.indicator (1 : X → ℝ)) x ≤ 1 := by
  have hP := (isTransferOperator_transferOperator_of_sigmaFinite hmp).iterate hmp n
  have hind : Integrable (S.indicator (1 : X → ℝ)) m :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hmS)
  have hnn : 0 ≤ᵐ[m] (transferOperator τ m)^[n] (S.indicator (1 : X → ℝ)) :=
    hP.ae_nonneg hind (Filter.Eventually.of_forall fun x ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hu_int : Integrable ((transferOperator τ m)^[n] (S.indicator (1 : X → ℝ))) m :=
    hP.integrable hind
  let u : X → ℝ := hu_int.aestronglyMeasurable.mk
    ((transferOperator τ m)^[n] (S.indicator (1 : X → ℝ)))
  have hu_meas : Measurable u := hu_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu_ae : (transferOperator τ m)^[n] (S.indicator (1 : X → ℝ)) =ᵐ[m] u :=
    hu_int.aestronglyMeasurable.ae_eq_mk
  have hu_int' : Integrable u m := hu_int.congr hu_ae
  have hle_one_u : ∀ᵐ x ∂m, u x ≤ 1 := by
    have hD_null : ∀ k : ℕ, m (spanningSets m k ∩ {x | 1 < u x}) = 0 := by
      intro k
      let D : Set X := spanningSets m k ∩ {x | 1 < u x}
      have hD_meas : MeasurableSet D :=
        (measurableSet_spanningSets m k).inter (measurableSet_lt measurable_const hu_meas)
      have hD_lt : m D < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_left) (measure_spanningSets_lt_top m k)
      have hint_D : ∫ x in D, u x ∂m ≤ m.real D := by
        have heq1 : ∫ x in D, u x ∂m =
            ∫ x in D, (transferOperator τ m)^[n] (S.indicator (1 : X → ℝ)) x ∂m :=
          setIntegral_congr_ae hD_meas (hu_ae.symm.mono fun _ hx _ ↦ hx)
        rw [heq1, hP.integral_set (hmp.measurable.iterate n) hind hD_meas,
          integral_indicator hS, Measure.restrict_restrict hS]
        simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
        have hsub : S ∩ (τ^[n]) ⁻¹' D ⊆ (τ^[n]) ⁻¹' D := Set.inter_subset_right
        have hpre_lt : m ((τ^[n]) ⁻¹' D) ≠ ⊤ := by
          rw [(hmp.iterate n).measure_preimage hD_meas.nullMeasurableSet]
          exact hD_lt.ne
        have hle : m.real (S ∩ (τ^[n]) ⁻¹' D) ≤ m.real ((τ^[n]) ⁻¹' D) :=
          ENNReal.toReal_mono hpre_lt (measure_mono hsub)
        have hpres : m.real ((τ^[n]) ⁻¹' D) = m.real D := by
          simp only [measureReal_def, (hmp.iterate n).measure_preimage hD_meas.nullMeasurableSet]
        exact hpres ▸ hle
      have hsub_int : IntegrableOn (fun x ↦ u x - 1) D m :=
        hu_int'.integrableOn.sub (integrableOn_const hD_lt.ne)
      have hsub_nn : 0 ≤ᵐ[m.restrict D] fun x ↦ u x - 1 :=
        (ae_restrict_mem hD_meas).mono fun x hx ↦ sub_nonneg.mpr (le_of_lt hx.2)
      have hsub_le : ∫ x in D, (u x - 1) ∂m ≤ 0 := by
        rw [integral_sub hu_int'.integrableOn (integrableOn_const hD_lt.ne), setIntegral_const,
          smul_eq_mul, mul_one]
        linarith
      have hsub_eq0 : ∫ x in D, (u x - 1) ∂m = 0 :=
        le_antisymm hsub_le (integral_nonneg_of_ae hsub_nn)
      have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hsub_eq0
      rw [EventuallyEq, ae_restrict_iff' hD_meas] at hae0
      rw [ae_iff] at hae0
      refine measure_mono_null (fun x hx ↦ ?_) hae0
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, not_imp]
      exact ⟨hx, sub_ne_zero.mpr (ne_of_gt hx.2)⟩
    rw [ae_iff]
    have hcov : {x : X | ¬ u x ≤ 1} = ⋃ k : ℕ, (spanningSets m k ∩ {x | 1 < u x}) := by
      ext x
      simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        have hmem : x ∈ ⋃ k : ℕ, spanningSets m k := by
          rw [iUnion_spanningSets m]; trivial
        rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
        exact ⟨k, hk, hx⟩
      · rintro ⟨_, _, hx⟩
        exact hx
    rw [hcov]
    exact measure_iUnion_null hD_null
  filter_upwards [hnn, hu_ae, hle_one_u] with x h1 h2 h3
  exact ⟨h1, h2.symm ▸ h3⟩

private lemma eLpNorm_top_sum_transfer_firstReturnLayer_lt_top {τ : X → X} {m : Measure X}
    [SigmaFinite m] (hmp : MeasurePreserving τ m m) {A S : Set X} (hA : MeasurableSet A)
    (hS : MeasurableSet S) (hmA : m A ≠ ⊤) (N : ℕ) :
    eLpNorm (fun x ↦ ∑ n ∈ Finset.range N,
      (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) x)
      ∞ (m.restrict A) < ⊤ := by
  have hterm_ae : ∀ n ∈ Finset.range N, ∀ᵐ x ∂m.restrict A,
      0 ≤ (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) x ∧
      (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) x ≤ 1 := by
    intro n _
    have hLn_meas : MeasurableSet (firstReturnLayer τ A n ∩ S) :=
      (measurableSet_firstReturnLayer hmp.measurable hA n).inter hS
    have hLn_fin : m (firstReturnLayer τ A n ∩ S) ≠ ⊤ := by
      have h1 : m (firstReturnLayer τ A n) ≠ ⊤ := by
        rw [measure_firstReturnLayer_eq hmp hA hmA n]
        exact ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)
      exact ne_top_of_le_ne_top h1 (measure_mono Set.inter_subset_left)
    exact ae_restrict_of_ae (iterate_transferOperator_indicator_ae_bounds hmp hLn_meas hLn_fin n)
  have hall := (Filter.eventually_all_finset (Finset.range N)).mpr hterm_ae
  have hle : eLpNorm (fun x ↦ ∑ n ∈ Finset.range N,
      (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) x)
      ∞ (m.restrict A) ≤ ENNReal.ofReal (N : ℝ) := by
    rw [eLpNorm_exponent_top]
    · refine eLpNormEssSup_le_of_ae_bound (C := (N : ℝ)) ?_
      filter_upwards [hall] with x hx
      have hnn : 0 ≤ ∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) x :=
        Finset.sum_nonneg fun n hn ↦ (hx n hn).1
      have hup : ∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) x ≤
          (N : ℝ) := by
        calc ∑ n ∈ Finset.range N,
              (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) x
            ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun n hn ↦ (hx n hn).2
          _ = (N : ℝ) := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hup
    · have hP := isTransferOperator_transferOperator_of_sigmaFinite hmp
      refine Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ ?_
      have hLn_meas : MeasurableSet (firstReturnLayer τ A n ∩ S) :=
        (measurableSet_firstReturnLayer hmp.measurable hA n).inter hS
      have hLn_fin : m (firstReturnLayer τ A n ∩ S) ≠ ⊤ := by
        have h1 : m (firstReturnLayer τ A n) ≠ ⊤ := by
          rw [measure_firstReturnLayer_eq hmp hA hmA n]
          exact ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)
        exact ne_top_of_le_ne_top h1 (measure_mono Set.inter_subset_left)
      have hind : Integrable ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) m :=
        (integrable_indicator_iff hLn_meas).mpr (integrableOn_const hLn_fin)
      exact ((hP.iterate hmp n).integrable hind).aestronglyMeasurable.restrict
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma eLpNorm_top_lt_top_of_tendsto_sub {μ : Measure X} {F : ℕ → X → ℝ} {H : X → ℝ}
    (hF_top : ∀ N, eLpNorm (F N) ∞ μ < ⊤)
    (hlim : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ F N x - H x) ∞ μ) atTop (𝓝 0)) :
    eLpNorm H ∞ μ < ⊤ := by
  have hev : ∀ᶠ N in atTop, eLpNorm (fun x ↦ F N x - H x) ∞ μ < ⊤ :=
    hlim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  rcases hev.exists with ⟨N, hN⟩
  have hH_eq : H = F N + -(fun x ↦ F N x - H x) := by ext x; simp
  rw [hH_eq]
  have hle : eLpNorm (F N + -(fun x ↦ F N x - H x)) ∞ μ ≤
      eLpNorm (F N) ∞ μ + eLpNorm (-(fun x ↦ F N x - H x)) ∞ μ :=
    eLpNorm_add_le le_top
  refine lt_of_le_of_lt hle ?_
  rw [eLpNorm_neg]
  exact ENNReal.add_lt_top.mpr ⟨hF_top N, hN⟩

/-- **Divergence of regularly varying wandering rates**: if $w_N(A) / (N^{1 - \alpha} \psi(N)) \to
1$ with $\alpha < 1$ and $\psi$ measurable and slowly varying, then $w_N(A) \to \infty$ as
$N \to \infty$. -/
theorem wanderingRate_tendsto_atTop {τ : X → X} {m : Measure X} {A : Set X}
    {α : ℝ} (hα1 : α < 1) {ψ : ℝ → ℝ} (hψ_sv : Asymptotics.IsSlowlyVarying ψ)
    (hψ_meas : Measurable ψ)
    (hC2 : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N / ((N : ℝ) ^ (1 - α) * ψ N))
      atTop (𝓝 1)) :
    Tendsto (wanderingRate τ m A) atTop atTop := by
  have hden : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - α) * ψ N) atTop atTop :=
    (hψ_sv.tendsto_rpow_mul_atTop hψ_meas (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto
      (fun N : ℕ ↦ (wanderingRate τ m A N / ((N : ℝ) ^ (1 - α) * ψ N)) *
        ((N : ℝ) ^ (1 - α) * ψ N)) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one hC2 hden
  refine hprod.congr' ?_
  filter_upwards [hden.eventually_gt_atTop (0 : ℝ)] with N hN
  exact div_mul_cancel₀ _ hN.ne'

omit [MeasurableSpace X] in
private lemma firstReturnTime_gt_one_iff {τ : X → X} {A : Set X} {x : X} :
    ((1 : ℕ) : ℕ∞) < firstReturnTime τ A x ↔ τ x ∉ A := by
  have heq1 : firstReturnTime τ A x = ((1 : ℕ) : ℕ∞) ↔ τ x ∈ A := by
    rw [firstReturnTime_eq_nat_iff]
    exact ⟨fun h ↦ by simpa using h.2.1,
      fun hx ↦ ⟨le_rfl, by simpa using hx, fun _ h1 h2 ↦ by omega⟩⟩
  have hge : ((1 : ℕ) : ℕ∞) ≤ firstReturnTime τ A x := by
    simpa using one_le_firstReturnTime τ A x
  constructor
  · intro hlt hmem
    exact (ne_of_lt hlt) (heq1.mpr hmem).symm
  · intro hnot
    exact lt_of_le_of_ne hge fun h ↦ hnot (heq1.mp h.symm)

/-- **One-ray wandering-rate decomposition**: for any measurable set $A$ with $m(A) < \infty$ and
any horizon $N \ge 1$,
$w_N(A) = m(A \cap \tau^{-1}(A)) + w_N(A, A^{\mathrm{c}})$. -/
theorem wanderingRate_eq_self_add_separated_compl {τ : X → X} {m : Measure X} {A : Set X}
    (hmp : MeasurePreserving τ m m) (hA : MeasurableSet A) (hmA : m A ≠ ⊤)
    {N : ℕ} (hN : 1 ≤ N) :
    wanderingRate τ m A N =
      m.real (A ∩ τ ⁻¹' A) + separatedWanderingRate τ m A Aᶜ N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [wanderingRate_def, separatedWanderingRate_def, add_comm 1 M,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have h0A : {x ∈ A | ((0 : ℕ) : ℕ∞) < firstReturnTime τ A x} = A := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    exact lt_of_lt_of_le (by simp) (one_le_firstReturnTime τ A x)
  have h0Ac : {x ∈ A ∩ τ ⁻¹' Aᶜ | ((0 : ℕ) : ℕ∞) < firstReturnTime τ A x} = A ∩ τ ⁻¹' Aᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    exact lt_of_lt_of_le (by simp) (one_le_firstReturnTime τ A x)
  have hA_split : m.real A = m.real (A ∩ τ ⁻¹' A) + m.real (A ∩ τ ⁻¹' Aᶜ) := by
    have hunion : A = (A ∩ τ ⁻¹' A) ∪ (A ∩ τ ⁻¹' Aᶜ) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
      tauto
    have hdisj : Disjoint (A ∩ τ ⁻¹' A) (A ∩ τ ⁻¹' Aᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have h1_lt : m (A ∩ τ ⁻¹' A) ≠ ⊤ :=
      ne_top_of_le_ne_top hmA (measure_mono Set.inter_subset_left)
    have h2_lt : m (A ∩ τ ⁻¹' Aᶜ) ≠ ⊤ :=
      ne_top_of_le_ne_top hmA (measure_mono Set.inter_subset_left)
    conv_lhs => rw [measureReal_def, hunion]
    rw [measure_union hdisj (hA.inter (hmp.measurable hA.compl)),
      ENNReal.toReal_add h1_lt h2_lt, ← measureReal_def, ← measureReal_def]
  have htail : ∀ k : ℕ,
      {x ∈ A | ((k + 1 : ℕ) : ℕ∞) < firstReturnTime τ A x} =
      {x ∈ A ∩ τ ⁻¹' Aᶜ | ((k + 1 : ℕ) : ℕ∞) < firstReturnTime τ A x} := by
    intro k
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
    refine ⟨fun ⟨hxA, hlt⟩ ↦ ⟨⟨hxA, ?_⟩, hlt⟩, fun ⟨⟨hxA, _⟩, hlt⟩ ↦ ⟨hxA, hlt⟩⟩
    have h1lt : ((1 : ℕ) : ℕ∞) < firstReturnTime τ A x :=
      lt_of_le_of_lt (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) hlt
    exact firstReturnTime_gt_one_iff.mp h1lt
  simp_rw [htail]
  rw [h0A, h0Ac, hA_split]
  ring

/-- **Two-ray wandering-rate decomposition**: if $A_-, A, A_+$ form a measurable partition of $X$
with $A$ dynamically separating $A_-$ and $A_+$ and $m(A) < \infty$, then for every $N \ge 1$,
$w_N(A) = m(A \cap \tau^{-1}(A)) + w_N(A, A_-) + w_N(A, A_+)$. -/
theorem wanderingRate_eq_self_add_separated_two {τ : X → X} {m : Measure X}
    {A A_minus A_plus : Set X} (hmp : MeasurePreserving τ m m)
    (hA : MeasurableSet A) (hAp : MeasurableSet A_plus)
    (hmA : m A ≠ ⊤) (hpart : A_minus ∪ A ∪ A_plus = Set.univ)
    (hsep : DynamicallySeparates τ A A_minus A_plus) {N : ℕ} (hN : 1 ≤ N) :
    wanderingRate τ m A N =
      m.real (A ∩ τ ⁻¹' A) + separatedWanderingRate τ m A A_minus N +
        separatedWanderingRate τ m A A_plus N := by
  rw [wanderingRate_eq_self_add_separated_compl hmp hA hmA hN, add_assoc]
  congr 1
  rw [separatedWanderingRate_def, separatedWanderingRate_def, separatedWanderingRate_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hAc_eq : Aᶜ = A_minus ∪ A_plus := by
    rcases dynamicallySeparates_iff.mp hsep with ⟨hd_mA, hd_Ap, _, _⟩
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hxA
      have hx : x ∈ A_minus ∪ A ∪ A_plus := hpart.symm ▸ Set.mem_univ x
      rcases hx with (hm | hA') | hp
      · exact Or.inl hm
      · exact (hxA hA').elim
      · exact Or.inr hp
    · rintro (hm | hp)
      · exact Set.disjoint_left.mp hd_mA hm
      · exact Set.disjoint_right.mp hd_Ap hp
  have hsplit : {x ∈ A ∩ τ ⁻¹' Aᶜ | (n : ℕ∞) < firstReturnTime τ A x} =
      {x ∈ A ∩ τ ⁻¹' A_minus | (n : ℕ∞) < firstReturnTime τ A x} ∪
        {x ∈ A ∩ τ ⁻¹' A_plus | (n : ℕ∞) < firstReturnTime τ A x} := by
    rw [hAc_eq]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union]
    tauto
  have hdisj : Disjoint
      {x ∈ A ∩ τ ⁻¹' A_minus | (n : ℕ∞) < firstReturnTime τ A x}
      {x ∈ A ∩ τ ⁻¹' A_plus | (n : ℕ∞) < firstReturnTime τ A x} := by
    rcases dynamicallySeparates_iff.mp hsep with ⟨_, _, hd_mp, _⟩
    exact Set.disjoint_left.mpr fun x h1 h2 ↦ Set.disjoint_left.mp hd_mp h1.1.2 h2.1.2
  have hm2 : MeasurableSet {x ∈ A ∩ τ ⁻¹' A_plus | (n : ℕ∞) < firstReturnTime τ A x} := by
    have heq : {x ∈ A ∩ τ ⁻¹' A_plus | (n : ℕ∞) < firstReturnTime τ A x} =
        (A ∩ τ ⁻¹' A_plus) ∩ (firstReturnTime τ A) ⁻¹' Set.Ioi (n : ℕ∞) := rfl
    rw [heq]
    exact (hA.inter (hmp.measurable hAp)).inter
      (measurable_firstReturnTime hmp.measurable hA MeasurableSet.of_discrete)
  have h1_lt : m {x ∈ A ∩ τ ⁻¹' A_minus | (n : ℕ∞) < firstReturnTime τ A x} ≠ ⊤ :=
    ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1.1)
  have h2_lt : m {x ∈ A ∩ τ ⁻¹' A_plus | (n : ℕ∞) < firstReturnTime τ A x} ≠ ⊤ :=
    ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1.1)
  rw [measureReal_def, hsplit, measure_union hdisj hm2, ENNReal.toReal_add h1_lt h2_lt,
    ← measureReal_def, ← measureReal_def]

private lemma tendsto_eLpNorm_top_smul_zero {μ : Measure X} {c : ℕ → ℝ} {f : X → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hf : eLpNorm f ∞ μ < ⊤) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ c N * f x) ∞ μ) atTop (𝓝 0) := by
  have heq : ∀ N, eLpNorm (fun x ↦ c N * f x) ∞ μ = ENNReal.ofReal |c N| * eLpNorm f ∞ μ := by
    intro N
    have hsm : (fun x ↦ c N * f x) = c N • f := rfl
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  simp_rw [heq]
  have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal |c N|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hc.abs)
  simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hf.ne)

private lemma tendsto_eLpNorm_top_smul_tendsto_zero {μ : Measure X} {c : ℕ → ℝ} {L : ℝ}
    {g : ℕ → X → ℝ} (hc : Tendsto c atTop (𝓝 L))
    (hg : Tendsto (fun N : ℕ ↦ eLpNorm (g N) ∞ μ) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ c N * g N x) ∞ μ) atTop (𝓝 0) := by
  have heq : ∀ N, eLpNorm (fun x ↦ c N * g N x) ∞ μ = ENNReal.ofReal |c N| * eLpNorm (g N) ∞ μ := by
    intro N
    have hsm : (fun x ↦ c N * g N x) = c N • g N := rfl
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  simp_rw [heq]
  have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal |c N|) atTop (𝓝 (ENNReal.ofReal |L|)) :=
    (ENNReal.continuous_ofReal.tendsto |L|).comp hc.abs
  simpa using ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) hg (Or.inr ENNReal.ofReal_ne_top)

private lemma tendsto_eLpNorm_top_add_zero {μ : Measure X} {f g : ℕ → X → ℝ}
    (hf : Tendsto (fun N : ℕ ↦ eLpNorm (f N) ∞ μ) atTop (𝓝 0))
    (hg : Tendsto (fun N : ℕ ↦ eLpNorm (g N) ∞ μ) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ f N x + g N x) ∞ μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hf.add hg) (fun _ ↦ bot_le) fun N ↦ ?_
  exact eLpNorm_add_le (f := f N) (g := g N) le_top

/-- **$1$-ray $L^\infty(m|_A)$ renewal reduction**: if $w_N(A) \to \infty$ and
$w_N(A)^{-1} \sum_{n < N} \hat{\tau}^n \mathbf{1}_{A_n} \to H$ in $L^\infty(m|_A)$, then the
separated renewal sums on the complementary ray $A^{\mathrm{c}}$ converge to the same limit $H$ in
$L^\infty(m|_A)$. -/
theorem tendsto_eLpNorm_top_compl_of_hC1 {τ : X → X} {m : Measure X} [SigmaFinite m]
    (hmp : MeasurePreserving τ m m) {A : Set X} (hA : MeasurableSet A) (hmA : m A ≠ ⊤)
    {H : X → ℝ}
    (hw_top : Tendsto (wanderingRate τ m A) atTop atTop)
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A Aᶜ N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ Aᶜ).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0) := by
  let S : ℕ → X → ℝ := fun N x ↦ ∑ n ∈ Finset.range N,
    (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x
  let Sc : ℕ → X → ℝ := fun N x ↦ ∑ n ∈ Finset.range N,
    (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ Aᶜ).indicator (1 : X → ℝ)) x
  let w : ℕ → ℝ := wanderingRate τ m A
  let wc : ℕ → ℝ := separatedWanderingRate τ m A Aᶜ
  have hS_eq : ∀ N, S N = fun x ↦ ∑ n ∈ Finset.range N,
      (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ Set.univ).indicator (1 : X → ℝ)) x := by
    intro N; ext x; simp [S]
  have hS_top : ∀ N, eLpNorm (S N) ∞ (m.restrict A) < ⊤ := fun N ↦ by
    rw [hS_eq N]
    exact eLpNorm_top_sum_transfer_firstReturnLayer_lt_top hmp hA MeasurableSet.univ hmA N
  have hH_top : eLpNorm H ∞ (m.restrict A) < ⊤ := by
    refine eLpNorm_top_lt_top_of_tendsto_sub (F := fun N x ↦ (w N)⁻¹ * S N x) (fun N ↦ ?_) hC1
    have hsm : (fun x ↦ (w N)⁻¹ * S N x) = (w N)⁻¹ • S N := rfl
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hS_top N)
  have hwc_ratio : Tendsto (fun N : ℕ ↦ wc N / w N) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 - m.real (A ∩ τ ⁻¹' A) * (w N)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (by simpa using (tendsto_inv_atTop_zero.comp hw_top).const_mul _)
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hw_top.eventually_gt_atTop (0 : ℝ)] with N hN hwpos
    have hdec := wanderingRate_eq_self_add_separated_compl hmp hA hmA hN
    dsimp only [w, wc] at hwpos ⊢
    field_simp [hwpos.ne']
    linarith
  have hr_lim : Tendsto (fun N : ℕ ↦ w N / wc N) atTop (𝓝 1) := by
    have hinv := hwc_ratio.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun N ↦ inv_div (wc N) (w N)
  have hwc_top : Tendsto wc atTop atTop := by
    have hprod : Tendsto (fun N : ℕ ↦ (wc N / w N) * w N) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hwc_ratio hw_top
    refine hprod.congr' ?_
    filter_upwards [hw_top.eventually_gt_atTop (0 : ℝ)] with N hwpos
    exact div_mul_cancel₀ _ hwpos.ne'
  have hSc_eq_ae : ∀ N ≥ 1, Sc N =ᵐ[m.restrict A] fun x ↦ S N x - A.indicator (1 : X → ℝ) x := by
    intro N hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only [S, Sc]
    rw [add_comm 1 M, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : firstReturnLayer τ A 0 ∩ Aᶜ = ∅ := by
      rw [firstReturnLayer_zero]; exact Set.inter_compl_self A
    have htail : ∀ k : ℕ, firstReturnLayer τ A (k + 1) ∩ Aᶜ = firstReturnLayer τ A (k + 1) := by
      intro k
      refine Set.inter_eq_left.mpr ?_
      rw [firstReturnLayer_succ]
      exact fun _ hx ↦ hx.1
    rw [h0]
    simp_rw [htail]
    simp only [firstReturnLayer_zero, Function.iterate_zero, id_eq, Set.indicator_empty, add_zero]
    ring
  have h1A_top : eLpNorm (A.indicator (1 : X → ℝ)) ∞ (m.restrict A) < ⊤ := by
    rw [eLpNorm_exponent_top]
    · refine lt_of_le_of_lt
        (eLpNormEssSup_le_of_ae_bound (C := 1) (Filter.Eventually.of_forall fun x ↦ ?_))
        ENNReal.ofReal_lt_top
      by_cases hx : x ∈ A <;> simp [hx]
    · exact (measurable_const.indicator hA).aestronglyMeasurable
  have hterm1 : Tendsto (fun N : ℕ ↦ eLpNorm
      (fun x ↦ (w N / wc N) * ((w N)⁻¹ * S N x - H x)) ∞ (m.restrict A)) atTop (𝓝 0) :=
    tendsto_eLpNorm_top_smul_tendsto_zero hr_lim hC1
  have hterm2 : Tendsto (fun N : ℕ ↦ eLpNorm
      (fun x ↦ (w N / wc N - 1) * H x) ∞ (m.restrict A)) atTop (𝓝 0) :=
    tendsto_eLpNorm_top_smul_zero (by simpa using hr_lim.sub_const 1) hH_top
  have hterm3 : Tendsto (fun N : ℕ ↦ eLpNorm
      (fun x ↦ (-(wc N)⁻¹) * A.indicator (1 : X → ℝ) x) ∞ (m.restrict A)) atTop (𝓝 0) :=
    tendsto_eLpNorm_top_smul_zero (by simpa using (tendsto_inv_atTop_zero.comp hwc_top).neg) h1A_top
  have hsum12 := tendsto_eLpNorm_top_add_zero hterm1 hterm2
  have hsum123 := tendsto_eLpNorm_top_add_zero hsum12 hterm3
  refine hsum123.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hw_top.eventually_gt_atTop (0 : ℝ),
    hwc_top.eventually_gt_atTop (0 : ℝ)] with N hN hwpos hwcpos
  refine eLpNorm_congr_ae ?_
  filter_upwards [hSc_eq_ae N hN] with x hx
  have hw_ne : w N ≠ 0 := hwpos.ne'
  change _ = (wc N)⁻¹ * Sc N x - H x
  rw [hx]
  field_simp [hw_ne, hwcpos.ne']
  ring

/-- **Two-ray complementary $L^\infty(m|_A)$ renewal reduction**: under the two-ray dynamical
separation hypotheses of Thaler–Zweimüller (with renewal convergence $H$ for $A$ and $H_-$ for
$A_-$ and weight ratio $w_N(A, A_-) / w_N(A) \to \beta \in (0, 1)$), the complementary ray $A_+$
automatically satisfies $L^\infty(m|_A)$ renewal convergence to
$H_+(x) = (1 - \beta)^{-1}(H(x) - \beta H_-(x))$. -/
theorem tendsto_eLpNorm_top_right_of_hC1_hC3 {τ : X → X} {m : Measure X} [SigmaFinite m]
    (hmp : MeasurePreserving τ m m) {A A_minus A_plus : Set X}
    (hA : MeasurableSet A) (hAm : MeasurableSet A_minus) (hAp : MeasurableSet A_plus)
    (hmA : m A ≠ ⊤) (hpart : A_minus ∪ A ∪ A_plus = Set.univ)
    (hsep : DynamicallySeparates τ A A_minus A_plus)
    {H H_minus : X → ℝ}
    (hw_top : Tendsto (wanderingRate τ m A) atTop atTop)
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0))
    (hC3 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A A_minus N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ A_minus).indicator (1 : X → ℝ)) x) -
        H_minus x) ∞ (m.restrict A)) atTop (𝓝 0))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC4 : Tendsto (fun N : ℕ ↦ separatedWanderingRate τ m A A_minus N / wanderingRate τ m A N)
      atTop (𝓝 β)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A A_plus N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ A_plus).indicator (1 : X → ℝ)) x) -
        (1 - β)⁻¹ * (H x - β * H_minus x)) ∞ (m.restrict A)) atTop (𝓝 0) := by
  let S : ℕ → X → ℝ := fun N x ↦ ∑ n ∈ Finset.range N,
    (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x
  let Sm : ℕ → X → ℝ := fun N x ↦ ∑ n ∈ Finset.range N,
    (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ A_minus).indicator (1 : X → ℝ)) x
  let Sp : ℕ → X → ℝ := fun N x ↦ ∑ n ∈ Finset.range N,
    (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ A_plus).indicator (1 : X → ℝ)) x
  let w : ℕ → ℝ := wanderingRate τ m A
  let wm : ℕ → ℝ := separatedWanderingRate τ m A A_minus
  let wp : ℕ → ℝ := separatedWanderingRate τ m A A_plus
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hS_eq : ∀ N, S N = fun x ↦ ∑ n ∈ Finset.range N,
      (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ Set.univ).indicator (1 : X → ℝ)) x := by
    intro N; ext x; simp [S]
  have hS_top : ∀ N, eLpNorm (S N) ∞ (m.restrict A) < ⊤ := fun N ↦ by
    rw [hS_eq N]
    exact eLpNorm_top_sum_transfer_firstReturnLayer_lt_top hmp hA MeasurableSet.univ hmA N
  have hSm_top : ∀ N, eLpNorm (Sm N) ∞ (m.restrict A) < ⊤ := fun N ↦
    eLpNorm_top_sum_transfer_firstReturnLayer_lt_top hmp hA hAm hmA N
  have hH_top : eLpNorm H ∞ (m.restrict A) < ⊤ := by
    refine eLpNorm_top_lt_top_of_tendsto_sub (F := fun N x ↦ (w N)⁻¹ * S N x) (fun N ↦ ?_) hC1
    have hsm : (fun x ↦ (w N)⁻¹ * S N x) = (w N)⁻¹ • S N := rfl
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hS_top N)
  have hHm_top : eLpNorm H_minus ∞ (m.restrict A) < ⊤ := by
    refine eLpNorm_top_lt_top_of_tendsto_sub (F := fun N x ↦ (wm N)⁻¹ * Sm N x) (fun N ↦ ?_) hC3
    have hsm : (fun x ↦ (wm N)⁻¹ * Sm N x) = (wm N)⁻¹ • Sm N := rfl
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hSm_top N)
  have hwp_ratio : Tendsto (fun N : ℕ ↦ wp N / w N) atTop (𝓝 (1 - β)) := by
    have hlim : Tendsto
        (fun N : ℕ ↦ 1 - m.real (A ∩ τ ⁻¹' A) * (w N)⁻¹ - wm N / w N) atTop (𝓝 (1 - 0 - β)) :=
      (tendsto_const_nhds.sub
        (by simpa using (tendsto_inv_atTop_zero.comp hw_top).const_mul _)).sub hC4
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hw_top.eventually_gt_atTop (0 : ℝ)] with N hN hwpos
    have hdec := wanderingRate_eq_self_add_separated_two hmp hA hAp hmA hpart hsep hN
    dsimp only [w, wm, wp] at hwpos ⊢
    field_simp [hwpos.ne']
    linarith
  have hr_lim : Tendsto (fun N : ℕ ↦ w N / wp N) atTop (𝓝 (1 - β)⁻¹) := by
    have hinv := hwp_ratio.inv₀ h1β.ne'
    exact hinv.congr fun N ↦ inv_div (wp N) (w N)
  have hq_lim : Tendsto (fun N : ℕ ↦ wm N / wp N) atTop (𝓝 (β * (1 - β)⁻¹)) := by
    have hmul := hC4.mul hr_lim
    refine hmul.congr' ?_
    filter_upwards [hw_top.eventually_gt_atTop (0 : ℝ)] with N hwpos
    dsimp only [w, wm, wp] at hwpos ⊢
    field_simp [hwpos.ne']
  have hwm_top : Tendsto wm atTop atTop := by
    have hprod : Tendsto (fun N : ℕ ↦ (wm N / w N) * w N) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop hβ0 hC4 hw_top
    refine hprod.congr' ?_
    filter_upwards [hw_top.eventually_gt_atTop (0 : ℝ)] with N hwpos
    exact div_mul_cancel₀ _ hwpos.ne'
  have hwp_top : Tendsto wp atTop atTop := by
    have hprod : Tendsto (fun N : ℕ ↦ (wp N / w N) * w N) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop h1β hwp_ratio hw_top
    refine hprod.congr' ?_
    filter_upwards [hw_top.eventually_gt_atTop (0 : ℝ)] with N hwpos
    exact div_mul_cancel₀ _ hwpos.ne'
  have hSp_eq_ae : ∀ N ≥ 1,
      Sp N =ᵐ[m.restrict A] fun x ↦ S N x - Sm N x - A.indicator (1 : X → ℝ) x := by
    intro N hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hP := isTransferOperator_transferOperator_of_sigmaFinite hmp
    rcases dynamicallySeparates_iff.mp hsep with ⟨hd_mA, hd_Ap, hd_mp, _⟩
    have hstep : ∀ k : ℕ,
        (transferOperator τ m)^[k + 1] ((firstReturnLayer τ A (k + 1)).indicator (1 : X → ℝ)) =ᵐ[m]
          (transferOperator τ m)^[k + 1]
            ((firstReturnLayer τ A (k + 1) ∩ A_minus).indicator (1 : X → ℝ)) +
          (transferOperator τ m)^[k + 1]
            ((firstReturnLayer τ A (k + 1) ∩ A_plus).indicator (1 : X → ℝ)) := by
      intro k
      have hLn_meas : MeasurableSet (firstReturnLayer τ A (k + 1)) :=
        measurableSet_firstReturnLayer hmp.measurable hA (k + 1)
      have hLn_fin : m (firstReturnLayer τ A (k + 1)) ≠ ⊤ := by
        rw [measure_firstReturnLayer_eq hmp hA hmA (k + 1)]
        exact ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)
      have hm1 : Integrable ((firstReturnLayer τ A (k + 1) ∩ A_minus).indicator (1 : X → ℝ)) m :=
        (integrable_indicator_iff (hLn_meas.inter hAm)).mpr
          (integrableOn_const (ne_top_of_le_ne_top hLn_fin (measure_mono Set.inter_subset_left)))
      have hm2 : Integrable ((firstReturnLayer τ A (k + 1) ∩ A_plus).indicator (1 : X → ℝ)) m :=
        (integrable_indicator_iff (hLn_meas.inter hAp)).mpr
          (integrableOn_const (ne_top_of_le_ne_top hLn_fin (measure_mono Set.inter_subset_left)))
      have hind_eq : (firstReturnLayer τ A (k + 1)).indicator (1 : X → ℝ) =
          (firstReturnLayer τ A (k + 1) ∩ A_minus).indicator (1 : X → ℝ) +
            (firstReturnLayer τ A (k + 1) ∩ A_plus).indicator (1 : X → ℝ) := by
        ext x
        simp only [Pi.add_apply]
        by_cases hxL : x ∈ firstReturnLayer τ A (k + 1)
        · have hxNotA : x ∉ A := by rw [firstReturnLayer_succ] at hxL; exact hxL.1
          have hxU : x ∈ A_minus ∪ A ∪ A_plus := hpart.symm ▸ Set.mem_univ x
          rcases hxU with (hxm | hxA) | hxp
          · have hxp : x ∉ A_plus := Set.disjoint_left.mp hd_mp hxm
            simp only [Set.indicator, Set.mem_inter_iff, hxL, hxm, hxp, and_true, and_false,
              ite_true, ite_false, add_zero]
          · exact (hxNotA hxA).elim
          · have hxm : x ∉ A_minus := Set.disjoint_right.mp hd_mp hxp
            simp only [Set.indicator, Set.mem_inter_iff, hxL, hxm, hxp, and_true, and_false,
              ite_true, ite_false, zero_add]
        · simp only [Set.indicator, Set.mem_inter_iff, hxL, false_and, ite_false, add_zero]
      rw [hind_eq]
      exact (hP.iterate hmp (k + 1)).ae_add (hmp.measurable.iterate (k + 1)) hm1 hm2
    have hall := (Filter.eventually_all_finset (Finset.range M)).mpr
      fun k _ ↦ ae_restrict_of_ae (s := A) (hstep k)
    filter_upwards [hall] with x hx
    dsimp only [S, Sm, Sp]
    rw [add_comm 1 M, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have h0m : firstReturnLayer τ A 0 ∩ A_minus = ∅ := by
      rw [firstReturnLayer_zero]; exact Set.disjoint_iff_inter_eq_empty.mp hd_mA.symm
    have h0p : firstReturnLayer τ A 0 ∩ A_plus = ∅ := by
      rw [firstReturnLayer_zero]; exact Set.disjoint_iff_inter_eq_empty.mp hd_Ap
    rw [h0m, h0p]
    simp only [firstReturnLayer_zero, Function.iterate_zero, id_eq, Set.indicator_empty, add_zero]
    have hsum_eq : ∑ k ∈ Finset.range M,
        (transferOperator τ m)^[k + 1] ((firstReturnLayer τ A (k + 1)).indicator (1 : X → ℝ)) x =
        (∑ k ∈ Finset.range M, (transferOperator τ m)^[k + 1]
          ((firstReturnLayer τ A (k + 1) ∩ A_minus).indicator (1 : X → ℝ)) x) +
        (∑ k ∈ Finset.range M, (transferOperator τ m)^[k + 1]
          ((firstReturnLayer τ A (k + 1) ∩ A_plus).indicator (1 : X → ℝ)) x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ hx k hk
    linarith
  have h1A_top : eLpNorm (A.indicator (1 : X → ℝ)) ∞ (m.restrict A) < ⊤ := by
    rw [eLpNorm_exponent_top]
    · refine lt_of_le_of_lt
        (eLpNormEssSup_le_of_ae_bound (C := 1) (Filter.Eventually.of_forall fun x ↦ ?_))
        ENNReal.ofReal_lt_top
      by_cases hx : x ∈ A <;> simp [hx]
    · exact (measurable_const.indicator hA).aestronglyMeasurable
  have ht1 : Tendsto (fun N : ℕ ↦ eLpNorm
      (fun x ↦ (w N / wp N) * ((w N)⁻¹ * S N x - H x)) ∞ (m.restrict A)) atTop (𝓝 0) :=
    tendsto_eLpNorm_top_smul_tendsto_zero hr_lim hC1
  have ht2 : Tendsto (fun N : ℕ ↦ eLpNorm
      (fun x ↦ (-(wm N / wp N)) * ((wm N)⁻¹ * Sm N x - H_minus x)) ∞ (m.restrict A)) atTop (𝓝 0) :=
    tendsto_eLpNorm_top_smul_tendsto_zero hq_lim.neg hC3
  have ht3 : Tendsto (fun N : ℕ ↦ eLpNorm
      (fun x ↦ (w N / wp N - (1 - β)⁻¹) * H x) ∞ (m.restrict A)) atTop (𝓝 0) :=
    tendsto_eLpNorm_top_smul_zero (by simpa using hr_lim.sub_const (1 - β)⁻¹) hH_top
  have ht4 : Tendsto (fun N : ℕ ↦ eLpNorm
      (fun x ↦ (-(wm N / wp N - β * (1 - β)⁻¹)) * H_minus x) ∞ (m.restrict A)) atTop (𝓝 0) :=
    tendsto_eLpNorm_top_smul_zero (by simpa using (hq_lim.sub_const (β * (1 - β)⁻¹)).neg) hHm_top
  have ht5 : Tendsto (fun N : ℕ ↦ eLpNorm
      (fun x ↦ (-(wp N)⁻¹) * A.indicator (1 : X → ℝ) x) ∞ (m.restrict A)) atTop (𝓝 0) :=
    tendsto_eLpNorm_top_smul_zero (by simpa using (tendsto_inv_atTop_zero.comp hwp_top).neg) h1A_top
  have h12 := tendsto_eLpNorm_top_add_zero ht1 ht2
  have h123 := tendsto_eLpNorm_top_add_zero h12 ht3
  have h1234 := tendsto_eLpNorm_top_add_zero h123 ht4
  have h12345 := tendsto_eLpNorm_top_add_zero h1234 ht5
  refine h12345.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hw_top.eventually_gt_atTop (0 : ℝ),
    hwm_top.eventually_gt_atTop (0 : ℝ), hwp_top.eventually_gt_atTop (0 : ℝ)] with
    N hN hwpos hwmpos hwppos
  refine eLpNorm_congr_ae ?_
  filter_upwards [hSp_eq_ae N hN] with x hx
  have hw_ne : w N ≠ 0 := hwpos.ne'
  change _ = (wp N)⁻¹ * Sp N x - (1 - β)⁻¹ * (H x - β * H_minus x)
  rw [hx]
  field_simp [hw_ne, hwmpos.ne', hwppos.ne', h1β.ne']
  ring

end RenewalReductions

/-! ### 4. Sera–Yano Multiray Joint Arcsine–Darling–Kac Theorem -/

section SeraYanoMultirayTheorem

/-- **Sera–Yano Multiray Joint Arcsine–Darling–Kac Theorem** (Toru Sera and Kouji Yano,
"Multiray generalization of the arcsine laws for occupation times of infinite ergodic
transformations", *Transactions of the American Mathematical Society* 372 (2019), no. 5,
3191–3209, Theorem 2.5, DOI: `10.1090/tran/7722`, MR3988607, zbMATH `1427.37006`; see also
Martin T. Barlow, Jim Pitman, and Marc Yor, *Séminaire de Probabilités XXIII*, Lecture Notes in
Mathematics 1372, Springer, 1989, pp. 294–314, Theorem 1, DOI: `10.1007/BFb0083980`, MR1022917,
zbMATH `0684.60072`).

Let $(X, \mathcal{B}, m)$ be an infinite $\sigma$-finite measure space ($m(X) = \infty$) and let
$\tau : X \to X$ be a conservative ergodic measure-preserving transformation. Suppose $d \ge 1$ and
$X = A \cup \bigcup_{j=0}^{d-1} A^{(j)}$ is a measurable partition with $0 < m(A) < \infty$ and
$m(A^{(j)}) = \infty$ such that $A$ dynamically separates the rays $A^{(0)}, \dots, A^{(d-1)}$.
Suppose there exist a uniformly sweeping observable $H : X \to \mathbb{R}$ on $A$, measurable
ray-wise renewal limits $H_j : X \to \mathbb{R}$, a return index $\alpha \in (0, 1)$, a measurable
slowly varying function $\psi : \mathbb{R} \to \mathbb{R}$, and strictly positive ray weights
$\beta_0, \dots, \beta_{d-1} > 0$ with $\sum_{j=0}^{d-1} \beta_j = 1$ such that:
1. $w_N(A)^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n \mathbf{1}_{A_n} \to H$ in $L^\infty(m|_A)$;
2. $w_N(A) / (N^{1 - \alpha} \psi(N)) \to 1$ as $N \to \infty$;
3. for every $j \in \mathrm{Fin}\,d$,
   $w_N(A, A^{(j)})^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n \mathbf{1}_{A_n \cap A^{(j)}} \to H_j$ in
   $L^\infty(m|_A)$;
4. for every $j \in \mathrm{Fin}\,d$, $w_N(A, A^{(j)}) / w_N(A) \to \beta_j$ as $N \to \infty$.

Then for every measurable family $B^{(j)} \subseteq X$ with $m(B^{(j)} \triangle A^{(j)}) < \infty$
and every measurable set $E \subseteq X$ with $m(E) < \infty$, there exists a Sera–Yano joint law
$\nu$ (`PaperLib.ProbabilityTheory.IsSeraYanoJointLaw α β ν`) such that the joint vector of ray
occupation fractions and Darling–Kac normalized occupation sums of $E$ (with return sequence
$\widehat{a}_N = (\Gamma(1 + \alpha)\,\Gamma(2 - \alpha))^{-1} N / w_N(A)$) converges strongly in
distribution with respect to $m$ to $((v, y) \mapsto (v, m(E)\,y))_* \nu$. -/
megatheorem sera_yano_multiray_joint_limit
    {X : Type u} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    (hm_inf : m Set.univ = ⊤)
    {τ : X → X} (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m) (herg : Ergodic τ m)
    {d : ℕ} (hd : 0 < d)
    {A : Set X} {rays : Fin d → Set X}
    (hA : MeasurableSet A) (hrays : ∀ j : Fin d, MeasurableSet (rays j))
    (hmA_pos : 0 < m A) (hmA_lt : m A < ⊤)
    (hm_rays : ∀ j : Fin d, m (rays j) = ⊤)
    (hpart : A ∪ ⋃ j : Fin d, rays j = Set.univ)
    (hsep : DynamicallySeparatesRays τ A rays)
    {H : X → ℝ} {H_ray : Fin d → X → ℝ}
    (hH_sweep : IsUniformlySweeping τ m A H)
    (hH_ray_meas : ∀ j : Fin d, Measurable (H_ray j))
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ψ : ℝ → ℝ} (hψ_sv : Asymptotics.IsSlowlyVarying ψ) (hψ_meas : Measurable ψ)
    (hC2 : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N / ((N : ℝ) ^ (1 - α) * ψ N))
      atTop (𝓝 1))
    (hC3 : ∀ j : Fin d, Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A (rays j) N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ rays j).indicator (1 : X → ℝ)) x) -
        H_ray j x) ∞ (m.restrict A)) atTop (𝓝 0))
    {β : Fin d → ℝ} (hβ_pos : ∀ j : Fin d, 0 < β j) (hβ_sum : ∑ j : Fin d, β j = 1)
    (hC4 : ∀ j : Fin d, Tendsto (fun N : ℕ ↦
      separatedWanderingRate τ m A (rays j) N / wanderingRate τ m A N) atTop (𝓝 (β j)))
    {B : Fin d → Set X} (hB : ∀ j : Fin d, MeasurableSet (B j))
    (hB_diff : ∀ j : Fin d, m (symmDiff (B j) (rays j)) < ⊤)
    {E : Set X} (hE : MeasurableSet E) (hmE_lt : m E < ⊤) :
    ∃ ν : Measure ((Fin d → ℝ) × ℝ),
      PaperLib.ProbabilityTheory.IsSeraYanoJointLaw α β ν ∧
      TendstoStronglyInDistributionIn m
        (fun N x ↦
          (fun j : Fin d ↦
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (B j).indicator (1 : X → ℝ) (τ^[n] x),
           ((Real.Gamma (1 + α) * Real.Gamma (2 - α))⁻¹ *
              ((N : ℝ) / wanderingRate τ m A N))⁻¹ *
              ∑ n ∈ Finset.range N, E.indicator (1 : X → ℝ) (τ^[n] x)))
        (ν.map (fun p : (Fin d → ℝ) × ℝ ↦ (p.1, m.real E * p.2)))

end SeraYanoMultirayTheorem

/-! ### 5. Hypothesis-Sharpness Counterexample Under Standard Lean Axioms -/

section SharpnessCounterexample

/-- **Sharpness of conservativity for `sera_yano_multiray_joint_limit`**: on the dissipative
infinite $\sigma$-finite measure-preserving system $(\mathbb{Z}, \mathrm{count}, \cdot + 1)$ with
two rays $A^{(0)} = \{y < 0\}$ and $A^{(1)} = \{y > 0\}$ dynamically separated by $A = \{0\}$, no
Sera–Yano joint law $\nu$ with $\alpha \in (0, 1)$ and $\beta = (\beta_0, 1 - \beta_0)$
($\beta_0 \in (0, 1)$) can be the strong distributional limit of the occupation-time vector. -/
theorem not_sera_yano_multiray_joint_limit_int_add_one
    {α β₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β₀) (hβ1 : β₀ < 1)
    (ν : Measure ((Fin 2 → ℝ) × ℝ))
    (hν : PaperLib.ProbabilityTheory.IsSeraYanoJointLaw α ![β₀, 1 - β₀] ν) :
    ¬ TendstoStronglyInDistributionIn (Measure.count : Measure ℤ)
      (fun N x ↦
        (fun j : Fin 2 ↦
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
            (![{y : ℤ | y < 0}, {y : ℤ | 0 < y}] j).indicator (1 : ℤ → ℝ)
              (((· + 1 : ℤ → ℤ)^[n]) x),
         (0 : ℝ)))
      (ν.map (fun p : (Fin 2 → ℝ) × ℝ ↦ (p.1, (0 : ℝ) * p.2))) := by
  intro hlim
  have hproj_cont : Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) :=
    (continuous_apply (0 : Fin 2)).comp continuous_fst
  have hscale_meas : Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ (p.1, (0 : ℝ) * p.2)) :=
    measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hmap_eq : (ν.map (fun p : (Fin 2 → ℝ) × ℝ ↦ (p.1, (0 : ℝ) * p.2))).map
      (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) =
      ProbabilityTheory.generalizedArcsineMeasure α ((1 - β₀) / β₀) := by
    rw [Measure.map_map hproj_cont.measurable hscale_meas]
    exact hν.map_fst_zero_eq_generalizedArcsineMeasure hα0 hα1 hβ0 hβ1
  let inst_arc : IsProbabilityMeasure
      (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β₀) / β₀)) :=
    ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1
      (div_pos (sub_pos.mpr hβ1) hβ0)
  have h1d := @TendstoStronglyInDistributionIn.continuous_comp_real _ _ _ _ _ _ _ _ _
    hlim (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) hproj_cont
    (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β₀) / β₀)) inst_arc hmap_eq
  let m₁ : Measure ℤ := Measure.dirac (0 : ℤ)
  have hm₁_ac : m₁ ≪ (Measure.count : Measure ℤ) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    by_cases h0 : (0 : ℤ) ∈ s
    · have hle : (1 : ℝ≥0∞) ≤ (Measure.count : Measure ℤ) s := by
        rw [← Measure.count_singleton (0 : ℤ)]
        exact measure_mono (Set.singleton_subset_iff.mpr h0)
      rw [hs] at hle
      exact False.elim (by norm_num at hle)
    · simp [m₁, h0]
  have ht_arc := (@tendstoStronglyInDistribution_iff ℤ _ (Measure.count : Measure ℤ) _
    (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β₀) / β₀)) inst_arc).mp h1d |>.2
    m₁ hm₁_ac
  have hiter0 : ∀ (n : ℕ) (x : ℤ), ((· + 1 : ℤ → ℤ)^[n]) x = x + (n : ℤ) := by
    intro n x
    induction n generalizing x with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply, ih]; omega
  have hL_meas : ∀ N : ℕ, Measurable (fun x : ℤ ↦ (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.range N,
        (![{y : ℤ | y < 0}, {y : ℤ | 0 < y}] (0 : Fin 2)).indicator (1 : ℤ → ℝ)
          (((· + 1 : ℤ → ℤ)^[n]) x)) :=
    fun _ ↦ measurable_of_countable _
  have ht_dirac : Tendsto (fun N : ℕ ↦
      (m₁.map (fun x : ℤ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N,
          (![{y : ℤ | y < 0}, {y : ℤ | 0 < y}] (0 : Fin 2)).indicator (1 : ℤ → ℝ)
            (((· + 1 : ℤ → ℤ)^[n]) x))).toProbabilityMeasure)
      atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, m₁]
    rw [Measure.map_dirac' (hL_meas N) 0]
    have hsum0 : ∑ n ∈ Finset.range N,
        (![{y : ℤ | y < 0}, {y : ℤ | 0 < y}] (0 : Fin 2)).indicator (1 : ℤ → ℝ)
          (((· + 1 : ℤ → ℤ)^[n]) 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ Set.indicator_of_notMem ?_ _
      simp only [Matrix.cons_val_zero, hiter0, zero_add, Set.mem_ofPred_eq, not_lt]
      exact Int.natCast_nonneg n
    rw [hsum0, mul_zero]
  have heq_prob : (Measure.dirac (0 : ℝ)).toProbabilityMeasure =
      (@Measure.toProbabilityMeasure ℝ _
        (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β₀) / β₀)) inst_arc) :=
    tendsto_nhds_unique ht_dirac ht_arc
  have heq_meas : Measure.dirac (0 : ℝ) =
      ProbabilityTheory.generalizedArcsineMeasure α ((1 - β₀) / β₀) := by
    simpa using congrArg ProbabilityMeasure.toMeasure heq_prob
  have hzero : Measure.dirac (0 : ℝ) ({0} : Set ℝ) = 0 := by
    rw [heq_meas, ProbabilityTheory.generalizedArcsineMeasure_def]
    simp [withDensity_apply _ (MeasurableSet.singleton (0 : ℝ))]
  simp at hzero

end SharpnessCounterexample

end PaperLib.MeasureTheory
