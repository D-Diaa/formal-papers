module

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Data.EReal.Operations

/-!
# Large Deviation Principles for Mixture Measures

This module formalizes Biggins's large deviation theorem for mixture distributions and joint
measure-kernel composition products in Lean with standard axioms:

1. **Additive mixture rate function (`mixtureRate`)**: for a marginal rate function
   $I_1 \colon \Theta \to [0, \infty]$ and conditional rate family
   $I_2 \colon \Theta \to Y \to [0, \infty]$, we define
   $I_{\mathrm{mix}}(\theta, y) := I_1(\theta) + I_2(\theta, y)$ together with `@[simp, grind =]`
   evaluation, marginal lower bounds, zero-locus characterization, fiber infimum collapse when
   $I_2(\theta, \cdot)$ has a zero, joint lower semicontinuity (`lowerSemicontinuous_mixtureRate`),
   and goodness when $Y$ is compact (`isGoodRateFunction_mixtureRate_of_compactSpace`).
2. **Marginal exponential tightness on product spaces (`isExponentiallyTight_of_fst_of_snd`)**:
   exponential tightness of both coordinate projections on Hausdorff spaces implies exponential
   tightness of the joint family on $\Theta \times Y$.
3. **Latent-space mixture weak and full LDPs (`hasWeakLDP_map_compProd`,
   `hasLDP_map_compProd_of_isExponentiallyTight`)**: given latent probability spaces
   $(\Omega_i, Q_i)$, measurable parameter maps $\pi_i \colon \Omega_i \to \Theta$ into a
   first-countable regular space $\Theta$, and Markov kernels $K_i$ from $\Omega_i$ to a regular
   space $Y$, if the marginal laws $(Q_i)_{*} \pi_i$ satisfy an LDP with rate $I_1$ along a
   countably generated filter $l$ and the conditional laws $K_{u_n}(\omega_n)$ satisfy sequential
   LDPs with rate $I_2(\theta)$ whenever $u_n \to l$ and $\pi_{u_n}(\omega_n) \to \theta$, then
   `mixtureRate I₁ I₂` is automatically lower semicontinuous
   (`lowerSemicontinuous_mixtureRate_of_hasLDP`) and the pushed-forward composition products
   $(Q_i \otimes_m K_i)_{*} (\pi_i \times \mathrm{id})$ satisfy `HasWeakLDP` with rate
   `mixtureRate I₁ I₂` (upgrading to `HasLDP` and `IsGoodRateFunction` under exponential
   tightness).
4. **Direct and support-restricted `Measure.compProd` corollaries (`hasWeakLDP_compProd`,
   `hasLDP_compProd_of_isExponentiallyTight`, `hasWeakLDP_compProd_of_support`,
   `hasLDP_compProd_of_support`, `hasLDP_snd_compProd`)**: specialization to
   $P_i \otimes_m \kappa_i$ on $\Theta \times Y$, restriction of sequential conditional LDPs to
   measurable support sets $S_i \subseteq \Theta$ with $P_i(S_i^c) = 0$ eventually along $l$, and
   contraction to the second marginal mixture $(P_i \otimes_m \kappa_i)_{*} \mathrm{snd}$.
5. **Convergent Dirac LDP and concrete witnesses on $\mathbb{R} \times \mathbb{R}$**:
   `hasLDP_dirac_of_tendsto`, the positive continuous-shift mixture witness
   `hasLDP_compProd_dirac_real`, and sharpness witnesses
   `not_hasWeakLDP_compProd_pointwise_dirac_real` and
   `not_lowerSemicontinuous_mixtureRate_pointwise_real` showing that merely pointwise conditional
   LDPs (without sequential convergence $\theta_n \to \theta$) can violate both lower
   semicontinuity of `mixtureRate` and the mixture LDP.

## Main declarations

- `ProbabilityTheory.mixtureRate`, `ProbabilityTheory.mixtureRate_def`,
  `ProbabilityTheory.mixtureRate_apply`, `ProbabilityTheory.le_mixtureRate_fst`,
  `ProbabilityTheory.le_mixtureRate_snd`, `ProbabilityTheory.mixtureRate_eq_zero_iff`,
  `ProbabilityTheory.iInf_snd_mixtureRate`, `ProbabilityTheory.lowerSemicontinuous_mixtureRate`,
  `ProbabilityTheory.isGoodRateFunction_mixtureRate_of_compactSpace`.
- `ProbabilityTheory.isExponentiallyTight_of_fst_of_snd`.
- `ProbabilityTheory.lowerSemicontinuous_mixtureRate_of_hasLDP`,
  `ProbabilityTheory.hasWeakLDP_map_compProd`,
  `ProbabilityTheory.hasLDP_map_compProd_of_isExponentiallyTight`,
  `ProbabilityTheory.isGoodRateFunction_mixtureRate_of_isExponentiallyTight`.
- `ProbabilityTheory.hasWeakLDP_compProd`,
  `ProbabilityTheory.hasLDP_compProd_of_isExponentiallyTight`,
  `ProbabilityTheory.hasLDP_compProd_of_isExponentiallyTight_snd`,
  `ProbabilityTheory.hasWeakLDP_compProd_of_support`,
  `ProbabilityTheory.hasLDP_compProd_of_support`,
  `ProbabilityTheory.hasLDP_snd_compProd`.
- `ProbabilityTheory.hasLDP_dirac_of_tendsto`,
  `ProbabilityTheory.hasLDP_compProd_dirac_real`,
  `ProbabilityTheory.not_hasWeakLDP_compProd_pointwise_dirac_real`,
  `ProbabilityTheory.not_lowerSemicontinuous_mixtureRate_pointwise_real`.

## References

* J. D. Biggins, *Large deviations for mixtures*, Electron. Comm. Probab. 9 (2004), 60–71,
  Lemma 4 and Theorem 5(b).
-/

public section

noncomputable section

open TauCeti.Probability MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Part 1: Additive Mixture Rate Function and Product Exponential Tightness -/

section MixtureRate

variable {ι Θ Y : Type*}

/-- Additive joint rate function `I₁ p.1 + I₂ p.1 p.2` on `Θ × Y` associated with a marginal rate
`I₁ : Θ → ℝ≥0∞` and conditional rate family `I₂ : Θ → Y → ℝ≥0∞`. -/
def mixtureRate (I₁ : Θ → ℝ≥0∞) (I₂ : Θ → Y → ℝ≥0∞) (p : Θ × Y) : ℝ≥0∞ :=
  I₁ p.1 + I₂ p.1 p.2

/-- Unapplied definitional expansion of `mixtureRate`. -/
theorem mixtureRate_def (I₁ : Θ → ℝ≥0∞) (I₂ : Θ → Y → ℝ≥0∞) :
    mixtureRate I₁ I₂ = fun p ↦ I₁ p.1 + I₂ p.1 p.2 := by
  rfl

@[simp, grind =]
theorem mixtureRate_apply (I₁ : Θ → ℝ≥0∞) (I₂ : Θ → Y → ℝ≥0∞) (p : Θ × Y) :
    mixtureRate I₁ I₂ p = I₁ p.1 + I₂ p.1 p.2 := by
  rfl

/-- The marginal rate `I₁` bounds `mixtureRate I₁ I₂` from below on the first coordinate. -/
theorem le_mixtureRate_fst (I₁ : Θ → ℝ≥0∞) (I₂ : Θ → Y → ℝ≥0∞) (p : Θ × Y) :
    I₁ p.1 ≤ mixtureRate I₁ I₂ p := by
  rw [mixtureRate_apply]; exact le_self_add

/-- The conditional rate `I₂` bounds `mixtureRate I₁ I₂` from below on the fiber. -/
theorem le_mixtureRate_snd (I₁ : Θ → ℝ≥0∞) (I₂ : Θ → Y → ℝ≥0∞) (p : Θ × Y) :
    I₂ p.1 p.2 ≤ mixtureRate I₁ I₂ p := by
  rw [mixtureRate_apply]; exact le_add_self

/-- The joint rate `mixtureRate I₁ I₂` vanishes at `p` if and only if both `I₁ p.1` and
`I₂ p.1 p.2` vanish. -/
theorem mixtureRate_eq_zero_iff {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞} {p : Θ × Y} :
    mixtureRate I₁ I₂ p = 0 ↔ I₁ p.1 = 0 ∧ I₂ p.1 p.2 = 0 := by
  rw [mixtureRate_apply]; exact add_eq_zero

/-- Whenever `I₂ θ` vanishes at some point of `Y`, the fiber infimum of `mixtureRate I₁ I₂` over
`Y` recovers `I₁ θ`. -/
theorem iInf_snd_mixtureRate (I₁ : Θ → ℝ≥0∞) (I₂ : Θ → Y → ℝ≥0∞) {θ : Θ}
    (h₀ : ∃ y, I₂ θ y = 0) :
    (⨅ y, mixtureRate I₁ I₂ (θ, y)) = I₁ θ := by
  refine le_antisymm ?_ (le_iInf fun y ↦ le_mixtureRate_fst I₁ I₂ (θ, y))
  obtain ⟨y, hy⟩ := h₀
  exact iInf_le_of_le y (by simp [hy])

/-- If `I₁` is lower semicontinuous on `Θ` and `(θ, y) ↦ I₂ θ y` is jointly lower semicontinuous
on `Θ × Y`, then `mixtureRate I₁ I₂` is lower semicontinuous on `Θ × Y`. -/
theorem lowerSemicontinuous_mixtureRate [TopologicalSpace Θ] [TopologicalSpace Y]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞} (hI₁ : LowerSemicontinuous I₁)
    (hI₂ : LowerSemicontinuous (fun p : Θ × Y ↦ I₂ p.1 p.2)) :
    LowerSemicontinuous (mixtureRate I₁ I₂) := by
  rw [mixtureRate_def]
  exact (hI₁.comp continuous_fst).add hI₂

/-- On a product `Θ × Y` with compact second factor `Y`, if `I₁` is a good rate function and
`(θ, y) ↦ I₂ θ y` is jointly lower semicontinuous, then `mixtureRate I₁ I₂` is a good rate
function. -/
theorem isGoodRateFunction_mixtureRate_of_compactSpace [TopologicalSpace Θ] [TopologicalSpace Y]
    [CompactSpace Y] {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞} (hI₁ : IsGoodRateFunction I₁)
    (hI₂ : LowerSemicontinuous (fun p : Θ × Y ↦ I₂ p.1 p.2)) :
    IsGoodRateFunction (mixtureRate I₁ I₂) := by
  have hlsc := lowerSemicontinuous_mixtureRate hI₁.lowerSemicontinuous hI₂
  refine ⟨hlsc, fun α hα ↦ ?_⟩
  refine ((hI₁.isCompact_sublevel α hα).prod isCompact_univ).of_isClosed_subset
    (hlsc.isClosed_preimage α) fun p hp ↦ ?_
  exact ⟨(le_mixtureRate_fst I₁ I₂ p).trans hp, mem_univ p.2⟩

/-- **Coordinatewise criterion for product exponential tightness.** On a product of Hausdorff
spaces `Θ × Y` with Borel-measurable open sets, if both marginal pushforwards `(μ i).map Prod.fst`
and `(μ i).map Prod.snd` are exponentially tight along `l` at vanishing speed `ε → 0`, then `μ`
is exponentially tight on `Θ × Y`. -/
theorem isExponentiallyTight_of_fst_of_snd [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure (Θ × Y)} (h₁ : IsExponentiallyTight l ε (fun i ↦ (μ i).map Prod.fst))
    (h₂ : IsExponentiallyTight l ε (fun i ↦ (μ i).map Prod.snd)) :
    IsExponentiallyTight l ε μ := by
  rw [isExponentiallyTight_def] at h₁ h₂ ⊢
  intro M
  obtain ⟨K₁, hK₁, hK₁c⟩ := h₁ M
  obtain ⟨K₂, hK₂, hK₂c⟩ := h₂ M
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ := by
    intro p hp
    rw [mem_compl_iff, mem_prod, not_and_or] at hp
    exact hp
  have hle : ∀ i, μ i (K₁ ×ˢ K₂)ᶜ ≤
      (μ i).map Prod.fst K₁ᶜ + (μ i).map Prod.snd K₂ᶜ := fun i ↦ by
    rw [Measure.map_apply measurable_fst hK₁.isClosed.isOpen_compl.measurableSet,
      Measure.map_apply measurable_snd hK₂.isClosed.isOpen_compl.measurableSet]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  refine lt_of_le_of_lt ((limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hle i))
      (by exact_mod_cast (ε i).2))).trans_eq (limsup_mul_log_add hε _ _)) ?_
  exact max_lt hK₁c hK₂c

end MixtureRate

/-! ### Part 2: Internal Exponential-Logarithmic and Sequential-to-Local Helpers -/

section Helpers

variable {ι Θ Y : Type*}

private lemma coe_ennreal_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ((ENNReal.ofReal x : ℝ≥0∞) : EReal) = (x : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

private lemma ereal_neg_nonpos {a : EReal} (ha : 0 ≤ a) : -a ≤ 0 := by
  simpa using EReal.neg_le_neg_iff.2 ha

private lemma ereal_neg_le_comm {a b : EReal} : -a ≤ b ↔ -b ≤ a := by
  rw [← EReal.neg_le_neg_iff, neg_neg]

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ r : ℝ, (r : EReal) < a → (r : EReal) ≤ b) : a ≤ b := by
  rw [← EReal.neg_le_neg_iff]
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  have hlt : ((-z : ℝ) : EReal) < a := by
    rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.1 (by simpa using hz)
  have hle := h (-z) hlt
  rw [EReal.coe_neg] at hle
  simpa using EReal.neg_le_neg_iff.2 hle

private lemma coe_le_mul_log_iff_exp_le {e : ℝ≥0} (he : 0 < e) {p : ℝ≥0∞} {r : ℝ} :
    (r : EReal) ≤ ((e : ℝ) : EReal) * ENNReal.log p ↔
      EReal.exp ((r / (e : ℝ) : ℝ) : EReal) ≤ p := by
  have he' : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  have hmul : (r : EReal) = ((e : ℝ) : EReal) * ((r / (e : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_mul, mul_div_cancel₀ r he'.ne']
  conv_lhs => rw [hmul, EReal.coe_mul_le_coe_mul_iff he']
  rw [← ENNReal.log_le_log_iff, EReal.log_exp]

private lemma mul_log_le_coe_iff_le_exp {e : ℝ≥0} (he : 0 < e) {p : ℝ≥0∞} {r : ℝ} :
    ((e : ℝ) : EReal) * ENNReal.log p ≤ (r : EReal) ↔
      p ≤ EReal.exp ((r / (e : ℝ) : ℝ) : EReal) := by
  have he' : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  have hmul : (r : EReal) = ((e : ℝ) : EReal) * ((r / (e : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_mul, mul_div_cancel₀ r he'.ne']
  conv_lhs => rw [hmul, EReal.coe_mul_le_coe_mul_iff he']
  rw [← ENNReal.log_le_log_iff, EReal.log_exp]

private lemma mul_log_exp_div_mul {e : ℝ≥0} (he : 0 < e) (r : ℝ) (q : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (EReal.exp ((r / (e : ℝ) : ℝ) : EReal) * q) =
      (r : EReal) + ((e : ℝ) : EReal) * ENNReal.log q := by
  have he' : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  have he_nn : (0 : EReal) ≤ ((e : ℝ) : EReal) := EReal.coe_nonneg.2 e.2
  rw [ENNReal.log_mul_add, EReal.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top he_nn (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ r he'.ne']

private lemma ofReal_add_le_add_ofReal (a b : ℝ) :
    ENNReal.ofReal (a + b) ≤ ENNReal.ofReal a + ENNReal.ofReal b := by
  rcases le_or_gt a 0 with ha | ha
  · exact ENNReal.ofReal_le_ofReal (by linarith) |>.trans le_add_self
  · rcases le_or_gt b 0 with hb | hb
    · exact ENNReal.ofReal_le_ofReal (by linarith) |>.trans le_self_add
    · rw [ENNReal.ofReal_add ha.le hb.le]

/-- On a regular space `Z`, if `J : Z → ℝ≥0∞` is lower semicontinuous at `z₀` with
`ENNReal.ofReal M ≤ J z₀` and `0 < η`, there exist an open neighborhood `V` of `z₀` and a closed
set `F ⊇ V` with `-((⨅ w ∈ F, J w : ℝ≥0∞) : EReal) < ((-(M - η) : ℝ) : EReal)`. -/
private lemma exists_closed_nhds_neg_inf_lt {Z : Type*} [TopologicalSpace Z] [RegularSpace Z]
    {J : Z → ℝ≥0∞} (hJ : LowerSemicontinuous J) (z₀ : Z) {M η : ℝ}
    (hM : ENNReal.ofReal M ≤ J z₀) (hη : 0 < η) :
    ∃ (V F : Set Z), IsOpen V ∧ z₀ ∈ V ∧ IsClosed F ∧ V ⊆ F ∧
      -((⨅ w ∈ F, J w : ℝ≥0∞) : EReal) < ((-(M - η) : ℝ) : EReal) := by
  rcases lt_or_ge (M - η) 0 with hlt | hge
  · refine ⟨Set.univ, Set.univ, isOpen_univ, mem_univ z₀, isClosed_univ, Subset.rfl, ?_⟩
    exact (ereal_neg_nonpos (EReal.coe_ennreal_nonneg _)).trans_lt
      (EReal.coe_pos.2 (by linarith))
  · let t : ℝ := M - η / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_lt : ENNReal.ofReal t < J z₀ :=
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by dsimp [t]; linarith)).trans_le hM
    obtain ⟨F, hF_nhds, hF_closed, hF_sub⟩ := exists_mem_nhds_isClosed_subset (hJ z₀ _ ht_lt)
    obtain ⟨V, hV_sub, hV_open, hzV⟩ := mem_nhds_iff.1 hF_nhds
    refine ⟨V, F, hV_open, hzV, hF_closed, hV_sub, ?_⟩
    have hinf : ENNReal.ofReal t ≤ ⨅ w ∈ F, J w := le_iInf₂ fun w hw ↦ (hF_sub hw).le
    have h1 : ((t : ℝ) : EReal) ≤ ((⨅ w ∈ F, J w : ℝ≥0∞) : EReal) := by
      rw [← coe_ennreal_ofReal_of_nonneg ht_pos.le]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf
    have hneg : -((⨅ w ∈ F, J w : ℝ≥0∞) : EReal) ≤ ((-t : ℝ) : EReal) := by
      rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 h1
    exact hneg.trans_lt (EReal.coe_lt_coe_iff.2 (by dsimp [t]; linarith))

private lemma map_compProd_apply_prod {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace Y] (Q : Measure Ω) [SFinite Q] (K : Kernel Ω Y) [IsSFiniteKernel K]
    {π : Ω → Θ} (hπ : Measurable π) {U : Set Θ} {V : Set Y}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    ((Q ⊗ₘ K).map (Prod.map π id)) (U ×ˢ V) = ∫⁻ ω in π ⁻¹' U, K ω V ∂Q := by
  rw [Measure.map_apply (hπ.prodMap measurable_id) (hU.prod hV)]
  have hpre : Prod.map π (@id Y) ⁻¹' (U ×ˢ V) = (π ⁻¹' U) ×ˢ V := by
    ext ⟨ω, y⟩; simp [Prod.map]
  rw [hpre, Measure.compProd_apply_prod (hU.preimage hπ) hV]

/-- Sequential-to-local contradiction lemma for the open-set conditional lower bound. -/
private lemma exists_isOpen_eventually_le_mul_log_kernel [TopologicalSpace Θ]
    [FirstCountableTopology Θ] [TopologicalSpace Y] [MeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → ℝ≥0}
    {π : ∀ i, Ω i → Θ} {K : ∀ i, Kernel (Ω i) Y} {I₂ : Θ → Y → ℝ≥0∞}
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ))
    (θ : Θ) {V : Set Y} (hV : IsOpen V) {r : ℝ}
    (hr : (r : EReal) < -((⨅ y ∈ V, I₂ θ y : ℝ≥0∞) : EReal)) :
    ∃ U : Set Θ, IsOpen U ∧ θ ∈ U ∧
      ∀ᶠ i in l, ∀ ω : Ω i, π i ω ∈ U →
        (r : EReal) ≤ ((ε i : ℝ) : EReal) * ENNReal.log (K i ω V) := by
  classical
  by_contra hcontr
  push Not at hcontr
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis l
  obtain ⟨W, hW⟩ := Filter.exists_antitone_basis (𝓝 θ)
  have hex : ∀ n : ℕ, ∃ i ∈ B n, ∃ ω : Ω i, π i ω ∈ W n ∧
      ((ε i : ℝ) : EReal) * ENNReal.log (K i ω V) < (r : EReal) := fun n ↦ by
    have hWn : W n ∈ 𝓝 θ := hW.toHasBasis.mem_of_mem (i := n) trivial
    obtain ⟨Uₙ, hUₙ_sub, hUₙ_open, hθUₙ⟩ := mem_nhds_iff.1 hWn
    have hBn : B n ∈ l := hB.toHasBasis.mem_of_mem (i := n) trivial
    obtain ⟨i, ⟨ω, hωU, hlt⟩, hiB⟩ := ((hcontr Uₙ hUₙ_open hθUₙ).and_eventually hBn).exists
    exact ⟨i, hiB, ω, hUₙ_sub hωU, hlt⟩
  choose u huB ωs hωW hlt using hex
  have hu : Tendsto u atTop l := hB.tendsto huB
  have hπ_lim : Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) := hW.tendsto hωW
  have hlb := (hcond θ u ωs hu hπ_lim).lower_bound V hV
  have hle : liminf (fun n ↦ ((ε (u n) : ℝ) : EReal) * ENNReal.log (K (u n) (ωs n) V)) atTop ≤
      (r : EReal) :=
    liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ (hlt n).le).frequently
  exact not_le_of_gt hr (hlb.trans hle)

/-- Sequential-to-local contradiction lemma for the closed-set conditional upper bound. -/
private lemma exists_isOpen_eventually_mul_log_kernel_le [TopologicalSpace Θ]
    [FirstCountableTopology Θ] [TopologicalSpace Y] [MeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → ℝ≥0}
    {π : ∀ i, Ω i → Θ} {K : ∀ i, Kernel (Ω i) Y} {I₂ : Θ → Y → ℝ≥0∞}
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ))
    (θ : Θ) {F : Set Y} (hF : IsClosed F) {s : ℝ}
    (hs : -((⨅ y ∈ F, I₂ θ y : ℝ≥0∞) : EReal) < (s : EReal)) :
    ∃ U : Set Θ, IsOpen U ∧ θ ∈ U ∧
      ∀ᶠ i in l, ∀ ω : Ω i, π i ω ∈ U →
        ((ε i : ℝ) : EReal) * ENNReal.log (K i ω F) ≤ (s : EReal) := by
  classical
  by_contra hcontr
  push Not at hcontr
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis l
  obtain ⟨W, hW⟩ := Filter.exists_antitone_basis (𝓝 θ)
  have hex : ∀ n : ℕ, ∃ i ∈ B n, ∃ ω : Ω i, π i ω ∈ W n ∧
      (s : EReal) < ((ε i : ℝ) : EReal) * ENNReal.log (K i ω F) := fun n ↦ by
    have hWn : W n ∈ 𝓝 θ := hW.toHasBasis.mem_of_mem (i := n) trivial
    obtain ⟨Uₙ, hUₙ_sub, hUₙ_open, hθUₙ⟩ := mem_nhds_iff.1 hWn
    have hBn : B n ∈ l := hB.toHasBasis.mem_of_mem (i := n) trivial
    obtain ⟨i, ⟨ω, hωU, hgt⟩, hiB⟩ := ((hcontr Uₙ hUₙ_open hθUₙ).and_eventually hBn).exists
    exact ⟨i, hiB, ω, hUₙ_sub hωU, hgt⟩
  choose u huB ωs hωW hgt using hex
  have hu : Tendsto u atTop l := hB.tendsto huB
  have hπ_lim : Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) := hW.tendsto hωW
  have hub := (hcond θ u ωs hu hπ_lim).upper_bound F hF
  have hge : (s : EReal) ≤
      limsup (fun n ↦ ((ε (u n) : ℝ) : EReal) * ENNReal.log (K (u n) (ωs n) F)) atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall fun n ↦ (hgt n).le).frequently
  exact not_le_of_gt hs (hge.trans hub)

/-- Whenever `I₁ θ ≠ ∞`, the marginal LDP lower bound produces a sequence `u n → l` and latent
points `ωs n` inside any open neighborhood `U₀` of `θ` with `π (u n) (ωs n) → θ`. -/
private lemma exists_seq_tendsto_of_rate_ne_top [TopologicalSpace Θ] [FirstCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {Q : ∀ i, Measure (Ω i)}
    {π : ∀ i, Ω i → Θ} (hπ : ∀ i, Measurable (π i)) {I₁ : Θ → ℝ≥0∞}
    (hmarg : HasLDP l ε (fun i ↦ (Q i).map (π i)) I₁)
    {θ : Θ} (hθ : I₁ θ ≠ ∞) {U₀ : Set Θ} (hU₀ : IsOpen U₀) (hθU₀ : θ ∈ U₀) :
    ∃ (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l ∧ (∀ n, π (u n) (ωs n) ∈ U₀) ∧
        Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) := by
  classical
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis l
  obtain ⟨W, hW⟩ := Filter.exists_antitone_basis (𝓝 θ)
  have hex : ∀ n : ℕ, ∃ i ∈ B n, ∃ ω : Ω i, π i ω ∈ W n ∧ π i ω ∈ U₀ := fun n ↦ by
    have hmem : W n ∩ U₀ ∈ 𝓝 θ :=
      Filter.inter_mem (hW.toHasBasis.mem_of_mem (i := n) trivial) (hU₀.mem_nhds hθU₀)
    obtain ⟨G, hG_sub, hG_open, hθG⟩ := mem_nhds_iff.1 hmem
    have hbot : (⊥ : EReal) < -((⨅ x ∈ G, I₁ x : ℝ≥0∞) : EReal) := by
      have hle : (⨅ x ∈ G, I₁ x) ≤ I₁ θ := biInf_le _ hθG
      have hne : ((⨅ x ∈ G, I₁ x : ℝ≥0∞) : EReal) ≠ ⊤ := by
        rw [Ne, EReal.coe_ennreal_eq_top_iff]
        exact ne_top_of_le_ne_top hθ hle
      exact bot_lt_iff_ne_bot.2 (by simpa [EReal.neg_eq_bot_iff] using hne)
    have hlim : (⊥ : EReal) <
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) G)) l :=
      hbot.trans_le (hmarg.lower_bound G hG_open)
    by_contra hnone
    push Not at hnone
    have hzero : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) G) = ⊥ := by
      filter_upwards [hB.toHasBasis.mem_of_mem (i := n) trivial, hε_pos] with i hiB hiε
      have hempty : (π i) ⁻¹' G = ∅ := by
        ext ω
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hωG
        have hsub := hG_sub hωG
        exact hnone i hiB ω hsub.1 hsub.2
      rw [Measure.map_apply (hπ i) hG_open.measurableSet, hempty, measure_empty, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hiε))
    rw [liminf_congr hzero, liminf_const] at hlim
    exact lt_irrefl _ hlim
  choose u huB ωs hωW hωU using hex
  exact ⟨u, ωs, hB.tendsto huB, hωU, hW.tendsto hωW⟩

end Helpers

/-! ### Part 3: Biggins's Latent-Space Mixture Weak and Full LDP Theorems -/

section LatentMixtureLDP

variable {ι Θ Y : Type*}

/-- **Automatic lower semicontinuity of `mixtureRate` (Biggins 2004, Lemma 4).** Under a marginal
LDP for `(Q i).map (π i)` on a first-countable space `Θ` and sequential conditional LDPs for
`K (u n) (ωs n)` on a regular space `Y` along `π (u n) (ωs n) → θ`, the joint rate function
`mixtureRate I₁ I₂` is automatically lower semicontinuous on `Θ × Y`. -/
theorem lowerSemicontinuous_mixtureRate_of_hasLDP
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Q : ∀ i, Measure (Ω i)} {π : ∀ i, Ω i → Θ} (hπ : ∀ i, Measurable (π i))
    {K : ∀ i, Kernel (Ω i) Y} {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε (fun i ↦ (Q i).map (π i)) I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ)) :
    LowerSemicontinuous (mixtureRate I₁ I₂) := by
  intro ⟨θ, y⟩ c hc
  simp only [mixtureRate_apply] at hc ⊢
  by_cases hθ : I₁ θ = ∞
  · have hc' : c < I₁ θ := by simpa [hθ] using hc
    filter_upwards [continuous_fst.continuousAt.eventually (hmarg.lowerSemicontinuous θ c hc')]
      with p hp
    exact hp.trans_le le_self_add
  · have hc_top : c ≠ ∞ := ne_top_of_lt hc
    obtain ⟨u₀, ωs₀, hu₀, -, hπ₀⟩ :=
      exists_seq_tendsto_of_rate_ne_top hε_pos hπ hmarg hθ isOpen_univ (mem_univ θ)
    have hI₂_lsc : LowerSemicontinuous (I₂ θ) := (hcond θ u₀ ωs₀ hu₀ hπ₀).lowerSemicontinuous
    let α : ℝ := if I₂ θ y = ∞ then c.toReal + 1 else (c.toReal + (I₁ θ + I₂ θ y).toReal) / 2
    have hα_pos : 0 < α := by
      by_cases hy : I₂ θ y = ∞
      · simp only [α, hy, ↓reduceIte]; positivity
      · simp only [α, hy, ↓reduceIte]
        have hlt : c.toReal < (I₁ θ + I₂ θ y).toReal :=
          (ENNReal.toReal_lt_toReal hc_top (ENNReal.add_ne_top.2 ⟨hθ, hy⟩)).2 hc
        have hc_nn : 0 ≤ c.toReal := ENNReal.toReal_nonneg
        linarith
    have hc_le_α : c ≤ ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_toReal hc_top]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hy : I₂ θ y = ∞
      · simp only [α, hy, ↓reduceIte]; linarith
      · simp only [α, hy, ↓reduceIte]
        have hlt : c.toReal < (I₁ θ + I₂ θ y).toReal :=
          (ENNReal.toReal_lt_toReal hc_top (ENNReal.add_ne_top.2 ⟨hθ, hy⟩)).2 hc
        linarith
    let a₁ : ℝ := (I₁ θ).toReal
    let M₂ : ℝ := if I₂ θ y = ∞ then α + 1 else (I₂ θ y).toReal
    have hM₂_le : ENNReal.ofReal M₂ ≤ I₂ θ y := by
      by_cases hy : I₂ θ y = ∞
      · simp [hy]
      · simp [M₂, hy, ENNReal.ofReal_toReal hy]
    have hsum_gt : α < a₁ + M₂ := by
      by_cases hy : I₂ θ y = ∞
      · simp only [M₂, hy, ↓reduceIte]
        have ha₁ : 0 ≤ a₁ := ENNReal.toReal_nonneg
        linarith
      · simp only [α, M₂, hy, ↓reduceIte]
        have hsum_eq : (I₁ θ + I₂ θ y).toReal = a₁ + (I₂ θ y).toReal :=
          ENNReal.toReal_add hθ hy
        have hlt : c.toReal < a₁ + (I₂ θ y).toReal := by
          rw [← hsum_eq]
          exact (ENNReal.toReal_lt_toReal hc_top (ENNReal.add_ne_top.2 ⟨hθ, hy⟩)).2 hc
        linarith
    let η : ℝ := (a₁ + M₂ - α) / 3
    have hη : 0 < η := by dsimp [η]; linarith
    have hU₁ : ∃ U₁ : Set Θ, IsOpen U₁ ∧ θ ∈ U₁ ∧
        ∀ θ' ∈ U₁, ENNReal.ofReal (a₁ - η) ≤ I₁ θ' := by
      rcases le_or_gt (a₁ - η) 0 with hle | hgt
      · exact ⟨Set.univ, isOpen_univ, mem_univ θ, fun _ _ ↦ by simp [ENNReal.ofReal_of_nonpos hle]⟩
      · have hlt : ENNReal.ofReal (a₁ - η) < I₁ θ := by
          rw [← ENNReal.ofReal_toReal hθ]
          exact (ENNReal.ofReal_lt_ofReal_iff (show 0 < a₁ by linarith)).2 (by linarith)
        obtain ⟨U₁, hU₁_sub, hU₁_open, hθU₁⟩ :=
          mem_nhds_iff.1 (hmarg.lowerSemicontinuous θ _ hlt)
        exact ⟨U₁, hU₁_open, hθU₁, fun θ' hθ' ↦ (hU₁_sub hθ').le⟩
    obtain ⟨U₁, hU₁_open, hθU₁, hU₁_bound⟩ := hU₁
    let s₂ : ℝ := -(M₂ - η)
    obtain ⟨V, F₂, hV_open, hyV, hF₂_closed, hVF₂_sub, hF₂_lt⟩ :=
      exists_closed_nhds_neg_inf_lt hI₂_lsc y hM₂_le hη
    obtain ⟨U₂, hU₂_open, hθU₂, hU₂_ev⟩ :=
      exists_isOpen_eventually_mul_log_kernel_le hcond θ hF₂_closed hF₂_lt
    have hnhds : (U₁ ∩ U₂) ×ˢ V ∈ 𝓝 (θ, y) :=
      ((hU₁_open.inter hU₂_open).prod hV_open).mem_nhds ⟨⟨hθU₁, hθU₂⟩, hyV⟩
    filter_upwards [hnhds] with ⟨θ', y'⟩ ⟨⟨hθ'₁, hθ'₂⟩, hy'V⟩
    by_cases hθ'_top : I₁ θ' = ∞
    · simp [hθ'_top, hc_top.lt_top]
    · obtain ⟨u, ωs, hu, hωU₂, hπ_lim⟩ :=
        exists_seq_tendsto_of_rate_ne_top hε_pos hπ hmarg hθ'_top hU₂_open hθ'₂
      have hev_u : ∀ᶠ n in atTop,
          ((ε (u n) : ℝ) : EReal) * ENNReal.log (K (u n) (ωs n) F₂) ≤ (s₂ : EReal) := by
        filter_upwards [hu.eventually hU₂_ev] with n hn
        exact hn (ωs n) (hωU₂ n)
      have hI₂_ge : ENNReal.ofReal (M₂ - η) ≤ I₂ θ' y' := by
        rcases le_or_gt (M₂ - η) 0 with hle | hgt
        · simp [ENNReal.ofReal_of_nonpos hle]
        · have hlb := (hcond θ' u ωs hu hπ_lim).lower_bound V hV_open
          have hle_V : (⨅ z ∈ V, I₂ θ' z) ≤ I₂ θ' y' := biInf_le _ hy'V
          have hmono : ∀ n, ((ε (u n) : ℝ) : EReal) * ENNReal.log (K (u n) (ωs n) V) ≤
              ((ε (u n) : ℝ) : EReal) * ENNReal.log (K (u n) (ωs n) F₂) := fun n ↦
            mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hVF₂_sub))
              (EReal.coe_nonneg.2 (ε (u n)).2)
          have hchain : -(I₂ θ' y' : EReal) ≤ (s₂ : EReal) := by
            calc
              -(I₂ θ' y' : EReal)
                ≤ -((⨅ z ∈ V, I₂ θ' z : ℝ≥0∞) : EReal) :=
                  EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hle_V)
              _ ≤ liminf (fun n ↦
                    ((ε (u n) : ℝ) : EReal) * ENNReal.log (K (u n) (ωs n) V)) atTop := hlb
              _ ≤ liminf (fun n ↦
                    ((ε (u n) : ℝ) : EReal) * ENNReal.log (K (u n) (ωs n) F₂)) atTop :=
                  liminf_le_liminf (Eventually.of_forall hmono)
              _ ≤ (s₂ : EReal) := liminf_le_of_frequently_le' hev_u.frequently
          have hpos : (((M₂ - η : ℝ)) : EReal) ≤ (I₂ θ' y' : EReal) := by
            have h1 := EReal.neg_le_neg_iff.2 hchain
            rwa [neg_neg, ← EReal.coe_neg, show -s₂ = M₂ - η by dsimp [s₂]; ring] at h1
          rw [← EReal.coe_ennreal_le_coe_ennreal_iff, coe_ennreal_ofReal_of_nonneg hgt.le]
          exact hpos
      have hlt_sum : ENNReal.ofReal α < ENNReal.ofReal ((a₁ - η) + (M₂ - η)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by dsimp [η]; linarith)).2 (by dsimp [η]; linarith)
      exact (hc_le_α.trans_lt hlt_sum).trans_le
        ((ofReal_add_le_add_ofReal _ _).trans (add_le_add (hU₁_bound θ' hθ'₁) hI₂_ge))

private lemma le_liminf_map_compProd_isOpen
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Q : ∀ i, Measure (Ω i)} [∀ i, SFinite (Q i)]
    {π : ∀ i, Ω i → Θ} (hπ : ∀ i, Measurable (π i))
    {K : ∀ i, Kernel (Ω i) Y} [∀ i, IsSFiniteKernel (K i)]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε (fun i ↦ (Q i).map (π i)) I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ))
    (G : Set (Θ × Y)) (hG : IsOpen G) :
    -(↑(sInf (mixtureRate I₁ I₂ '' G)) : EReal) ≤
      liminf (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (((Q i ⊗ₘ K i).map (Prod.map (π i) id)) G)) l := by
  let M : ι → Measure (Θ × Y) := fun i ↦ (Q i ⊗ₘ K i).map (Prod.map (π i) id)
  have hpt : ∀ p ∈ G, -(mixtureRate I₁ I₂ p : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (M i G)) l := by
    rintro ⟨θ, y⟩ hpG
    refine ereal_le_of_forall_coe_lt fun r hr ↦ ?_
    have hsum_ne_top : I₁ θ + I₂ θ y ≠ ∞ := fun htop ↦ by simp [mixtureRate_apply, htop] at hr
    have hθ_ne_top : I₁ θ ≠ ∞ := fun h ↦ hsum_ne_top (by simp [h])
    have hy_ne_top : I₂ θ y ≠ ∞ := fun h ↦ hsum_ne_top (by simp [h])
    have hr_lt : r < -((I₁ θ).toReal + (I₂ θ y).toReal) := by
      have hcoe : -(mixtureRate I₁ I₂ (θ, y) : EReal) =
          ((-((I₁ θ).toReal + (I₂ θ y).toReal) : ℝ) : EReal) := by
        conv_lhs => rw [mixtureRate_apply, ← ENNReal.ofReal_toReal hθ_ne_top,
          ← ENNReal.ofReal_toReal hy_ne_top]
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          coe_ennreal_ofReal_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.1 (hr.trans_eq hcoe)
    let δ : ℝ := (-((I₁ θ).toReal + (I₂ θ y).toReal) - r) / 2
    let r₁ : ℝ := -(I₁ θ).toReal - δ
    let r₂ : ℝ := -(I₂ θ y).toReal - δ
    have hr_eq : r₂ + r₁ = r := by dsimp [r₁, r₂, δ]; ring
    obtain ⟨U₁, V, hU₁_open, hV_open, hθU₁, hyV, hUV_sub⟩ := isOpen_prod_iff.1 hG θ y hpG
    have hr₂_lt : (r₂ : EReal) < -((⨅ y' ∈ V, I₂ θ y' : ℝ≥0∞) : EReal) := by
      have hle_V : (⨅ y' ∈ V, I₂ θ y') ≤ I₂ θ y := biInf_le _ hyV
      have h1 : -(I₂ θ y : EReal) ≤ -((⨅ y' ∈ V, I₂ θ y' : ℝ≥0∞) : EReal) :=
        EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hle_V)
      have h2 : (r₂ : EReal) < -(I₂ θ y : EReal) := by
        rw [← ENNReal.ofReal_toReal hy_ne_top,
          coe_ennreal_ofReal_of_nonneg ENNReal.toReal_nonneg, ← EReal.coe_neg,
          EReal.coe_lt_coe_iff]
        dsimp [r₂, δ]; linarith
      exact h2.trans_le h1
    obtain ⟨U₂, hU₂_open, hθU₂, hU₂_ev⟩ :=
      exists_isOpen_eventually_le_mul_log_kernel hcond θ hV_open hr₂_lt
    let U : Set Θ := U₁ ∩ U₂
    have hU_open : IsOpen U := hU₁_open.inter hU₂_open
    have hθU : θ ∈ U := ⟨hθU₁, hθU₂⟩
    have hUG : U ×ˢ V ⊆ G := (prod_mono inter_subset_left Subset.rfl).trans hUV_sub
    have hev_lb : ∀ᶠ i in l,
        (r₂ : EReal) + ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) U) ≤
          ((ε i : ℝ) : EReal) * ENNReal.log (M i G) := by
      filter_upwards [hε_pos, hU₂_ev] with i hiε hiU₂
      let c : ℝ≥0∞ := EReal.exp ((r₂ / (ε i : ℝ) : ℝ) : EReal)
      have hK_ge : ∀ ω ∈ (π i) ⁻¹' U, c ≤ K i ω V := fun ω hω ↦
        (coe_le_mul_log_iff_exp_le hiε).1 (hiU₂ ω hω.2)
      have hM_ge : c * ((Q i).map (π i) U) ≤ M i G := by
        calc
          c * ((Q i).map (π i) U)
            = c * Q i ((π i) ⁻¹' U) := by rw [Measure.map_apply (hπ i) hU_open.measurableSet]
          _ = ∫⁻ _ in (π i) ⁻¹' U, c ∂(Q i) := (setLIntegral_const _ c).symm
          _ ≤ ∫⁻ ω in (π i) ⁻¹' U, K i ω V ∂(Q i) :=
              setLIntegral_mono' (hU_open.measurableSet.preimage (hπ i)) hK_ge
          _ = M i (U ×ˢ V) :=
              (map_compProd_apply_prod (Q i) (K i) (hπ i)
                hU_open.measurableSet hV_open.measurableSet).symm
          _ ≤ M i G := measure_mono hUG
      calc
        (r₂ : EReal) + ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) U)
          = ((ε i : ℝ) : EReal) * ENNReal.log (c * ((Q i).map (π i) U)) :=
            (mul_log_exp_div_mul hiε r₂ _).symm
        _ ≤ ((ε i : ℝ) : EReal) * ENNReal.log (M i G) :=
            mul_le_mul_of_nonneg_left (ENNReal.log_monotone hM_ge) (EReal.coe_nonneg.2 (ε i).2)
    have hr₁_le : (r₁ : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) U)) l := by
      have hle_U : (⨅ θ' ∈ U, I₁ θ') ≤ I₁ θ := biInf_le _ hθU
      have h1 : (r₁ : EReal) ≤ -(I₁ θ : EReal) := by
        rw [← ENNReal.ofReal_toReal hθ_ne_top,
          coe_ennreal_ofReal_of_nonneg ENNReal.toReal_nonneg, ← EReal.coe_neg,
          EReal.coe_le_coe_iff]
        dsimp [r₁, δ]; linarith
      exact h1.trans ((EReal.neg_le_neg_iff.2
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 hle_U)).trans (hmarg.lower_bound U hU_open))
    have hadd_lim : (r₂ : EReal) +
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) U)) l ≤
        liminf (fun i ↦ (r₂ : EReal) +
          ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) U)) l := by
      have hle := EReal.le_liminf_add (f := l)
        (u := fun _ ↦ (r₂ : EReal))
        (v := fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) U))
      rw [liminf_const] at hle
      exact hle
    calc
      (r : EReal) = (r₂ : EReal) + (r₁ : EReal) := by rw [← hr_eq, EReal.coe_add]
      _ ≤ (r₂ : EReal) +
            liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) U)) l :=
          add_le_add le_rfl hr₁_le
      _ ≤ liminf (fun i ↦ (r₂ : EReal) +
            ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) U)) l := hadd_lim
      _ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (M i G)) l :=
          liminf_le_liminf hev_lb
  rw [sInf_image, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf]
  rw [ereal_neg_le_comm]
  exact le_iInf₂ fun p hpG ↦ ereal_neg_le_comm.1 (hpt p hpG)

private lemma limsup_map_compProd_isCompact_le
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Q : ∀ i, Measure (Ω i)} [∀ i, SFinite (Q i)] (hQ_le : ∀ᶠ i in l, Q i Set.univ ≤ 1)
    {π : ∀ i, Ω i → Θ} (hπ : ∀ i, Measurable (π i))
    {K : ∀ i, Kernel (Ω i) Y} [∀ i, IsSFiniteKernel (K i)]
    (hK_le : ∀ᶠ i in l, ∀ ω : Ω i, K i ω Set.univ ≤ 1)
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hlsc : LowerSemicontinuous (mixtureRate I₁ I₂))
    (hmarg : HasLDP l ε (fun i ↦ (Q i).map (π i)) I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ))
    (C : Set (Θ × Y)) (hC : IsCompact C) :
    limsup (fun i ↦
      ((ε i : ℝ) : EReal) * ENNReal.log (((Q i ⊗ₘ K i).map (Prod.map (π i) id)) C)) l ≤
      -(↑(sInf (mixtureRate I₁ I₂ '' C)) : EReal) := by
  let M : ι → Measure (Θ × Y) := fun i ↦ (Q i ⊗ₘ K i).map (Prod.map (π i) id)
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · have hev_le : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (M i C) ≤ 0 := by
      filter_upwards [hQ_le, hK_le] with i hiQ hiK
      have hMC : M i C ≤ 1 := by
        calc
          M i C ≤ M i Set.univ := measure_mono (subset_univ C)
          _ = (Q i ⊗ₘ K i) Set.univ := by
              rw [Measure.map_apply ((hπ i).prodMap measurable_id) MeasurableSet.univ,
                preimage_univ]
          _ = ∫⁻ ω, K i ω Set.univ ∂(Q i) := by
              simpa using Measure.compProd_apply_prod (μ := Q i) (κ := K i)
                MeasurableSet.univ MeasurableSet.univ
          _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(Q i) := lintegral_mono hiK
          _ = Q i Set.univ := lintegral_const 1 |>.trans (one_mul _)
          _ ≤ 1 := hiQ
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε i).2)
        (ENNReal.log_le_zero_iff.2 hMC)
    exact (limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hev_le).trans (EReal.coe_nonneg.2 hz0)
  · let α : ℝ := -z
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hα_lt : ENNReal.ofReal α < sInf (mixtureRate I₁ I₂ '' C) := by
      have h1 : ((α : ℝ) : EReal) < ↑(sInf (mixtureRate I₁ I₂ '' C)) := by
        have hz' : -(↑(sInf (mixtureRate I₁ I₂ '' C)) : EReal) < ((-α : ℝ) : EReal) := by
          simpa [α] using hz
        simpa using EReal.neg_lt_neg_iff.1 hz'
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, coe_ennreal_ofReal_of_nonneg hα_pos.le]
      exact h1
    have hlocal : ∀ p ∈ C, ∃ (U : Set Θ) (V : Set Y), IsOpen U ∧ IsOpen V ∧
        p.1 ∈ U ∧ p.2 ∈ V ∧
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (M i (U ×ˢ V))) l ≤ (z : EReal) := by
      rintro ⟨θ, y⟩ hpC
      have hp_gt : ENNReal.ofReal α < I₁ θ + I₂ θ y :=
        hα_lt.trans_le (sInf_le (mem_image_of_mem (mixtureRate I₁ I₂) hpC))
      by_cases hθ : I₁ θ = ∞
      · obtain ⟨F₁, hF₁_nhds, hF₁_closed, hF₁_sub⟩ := exists_mem_nhds_isClosed_subset
          (hmarg.lowerSemicontinuous θ _ (by simp [hθ] : ENNReal.ofReal α < I₁ θ))
        obtain ⟨U, hU_sub, hU_open, hθU⟩ := mem_nhds_iff.1 hF₁_nhds
        refine ⟨U, Set.univ, hU_open, isOpen_univ, hθU, mem_univ y, ?_⟩
        have hev_le : ∀ᶠ i in l, M i (U ×ˢ Set.univ) ≤ (Q i).map (π i) F₁ := by
          filter_upwards [hK_le] with i hiK
          calc
            M i (U ×ˢ Set.univ)
              = ∫⁻ ω in (π i) ⁻¹' U, K i ω Set.univ ∂(Q i) :=
                map_compProd_apply_prod (Q i) (K i) (hπ i) hU_open.measurableSet MeasurableSet.univ
            _ ≤ ∫⁻ _ in (π i) ⁻¹' U, (1 : ℝ≥0∞) ∂(Q i) :=
                setLIntegral_mono' (hU_open.measurableSet.preimage (hπ i)) fun ω _ ↦ hiK ω
            _ = Q i ((π i) ⁻¹' U) := setLIntegral_const _ 1 |>.trans (one_mul _)
            _ = (Q i).map (π i) U := (Measure.map_apply (hπ i) hU_open.measurableSet).symm
            _ ≤ (Q i).map (π i) F₁ := measure_mono hU_sub
        have hinf : ENNReal.ofReal α ≤ ⨅ θ' ∈ F₁, I₁ θ' := le_iInf₂ fun θ' hθ' ↦ (hF₁_sub hθ').le
        have hneg : -((⨅ θ' ∈ F₁, I₁ θ' : ℝ≥0∞) : EReal) ≤ (z : EReal) := by
          have h1 : ((α : ℝ) : EReal) ≤ ((⨅ θ' ∈ F₁, I₁ θ' : ℝ≥0∞) : EReal) := by
            rw [← coe_ennreal_ofReal_of_nonneg hα_pos.le]
            exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf
          have h2 := EReal.neg_le_neg_iff.2 h1
          rwa [← EReal.coe_neg, show -α = z by dsimp [α]; ring] at h2
        refine (limsup_le_limsup ?_).trans ((hmarg.upper_bound F₁ hF₁_closed).trans hneg)
        filter_upwards [hev_le] with i hi
        exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hi) (EReal.coe_nonneg.2 (ε i).2)
      · have hI₂_lsc : LowerSemicontinuous (I₂ θ) := fun y₀ c₀ hc₀ ↦ by
          have hc₀' : I₁ θ + c₀ < mixtureRate I₁ I₂ (θ, y₀) := by
            rw [mixtureRate_apply]; exact (ENNReal.add_lt_add_iff_left hθ).2 hc₀
          filter_upwards [(hlsc.comp (continuous_const.prodMk continuous_id)) y₀ _ hc₀'] with y' hy'
          rw [Function.comp_apply, mixtureRate_apply] at hy'
          exact (ENNReal.add_lt_add_iff_left hθ).1 hy'
        let a₁ : ℝ := (I₁ θ).toReal
        let M₂ : ℝ := if I₂ θ y = ∞ then α + 1 else (I₂ θ y).toReal
        have ha₁_le : ENNReal.ofReal a₁ ≤ I₁ θ := by simp [a₁, ENNReal.ofReal_toReal hθ]
        have hM₂_le : ENNReal.ofReal M₂ ≤ I₂ θ y := by
          by_cases hy : I₂ θ y = ∞ <;> simp [M₂, hy, ENNReal.ofReal_toReal]
        have hsum_gt : α < a₁ + M₂ := by
          by_cases hy : I₂ θ y = ∞
          · simp only [M₂, hy, ↓reduceIte]; have := ENNReal.toReal_nonneg (a := I₁ θ); linarith
          · simp only [M₂, hy, ↓reduceIte]
            have heq : I₁ θ + I₂ θ y = ENNReal.ofReal (a₁ + (I₂ θ y).toReal) := by
              rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hθ, ENNReal.ofReal_toReal hy]
            rw [heq] at hp_gt
            exact (ENNReal.ofReal_lt_ofReal_iff
              (ENNReal.ofReal_pos.1 (bot_le.trans_lt hp_gt))).1 hp_gt
        let η : ℝ := (a₁ + M₂ - α) / 3
        have hη : 0 < η := by dsimp [η]; linarith
        let s₁ : ℝ := -(a₁ - η)
        let s₂ : ℝ := -(M₂ - η)
        have hs_sum : s₂ + s₁ ≤ z := by dsimp [s₁, s₂, η, α]; linarith
        obtain ⟨U₁, F₁, hU₁_open, hθU₁, hF₁_closed, hUF₁_sub, hF₁_lt⟩ :=
          exists_closed_nhds_neg_inf_lt hmarg.lowerSemicontinuous θ ha₁_le hη
        obtain ⟨V, F₂, hV_open, hyV, hF₂_closed, hVF₂_sub, hF₂_lt⟩ :=
          exists_closed_nhds_neg_inf_lt hI₂_lsc y hM₂_le hη
        obtain ⟨U₂, hU₂_open, hθU₂, hU₂_ev⟩ :=
          exists_isOpen_eventually_mul_log_kernel_le hcond θ hF₂_closed hF₂_lt
        let U : Set Θ := U₁ ∩ U₂
        have hU_open : IsOpen U := hU₁_open.inter hU₂_open
        have hUF₁' : U ⊆ F₁ := inter_subset_left.trans hUF₁_sub
        refine ⟨U, V, hU_open, hV_open, ⟨hθU₁, hθU₂⟩, hyV, ?_⟩
        have hev_ub : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (M i (U ×ˢ V)) ≤
            (s₂ : EReal) + ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) F₁) := by
          filter_upwards [hε_pos, hU₂_ev] with i hiε hiU₂
          let d : ℝ≥0∞ := EReal.exp ((s₂ / (ε i : ℝ) : ℝ) : EReal)
          have hK_le' : ∀ ω ∈ (π i) ⁻¹' U, K i ω V ≤ d := fun ω hω ↦
            (measure_mono hVF₂_sub).trans ((mul_log_le_coe_iff_le_exp hiε).1 (hiU₂ ω hω.2))
          have hM_le : M i (U ×ˢ V) ≤ d * ((Q i).map (π i) F₁) := by
            calc
              M i (U ×ˢ V) = ∫⁻ ω in (π i) ⁻¹' U, K i ω V ∂(Q i) :=
                  map_compProd_apply_prod (Q i) (K i) (hπ i)
                    hU_open.measurableSet hV_open.measurableSet
              _ ≤ ∫⁻ _ in (π i) ⁻¹' U, d ∂(Q i) :=
                  setLIntegral_mono' (hU_open.measurableSet.preimage (hπ i)) hK_le'
              _ = d * Q i ((π i) ⁻¹' U) := setLIntegral_const _ d
              _ = d * ((Q i).map (π i) U) := by rw [Measure.map_apply (hπ i) hU_open.measurableSet]
              _ ≤ d * ((Q i).map (π i) F₁) := by gcongr
          calc
            ((ε i : ℝ) : EReal) * ENNReal.log (M i (U ×ˢ V))
              ≤ ((ε i : ℝ) : EReal) * ENNReal.log (d * ((Q i).map (π i) F₁)) :=
                mul_le_mul_of_nonneg_left (ENNReal.log_monotone hM_le) (EReal.coe_nonneg.2 (ε i).2)
            _ = (s₂ : EReal) + ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) F₁) :=
                mul_log_exp_div_mul hiε s₂ _
        calc
          limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (M i (U ×ˢ V))) l
            ≤ limsup (fun i ↦ (s₂ : EReal) +
                ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) F₁)) l :=
              limsup_le_limsup hev_ub
          _ ≤ limsup (fun _ ↦ (s₂ : EReal)) l +
                limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log ((Q i).map (π i) F₁)) l :=
              EReal.limsup_add_le (.inl (by simp)) (.inl (by simp))
          _ ≤ (s₂ : EReal) + (s₁ : EReal) := by
              rw [limsup_const]
              exact add_le_add le_rfl ((hmarg.upper_bound F₁ hF₁_closed).trans hF₁_lt.le)
          _ = ((s₂ + s₁ : ℝ) : EReal) := (EReal.coe_add s₂ s₁).symm
          _ ≤ (z : EReal) := EReal.coe_le_coe_iff.2 hs_sum
    classical
    choose U V hU hV hθU hyV hub using fun p : C ↦ hlocal p.1 p.2
    have hcov : C ⊆ ⋃ p : C, (U p ×ˢ V p) := fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, hθU ⟨x, hx⟩, hyV ⟨x, hx⟩⟩
    obtain ⟨t, ht_sub⟩ :=
      hC.elim_finite_subcover (fun p : C ↦ U p ×ˢ V p) (fun p ↦ (hU p).prod (hV p)) hcov
    calc
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (M i C)) l
        ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (M i (⋃ p ∈ t, U p ×ˢ V p))) l :=
          limsup_le_limsup (Eventually.of_forall fun i ↦
            mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono ht_sub))
              (EReal.coe_nonneg.2 (ε i).2))
      _ = t.sup (fun p ↦
            limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (M i (U p ×ˢ V p))) l) :=
          limsup_mul_log_measure_biUnion_finset hε₀ hε_pos M t (fun p ↦ U p ×ˢ V p)
      _ ≤ (z : EReal) := Finset.sup_le fun p _ ↦ hub p

/-- Subprobability core for the latent-space mixture weak LDP, allowing total mass eventually
bounded by `1` so that support restrictions reduce directly to subtype pullbacks. -/
private theorem hasWeakLDP_map_compProd_of_le_one
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Q : ∀ i, Measure (Ω i)} [∀ i, SFinite (Q i)] (hQ_le : ∀ᶠ i in l, Q i Set.univ ≤ 1)
    {π : ∀ i, Ω i → Θ} (hπ : ∀ i, Measurable (π i))
    {K : ∀ i, Kernel (Ω i) Y} [∀ i, IsSFiniteKernel (K i)]
    (hK_le : ∀ᶠ i in l, ∀ ω : Ω i, K i ω Set.univ ≤ 1)
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε (fun i ↦ (Q i).map (π i)) I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ)) :
    HasWeakLDP l ε (fun i ↦ (Q i ⊗ₘ K i).map (Prod.map (π i) id)) (mixtureRate I₁ I₂) := by
  have hlsc : LowerSemicontinuous (mixtureRate I₁ I₂) :=
    lowerSemicontinuous_mixtureRate_of_hasLDP hε_pos hπ hmarg hcond
  exact ⟨hlsc, le_liminf_map_compProd_isOpen hε_pos hπ hmarg hcond,
    limsup_map_compProd_isCompact_le hε₀ hε_pos hQ_le hπ hK_le hlsc hmarg hcond⟩

/-- **Biggins's Weak Large Deviation Theorem for Latent-Space Mixtures.** Let `Q i` be probability
measures on `Ω i`, `π i : Ω i → Θ` measurable projections into a first-countable regular space
`Θ`, and `K i` Markov kernels from `Ω i` into a regular space `Y`. If `(Q i).map (π i)` satisfies
an LDP with rate `I₁` along a countably generated filter `l` at speed `ε → 0` (`ε > 0` eventually)
and `K (u n) (ωs n)` satisfies sequential LDPs with rate `I₂ θ` whenever `u n → l` and
`π (u n) (ωs n) → θ`, then `(Q i ⊗ₘ K i).map (Prod.map (π i) id)` satisfies `HasWeakLDP` with rate
`mixtureRate I₁ I₂`. -/
theorem hasWeakLDP_map_compProd
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {π : ∀ i, Ω i → Θ} (hπ : ∀ i, Measurable (π i))
    {K : ∀ i, Kernel (Ω i) Y} [∀ i, IsMarkovKernel (K i)]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε (fun i ↦ (Q i).map (π i)) I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ)) :
    HasWeakLDP l ε (fun i ↦ (Q i ⊗ₘ K i).map (Prod.map (π i) id)) (mixtureRate I₁ I₂) :=
  hasWeakLDP_map_compProd_of_le_one hε₀ hε_pos
    (Eventually.of_forall fun i ↦ by simp)
    hπ
    (Eventually.of_forall fun i ω ↦ by simp)
    hmarg hcond

/-- **Biggins's Full Large Deviation Theorem for Latent-Space Mixtures.** Under the hypotheses of
`hasWeakLDP_map_compProd`, if `(Q i ⊗ₘ K i).map (Prod.map (π i) id)` is exponentially tight along
`l` at speed `ε`, then it satisfies the full `HasLDP` with rate `mixtureRate I₁ I₂`. -/
theorem hasLDP_map_compProd_of_isExponentiallyTight
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {π : ∀ i, Ω i → Θ} (hπ : ∀ i, Measurable (π i))
    {K : ∀ i, Kernel (Ω i) Y} [∀ i, IsMarkovKernel (K i)]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε (fun i ↦ (Q i).map (π i)) I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ))
    (htight : IsExponentiallyTight l ε (fun i ↦ (Q i ⊗ₘ K i).map (Prod.map (π i) id))) :
    HasLDP l ε (fun i ↦ (Q i ⊗ₘ K i).map (Prod.map (π i) id)) (mixtureRate I₁ I₂) :=
  (hasWeakLDP_map_compProd hε₀ hε_pos hπ hmarg hcond).hasLDP_of_isExponentiallyTight hε₀ htight

/-- On Hausdorff spaces `Θ` and `Y`, exponential tightness of the mixture family upgrades
`mixtureRate I₁ I₂` to a good rate function. -/
theorem isGoodRateFunction_mixtureRate_of_isExponentiallyTight
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [T2Space Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [T2Space Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {π : ∀ i, Ω i → Θ} (hπ : ∀ i, Measurable (π i))
    {K : ∀ i, Kernel (Ω i) Y} [∀ i, IsMarkovKernel (K i)]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε (fun i ↦ (Q i).map (π i)) I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, Ω (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ π (u n) (ωs n)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ))
    (htight : IsExponentiallyTight l ε (fun i ↦ (Q i ⊗ₘ K i).map (Prod.map (π i) id))) :
    IsGoodRateFunction (mixtureRate I₁ I₂) :=
  (hasWeakLDP_map_compProd hε₀ hε_pos hπ hmarg hcond).isGoodRateFunction_of_isExponentiallyTight
    htight

end LatentMixtureLDP

/-! ### Part 4: Direct, Support-Restricted, and Marginal `Measure.compProd` Corollaries -/

section CompProdCorollaries

variable {ι Θ Y : Type*}

private lemma hasLDP_congr_eventually [TopologicalSpace Θ] [MeasurableSpace Θ]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ₁ μ₂ : ι → Measure Θ} {I : Θ → ℝ≥0∞}
    (h : μ₁ =ᶠ[l] μ₂) (h₁ : HasLDP l ε μ₁ I) : HasLDP l ε μ₂ I where
  lowerSemicontinuous := h₁.lowerSemicontinuous
  lower_bound G hG := (h₁.lower_bound G hG).trans_eq <|
    liminf_congr (h.mono fun i hi ↦ by rw [hi])
  upper_bound F hF := (limsup_congr (h.mono fun i hi ↦ by rw [hi])).symm.trans_le
    (h₁.upper_bound F hF)

private lemma hasWeakLDP_congr_eventually [TopologicalSpace Θ] [MeasurableSpace Θ]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ₁ μ₂ : ι → Measure Θ} {I : Θ → ℝ≥0∞}
    (h : μ₁ =ᶠ[l] μ₂) (h₁ : HasWeakLDP l ε μ₁ I) : HasWeakLDP l ε μ₂ I where
  lowerSemicontinuous := h₁.lowerSemicontinuous
  lower_bound G hG := (h₁.lower_bound G hG).trans_eq <|
    liminf_congr (h.mono fun i hi ↦ by rw [hi])
  upper_bound K hK := (limsup_congr (h.mono fun i hi ↦ by rw [hi])).symm.trans_le
    (h₁.upper_bound K hK)

/-- **Biggins's Weak Large Deviation Theorem for `Measure.compProd` (`P i ⊗ₘ κ i`) with Support
Restriction.** When `P i` is eventually supported on measurable sets `S i ⊆ Θ` (`P i (S i)ᶜ = 0`
eventually along `l`), sequential conditional LDPs need only hold along sequences `θs n ∈ S (u n)`
converging to `θ`. -/
theorem hasWeakLDP_compProd_of_support
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {P : ι → Measure Θ} [∀ i, IsProbabilityMeasure (P i)]
    {κ : ι → Kernel Θ Y} [∀ i, IsMarkovKernel (κ i)]
    {S : ι → Set Θ} (hS_meas : ∀ i, MeasurableSet (S i)) (hS_supp : ∀ᶠ i in l, P i (S i)ᶜ = 0)
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε P I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (θs : ℕ → Θ),
      Tendsto u atTop l → (∀ n, θs n ∈ S (u n)) → Tendsto θs atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ κ (u n) (θs n)) (I₂ θ)) :
    HasWeakLDP l ε (fun i ↦ P i ⊗ₘ κ i) (mixtureRate I₁ I₂) := by
  let Q : ∀ i, Measure (S i) := fun i ↦ (P i).comap Subtype.val
  let K : ∀ i, Kernel (S i) Y := fun i ↦ (κ i).comap Subtype.val measurable_subtype_coe
  have hQ_fin : ∀ i, IsFiniteMeasure (Q i) := fun i ↦ ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ ht ↦ (MeasurableEmbedding.subtype_coe (hS_meas i)).measurableSet_image.2 ht)
      _ MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top (P i) Set.univ)⟩
  have hQ_le : ∀ᶠ i in l, Q i Set.univ ≤ 1 := Eventually.of_forall fun i ↦ by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ ht ↦ (MeasurableEmbedding.subtype_coe (hS_meas i)).measurableSet_image.2 ht)
      _ MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans (by simp)
  have hmap_eq : (fun i ↦ (Q i).map Subtype.val) =ᶠ[l] P := by
    filter_upwards [hS_supp] with i hi
    rw [(MeasurableEmbedding.subtype_coe (hS_meas i)).map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hi)
  have hcomp_eq :
      (fun i ↦ (Q i ⊗ₘ K i).map (Prod.map Subtype.val id)) =ᶠ[l] fun i ↦ P i ⊗ₘ κ i := by
    filter_upwards [hS_supp] with i hi
    have hrest : (P i).restrict (S i) = P i := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hi)
    ext E hE
    rw [Measure.map_apply (measurable_subtype_coe.prodMap measurable_id) hE,
      Measure.compProd_apply (hE.preimage (measurable_subtype_coe.prodMap measurable_id)),
      Measure.compProd_apply hE]
    let g : Θ → ℝ≥0∞ := fun θ ↦ κ i θ (Prod.mk θ ⁻¹' E)
    have hfn : (fun a : S i ↦ K i a (Prod.mk a ⁻¹' (Prod.map Subtype.val id ⁻¹' E))) =
        fun a : S i ↦ g a.1 := by
      ext a; rfl
    rw [hfn]
    exact (lintegral_subtype_comap (μ := P i) (hS_meas i) g).trans (by rw [hrest])
  have hmarg' : HasLDP l ε (fun i ↦ (Q i).map Subtype.val) I₁ :=
    hasLDP_congr_eventually hmap_eq.symm hmarg
  have hcond' : ∀ (θ : Θ) (u : ℕ → ι) (ωs : ∀ n, S (u n)),
      Tendsto u atTop l → Tendsto (fun n ↦ (ωs n : Θ)) atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ K (u n) (ωs n)) (I₂ θ) := fun θ u ωs hu hlim ↦
    hcond θ u (fun n ↦ (ωs n).1) hu (fun n ↦ (ωs n).2) hlim
  exact hasWeakLDP_congr_eventually hcomp_eq
    (hasWeakLDP_map_compProd_of_le_one hε₀ hε_pos hQ_le
      (fun _ ↦ measurable_subtype_coe)
      (Eventually.of_forall fun i ω ↦ by simp [K])
      hmarg' hcond')

/-- **Biggins's Full Large Deviation Theorem for `Measure.compProd` (`P i ⊗ₘ κ i`) with Support
Restriction.** Adds exponential tightness of `P i ⊗ₘ κ i` to `hasWeakLDP_compProd_of_support`. -/
theorem hasLDP_compProd_of_support
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {P : ι → Measure Θ} [∀ i, IsProbabilityMeasure (P i)]
    {κ : ι → Kernel Θ Y} [∀ i, IsMarkovKernel (κ i)]
    {S : ι → Set Θ} (hS_meas : ∀ i, MeasurableSet (S i)) (hS_supp : ∀ᶠ i in l, P i (S i)ᶜ = 0)
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε P I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (θs : ℕ → Θ),
      Tendsto u atTop l → (∀ n, θs n ∈ S (u n)) → Tendsto θs atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ κ (u n) (θs n)) (I₂ θ))
    (htight : IsExponentiallyTight l ε (fun i ↦ P i ⊗ₘ κ i)) :
    HasLDP l ε (fun i ↦ P i ⊗ₘ κ i) (mixtureRate I₁ I₂) :=
  (hasWeakLDP_compProd_of_support hε₀ hε_pos hS_meas hS_supp hmarg
    hcond).hasLDP_of_isExponentiallyTight hε₀ htight

/-- **Biggins's Weak Large Deviation Theorem for `Measure.compProd` (`P i ⊗ₘ κ i`).** -/
theorem hasWeakLDP_compProd
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {P : ι → Measure Θ} [∀ i, IsProbabilityMeasure (P i)]
    {κ : ι → Kernel Θ Y} [∀ i, IsMarkovKernel (κ i)]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε P I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (θs : ℕ → Θ),
      Tendsto u atTop l → Tendsto θs atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ κ (u n) (θs n)) (I₂ θ)) :
    HasWeakLDP l ε (fun i ↦ P i ⊗ₘ κ i) (mixtureRate I₁ I₂) :=
  hasWeakLDP_compProd_of_support hε₀ hε_pos (fun _ ↦ MeasurableSet.univ)
    (Eventually.of_forall fun _ ↦ by simp) hmarg (fun θ u θs hu _ hlim ↦ hcond θ u θs hu hlim)

/-- **Biggins's Full Large Deviation Theorem for `Measure.compProd` (`P i ⊗ₘ κ i`).** -/
theorem hasLDP_compProd_of_isExponentiallyTight
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {P : ι → Measure Θ} [∀ i, IsProbabilityMeasure (P i)]
    {κ : ι → Kernel Θ Y} [∀ i, IsMarkovKernel (κ i)]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε P I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (θs : ℕ → Θ),
      Tendsto u atTop l → Tendsto θs atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ κ (u n) (θs n)) (I₂ θ))
    (htight : IsExponentiallyTight l ε (fun i ↦ P i ⊗ₘ κ i)) :
    HasLDP l ε (fun i ↦ P i ⊗ₘ κ i) (mixtureRate I₁ I₂) :=
  (hasWeakLDP_compProd hε₀ hε_pos hmarg hcond).hasLDP_of_isExponentiallyTight hε₀ htight

/-- On Hausdorff spaces `Θ` and `Y`, exponential tightness of `P` and of the second marginal
`(P i ⊗ₘ κ i).snd` suffices to obtain the full `HasLDP` of `P i ⊗ₘ κ i`. -/
theorem hasLDP_compProd_of_isExponentiallyTight_snd
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [T2Space Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [T2Space Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {P : ι → Measure Θ} [∀ i, IsProbabilityMeasure (P i)]
    {κ : ι → Kernel Θ Y} [∀ i, IsMarkovKernel (κ i)]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε P I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (θs : ℕ → Θ),
      Tendsto u atTop l → Tendsto θs atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ κ (u n) (θs n)) (I₂ θ))
    (htight₁ : IsExponentiallyTight l ε P)
    (htight₂ : IsExponentiallyTight l ε (fun i ↦ (P i ⊗ₘ κ i).snd)) :
    HasLDP l ε (fun i ↦ P i ⊗ₘ κ i) (mixtureRate I₁ I₂) := by
  refine hasLDP_compProd_of_isExponentiallyTight hε₀ hε_pos hmarg hcond ?_
  have hfst : (fun i ↦ (P i ⊗ₘ κ i).map Prod.fst) = P := by
    ext i : 1
    exact Measure.fst_compProd (P i) (κ i)
  refine isExponentiallyTight_of_fst_of_snd hε₀ ?_ htight₂
  rwa [hfst]

/-- **Biggins's Marginal Mixture LDP on `Y`.** On Hausdorff spaces `Θ` and `Y`, when `P i ⊗ₘ κ i`
is exponentially tight, the mixture laws `(P i ⊗ₘ κ i).snd` on `Y` satisfy the full `HasLDP` with
good contracted rate function `y ↦ ⨅ θ, (I₁ θ + I₂ θ y)`. -/
theorem hasLDP_snd_compProd
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [T2Space Θ] [RegularSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace Y] [T2Space Y] [RegularSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ε : ι → ℝ≥0} (hε₀ : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {P : ι → Measure Θ} [∀ i, IsProbabilityMeasure (P i)]
    {κ : ι → Kernel Θ Y} [∀ i, IsMarkovKernel (κ i)]
    {I₁ : Θ → ℝ≥0∞} {I₂ : Θ → Y → ℝ≥0∞}
    (hmarg : HasLDP l ε P I₁)
    (hcond : ∀ (θ : Θ) (u : ℕ → ι) (θs : ℕ → Θ),
      Tendsto u atTop l → Tendsto θs atTop (𝓝 θ) →
        HasLDP atTop (ε ∘ u) (fun n ↦ κ (u n) (θs n)) (I₂ θ))
    (htight : IsExponentiallyTight l ε (fun i ↦ P i ⊗ₘ κ i)) :
    HasLDP l ε (fun i ↦ (P i ⊗ₘ κ i).snd) (contractedRate Prod.snd (mixtureRate I₁ I₂)) := by
  have hw := hasWeakLDP_compProd hε₀ hε_pos hmarg hcond
  have hldp := hw.hasLDP_of_isExponentiallyTight hε₀ htight
  have hgood : IsGoodRateFunction (mixtureRate I₁ I₂) :=
    hw.isGoodRateFunction_of_isExponentiallyTight htight
  refine ⟨(hgood.contractedRate continuous_snd).lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · simp only [Measure.snd, Measure.map_apply measurable_snd hG.measurableSet, iInf_contractedRate]
    exact hldp.lower_bound _ (hG.preimage continuous_snd)
  · simp only [Measure.snd, Measure.map_apply measurable_snd hF.measurableSet, iInf_contractedRate]
    exact hldp.upper_bound _ (hF.preimage continuous_snd)

end CompProdCorollaries

/-! ### Part 5: Convergent Dirac LDP and Concrete Witnesses on `ℝ × ℝ` -/

section Witnesses

/-- **Convergent Dirac LDP.** On any `T₁` topological space `X` whose $\sigma$-algebra contains
all open sets, if `x i → x₀` along `l` and `ε i > 0` eventually along `l`, then
`Measure.dirac (x i)` satisfies `HasLDP` with rate `Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)`. -/
theorem hasLDP_dirac_of_tendsto {ι X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {x : ι → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) :
    HasLDP l ε (fun i ↦ Measure.dirac (x i)) (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)) := by
  have hlsc : LowerSemicontinuous (Set.indicator ({x₀}ᶜ : Set X) (fun _ ↦ (∞ : ℝ≥0∞))) :=
    isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le
  refine ⟨hlsc, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · by_cases hxG : x₀ ∈ G
    · have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (Measure.dirac (x i) G) = 0 := by
        filter_upwards [hx.eventually (hG.mem_nhds hxG)] with i hxi
        rw [Measure.dirac_apply' _ hG.measurableSet, indicator_of_mem hxi, Pi.one_apply,
          ENNReal.log_one, mul_zero]
      rw [liminf_congr hev]
      rcases eq_or_neBot l with rfl | _
      · simp [liminf_eq]
      · rw [liminf_const]
        exact ereal_neg_nonpos (EReal.coe_ennreal_nonneg _)
    · have htop : (⨅ y ∈ G, Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) y) = ∞ :=
        le_antisymm le_top (le_iInf₂ fun y hy ↦ by
          have hne : y ≠ x₀ := fun h ↦ hxG (h ▸ hy)
          simp [hne])
      simp [htop]
  · by_cases hxF : x₀ ∈ F
    · have h0 : (⨅ y ∈ F, Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) y) = 0 :=
        le_antisymm (iInf₂_le_of_le x₀ hxF (by simp)) bot_le
      have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (Measure.dirac (x i) F) ≤ 0 :=
        Eventually.of_forall fun i ↦ by
          have hle : Measure.dirac (x i) F ≤ 1 :=
            (measure_mono (subset_univ F)).trans (by simp)
          exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε i).2)
            (ENNReal.log_le_zero_iff.2 hle)
      rw [h0, EReal.coe_ennreal_zero, neg_zero]
      exact limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hev
    · have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (Measure.dirac (x i) F) = ⊥ := by
        filter_upwards [hε_pos, hx.eventually (hF.isOpen_compl.mem_nhds hxF)] with i hiε hxi
        rw [Measure.dirac_apply' _ hF.measurableSet, indicator_of_notMem hxi, ENNReal.log_zero]
        exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hiε))
      rw [limsup_congr hev]
      rcases eq_or_neBot l with rfl | _
      · simp [limsup_eq]
      · rw [limsup_const]; exact bot_le

private lemma tendsto_inv_add_one_nnreal :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact NNReal.tendsto_coe.1 (by simpa [one_div] using h0)

private lemma eventually_pos_inv_add_one_nnreal :
    ∀ᶠ n : ℕ in atTop, 0 < ((n + 1 : ℝ≥0))⁻¹ :=
  Eventually.of_forall fun n ↦ inv_pos.2 (by positivity)

/-- **Positive mixture LDP witness on `ℝ × ℝ` with continuous kernel shift.** Applying Biggins's
mixture theorem to `P n = Measure.dirac θ₀` and the continuous deterministic shift kernel
`κ n θ = Measure.dirac (θ + c)` yields the full joint LDP on `ℝ × ℝ` with rate
`mixtureRate (indicator {θ₀}ᶜ ∞) (fun θ ↦ indicator {θ + c}ᶜ ∞)`. -/
theorem hasLDP_compProd_dirac_real (θ₀ c : ℝ) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ ↦ Measure.dirac θ₀ ⊗ₘ Kernel.deterministic (fun θ : ℝ ↦ θ + c)
        (measurable_id.add_const c))
      (mixtureRate (Set.indicator ({θ₀}ᶜ) (fun _ ↦ ∞))
        (fun θ ↦ Set.indicator ({θ + c}ᶜ) (fun _ ↦ ∞))) := by
  let κ : Kernel ℝ ℝ := Kernel.deterministic (fun θ : ℝ ↦ θ + c) (measurable_id.add_const c)
  have hcond : ∀ (θ : ℝ) (u : ℕ → ℕ) (θs : ℕ → ℝ),
      Tendsto u atTop atTop → Tendsto θs atTop (𝓝 θ) →
        HasLDP atTop ((fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) ∘ u)
          (fun n ↦ κ (θs n)) (Set.indicator ({θ + c}ᶜ) (fun _ ↦ ∞)) := by
    intro θ u θs hu hθs
    simp_rw [κ, Kernel.deterministic_apply]
    exact hasLDP_dirac_of_tendsto (hu.eventually eventually_pos_inv_add_one_nnreal)
      (hθs.add_const c)
  have hsnd : (fun _ : ℕ ↦ (Measure.dirac θ₀ ⊗ₘ κ).snd) =
      fun _ : ℕ ↦ Measure.dirac (θ₀ + c) := by
    ext n : 1
    have hmeas : Measurable (fun a : ℝ ↦ (a, a + c)) := by fun_prop
    rw [Measure.compProd_deterministic, Measure.snd, Measure.map_map measurable_snd hmeas,
      Measure.map_dirac θ₀]
    rfl
  refine hasLDP_compProd_of_isExponentiallyTight_snd
    tendsto_inv_add_one_nnreal eventually_pos_inv_add_one_nnreal
    (hasLDP_dirac_real θ₀) hcond (isExponentiallyTight_dirac_real θ₀) ?_
  rw [hsnd]
  exact isExponentiallyTight_dirac_real (θ₀ + c)

/-- **Sharpness witness 1: Pointwise conditional LDPs without sequential continuity fail
`HasWeakLDP` even when `mixtureRate` is lower semicontinuous.** For
`P n = Measure.dirac (1 / (n + 1))` on `ℝ` and the Borel-measurable discontinuous deterministic
kernel `κ θ = Measure.dirac (if θ = 0 then 0 else 1)`, `P` satisfies `HasLDP` with
`I₁ = indicator {0}ᶜ ∞`, every fixed `θ : ℝ` satisfies `HasLDP` for `κ θ` with
`I₂ θ = indicator {if θ = 0 then 0 else 1}ᶜ ∞`, and `mixtureRate I₁ I₂` is lower semicontinuous
(`= indicator {(0, 0)}ᶜ ∞`), yet `P n ⊗ₘ κ` concentrates near `(0, 1)` and violates `HasWeakLDP`
with rate `mixtureRate I₁ I₂`. -/
theorem not_hasWeakLDP_compProd_pointwise_dirac_real :
    let ε : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℝ≥0))⁻¹
    let P : ℕ → Measure ℝ := fun n ↦ Measure.dirac ((1 : ℝ) / ((n : ℝ) + 1))
    let f : ℝ → ℝ := fun θ ↦ if θ = 0 then 0 else 1
    let hf : Measurable f :=
      Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
    let κ : Kernel ℝ ℝ := Kernel.deterministic f hf
    let I₁ : ℝ → ℝ≥0∞ := Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ ∞)
    let I₂ : ℝ → ℝ → ℝ≥0∞ := fun θ ↦ Set.indicator ({f θ}ᶜ) (fun _ ↦ ∞)
    HasLDP atTop ε P I₁ ∧
      (∀ θ : ℝ, HasLDP atTop ε (fun _ ↦ κ θ) (I₂ θ)) ∧
      LowerSemicontinuous (mixtureRate I₁ I₂) ∧
      ¬ HasWeakLDP atTop ε (fun n ↦ P n ⊗ₘ κ) (mixtureRate I₁ I₂) := by
  intro ε P f hf κ I₁ I₂
  have hm : HasLDP atTop ε P I₁ :=
    hasLDP_dirac_of_tendsto eventually_pos_inv_add_one_nnreal
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpt : ∀ θ : ℝ, HasLDP atTop ε (fun _ ↦ κ θ) (I₂ θ) := fun θ ↦ by
    simpa [κ, Kernel.deterministic_apply] using
      hasLDP_dirac_of_tendsto eventually_pos_inv_add_one_nnreal
        (tendsto_const_nhds (x := f θ))
  have hmix_eq : mixtureRate I₁ I₂ = Set.indicator ({((0 : ℝ), (0 : ℝ))}ᶜ) (fun _ ↦ ∞) := by
    ext ⟨θ, y⟩
    by_cases hθ : θ = 0
    · subst hθ
      by_cases hy : y = 0 <;> simp [mixtureRate_apply, I₁, I₂, f, hy]
    · simp [mixtureRate_apply, I₁, hθ]
  have hlsc : LowerSemicontinuous (mixtureRate I₁ I₂) := by
    rw [hmix_eq]
    exact isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le
  refine ⟨hm, hpt, hlsc, fun hw ↦ ?_⟩
  let G : Set (ℝ × ℝ) := Metric.ball (0, 0) (1 / 2)
  have hG_open : IsOpen G := Metric.isOpen_ball
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ G := Metric.mem_ball_self (by norm_num)
  have h00_val : mixtureRate I₁ I₂ (0, 0) = 0 := by simp [mixtureRate_apply, I₁, I₂, f]
  have hinf : sInf (mixtureRate I₁ I₂ '' G) = 0 :=
    le_antisymm (sInf_le ⟨(0, 0), h00, h00_val⟩) bot_le
  have hzero : ∀ n : ℕ, (P n ⊗ₘ κ) G = 0 := fun n ↦ by
    have hmeas : Measurable (fun a : ℝ ↦ (a, f a)) := measurable_id.prodMk hf
    rw [Measure.compProd_deterministic, Measure.map_apply hmeas hG_open.measurableSet]
    dsimp only [P]
    rw [Measure.dirac_apply' _ (hG_open.measurableSet.preimage hmeas)]
    have hne : ((1 : ℝ) / ((n : ℝ) + 1)) ≠ 0 := one_div_ne_zero (by positivity)
    have hnot : ((1 : ℝ) / ((n : ℝ) + 1)) ∉ (fun a : ℝ ↦ (a, f a)) ⁻¹' G := by
      simp only [mem_preimage, f, hne, ↓reduceIte, G, Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
      norm_num
    exact indicator_of_notMem hnot (1 : ℝ → ℝ≥0∞)
  have hlb := hw.lower_bound G hG_open
  have hbot : liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log ((P n ⊗ₘ κ) G)) atTop = ⊥ := by
    have hev : ∀ᶠ n in atTop, ((ε n : ℝ) : EReal) * ENNReal.log ((P n ⊗ₘ κ) G) = ⊥ := by
      filter_upwards [eventually_pos_inv_add_one_nnreal] with n hn
      rw [hzero n, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hn))
    rw [liminf_congr hev, liminf_const]
  rw [hinf, EReal.coe_ennreal_zero, neg_zero, hbot] at hlb
  exact not_le_of_gt (EReal.bot_lt_coe 0) hlb

/-- **Sharpness witness 2: Pointwise conditional LDPs without sequential continuity need not make
`mixtureRate` lower semicontinuous.** For Lebesgue measure restricted to `[0, 1]` (`I₁ = indicator
(Icc 0 1)ᶜ ∞`) paired with `κ θ = dirac (if θ = 0 then 0 else 1)`, both the marginal LDP and every
fixed-`θ` conditional LDP hold while `mixtureRate I₁ I₂` fails to be lower semicontinuous at
`(0, 1)` (hence no `HasWeakLDP` or `HasLDP` with rate `mixtureRate I₁ I₂` can hold). -/
theorem not_lowerSemicontinuous_mixtureRate_pointwise_real :
    let ε : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℝ≥0))⁻¹
    let P₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let f : ℝ → ℝ := fun θ ↦ if θ = 0 then 0 else 1
    let hf : Measurable f :=
      Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
    let κ : Kernel ℝ ℝ := Kernel.deterministic f hf
    let I₁ : ℝ → ℝ≥0∞ := Set.indicator ((Set.Icc (0 : ℝ) 1)ᶜ) (fun _ ↦ ∞)
    let I₂ : ℝ → ℝ → ℝ≥0∞ := fun θ ↦ Set.indicator ({f θ}ᶜ) (fun _ ↦ ∞)
    HasLDP atTop ε (fun _ ↦ P₀) I₁ ∧
      (∀ θ : ℝ, HasLDP atTop ε (fun _ ↦ κ θ) (I₂ θ)) ∧
      ¬ LowerSemicontinuous (mixtureRate I₁ I₂) ∧
      ¬ HasWeakLDP atTop ε (fun _ ↦ P₀ ⊗ₘ κ) (mixtureRate I₁ I₂) := by
  intro ε P₀ f hf κ I₁ I₂
  have hP₀_univ : P₀ Set.univ = 1 := by simp [P₀, Real.volume_Icc]
  have hm : HasLDP atTop ε (fun _ ↦ P₀) I₁ := by
    refine ⟨isClosed_Icc.isOpen_compl.lowerSemicontinuous_indicator bot_le,
      fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · by_cases hGI : (G ∩ Set.Icc 0 1).Nonempty
      · obtain ⟨x, hxG, hx0, hx1⟩ := hGI
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG x hxG
        let a : ℝ := max 0 (x - δ / 2)
        let b : ℝ := min 1 (x + δ / 2)
        have hab : a < b := by
          simp only [a, b, lt_min_iff, max_lt_iff]
          constructor <;> constructor <;> linarith
        have hsub : Set.Icc a b ⊆ G ∩ Set.Icc 0 1 := fun y ⟨hya, hyb⟩ ↦ by
          refine ⟨hball ?_, le_trans (le_max_left _ _) hya, hyb.trans (min_le_left _ _)⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 : x - δ / 2 ≤ y := le_trans (le_max_right _ _) hya
          have h2 : y ≤ x + δ / 2 := hyb.trans (min_le_right _ _)
          constructor <;> linarith
        have hpos : 0 < P₀ G := by
          calc
            0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.2 (sub_pos.2 hab)
            _ = volume (Set.Icc a b) := (Real.volume_Icc).symm
            _ = P₀ (Set.Icc a b) := by
                rw [Measure.restrict_apply isClosed_Icc.measurableSet,
                  inter_eq_left.2 (hsub.trans inter_subset_right)]
            _ ≤ P₀ G := measure_mono (hsub.trans inter_subset_left)
        have hle1 : P₀ G ≤ 1 := (measure_mono (subset_univ G)).trans_eq hP₀_univ
        have hne_top : P₀ G ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
        have hlim : Tendsto (fun n : ℕ ↦
            (((ε n : ℝ) * Real.log (P₀ G).toReal : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
          refine EReal.tendsto_coe.2 ?_
          have h0 := (NNReal.tendsto_coe.2 tendsto_inv_add_one_nnreal).mul_const
            (Real.log (P₀ G).toReal)
          simpa [ε] using h0
        have heq : (fun n : ℕ ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P₀ G)) =
            fun n : ℕ ↦ (((ε n : ℝ) * Real.log (P₀ G).toReal : ℝ) : EReal) := by
          ext n
          conv_lhs => rw [← ENNReal.ofReal_toReal hne_top]
          rw [ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos hpos.ne' hne_top), ← EReal.coe_mul]
        rw [heq, hlim.liminf_eq]
        exact ereal_neg_nonpos (EReal.coe_ennreal_nonneg _)
      · have htop : (⨅ y ∈ G, I₁ y) = ∞ :=
          le_antisymm le_top (le_iInf₂ fun y hyG ↦ by
            have hnot : y ∉ Set.Icc (0 : ℝ) 1 := fun hyI ↦ hGI ⟨y, hyG, hyI⟩
            simp [I₁, hnot])
        simp [htop]
    · by_cases hFI : (F ∩ Set.Icc 0 1).Nonempty
      · obtain ⟨x, hxF, hxI⟩ := hFI
        have h0 : (⨅ y ∈ F, I₁ y) = 0 :=
          le_antisymm (iInf₂_le_of_le x hxF (by simp [I₁, hxI])) bot_le
        have hev : ∀ᶠ n : ℕ in atTop, ((ε n : ℝ) : EReal) * ENNReal.log (P₀ F) ≤ 0 :=
          Eventually.of_forall fun n ↦ by
            have hle : P₀ F ≤ 1 := (measure_mono (subset_univ F)).trans_eq hP₀_univ
            exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε n).2)
              (ENNReal.log_le_zero_iff.2 hle)
        rw [h0, EReal.coe_ennreal_zero, neg_zero]
        exact limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hev
      · have hzero : P₀ F = 0 := by
          rw [Measure.restrict_apply hF.measurableSet,
            Set.not_nonempty_iff_eq_empty.1 hFI, measure_empty]
        have hev : ∀ᶠ n : ℕ in atTop, ((ε n : ℝ) : EReal) * ENNReal.log (P₀ F) = ⊥ := by
          filter_upwards [eventually_pos_inv_add_one_nnreal] with n hn
          rw [hzero, ENNReal.log_zero]
          exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hn))
        rw [limsup_congr hev, limsup_const]
        exact bot_le
  have hpt : ∀ θ : ℝ, HasLDP atTop ε (fun _ ↦ κ θ) (I₂ θ) := fun θ ↦ by
    simpa [κ, Kernel.deterministic_apply] using
      hasLDP_dirac_of_tendsto eventually_pos_inv_add_one_nnreal
        (tendsto_const_nhds (x := f θ))
  have hnot_lsc : ¬ LowerSemicontinuous (mixtureRate I₁ I₂) := by
    intro hlsc
    have hval : (1 : ℝ≥0∞) < mixtureRate I₁ I₂ (0, 1) := by
      simp [mixtureRate_apply, I₁, I₂, f]
    have hseq : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 2), (1 : ℝ))) atTop (𝓝 (0, 1)) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have hsub : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa [add_assoc, one_add_one_eq_two] using hsub
    have hev := hseq.eventually (hlsc (0, 1) 1 hval)
    obtain ⟨k, hk⟩ := hev.exists
    let xk : ℝ := (1 : ℝ) / ((k : ℝ) + 2)
    have hmem : xk ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hne : xk ≠ 0 := one_div_ne_zero (by positivity)
    have hI₁_z : I₁ xk = 0 := indicator_of_notMem (not_notMem.2 hmem) _
    have hI₂_z : I₂ xk 1 = 0 := by simp [I₂, f, hne]
    have hzero : mixtureRate I₁ I₂ (xk, 1) = 0 := by
      rw [mixtureRate_apply, hI₁_z, hI₂_z, add_zero]
    change (1 : ℝ≥0∞) < mixtureRate I₁ I₂ (xk, 1) at hk
    rw [hzero] at hk
    exact not_lt_zero hk
  exact ⟨hm, hpt, hnot_lsc, fun hw ↦ hnot_lsc hw.lowerSemicontinuous⟩

end Witnesses

end ProbabilityTheory
