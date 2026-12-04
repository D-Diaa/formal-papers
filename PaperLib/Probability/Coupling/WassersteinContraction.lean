module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import TauCeti.Probability.Kernel.Composition.Power

/-!
# Wasserstein Banach Contraction and Stationary Measures for Markov Kernels

This module establishes Banach fixed-point existence, uniqueness, and geometric $W_p$
convergence ($1 \le p < \infty$) for Wasserstein-contractive Markov transition kernels on Polish
metric spaces, building on `TauCeti.WassersteinSpace`, `TauCeti.WassersteinSpace.comp`,
`TauCeti.WassersteinSpace.lipschitzWith_comp`, and `TauCeti.WassersteinSpace.instCompleteSpace`.
It also provides a closed forward-invariant subset restriction theorem, a Lyapunov drift
localization criterion forcing any invariant probability measure onto a sublevel set, bi-Lipschitz
metric transfer for $W_p$ convergence, and affine contraction vs. unit-Lipschitz sharpness
witnesses.

## Main declarations

* `ProbabilityTheory.wassersteinEDist_map_le_of_ae_edist_le`: random-map coupling bound
  $W_p(F_\#\mathbb{P}, G_\#\mathbb{P}) \le a$ from $\mathbb{P}$-a.e. pointwise bound
  $d(F(\omega), G(\omega)) \le a$.
* `ProbabilityTheory.wassersteinEDist_biLip_le`,
  `ProbabilityTheory.wassersteinEDist_biLip_le_of_isProbabilityMeasure`: transfer of $W_p$
  distance across bi-Lipschitz equivalent extended distances.
* `ProbabilityTheory.wassersteinCompMap`,
  `ProbabilityTheory.wassersteinCompMap_apply`,
  `ProbabilityTheory.existsUnique_invariant_wassersteinSpace`,
  `ProbabilityTheory.invariantWassersteinMeasure`,
  `ProbabilityTheory.invariantWassersteinMeasure_invariant`,
  `ProbabilityTheory.eq_invariantWassersteinMeasure_of_invariant`,
  `ProbabilityTheory.dist_pow_comp_invariantWassersteinMeasure_le`,
  `ProbabilityTheory.wassersteinEDist_pow_comp_invariantWassersteinMeasure_le`: Banach fixed-point
  existence, uniqueness, and geometric $W_p$ convergence for $(p, c)$-contractive Markov kernels
  ($c < 1$).
* `ProbabilityTheory.existsUnique_invariant_of_closed_invariant`: restriction to a nonempty closed
  forward-invariant subset $K \subseteq X$, yielding a unique $K$-supported stationary law and
  geometric $W_p$ convergence on $K$.
* `ProbabilityTheory.ae_mem_of_invariant_of_lyapunov`: geometric Foster--Lyapunov drift
  localization forcing every stationary probability measure onto $\{x \mid V(x) \le R\}$.
* `ProbabilityTheory.affineContractionKernel`,
  `ProbabilityTheory.existsUnique_invariant_affineContractionKernel`,
  `ProbabilityTheory.not_invariant_shiftKernel`,
  `ProbabilityTheory.invariant_dirac_id`: contraction witness vs. $c = 1$ non-existence and
  non-uniqueness sharpness witnesses on $\mathbb{R}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section RandomMapCoupling

/-- **Random-map coupling bound.** If $F, G : \Omega \to X$ are measurable maps on a probability
space $(\Omega, \mathbb{P})$ satisfying $d(F(\omega), G(\omega)) \le a$ $\mathbb{P}$-almost
everywhere, then $W_p(F_\#\mathbb{P}, G_\#\mathbb{P}) \le a$ for every exponent
$p \in [0, \infty]$. -/
theorem wassersteinEDist_map_le_of_ae_edist_le {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) {F G : Ω → X}
    (hF : Measurable F) (hG : Measurable G) {a : ℝ≥0∞}
    (hae : ∀ᵐ ω ∂μ, edist (F ω) (G ω) ≤ a) :
    wassersteinEDist p (μ.map F) (μ.map G) ≤ a := by
  have hFG : Measurable fun ω ↦ (F ω, G ω) := hF.prodMk hG
  have hπ : IsCoupling (μ.map fun ω ↦ (F ω, G ω)) (μ.map F) (μ.map G) := by
    refine ⟨?_, ?_⟩
    · change (μ.map fun ω ↦ (F ω, G ω)).map Prod.fst = μ.map F
      rw [Measure.map_map measurable_fst hFG]
      exact Measure.map_congr (.of_forall fun _ ↦ rfl)
    · change (μ.map fun ω ↦ (F ω, G ω)).map Prod.snd = μ.map G
      rw [Measure.map_map measurable_snd hFG]
      exact Measure.map_congr (.of_forall fun _ ↦ rfl)
  have hmap : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (μ.map fun ω ↦ (F ω, G ω)) =
      eLpNorm (fun ω ↦ edist (F ω) (G ω)) p μ :=
    (eLpNorm_map_measure hd.aestronglyMeasurable hFG.aemeasurable).trans
      (eLpNorm_congr_ae (.of_forall fun _ ↦ rfl))
  have hmul : eLpNorm (fun ω ↦ edist (F ω) (G ω)) p μ ≤
      a * eLpNorm (fun _ : Ω ↦ (1 : ℝ)) p μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hd.comp hFG).aestronglyMeasurable
      (hae.mono fun ω hω ↦ by simpa only [eNorm_eq_self, eNorm_one, mul_one] using hω)
  have hone : eLpNorm (fun _ : Ω ↦ (1 : ℝ)) p μ ≤ 1 := by
    by_cases hp0 : p = 0
    · subst hp0
      rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
      exact zero_le_one
    · rw [eLpNorm_const (1 : ℝ) hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ, eNorm_one,
        ENNReal.one_rpow, mul_one]
  exact (wassersteinEDist_le hπ p).trans
    (hmap.trans_le (hmul.trans ((mul_le_mul_of_nonneg_left hone bot_le).trans_eq (mul_one a))))

/-- **Bi-Lipschitz metric transfer for $W_p$.** If two measurable extended distances on $X$
satisfy $d_2(x, y) \le M\,d_1(x, y)$ for all $x, y \in X$ with $M \in \mathbb{R}_{\ge 0}$, then
$W_{p, d_2}(\mu, \nu) \le M\,W_{p, d_1}(\mu, \nu)$ for any two coupled measures $\mu, \nu$ on
$X$. -/
theorem wassersteinEDist_biLip_le {X : Type*} [MeasurableSpace X]
    (inst₁ : EDist X) (inst₂ : EDist X)
    (hd₁ : Measurable fun z : X × X ↦ @edist X inst₁ z.1 z.2)
    (hd₂ : Measurable fun z : X × X ↦ @edist X inst₂ z.1 z.2)
    (p : ℝ≥0∞) {M : ℝ≥0} (hM : ∀ x y : X, @edist X inst₂ x y ≤ (M : ℝ≥0∞) * @edist X inst₁ x y)
    {μ ν : Measure X} (hcoupl : ∃ π, IsCoupling π μ ν) :
    @wassersteinEDist X _ inst₂ p μ ν ≤
      (M : ℝ≥0∞) * @wassersteinEDist X _ inst₁ p μ ν := by
  rcases eq_or_ne M 0 with rfl | hM0
  · obtain ⟨π, hπ⟩ := hcoupl
    simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
    refine le_antisymm ?_ bot_le
    have hle : @wassersteinEDist X _ inst₂ p μ ν ≤
        eLpNorm (fun z : X × X ↦ @edist X inst₂ z.1 z.2) p π :=
      let _ : EDist X := inst₂
      wassersteinEDist_le hπ p
    refine hle.trans_eq ?_
    have hae : (fun z : X × X ↦ (@edist X inst₂ z.1 z.2 : ℝ≥0∞)) =ᵐ[π] 0 :=
      ae_of_all π fun z ↦ by simpa using hM z.1 z.2
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  · by_contra hbound
    have hlt : (M : ℝ≥0∞) * @wassersteinEDist X _ inst₁ p μ ν <
        @wassersteinEDist X _ inst₂ p μ ν := lt_of_not_ge hbound
    have hsource : @wassersteinEDist X _ inst₁ p μ ν <
        @wassersteinEDist X _ inst₂ p μ ν / M := by
      apply (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hM0))
        (Or.inl ENNReal.coe_ne_top)).2
      simpa only [mul_comm] using hlt
    have hex : ∃ π, IsCoupling π μ ν ∧
        eLpNorm (fun z : X × X ↦ @edist X inst₁ z.1 z.2) p π <
          @wassersteinEDist X _ inst₂ p μ ν / M :=
      let _ : EDist X := inst₁
      wassersteinEDist_lt_iff.1 hsource
    obtain ⟨π, hπ, hπlt⟩ := hex
    have hle2 : @wassersteinEDist X _ inst₂ p μ ν ≤
        eLpNorm (fun z : X × X ↦ @edist X inst₂ z.1 z.2) p π :=
      let _ : EDist X := inst₂
      wassersteinEDist_le hπ p
    have hsmul :
        eLpNorm (fun z : X × X ↦ (M : ℝ≥0∞) * @edist X inst₁ z.1 z.2) p π =
          (M : ℝ≥0∞) * eLpNorm (fun z : X × X ↦ @edist X inst₁ z.1 z.2) p π :=
      eLpNorm_const_mul_ennreal hd₁.aestronglyMeasurable
    have hmap : @wassersteinEDist X _ inst₂ p μ ν ≤
        (M : ℝ≥0∞) * eLpNorm (fun z : X × X ↦ @edist X inst₁ z.1 z.2) p π := by
      refine hle2.trans ?_
      rw [← hsmul]
      refine eLpNorm_mono_eNorm hd₂.aestronglyMeasurable fun z ↦ ?_
      simpa only [eNorm_eq_self] using hM z.1 z.2
    have hobj : (M : ℝ≥0∞) * eLpNorm (fun z : X × X ↦ @edist X inst₁ z.1 z.2) p π <
        @wassersteinEDist X _ inst₂ p μ ν := by
      simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hπlt
    exact (not_le_of_gt hobj) hmap

/-- **Bi-Lipschitz metric transfer for probability measures.** -/
theorem wassersteinEDist_biLip_le_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (inst₁ : EDist X) (inst₂ : EDist X)
    (hd₁ : Measurable fun z : X × X ↦ @edist X inst₁ z.1 z.2)
    (hd₂ : Measurable fun z : X × X ↦ @edist X inst₂ z.1 z.2)
    (p : ℝ≥0∞) {M : ℝ≥0} (hM : ∀ x y : X, @edist X inst₂ x y ≤ (M : ℝ≥0∞) * @edist X inst₁ x y)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    @wassersteinEDist X _ inst₂ p μ ν ≤
      (M : ℝ≥0∞) * @wassersteinEDist X _ inst₁ p μ ν :=
  wassersteinEDist_biLip_le inst₁ inst₂ hd₁ hd₂ p hM
    ⟨μ.prod ν, ⟨Measure.fst_prod, Measure.snd_prod⟩⟩

end RandomMapCoupling

section BanachContraction

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Kernel pushforward endomorphism on $P_p(X)$.** Action of a Wasserstein-Lipschitz Markov
kernel $\kappa$ on finite-$p$-moment probability measures. -/
noncomputable def wassersteinCompMap {c : ℝ≥0} (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀)) :
    WassersteinSpace p X → WassersteinSpace p X :=
  fun μ ↦ μ.comp κ hκ hκ₀

/-- Evaluating `ProbabilityTheory.wassersteinCompMap`. -/
@[simp]
theorem wassersteinCompMap_apply {c : ℝ≥0} (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀)) (μ : WassersteinSpace p X) :
    wassersteinCompMap (p := p) κ hκ hκ₀ μ = μ.comp κ hκ hκ₀ := by
  rw [wassersteinCompMap]

private theorem contractingWith_wassersteinCompMap (hp : p ≠ ∞) {c : ℝ≥0} (hc : c < 1)
    (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀)) :
    ContractingWith c (wassersteinCompMap (p := p) κ hκ hκ₀) :=
  ⟨hc, WassersteinSpace.lipschitzWith_comp hp hκ hκ₀⟩

omit [SecondCountableTopology X] [CompleteSpace X] [Fact (1 ≤ p)] in
private lemma nonempty_wassersteinSpace [Nonempty X] : Nonempty (WassersteinSpace p X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨WassersteinSpace.mk ⟨Measure.dirac x₀, inferInstance⟩ (by
    simpa only [ProbabilityMeasure.coe_mk] using hasFiniteMoment_dirac p x₀)⟩

private lemma isFixedPt_wassersteinCompMap_iff {c : ℝ≥0} (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀)) (μ : WassersteinSpace p X) :
    Function.IsFixedPt (wassersteinCompMap (p := p) κ hκ hκ₀) μ ↔
      κ.Invariant ((μ : ProbabilityMeasure X) : Measure X) := by
  rw [Function.IsFixedPt, Kernel.Invariant]
  constructor
  · intro h
    have h1 := congrArg (fun ν : WassersteinSpace p X ↦
      ((ν : ProbabilityMeasure X) : Measure X)) h
    simpa only [wassersteinCompMap_apply, WassersteinSpace.toMeasure_comp] using h1
  · intro h
    apply WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [wassersteinCompMap_apply, WassersteinSpace.toMeasure_comp] using h

private lemma toMeasure_iterate_wassersteinCompMap {c : ℝ≥0} (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀)) (μ : WassersteinSpace p X) :
    ∀ n : ℕ,
      (((wassersteinCompMap (p := p) κ hκ hκ₀)^[n] μ : WassersteinSpace p X) :
        Measure X) =
        ((κ ^ n : Kernel X X) ∘ₘ ((μ : ProbabilityMeasure X) : Measure X))
  | 0 => by
    simp only [Function.iterate_zero, id_eq, pow_zero, Kernel.one_def, Measure.id_comp]
  | n + 1 => by
    rw [Function.iterate_succ_apply', wassersteinCompMap_apply, WassersteinSpace.toMeasure_comp,
      toMeasure_iterate_wassersteinCompMap κ hκ hκ₀ μ n, Nat.add_comm n 1, pow_add, pow_one]
    have hcomp : ((κ * κ ^ n : Kernel X X) ∘ₘ ((μ : ProbabilityMeasure X) : Measure X)) =
        (κ ∘ₘ ((κ ^ n : Kernel X X) ∘ₘ ((μ : ProbabilityMeasure X) : Measure X))) := by
      change ((κ ∘ₖ (κ ^ n)) ∘ₘ ((μ : ProbabilityMeasure X) : Measure X)) = _
      rw [Measure.bind_bind (κ ^ n).aemeasurable κ.aemeasurable]
      congr 1
    exact hcomp.symm

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] [Fact (1 ≤ p)] in
private lemma dist_iterate_fixedPoint_le_of_lipschitzWith {α : Type*} [PseudoMetricSpace α]
    {c : ℝ≥0} {f : α → α} (hf : LipschitzWith c f) {y : α} (hy : Function.IsFixedPt f y)
    (x : α) : ∀ n : ℕ, dist (f^[n] x) y ≤ (c : ℝ) ^ n * dist x y
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    nth_rw 1 [← hy.eq]
    rw [pow_succ', mul_assoc]
    exact (hf.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_iterate_fixedPoint_le_of_lipschitzWith hf hy x n)
        c.coe_nonneg)

/-- **Canonical stationary distribution in $P_p(X)$.** The unique fixed point in
`TauCeti.WassersteinSpace p X` of a $(p, c)$-Wasserstein contractive Markov kernel ($1 \le p <
\infty$, $c < 1$) on a nonempty Polish metric space. -/
noncomputable def invariantWassersteinMeasure [Nonempty X] (hp : p ≠ ∞) {c : ℝ≥0} (hc : c < 1)
    (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀)) :
    WassersteinSpace p X :=
  let _ : Nonempty (WassersteinSpace p X) := nonempty_wassersteinSpace (X := X) (p := p)
  ContractingWith.fixedPoint (wassersteinCompMap (p := p) κ hκ hκ₀)
    (contractingWith_wassersteinCompMap hp hc κ hκ hκ₀)

/-- The canonical fixed point `ProbabilityTheory.invariantWassersteinMeasure` is
$\kappa$-invariant. -/
theorem invariantWassersteinMeasure_invariant [Nonempty X] (hp : p ≠ ∞) {c : ℝ≥0} (hc : c < 1)
    (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀)) :
    κ.Invariant
      ((invariantWassersteinMeasure hp hc κ hκ hκ₀ : ProbabilityMeasure X) : Measure X) := by
  let _ : Nonempty (WassersteinSpace p X) := nonempty_wassersteinSpace (X := X) (p := p)
  have hC : ContractingWith c (wassersteinCompMap (p := p) κ hκ hκ₀) :=
    contractingWith_wassersteinCompMap hp hc κ hκ hκ₀
  exact (isFixedPt_wassersteinCompMap_iff κ hκ hκ₀ _).mp hC.fixedPoint_isFixedPt

/-- **Uniqueness of the finite-moment stationary distribution.** Every $\kappa$-invariant
probability measure with finite $p$-moment equals
`ProbabilityTheory.invariantWassersteinMeasure`. -/
theorem eq_invariantWassersteinMeasure_of_invariant [Nonempty X] (hp : p ≠ ∞) {c : ℝ≥0}
    (hc : c < 1) (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀))
    (ν : WassersteinSpace p X)
    (hν : κ.Invariant ((ν : ProbabilityMeasure X) : Measure X)) :
    ν = invariantWassersteinMeasure hp hc κ hκ hκ₀ := by
  let _ : Nonempty (WassersteinSpace p X) := nonempty_wassersteinSpace (X := X) (p := p)
  have hC : ContractingWith c (wassersteinCompMap (p := p) κ hκ hκ₀) :=
    contractingWith_wassersteinCompMap hp hc κ hκ hκ₀
  exact hC.fixedPoint_unique ((isFixedPt_wassersteinCompMap_iff κ hκ hκ₀ ν).mpr hν)

/-- **Banach fixed-point theorem on Wasserstein space.** On a nonempty Polish metric space, a
Markov kernel $\kappa$ with $W_p(\kappa(x, \cdot), \kappa(y, \cdot)) \le c\,d(x, y)$ ($1 \le p <
\infty$, $c < 1$) and at least one finite-$p$-moment row admits a unique $\kappa$-invariant
probability distribution in $P_p(X)$. -/
theorem existsUnique_invariant_wassersteinSpace [Nonempty X] (hp : p ≠ ∞) {c : ℝ≥0} (hc : c < 1)
    (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀)) :
    ∃! π : WassersteinSpace p X, κ.Invariant ((π : ProbabilityMeasure X) : Measure X) :=
  ⟨invariantWassersteinMeasure hp hc κ hκ hκ₀,
    invariantWassersteinMeasure_invariant hp hc κ hκ hκ₀,
    eq_invariantWassersteinMeasure_of_invariant hp hc κ hκ hκ₀⟩

/-- **Geometric $W_p$ convergence to equilibrium (real metric form).** -/
theorem dist_pow_comp_invariantWassersteinMeasure_le [Nonempty X] (hp : p ≠ ∞)
    {c : ℝ≥0} (hc : c < 1) (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀))
    (μ : WassersteinSpace p X) (n : ℕ) :
    dist ((wassersteinCompMap (p := p) κ hκ hκ₀)^[n] μ)
      (invariantWassersteinMeasure hp hc κ hκ hκ₀) ≤
      (c : ℝ) ^ n * dist μ (invariantWassersteinMeasure hp hc κ hκ hκ₀) := by
  let _ : Nonempty (WassersteinSpace p X) := nonempty_wassersteinSpace (X := X) (p := p)
  have hC : ContractingWith c (wassersteinCompMap (p := p) κ hκ hκ₀) :=
    contractingWith_wassersteinCompMap hp hc κ hκ hκ₀
  exact dist_iterate_fixedPoint_le_of_lipschitzWith hC.toLipschitzWith hC.fixedPoint_isFixedPt μ n

/-- **Geometric $W_p$ convergence to equilibrium (extended distance form).** For every
$\mu \in P_p(X)$ and $n \in \mathbb{N}$,
$W_p(\kappa^n \circ_{\mathrm{m}} \mu, \pi) \le c^n\,W_p(\mu, \pi)$. -/
theorem wassersteinEDist_pow_comp_invariantWassersteinMeasure_le [Nonempty X] (hp : p ≠ ∞)
    {c : ℝ≥0} (hc : c < 1) (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ : X, HasFiniteMoment p (κ x₀))
    (μ : WassersteinSpace p X) (n : ℕ) :
    wassersteinEDist p ((κ ^ n : Kernel X X) ∘ₘ ((μ : ProbabilityMeasure X) : Measure X))
      ((invariantWassersteinMeasure hp hc κ hκ hκ₀ : ProbabilityMeasure X) : Measure X) ≤
      (c : ℝ≥0∞) ^ n * wassersteinEDist p ((μ : ProbabilityMeasure X) : Measure X)
        ((invariantWassersteinMeasure hp hc κ hκ hκ₀ : ProbabilityMeasure X) : Measure X) := by
  have hdist := dist_pow_comp_invariantWassersteinMeasure_le hp hc κ hκ hκ₀ μ n
  rw [← toMeasure_iterate_wassersteinCompMap κ hκ hκ₀ μ n,
    ← WassersteinSpace.edist_def,
    ← WassersteinSpace.edist_def _ (invariantWassersteinMeasure hp hc κ hκ hκ₀),
    edist_dist, edist_dist, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_pow, ← ENNReal.ofReal_mul (pow_nonneg c.coe_nonneg n)]
  exact ENNReal.ofReal_le_ofReal hdist

end BanachContraction

section ClosedInvariantRestriction

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
private lemma pow_map_coe_eq_of_closed_invariant {K : Set X} (hK : MeasurableSet K)
    {projK : X → K} (hproj_meas : Measurable projK) (hproj_coe : ∀ u : K, projK u.1 = u)
    (κ : Kernel X X) [IsMarkovKernel κ]
    (hK_inv : ∀ x ∈ K, ∀ᵐ y ∂(κ x), y ∈ K)
    (κK : Kernel K K) (hκK_apply : ∀ u : K, κK u = (κ u.1).map projK) :
    ∀ (n : ℕ) (ρ : Measure K) [IsProbabilityMeasure ρ],
      (((κK ^ n : Kernel K K) ∘ₘ ρ).map Subtype.val) =
        ((κ ^ n : Kernel X X) ∘ₘ (ρ.map Subtype.val))
  | 0, ρ, _ => by
    simp only [pow_zero, Kernel.one_def, Measure.id_comp]
  | n + 1, ρ, hρ => by
    have : IsMarkovKernel κK := ⟨fun u ↦ by
      rw [hκK_apply]
      exact (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).2 inferInstance⟩
    have h1 : (((κK ^ (n + 1) : Kernel K K) ∘ₘ ρ)) =
        ((κK ^ n : Kernel K K) ∘ₘ (κK ∘ₘ ρ)) := by
      rw [pow_add, pow_one]
      change (((κK ^ n) ∘ₖ κK) ∘ₘ ρ) = _
      rw [Measure.bind_bind κK.aemeasurable (κK ^ n).aemeasurable]
      congr 1
    have h2 : (((κ ^ (n + 1) : Kernel X X) ∘ₘ (ρ.map Subtype.val))) =
        ((κ ^ n : Kernel X X) ∘ₘ (κ ∘ₘ (ρ.map Subtype.val))) := by
      rw [pow_add, pow_one]
      change (((κ ^ n) ∘ₖ κ) ∘ₘ (ρ.map Subtype.val)) = _
      rw [Measure.bind_bind κ.aemeasurable (κ ^ n).aemeasurable]
      congr 1
    rw [h1, h2]
    have : IsProbabilityMeasure (κK ∘ₘ ρ) := inferInstance
    rw [pow_map_coe_eq_of_closed_invariant hK hproj_meas hproj_coe κ hK_inv κK hκK_apply n
      (κK ∘ₘ ρ)]
    congr 1
    rw [Measure.map_bind κK.aemeasurable measurable_subtype_coe.aemeasurable,
      Measure.bind_map measurable_subtype_coe.aemeasurable κ.aemeasurable]
    refine Measure.bind_congr_right (.of_forall fun u ↦ ?_)
    dsimp only
    rw [hκK_apply, Measure.map_map measurable_subtype_coe hproj_meas]
    exact (Measure.map_congr (g := id) ((hK_inv u.1 u.2).mono fun y hy ↦
      congrArg Subtype.val (hproj_coe ⟨y, hy⟩))).trans Measure.map_id

/-- **Closed forward-invariant subset restriction.** Let $K \subseteq X$ be a nonempty closed set
that is almost surely forward invariant under $\kappa$. If $\kappa$ is $(p, c)$-Wasserstein
contractive on $K$ ($1 \le p < \infty$, $c < 1$) and $\kappa(x_0, \cdot)$ has finite $p$-moment
for some $x_0 \in K$, then $\kappa$ admits a stationary probability measure $\pi$ supported on $K$
($\pi(K^c) = 0$) with finite $p$-moment, which is unique among all $K$-supported finite-moment
invariant probability measures and attracts every $K$-supported finite-moment initial law
geometrically in $W_p$. -/
theorem existsUnique_invariant_of_closed_invariant (hp : p ≠ ∞) {K : Set X}
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty) {c : ℝ≥0} (hc : c < 1)
    (κ : Kernel X X) [IsMarkovKernel κ]
    (hK_inv : ∀ x ∈ K, ∀ᵐ y ∂(κ x), y ∈ K)
    (hκ : ∀ x ∈ K, ∀ y ∈ K, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y)
    (hκ₀ : ∃ x₀ ∈ K, HasFiniteMoment p (κ x₀)) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧ π Kᶜ = 0 ∧ HasFiniteMoment p π ∧
      κ.Invariant π ∧
      (∀ ν : Measure X, IsProbabilityMeasure ν → ν Kᶜ = 0 → HasFiniteMoment p ν →
        κ.Invariant ν → ν = π) ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ → μ Kᶜ = 0 → HasFiniteMoment p μ →
        ∀ n : ℕ, wassersteinEDist p ((κ ^ n : Kernel X X) ∘ₘ μ) π ≤
          (c : ℝ≥0∞) ^ n * wassersteinEDist p μ π) := by
  have : Nonempty K := hK_ne.to_subtype
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : BorelSpace K := Subtype.borelSpace (· ∈ K)
  obtain ⟨xbase, hxbase⟩ := hK_ne
  let kbase : K := ⟨xbase, hxbase⟩
  have hcoe_emb : MeasurableEmbedding (Subtype.val : K → X) :=
    MeasurableEmbedding.subtype_coe hK_closed.measurableSet
  have hcoe_iso : Isometry (Subtype.val : K → X) := isometry_subtype_coe
  let projK : X → K := Function.extend Subtype.val id fun _ ↦ kbase
  have hproj_meas : Measurable projK :=
    hcoe_emb.measurable_extend measurable_id measurable_const
  have hproj_coe : ∀ u : K, projK u.1 = u :=
    fun u ↦ Subtype.val_injective.extend_apply id (fun _ ↦ kbase) u
  have hproj_mem : ∀ x : X, x ∈ K → (projK x : X) = x := fun x hx ↦
    congrArg Subtype.val (hproj_coe ⟨x, hx⟩)
  let κK : Kernel K K := (κ.comap Subtype.val measurable_subtype_coe).map projK
  have : IsMarkovKernel κK := by
    refine ⟨fun u ↦ ?_⟩
    rw [Kernel.map_apply _ hproj_meas, Kernel.comap_apply]
    exact (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).2 inferInstance
  have hκK_apply : ∀ u : K, κK u = (κ u.1).map projK := fun u ↦ by
    rw [Kernel.map_apply _ hproj_meas, Kernel.comap_apply]
  have hκK_contr : ∀ u v : K, wassersteinEDist p (κK u) (κK v) ≤ (c : ℝ≥0∞) * edist u v := by
    intro u v
    have hle : wassersteinEDist p (κK u) (κK v) ≤ wassersteinEDist p (κ u.1) (κ v.1) := by
      refine le_wassersteinEDist fun σ hσ ↦ ?_
      have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
      have hmap_meas : Measurable (Prod.map projK projK) := hproj_meas.prodMap hproj_meas
      have hσK : IsCoupling (σ.map (Prod.map projK projK)) (κK u) (κK v) := by
        refine ⟨?_, ?_⟩
        · change (σ.map (Prod.map projK projK)).map Prod.fst = κK u
          rw [Measure.map_map measurable_fst hmap_meas]
          have hcomp : Prod.fst ∘ Prod.map projK projK = projK ∘ Prod.fst := rfl
          rw [hcomp, ← Measure.map_map hproj_meas measurable_fst]
          change σ.fst.map projK = κK u
          rw [hσ.fst_eq, hκK_apply]
        · change (σ.map (Prod.map projK projK)).map Prod.snd = κK v
          rw [Measure.map_map measurable_snd hmap_meas]
          have hcomp : Prod.snd ∘ Prod.map projK projK = projK ∘ Prod.snd := rfl
          rw [hcomp, ← Measure.map_map hproj_meas measurable_snd]
          change σ.snd.map projK = κK v
          rw [hσ.snd_eq, hκK_apply]
      refine (wassersteinEDist_le hσK p).trans ?_
      rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hmap_meas.aemeasurable]
      have hae1 : ∀ᵐ z ∂σ, z.1 ∈ K := by
        refine ae_iff.2 ?_
        change σ (Prod.fst ⁻¹' Kᶜ) = 0
        rw [← Measure.fst_apply hK_closed.measurableSet.compl, hσ.fst_eq]
        exact ae_iff.1 (hK_inv u.1 u.2)
      have hae2 : ∀ᵐ z ∂σ, z.2 ∈ K := by
        refine ae_iff.2 ?_
        change σ (Prod.snd ⁻¹' Kᶜ) = 0
        rw [← Measure.snd_apply hK_closed.measurableSet.compl, hσ.snd_eq]
        exact ae_iff.1 (hK_inv v.1 v.2)
      have hae_eq :
          ((fun z : K × K ↦ edist z.1 z.2) ∘ Prod.map projK projK) =ᵐ[σ]
            (fun z : X × X ↦ edist z.1 z.2) := by
        filter_upwards [hae1, hae2] with z hz1 hz2
        change edist (projK z.1) (projK z.2) = edist z.1 z.2
        rw [Subtype.edist_eq (projK z.1) (projK z.2), hproj_mem z.1 hz1, hproj_mem z.2 hz2]
      exact (eLpNorm_congr_ae hae_eq).le
    exact hle.trans (hκ u.1 u.2 v.1 v.2)
  have hκK₀ : ∃ u₀ : K, HasFiniteMoment p (κK u₀) := by
    obtain ⟨x₀, hx₀, hmom₀⟩ := hκ₀
    obtain ⟨y₀, hy₀⟩ := hasFiniteMoment_def.mp hmom₀
    refine ⟨⟨x₀, hx₀⟩, hasFiniteMoment_def.2 ⟨kbase, ?_⟩⟩
    rw [hκK_apply, memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
      hproj_meas.aemeasurable]
    have hconst : MemLp (fun _ : X ↦ edist y₀ kbase.1) p (κ x₀) :=
      memLp_const_eNorm (c := edist y₀ kbase.1) (edist_ne_top y₀ kbase.1)
    refine (hy₀.add hconst).of_le_eNorm
      (measurable_edist_right.comp hproj_meas).aestronglyMeasurable ?_
    filter_upwards [hK_inv x₀ hx₀] with y hy
    simp only [Function.comp_apply, eNorm_eq_self, Pi.add_apply]
    calc edist kbase (projK y)
        = edist kbase.1 (projK y : X) := Subtype.edist_eq _ _
      _ = edist kbase.1 y := by rw [hproj_mem y hy]
      _ = edist y kbase.1 := edist_comm _ _
      _ ≤ edist y y₀ + edist y₀ kbase.1 := edist_triangle y y₀ kbase.1
      _ = edist y₀ y + edist y₀ kbase.1 := by rw [edist_comm y y₀]
  let πK : WassersteinSpace p K := invariantWassersteinMeasure hp hc κK hκK_contr hκK₀
  let π : Measure X := ((πK : ProbabilityMeasure K) : Measure K).map Subtype.val
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have hπ_supp : π Kᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe hK_closed.measurableSet.compl]
    have hempty : (Subtype.val : K → X) ⁻¹' Kᶜ = ∅ := by
      ext u; simp
    rw [hempty, measure_empty]
  have hπ_mom : HasFiniteMoment p π :=
    πK.hasFiniteMoment.map (fun _ ↦ measurable_edist_right)
      measurable_subtype_coe hcoe_iso.lipschitzWith
  have hπ_inv : κ.Invariant π := by
    rw [Kernel.Invariant]
    have hpow := pow_map_coe_eq_of_closed_invariant hK_closed.measurableSet hproj_meas
      hproj_coe κ hK_inv κK hκK_apply 1 ((πK : ProbabilityMeasure K) : Measure K)
    simp only [pow_one] at hpow
    rw [← hpow]
    congr 1
    exact (invariantWassersteinMeasure_invariant hp hc κK hκK_contr hκK₀).def
  have pull_back : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      ν Kᶜ = 0 → HasFiniteMoment p ν →
        ∃ νK : WassersteinSpace p K,
          ((νK : ProbabilityMeasure K) : Measure K).map Subtype.val = ν := by
    intro ν hν_prob hν_supp hν_mom
    have hν_ae : ∀ᵐ x ∂ν, x ∈ K := ae_iff.2 hν_supp
    have hmap_eq : (ν.map projK).map Subtype.val = ν := by
      rw [Measure.map_map measurable_subtype_coe hproj_meas]
      exact (Measure.map_congr (hν_ae.mono fun x hx ↦ hproj_mem x hx)).trans Measure.map_id
    have hνK_mom : HasFiniteMoment p (ν.map projK) := by
      obtain ⟨y₀, hy₀⟩ := hasFiniteMoment_def.mp hν_mom
      refine hasFiniteMoment_def.2 ⟨kbase, ?_⟩
      rw [memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
        hproj_meas.aemeasurable]
      have hconst : MemLp (fun _ : X ↦ edist y₀ kbase.1) p ν :=
        memLp_const_eNorm (c := edist y₀ kbase.1) (edist_ne_top y₀ kbase.1)
      refine (hy₀.add hconst).of_le_eNorm
        (measurable_edist_right.comp hproj_meas).aestronglyMeasurable ?_
      filter_upwards [hν_ae] with x hx
      simp only [Function.comp_apply, eNorm_eq_self, Pi.add_apply]
      calc edist kbase (projK x)
          = edist kbase.1 (projK x : X) := Subtype.edist_eq _ _
        _ = edist kbase.1 x := by rw [hproj_mem x hx]
        _ = edist x kbase.1 := edist_comm _ _
        _ ≤ edist x y₀ + edist y₀ kbase.1 := edist_triangle x y₀ kbase.1
        _ = edist y₀ x + edist y₀ kbase.1 := by rw [edist_comm x y₀]
    let νK_prob : ProbabilityMeasure K :=
      ⟨ν.map projK, (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).2 inferInstance⟩
    have hνK_mom' : HasFiniteMoment p (νK_prob : Measure K) := hνK_mom
    refine ⟨WassersteinSpace.mk νK_prob hνK_mom', ?_⟩
    rw [WassersteinSpace.coe_mk]
    exact hmap_eq
  refine ⟨π, hπ_prob, hπ_supp, hπ_mom, hπ_inv, ?_, ?_⟩
  · intro ν hν_prob hν_supp hν_mom hν_inv
    obtain ⟨νK, hνK_map⟩ := pull_back ν hν_supp hν_mom
    have hνK_inv : κK.Invariant ((νK : ProbabilityMeasure K) : Measure K) := by
      rw [Kernel.Invariant]
      apply hcoe_emb.map_injective
      have hpow := pow_map_coe_eq_of_closed_invariant hK_closed.measurableSet hproj_meas
        hproj_coe κ hK_inv κK hκK_apply 1 ((νK : ProbabilityMeasure K) : Measure K)
      simp only [pow_one] at hpow
      rw [hpow, hνK_map]
      exact hν_inv.def
    have h_eq := eq_invariantWassersteinMeasure_of_invariant hp hc κK hκK_contr hκK₀ νK hνK_inv
    rw [← hνK_map, h_eq]
  · intro μ hμ_prob hμ_supp hμ_mom n
    obtain ⟨μK, hμK_map⟩ := pull_back μ hμ_supp hμ_mom
    have hpow := pow_map_coe_eq_of_closed_invariant hK_closed.measurableSet hproj_meas
      hproj_coe κ hK_inv κK hκK_apply n ((μK : ProbabilityMeasure K) : Measure K)
    rw [← hμK_map, ← hpow, wassersteinEDist_map_eq hcoe_emb hcoe_iso,
      wassersteinEDist_map_eq hcoe_emb hcoe_iso]
    exact wassersteinEDist_pow_comp_invariantWassersteinMeasure_le hp hc κK hκK_contr hκK₀ μK n

end ClosedInvariantRestriction

section LyapunovLocalization

variable {X : Type*} [MeasurableSpace X]

private lemma ae_le_pow_lyapunov (κ : Kernel X X) [IsMarkovKernel κ]
    {V : X → ℝ} (hV : Measurable V) {R ρ : ℝ} (hρ0 : 0 ≤ ρ) {m : ℕ}
    (hdrift : ∀ x : X, ∀ᵐ y ∂((κ ^ m : Kernel X X) x), V y ≤ ρ * V x + (1 - ρ) * R) :
    ∀ (k : ℕ) (x : X),
      ∀ᵐ y ∂((κ ^ (k * m) : Kernel X X) x), V y ≤ ρ ^ k * V x + (1 - ρ ^ k) * R
  | 0, x => by
    simp only [zero_mul, pow_zero, Kernel.one_def, Kernel.id_apply, one_mul, sub_self, zero_mul,
      add_zero]
    exact (ae_dirac_iff (hV measurableSet_Iic)).2 le_rfl
  | k + 1, x => by
    have hmul : (k + 1) * m = m + k * m := by ring
    have hker : (κ ^ (m + k * m) : Kernel X X) = (κ ^ m) ∘ₖ (κ ^ (k * m)) := pow_add κ m (k * m)
    rw [hmul, hker, Kernel.comp_apply]
    have hs : MeasurableSet {z : X | V z ≤ ρ ^ (k + 1) * V x + (1 - ρ ^ (k + 1)) * R} :=
      hV measurableSet_Iic
    refine ae_iff.2 ?_
    change ((κ ^ m : Kernel X X) ∘ₘ ((κ ^ (k * m) : Kernel X X) x))
      {z : X | V z ≤ ρ ^ (k + 1) * V x + (1 - ρ ^ (k + 1)) * R}ᶜ = 0
    rw [Measure.bind_apply hs.compl (κ ^ m).aemeasurable]
    refine (lintegral_eq_zero_iff' (Kernel.measurable_coe (κ ^ m) hs.compl).aemeasurable).2 ?_
    filter_upwards [ae_le_pow_lyapunov κ hV hρ0 hdrift k x] with y hy
    have hsub : {z : X | ¬ (V z ≤ ρ ^ (k + 1) * V x + (1 - ρ ^ (k + 1)) * R)} ⊆
        {z : X | ¬ (V z ≤ ρ * V y + (1 - ρ) * R)} := by
      intro z hz hzm
      apply hz
      calc V z ≤ ρ * V y + (1 - ρ) * R := hzm
        _ ≤ ρ * (ρ ^ k * V x + (1 - ρ ^ k) * R) + (1 - ρ) * R := by gcongr
        _ = ρ ^ (k + 1) * V x + (1 - ρ ^ (k + 1)) * R := by ring
    exact measure_mono_null hsub (ae_iff.1 (hdrift y))

private lemma invariant_pow {κ : Kernel X X} {ν : Measure X} (hν : κ.Invariant ν) :
    ∀ n : ℕ, (κ ^ n : Kernel X X).Invariant ν
  | 0 => by
    rw [Kernel.Invariant, pow_zero, Kernel.one_def]
    exact Measure.id_comp
  | n + 1 => by
    rw [Kernel.Invariant]
    have hker : (κ ^ (n + 1) : Kernel X X) = (κ ^ n) * κ := by rw [pow_add, pow_one]
    rw [hker]
    have hcomp : ((κ ^ n * κ : Kernel X X) ∘ₘ ν) = (κ ^ n : Kernel X X) ∘ₘ (κ ∘ₘ ν) := by
      change ((κ ^ n) ∘ₖ κ) ∘ₘ ν = _
      rw [Measure.bind_bind κ.aemeasurable (κ ^ n).aemeasurable]
      congr 1
    rw [hcomp, hν.def]
    exact (invariant_pow hν n).def

/-- **Geometric Foster--Lyapunov drift localization.** If $V : X \to \mathbb{R}$ is measurable
and some power $\kappa^m$ satisfies $V(y) \le \rho\,V(x) + (1 - \rho)\,R$
$\kappa^m(x, \cdot)$-almost surely with $0 \le \rho < 1$ and $R \in \mathbb{R}$, then every
$\kappa$-invariant probability measure $\nu$ satisfies $V(x) \le R$ $\nu$-almost surely (even
without a priori integrability of $V$ under $\nu$). -/
theorem ae_mem_of_invariant_of_lyapunov {κ : Kernel X X} [IsMarkovKernel κ]
    {V : X → ℝ} (hV : Measurable V) {R ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ)
    (hdrift : ∀ x : X, ∀ᵐ y ∂((κ ^ m : Kernel X X) x), V y ≤ ρ * V x + (1 - ρ) * R)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : κ.Invariant ν) :
    ∀ᵐ x ∂ν, V x ≤ R := by
  have hstep : ∀ ε : ℝ, 0 < ε → ν {z : X | R + ε < V z} = 0 := by
    intro ε hε
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have htend : Tendsto (fun M : ℕ ↦ ν {x : X | (M : ℝ) < V x}) atTop (𝓝 0) := by
      have hinter : (⋂ M : ℕ, {x : X | (M : ℝ) < V x}) = ∅ := by
        ext x
        simp only [mem_iInter, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
          not_lt]
        exact exists_nat_ge (V x)
      have hempty : ν (⋂ M : ℕ, {x : X | (M : ℝ) < V x}) = 0 := by
        rw [hinter, measure_empty]
      rw [← hempty]
      refine tendsto_measure_iInter_atTop
        (fun M ↦ (hV measurableSet_Ioi).nullMeasurableSet)
        (fun a b hab x (hx : (b : ℝ) < V x) ↦ (Nat.cast_le.mpr hab).trans_lt hx)
        ⟨0, measure_ne_top ν _⟩
    obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hδ))).exists
    have hpow_lim : Tendsto (fun k : ℕ ↦ ρ ^ k * ((M : ℝ) - R)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ((M : ℝ) - R)
    obtain ⟨k, hk⟩ := (hpow_lim.eventually (gt_mem_nhds hε)).exists
    have hk_le : ρ ^ k * ((M : ℝ) - R) ≤ ε := hk.le
    have hinv_km : ((κ ^ (k * m) : Kernel X X) ∘ₘ ν) = ν := (invariant_pow hν (k * m)).def
    have hsε : MeasurableSet {z : X | R + ε < V z} := hV measurableSet_Ioi
    calc ν {z : X | R + ε < V z}
        = ((κ ^ (k * m) : Kernel X X) ∘ₘ ν) {z : X | R + ε < V z} := by rw [hinv_km]
      _ = ∫⁻ x, ((κ ^ (k * m) : Kernel X X) x) {z : X | R + ε < V z} ∂ν :=
          Measure.bind_apply hsε (κ ^ (k * m)).aemeasurable
      _ ≤ ∫⁻ x, {x' : X | (M : ℝ) < V x'}.indicator 1 x ∂ν := by
          refine lintegral_mono_ae (.of_forall fun x ↦ ?_)
          by_cases hx : (M : ℝ) < V x
          · have hx' : x ∈ {x' : X | (M : ℝ) < V x'} := hx
            simp only [indicator_of_mem hx', Pi.one_apply]
            exact prob_le_one
          · have hx' : x ∉ {x' : X | (M : ℝ) < V x'} := hx
            simp only [indicator_of_notMem hx', nonpos_iff_eq_zero]
            have hx_le : V x ≤ (M : ℝ) := not_lt.mp hx
            have hae := ae_le_pow_lyapunov κ hV hρ0 hdrift k x
            have hsub : {z : X | R + ε < V z} ⊆
                {z : X | ¬ (V z ≤ ρ ^ k * V x + (1 - ρ ^ k) * R)} := by
              intro z hz hle
              change R + ε < V z at hz
              have hdiff : ρ ^ k * (V x - R) ≤ ρ ^ k * ((M : ℝ) - R) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right hx_le R) (pow_nonneg hρ0 k)
              have hid : ρ ^ k * V x + (1 - ρ ^ k) * R = R + ρ ^ k * (V x - R) := by ring
              linarith
            exact measure_mono_null hsub (ae_iff.1 hae)
      _ = ν {x : X | (M : ℝ) < V x} := lintegral_indicator_one (hV measurableSet_Ioi)
      _ ≤ (δ : ℝ≥0∞) := hM.le
      _ ≤ 0 + (δ : ℝ≥0∞) := le_add_left le_rfl
  have hunion : {z : X | R < V z} = ⋃ n : ℕ, {z : X | R + 1 / ((n : ℝ) + 1) < V z} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  refine ae_iff.2 ?_
  have hnot : {z : X | ¬ (V z ≤ R)} = {z : X | R < V z} := by
    ext z; simp [not_le]
  rw [hnot, hunion, measure_iUnion_null_iff]
  intro n
  exact hstep (1 / ((n : ℝ) + 1)) (by positivity)

end LyapunovLocalization

section ContractionWitnesses

/-- **Affine contraction Markov kernel on $\mathbb{R}$.** Given a slope $c \in \mathbb{R}$ and a
probability law $\nu$ on $\mathbb{R}$, maps $x$ to the law of $c x + Z$ where $Z \sim \nu$. -/
noncomputable def affineContractionKernel (c : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Kernel ℝ ℝ :=
  Kernel.mk (fun x ↦ ν.map (fun z ↦ c * x + z)) <| by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmeas : ∀ x : ℝ, Measurable (fun z : ℝ ↦ c * x + z) := fun x ↦
      measurable_const.add measurable_id
    have heq : (fun x : ℝ ↦ (ν.map (fun z ↦ c * x + z)) s) =
        fun x : ℝ ↦ ∫⁻ z : ℝ, s.indicator 1 (c * x + z) ∂ν := by
      ext x
      rw [Measure.map_apply (hmeas x) hs, ← lintegral_indicator_one (hs.preimage (hmeas x))]
      rfl
    rw [heq]
    exact ((measurable_const.indicator hs).comp
      ((measurable_const.mul measurable_fst).add measurable_snd)).lintegral_prod_right'

/-- Evaluating `ProbabilityTheory.affineContractionKernel` at `x : ℝ`. -/
@[simp]
theorem affineContractionKernel_apply (c : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    affineContractionKernel c ν x = ν.map (fun z ↦ c * x + z) := by
  rw [affineContractionKernel]
  rfl

instance instIsMarkovKernel_affineContractionKernel (c : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsMarkovKernel (affineContractionKernel c ν) :=
  ⟨fun x ↦ by
    rw [affineContractionKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

/-- **Existence and uniqueness of equilibrium for strict affine contractions.** When $|c| < 1$
and $\nu$ has finite second moment, `ProbabilityTheory.affineContractionKernel c ν` admits a
unique stationary distribution in $P_2(\mathbb{R})$. -/
theorem existsUnique_invariant_affineContractionKernel {c : ℝ} (hc : |c| < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : HasFiniteMoment 2 ν) :
    ∃! π : WassersteinSpace 2 ℝ,
      (affineContractionKernel c ν).Invariant ((π : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hc_nn : ‖c‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    exact hc
  have hκ : ∀ x y : ℝ,
      wassersteinEDist 2 (affineContractionKernel c ν x) (affineContractionKernel c ν y) ≤
        (‖c‖₊ : ℝ≥0∞) * edist x y := by
    intro x y
    rw [affineContractionKernel_apply, affineContractionKernel_apply]
    refine wassersteinEDist_map_le_of_ae_edist_le measurable_edist 2
      (by fun_prop) (by fun_prop) (.of_forall fun z ↦ ?_)
    have hcoe : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal |c| := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
    rw [edist_dist, Real.dist_eq, show (c * x + z) - (c * y + z) = c * (x - y) by ring,
      abs_mul, ENNReal.ofReal_mul (abs_nonneg c), ← Real.dist_eq, ← edist_dist, hcoe]
  have hκ₀ : ∃ x₀ : ℝ, HasFiniteMoment 2 (affineContractionKernel c ν x₀) := by
    refine ⟨0, ?_⟩
    rw [affineContractionKernel_apply]
    simpa using hν
  exact existsUnique_invariant_wassersteinSpace (by simp) hc_nn (affineContractionKernel c ν)
    hκ hκ₀

/-- **Deterministic unit-shift kernel on $\mathbb{R}$.** A unit-Lipschitz ($c = 1$) Markov kernel
with no invariant probability measure. -/
noncomputable def shiftKernel : Kernel ℝ ℝ :=
  Kernel.deterministic (fun x : ℝ ↦ x + 1) (measurable_id.add_const 1)

/-- Evaluating `ProbabilityTheory.shiftKernel` at `x : ℝ`. -/
@[simp]
theorem shiftKernel_apply (x : ℝ) : shiftKernel x = Measure.dirac (x + 1) :=
  Kernel.deterministic_apply _ x

/-- **Sharpness at $c = 1$ (non-existence).** `ProbabilityTheory.shiftKernel` is $1$-Wasserstein
nonexpansive ($c = 1$) yet admits no invariant probability measure on $\mathbb{R}$. -/
theorem not_invariant_shiftKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ¬ shiftKernel.Invariant ν := by
  intro hinv
  have hmap : ν.map (fun x : ℝ ↦ x + 1) = ν := by
    simpa only [Kernel.Invariant, shiftKernel, Measure.deterministic_comp_eq_map] using hinv.def
  have hIco : ∀ k : ℤ, ν (Ico (k : ℝ) ((k : ℝ) + 1)) = ν (Ico (0 : ℝ) 1) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Ico ((n + 1 : ℤ) : ℝ) (((n + 1 : ℤ) : ℝ) + 1) =
          Ico ((n : ℤ) : ℝ) ((n : ℤ) + 1) := by
        ext x; simp only [mem_preimage, mem_Ico, Int.cast_add, Int.cast_one]; constructor <;>
          intro h <;> constructor <;> linarith
      calc ν (Ico ((n + 1 : ℤ) : ℝ) (((n + 1 : ℤ) : ℝ) + 1))
          = (ν.map (fun x : ℝ ↦ x + 1))
              (Ico ((n + 1 : ℤ) : ℝ) (((n + 1 : ℤ) : ℝ) + 1)) := by rw [hmap]
        _ = ν ((fun x : ℝ ↦ x + 1) ⁻¹'
              Ico ((n + 1 : ℤ) : ℝ) (((n + 1 : ℤ) : ℝ) + 1)) :=
            Measure.map_apply (measurable_id.add_const 1) measurableSet_Ico
        _ = ν (Ico ((n : ℤ) : ℝ) ((n : ℤ) + 1)) := by rw [hpre]
        _ = ν (Ico (0 : ℝ) 1) := ih
    | pred n ih =>
      have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Ico ((-n : ℤ) : ℝ) (((-n : ℤ) : ℝ) + 1) =
          Ico (((-n - 1 : ℤ) : ℝ)) (((-n - 1 : ℤ) : ℝ) + 1) := by
        ext x; simp only [mem_preimage, mem_Ico, Int.cast_neg, Int.cast_natCast, Int.cast_sub,
          Int.cast_one]; constructor <;> intro h <;> constructor <;> linarith
      have h1 : ν (Ico ((-n : ℤ) : ℝ) (((-n : ℤ) : ℝ) + 1)) =
          ν (Ico (((-n - 1 : ℤ) : ℝ)) (((-n - 1 : ℤ) : ℝ) + 1)) := by
        calc ν (Ico ((-n : ℤ) : ℝ) (((-n : ℤ) : ℝ) + 1))
            = (ν.map (fun x : ℝ ↦ x + 1))
                (Ico ((-n : ℤ) : ℝ) (((-n : ℤ) : ℝ) + 1)) := by rw [hmap]
          _ = ν ((fun x : ℝ ↦ x + 1) ⁻¹'
                Ico ((-n : ℤ) : ℝ) (((-n : ℤ) : ℝ) + 1)) :=
              Measure.map_apply (measurable_id.add_const 1) measurableSet_Ico
          _ = ν (Ico (((-n - 1 : ℤ) : ℝ)) (((-n - 1 : ℤ) : ℝ) + 1)) := by rw [hpre]
      exact h1.symm.trans ih
  have hunion : (⋃ k : ℤ, Ico (k : ℝ) ((k : ℝ) + 1)) = univ :=
    eq_univ_iff_forall.2 fun x ↦ mem_iUnion.2 ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro a b hab
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro x hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      linarith [hxa.2, hxb.1]
    · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith [hxb.2, hxa.1]
  have huniv : ν univ = ∑' k : ℤ, ν (Ico (0 : ℝ) 1) := by
    rw [← hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_Ico)]
    simp_rw [hIco]
  rw [measure_univ] at huniv
  rcases eq_or_ne (ν (Ico (0 : ℝ) 1)) 0 with h0 | hpos
  · simp [h0] at huniv
  · have htop : (∑' _ : ℤ, ν (Ico (0 : ℝ) 1)) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hpos
    rw [htop] at huniv
    exact ENNReal.one_ne_top huniv

/-- **Sharpness at $c = 1$ (non-uniqueness).** Every Dirac measure $\delta_x$ on $\mathbb{R}$ is
invariant under the $1$-Wasserstein nonexpansive identity kernel `Kernel.id`. -/
theorem invariant_dirac_id (x : ℝ) : (Kernel.id : Kernel ℝ ℝ).Invariant (Measure.dirac x) := by
  rw [Kernel.Invariant]
  exact Measure.id_comp

end ContractionWitnesses

end ProbabilityTheory
