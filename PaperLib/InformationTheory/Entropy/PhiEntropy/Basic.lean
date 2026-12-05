module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Analysis.Convex.Jensen
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite $\Phi$-Divergences, $\Phi$-Entropies, Conditional Independence, and $\Phi$-Mutual Info

This module develops discrete $\Phi$-divergences under convexity and strict convexity at $1$,
$\Phi$-entropies, conditional expectations and conditional $\Phi$-entropies on finite alphabets,
conditional independence `CondIndepRV`, three-variable Markov couplings `markovCouplingMeasure`,
and $\Phi$-mutual information $I_\Phi(X; Y)$ under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.CondIndepRV`: event-level conditional independence on singleton
  fibers.
- `PaperLib.InformationTheory.markovCouplingMeasure`: three-variable Markov coupling of compatible
  bivariate measures.
- `PaperLib.InformationTheory.finitePhiDiv`, `PaperLib.InformationTheory.discretePhiDiv`:
  real-valued and extended-real discrete $\Phi$-divergences.
- `PaperLib.InformationTheory.IsStrictConvexAtOne`: strict convexity of $\Phi$ at $1$ on
  $[0, \infty)$.
- `PaperLib.InformationTheory.phiEntropyRV`, `PaperLib.InformationTheory.condExpRV`,
  `PaperLib.InformationTheory.condPhiEntropyRV`: $\Phi$-entropy, fiberwise conditional
  expectation, and conditional $\Phi$-entropy.
- `PaperLib.InformationTheory.phiMutualInfoRV`: finite-alphabet $\Phi$-mutual information.

## Main results

- `PaperLib.InformationTheory.condIndepRV_iff`, `PaperLib.InformationTheory.CondIndepRV.symm`,
  `PaperLib.InformationTheory.condIndepRV_of_indepFun`,
  `PaperLib.InformationTheory.condIndepRV_const_right`,
  `PaperLib.InformationTheory.condIndepRV_unit_iff_indepFun`,
  `PaperLib.InformationTheory.condIndepRV_iff_condMutualInfoRVReal_eq_zero`,
  `PaperLib.InformationTheory.condIndepRV_of_condIndepFun`.
- `PaperLib.InformationTheory.markovCouplingMeasure_singleton`,
  `PaperLib.InformationTheory.instIsProbabilityMeasureMarkovCouplingMeasure`,
  `PaperLib.InformationTheory.markovCouplingMeasure_map_fst_snd`,
  `PaperLib.InformationTheory.markovCouplingMeasure_map_snd`,
  `PaperLib.InformationTheory.markovCouplingMeasure_snd`,
  `PaperLib.InformationTheory.condIndepRV_markovCouplingMeasure`.
- `PaperLib.InformationTheory.finitePhiDiv_self`, `PaperLib.InformationTheory.discretePhiDiv_of_ac`,
  `PaperLib.InformationTheory.discretePhiDiv_of_not_ac`,
  `PaperLib.InformationTheory.discretePhiDiv_eq_fDiv`,
  `PaperLib.InformationTheory.finitePhiDiv_nonneg`,
  `PaperLib.InformationTheory.isStrictConvexAtOne_of_strictConvexOn`,
  `PaperLib.InformationTheory.finitePhiDiv_eq_zero_iff_of_isStrictConvexAtOne`,
  `PaperLib.InformationTheory.finitePhiDiv_eq_zero_iff`,
  `PaperLib.InformationTheory.finitePhiDiv_map_le`.
- `PaperLib.InformationTheory.phiEntropyRV_nonneg`,
  `PaperLib.InformationTheory.phiEntropyRV_comp_nonneg`,
  `PaperLib.InformationTheory.condExpRV_nonneg`,
  `PaperLib.InformationTheory.integral_condExpRV_comp`,
  `PaperLib.InformationTheory.condExpRV_comp_eq`,
  `PaperLib.InformationTheory.condExpRV_comp_eq_sum`,
  `PaperLib.InformationTheory.condPhiEntropyRV_nonneg`,
  `PaperLib.InformationTheory.phiEntropyRV_eq_condExp_add_condPhiEntropyRV`,
  `PaperLib.InformationTheory.phiEntropyRV_condExp_comp_le`.
- `PaperLib.InformationTheory.phiMutualInfoRV_nonneg`,
  `PaperLib.InformationTheory.phiMutualInfoRV_comm`,
  `PaperLib.InformationTheory.phiMutualInfoRV_eq_sum_phiEntropyRV`,
  `PaperLib.InformationTheory.phiMutualInfoRV_mulLog`,
  `PaperLib.InformationTheory.phiMutualInfoRV_comp_right_le`,
  `PaperLib.InformationTheory.phiMutualInfoRV_comp_left_le`,
  `PaperLib.InformationTheory.phiMutualInfoRV_eq_zero_iff_indepFun_of_isStrictConvexAtOne`,
  `PaperLib.InformationTheory.indepFun_of_phiMutualInfoRV_eq_zero_of_isStrictConvexAtOne`,
  `PaperLib.InformationTheory.phiMutualInfoRV_eq_zero_iff_indepFun`,
  `PaperLib.InformationTheory.indepFun_of_phiMutualInfoRV_eq_zero`,
  `PaperLib.InformationTheory.abs_sub_one_isStrictConvexAtOne`,
  `PaperLib.InformationTheory.not_strictConvexOn_abs_sub_one`,
  `PaperLib.InformationTheory.exists_bool_phiMutualInfoRV_pos_and_zero`.

## References

- D. Chafaï, *Entropies, convexity, and functional inequalities, On $\Phi$-entropies and
  $\Phi$-Sobolev inequalities*, Kyoto J. Math. 44 (2004), no. 2, 325–363,
  DOI: 10.1215/kjm/1250283556.
- I. Csiszár, *Information-type measures of difference of probability distributions and indirect
  observation*, Studia Sci. Math. Hungar. 2 (1967), 299–318.
- A. P. Dawid, *Conditional independence in statistical theory*, J. Roy. Statist. Soc. Ser. B
  41 (1979), no. 1, 1–31, DOI: 10.1111/j.2517-6161.1979.tb01052.x.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, DOI: 10.1093/acprof:oso/9780199535255.001.0001.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.InformationTheory

section MeasureHelpers

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma isProbabilityMeasure_map_of_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma sum_measureReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  rw [← probReal_univ (μ := μ), Measure.real, show (Set.univ : Set α) =
    ((Finset.univ : Finset α) : Set α) by simp, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl

private lemma snd_apply_singleton_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) (y : β) : ρ.snd {y} = ∑ x : α, ρ {(x, y)} := by
  rw [Measure.snd_apply (measurableSet_singleton y), show Prod.snd ⁻¹' ({y} : Set β) =
      ((Finset.univ ×ˢ ({y} : Finset β) : Finset (α × β)) : Set (α × β)) by
    ext ⟨_, _⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
    Finset.sum_singleton]

private lemma fst_apply_singleton_eq_sum {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) (x : α) : ρ.fst {x} = ∑ y : β, ρ {(x, y)} := by
  rw [← Measure.snd_map_swap, snd_apply_singleton_eq_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
    rw [Measure.map_apply measurable_swap (measurableSet_singleton _), show Prod.swap ⁻¹'
      ({(y, x)} : Set (β × α)) = {(x, y)} by ext ⟨_, _⟩; simp [and_comm]]

private lemma prod_real_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (x : α) (y : β) :
    (μ.prod ν).real {(x, y)} = μ.real {x} * ν.real {y} := by rw [Measure.real,
  ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real]

private lemma measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  let _ : Fintype α := Fintype.ofFinite α; ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma measure_eq_of_real_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := measure_eq_of_singleton_eq fun x ↦
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).1 (h x)

private lemma ac_fst_prod_snd {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) : ρ ≪ ρ.fst.prod ρ.snd := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ hz ↦ ?_
  have hp := measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hz)) h0
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hp; rcases hp with hf | hs
  · exact measure_mono_null (Set.singleton_subset_iff.2 rfl)
      ((Measure.fst_apply (measurableSet_singleton x)).symm.trans hf)
  · exact measure_mono_null (Set.singleton_subset_iff.2 rfl)
      ((Measure.snd_apply (measurableSet_singleton y)).symm.trans hs)

private lemma map_prodMk_ac_prod {Ω α β : Type*} [MeasurableSpace Ω] [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (P.map fun ω ↦ (X ω, Y ω)) ≪ (P.map X).prod (P.map Y) := by
  rw [← Measure.fst_map_prodMk₀ hX hY, ← Measure.snd_map_prodMk₀ hX hY]; exact ac_fst_prod_snd _

private lemma integrable_comp_of_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) (h : α → ℝ) : Integrable (h ∘ X) P := by
  let _ : Fintype α := Fintype.ofFinite α; exact Integrable.of_bound
    ((measurable_of_finite_singleton h).comp_aemeasurable hX).aestronglyMeasurable
    (∑ x : α, ‖h x‖) (ae_of_all P fun ω ↦ Finset.single_le_sum (fun x _ ↦ norm_nonneg (h x))
      (Finset.mem_univ (X ω)))

private lemma measureReal_preimage_aemeasurable_inter {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {X : Ω → α}
    (hX : AEMeasurable X P) (x : α) (S : Set Ω) :
    (P.restrict S).real (X ⁻¹' {x}) = P.real (X ⁻¹' {x} ∩ S) := by
  have hae : (hX.mk X) ⁻¹' {x} =ᵐ[P] X ⁻¹' {x} := hX.ae_eq_mk.symm.mono fun ω hω ↦ by simp [hω]
  rw [Measure.real, measure_congr (ae_restrict_of_ae hae.symm),
    Measure.restrict_apply (hX.measurable_mk (measurableSet_singleton x)), Measure.real]
  exact congrArg ENNReal.toReal (measure_congr (hae.mono fun _ hω ↦ and_congr_left fun _ ↦ hω))

private lemma measureReal_aemeasurable_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {X : Ω → α}
    (hX : AEMeasurable X P) (x : α) : (P.map X).real {x} = P.real (X ⁻¹' {x}) := by
  rw [Measure.real, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x), Measure.real]

private lemma measureReal_aemeasurable_pair {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (x : α) (y : β) :
    (P.map fun ω ↦ (X ω, Y ω)).real {(x, y)} = P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
  rw [Measure.real, Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]

private lemma sum_measureReal_inter_right {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (x : α) :
    ∑ y : β, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = P.real (X ⁻¹' {x}) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun y : β ↦ X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
    fun y₁ y₂ hy ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hy (h1.2.symm.trans h2.2)
  have hmeas : ∀ y : β, NullMeasurableSet (X ⁻¹' {x} ∩ Y ⁻¹' {y}) P := fun y ↦
    (hX.nullMeasurableSet_preimage (measurableSet_singleton x)).inter
      (hY.nullMeasurableSet_preimage (measurableSet_singleton y))
  have huniv : (⋃ y : β, X ⁻¹' {x} ∩ Y ⁻¹' {y}) = X ⁻¹' {x} := by ext; simp
  conv_rhs => rw [← huniv]
  rw [Measure.real, measure_iUnion₀ hdisj.aedisjoint hmeas, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]; rfl

private lemma integral_comp_eq_sum_measureReal {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → β} (hY : AEMeasurable Y P) (h : β → ℝ) :
    ∫ ω, h (Y ω) ∂P = ∑ y : β, P.real (Y ⁻¹' {y}) * h y := by
  let Y' := hY.mk Y
  have hmeas : ∀ y : β, MeasurableSet (Y' ⁻¹' {y}) :=
    fun y ↦ hY.measurable_mk (measurableSet_singleton y)
  have hdisj : Pairwise (Function.onFun Disjoint fun y : β ↦ Y' ⁻¹' {y}) := fun y₁ y₂ hy ↦
    Set.disjoint_left.2 fun ω (h1 : Y' ω = y₁) (h2 : Y' ω = y₂) ↦ hy (h1.symm.trans h2)
  have huniv : (⋃ y : β, Y' ⁻¹' {y}) = Set.univ := by ext; simp
  rw [integral_congr_ae (hY.ae_eq_mk.mono fun ω hω ↦ congrArg h hω), ← setIntegral_univ, ← huniv,
    integral_iUnion (μ := P) (f := fun ω ↦ h (Y' ω)) hmeas hdisj
      (integrable_comp_of_finite hY.measurable_mk.aemeasurable h).integrableOn, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hset : ∫ ω in Y' ⁻¹' {y}, h (Y' ω) ∂P = ∫ _ in Y' ⁻¹' {y}, h y ∂P :=
    setIntegral_congr_fun (hmeas y) fun ω (hω : Y' ω = y) ↦ by rw [hω]
  have hmeas_eq : P.real (Y' ⁻¹' {y}) = P.real (Y ⁻¹' {y}) := by
    rw [Measure.real, Measure.real]; exact congrArg ENNReal.toReal (measure_congr
      (hY.ae_eq_mk.symm.mono fun ω (hω : Y' ω = Y ω) ↦ by simp only [Set.mem_preimage]; rw [hω]))
  rw [hset, setIntegral_const, smul_eq_mul, hmeas_eq]

private lemma integral_eq_sum_setIntegral_fiber {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f P) {Y : Ω → β} (hY : AEMeasurable Y P) :
    ∫ ω, f ω ∂P = ∑ y : β, ∫ ω in Y ⁻¹' {y}, f ω ∂P := by
  let Y' := hY.mk Y
  have hmeas : ∀ y : β, MeasurableSet (Y' ⁻¹' {y}) :=
    fun y ↦ hY.measurable_mk (measurableSet_singleton y)
  have hdisj : Pairwise (Function.onFun Disjoint fun y : β ↦ Y' ⁻¹' {y}) := fun y₁ y₂ hy ↦
    Set.disjoint_left.2 fun ω (h1 : Y' ω = y₁) (h2 : Y' ω = y₂) ↦ hy (h1.symm.trans h2)
  have huniv : (⋃ y : β, Y' ⁻¹' {y}) = Set.univ := by ext; simp
  rw [← setIntegral_univ, ← huniv, integral_iUnion (μ := P) hmeas hdisj hf.integrableOn,
    tsum_fintype]; exact Finset.sum_congr rfl fun y _ ↦ setIntegral_congr_set
    (hY.ae_eq_mk.symm.mono fun ω (hω : Y' ω = Y ω) ↦ by simp only [Set.mem_preimage]; rw [hω])

end MeasureHelpers

/-! ### Conditional Independence of Random Variables -/

section CondIndep

/-- Elementary conditional independence of random variables $X, Y$ given $Z$ under $P$, expressed
via event-level factorization $P(X = x, Y = y, Z = z) P(Z = z) = P(X = x, Z = z) P(Y = y, Z = z)$
for all $x \in \alpha$, $y \in \beta$, and $z \in \gamma$. -/
def CondIndepRV {Ω α β γ : Type*} [MeasurableSpace Ω] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) : Prop :=
  ∀ (x : α) (y : β) (z : γ),
    P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P.real (Z ⁻¹' {z}) =
      P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z})

/-- Definitional unfolding of `CondIndepRV`. -/
lemma condIndepRV_def {Ω α β γ : Type*} [MeasurableSpace Ω] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) : CondIndepRV X Y Z P ↔ ∀ (x : α) (y : β) (z : γ),
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P.real (Z ⁻¹' {z}) =
        P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := Iff.rfl

/-- Characterization of `CondIndepRV` as event-level factorization for all singleton fibers. -/
@[grind =]
theorem condIndepRV_iff {Ω α β γ : Type*} [MeasurableSpace Ω] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) : CondIndepRV X Y Z P ↔ ∀ (x : α) (y : β) (z : γ),
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P.real (Z ⁻¹' {z}) =
        P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := Iff.rfl

/-- Symmetry of conditional independence `CondIndepRV X Y Z P` in $X$ and $Y$. -/
@[symm]
theorem CondIndepRV.symm {Ω α β γ : Type*} [MeasurableSpace Ω] {X : Ω → α} {Y : Ω → β}
    {Z : Ω → γ} {P : Measure Ω} (h : CondIndepRV X Y Z P) : CondIndepRV Y X Z P := fun y x z ↦ by
  rw [Set.inter_comm (Y ⁻¹' {y}) (X ⁻¹' {x}), mul_comm (P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}))]
  exact h x y z

/-- If `(X, Z)` is independent of `Y` under `P`, then `X` and `Y` are conditionally independent
given `Z`. -/
theorem condIndepRV_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} (h : (fun ω ↦ (X ω, Z ω)) ⟂ᵢ[P] Y) : CondIndepRV X Y Z P := by
  intro x y z
  have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.1 h) {(x, z)} {y}
    (measurableSet_singleton (x, z)) (measurableSet_singleton y)
  have h2 : P (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) = P (Z ⁻¹' {z}) * P (Y ⁻¹' {y}) :=
    (indepFun_iff_measure_inter_preimage_eq_mul.1 (h.comp measurable_snd measurable_id))
      {z} {y} (measurableSet_singleton z) (measurableSet_singleton y)
  rw [show (fun ω ↦ (X ω, Z ω)) ⁻¹' {(x, z)} = X ⁻¹' {x} ∩ Z ⁻¹' {z} by ext; simp,
    show (X ⁻¹' {x} ∩ Z ⁻¹' {z}) ∩ Y ⁻¹' {y} = X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z} by
      ext; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]; tauto] at h1
  rw [Set.inter_comm (Z ⁻¹' {z}) (Y ⁻¹' {y})] at h2
  have hr1 := congrArg ENNReal.toReal h1; have hr2 := congrArg ENNReal.toReal h2
  simp only [ENNReal.toReal_mul, ← Measure.real_def] at hr1 hr2; rw [hr1, hr2]; ring

/-- Independent random variables `X` and `Y` are conditionally independent given any constant
random variable. -/
theorem condIndepRV_const_right {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} (c : γ) (h : X ⟂ᵢ[P] Y) : CondIndepRV X Y (fun _ ↦ c) P :=
  condIndepRV_of_indepFun (h.comp (measurable_id.prodMk measurable_const) measurable_id)

/-- On finite measurable singleton spaces, conditional independence given a `Unit`-valued random
variable coincides with unconditional independence `X ⟂ᵢ[P] Y`. -/
theorem condIndepRV_unit_iff_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    CondIndepRV X Y (fun _ ↦ ()) P ↔ X ⟂ᵢ[P] Y := by
  refine ⟨fun h ↦ (indepFun_iff_map_prod_eq_prod_map_map hX hY).2
    (measure_eq_of_real_singleton_eq fun ⟨x, y⟩ ↦ ?_), fun h ↦ condIndepRV_const_right () h⟩
  have hspec := h x y ()
  rw [show ((fun _ : Ω ↦ ()) ⁻¹' {()}) = Set.univ by ext; simp, Set.inter_univ, Set.inter_univ,
    Set.inter_univ, probReal_univ, mul_one] at hspec
  rw [prod_real_singleton, measureReal_aemeasurable_pair hX hY,
    measureReal_aemeasurable_singleton hX, measureReal_aemeasurable_singleton hY]; exact hspec

/-- On finite measurable singleton spaces, conditional independence `CondIndepRV X Y Z P` is
equivalent to vanishing conditional Shannon mutual information `condMutualInfoRVReal X Y Z P = 0`.
-/
theorem condIndepRV_iff_condMutualInfoRVReal_eq_zero {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    CondIndepRV X Y Z P ↔ condMutualInfoRVReal X Y Z P = 0 := by
  rw [condIndepRV_def, condMutualInfoRVReal_eq_zero_iff hX hY hZ]; simp_rw [Set.inter_assoc]

/-- Measure-theoretic conditional independence `X ⟂ᵢ[Z, hZ; P] Y` on a standard Borel space
implies elementary singleton-fiber conditional independence `CondIndepRV X Y Z P`. -/
theorem condIndepRV_of_condIndepFun {Ω α β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] {hZ : Measurable Z} (h : X ⟂ᵢ[Z, hZ; P] Y)
    (hX : Measurable X) (hY : Measurable Y) : CondIndepRV X Y Z P := by
  have hce := (condIndepFun_iff_condExp_inter_preimage_eq_mul hX hY).1 h; intro x y z
  let A : Set Ω := X ⁻¹' {x}; let B : Set Ω := Y ⁻¹' {y}; let E : Set Ω := Z ⁻¹' {z}
  have hA := hX (measurableSet_singleton x); have hB := hY (measurableSet_singleton y)
  have hEm' : MeasurableSet[MeasurableSpace.comap Z inferInstance] E :=
    ⟨{z}, measurableSet_singleton z, rfl⟩
  by_cases hPE : P E = 0
  · have hPEr : P.real E = 0 := by simp [Measure.real, hPE]
    rw [hPEr, measureReal_mono_null Set.inter_subset_right hPEr,
      measureReal_mono_null Set.inter_subset_right hPEr, zero_mul, zero_mul]
  · have hae_eq := hce {x} {y} (measurableSet_singleton x) (measurableSet_singleton y)
    have hex : ∃ ω₀ ∈ E, P[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap Z inferInstance] ω₀ =
        P[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Z inferInstance] ω₀ *
          P[B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Z inferInstance] ω₀ := by
      by_contra! hnot
      have hsub : E ⊆ {ω | ¬ (P[(X ⁻¹' {x} ∩ Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap Z inferInstance] ω = P[(X ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap Z inferInstance] ω * P[(Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap Z inferInstance] ω)} := fun ω hω heq ↦ hnot ω hω heq
      exact hPE (measure_mono_null hsub (ae_iff.1 hae_eq))
    obtain ⟨ω₀, hω₀, hω₀_eq⟩ := hex
    have hconst : ∀ (g : Ω → ℝ), StronglyMeasurable[MeasurableSpace.comap Z inferInstance] g →
        ∀ ω ∈ E, g ω = g ω₀ := fun g hg ω hω ↦ by
      obtain ⟨s, _, hs⟩ := hg.measurable (measurableSet_singleton (g ω₀))
      have h1 : ω₀ ∈ Z ⁻¹' s := by rw [hs]; rfl
      have h2 : ω ∈ Z ⁻¹' s := by
        simpa [Set.mem_preimage, show Z ω = Z ω₀ from hω.trans hω₀.symm] using h1
      rw [hs] at h2; exact h2
    have hint_eq : ∀ (S : Set Ω), MeasurableSet S → P.real (S ∩ E) = P.real E *
        P[S.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Z inferInstance] ω₀ :=
      fun S hS ↦ calc P.real (S ∩ E) = P.real (E ∩ S) := by rw [Set.inter_comm]
        _ = ∫ ω in E, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            rw [setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ ω in E, P[S.indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap Z inferInstance] ω ∂P := (setIntegral_condExp hZ.comap_le
            (Integrable.indicator (integrable_const 1) hS) hEm').symm
        _ = ∫ _ in E, P[S.indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap Z inferInstance] ω₀ ∂P := setIntegral_congr_fun
            (hZ (measurableSet_singleton z)) (hconst _ stronglyMeasurable_condExp)
        _ = P.real E * P[S.indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap Z inferInstance] ω₀ := by rw [setIntegral_const, smul_eq_mul]
    rw [hint_eq (A ∩ B) (hA.inter hB), hint_eq A hA, hint_eq B hB, hω₀_eq]; ring

end CondIndep

/-! ### Three-Variable Markov Coupling on Finite Alphabets -/

section MarkovCoupling

/-- Three-variable Markov coupling of two compatible bivariate measures `μ₁` on `α × β` and `μ₂` on
`β × γ` with `μ₁.snd = μ₂.fst`, assigning mass `μ₁ {(a, b)} * μ₂ {(b, c)} / μ₁.snd {b}` to
`(a, b, c)`. -/
def markovCouplingMeasure {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₁ : Measure (α × β)) (μ₂ : Measure (β × γ))
    (_h12 : μ₁.snd = μ₂.fst) : Measure (α × β × γ) :=
  Measure.sum fun z : α × β × γ ↦
    (μ₁ {(z.1, z.2.1)} * μ₂ {(z.2.1, z.2.2)} / μ₁.snd {z.2.1}) • Measure.dirac z

/-- Definitional unfolding of `markovCouplingMeasure`. -/
lemma markovCouplingMeasure_def {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₁ : Measure (α × β)) (μ₂ : Measure (β × γ))
    (h12 : μ₁.snd = μ₂.fst) : markovCouplingMeasure μ₁ μ₂ h12 =
      Measure.sum fun z : α × β × γ ↦ (μ₁ {(z.1, z.2.1)} * μ₂ {(z.2.1, z.2.2)} /
        μ₁.snd {z.2.1}) • Measure.dirac z := by rfl

/-- Singleton evaluation of `markovCouplingMeasure μ₁ μ₂ h12` at `(a, b, c)`. -/
@[simp, grind =]
theorem markovCouplingMeasure_singleton {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] (μ₁ : Measure (α × β))
    (μ₂ : Measure (β × γ)) (h12 : μ₁.snd = μ₂.fst) (a : α) (b : β) (c : γ) :
    markovCouplingMeasure μ₁ μ₂ h12 {(a, b, c)} = μ₁ {(a, b)} * μ₂ {(b, c)} / μ₁.snd {b} := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype γ := Fintype.ofFinite γ
  rw [markovCouplingMeasure_def, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_fintype, Finset.sum_eq_single (a, b, c)]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro z _ hz; simp [Measure.dirac_apply' z (measurableSet_singleton _),
      show z ∉ ({(a, b, c)} : Set (α × β × γ)) from hz]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma fst_singleton_le_snd {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure (α × β)) (a : α) (b : β) : μ {(a, b)} ≤ μ.snd {b} := by
  let _ : Fintype α := Fintype.ofFinite α; rw [snd_apply_singleton_eq_sum]
  exact Finset.single_le_sum (f := fun x ↦ μ {(x, b)}) (fun _ _ ↦ zero_le) (Finset.mem_univ a)

private lemma markovCouplingMeasure_sum_c {α β γ : Type*} [Finite α] [Finite β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] (μ₁ : Measure (α × β))
    (μ₂ : Measure (β × γ)) [IsFiniteMeasure μ₁] (h12 : μ₁.snd = μ₂.fst) (a : α) (b : β) :
    ∑ c : γ, markovCouplingMeasure μ₁ μ₂ h12 {(a, b, c)} = μ₁ {(a, b)} := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  simp_rw [markovCouplingMeasure_singleton, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
    ← fst_apply_singleton_eq_sum μ₂ b, ← h12, ← div_eq_mul_inv]
  by_cases hb : μ₁.snd {b} = 0
  · rw [hb, le_antisymm ((fst_singleton_le_snd μ₁ a b).trans_eq hb) zero_le, zero_mul,
      ENNReal.zero_div]
  · exact ENNReal.mul_div_cancel_right hb (measure_ne_top μ₁.snd {b})

private lemma markovCouplingMeasure_sum_a {α β γ : Type*} [Fintype α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] (μ₁ : Measure (α × β))
    (μ₂ : Measure (β × γ)) [IsFiniteMeasure μ₁] (h12 : μ₁.snd = μ₂.fst) (b : β) (c : γ) :
    ∑ a : α, markovCouplingMeasure μ₁ μ₂ h12 {(a, b, c)} = μ₂ {(b, c)} := by
  let _ : Fintype β := Fintype.ofFinite β; let _ : Fintype γ := Fintype.ofFinite γ
  simp_rw [markovCouplingMeasure_singleton, div_eq_mul_inv, ← Finset.sum_mul,
    ← snd_apply_singleton_eq_sum μ₁ b, ← div_eq_mul_inv]
  by_cases hb : μ₁.snd {b} = 0
  · have hbc : μ₂ {(b, c)} = 0 := le_antisymm ((Finset.single_le_sum (f := fun c' ↦ μ₂ {(b, c')})
      (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ c)).trans_eq
      ((fst_apply_singleton_eq_sum μ₂ b).symm.trans (h12 ▸ hb))) zero_le
    rw [hb, hbc, mul_zero, ENNReal.zero_div]
  · rw [mul_comm (μ₁.snd {b})]; exact ENNReal.mul_div_cancel_right hb (measure_ne_top μ₁.snd {b})

private lemma isFiniteMeasure_markovCouplingMeasure {α β γ : Type*} [Finite α] [Finite β]
    [Finite γ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (μ₁ : Measure (α × β)) (μ₂ : Measure (β × γ)) (h12 : μ₁.snd = μ₂.fst)
    [IsFiniteMeasure μ₁] : IsFiniteMeasure (markovCouplingMeasure μ₁ μ₂ h12) := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype γ := Fintype.ofFinite γ
  refine ⟨?_⟩; rw [← Finset.coe_univ, ← sum_measure_singleton]
  exact ENNReal.sum_lt_top.2 fun z _ ↦ by
    rw [markovCouplingMeasure_singleton]; by_cases hb : μ₁.snd {z.2.1} = 0
    · rw [le_antisymm ((fst_singleton_le_snd μ₁ z.1 z.2.1).trans_eq hb) zero_le, zero_mul,
        ENNReal.zero_div]; exact ENNReal.zero_lt_top
    · exact ENNReal.div_lt_top (ENNReal.mul_ne_top (measure_ne_top μ₁ _)
        (ne_top_of_le_ne_top (measure_ne_top μ₁.snd {z.2.1}) (by
          rw [h12, fst_apply_singleton_eq_sum]
          exact Finset.single_le_sum (f := fun c ↦ μ₂ {(z.2.1, c)}) (fun _ _ ↦ zero_le)
            (Finset.mem_univ z.2.2)))) hb

/-- When `μ₁` and `μ₂` are probability measures with matching `β`-marginal `μ₁.snd = μ₂.fst`,
`markovCouplingMeasure μ₁ μ₂ h12` is a probability measure on `α × β × γ`. -/
instance instIsProbabilityMeasureMarkovCouplingMeasure {α β γ : Type*} [Finite α] [Finite β]
    [Finite γ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (μ₁ : Measure (α × β)) (μ₂ : Measure (β × γ)) [IsProbabilityMeasure μ₁]
    (h12 : μ₁.snd = μ₂.fst) : IsProbabilityMeasure (markovCouplingMeasure μ₁ μ₂ h12) where
  measure_univ := by
    let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
    let _ : Fintype γ := Fintype.ofFinite γ
    rw [← Finset.coe_univ, ← sum_measure_singleton, show (∑ z : α × β × γ,
      markovCouplingMeasure μ₁ μ₂ h12 {z}) = ∑ x : α × β, ∑ c : γ,
      markovCouplingMeasure μ₁ μ₂ h12 {(x.1, x.2, c)} by rw [Fintype.sum_prod_type]; simp_rw
      [Fintype.sum_prod_type]]; simp_rw [markovCouplingMeasure_sum_c μ₁ μ₂ h12]
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

/-- The `(α × β)`-marginal of `markovCouplingMeasure μ₁ μ₂ h12` equals `μ₁`. -/
theorem markovCouplingMeasure_map_fst_snd {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] (μ₁ : Measure (α × β))
    (μ₂ : Measure (β × γ)) (h12 : μ₁.snd = μ₂.fst) [IsFiniteMeasure μ₁] :
    (markovCouplingMeasure μ₁ μ₂ h12).map (fun z : α × β × γ ↦ (z.1, z.2.1)) = μ₁ := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype γ := Fintype.ofFinite γ; classical
  have := isFiniteMeasure_markovCouplingMeasure μ₁ μ₂ h12
  refine measure_eq_of_singleton_eq fun ⟨a, b⟩ ↦ ?_
  have hmeas : Measurable (fun z : α × β × γ ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [Measure.map_apply hmeas (measurableSet_singleton (a, b)),
    show (fun z : α × β × γ ↦ (z.1, z.2.1)) ⁻¹' {(a, b)} =
      ((Finset.univ.image (fun c : γ ↦ (a, b, c)) : Finset (α × β × γ)) :
        Set (α × β × γ)) by ext ⟨a', b', c'⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_image (fun c₁ _ c₂ _ h ↦ by simpa using h)]
  exact markovCouplingMeasure_sum_c μ₁ μ₂ h12 a b

/-- The `(β × γ)`-marginal of `markovCouplingMeasure μ₁ μ₂ h12` equals `μ₂`. -/
theorem markovCouplingMeasure_map_snd {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] (μ₁ : Measure (α × β))
    (μ₂ : Measure (β × γ)) (h12 : μ₁.snd = μ₂.fst) [IsFiniteMeasure μ₁] :
    (markovCouplingMeasure μ₁ μ₂ h12).map Prod.snd = μ₂ := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype γ := Fintype.ofFinite γ; classical
  have := isFiniteMeasure_markovCouplingMeasure μ₁ μ₂ h12
  refine measure_eq_of_singleton_eq fun ⟨b, c⟩ ↦ ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton (b, c)),
    show (Prod.snd : α × β × γ → β × γ) ⁻¹' {(b, c)} =
      ((Finset.univ.image (fun a : α ↦ (a, b, c)) : Finset (α × β × γ)) :
        Set (α × β × γ)) by ext ⟨a', b', c'⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_image (fun a₁ _ a₂ _ h ↦ by simpa using h)]
  exact markovCouplingMeasure_sum_a μ₁ μ₂ h12 b c

/-- The second coordinate marginal `(markovCouplingMeasure μ₁ μ₂ h12).snd` equals `μ₂`. -/
theorem markovCouplingMeasure_snd {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] (μ₁ : Measure (α × β))
    (μ₂ : Measure (β × γ)) (h12 : μ₁.snd = μ₂.fst) [IsFiniteMeasure μ₁] :
    (markovCouplingMeasure μ₁ μ₂ h12).snd = μ₂ := markovCouplingMeasure_map_snd μ₁ μ₂ h12

/-- Under `markovCouplingMeasure μ₁ μ₂ h12`, the first coordinate `Prod.fst` and third coordinate
`Prod.snd ∘ Prod.snd` are conditionally independent given the middle coordinate
`Prod.fst ∘ Prod.snd`. -/
theorem condIndepRV_markovCouplingMeasure {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] (μ₁ : Measure (α × β))
    (μ₂ : Measure (β × γ)) (h12 : μ₁.snd = μ₂.fst) [IsFiniteMeasure μ₁] :
    CondIndepRV Prod.fst (Prod.snd ∘ Prod.snd) (Prod.fst ∘ Prod.snd)
      (markovCouplingMeasure μ₁ μ₂ h12) := by
  let ρ := markovCouplingMeasure μ₁ μ₂ h12
  have hfst_snd := markovCouplingMeasure_map_fst_snd μ₁ μ₂ h12
  have hsnd := markovCouplingMeasure_map_snd μ₁ μ₂ h12
  have hmeas12 : Measurable (fun z : α × β × γ ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  intro a c b
  have h1 : ρ (Prod.fst ⁻¹' {a} ∩ (Prod.snd ∘ Prod.snd) ⁻¹' {c} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b}) =
      ρ {(a, b, c)} := by congr 1; ext ⟨a', b', c'⟩; simp [and_comm, and_left_comm]
  have h2 : ρ (Prod.fst ⁻¹' {a} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b}) = μ₁ {(a, b)} := by
    rw [← hfst_snd, Measure.map_apply hmeas12 (measurableSet_singleton (a, b))]
    congr 1; ext ⟨a', b', c'⟩; simp
  have h3 : ρ ((Prod.snd ∘ Prod.snd) ⁻¹' {c} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b}) = μ₂ {(b, c)} := by
    rw [← hsnd, Measure.map_apply measurable_snd (measurableSet_singleton (b, c))]
    congr 1; ext ⟨a', b', c'⟩; simp [and_comm]
  have h4 : ρ ((Prod.fst ∘ Prod.snd) ⁻¹' {b}) = μ₁.snd {b} := by
    rw [← hfst_snd, Measure.snd_apply (measurableSet_singleton b),
      Measure.map_apply hmeas12 (measurable_snd (measurableSet_singleton b))]; rfl
  rw [Measure.real, Measure.real, Measure.real, Measure.real, h1, h2, h3, h4,
    markovCouplingMeasure_singleton, ENNReal.toReal_div, ENNReal.toReal_mul]
  simp only [← Measure.real_def]
  by_cases hb : μ₁.snd.real {b} = 0
  · have hb_enn : μ₁.snd {b} = 0 := ((ENNReal.toReal_eq_zero_iff _).1 hb).resolve_right
      (measure_ne_top _ _)
    simp [Measure.real, le_antisymm ((fst_singleton_le_snd μ₁ a b).trans_eq hb_enn) zero_le]
  · exact div_mul_cancel₀ _ hb

end MarkovCoupling

/-! ### Finite $\Phi$-Divergence -/

section FinitePhiDiv

/-- Finite-alphabet $\Phi$-divergence
$D_\Phi(\mu \Vert \nu) = \sum_{x \in \alpha} \nu(\{x\}) \Phi(\mu(\{x\}) / \nu(\{x\})) - \Phi(1)$
for measures $\mu, \nu$ on a finite measurable singleton space $\alpha$. -/
def finitePhiDiv (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ ν : Measure α) : ℝ :=
  (∑ x : α, ν.real {x} * Φ (μ.real {x} / ν.real {x})) - Φ 1

/-- Definitional unfolding of `finitePhiDiv`. -/
lemma finitePhiDiv_def (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ ν : Measure α) :
    finitePhiDiv Φ μ ν = (∑ x : α, ν.real {x} * Φ (μ.real {x} / ν.real {x})) - Φ 1 := by rfl

/-- Self-divergence `finitePhiDiv Φ μ μ` vanishes for any probability measure `μ`. -/
@[simp, grind =]
theorem finitePhiDiv_self (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    finitePhiDiv Φ μ μ = 0 := by
  rw [finitePhiDiv_def]
  have hterm : ∀ x : α, μ.real {x} * Φ (μ.real {x} / μ.real {x}) = μ.real {x} * Φ 1 := fun x ↦ by
    by_cases hx : μ.real {x} = 0 <;> simp [hx]
  simp_rw [hterm, ← Finset.sum_mul, sum_measureReal_singleton_eq_one μ, one_mul, sub_self]

/-- Extended-real discrete $\Phi$-divergence on a finite measurable singleton space, equal to
`(finitePhiDiv Φ μ ν : EReal)` when `μ ≪ ν` and `⊤` otherwise. -/
def discretePhiDiv (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ ν : Measure α) : EReal :=
  @ite EReal (μ ≪ ν) (Classical.propDecidable _) ((finitePhiDiv Φ μ ν : ℝ) : EReal) ⊤

/-- Definitional unfolding of `discretePhiDiv`. -/
lemma discretePhiDiv_def (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ ν : Measure α) : discretePhiDiv Φ μ ν =
      @ite EReal (μ ≪ ν) (Classical.propDecidable _) ((finitePhiDiv Φ μ ν : ℝ) : EReal) ⊤ := by rfl

/-- Evaluation of `discretePhiDiv Φ μ ν` when `μ ≪ ν`. -/
theorem discretePhiDiv_of_ac (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    {μ ν : Measure α} (h : μ ≪ ν) :
    discretePhiDiv Φ μ ν = ((finitePhiDiv Φ μ ν : ℝ) : EReal) := by
  rw [discretePhiDiv_def, ite_eq_left h]

/-- Evaluation of `discretePhiDiv Φ μ ν` as `⊤` when `¬ μ ≪ ν`. -/
@[simp, grind =]
theorem discretePhiDiv_of_not_ac (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    {μ ν : Measure α} (h : ¬ μ ≪ ν) :
    discretePhiDiv Φ μ ν = ⊤ := by rw [discretePhiDiv_def, ite_eq_right h]

private lemma measureReal_mul_div_self_of_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] (h : μ ≪ ν) (x : α) :
    ν.real {x} * (μ.real {x} / ν.real {x}) = μ.real {x} := by
  by_cases hx : ν.real {x} = 0
  · have hx_enn : ν {x} = 0 := ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right
      (measure_ne_top ν {x})
    simp [Measure.real, h hx_enn]
  · exact mul_div_cancel₀ _ hx

/-- Nonnegativity of `finitePhiDiv Φ μ ν` when `Φ` is convex on `[0, ∞)` and `μ ≪ ν` are
probability measures. -/
theorem finitePhiDiv_nonneg {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν) : 0 ≤ finitePhiDiv Φ μ ν := by
  rw [finitePhiDiv_def, sub_nonneg]
  have hj := hΦ.map_sum_le (t := Finset.univ) (w := fun x : α ↦ ν.real {x})
    (p := fun x : α ↦ μ.real {x} / ν.real {x}) (fun _ _ ↦ measureReal_nonneg)
    (sum_measureReal_singleton_eq_one ν)
    (fun x _ ↦ Set.mem_Ici.2 (div_nonneg measureReal_nonneg measureReal_nonneg))
  simp only [smul_eq_mul] at hj
  have havg : (∑ x : α, ν.real {x} * (μ.real {x} / ν.real {x})) = 1 := by
    simp_rw [measureReal_mul_div_self_of_ac hμν, sum_measureReal_singleton_eq_one μ]
  rwa [havg] at hj

/-- Bridge between `discretePhiDiv Φ μ ν` and `InformationTheory.fDiv (fun t ↦ Φ t - Φ 1) μ ν`
for probability measures when `Φ` is continuous and convex on `[0, ∞)`. -/
theorem discretePhiDiv_eq_fDiv {Φ : ℝ → ℝ} (hcont : ContinuousOn Φ (Set.Ici 0))
    (hcvx : ConvexOn ℝ (Set.Ici 0) Φ) {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : discretePhiDiv Φ μ ν = (fDiv (fun t ↦ Φ t - Φ 1) μ ν : EReal) := by
  by_cases hμν : μ ≪ ν; swap
  · rw [discretePhiDiv_of_not_ac Φ hμν, fDiv_of_not_ac _ hμν]; rfl
  let f : ℝ → ℝ := fun t ↦ Φ t - Φ 1
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f := ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ by
    have h1 := hcvx.2 (Ioi_subset_Ici le_rfl hx) (Ioi_subset_Ici le_rfl hy) hu hv huv
    simp only [smul_eq_mul] at h1
    calc f (u • x + v • y) = Φ (u * x + v * y) - Φ 1 := rfl
      _ ≤ (u * Φ x + v * Φ y) - (u + v) * Φ 1 := by rw [huv, one_mul]; exact sub_le_sub_right h1 _
      _ = u • f x + v • f y := by simp only [smul_eq_mul, f]; ring⟩
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf_cvx (sub_self _) ht
  let g : ℝ → ℝ := fun t ↦ f t - a * (t - 1)
  have hg_cont : ContinuousOn g (Set.Ici 0) := (hcont.sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_nn : ∀ t ≥ 0, 0 ≤ g t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · refine ge_of_tendsto ((hg_cont 0 (Set.mem_Ici.2 le_rfl)).mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_nonneg.2 (ha s hs)
    · exact sub_nonneg.2 (ha t ht_pos)
  have hsh_eq : ∀ t ≥ 0, fDivShifted f a t = ENNReal.ofReal (g t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hev : fDivShifted f a =ᶠ[𝓝[>] 0] fun s ↦ ENNReal.ofReal (g s) := by
        filter_upwards [self_mem_nhdsWithin] with s hs; rw [fDivShifted_of_pos f a hs]
      exact tendsto_nhds_unique (((continuousOn_fDivShifted hf_cvx (sub_self _) ha 0
        (Set.mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' hev)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hg_cont 0
          (Set.mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)))
    · exact fDivShifted_of_pos f a ht_pos
  have hfdiv : fDiv f μ ν = ENNReal.ofReal (finitePhiDiv Φ μ ν) := by
    rw [fDiv_eq_lintegral_of_subgrad hf_cvx (sub_self _) ha hμν, lintegral_fintype]
    have hterm : ∀ x : α, fDivShifted f a (μ.rnDeriv ν x).toReal * ν {x} =
        ENNReal.ofReal (ν.real {x} * g (μ.real {x} / ν.real {x})) := fun x ↦ by
      by_cases hx : ν {x} = 0
      · simp [Measure.real, hx]
      · rw [Measure.rnDeriv_eq_measure_singleton_div hx (measure_ne_top ν {x}),
          ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def, hsh_eq _ (div_nonneg
            measureReal_nonneg measureReal_nonneg), mul_comm, ← ofReal_measureReal (μ := ν)
            (s := {x}), ← ENNReal.ofReal_mul measureReal_nonneg]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg
      (hg_nn _ (div_nonneg measureReal_nonneg measureReal_nonneg))]; congr 1
    simp_rw [show ∀ x : α, ν.real {x} * g (μ.real {x} / ν.real {x}) = ν.real {x} * Φ (μ.real {x} /
        ν.real {x}) - ν.real {x} * Φ 1 - a * (ν.real {x} * (μ.real {x} / ν.real {x}) -
        ν.real {x}) from fun x ↦ by dsimp only [g, f]; ring, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, measureReal_mul_div_self_of_ac hμν,
      Finset.sum_sub_distrib, sum_measureReal_singleton_eq_one ν,
      sum_measureReal_singleton_eq_one μ, finitePhiDiv_def]; ring
  rw [discretePhiDiv_of_ac Φ hμν, hfdiv]; simp [finitePhiDiv_nonneg hcvx μ ν hμν]

/-- Strict convexity of $\Phi : \mathbb{R} \to \mathbb{R}$ at $1$ on $[0, \infty)$: every
nontrivial convex combination $a x + b y = 1$ of distinct points $x, y \in [0, \infty)$ with
$a, b > 0$ and $a + b = 1$ satisfies $\Phi(1) < a \Phi(x) + b \Phi(y)$. -/
def IsStrictConvexAtOne (Φ : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Set.Ici (0 : ℝ) → ∀ ⦃y⦄, y ∈ Set.Ici (0 : ℝ) → ∀ ⦃a b : ℝ⦄,
    0 < a → 0 < b → a + b = 1 → a * x + b * y = 1 → x ≠ y → Φ 1 < a * Φ x + b * Φ y

/-- Definitional unfolding of `IsStrictConvexAtOne`. -/
lemma isStrictConvexAtOne_def (Φ : ℝ → ℝ) : IsStrictConvexAtOne Φ ↔
    ∀ ⦃x⦄, x ∈ Set.Ici (0 : ℝ) → ∀ ⦃y⦄, y ∈ Set.Ici (0 : ℝ) → ∀ ⦃a b : ℝ⦄,
      0 < a → 0 < b → a + b = 1 → a * x + b * y = 1 → x ≠ y → Φ 1 < a * Φ x + b * Φ y := Iff.rfl

/-- Characterization of `IsStrictConvexAtOne`. -/
@[grind =]
theorem isStrictConvexAtOne_iff (Φ : ℝ → ℝ) : IsStrictConvexAtOne Φ ↔
    ∀ ⦃x⦄, x ∈ Set.Ici (0 : ℝ) → ∀ ⦃y⦄, y ∈ Set.Ici (0 : ℝ) → ∀ ⦃a b : ℝ⦄,
      0 < a → 0 < b → a + b = 1 → a * x + b * y = 1 → x ≠ y → Φ 1 < a * Φ x + b * Φ y := Iff.rfl

/-- Strict convexity on $[0, \infty)$ implies strict convexity at $1$ (`IsStrictConvexAtOne`). -/
theorem isStrictConvexAtOne_of_strictConvexOn {Φ : ℝ → ℝ}
    (hΦ : StrictConvexOn ℝ (Set.Ici 0) Φ) : IsStrictConvexAtOne Φ :=
  fun _ hx _ hy _ _ ha hb hab hcomb hxy ↦
    by simpa only [smul_eq_mul, hcomb] using hΦ.2 hx hy hxy ha hb hab

end FinitePhiDiv
section FinitePhiDivMore
/-- When `Φ` is convex on `[0, ∞)` and strictly convex at `1` (`IsStrictConvexAtOne Φ`), for any
probability measures `μ ≪ ν` on a finite measurable singleton space, `finitePhiDiv Φ μ ν = 0`
if and only if `μ = ν`. -/
theorem finitePhiDiv_eq_zero_iff_of_isStrictConvexAtOne {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ1 : IsStrictConvexAtOne Φ) {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    finitePhiDiv Φ μ ν = 0 ↔ μ = ν := by
  classical
  refine ⟨fun h0 ↦ measure_eq_of_real_singleton_eq fun x₀ ↦ ?_,
    fun hEq ↦ hEq ▸ finitePhiDiv_self Φ ν⟩
  by_contra hx₀_ne
  have hν0 : ν.real {x₀} ≠ 0 := fun hν0 ↦ hx₀_ne <| by
    have h1 := measureReal_mul_div_self_of_ac hμν x₀
    rw [hν0, zero_mul] at h1; exact h1.symm.trans hν0.symm
  have ha_pos : 0 < ν.real {x₀} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hν0)
  let t : Finset α := Finset.univ.erase x₀
  set a : ℝ := ν.real {x₀}; set b : ℝ := ∑ x ∈ t, ν.real {x}
  have hab : a + b = 1 := (Finset.add_sum_erase Finset.univ (fun x ↦ ν.real {x})
    (Finset.mem_univ x₀)).trans (sum_measureReal_singleton_eq_one ν)
  have hμ_split : μ.real {x₀} + ∑ x ∈ t, μ.real {x} = 1 := (Finset.add_sum_erase Finset.univ
    (fun x ↦ μ.real {x}) (Finset.mem_univ x₀)).trans (sum_measureReal_singleton_eq_one μ)
  have hb0 : b ≠ 0 := fun hb0 ↦ by
    have hν_er : ∀ x ∈ t, ν.real {x} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).1 hb0
    have hμ_er : ∑ x ∈ t, μ.real {x} = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have h1 := measureReal_mul_div_self_of_ac hμν x
      rw [hν_er x hx, zero_mul] at h1; exact h1.symm
    exact hx₀_ne (by linarith)
  have hb_pos : 0 < b := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    (Ne.symm hb0)
  set r₀ : ℝ := μ.real {x₀} / a; set y : ℝ := (∑ x ∈ t, μ.real {x}) / b
  have har₀ : a * r₀ = μ.real {x₀} := mul_div_cancel₀ _ hν0
  have hby : b * y = ∑ x ∈ t, μ.real {x} := mul_div_cancel₀ _ hb0
  have hcomb : a * r₀ + b * y = 1 := by linarith
  have hry_ne : r₀ ≠ y := fun hry ↦ hx₀_ne <| by
    have hr1 : r₀ = 1 := by rw [← hry] at hcomb; nlinarith
    exact har₀.symm.trans (by rw [hr1, mul_one])
  have hj := hΦ.map_sum_le (t := t) (w := fun x : α ↦ ν.real {x} / b)
    (p := fun x : α ↦ μ.real {x} / ν.real {x}) (fun _ _ ↦ div_nonneg measureReal_nonneg hb_pos.le)
    (by rw [← Finset.sum_div, div_self hb0])
    (fun _ _ ↦ Set.mem_Ici.2 (div_nonneg measureReal_nonneg measureReal_nonneg))
  simp only [smul_eq_mul] at hj
  rw [show (∑ x ∈ t, (ν.real {x} / b) * (μ.real {x} / ν.real {x})) = y by
    rw [Finset.sum_congr rfl fun x _ ↦ by
      rw [div_mul_eq_mul_div, measureReal_mul_div_self_of_ac hμν x], ← Finset.sum_div]] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hb_pos.le
  rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ ↦ by
    rw [← mul_assoc, mul_div_cancel₀ _ hb0]] at hmul
  have hlt := hΦ1 (Set.mem_Ici.2 (div_nonneg measureReal_nonneg ha_pos.le))
    (Set.mem_Ici.2 (div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hb_pos.le))
    ha_pos hb_pos hab hcomb hry_ne
  rw [finitePhiDiv_def, sub_eq_zero] at h0
  linarith [(Finset.add_sum_erase Finset.univ
    (fun x ↦ ν.real {x} * Φ (μ.real {x} / ν.real {x})) (Finset.mem_univ x₀)).trans h0]

/-- When `Φ` is strictly convex on `[0, ∞)` and `μ ≪ ν` are probability measures,
`finitePhiDiv Φ μ ν = 0` if and only if `μ = ν`. -/
theorem finitePhiDiv_eq_zero_iff {Φ : ℝ → ℝ} (hΦ : StrictConvexOn ℝ (Set.Ici 0) Φ) {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    finitePhiDiv Φ μ ν = 0 ↔ μ = ν :=
  finitePhiDiv_eq_zero_iff_of_isStrictConvexAtOne hΦ.convexOn
    (isStrictConvexAtOne_of_strictConvexOn hΦ) μ ν hμν

/-- Data-processing inequality for `finitePhiDiv` under any map `g : α → β` on finite
measurable singleton spaces when `μ ≪ ν`. -/
theorem finitePhiDiv_map_le {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) {α β : Type*} [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (g : α → β) : finitePhiDiv Φ (μ.map g) (ν.map g) ≤ finitePhiDiv Φ μ ν := by
  classical
  have hg : Measurable g := measurable_of_finite_singleton g
  rw [finitePhiDiv_def, finitePhiDiv_def]; refine sub_le_sub_right ?_ (Φ 1)
  have hfib : ∀ (ρ : Measure α) [IsFiniteMeasure ρ] (y : β), (ρ.map g).real {y} =
      ∑ x ∈ Finset.univ.filter (fun x ↦ g x = y), ρ.real {x} := fun ρ _ y ↦ by
    rw [Measure.real, Measure.map_apply hg (measurableSet_singleton y), show g ⁻¹' {y} =
      ((Finset.univ.filter (fun x ↦ g x = y) : Finset α) : Set α) by ext; simp,
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]; rfl
  have hle_y : ∀ y : β, (ν.map g).real {y} * Φ ((μ.map g).real {y} / (ν.map g).real {y}) ≤
      ∑ x ∈ Finset.univ.filter (fun x ↦ g x = y), ν.real {x} * Φ (μ.real {x} / ν.real {x}) := by
    intro y; set S := Finset.univ.filter (fun x : α ↦ g x = y)
    by_cases hy : (ν.map g).real {y} = 0
    · have hνx : ∀ x ∈ S, ν.real {x} = 0 := fun x hx ↦ le_antisymm ((Finset.single_le_sum
        (fun _ _ ↦ measureReal_nonneg) hx).trans_eq ((hfib ν y).symm.trans hy)) measureReal_nonneg
      rw [hy, zero_mul]; exact (Finset.sum_eq_zero fun x hx ↦ by simp [hνx x hx]).ge
    · have hj := hΦ.map_sum_le (t := S) (w := fun x : α ↦ ν.real {x} / (ν.map g).real {y})
        (p := fun x : α ↦ μ.real {x} / ν.real {x}) (fun _ _ ↦ div_nonneg measureReal_nonneg
          measureReal_nonneg) (by rw [← Finset.sum_div, ← hfib ν y, div_self hy])
        (fun _ _ ↦ Set.mem_Ici.2 (div_nonneg measureReal_nonneg measureReal_nonneg))
      simp only [smul_eq_mul] at hj
      have havg : (∑ x ∈ S, (ν.real {x} / (ν.map g).real {y}) * (μ.real {x} / ν.real {x})) =
          (μ.map g).real {y} / (ν.map g).real {y} := by rw [Finset.sum_congr rfl fun x _ ↦
        by rw [div_mul_eq_mul_div, measureReal_mul_div_self_of_ac hμν x], ← Finset.sum_div,
        ← hfib μ y]
      rw [havg] at hj
      have hmul := mul_le_mul_of_nonneg_left hj (lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)).le
      rw [Finset.mul_sum] at hmul
      exact hmul.trans_eq (Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hy])
  calc ∑ y : β, (ν.map g).real {y} * Φ ((μ.map g).real {y} / (ν.map g).real {y})
      ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x ↦ g x = y), ν.real {x} *
          Φ (μ.real {x} / ν.real {x}) := Finset.sum_le_sum fun y _ ↦ hle_y y
    _ = ∑ x : α, ν.real {x} * Φ (μ.real {x} / ν.real {x}) := Finset.sum_fiberwise Finset.univ g _

private lemma finitePhiDiv_map_of_injective (Φ : ℝ → ℝ) {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ ν : Measure α) {g : α → β} (hg_inj : Function.Injective g) :
    finitePhiDiv Φ (μ.map g) (ν.map g) = finitePhiDiv Φ μ ν := by
  classical
  have hg : Measurable g := measurable_of_finite_singleton g
  rw [finitePhiDiv_def, finitePhiDiv_def]; congr 1
  have hzero : ∀ y ∈ Finset.univ, y ∉ Finset.univ.image g →
      (ν.map g).real {y} * Φ ((μ.map g).real {y} / (ν.map g).real {y}) = 0 := fun y _ hy ↦ by
    have hpre : g ⁻¹' {y} = ∅ := by ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]; exact fun hgx ↦ hy (Finset.mem_image.2 ⟨x, by simp, hgx⟩)
    simp [Measure.real, Measure.map_apply hg (measurableSet_singleton y), hpre]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) hzero,
    Finset.sum_image (fun x₁ _ x₂ _ h ↦ hg_inj h)]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp [Measure.real, Measure.map_apply hg (measurableSet_singleton (g x)),
      show g ⁻¹' {g x} = {x} by ext; simp [hg_inj.eq_iff]]

end FinitePhiDivMore

/-! ### $\Phi$-Entropy, Conditional Expectation, and Conditional $\Phi$-Entropy -/

section PhiEntropy

/-- $\Phi$-entropy $H_\Phi^P(f) = \mathbb{E}_P[\Phi(f)] - \Phi(\mathbb{E}_P[f])$ of a real-valued
random variable $f$ under $P$. -/
def phiEntropyRV (Φ : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, Φ (f ω) ∂P - Φ (∫ ω, f ω ∂P)

/-- Definitional unfolding of `phiEntropyRV`. -/
lemma phiEntropyRV_def (Φ : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (P : Measure Ω) :
    phiEntropyRV Φ f P = ∫ ω, Φ (f ω) ∂P - Φ (∫ ω, f ω ∂P) := by rfl

/-- Jensen's inequality for `phiEntropyRV`: when `Φ` is convex on `[0, ∞)`, `P` is a probability
measure, and `f ≥ 0` a.e. with `f` and `Φ ∘ f` integrable, `0 ≤ phiEntropyRV Φ f P`. -/
theorem phiEntropyRV_nonneg {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) {Ω : Type*}
    [MeasurableSpace Ω] {f : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω) (hf_int : Integrable f P) (hΦf_int : Integrable (Φ ∘ f) P) :
    0 ≤ phiEntropyRV Φ f P := by
  rw [phiEntropyRV_def, sub_nonneg]; set m := ∫ ω, f ω ∂P
  have hm_nn : 0 ≤ m := integral_nonneg_of_ae hf_nn
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hae0 : f =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).1 hm0.symm
    have haeΦ : (fun ω ↦ Φ (f ω)) =ᵐ[P] fun _ ↦ Φ 0 := hae0.mono fun ω hω ↦ by simp [hω]
    rw [← hm0, integral_congr_ae haeΦ, integral_const, probReal_univ, one_smul]
  · have hm_int : m ∈ interior (Set.Ici (0 : ℝ)) := by simpa using hm_pos
    set a := derivWithin Φ (Set.Ioi m) m
    have hsupp : ∀ y ∈ Set.Ici (0 : ℝ), Φ m + a * (y - m) ≤ Φ y := fun y hy ↦ by
      rcases lt_trichotomy y m with hlt | rfl | hgt
      · have hsl := (hΦ.slope_le_leftDeriv_of_mem_interior hy hm_int hlt).trans
          (hΦ.leftDeriv_le_rightDeriv_of_mem_interior hm_int)
        rw [slope_def_field] at hsl
        have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.2 hlt).le
        rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at hmul; linarith
      · simp
      · have hsl := hΦ.rightDeriv_le_slope_of_mem_interior hm_int hy hgt
        rw [slope_def_field] at hsl
        have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.2 hgt).le
        rw [div_mul_cancel₀ _ (sub_pos.2 hgt).ne'] at hmul; linarith
    let g₁ : Ω → ℝ := fun _ ↦ Φ m; let g₂ : Ω → ℝ := fun ω ↦ a * (f ω - m)
    have hg₁ : Integrable g₁ P := integrable_const (Φ m)
    have hg₂ : Integrable g₂ P := (hf_int.sub (integrable_const m)).const_mul a
    have hint_le := integral_mono_ae (hg₁.add hg₂) hΦf_int (hf_nn.mono fun ω hω ↦ hsupp (f ω) hω)
    have hsub : ∫ ω, (f ω - m) ∂P = 0 := by
      have h := integral_sub hf_int (integrable_const m)
      rw [integral_const, probReal_univ, one_smul] at h; exact h.trans (sub_self m)
    have h2 : ∫ ω, g₁ ω ∂P = Φ m := by simp [g₁, integral_const, probReal_univ]
    have h3 : ∫ ω, g₂ ω ∂P = 0 := by
      simpa [g₂] using (integral_const_mul a (fun ω ↦ f ω - m)).trans (by rw [hsub, mul_zero])
    exact ((integral_add hg₁ hg₂).trans (by rw [h2, h3, add_zero])) ▸ hint_le

/-- Nonnegativity of `phiEntropyRV Φ (g ∘ X) P` when `X` takes values in a finite measurable
singleton space `α` and `g ≥ 0` everywhere. -/
theorem phiEntropyRV_comp_nonneg {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) {Ω α : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ phiEntropyRV Φ (g ∘ X) P :=
  phiEntropyRV_nonneg hΦ (ae_of_all P fun ω ↦ hg (X ω))
    (integrable_comp_of_finite hX g) (integrable_comp_of_finite hX (Φ ∘ g))

/-- Elementary conditional expectation `y ↦ E_P[f | Y = y]` on singleton fibers of `Y`. -/
def condExpRV {Ω β : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (Y : Ω → β)
    (P : Measure Ω) : β → ℝ :=
  fun y ↦ if P (Y ⁻¹' {y}) = 0 then 0 else (∫ ω in Y ⁻¹' {y}, f ω ∂P) / P.real (Y ⁻¹' {y})

/-- Definitional unfolding of `condExpRV`. -/
lemma condExpRV_def {Ω β : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (Y : Ω → β)
    (P : Measure Ω) : condExpRV f Y P = fun y ↦
      if P (Y ⁻¹' {y}) = 0 then 0 else (∫ ω in Y ⁻¹' {y}, f ω ∂P) / P.real (Y ⁻¹' {y}) := by rfl

private lemma measureReal_mul_condExpRV {Ω β : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (Y : Ω → β)
    (P : Measure Ω) [IsFiniteMeasure P] (y : β) :
    P.real (Y ⁻¹' {y}) * condExpRV f Y P y = ∫ ω in Y ⁻¹' {y}, f ω ∂P := by
  rw [condExpRV_def]; dsimp only
  split_ifs with hy
  · simp [Measure.real, hy, Measure.restrict_eq_zero.2 hy]
  · exact mul_div_cancel₀ _ (ENNReal.toReal_pos hy (measure_ne_top P _)).ne'

/-- Nonnegativity of `condExpRV f Y P` when `f ≥ 0` almost everywhere under `P`. -/
theorem condExpRV_nonneg {Ω β : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (Y : Ω → β) {P : Measure Ω} (hf : ∀ᵐ ω ∂P, 0 ≤ f ω) (y : β) : 0 ≤ condExpRV f Y P y := by
  rw [condExpRV_def]; dsimp only
  split_ifs with hy
  · exact le_rfl
  · exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hf)) measureReal_nonneg

/-- Law of total expectation for `condExpRV`: `∫ ω, condExpRV f Y P (Y ω) ∂P = ∫ ω, f ω ∂P`. -/
theorem integral_condExpRV_comp {Ω β : Type*} [MeasurableSpace Ω] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) {Y : Ω → β} (hY : AEMeasurable Y P) :
    ∫ ω, condExpRV f Y P (Y ω) ∂P = ∫ ω, f ω ∂P := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [integral_comp_eq_sum_measureReal hY (condExpRV f Y P)]
  simp_rw [measureReal_mul_condExpRV]; exact (integral_eq_sum_setIntegral_fiber hf hY).symm

/-- Tower property of `condExpRV`: conditioning `condExpRV f Y P ∘ Y` on `g ∘ Y` equals
conditioning `f` on `g ∘ Y`. -/
theorem condExpRV_comp_eq {Ω β γ : Type*} [MeasurableSpace Ω] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) {Y : Ω → β} (hY : AEMeasurable Y P) (g : β → γ) :
    condExpRV (condExpRV f Y P ∘ Y) (g ∘ Y) P = condExpRV f (g ∘ Y) P := by
  let _ : Fintype β := Fintype.ofFinite β; ext z
  by_cases hz : P ((g ∘ Y) ⁻¹' {z}) = 0
  · simp [condExpRV_def, hz]
  · conv_lhs => rw [condExpRV_def]
    conv_rhs => rw [condExpRV_def]
    dsimp only; rw [ite_eq_right hz, ite_eq_right hz]; congr 1
    let Q : Measure Ω := P.restrict ((g ∘ Y) ⁻¹' {z})
    have hYQ : AEMeasurable Y Q := hY.mono_measure Measure.restrict_le_self
    change ∫ ω, (condExpRV f Y P ∘ Y) ω ∂Q = ∫ ω, f ω ∂Q; dsimp only [Function.comp_apply]
    rw [integral_comp_eq_sum_measureReal hYQ (condExpRV f Y P),
      integral_eq_sum_setIntegral_fiber hf.integrableOn hYQ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hQset : ∫ ω in Y ⁻¹' {y}, f ω ∂Q = ∫ ω in Y ⁻¹' {y} ∩ (g ∘ Y) ⁻¹' {z}, f ω ∂P := by
      have hae_r : (Y ⁻¹' {y} : Set Ω) =ᵐ[Q] (hY.mk Y) ⁻¹' {y} :=
        ae_restrict_of_ae (hY.ae_eq_mk.mono fun ω hω ↦ by simp [hω])
      rw [Measure.restrict_congr_set hae_r, Measure.restrict_restrict (hY.measurable_mk
        (measurableSet_singleton y))]
      exact setIntegral_congr_set (hY.ae_eq_mk.mono fun ω hω ↦
        and_congr_left fun _ ↦ by simp [hω])
    rw [measureReal_preimage_aemeasurable_inter hY y ((g ∘ Y) ⁻¹' {z}), hQset]
    by_cases hgy : g y = z
    · rw [Set.inter_eq_left.2 fun ω hω ↦ by
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff] at hω ⊢
        rw [hω, hgy], measureReal_mul_condExpRV]
    · have hinter : Y ⁻¹' {y} ∩ (g ∘ Y) ⁻¹' {z} = ∅ := by
        ext; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact hgy
      simp [hinter]

/-- Finite-alphabet summation formula for `condExpRV (f ∘ X) Y P y`. -/
theorem condExpRV_comp_eq_sum {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) (f : α → ℝ) (Y : Ω → β) (y : β) :
    condExpRV (f ∘ X) Y P y =
      ∑ x : α, (P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y})) * f x := by
  rw [condExpRV_def]; dsimp only
  split_ifs with hy
  · simp [Measure.real, hy]
  · change (∫ ω, f (X ω) ∂(P.restrict (Y ⁻¹' {y}))) / P.real (Y ⁻¹' {y}) = _
    rw [integral_comp_eq_sum_measureReal (hX.mono_measure Measure.restrict_le_self) f,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_preimage_aemeasurable_inter hX x (Y ⁻¹' {y}), mul_div_right_comm]

/-- Conditional $\Phi$-entropy $H_\Phi^P(f \mid Y)$ of `f` given `Y`. -/
def condPhiEntropyRV (Φ : ℝ → ℝ) {Ω β : Type*} [MeasurableSpace Ω]
    [Fintype β] (f : Ω → ℝ) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  ∑ y : β, P.real (Y ⁻¹' {y}) * ((∫ ω in Y ⁻¹' {y}, Φ (f ω) ∂P) / P.real (Y ⁻¹' {y}) -
    Φ ((∫ ω in Y ⁻¹' {y}, f ω ∂P) / P.real (Y ⁻¹' {y})))

/-- Definitional unfolding of `condPhiEntropyRV`. -/
lemma condPhiEntropyRV_def (Φ : ℝ → ℝ) {Ω β : Type*} [MeasurableSpace Ω]
    [Fintype β] (f : Ω → ℝ) (Y : Ω → β) (P : Measure Ω) :
    condPhiEntropyRV Φ f Y P = ∑ y : β, P.real (Y ⁻¹' {y}) * ((∫ ω in Y ⁻¹' {y}, Φ (f ω) ∂P) /
      P.real (Y ⁻¹' {y}) - Φ ((∫ ω in Y ⁻¹' {y}, f ω ∂P) / P.real (Y ⁻¹' {y}))) := by rfl

/-- Nonnegativity of conditional $\Phi$-entropy `condPhiEntropyRV Φ f Y P` for convex `Φ` on
`[0, ∞)` and `f ≥ 0` almost everywhere. -/
theorem condPhiEntropyRV_nonneg {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) {Ω β : Type*}
    [MeasurableSpace Ω] [Fintype β] {f : Ω → ℝ} (Y : Ω → β)
    {P : Measure Ω} [IsFiniteMeasure P] (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω) (hf_int : Integrable f P)
    (hΦf_int : Integrable (Φ ∘ f) P) : 0 ≤ condPhiEntropyRV Φ f Y P := by
  rw [condPhiEntropyRV_def]; refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hy : P (Y ⁻¹' {y}) = 0
  · simp [Measure.real, hy]
  · let Py : Measure Ω := (P (Y ⁻¹' {y}))⁻¹ • P.restrict (Y ⁻¹' {y})
    have hPy : IsProbabilityMeasure Py := ⟨by rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hy (measure_ne_top P _)]⟩
    have hint_Py : ∀ (g : Ω → ℝ), Integrable g P → Integrable g Py ∧
        ∫ ω, g ω ∂Py = (∫ ω in Y ⁻¹' {y}, g ω ∂P) / P.real (Y ⁻¹' {y}) := fun g hg ↦
      ⟨hg.integrableOn.smul_measure (ENNReal.inv_ne_top.2 hy), by
        rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real, inv_mul_eq_div]⟩
    have hnn_Py : ∀ᵐ ω ∂Py, 0 ≤ f ω := by
      rw [ae_iff, smul_apply, smul_eq_mul, ae_iff.1 (ae_restrict_of_ae hf_nn), mul_zero]
    have hΦf' : Integrable (fun ω ↦ Φ (f ω)) P := hΦf_int
    have hj := phiEntropyRV_nonneg hΦ hnn_Py (hint_Py f hf_int).1 (hint_Py _ hΦf').1
    rw [phiEntropyRV_def, (hint_Py _ hΦf').2, (hint_Py f hf_int).2] at hj
    exact mul_nonneg measureReal_nonneg hj

/-- **Chain rule for $\Phi$-entropy**:
`phiEntropyRV Φ f P = phiEntropyRV Φ (condExpRV f Y P ∘ Y) P + condPhiEntropyRV Φ f Y P`. -/
theorem phiEntropyRV_eq_condExp_add_condPhiEntropyRV (Φ : ℝ → ℝ) {Ω β : Type*} [MeasurableSpace Ω]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {f : Ω → ℝ} {Y : Ω → β}
    {P : Measure Ω} [IsFiniteMeasure P] (hf_int : Integrable f P)
    (hΦf_int : Integrable (Φ ∘ f) P) (hY : AEMeasurable Y P) :
    phiEntropyRV Φ f P = phiEntropyRV Φ (condExpRV f Y P ∘ Y) P + condPhiEntropyRV Φ f Y P := by
  rw [phiEntropyRV_def, phiEntropyRV_def]
  have hΦf' : Integrable (fun ω ↦ Φ (f ω)) P := hΦf_int
  change ∫ ω, Φ (f ω) ∂P - Φ (∫ ω, f ω ∂P) = (∫ ω, Φ (condExpRV f Y P (Y ω)) ∂P -
    Φ (∫ ω, condExpRV f Y P (Y ω) ∂P)) + condPhiEntropyRV Φ f Y P
  rw [integral_condExpRV_comp hf_int hY,
    integral_comp_eq_sum_measureReal hY (fun y ↦ Φ (condExpRV f Y P y)),
    condPhiEntropyRV_def, integral_eq_sum_setIntegral_fiber hΦf' hY]
  have hsum : (∑ y : β, P.real (Y ⁻¹' {y}) * Φ (condExpRV f Y P y)) +
      ∑ y : β, P.real (Y ⁻¹' {y}) * ((∫ ω in Y ⁻¹' {y}, Φ (f ω) ∂P) / P.real (Y ⁻¹' {y}) -
        Φ ((∫ ω in Y ⁻¹' {y}, f ω ∂P) / P.real (Y ⁻¹' {y}))) =
      ∑ y : β, ∫ ω in Y ⁻¹' {y}, Φ (f ω) ∂P := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : P (Y ⁻¹' {y}) = 0
    · simp [Measure.real, hy, Measure.restrict_eq_zero.2 hy]
    · have hyr : P.real (Y ⁻¹' {y}) ≠ 0 := (ENNReal.toReal_pos hy (measure_ne_top P _)).ne'
      rw [condExpRV_def]; dsimp only; rw [ite_eq_right hy, mul_sub, mul_div_cancel₀ _ hyr]; ring
  linarith

/-- **Data-processing monotonicity of conditional expectation for $\Phi$-entropy**:
`phiEntropyRV Φ (condExpRV f (g ∘ Y) P ∘ (g ∘ Y)) P ≤ phiEntropyRV Φ (condExpRV f Y P ∘ Y) P`. -/
theorem phiEntropyRV_condExp_comp_le {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) {Ω β γ : Type*}
    [MeasurableSpace Ω] [Finite β] [Finite γ] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] {f : Ω → ℝ} {Y : Ω → β}
    {P : Measure Ω} [IsFiniteMeasure P] (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω) (hf_int : Integrable f P)
    (hY : AEMeasurable Y P) (g : β → γ) :
    phiEntropyRV Φ (condExpRV f (g ∘ Y) P ∘ (g ∘ Y)) P ≤
      phiEntropyRV Φ (condExpRV f Y P ∘ Y) P := by
  let _ : Fintype β := Fintype.ofFinite β; let _ : Fintype γ := Fintype.ofFinite γ
  have hce_int : Integrable (condExpRV f Y P ∘ Y) P :=
    integrable_comp_of_finite hY (condExpRV f Y P)
  have hΦce_int : Integrable (Φ ∘ (condExpRV f Y P ∘ Y)) P :=
    integrable_comp_of_finite hY (Φ ∘ condExpRV f Y P)
  have hchain := phiEntropyRV_eq_condExp_add_condPhiEntropyRV Φ hce_int hΦce_int
    ((measurable_of_finite_singleton g).comp_aemeasurable hY)
  rw [condExpRV_comp_eq hf_int hY g] at hchain
  have hcond_nn : 0 ≤ condPhiEntropyRV Φ (condExpRV f Y P ∘ Y) (g ∘ Y) P :=
    condPhiEntropyRV_nonneg hΦ (g ∘ Y) (ae_of_all P fun ω ↦ condExpRV_nonneg Y hf_nn (Y ω))
      hce_int hΦce_int
  linarith

end PhiEntropy

/-! ### $\Phi$-Mutual Information -/

section PhiMutualInfo

/-- $\Phi$-mutual information $I_\Phi^P(X; Y) = D_\Phi((X, Y)_\# P \Vert X_\# P \otimes Y_\# P)$
of finite-alphabet random variables `X` and `Y`. -/
def phiMutualInfoRV (Φ : ℝ → ℝ) {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  finitePhiDiv Φ (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y))

/-- Definitional unfolding of `phiMutualInfoRV`. -/
lemma phiMutualInfoRV_def (Φ : ℝ → ℝ) {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    phiMutualInfoRV Φ X Y P =
      finitePhiDiv Φ (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y)) := by rfl

private lemma prod_map_phi_term (Φ : ℝ → ℝ) {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] (X : Ω → α)
    (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (x : α) (y : β) :
    ((P.map X).prod (P.map Y)).real {(x, y)} * Φ ((P.map fun ω ↦ (X ω, Y ω)).real {(x, y)} /
      ((P.map X).prod (P.map Y)).real {(x, y)}) = (P.real (X ⁻¹' {x}) * P.real (Y ⁻¹' {y})) *
      Φ (P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) / (P.real (X ⁻¹' {x}) * P.real (Y ⁻¹' {y}))) := by
  have := Measure.isFiniteMeasure_map P Y; rw [prod_real_singleton,
    measureReal_aemeasurable_singleton hX, measureReal_aemeasurable_singleton hY,
    measureReal_aemeasurable_pair hX hY]

/-- Nonnegativity of `phiMutualInfoRV Φ X Y P` when `Φ` is convex on `[0, ∞)` and `P` is a
probability measure. -/
theorem phiMutualInfoRV_nonneg {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β)
    (P : Measure Ω) [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    0 ≤ phiMutualInfoRV Φ X Y P := by
  have := isProbabilityMeasure_map_of_ae (hX.prodMk hY)
  have := isProbabilityMeasure_map_of_ae hX; have := isProbabilityMeasure_map_of_ae hY
  exact finitePhiDiv_nonneg hΦ _ _ (map_prodMk_ac_prod hX hY)

/-- Symmetry of `phiMutualInfoRV Φ X Y P` in `X` and `Y`. -/
theorem phiMutualInfoRV_comm (Φ : ℝ → ℝ) {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    phiMutualInfoRV Φ X Y P = phiMutualInfoRV Φ Y X P := by
  have := Measure.isFiniteMeasure_map P (fun ω ↦ (X ω, Y ω))
  have := Measure.isFiniteMeasure_map P X; have := Measure.isFiniteMeasure_map P Y
  rw [phiMutualInfoRV_def, phiMutualInfoRV_def, ← finitePhiDiv_map_of_injective Φ _ _
    Prod.swap_injective, AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
    (hX.prodMk hY), Measure.prod_swap]; rfl

/-- Likelihood-ratio $\Phi$-entropy representation of `phiMutualInfoRV Φ X Y P`. -/
theorem phiMutualInfoRV_eq_sum_phiEntropyRV (Φ : ℝ → ℝ) {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    phiMutualInfoRV Φ X Y P = ∑ x : α, P.real (X ⁻¹' {x}) * phiEntropyRV Φ
      ((fun y ↦ P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) /
        (P.real (X ⁻¹' {x}) * P.real (Y ⁻¹' {y}))) ∘ Y) P := by
  have := isProbabilityMeasure_map_of_ae hX
  rw [phiMutualInfoRV_def, finitePhiDiv_def, Fintype.sum_prod_type]
  have hsum_x : (∑ x : α, P.real (X ⁻¹' {x})) = 1 := by
    simp_rw [← measureReal_aemeasurable_singleton hX]
    exact sum_measureReal_singleton_eq_one (P.map X)
  have hterm : ∀ x : α, P.real (X ⁻¹' {x}) * phiEntropyRV Φ
      ((fun y ↦ P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) / (P.real (X ⁻¹' {x}) * P.real (Y ⁻¹' {y}))) ∘ Y) P =
      (∑ y : β, ((P.map X).prod (P.map Y)).real {(x, y)} * Φ ((P.map fun ω ↦ (X ω, Y ω)).real
        {(x, y)} / ((P.map X).prod (P.map Y)).real {(x, y)})) - P.real (X ⁻¹' {x}) * Φ 1 := by
    intro x
    let fx : β → ℝ := fun y ↦
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) / (P.real (X ⁻¹' {x}) * P.real (Y ⁻¹' {y}))
    rw [phiEntropyRV_def]
    change P.real (X ⁻¹' {x}) * (∫ ω, Φ (fx (Y ω)) ∂P - Φ (∫ ω, fx (Y ω) ∂P)) = _
    rw [integral_comp_eq_sum_measureReal hY (fun y ↦ Φ (fx y)),
      integral_comp_eq_sum_measureReal hY fx]
    simp_rw [prod_map_phi_term Φ X Y P hX hY x, mul_assoc, ← Finset.mul_sum]
    by_cases hx : P.real (X ⁻¹' {x}) = 0
    · simp [hx]
    · have havg_fx : (∑ y : β, P.real (Y ⁻¹' {y}) * fx y) = 1 := by
        have hfib : ∀ y : β, P.real (Y ⁻¹' {y}) * fx y =
            P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) / P.real (X ⁻¹' {x}) := fun y ↦ by
          dsimp only [fx]; by_cases hy : P.real (Y ⁻¹' {y}) = 0
          · have hxy0 : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
              le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hy) measureReal_nonneg
            simp [hy, hxy0]
          · field_simp [hx, hy]
        rw [Finset.sum_congr rfl fun y _ ↦ hfib y, ← Finset.sum_div,
          sum_measureReal_inter_right hX hY x, div_self hx]
      rw [havg_fx, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_x, one_mul]

/-- Exact equality between `phiMutualInfoRV (fun t ↦ t * Real.log t) X Y P` and
`(mutualInfoRV X Y P).toReal`. -/
theorem phiMutualInfoRV_mulLog {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    phiMutualInfoRV (fun t : ℝ ↦ t * Real.log t) X Y P = (mutualInfoRV X Y P).toReal := by
  have := isProbabilityMeasure_map_of_ae (hX.prodMk hY)
  have := isProbabilityMeasure_map_of_ae hX; have := isProbabilityMeasure_map_of_ae hY
  set μ := P.map fun ω ↦ (X ω, Y ω); set ν := (P.map X).prod (P.map Y)
  have hac : μ ≪ ν := map_prodMk_ac_prod hX hY
  rw [phiMutualInfoRV_def, finitePhiDiv_def, one_mul, Real.log_one, sub_zero,
    mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hX hY,
    Measure.snd_map_prodMk₀ hX hY, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; simp only [smul_eq_mul]
  by_cases hν : ν {z} = 0
  · have hνr : ν.real {z} = 0 := by simp [Measure.real, hν]
    have hμr : μ.real {z} = 0 := by simp [Measure.real, hac hν]
    rw [hνr, hμr, zero_mul, zero_mul]
  · rw [Measure.llr_eq_log_real_div_real_singleton μ ν z hν (measure_ne_top ν {z}),
      ← mul_assoc, measureReal_mul_div_self_of_ac hac z]

/-- Right data-processing inequality for `phiMutualInfoRV`: post-composing `Y` with any function
`g : β → γ` cannot increase `phiMutualInfoRV`. -/
theorem phiMutualInfoRV_comp_right_le {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (g : β → γ) : phiMutualInfoRV Φ X (g ∘ Y) P ≤ phiMutualInfoRV Φ X Y P := by
  have hg : Measurable g := measurable_of_finite_singleton g
  have := Measure.isFiniteMeasure_map P X; have := Measure.isFiniteMeasure_map P Y
  have hmap1 : (P.map fun ω ↦ (X ω, (g ∘ Y) ω)) = (P.map fun ω ↦ (X ω, Y ω)).map
      (Prod.map id g) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hg).aemeasurable
      (hX.prodMk hY)]; rfl
  have hmap2 : ((P.map X).prod (P.map (g ∘ Y))) = ((P.map X).prod (P.map Y)).map
      (Prod.map id g) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hY,
      ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id]
  rw [phiMutualInfoRV_def, phiMutualInfoRV_def, hmap1, hmap2]
  exact finitePhiDiv_map_le hΦ _ _ (map_prodMk_ac_prod hX hY) (Prod.map id g)

/-- Left data-processing inequality for `phiMutualInfoRV`: post-composing `X` with any function
`f : α → γ` cannot increase `phiMutualInfoRV`. -/
theorem phiMutualInfoRV_comp_left_le {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (f : α → γ) : phiMutualInfoRV Φ (f ∘ X) Y P ≤ phiMutualInfoRV Φ X Y P := by
  rw [phiMutualInfoRV_comm Φ (f ∘ X) Y P ((measurable_of_finite_singleton f).comp_aemeasurable hX)
    hY, phiMutualInfoRV_comm Φ X Y P hX hY]
  exact phiMutualInfoRV_comp_right_le hΦ hY hX f

/-- Characterization of independence `X ⟂ᵢ[P] Y` via vanishing `phiMutualInfoRV Φ X Y P = 0`
when `Φ` is convex on `[0, ∞)` and strictly convex at `1` (`IsStrictConvexAtOne Φ`). -/
theorem phiMutualInfoRV_eq_zero_iff_indepFun_of_isStrictConvexAtOne {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ1 : IsStrictConvexAtOne Φ)
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] {X : Ω → α}
    {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) : phiMutualInfoRV Φ X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  have := isProbabilityMeasure_map_of_ae (hX.prodMk hY)
  have := isProbabilityMeasure_map_of_ae hX; have := isProbabilityMeasure_map_of_ae hY
  rw [phiMutualInfoRV_def,
    finitePhiDiv_eq_zero_iff_of_isStrictConvexAtOne hΦ hΦ1 _ _ (map_prodMk_ac_prod hX hY),
    indepFun_iff_map_prod_eq_prod_map_map hX hY]

/-- If `Φ` is convex on `[0, ∞)` and strictly convex at `1` (`IsStrictConvexAtOne Φ`), then
`phiMutualInfoRV Φ X Y P = 0` implies `X ⟂ᵢ[P] Y`. -/
theorem indepFun_of_phiMutualInfoRV_eq_zero_of_isStrictConvexAtOne {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ1 : IsStrictConvexAtOne Φ)
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] {X : Ω → α}
    {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h0 : phiMutualInfoRV Φ X Y P = 0) : X ⟂ᵢ[P] Y :=
  (phiMutualInfoRV_eq_zero_iff_indepFun_of_isStrictConvexAtOne hΦ hΦ1 hX hY).1 h0

/-- Characterization of independence `X ⟂ᵢ[P] Y` via vanishing `phiMutualInfoRV Φ X Y P = 0`
when `Φ` is strictly convex on `[0, ∞)`. -/
theorem phiMutualInfoRV_eq_zero_iff_indepFun {Φ : ℝ → ℝ} (hΦ : StrictConvexOn ℝ (Set.Ici 0) Φ)
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] {X : Ω → α}
    {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) : phiMutualInfoRV Φ X Y P = 0 ↔ X ⟂ᵢ[P] Y :=
  phiMutualInfoRV_eq_zero_iff_indepFun_of_isStrictConvexAtOne
    hΦ.convexOn (isStrictConvexAtOne_of_strictConvexOn hΦ) hX hY

/-- If `Φ` is strictly convex on `[0, ∞)` and `phiMutualInfoRV Φ X Y P = 0`, then `X ⟂ᵢ[P] Y`. -/
theorem indepFun_of_phiMutualInfoRV_eq_zero {Φ : ℝ → ℝ} (hΦ : StrictConvexOn ℝ (Set.Ici 0) Φ)
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] {X : Ω → α}
    {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h0 : phiMutualInfoRV Φ X Y P = 0) : X ⟂ᵢ[P] Y :=
  (phiMutualInfoRV_eq_zero_iff_indepFun hΦ hX hY).1 h0

end PhiMutualInfo

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The total-variation generator $\Phi(t) = \lvert t - 1\rvert$ is strictly convex at $1$ on
$[0, \infty)$ (`IsStrictConvexAtOne`). -/
theorem abs_sub_one_isStrictConvexAtOne : IsStrictConvexAtOne (fun t : ℝ ↦ |t - 1|) := by
  intro x _ y _ a b ha hb _ _ hxy
  simp only [sub_self, abs_zero]
  by_contra! hle
  have hx1 : x = 1 := sub_eq_zero.1 <| abs_eq_zero.1 <| le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith [mul_nonneg hb.le (abs_nonneg (y - 1))]) ha)
    (abs_nonneg _)
  have hy1 : y = 1 := sub_eq_zero.1 <| abs_eq_zero.1 <| le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith [mul_nonneg ha.le (abs_nonneg (x - 1))]) hb)
    (abs_nonneg _)
  exact hxy (hx1.trans hy1.symm)

/-- The total-variation generator $\Phi(t) = \lvert t - 1\rvert$ is not strictly convex on
$[0, \infty)$, witnessing that `IsStrictConvexAtOne` strictly generalizes `StrictConvexOn`. -/
theorem not_strictConvexOn_abs_sub_one :
    ¬ StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ |t - 1|) := by
  intro h
  have hlt := h.2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show (3 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hlt
  norm_num at hlt

/-- Concrete non-vacuity witness on `Bool`: for $\Phi(t) = (t - 1)^2$, the diagonal coupling on
`Bool × Bool` has strictly positive $\Phi$-mutual information ($I_\Phi = 1 > 0$), whereas the
independent product of uniform Bernoulli laws has $I_\Phi = 0$. -/
theorem exists_bool_phiMutualInfoRV_pos_and_zero :
    (∃ (P : Measure (Bool × Bool)) (X Y : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
        0 < phiMutualInfoRV (fun t : ℝ ↦ (t - 1) ^ 2) X Y P) ∧
    (∃ (P : Measure (Bool × Bool)) (X Y : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
        phiMutualInfoRV (fun t : ℝ ↦ (t - 1) ^ 2) X Y P = 0) := by
  let u : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let diag : Bool → Bool × Bool := fun b ↦ (b, b)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  let P_diag : Measure (Bool × Bool) := u.map diag; let P_prod : Measure (Bool × Bool) := u.prod u
  have hdiag_prob : IsProbabilityMeasure P_diag := isProbabilityMeasure_map_of_ae hdiag.aemeasurable
  refine ⟨⟨P_diag, Prod.fst, Prod.snd, hdiag_prob, measurable_fst, measurable_snd, ?_⟩,
    ⟨P_prod, Prod.fst, Prod.snd, inferInstance, measurable_fst, measurable_snd, ?_⟩⟩
  · have hcvx : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
      refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
      have hsq : 0 < a * b * (x - y) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))
      have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by linear_combination hab
      have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * (x - 1) + b * (y - 1)) ^ 2 =
          a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * (x - 1) ^ 2 + b * (y - 1) ^ 2) := by ring
      rw [hab, sub_self, zero_mul, add_zero] at hid; rw [hlin]; linarith
    refine lt_of_le_of_ne (phiMutualInfoRV_nonneg hcvx.convexOn Prod.fst Prod.snd P_diag
      measurable_fst.aemeasurable measurable_snd.aemeasurable) (Ne.symm fun h0 ↦ ?_)
    have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.1 (indepFun_of_phiMutualInfoRV_eq_zero
      hcvx measurable_fst.aemeasurable measurable_snd.aemeasurable h0)) {true} {false}
      (measurableSet_singleton true) (measurableSet_singleton false)
    have hleft : P_diag ((Prod.fst : Bool × Bool → Bool) ⁻¹' {true} ∩
        Prod.snd ⁻¹' {false}) = 0 := by
      rw [Measure.map_apply hdiag ((measurable_fst (measurableSet_singleton true)).inter
        (measurable_snd (measurableSet_singleton false))),
        show diag ⁻¹' (Prod.fst ⁻¹' {true} ∩ Prod.snd ⁻¹' {false}) = ∅ by ext; simp [diag],
        measure_empty]
    have htf : P_diag ((Prod.fst : Bool × Bool → Bool) ⁻¹' {true}) = 2⁻¹ := by
      rw [Measure.map_apply hdiag (measurable_fst (measurableSet_singleton true)),
        show diag ⁻¹' (Prod.fst ⁻¹' {true}) = {true} by ext; simp [diag],
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
        PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
    have hff : P_diag ((Prod.snd : Bool × Bool → Bool) ⁻¹' {false}) = 2⁻¹ := by
      rw [Measure.map_apply hdiag (measurable_snd (measurableSet_singleton false)),
        show diag ⁻¹' (Prod.snd ⁻¹' {false}) = {false} by ext; simp [diag],
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
        PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
    rw [hleft, htf, hff] at h1; norm_num at h1
  · rw [phiMutualInfoRV_def, show (P_prod.map fun z : Bool × Bool ↦ (z.1, z.2)) = P_prod from
      Measure.map_id, show P_prod.map Prod.fst = u from by rw [Measure.map_fst_prod, measure_univ,
      one_smul], show P_prod.map Prod.snd = u from by rw [Measure.map_snd_prod, measure_univ,
      one_smul]]; exact finitePhiDiv_self _ P_prod

end Witnesses

end PaperLib.InformationTheory
