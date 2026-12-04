module

public import PaperLib.InformationTheory.Entropy.PhiEntropy.ClassF
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Prod

/-!
# $\Phi$-Entropy Tensorization, Conditional-Independence Monotonicity, and Hypersimplex Bounds

This module establishes the scalar $\Phi$-entropy inequalities associated with generators in
`PhiEntropyClassF` together with the hypersimplex convex-combination decomposition under standard
Lean axioms:
1. Bregman–Jensen independence inequality (`phiEntropyRV_condExp_le_condPhiEntropyRV`) and
   conditional-independence / Markov-chain monotonicity (`phiEntropyRV_condExp_le_of_condIndepRV`,
   `phiEntropyRV_condExp_le_of_condIndepFun`).
2. Two-variable superadditivity (`phiEntropyRV_condExp_add_le_of_indepFun`) and finite-product
   tensorization (`sum_phiEntropyRV_condExp_le_of_iIndepFun_fin`,
   `sum_phiEntropyRV_condExp_le_of_iIndepFun`).
3. Hypersimplex convex-hull decomposition (`exists_convex_comb_powersetCard`) and coordinatewise
   domination (`exists_convex_comb_powersetCard_le`).

## Main results

- `PaperLib.InformationTheory.phiEntropyRV_condExp_le_condPhiEntropyRV`.
- `PaperLib.InformationTheory.phiEntropyRV_condExp_le_of_condIndepRV`,
  `PaperLib.InformationTheory.phiEntropyRV_condExp_le_of_condIndepFun`.
- `PaperLib.InformationTheory.phiEntropyRV_condExp_add_le_of_indepFun`,
  `PaperLib.InformationTheory.sum_phiEntropyRV_condExp_le_of_iIndepFun_fin`,
  `PaperLib.InformationTheory.sum_phiEntropyRV_condExp_le_of_iIndepFun`.
- `PaperLib.InformationTheory.exists_convex_comb_powersetCard`,
  `PaperLib.InformationTheory.exists_convex_comb_powersetCard_le`.

## References

- D. Chafaï, *Entropies, convexity, and functional inequalities, On $\Phi$-entropies and
  $\Phi$-Sobolev inequalities*, Kyoto J. Math. 44 (2004), no. 2, 325–363,
  DOI: 10.1215/kjm/1250283556.
- F. Bolley and I. Gentil, *$\Phi$-entropy inequalities for diffusion semigroups*, J. Math. Pures
  Appl. 93 (2010), no. 5, 449–473, DOI: 10.1016/j.matpur.2010.02.004.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, DOI: 10.1093/acprof:oso/9780199535255.001.0001.
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, DOI: 10.1007/978-3-319-00227-9.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.InformationTheory

/-! ### Bregman–Jensen Independence, Markov Monotonicity, and Tensorization -/

section TensorizationAndMarkov

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) :
    Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma integrable_comp_of_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) (h : α → ℝ) : Integrable (h ∘ X) P := by
  let _ : Fintype α := Fintype.ofFinite α
  exact Integrable.of_bound
    ((measurable_of_finite_singleton h).comp_aemeasurable hX).aestronglyMeasurable
    (∑ x : α, ‖h x‖) (ae_of_all P fun ω ↦ Finset.single_le_sum (fun x _ ↦ norm_nonneg (h x))
      (Finset.mem_univ (X ω)))

private lemma integral_comp_eq_sum_measureReal {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → β} (hY : AEMeasurable Y P) (h : β → ℝ) :
    ∫ ω, h (Y ω) ∂P = ∑ y : β, P.real (Y ⁻¹' {y}) * h y := by
  let Y' := hY.mk Y
  have hmeas : ∀ y : β, MeasurableSet (Y' ⁻¹' {y}) :=
    fun y ↦ hY.measurable_mk (measurableSet_singleton y)
  have hdisj : Pairwise (Function.onFun Disjoint fun y : β ↦ Y' ⁻¹' {y}) := fun _ _ hy ↦
    Set.disjoint_left.2 fun _ (h1 : Y' _ = _) (h2 : Y' _ = _) ↦ hy (h1.symm.trans h2)
  rw [integral_congr_ae (hY.ae_eq_mk.mono fun _ hω ↦ congrArg h hω), ← setIntegral_univ,
    ← show (⋃ y : β, Y' ⁻¹' {y}) = Set.univ by ext; simp, integral_iUnion (μ := P)
      (f := fun ω ↦ h (Y' ω)) hmeas hdisj
      (integrable_comp_of_finite hY.measurable_mk.aemeasurable h).integrableOn, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [setIntegral_congr_fun (hmeas y) fun _ (hω : Y' _ = y) ↦ by rw [hω], setIntegral_const,
    smul_eq_mul, show P.real (Y' ⁻¹' {y}) = P.real (Y ⁻¹' {y}) by
      rw [Measure.real, Measure.real]; exact congrArg ENNReal.toReal (measure_congr
        (hY.ae_eq_mk.symm.mono fun ω (hω : Y' ω = Y ω) ↦ by simp only [Set.mem_preimage]; rw [hω]))]

private lemma isProbabilityMeasure_map_of_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) := ⟨by
  rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma sum_measureReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  rw [← probReal_univ (μ := μ), Measure.real, show (Set.univ : Set α) =
    ((Finset.univ : Finset α) : Set α) by simp, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl

private lemma measure_eq_of_real_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  let _ : Fintype α := Fintype.ofFinite α; ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).1 (h x)

private lemma prod_real_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (x : α) (y : β) :
    (μ.prod ν).real {(x, y)} = μ.real {x} * ν.real {y} := by
  rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]; rfl

private lemma measureReal_aemeasurable_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {X : Ω → α}
    (hX : AEMeasurable X P) (x : α) : (P.map X).real {x} = P.real (X ⁻¹' {x}) :=
  congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x))

private lemma measureReal_aemeasurable_pair {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (x : α) (y : β) :
    (P.map fun ω ↦ (X ω, Y ω)).real {(x, y)} = P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
  rw [Measure.real, Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]

private lemma indepFun_measureReal_inter {Ω α₁ α₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSingletonClass α₁] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hind : X₁ ⟂ᵢ[P] X₂) (x₁ : α₁) (x₂ : α₂) :
    P.real (X₁ ⁻¹' {x₁} ∩ X₂ ⁻¹' {x₂}) = P.real (X₁ ⁻¹' {x₁}) * P.real (X₂ ⁻¹' {x₂}) := by
  have := isProbabilityMeasure_map_of_ae hX₁; have := isProbabilityMeasure_map_of_ae hX₂
  rw [← measureReal_aemeasurable_pair hX₁ hX₂,
    (indepFun_iff_map_prod_eq_prod_map_map hX₁ hX₂).1 hind, prod_real_singleton,
    measureReal_aemeasurable_singleton hX₁, measureReal_aemeasurable_singleton hX₂]

private lemma tendsto_finset_sum {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_phi_condExp_le_of_prod_weights {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] (p₁ : α₁ → ℝ) (p₂ : α₂ → ℝ)
    (hp₁_nn : ∀ x₁, 0 ≤ p₁ x₁) (hp₁_sum : ∑ x₁, p₁ x₁ = 1)
    (hp₂_nn : ∀ x₂, 0 ≤ p₂ x₂) (hp₂_sum : ∑ x₂, p₂ x₂ = 1)
    (g : α₁ × α₂ → ℝ) (hg : ∀ x₁ x₂, 0 ≤ g (x₁, x₂)) :
    (∑ x₁, p₁ x₁ * Φ (∑ x₂, p₂ x₂ * g (x₁, x₂))) - Φ (∑ x₁, ∑ x₂, p₁ x₁ * p₂ x₂ * g (x₁, x₂)) ≤
    (∑ x₁, ∑ x₂, p₁ x₁ * p₂ x₂ * Φ (g (x₁, x₂))) - ∑ x₂, p₂ x₂ * Φ (∑ x₁, p₁ x₁ * g (x₁, x₂)) := by
  let m₁ : α₁ → ℝ := fun x₁ ↦ ∑ x₂, p₂ x₂ * g (x₁, x₂)
  let m₂ : α₂ → ℝ := fun x₂ ↦ ∑ x₁, p₁ x₁ * g (x₁, x₂)
  let m : ℝ := ∑ x₁, ∑ x₂, p₁ x₁ * p₂ x₂ * g (x₁, x₂)
  have hm₁_nn : ∀ x₁, 0 ≤ m₁ x₁ :=
    fun x₁ ↦ Finset.sum_nonneg fun x₂ _ ↦ mul_nonneg (hp₂_nn x₂) (hg x₁ x₂)
  have hm₂_nn : ∀ x₂, 0 ≤ m₂ x₂ :=
    fun x₂ ↦ Finset.sum_nonneg fun x₁ _ ↦ mul_nonneg (hp₁_nn x₁) (hg x₁ x₂)
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun x₁ _ ↦
    Finset.sum_nonneg fun x₂ _ ↦ mul_nonneg (mul_nonneg (hp₁_nn x₁) (hp₂_nn x₂)) (hg x₁ x₂)
  have hpos_case : ∀ ε > (0 : ℝ), (∑ x₁, p₁ x₁ * Φ (m₁ x₁ + ε)) - Φ (m + ε) ≤
      (∑ x₁, ∑ x₂, p₁ x₁ * p₂ x₂ * Φ (g (x₁, x₂) + ε)) - ∑ x₂, p₂ x₂ * Φ (m₂ x₂ + ε) :=
    fun ε hε ↦ by
      have havg_x₂ : ∑ x₂, p₂ x₂ * (m₂ x₂ + ε) = m + ε := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp₂_sum, one_mul, m₂,
          Finset.mul_sum]; rw [Finset.sum_comm]
        exact congrArg (· + ε)
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hj_x₁ : ∀ x₁, bregmanDiv Φ (m₁ x₁ + ε) (m + ε) ≤
          ∑ x₂, p₂ x₂ * bregmanDiv Φ (g (x₁, x₂) + ε) (m₂ x₂ + ε) := fun x₁ ↦ by
        have hj := hΦ.convexOn_bregmanDiv.map_sum_le (t := Finset.univ) (w := p₂)
          (p := fun x₂ ↦ (g (x₁, x₂) + ε, m₂ x₂ + ε)) (fun x₂ _ ↦ hp₂_nn x₂) hp₂_sum
          (fun x₂ _ ↦ ⟨add_pos_of_nonneg_of_pos (hg x₁ x₂) hε,
            add_pos_of_nonneg_of_pos (hm₂_nn x₂) hε⟩)
        have hsum_pt : (∑ x₂ : α₂, p₂ x₂ • (g (x₁, x₂) + ε, m₂ x₂ + ε)) = (m₁ x₁ + ε, m + ε) := by
          ext
          · simp only [Prod.fst_sum, Prod.smul_mk, smul_eq_mul, mul_add, Finset.sum_add_distrib,
              ← Finset.sum_mul, hp₂_sum, one_mul, m₁]
          · simpa only [Prod.snd_sum, Prod.smul_mk, smul_eq_mul] using havg_x₂
        rwa [hsum_pt] at hj
      have hsum_ineq := Finset.sum_le_sum fun x₁ (_ : x₁ ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hj_x₁ x₁) (hp₁_nn x₁)
      have havg_x₁ : ∑ x₁, p₁ x₁ * (m₁ x₁ + ε) = m + ε := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp₁_sum, one_mul, m₁,
          Finset.mul_sum]
        exact congrArg (· + ε)
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hlhs : (∑ x₁, p₁ x₁ * bregmanDiv Φ (m₁ x₁ + ε) (m + ε)) =
          (∑ x₁, p₁ x₁ * Φ (m₁ x₁ + ε)) - Φ (m + ε) := by
        have hterm : ∀ x₁, p₁ x₁ * bregmanDiv Φ (m₁ x₁ + ε) (m + ε) =
            (p₁ x₁ * Φ (m₁ x₁ + ε) - p₁ x₁ * Φ (m + ε)) -
              deriv Φ (m + ε) * (p₁ x₁ * (m₁ x₁ + ε) - p₁ x₁ * (m + ε)) := fun _ ↦ by
          simp only [bregmanDiv_def]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁_sum, one_mul,
          ← Finset.mul_sum]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁_sum, one_mul, havg_x₁, sub_self,
          mul_zero, sub_zero]
      have hrhs : (∑ x₁, p₁ x₁ * ∑ x₂, p₂ x₂ * bregmanDiv Φ (g (x₁, x₂) + ε) (m₂ x₂ + ε)) =
          (∑ x₁, ∑ x₂, p₁ x₁ * p₂ x₂ * Φ (g (x₁, x₂) + ε)) - ∑ x₂, p₂ x₂ * Φ (m₂ x₂ + ε) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have hinner : ∀ x₂, (∑ x₁, p₁ x₁ * (p₂ x₂ * bregmanDiv Φ (g (x₁, x₂) + ε) (m₂ x₂ + ε))) =
            (∑ x₁, p₁ x₁ * p₂ x₂ * Φ (g (x₁, x₂) + ε)) - p₂ x₂ * Φ (m₂ x₂ + ε) := fun x₂ ↦ by
          have hterm : ∀ x₁, p₁ x₁ * (p₂ x₂ * bregmanDiv Φ (g (x₁, x₂) + ε) (m₂ x₂ + ε)) =
              (p₁ x₁ * p₂ x₂ * Φ (g (x₁, x₂) + ε) - p₁ x₁ * (p₂ x₂ * Φ (m₂ x₂ + ε))) -
              p₂ x₂ * deriv Φ (m₂ x₂ + ε) * (p₁ x₁ * (g (x₁, x₂) + ε) - p₁ x₁ * (m₂ x₂ + ε)) :=
            fun _ ↦ by simp only [bregmanDiv_def]; ring
          have havg2 : ∑ x₁, p₁ x₁ * (g (x₁, x₂) + ε) = m₂ x₂ + ε := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp₁_sum, one_mul, m₂]
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁_sum, one_mul,
            ← Finset.mul_sum]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁_sum, one_mul, havg2, sub_self,
            mul_zero, sub_zero]
        simp_rw [hinner, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
      rwa [hlhs, hrhs] at hsum_ineq
  have htend_add : ∀ x ≥ (0 : ℝ), Tendsto (fun ε : ℝ ↦ Φ (x + ε)) (𝓝[>] 0) (𝓝 (Φ x)) :=
    fun x hx ↦ by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have ht0 : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.add hid
      exact (hΦ.continuousOn x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht0,
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ Set.mem_Ici.2 (by linarith)⟩)
  exact le_of_tendsto_of_tendsto
    ((tendsto_finset_sum Finset.univ fun x₁ _ ↦
      (htend_add (m₁ x₁) (hm₁_nn x₁)).const_mul (p₁ x₁)).sub (htend_add m hm_nn))
    ((tendsto_finset_sum Finset.univ fun x₁ _ ↦ tendsto_finset_sum Finset.univ fun x₂ _ ↦
      (htend_add (g (x₁, x₂)) (hg x₁ x₂)).const_mul (p₁ x₁ * p₂ x₂)).sub
      (tendsto_finset_sum Finset.univ fun x₂ _ ↦ (htend_add (m₂ x₂) (hm₂_nn x₂)).const_mul (p₂ x₂)))
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hpos_case ε hε)

private lemma condExpRV_prod_indep_eq {Ω α₁ α₂ : Type*} [MeasurableSpace Ω]
    [Finite α₁] [Fintype α₂] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hind : X₁ ⟂ᵢ[P] X₂)
    (g : α₁ × α₂ → ℝ) (x₁ : α₁) (hx₁ : P (X₁ ⁻¹' {x₁}) ≠ 0) :
    condExpRV (fun ω ↦ g (X₁ ω, X₂ ω)) X₁ P x₁ = ∑ x₂ : α₂, P.real (X₂ ⁻¹' {x₂}) * g (x₁, x₂) := by
  classical
  let _ : Fintype α₁ := Fintype.ofFinite α₁
  let W : Ω → α₁ × α₂ := fun ω ↦ (X₁ ω, X₂ ω)
  change condExpRV (g ∘ W) X₁ P x₁ = _
  rw [condExpRV_comp_eq_sum (hX₁.prodMk hX₂) g X₁ x₁, Fintype.sum_prod_type]
  have hrow : ∀ x₁' : α₁,
      (∑ x₂ : α₂, (P.real (W ⁻¹' {(x₁', x₂)} ∩ X₁ ⁻¹' {x₁}) /
        P.real (X₁ ⁻¹' {x₁})) * g (x₁', x₂)) =
      if x₁' = x₁ then ∑ x₂ : α₂, P.real (X₂ ⁻¹' {x₂}) * g (x₁, x₂) else 0 := fun x₁' ↦ by
    split_ifs with h
    · subst h; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      have hinter : W ⁻¹' {(x₁', x₂)} ∩ X₁ ⁻¹' {x₁'} = X₁ ⁻¹' {x₁'} ∩ X₂ ⁻¹' {x₂} := by
        ext ω; simp [W, Prod.mk.injEq]; tauto
      have hpos : P.real (X₁ ⁻¹' {x₁'}) ≠ 0 := (ENNReal.toReal_pos hx₁ (measure_ne_top P _)).ne'
      rw [hinter, indepFun_measureReal_inter hX₁ hX₂ hind x₁' x₂]; field_simp
    · refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
      rw [show W ⁻¹' {(x₁', x₂)} ∩ X₁ ⁻¹' {x₁} = ∅ by
        ext; simp only [W, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Prod.mk.injEq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨rfl, _⟩ h1; exact h h1]; simp [Measure.real]
  rw [Finset.sum_congr rfl fun x₁' _ ↦ hrow x₁']; simp

private lemma condPhiEntropyRV_prod_indep_eq (Φ : ℝ → ℝ) {Ω α₁ α₂ : Type*} [MeasurableSpace Ω]
    [Fintype α₁] [Fintype α₂] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hind : X₁ ⟂ᵢ[P] X₂) (g : α₁ × α₂ → ℝ) : condPhiEntropyRV Φ (fun ω ↦ g (X₁ ω, X₂ ω)) X₂ P =
      (∑ x₁ : α₁, ∑ x₂ : α₂, P.real (X₁ ⁻¹' {x₁}) * P.real (X₂ ⁻¹' {x₂}) * Φ (g (x₁, x₂))) -
        ∑ x₂ : α₂, P.real (X₂ ⁻¹' {x₂}) * Φ (∑ x₁ : α₁, P.real (X₁ ⁻¹' {x₁}) * g (x₁, x₂)) := by
  rw [condPhiEntropyRV_def]
  have hterm : ∀ x₂ : α₂, P.real (X₂ ⁻¹' {x₂}) *
        ((∫ ω in X₂ ⁻¹' {x₂}, Φ (g (X₁ ω, X₂ ω)) ∂P) / P.real (X₂ ⁻¹' {x₂}) -
          Φ ((∫ ω in X₂ ⁻¹' {x₂}, g (X₁ ω, X₂ ω) ∂P) / P.real (X₂ ⁻¹' {x₂}))) =
      (∑ x₁ : α₁, P.real (X₁ ⁻¹' {x₁}) * P.real (X₂ ⁻¹' {x₂}) * Φ (g (x₁, x₂))) -
        P.real (X₂ ⁻¹' {x₂}) * Φ (∑ x₁ : α₁, P.real (X₁ ⁻¹' {x₁}) * g (x₁, x₂)) := fun x₂ ↦ by
    by_cases hx₂ : P (X₂ ⁻¹' {x₂}) = 0
    · simp [Measure.real, hx₂]
    · have hce1 : (∫ ω in X₂ ⁻¹' {x₂}, g (X₁ ω, X₂ ω) ∂P) / P.real (X₂ ⁻¹' {x₂}) =
          ∑ x₁ : α₁, P.real (X₁ ⁻¹' {x₁}) * g (x₁, x₂) := by
        have h := condExpRV_prod_indep_eq hX₂ hX₁ hind.symm (fun p ↦ g (p.2, p.1)) x₂ hx₂
        rw [condExpRV_def] at h; simpa [hx₂] using h
      have hce2 : (∫ ω in X₂ ⁻¹' {x₂}, Φ (g (X₁ ω, X₂ ω)) ∂P) / P.real (X₂ ⁻¹' {x₂}) =
          ∑ x₁ : α₁, P.real (X₁ ⁻¹' {x₁}) * Φ (g (x₁, x₂)) := by
        have h := condExpRV_prod_indep_eq hX₂ hX₁ hind.symm (fun p ↦ Φ (g (p.2, p.1))) x₂ hx₂
        rw [condExpRV_def] at h; simpa [hx₂] using h
      rw [hce1, hce2, mul_sub, Finset.mul_sum]
      exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hterm, Finset.sum_sub_distrib]; rw [Finset.sum_comm]

/-- **Bregman–Jensen independence inequality**: for $\Phi \in \mathscr{F}$, independent
finite-alphabet random variables $X_1, X_2$, and $f(\omega) = g(X_1(\omega), X_2(\omega))$ with
$g \ge 0$, we have $H_\Phi(\mathbb{E}_P[f \mid X_1]) \le H_\Phi(f \mid X_2)$. -/
theorem phiEntropyRV_condExp_le_condPhiEntropyRV {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {Ω α₁ α₂ : Type*} [MeasurableSpace Ω] [Finite α₁] [Fintype α₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hind : X₁ ⟂ᵢ[P] X₂) {g : α₁ × α₂ → ℝ} (hg : ∀ x₁ x₂, 0 ≤ g (x₁, x₂)) :
    phiEntropyRV Φ (condExpRV (fun ω ↦ g (X₁ ω, X₂ ω)) X₁ P ∘ X₁) P ≤
      condPhiEntropyRV Φ (fun ω ↦ g (X₁ ω, X₂ ω)) X₂ P := by
  let _ : Fintype α₁ := Fintype.ofFinite α₁
  have := isProbabilityMeasure_map_of_ae hX₁; have := isProbabilityMeasure_map_of_ae hX₂
  let p₁ : α₁ → ℝ := fun x₁ ↦ P.real (X₁ ⁻¹' {x₁})
  let p₂ : α₂ → ℝ := fun x₂ ↦ P.real (X₂ ⁻¹' {x₂})
  have hp₁_sum : ∑ x₁ : α₁, p₁ x₁ = 1 := by
    simp_rw [p₁, ← measureReal_aemeasurable_singleton hX₁]
    exact sum_measureReal_singleton_eq_one (P.map X₁)
  have hp₂_sum : ∑ x₂ : α₂, p₂ x₂ = 1 := by
    simp_rw [p₂, ← measureReal_aemeasurable_singleton hX₂]
    exact sum_measureReal_singleton_eq_one (P.map X₂)
  let f : Ω → ℝ := fun ω ↦ g (X₁ ω, X₂ ω)
  have hf_int : Integrable f P := integrable_comp_of_finite (hX₁.prodMk hX₂) g
  have hlhs_eq : phiEntropyRV Φ (condExpRV f X₁ P ∘ X₁) P =
      (∑ x₁ : α₁, p₁ x₁ * Φ (∑ x₂ : α₂, p₂ x₂ * g (x₁, x₂))) -
        Φ (∑ x₁ : α₁, ∑ x₂ : α₂, p₁ x₁ * p₂ x₂ * g (x₁, x₂)) := by
    rw [phiEntropyRV_def]
    have hint1 : ∫ ω, Φ ((condExpRV f X₁ P ∘ X₁) ω) ∂P =
        ∑ x₁ : α₁, p₁ x₁ * Φ (condExpRV f X₁ P x₁) :=
      integral_comp_eq_sum_measureReal hX₁ (fun x₁ ↦ Φ (condExpRV f X₁ P x₁))
    have hint2 : ∫ ω, (condExpRV f X₁ P ∘ X₁) ω ∂P = ∫ ω, f ω ∂P :=
      integral_condExpRV_comp hf_int hX₁
    have hint_f : ∫ ω, f ω ∂P = ∑ x₁ : α₁, ∑ x₂ : α₂, p₁ x₁ * p₂ x₂ * g (x₁, x₂) := by
      change ∫ ω, g (X₁ ω, X₂ ω) ∂P = _
      rw [integral_comp_eq_sum_measureReal (hX₁.prodMk hX₂) g, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [show (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' {(x₁, x₂)} = X₁ ⁻¹' {x₁} ∩ X₂ ⁻¹' {x₂} by ext; simp,
        indepFun_measureReal_inter hX₁ hX₂ hind x₁ x₂]
    have hsum1 : (∑ x₁ : α₁, p₁ x₁ * Φ (condExpRV f X₁ P x₁)) =
        ∑ x₁ : α₁, p₁ x₁ * Φ (∑ x₂ : α₂, p₂ x₂ * g (x₁, x₂)) :=
      Finset.sum_congr rfl fun x₁ _ ↦ by
        by_cases hx₁ : P (X₁ ⁻¹' {x₁}) = 0
        · simp [p₁, Measure.real, hx₁]
        · rw [condExpRV_prod_indep_eq hX₁ hX₂ hind g x₁ hx₁]
    dsimp only [Function.comp_apply] at hint1 hint2 ⊢; rw [hint1, hint2, hint_f, hsum1]
  rw [hlhs_eq, condPhiEntropyRV_prod_indep_eq Φ hX₁ hX₂ hind g]
  exact sum_phi_condExp_le_of_prod_weights hΦ p₁ p₂ (fun _ ↦ measureReal_nonneg) hp₁_sum
    (fun _ ↦ measureReal_nonneg) hp₂_sum g hg

private lemma condPhiEntropyRV_fiber_le_of_condIndepRV {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Finite β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hcond : CondIndepRV X Y Z P) {g : α × β × γ → ℝ} (hg : ∀ x y z, 0 ≤ g (x, y, z))
    (z : γ) :
    P.real (Z ⁻¹' {z}) *
      ((∫ ω in Z ⁻¹' {z},
          Φ (condExpRV (fun ω' ↦ g (X ω', Y ω', Z ω')) (fun ω' ↦ (Y ω', Z ω')) P (Y ω, Z ω)) ∂P) /
          P.real (Z ⁻¹' {z}) -
        Φ ((∫ ω in Z ⁻¹' {z},
          condExpRV (fun ω' ↦ g (X ω', Y ω', Z ω')) (fun ω' ↦ (Y ω', Z ω')) P (Y ω, Z ω) ∂P) /
          P.real (Z ⁻¹' {z}))) ≤
    ∑ x : α, P.real ((fun ω ↦ (X ω, Z ω)) ⁻¹' {(x, z)}) *
      ((∫ ω in (fun ω ↦ (X ω, Z ω)) ⁻¹' {(x, z)}, Φ (g (X ω, Y ω, Z ω)) ∂P) /
          P.real ((fun ω ↦ (X ω, Z ω)) ⁻¹' {(x, z)}) -
        Φ ((∫ ω in (fun ω ↦ (X ω, Z ω)) ⁻¹' {(x, z)}, g (X ω, Y ω, Z ω) ∂P) /
          P.real ((fun ω ↦ (X ω, Z ω)) ⁻¹' {(x, z)}))) := by
  let _ : Fintype β := Fintype.ofFinite β
  let f : Ω → ℝ := fun ω ↦ g (X ω, Y ω, Z ω)
  let YZ : Ω → β × γ := fun ω ↦ (Y ω, Z ω)
  let XZ : Ω → α × γ := fun ω ↦ (X ω, Z ω)
  let ceYZ : β × γ → ℝ := condExpRV f YZ P
  by_cases hz : P (Z ⁻¹' {z}) = 0
  · have hzr : P.real (Z ⁻¹' {z}) = 0 := by simp [Measure.real, hz]
    have hxzr : ∀ x : α, P.real (XZ ⁻¹' {(x, z)}) = 0 := fun x ↦ by
      have hsub : XZ ⁻¹' {(x, z)} ⊆ Z ⁻¹' {z} := fun ω hω ↦ by
        simp only [XZ, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω ⊢
        exact hω.2
      exact le_antisymm ((measureReal_mono hsub).trans_eq hzr) measureReal_nonneg
    change P.real (Z ⁻¹' {z}) * _ ≤ ∑ x : α, P.real (XZ ⁻¹' {(x, z)}) * _
    simp [hzr, hxzr]
  · let E : Set Ω := Z ⁻¹' {z}
    have hE : NullMeasurableSet E P := hZ.nullMeasurableSet_preimage (measurableSet_singleton z)
    have hzr_pos : 0 < P.real E := ENNReal.toReal_pos hz (measure_ne_top P _)
    let Pz : Measure Ω := (P E)⁻¹ • P.restrict E
    have hPz : IsProbabilityMeasure Pz := ⟨by rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hz (measure_ne_top P _)]⟩
    have hPz_real : ∀ {S : Set Ω}, NullMeasurableSet S P →
        Pz.real S = P.real (S ∩ E) / P.real E := fun {S} hS ↦ by
      rw [Measure.real, smul_apply, smul_eq_mul,
        Measure.restrict_apply₀ (hS.mono_ac Measure.restrict_le_self.absolutelyContinuous),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real, inv_mul_eq_div]
    let mY : ∀ y : β, NullMeasurableSet (Y ⁻¹' {y}) P :=
      fun y ↦ hY.nullMeasurableSet_preimage (measurableSet_singleton y)
    let mX : ∀ x : α, NullMeasurableSet (X ⁻¹' {x}) P :=
      fun x ↦ hX.nullMeasurableSet_preimage (measurableSet_singleton x)
    have hX_Pz : AEMeasurable X Pz := (hX.mono_measure Measure.restrict_le_self).smul_measure _
    have hY_Pz : AEMeasurable Y Pz := (hY.mono_measure Measure.restrict_le_self).smul_measure _
    have hind_Pz : Y ⟂ᵢ[Pz] X := by
      refine (indepFun_iff_map_prod_eq_prod_map_map hY_Pz hX_Pz).2
        (measure_eq_of_real_singleton_eq fun ⟨y, x⟩ ↦ ?_)
      have := isProbabilityMeasure_map_of_ae hY_Pz; have := isProbabilityMeasure_map_of_ae hX_Pz
      rw [measureReal_aemeasurable_pair hY_Pz hX_Pz, prod_real_singleton,
        measureReal_aemeasurable_singleton hY_Pz, measureReal_aemeasurable_singleton hX_Pz,
        hPz_real ((mY y).inter (mX x)), hPz_real (mY y), hPz_real (mX x)]
      have hc := (condIndepRV_iff X Y Z P).1 hcond x y z
      rw [Set.inter_comm (X ⁻¹' {x}) (Y ⁻¹' {y})] at hc
      have hzr : P.real E ≠ 0 := hzr_pos.ne'; dsimp only [E]
      rw [div_mul_div_comm, div_eq_div_iff hzr (mul_ne_zero hzr hzr), ← mul_assoc, hc]; ring
    let gz : β × α → ℝ := fun q ↦ g (q.2, q.1, z)
    have hineq := mul_le_mul_of_nonneg_left
      (phiEntropyRV_condExp_le_condPhiEntropyRV hΦ hY_Pz hX_Pz hind_Pz (g := gz) fun y x ↦ hg x y z)
      hzr_pos.le
    have hce_eq : ∀ y : β, Pz (Y ⁻¹' {y}) ≠ 0 →
        condExpRV (fun ω ↦ gz (Y ω, X ω)) Y Pz y = ceYZ (y, z) := fun y hy ↦ by
      let Eyz : Set Ω := YZ ⁻¹' {(y, z)}
      have hEyz_eq : Eyz = Y ⁻¹' {y} ∩ E := by ext; simp [Eyz, YZ, E]
      have hEyz_null : NullMeasurableSet Eyz P := hEyz_eq ▸ (mY y).inter hE
      have hyz_ne : P Eyz ≠ 0 := fun h0 ↦ hy <| by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply₀
          ((mY y).mono_ac (Measure.restrict_le_self (s := E)).absolutelyContinuous),
          ← hEyz_eq, h0, mul_zero]
      have hres : Pz.restrict (Y ⁻¹' {y}) = (P E)⁻¹ • P.restrict Eyz := by
        rw [Measure.restrict_smul, Measure.restrict_restrict₀
          ((mY y).mono_ac (Measure.restrict_le_self (s := E)).absolutelyContinuous), hEyz_eq]
      have h1 : condExpRV (fun ω ↦ gz (Y ω, X ω)) Y Pz y =
          (∫ ω in Y ⁻¹' {y}, gz (Y ω, X ω) ∂Pz) / Pz.real (Y ⁻¹' {y}) := by
        rw [condExpRV_def]; exact ite_eq_right_iff.mpr fun h ↦ (hy h).elim
      have h2 : ceYZ (y, z) = (∫ ω in Eyz, f ω ∂P) / P.real Eyz := by
        dsimp only [ceYZ]; rw [condExpRV_def]; exact ite_eq_right_iff.mpr fun h ↦ (hyz_ne h).elim
      rw [h1, h2, show ∫ ω in Y ⁻¹' {y}, gz (Y ω, X ω) ∂Pz =
          (P.real E)⁻¹ * ∫ ω in Eyz, gz (Y ω, X ω) ∂P by
        rw [hres, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real],
        hPz_real (mY y), ← hEyz_eq, inv_mul_eq_div, div_div_div_cancel_right₀ hzr_pos.ne']
      refine congrArg (· / P.real Eyz) (setIntegral_congr_fun₀ hEyz_null fun ω hω ↦ ?_)
      simp only [Eyz, YZ, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω
      simp [gz, f, hω.2]
    have hint_L : ∀ φ : ℝ → ℝ, ∫ ω, φ (condExpRV (fun ω ↦ gz (Y ω, X ω)) Y Pz (Y ω)) ∂Pz =
          (∫ ω in E, φ (ceYZ (YZ ω)) ∂P) / P.real E := fun φ ↦ by
      rw [integral_comp_eq_sum_measureReal hY_Pz (fun y ↦ φ (condExpRV _ Y Pz y))]
      have hsum_y : (∑ y : β, Pz.real (Y ⁻¹' {y}) * φ (condExpRV _ Y Pz y)) =
          ∑ y : β, Pz.real (Y ⁻¹' {y}) * φ (ceYZ (y, z)) := Finset.sum_congr rfl fun y _ ↦ by
        by_cases hy : Pz (Y ⁻¹' {y}) = 0; · simp [Measure.real, hy]
        · rw [hce_eq y hy]
      have hsum_P : (∑ y : β, Pz.real (Y ⁻¹' {y}) * φ (ceYZ (y, z))) =
          (∫ ω in E, φ (ceYZ (Y ω, z)) ∂P) / P.real E := by
        simp_rw [fun y : β ↦ show Pz.real (Y ⁻¹' {y}) * φ (ceYZ (y, z)) =
            ((P.restrict E).real (Y ⁻¹' {y}) * φ (ceYZ (y, z))) / P.real E by
          rw [hPz_real (mY y), show (P.restrict E).real (Y ⁻¹' {y}) = P.real (Y ⁻¹' {y} ∩ E) by
              rw [Measure.real, Measure.restrict_apply₀
                ((mY y).mono_ac (Measure.restrict_le_self (s := E)).absolutelyContinuous),
                ← Measure.real], div_mul_eq_mul_div],
          ← Finset.sum_div, ← integral_comp_eq_sum_measureReal
          (hY.mono_measure Measure.restrict_le_self) (fun y ↦ φ (ceYZ (y, z)))]
      rw [hsum_y, hsum_P]
      exact congrArg (· / P.real E)
        (setIntegral_congr_fun₀ hE fun ω (hω : Z ω = z) ↦ by simp [YZ, hω])
    have hlhs_eq : P.real E * phiEntropyRV Φ (condExpRV (fun ω ↦ gz (Y ω, X ω)) Y Pz ∘ Y) Pz =
        P.real (Z ⁻¹' {z}) *
          ((∫ ω in Z ⁻¹' {z}, Φ (ceYZ (YZ ω)) ∂P) / P.real (Z ⁻¹' {z}) -
            Φ ((∫ ω in Z ⁻¹' {z}, ceYZ (YZ ω) ∂P) / P.real (Z ⁻¹' {z}))) := by
      rw [phiEntropyRV_def]; have h1 := hint_L Φ; have h2 := hint_L id
      dsimp only [Function.comp_apply, id_eq] at h1 h2 ⊢; rw [h1, h2]
    have hrhs_eq : P.real E * condPhiEntropyRV Φ (fun ω ↦ gz (Y ω, X ω)) X Pz =
        ∑ x : α, P.real (XZ ⁻¹' {(x, z)}) *
          ((∫ ω in XZ ⁻¹' {(x, z)}, Φ (f ω) ∂P) / P.real (XZ ⁻¹' {(x, z)}) -
            Φ ((∫ ω in XZ ⁻¹' {(x, z)}, f ω ∂P) / P.real (XZ ⁻¹' {(x, z)}))) := by
      rw [condPhiEntropyRV_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      let Exz : Set Ω := XZ ⁻¹' {(x, z)}
      have hExz_eq : Exz = X ⁻¹' {x} ∩ E := by ext; simp [Exz, XZ, E]
      have hExz_null : NullMeasurableSet Exz P := hExz_eq ▸ (mX x).inter hE
      rw [← mul_assoc, show P.real E * Pz.real (X ⁻¹' {x}) = P.real Exz by
        rw [hPz_real (mX x), mul_div_cancel₀ _ hzr_pos.ne', hExz_eq]]
      by_cases hxz : P Exz = 0
      · rw [show P.real Exz = 0 by simp [Measure.real, hxz]]; simp
      · have hint_x : ∀ φ : ℝ → ℝ, (∫ ω in X ⁻¹' {x}, φ (gz (Y ω, X ω)) ∂Pz) / Pz.real (X ⁻¹' {x}) =
            (∫ ω in Exz, φ (f ω) ∂P) / P.real Exz := fun φ ↦ by
          have hres : Pz.restrict (X ⁻¹' {x}) = (P E)⁻¹ • P.restrict Exz := by
            rw [Measure.restrict_smul, Measure.restrict_restrict₀
              ((mX x).mono_ac (Measure.restrict_le_self (s := E)).absolutelyContinuous), hExz_eq]
          rw [show ∫ ω in X ⁻¹' {x}, φ (gz (Y ω, X ω)) ∂Pz =
              (P.real E)⁻¹ * ∫ ω in Exz, φ (gz (Y ω, X ω)) ∂P by
            rw [hres, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real],
            hPz_real (mX x), ← hExz_eq, inv_mul_eq_div, div_div_div_cancel_right₀ hzr_pos.ne']
          refine congrArg (· / P.real Exz) (setIntegral_congr_fun₀ hExz_null fun ω hω ↦ ?_)
          simp only [Exz, XZ, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω
          simp [gz, f, hω.2]
        have h1 := hint_x Φ; have h2 := hint_x id; dsimp only [id_eq] at h2; rw [h1, h2]
    rwa [hlhs_eq, hrhs_eq] at hineq

/-- **Conditional-independence (Markov-chain) inequality for $\Phi$-entropy (`CondIndepRV`)**:
for $\Phi \in \mathscr{F}$, finite-alphabet random variables $X, Y, Z$ satisfying
`CondIndepRV X Y Z P` under a probability measure $P$, and
$g : \alpha \times \beta \times \gamma \to \mathbb{R}$ with $g \ge 0$,
$H_\Phi^P(\mathbb{E}_P[g(X, Y, Z) \mid Y, Z] \mid Z) \le H_\Phi^P(g(X, Y, Z) \mid X, Z)$. -/
theorem phiEntropyRV_condExp_le_of_condIndepRV {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Finite β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hcond : CondIndepRV X Y Z P) {g : α × β × γ → ℝ} (hg : ∀ x y z, 0 ≤ g (x, y, z)) :
    condPhiEntropyRV Φ
        (condExpRV (fun ω ↦ g (X ω, Y ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) P ∘ fun ω ↦ (Y ω, Z ω))
        Z P ≤
      condPhiEntropyRV Φ (fun ω ↦ g (X ω, Y ω, Z ω)) (fun ω ↦ (X ω, Z ω)) P := by
  rw [condPhiEntropyRV_def, condPhiEntropyRV_def, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_le_sum fun z _ ↦
    condPhiEntropyRV_fiber_le_of_condIndepRV hΦ hX hY hZ hcond hg z

/-- **Conditional-independence (Markov-chain) inequality for $\Phi$-entropy (`CondIndepFun`)**:
for $\Phi \in \mathscr{F}$ on a standard Borel probability space, if `X ⟂ᵢ[Z, hZ; P] Y` and
$g : \alpha \times \beta \times \gamma \to \mathbb{R}$ satisfies $g \ge 0$, then
$H_\Phi^P(\mathbb{E}_P[g(X, Y, Z) \mid Y, Z] \mid Z) \le H_\Phi^P(g(X, Y, Z) \mid X, Z)$. -/
theorem phiEntropyRV_condExp_le_of_condIndepFun {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {Ω α β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype α] [Finite β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) {hZ : Measurable Z}
    (hcond : X ⟂ᵢ[Z, hZ; P] Y) {g : α × β × γ → ℝ} (hg : ∀ x y z, 0 ≤ g (x, y, z)) :
    condPhiEntropyRV Φ
        (condExpRV (fun ω ↦ g (X ω, Y ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) P ∘ fun ω ↦ (Y ω, Z ω))
        Z P ≤
      condPhiEntropyRV Φ (fun ω ↦ g (X ω, Y ω, Z ω)) (fun ω ↦ (X ω, Z ω)) P :=
  phiEntropyRV_condExp_le_of_condIndepRV hΦ hX.aemeasurable hY.aemeasurable hZ.aemeasurable
    (condIndepRV_of_condIndepFun (hZ := hZ) hcond hX hY) hg

/-- **Two-variable superadditivity of conditional $\Phi$-entropy**: for $\Phi \in \mathscr{F}$,
independent $X_1, X_2$, and $f(\omega) = g(X_1(\omega), X_2(\omega))$ with $g \ge 0$,
$H_\Phi(\mathbb{E}_P[f \mid X_1]) + H_\Phi(\mathbb{E}_P[f \mid X_2]) \le H_\Phi(f)$. -/
theorem phiEntropyRV_condExp_add_le_of_indepFun {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {Ω α₁ α₂ : Type*} [MeasurableSpace Ω] [Finite α₁] [Finite α₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hind : X₁ ⟂ᵢ[P] X₂) {g : α₁ × α₂ → ℝ} (hg : ∀ x₁ x₂, 0 ≤ g (x₁, x₂)) :
    phiEntropyRV Φ (condExpRV (fun ω ↦ g (X₁ ω, X₂ ω)) X₁ P ∘ X₁) P +
      phiEntropyRV Φ (condExpRV (fun ω ↦ g (X₁ ω, X₂ ω)) X₂ P ∘ X₂) P ≤
        phiEntropyRV Φ (fun ω ↦ g (X₁ ω, X₂ ω)) P := by
  let _ : Fintype α₂ := Fintype.ofFinite α₂
  have hW : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := hX₁.prodMk hX₂
  have hchain := phiEntropyRV_eq_condExp_add_condPhiEntropyRV Φ
    (integrable_comp_of_finite hW g) (integrable_comp_of_finite hW (Φ ∘ g)) hX₂
  change phiEntropyRV Φ (fun ω ↦ g (X₁ ω, X₂ ω)) P =
    phiEntropyRV Φ (condExpRV (fun ω ↦ g (X₁ ω, X₂ ω)) X₂ P ∘ X₂) P +
      condPhiEntropyRV Φ (fun ω ↦ g (X₁ ω, X₂ ω)) X₂ P at hchain
  linarith [phiEntropyRV_condExp_le_condPhiEntropyRV hΦ hX₁ hX₂ hind hg]

/-- **Tensorization of $\Phi$-entropy (`Fin n`)**: for $\Phi \in \mathscr{F}$ and mutually
independent finite-alphabet random variables $X_1, \dots, X_n$,
$\sum_{i=1}^n H_\Phi(\mathbb{E}_P[f \mid X_i]) \le H_\Phi(f)$ for $f = g(X_1, \dots, X_n) \ge 0$.
-/
theorem sum_phiEntropyRV_condExp_le_of_iIndepFun_fin {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i : Fin n, Ω → α i}
    (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    {g : (∀ i : Fin n, α i) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ i : Fin n, phiEntropyRV Φ (condExpRV (fun ω ↦ g (fun j ↦ X j ω)) (X i) P ∘ X i) P ≤
      phiEntropyRV Φ (fun ω ↦ g (fun j ↦ X j ω)) P := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hX' : AEMeasurable (fun ω j ↦ X j ω) P := aemeasurable_pi_iff.2 hX
    exact phiEntropyRV_nonneg hΦ.convexOn (ae_of_all P fun _ ↦ hg _)
      (integrable_comp_of_finite hX' g) (integrable_comp_of_finite hX' (Φ ∘ g))
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    let X' : ∀ i : Fin m, Ω → α i.castSucc := fun i ↦ X i.castSucc
    have hX' : ∀ i : Fin m, AEMeasurable (X' i) P := fun i ↦ hX i.castSucc
    let Y₁ : Ω → (∀ i : Fin m, α i.castSucc) := fun ω i ↦ X i.castSucc ω
    let Y₂ : Ω → α (Fin.last m) := X (Fin.last m)
    have hY₁ : AEMeasurable Y₁ P := aemeasurable_pi_iff.2 hX'
    have hY₂ : AEMeasurable Y₂ P := hX (Fin.last m)
    have hind₁₂ : Y₁ ⟂ᵢ[P] Y₂ := by
      have hST : Disjoint (Finset.univ.image Fin.castSucc) {Fin.last m} :=
        Finset.disjoint_singleton_right.2 fun hmem ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem; exact Fin.castSucc_ne_last i hi
      let π₁ : (∀ i : Finset.univ.image Fin.castSucc, α i.1) → (∀ i : Fin m, α i.castSucc) :=
        fun f i ↦ f ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      let π₂ : (∀ i : ({Fin.last m} : Finset (Fin (m + 1))), α i.1) → α (Fin.last m) :=
        fun f ↦ f ⟨Fin.last m, Finset.mem_singleton_self _⟩
      exact (hind.indepFun_finset₀ _ _ hST hX).comp
        (measurable_of_finite_singleton π₁) (measurable_of_finite_singleton π₂)
    let G : (∀ i : Fin m, α i.castSucc) × α (Fin.last m) → ℝ := fun p ↦ g (Fin.snoc p.1 p.2)
    let f : Ω → ℝ := fun ω ↦ g (fun j : Fin (m + 1) ↦ X j ω)
    have hf_int : Integrable f P := integrable_comp_of_finite (aemeasurable_pi_iff.2 hX) g
    have hpair := phiEntropyRV_condExp_add_le_of_indepFun hΦ hY₁ hY₂ hind₁₂ (g := G)
      (fun _ _ ↦ hg _)
    rw [show (fun ω ↦ G (Y₁ ω, Y₂ ω)) = f from funext fun ω ↦ congrArg g (funext (Fin.lastCases
      (by simp [Y₂]) (fun i ↦ by simp [Y₁])))] at hpair
    have hih := ih hX' (hind.precomp (Fin.castSucc_injective (n := m)))
      (g := fun y₁ ↦ condExpRV f Y₁ P y₁)
      (fun y₁ ↦ condExpRV_nonneg Y₁ (ae_of_all P fun _ ↦ hg _) y₁)
    have hih' :
        (∑ i : Fin m, phiEntropyRV Φ (condExpRV f (X i.castSucc) P ∘ X i.castSucc) P) ≤
          phiEntropyRV Φ (condExpRV f Y₁ P ∘ Y₁) P :=
      le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ congrArg
        (fun g ↦ phiEntropyRV Φ (g ∘ X i.castSucc) P)
        (condExpRV_comp_eq hf_int hY₁ (fun y₁ : ∀ j : Fin m, α j.castSucc ↦ y₁ i)).symm)) hih
    change (∑ i : Fin m, phiEntropyRV Φ (condExpRV f (X i.castSucc) P ∘ X i.castSucc) P) +
      phiEntropyRV Φ (condExpRV f (X (Fin.last m)) P ∘ X (Fin.last m)) P ≤ phiEntropyRV Φ f P
    linarith

/-- **Tensorization of $\Phi$-entropy (arbitrary finite index type)**: for $\Phi \in \mathscr{F}$
and mutually independent finite-alphabet random variables $(X_i)_{i \in \iota}$,
$\sum_{i \in \iota} H_\Phi(\mathbb{E}_P[f \mid X_i]) \le H_\Phi(f)$ for $f = g(X) \ge 0$. -/
theorem sum_phiEntropyRV_condExp_le_of_iIndepFun {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ i : ι, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P)
    (hind : iIndepFun X P) {g : (∀ i : ι, α i) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ i : ι, phiEntropyRV Φ (condExpRV (fun ω ↦ g (fun j ↦ X j ω)) (X i) P ∘ X i) P ≤
      phiEntropyRV Φ (fun ω ↦ g (fun j ↦ X j ω)) P := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let X' : ∀ k : Fin (Fintype.card ι), Ω → α (e.symm k) := fun k ↦ X (e.symm k)
  let g' : (∀ k : Fin (Fintype.card ι), α (e.symm k)) → ℝ :=
    fun y ↦ g (fun i ↦ e.symm_apply_apply i ▸ y (e i))
  have hg_eq : (fun ω ↦ g (fun j ↦ X j ω)) = fun ω ↦ g' (fun k ↦ X' k ω) := by
    ext ω; congr 1; ext i; dsimp [X']
    exact (show ∀ (j : ι) (hj : j = i), hj ▸ X j ω = X i ω from by rintro j rfl; rfl) _
      (e.symm_apply_apply i) |>.symm
  have hfin := sum_phiEntropyRV_condExp_le_of_iIndepFun_fin hΦ (fun k ↦ hX (e.symm k))
    (hind.precomp e.symm.injective) (g := g') (fun y ↦ hg _)
  rw [← hg_eq] at hfin; rw [← Equiv.sum_comp e.symm]; exact hfin

end TensorizationAndMarkov

/-! ### Hypersimplex Convex-Combination Decomposition -/

section Hypersimplex

private lemma exists_hypersimplex_split {ι : Type*} (t : Finset ι) (m : ℕ)
    (hm : m + 1 ≤ t.card) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i ∧ w i ≤ 1) (hsum_t : ∑ i ∈ t, w i = (m : ℝ) + 1 - p) : ∃ u v : ι → ℝ,
      (∀ i ∈ t, 0 ≤ u i ∧ u i ≤ 1) ∧ (∑ i ∈ t, u i = (m : ℝ)) ∧
      (∀ i ∈ t, 0 ≤ v i ∧ v i ≤ 1) ∧ (∑ i ∈ t, v i = ((m + 1 : ℕ) : ℝ)) ∧
      (∀ i ∈ t, w i = p * u i + (1 - p) * v i) := by
  classical
  by_cases hp_eq0 : p = 0
  · obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := t.exists_subset_card_eq (by omega : m ≤ t.card)
    refine ⟨fun i ↦ if i ∈ T₀ then 1 else 0, w, fun i _ ↦ by dsimp only; split_ifs <;> norm_num,
      by simp [Finset.sum_ite_mem, Finset.inter_eq_right.2 hT₀_sub, hT₀_card], hw,
      by push_cast; linarith [hp_eq0, hsum_t], fun i _ ↦ by simp [hp_eq0]⟩
  · by_cases hp_eq1 : p = 1
    · obtain ⟨T₁, hT₁_sub, hT₁_card⟩ := t.exists_subset_card_eq hm
      refine ⟨w, fun i ↦ if i ∈ T₁ then 1 else 0, hw, by linarith [hp_eq1, hsum_t],
        fun i _ ↦ by dsimp only; split_ifs <;> norm_num,
        by simp [Finset.sum_ite_mem, Finset.inter_eq_right.2 hT₁_sub, hT₁_card],
        fun i _ ↦ by simp [hp_eq1]⟩
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq0)
      have h1p_pos : 0 < 1 - p := sub_pos.2 (lt_of_le_of_ne hp1 hp_eq1)
      let lo : ι → ℝ := fun i ↦ max 0 ((w i - (1 - p)) / p)
      let hi : ι → ℝ := fun i ↦ min 1 (w i / p)
      have hlo_le_hi : ∀ i ∈ t, lo i ≤ hi i := fun i hi_m ↦ max_le
        (le_min zero_le_one (div_nonneg (hw i hi_m).1 hp_pos.le))
        (le_min ((div_le_one hp_pos).2 (by linarith [(hw i hi_m).2]))
          (div_le_div_of_nonneg_right (by linarith) hp_pos.le))
      have hlo_sum : ∑ i ∈ t, lo i ≤ (m : ℝ) := by
        let T := t.filter (fun i ↦ 1 - p < w i); have hT_sub : T ⊆ t := Finset.filter_subset _ _
        rw [show ∑ i ∈ t, lo i = ∑ i ∈ T, (w i - (1 - p)) / p by
          rw [← Finset.sum_filter_add_sum_filter_not t (fun i ↦ 1 - p < w i), Finset.sum_eq_zero
            (fun i hi_m ↦ max_eq_left (div_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.2 (not_lt.1 (Finset.mem_filter.1 hi_m).2)) hp_pos.le)), add_zero]
          exact Finset.sum_congr rfl fun i hi_m ↦ max_eq_right
            (div_nonneg (sub_pos.2 (Finset.mem_filter.1 hi_m).2).le hp_pos.le)]
        by_cases hTc : T.card ≤ m
        · exact (Finset.sum_le_sum fun i hi_m ↦ (div_le_one hp_pos).2
            (by linarith [(hw i (hT_sub hi_m)).2])).trans_eq (by simp) |>.trans (Nat.cast_le.2 hTc)
        · have hTc' : (m : ℝ) + 1 ≤ T.card := by exact_mod_cast (by omega : m + 1 ≤ T.card)
          have hwT := (Finset.sum_le_sum_of_subset_of_nonneg hT_sub
            fun i hi_m _ ↦ (hw i hi_m).1).trans_eq hsum_t
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            div_le_iff₀ hp_pos]; nlinarith
      have hhi_sum : (m : ℝ) ≤ ∑ i ∈ t, hi i := by
        let S := t.filter (fun i ↦ p ≤ w i); have hS_sub : S ⊆ t := Finset.filter_subset _ _
        rw [show ∑ i ∈ t, hi i = (S.card : ℝ) + (∑ i ∈ t \ S, w i) / p by
          rw [← Finset.sum_sdiff hS_sub, Finset.sum_congr rfl (fun i hi_m ↦
            min_eq_left ((one_le_div hp_pos).2 (Finset.mem_filter.1 hi_m).2)), Finset.sum_const,
            nsmul_eq_mul, mul_one, Finset.sum_congr rfl (fun i hi_m ↦
              min_eq_right ((div_le_one hp_pos).2 (lt_of_not_ge fun h ↦
                (Finset.mem_sdiff.1 hi_m).2 (Finset.mem_filter.2
                  ⟨(Finset.mem_sdiff.1 hi_m).1, h⟩)).le)), Finset.sum_div, add_comm]]
        by_cases hSc : m ≤ S.card
        · exact (Nat.cast_le.2 hSc).trans (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg
            fun i hi_m ↦ (hw i (Finset.mem_sdiff.1 hi_m).1).1) hp_pos.le))
        · have hSm : (S.card : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : S.card + 1 ≤ m)
          have hwS : ∑ i ∈ S, w i ≤ S.card :=
            (Finset.sum_le_sum fun i hi_m ↦ (hw i (hS_sub hi_m)).2).trans_eq (by simp)
          have hnum : (m : ℝ) - S.card ≤ (∑ i ∈ t \ S, w i) / p := by
            rw [le_div_iff₀ hp_pos]
            calc ((m : ℝ) - S.card) * p ≤ (m : ℝ) + 1 - p - S.card := by nlinarith [hSm, h1p_pos]
              _ ≤ (m : ℝ) + 1 - p - ∑ i ∈ S, w i := sub_le_sub_left hwS _
              _ = ∑ i ∈ t \ S, w i := by rw [Finset.sum_sdiff_eq_sub hS_sub, hsum_t]
          linarith
      set A : ℝ := ∑ i ∈ t, lo i; set B : ℝ := ∑ i ∈ t, hi i
      set θ : ℝ := if A = B then 0 else ((m : ℝ) - A) / (B - A)
      have hAB_pos : A ≠ B → 0 < B - A :=
        fun hAB ↦ sub_pos.2 (lt_of_le_of_ne (hlo_sum.trans hhi_sum) hAB)
      have hθ0 : 0 ≤ θ := by
        dsimp only [θ]; split_ifs with hAB; · exact le_rfl
        · exact div_nonneg (sub_nonneg.2 hlo_sum) (hAB_pos hAB).le
      have hθ1 : θ ≤ 1 := by
        dsimp only [θ]; split_ifs with hAB; · exact zero_le_one
        · exact (div_le_one (hAB_pos hAB)).2 (by linarith)
      let u : ι → ℝ := fun i ↦ (1 - θ) * lo i + θ * hi i
      let v : ι → ℝ := fun i ↦ (w i - p * u i) / (1 - p)
      have hu_b : ∀ i ∈ t, lo i ≤ u i ∧ u i ≤ hi i := fun i hi_m ↦
        ⟨by nlinarith [hlo_le_hi i hi_m], by nlinarith [hlo_le_hi i hi_m]⟩
      have hu_sum : ∑ i ∈ t, u i = (m : ℝ) := by
        simp_rw [u, Finset.sum_add_distrib, ← Finset.mul_sum]; change (1 - θ) * A + θ * B = (m : ℝ)
        dsimp only [θ]; split_ifs with hAB; · linarith
        · field_simp [sub_ne_zero.2 (Ne.symm hAB)]; ring
      refine ⟨u, v, fun i hi_m ↦ ⟨(le_max_left 0 _).trans (hu_b i hi_m).1,
        (hu_b i hi_m).2.trans (min_le_left 1 _)⟩, hu_sum, fun i hi_m ↦ ?_, ?_,
        fun i _ ↦ by dsimp [v]; rw [mul_div_cancel₀ _ h1p_pos.ne']; ring⟩
      · have hpu1 : p * u i ≤ w i := by
          rw [mul_comm]; exact (le_div_iff₀ hp_pos).1 ((hu_b i hi_m).2.trans (min_le_right 1 _))
        have hpu2 : w i - (1 - p) ≤ p * u i := by
          rw [mul_comm]
          exact (div_le_iff₀ hp_pos).1
            ((le_max_right 0 ((w i - (1 - p)) / p)).trans (hu_b i hi_m).1)
        exact ⟨div_nonneg (sub_nonneg.2 hpu1) h1p_pos.le, (div_le_one h1p_pos).2 (by linarith)⟩
      · simp_rw [v, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_t, hu_sum]
        push_cast; field_simp [h1p_pos.ne']; ring

private lemma exists_convex_comb_powersetCard_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    ∀ (k : ℕ), k ≤ s.card → ∀ (w : ι → ℝ), (∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) → (∑ i ∈ s, w i = k) →
      ∃ c : Finset ι → ℝ, (∀ S ∈ s.powersetCard k, 0 ≤ c S) ∧ (∑ S ∈ s.powersetCard k, c S = 1) ∧
        (∀ i ∈ s, w i = ∑ S ∈ s.powersetCard k, if i ∈ S then c S else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k hk w _ _; obtain rfl : k = 0 := by simpa using hk
    exact ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | @insert a t ha ih =>
    intro k hk w hw hsum; rw [Finset.card_insert_of_notMem ha] at hk
    by_cases hk0 : k = 0
    · subst hk0; refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, fun i hi ↦ ?_⟩
      have hwi := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ (hw j hj).1).1
        (by simpa using hsum) i hi
      rw [hwi, Finset.powersetCard_zero, Finset.sum_singleton]; simp
    · by_cases hkm : k = t.card + 1
      · subst hkm; exact ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one,
          by rw [← Finset.card_insert_of_notMem ha, Finset.powersetCard_self, Finset.sum_singleton],
          fun i hi ↦ by
            have hsub0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ sub_nonneg.2 (hw j hj).2).1
              (by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.card_insert_of_notMem ha, hsum]; push_cast; ring)
            rw [← Finset.card_insert_of_notMem ha, Finset.powersetCard_self, Finset.sum_singleton,
              ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
            linarith [hsub0 i hi]⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hm_le : m + 1 ≤ t.card := by omega
        set p : ℝ := w a
        have hsum_t : ∑ i ∈ t, w i = (m : ℝ) + 1 - p := by
          have hadd := Finset.sum_insert ha (f := w); push_cast at hsum; linarith
        obtain ⟨u, v, hu, hsum_u, hv, hsum_v, hw_eq⟩ := exists_hypersimplex_split t m hm_le p
          (hw a (Finset.mem_insert_self a t)).1 (hw a (Finset.mem_insert_self a t)).2 w
          (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)) hsum_t
        obtain ⟨c₁, hc₁_nn, hc₁_sum, hc₁_marg⟩ := ih m (by omega) u hu hsum_u
        obtain ⟨c₂, hc₂_nn, hc₂_sum, hc₂_marg⟩ := ih (m + 1) hm_le v hv hsum_v
        let c : Finset ι → ℝ := fun S ↦ if a ∈ S then p * c₁ (S.erase a) else (1 - p) * c₂ S
        have ha_not : ∀ {U : Finset ι} {k' : ℕ}, U ∈ t.powersetCard k' → a ∉ U :=
          fun hU h ↦ ha ((Finset.mem_powersetCard.1 hU).1 h)
        have hdisj : Disjoint (t.powersetCard (m + 1)) ((t.powersetCard m).image (insert a)) :=
          Finset.disjoint_left.2 fun S hS1 hS2 ↦ by
            obtain ⟨T, _, rfl⟩ := Finset.mem_image.1 hS2
            exact ha_not hS1 (Finset.mem_insert_self a T)
        have hinj : Set.InjOn (insert a) (t.powersetCard m : Set (Finset ι)) :=
          fun T₁ hT₁ T₂ hT₂ heq ↦ by
            rw [← Finset.erase_insert (ha_not hT₁), ← Finset.erase_insert (ha_not hT₂), heq]
        refine ⟨c, fun S hS ↦ ?_, ?_, fun i hi ↦ ?_⟩
        · rw [Finset.powersetCard_succ_insert ha m, Finset.mem_union] at hS
          rcases hS with hS | hS
          · simp only [c, ite_eq_right_iff.mpr fun h ↦ (ha_not hS h).elim]
            exact mul_nonneg (sub_nonneg.2 (hw a (Finset.mem_insert_self a t)).2) (hc₂_nn S hS)
          · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hS
            simp only [c, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_insert_self a T)).elim,
              Finset.erase_insert (ha_not hT)]
            exact mul_nonneg (hw a (Finset.mem_insert_self a t)).1 (hc₁_nn T hT)
        · rw [Finset.powersetCard_succ_insert ha m, Finset.sum_union hdisj, Finset.sum_image hinj,
            show ∑ S ∈ t.powersetCard (m + 1), c S = (1 - p) * ∑ S ∈ t.powersetCard (m + 1), c₂ S
              from by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun S hS ↦ by simp [c, ha_not hS],
            show ∑ T ∈ t.powersetCard m, c (insert a T) = p * ∑ T ∈ t.powersetCard m, c₁ T from by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T hT ↦ by simp [c, ha_not hT],
            hc₂_sum, hc₁_sum]; ring
        · rw [Finset.powersetCard_succ_insert ha m, Finset.sum_union hdisj, Finset.sum_image hinj]
          rcases Finset.mem_insert.1 hi with rfl | hit
          · rw [Finset.sum_eq_zero (fun S hS ↦ by simp [ha_not hS]),
              show (∑ T ∈ t.powersetCard m, if i ∈ insert i T then c (insert i T) else 0) =
                  p * ∑ T ∈ t.powersetCard m, c₁ T from by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T hT ↦ by simp [c, ha_not hT],
              hc₁_sum, zero_add, mul_one]
          · have hia : i ≠ a := fun h ↦ ha (h ▸ hit)
            rw [show (∑ S ∈ t.powersetCard (m + 1), if i ∈ S then c S else 0) =
                  (1 - p) * ∑ S ∈ t.powersetCard (m + 1), if i ∈ S then c₂ S else 0 from by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun S hS ↦ by split_ifs <;> simp [c, ha_not hS],
              show (∑ T ∈ t.powersetCard m, if i ∈ insert a T then c (insert a T) else 0) =
                  p * ∑ T ∈ t.powersetCard m, if i ∈ T then c₁ T else 0 from by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
                simp only [Finset.mem_insert, hia, false_or]; split_ifs <;> simp [c, ha_not hT],
              ← hc₂_marg i hit, ← hc₁_marg i hit, hw_eq i hit, add_comm]

/-- **Hypersimplex convex-combination decomposition**: any weight vector $w : \iota \to [0, 1]$
with $\sum_{i \in \iota} w_i = k \le \lvert\iota\rvert$ is a convex combination of indicator
vectors of $k$-element subsets of $\iota$. -/
theorem exists_convex_comb_powersetCard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : k ≤ Fintype.card ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsum : ∑ i : ι, w i = k) : ∃ c : Finset ι → ℝ,
      (∀ S ∈ Finset.univ.powersetCard k, 0 ≤ c S) ∧ (∑ S ∈ Finset.univ.powersetCard k, c S = 1) ∧
      (∀ i : ι, w i = ∑ S ∈ Finset.univ.powersetCard k, if i ∈ S then c S else 0) :=
  let ⟨c, h1, h2, h3⟩ := exists_convex_comb_powersetCard_finset Finset.univ k
    (by simpa using hk) w (fun i _ ↦ hw i) hsum
  ⟨c, h1, h2, fun i ↦ h3 i (Finset.mem_univ i)⟩

/-- **Sub-hypersimplex coordinatewise domination**: any weight vector $w : \iota \to [0, 1]$
with $\sum_{i \in \iota} w_i \le k \le \lvert\iota\rvert$ is coordinatewise dominated by a convex
combination of indicator vectors of $k$-element subsets of $\iota$. -/
theorem exists_convex_comb_powersetCard_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : k ≤ Fintype.card ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsum : ∑ i : ι, w i ≤ k) : ∃ c : Finset ι → ℝ,
      (∀ S ∈ Finset.univ.powersetCard k, 0 ≤ c S) ∧ (∑ S ∈ Finset.univ.powersetCard k, c S = 1) ∧
      (∀ i : ι, w i ≤ ∑ S ∈ Finset.univ.powersetCard k, if i ∈ S then c S else 0) := by
  set S : ℝ := ∑ i : ι, w i; set n : ℝ := (Fintype.card ι : ℝ)
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  by_cases h_eq : S = n
  · obtain ⟨c, h1, h2, h3⟩ := exists_convex_comb_powersetCard k hk w hw
      (le_antisymm hsum (by linarith))
    exact ⟨c, h1, h2, fun i ↦ (h3 i).le⟩
  · have hlt : S < n := lt_of_le_of_ne (hsum.trans hkn) h_eq
    set θ : ℝ := ((k : ℝ) - S) / (n - S)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hsum) (sub_pos.2 hlt).le
    have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.2 hlt)).2 (by linarith)
    let w' : ι → ℝ := fun i ↦ (1 - θ) * w i + θ
    obtain ⟨c, h1, h2, h3⟩ := exists_convex_comb_powersetCard k hk w'
      (fun i ↦ ⟨by nlinarith [(hw i).1], by nlinarith [(hw i).2]⟩) (by
        simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, θ]
        change (1 - ((k : ℝ) - S) / (n - S)) * S + n * (((k : ℝ) - S) / (n - S)) = (k : ℝ)
        field_simp [sub_ne_zero.2 (Ne.symm hlt.ne)]; ring)
    exact ⟨c, h1, h2, fun i ↦ (by nlinarith [(hw i).2] : w i ≤ w' i).trans_eq (h3 i)⟩

end Hypersimplex

end PaperLib.InformationTheory
