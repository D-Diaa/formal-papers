module

public import PaperLib.Probability.BranchingProcess.KestenTree

import PaperLib.Probability.BorelCantelli.FatouSet
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Asymptotic Generation Ratios and Frequent Divergence on Kesten's Tree

Establishes the almost-sure asymptotic ratio and divergence laws for Kesten's
size-biased Galton–Watson tree measure `ProbabilityTheory.kestenTreeProdMeasure μ` of a critical
offspring law `μ` with positive finite variance `0 < variance (fun k : ℕ ↦ (k : ℝ)) μ`:
- `ProbabilityTheory.kesten_ae_tendsto_oddGenSize_div_oddGenSum`:
  `(kestenGenSize p (2 * n + 1) : ℝ) / (kestenOddGenSum p (n + 1) : ℝ) → 0` almost surely;
- `ProbabilityTheory.kesten_ae_tendsto_genSize_div_ballSize`:
  `(kestenGenSize p n : ℝ) / (kestenBallSize p n : ℝ) → 0` almost surely;
- `ProbabilityTheory.kesten_ae_limsup_oddGenSize_eq_top`:
  `∀ M : ℕ, ∃ᶠ n in atTop, M ≤ kestenGenSize p (2 * n + 1)` almost surely;
together with concrete examples illustrating the positive-variance hypothesis and its sharpness
(`ProbabilityTheory.kestenTree_binary_half_witness` and
`ProbabilityTheory.kestenTree_dirac_one_witness`).

## Main declarations

- `ProbabilityTheory.kesten_ae_tendsto_oddGenSize_div_oddGenSum`,
  `ProbabilityTheory.kesten_ae_tendsto_genSize_div_ballSize`,
  `ProbabilityTheory.kesten_ae_limsup_oddGenSize_eq_top`:
  almost-sure vanishing odd-generation and ball ratios and frequent divergence of odd generations.
- `ProbabilityTheory.kestenTree_binary_half_witness`,
  `ProbabilityTheory.kestenTree_dirac_one_witness`:
  critical binary positive-variance example and deterministic `Measure.dirac 1` zero-variance
  sharpness example.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory Topology

namespace ProbabilityTheory

private abbrev KestenOmega := (ℕ → ℕ × ℕ) × (List ℕ → ℕ)

/-! ### 1. Disjoint block independence, Paley–Zygmund block bounds, and asymptotic ratios -/

section AsymptoticRatios

private lemma integrable_natCast_of_sq {μ : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  h2.mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (show k ≤ k * k by cases k <;> simp [Nat.mul_succ]))

private lemma measurable_blockSigma_of_eqOn {ι β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (d : ι → β) (S : Set ι) {f : (ι → β) → γ} (hf : Measurable f)
    (heq : ∀ x y : ι → β, (∀ i ∈ S, x i = y i) → f x = f y) :
    Measurable[TauCeti.Probability.blockSigma (fun i (x : ι → β) ↦ x i) S] f := by
  classical
  let ext : (S → β) → (ι → β) := fun r i ↦ if h : i ∈ S then r ⟨i, h⟩ else d i
  have hext : Measurable ext := measurable_pi_iff.mpr fun i ↦ by
    dsimp [ext]; split_ifs with hi
    exacts [measurable_pi_apply (⟨i, hi⟩ : S), measurable_const]
  have hres : Measurable[TauCeti.Probability.blockSigma (fun i (x : ι → β) ↦ x i) S]
      (S.domRestrict : (ι → β) → S → β) := by
    rw [TauCeti.Probability.blockSigma_eq_comap_restrict]; exact comap_measurable _
  rw [show f = (f ∘ ext) ∘ S.domRestrict from
    funext fun x ↦ heq x (ext (S.domRestrict x)) fun i hi ↦ by
      dsimp only [ext, Set.domRestrict]; rw [dite_eq_left_iff.mpr fun h ↦ absurd hi h],
    measurable_iff_comap_le, ← MeasurableSpace.comap_comp]
  exact (MeasurableSpace.comap_mono (hf.comp hext).comap_le).trans hres.comap_le

private lemma measure_biInter_eq_prod_of_disjoint_blockSigma {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Z : ∀ i, Ω → β i} (hZ : iIndepFun Z μ) (hZm : ∀ i, Measurable (Z i))
    {J : Finset κ} {B : κ → Set ι} (hB : (J : Set κ).Pairwise (Function.onFun Disjoint B))
    {A : κ → Set Ω} (hA : ∀ j ∈ J, MeasurableSet[TauCeti.Probability.blockSigma Z (B j)] (A j)) :
    μ (⋂ j ∈ J, A j) = ∏ j ∈ J, μ (A j) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint (B a) (⋃ j ∈ s, B j) := Set.disjoint_iUnion₂_right.mpr fun j hj ↦
      hB (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    have hAs : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ j ∈ s, B j)] (⋂ j ∈ s, A j) :=
      Finset.measurableSet_biInter s fun j hj ↦ TauCeti.Probability.blockSigma_mono
        (Set.subset_biUnion_of_mem hj) _ (hA j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (Indep_iff _ _ μ).1 (TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZm hdisj)
        _ _ (hA a (Finset.mem_insert_self a s)) hAs,
      ih (hB.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)]

private lemma lintegral_prod_eq_prod_lintegral_of_disjoint_blockSigma {Ω ι κ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {Z : ∀ i, Ω → β i} (hZ : iIndepFun Z μ)
    (hZm : ∀ i, Measurable (Z i)) {J : Finset κ} {B : κ → Set ι}
    (hB : (J : Set κ).Pairwise (Function.onFun Disjoint B)) {f : κ → Ω → ℝ≥0∞}
    (hf : ∀ j ∈ J, Measurable[TauCeti.Probability.blockSigma Z (B j)] (f j)) :
    ∫⁻ ω, ∏ j ∈ J, f j ω ∂μ = ∏ j ∈ J, ∫⁻ ω, f j ω ∂μ := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint (B a) (⋃ j ∈ s, B j) := Set.disjoint_iUnion₂_right.mpr fun j hj ↦
      hB (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Measurable[TauCeti.Probability.blockSigma Z (⋃ j ∈ s, B j)]
        (fun ω ↦ ∏ j ∈ s, f j ω) :=
      Finset.measurable_prod s fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).mono
        (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hj)) le_rfl
    simp_rw [Finset.prod_insert ha]
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hfa.mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hZm _) le_rfl)
      (hfs.mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hZm _) le_rfl)
      (indep_of_indep_of_le (TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZm hdisj)
        hfa.comap_le hfs.comap_le)
    simp only [Pi.mul_apply] at hmul
    rw [hmul, ih (hB.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma gwTreeMeasure_ulamHarrisGenSize_moments (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (r : ℕ) :
    MemLp (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω r : ℝ)) 2 (gwTreeMeasure μ) ∧
      ∫ ω : List ℕ → ℕ, (ulamHarrisGenSize ω r : ℝ) ∂gwTreeMeasure μ = 1 ∧
      Var[fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω r : ℝ); gwTreeMeasure μ] =
        (r : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_cast : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  have hvar_desc : ∀ k : ℕ, ∫ j : ℕ, ((j : ℝ) - 1) ^ 2 ∂gwDescendantMeasure μ k =
      (k : ℝ) * variance (fun j : ℕ ↦ (j : ℝ)) μ := fun k ↦ by
    induction k with
    | zero => simp [gwDescendantMeasure_zero]
    | succ k ih =>
      have hv1 : variance (fun j : ℕ ↦ (j : ℝ)) μ = ∫ j : ℕ, ((j : ℝ) - 1) ^ 2 ∂μ := by
        rw [variance_eq_integral hm_cast.aemeasurable, ← offspringMean_def, hm]
      have hrec := variance_gwDescendantMeasure_succ μ h2 k
      simp only [hm, one_pow, one_mul] at hrec; rw [hrec, ← hv1, ih, Nat.cast_succ]; ring
  have hmp : MeasurePreserving (fun ω : List ℕ → ℕ ↦ ulamHarrisGenSize ω r)
      (gwTreeMeasure μ) (gwDescendantMeasure μ r) :=
    ⟨measurable_ulamHarrisGenSize r, gwTreeMeasure_map_ulamHarrisGenSize μ r⟩
  refine ⟨((memLp_two_iff_integrable_sq hm_cast.aestronglyMeasurable).mpr
      (integrable_sq_gwDescendantMeasure μ h2 r)).comp_measurePreserving hmp,
    (integral_map hmp.measurable.aemeasurable hm_cast.aestronglyMeasurable).symm.trans (by
      rw [hmp.map_eq, ← offspringMean_def, offspringMean_gwDescendantMeasure, hm, one_pow]), ?_⟩
  rw [hmp.variance_fun_comp (f := fun k : ℕ ↦ (k : ℝ)) hm_cast.aemeasurable,
    variance_eq_integral hm_cast.aemeasurable, ← offspringMean_def,
    offspringMean_gwDescendantMeasure, hm, one_pow, hvar_desc r]

private lemma subtreeWordSet_disjoint {s : ℕ → ℕ × ℕ} {k₁ k₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ ≠ (s k₁).2) (hi₂ : i₂ ≠ (s k₂).2) (hne : (k₁, i₁) ≠ (k₂, i₂)) :
    Disjoint {u : List ℕ | kestenSpineWord s k₁ ++ [i₁] <+: u}
      {u : List ℕ | kestenSpineWord s k₂ ++ [i₂] <+: u} := by
  rw [Set.disjoint_left]; rintro u ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
  have heq := kestenSpineWord_snoc_inj_left hi₁ hi₂ hw₂.symm; exact hne (Prod.ext heq.1 heq.2.1)

private lemma ae_tendsto_spineNormalSum_div (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∀ᵐ s : ℕ → ℕ × ℕ ∂Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ))
        atTop (𝓝 (variance (fun k : ℕ ↦ (k : ℝ)) μ)) := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  have hstep_int := integrable_natCast_kestenSpineStepMeasure μ hm h2
  let f : ℕ × ℕ → ℝ := fun step ↦ ((step.1 - 1 : ℕ) : ℝ)
  have hf_ae : f =ᵐ[kestenSpineStepMeasure μ] fun step ↦ (step.1 : ℝ) - 1 := by
    filter_upwards [ae_snd_lt_fst_kestenSpineStepMeasure μ] with step hstep
    simp [f, Nat.cast_sub (Nat.one_le_of_lt hstep)]
  have hf_val : ∫ step, f step ∂kestenSpineStepMeasure μ = variance (fun k : ℕ ↦ (k : ℝ)) μ := by
    rw [integral_congr_ae hf_ae, integral_sub hstep_int (integrable_const 1),
      integral_const, probReal_univ, one_smul, integral_natCast_kestenSpineStepMeasure μ hm h2]
    ring
  simpa only [smul_eq_mul, hf_val] using TauCeti.Probability.strong_law_ae_infinitePi
    (kestenSpineStepMeasure μ) ((hstep_int.sub (integrable_const (1 : ℝ))).congr hf_ae.symm)

private lemma spineBranchSum_moments (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {s : ℕ → ℕ × ℕ} (hs : ∀ k : ℕ, (s k).2 < (s k).1) (B : Finset ℕ)
    (f : ℕ → (List ℕ → ℕ) → ℝ) (hfm : ∀ k, Measurable (f k))
    (hf2 : ∀ k ∈ B, MemLp (f k) 2 (gwTreeMeasure μ)) :
    MemLp (fun ω : List ℕ → ℕ ↦ ∑ k ∈ B, ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
        f k (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω)) 2 (gwTreeMeasure μ) ∧
      ∫ ω : List ℕ → ℕ, (∑ k ∈ B, ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
        f k (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω)) ∂gwTreeMeasure μ =
          ∑ k ∈ B, (((s k).1 - 1 : ℕ) : ℝ) * ∫ ω, f k ω ∂gwTreeMeasure μ ∧
      Var[fun ω : List ℕ → ℕ ↦ ∑ k ∈ B, ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
          f k (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω); gwTreeMeasure μ] =
        ∑ k ∈ B, (((s k).1 - 1 : ℕ) : ℝ) * Var[f k; gwTreeMeasure μ] := by
  let P₂ := gwTreeMeasure μ
  let I := B.sigma fun k ↦ (Finset.range (s k).1).erase (s k).2
  let Z : ((k : ℕ) × ℕ) → (List ℕ → ℕ) → ℝ := fun x ω ↦
    f x.1 (ulamHarrisShift (kestenSpineWord s x.1 ++ [x.2]) ω)
  have hU_eq : ∀ ω, (∑ k ∈ B, ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
      f k (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω)) = ∑ x ∈ I, Z x ω :=
    fun ω ↦ Finset.sum_sigma' B (fun k ↦ (Finset.range (s k).1).erase (s k).2)
      (fun k i ↦ f k (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω))
  have hZ_mem : ∀ x ∈ I, MemLp (Z x) 2 P₂ := fun x hx ↦
    (hf2 x.1 (Finset.mem_sigma.mp hx).1).comp_measurePreserving
      (measurePreserving_ulamHarrisShift_gwTreeMeasure μ _)
  have hZ_mean : ∀ x ∈ I, ∫ ω, Z x ω ∂P₂ = ∫ ω, f x.1 ω ∂P₂ := fun x _ ↦ by
    have hmp := measurePreserving_ulamHarrisShift_gwTreeMeasure μ (kestenSpineWord s x.1 ++ [x.2])
    exact (integral_map hmp.measurable.aemeasurable
      (hfm x.1).aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])
  have hZ_var : ∀ x ∈ I, Var[Z x; P₂] = Var[f x.1; P₂] := fun x _ ↦
    (measurePreserving_ulamHarrisShift_gwTreeMeasure μ _).variance_fun_comp (hfm x.1).aemeasurable
  have hZ_indep : (I : Set ((k : ℕ) × ℕ)).Pairwise fun x y ↦ IndepFun (Z x) (Z y) P₂ := by
    intro x hx y hy hxy
    have hdisj := subtreeWordSet_disjoint (Finset.mem_erase.mp (Finset.mem_sigma.mp hx).2).1
      (Finset.mem_erase.mp (Finset.mem_sigma.mp hy).2).1
      fun heq ↦ hxy (Sigma.ext (congrArg Prod.fst heq) (heq_of_eq (congrArg Prod.snd heq)))
    have hbm : ∀ k i, Measurable[TauCeti.Probability.blockSigma
        (fun u (ω : List ℕ → ℕ) ↦ ω u) {u : List ℕ | kestenSpineWord s k ++ [i] <+: u}]
        (fun ω ↦ f k (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω)) := fun k i ↦
      measurable_blockSigma_of_eqOn (fun _ ↦ 0) {u : List ℕ | kestenSpineWord s k ++ [i] <+: u}
        ((hfm k).comp (measurable_ulamHarrisShift _)) fun ω₁ ω₂ h ↦ by
          congr 1; ext w
          rw [ulamHarrisShift_apply, ulamHarrisShift_apply]
          exact h _ ⟨w, by simp [List.append_assoc]⟩
    exact indep_of_indep_of_le (TauCeti.Probability.indep_blockSigma_of_disjoint
      (iIndepFun_eval_gwTreeMeasure μ) (fun u ↦ measurable_pi_apply u) hdisj)
      (hbm x.1 x.2).comap_le (hbm y.1 y.2).comap_le
  have hsum_mem : MemLp (fun ω ↦ ∑ x ∈ I, Z x ω) 2 P₂ := memLp_finsetSum I hZ_mem
  have hsum_mean : ∫ ω, ∑ x ∈ I, Z x ω ∂P₂ =
      ∑ k ∈ B, (((s k).1 - 1 : ℕ) : ℝ) * ∫ ω, f k ω ∂P₂ := by
    rw [integral_finsetSum I fun x hx ↦ (hZ_mem x hx).integrable one_le_two,
      Finset.sum_congr rfl hZ_mean, show I = B.sigma _ from rfl,
      Finset.sum_sigma B (fun k ↦ (Finset.range (s k).1).erase (s k).2)
        (fun x ↦ ∫ ω, f x.1 ω ∂P₂)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (hs k)),
      Finset.card_range, nsmul_eq_mul]
  have hsum_var : Var[fun ω ↦ ∑ x ∈ I, Z x ω; P₂] =
      ∑ k ∈ B, (((s k).1 - 1 : ℕ) : ℝ) * Var[f k; P₂] := by
    rw [show (fun ω ↦ ∑ x ∈ I, Z x ω) = ∑ x ∈ I, Z x from by ext ω; simp [Finset.sum_apply],
      IndepFun.variance_sum hZ_mem hZ_indep, Finset.sum_congr rfl hZ_var,
      show I = B.sigma _ from rfl,
      Finset.sum_sigma B (fun k ↦ (Finset.range (s k).1).erase (s k).2)
        (fun x ↦ Var[f x.1; P₂])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (hs k)),
      Finset.card_range, nsmul_eq_mul]
  simp only [hU_eq]; exact ⟨hsum_mem, hsum_mean, hsum_var⟩

private lemma kestenGenSize_slice_chebyshev (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {s : ℕ → ℕ × ℕ} (hs_lt : ∀ k : ℕ, (s k).2 < (s k).1) {n : ℕ} (hn_pos : 0 < n)
    (hs_sum : ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) ≤
      (n : ℝ) * (variance (fun k : ℕ ↦ (k : ℝ)) μ + 1)) :
    (gwTreeMeasure μ) {ω : List ℕ → ℕ | (n : ℝ) ^ (7 / 4 : ℝ) ≤
        |(kestenGenSize (s, ω) n : ℝ) - (1 + ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ))|} ≤
      ENNReal.ofReal ((variance (fun k : ℕ ↦ (k : ℝ)) μ *
        (variance (fun k : ℕ ↦ (k : ℝ)) μ + 1)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
  let P₂ := gwTreeMeasure μ
  let σ2 := variance (fun k : ℕ ↦ (k : ℝ)) μ
  have hmom := spineBranchSum_moments μ hs_lt (Finset.range n)
    (fun k ω ↦ (ulamHarrisGenSize ω (n - k - 1) : ℝ))
    (fun k ↦ (measurable_of_countable Nat.cast).comp (measurable_ulamHarrisGenSize _))
    (fun k _ ↦ (gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (n - k - 1)).1)
  have hZ_eq : ∀ ω : List ℕ → ℕ, (kestenGenSize (s, ω) n : ℝ) =
      1 + ∑ k ∈ Finset.range n, ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
        (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω) (n - k - 1) : ℝ) :=
    fun ω ↦ by simp only [kestenGenSize_eq_one_add_sum (p := (s, ω)) hs_lt n,
      Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hsum_mem : MemLp (fun ω ↦ (kestenGenSize (s, ω) n : ℝ)) 2 P₂ := by
    simp_rw [hZ_eq]; exact (memLp_const 1).add hmom.1
  have hsum_mean : ∫ ω, (kestenGenSize (s, ω) n : ℝ) ∂P₂ =
      1 + ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) := by
    simp_rw [hZ_eq]
    rw [integral_add (integrable_const 1) (hmom.1.integrable one_le_two), integral_const,
      probReal_univ, one_smul, hmom.2.1]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (n - k - 1)).2.1, mul_one]
  have hvar_le : Var[fun ω ↦ (kestenGenSize (s, ω) n : ℝ); P₂] ≤ (n : ℝ) ^ 2 * (σ2 * (σ2 + 1)) := by
    have hceq : (fun ω ↦ (kestenGenSize (s, ω) n : ℝ)) =
        fun ω ↦ (∑ k ∈ Finset.range n, ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
          (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω)
            (n - k - 1) : ℝ)) + 1 := by ext ω; simp [hZ_eq ω, add_comm]
    rw [hceq, variance_add_const hmom.1.aestronglyMeasurable 1, hmom.2.2]
    calc ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) *
            Var[fun ω ↦ (ulamHarrisGenSize ω (n - k - 1) : ℝ); P₂]
        = ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) * (((n - k - 1 : ℕ) : ℝ) * σ2) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [(gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (n - k - 1)).2.2]
      _ ≤ ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) * ((n : ℝ) * σ2) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (variance_nonneg _ _))
            (Nat.cast_nonneg _)
      _ = (n : ℝ) * σ2 * ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (n : ℝ) * σ2 * ((n : ℝ) * (σ2 + 1)) :=
          mul_le_mul_of_nonneg_left hs_sum (mul_nonneg (Nat.cast_nonneg n) (variance_nonneg _ _))
      _ = (n : ℝ) ^ 2 * (σ2 * (σ2 + 1)) := by ring
  have hcheb := meas_ge_le_variance_div_sq hsum_mem
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) (7 / 4 : ℝ))
  rw [hsum_mean] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : ((n : ℝ) ^ (7 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [hpow, div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) _)]
  refine hvar_le.trans_eq ?_
  rw [mul_assoc, ← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_add (Nat.cast_pos.mpr hn_pos),
    show -(3 / 2 : ℝ) + (7 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]; ring

private lemma ae_eventually_kestenGenSize_le_rpow_slice (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {s : ℕ → ℕ × ℕ} (hs_lt : ∀ k : ℕ, (s k).2 < (s k).1)
    (hs_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ))
      atTop (𝓝 (variance (fun k : ℕ ↦ (k : ℝ)) μ))) :
    ∀ᵐ ω : List ℕ → ℕ ∂gwTreeMeasure μ, ∀ᶠ n in atTop,
      (kestenGenSize (s, ω) n : ℝ) ≤
        (variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (n : ℝ) ^ (7 / 4 : ℝ) := by
  have hlt_v : variance (fun k : ℕ ↦ (k : ℝ)) μ < variance (fun k : ℕ ↦ (k : ℝ)) μ + 1 :=
    lt_add_one _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hs_lim.eventually (ge_mem_nhds hlt_v))
  have hsum_le : ∀ n ≥ max N₁ 1, ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) ≤
      (n : ℝ) * (variance (fun k : ℕ ↦ (k : ℝ)) μ + 1) := by
    intro n hn
    have hmul := mul_le_mul_of_nonneg_left (hN₁ n (le_trans (le_max_left _ _) hn))
      (Nat.cast_nonneg n)
    rwa [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul] at hmul
  let E : ℕ → Set (List ℕ → ℕ) := fun n ↦ if n < max N₁ 1 then ∅ else
    {ω : List ℕ → ℕ | (n : ℝ) ^ (7 / 4 : ℝ) ≤
      |(kestenGenSize (s, ω) n : ℝ) - (1 + ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ))|}
  have hbound : ∀ n : ℕ, (gwTreeMeasure μ) (E n) ≤
      ENNReal.ofReal ((variance (fun k : ℕ ↦ (k : ℝ)) μ *
        (variance (fun k : ℕ ↦ (k : ℝ)) μ + 1)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := fun n ↦ by
    by_cases hn_lt : n < max N₁ 1
    · dsimp only [E]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hn_lt h]; simp
    · have hn_ge : max N₁ 1 ≤ n := not_lt.mp hn_lt
      dsimp only [E]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_lt]
      exact kestenGenSize_slice_chebyshev μ hm h2 hs_lt
        (lt_of_lt_of_le (le_max_right N₁ 1) hn_ge) (hsum_le n hn_ge)
  have hsum_r : Summable (fun n : ℕ ↦
      (variance (fun k : ℕ ↦ (k : ℝ)) μ * (variance (fun k : ℕ ↦ (k : ℝ)) μ + 1)) *
        ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  have h0 : ∀ᵐ ω ∂gwTreeMeasure μ, ∀ᶠ n in atTop, ω ∉ E n := by
    rw [ae_iff]
    have hnot : {ω : List ℕ → ℕ | ¬∀ᶠ n in atTop, ω ∉ E n} = limsup E atTop := by
      ext ω; simp [mem_limsup_iff_frequently_mem, Filter.Frequently]
    rw [hnot]
    exact measure_limsup_atTop_eq_zero
      (ne_top_of_le_ne_top hsum_r.tsum_ofReal_ne_top (tsum_le_tsum hbound))
  filter_upwards [h0] with ω hω
  filter_upwards [hω, eventually_ge_atTop (max N₁ 1)] with n hn_not hn_ge
  have hn_pos : 0 < n := lt_of_lt_of_le (le_max_right N₁ 1) hn_ge
  dsimp only [E] at hn_not
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn_ge)), mem_ofPred, not_le] at hn_not
  have hdiff : (kestenGenSize (s, ω) n : ℝ) ≤
      (n : ℝ) ^ (7 / 4 : ℝ) + 1 + ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) :=
    (sub_lt_iff_lt_add.mp (abs_lt.mp hn_not).2).le.trans_eq (by ring)
  have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (7 / 4 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn_pos) (by norm_num)
  have hnle : (n : ℝ) ≤ (n : ℝ) ^ (7 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast (α := ℝ) |>.mpr hn_pos)
      (show (1 : ℝ) ≤ 7 / 4 by norm_num)
  have hsum_n := hsum_le n hn_ge
  have hvar_nn : 0 ≤ variance (fun k : ℕ ↦ (k : ℝ)) μ := variance_nonneg _ _
  have hstep1 : (n : ℝ) ^ (7 / 4 : ℝ) + 1 + ∑ k ∈ Finset.range n, (((s k).1 - 1 : ℕ) : ℝ) ≤
      (n : ℝ) ^ (7 / 4 : ℝ) + (n : ℝ) ^ (7 / 4 : ℝ) +
        (n : ℝ) * (variance (fun k : ℕ ↦ (k : ℝ)) μ + 1) :=
    add_le_add (add_le_add le_rfl h1le) hsum_n
  have hstep2 : (n : ℝ) ^ (7 / 4 : ℝ) + (n : ℝ) ^ (7 / 4 : ℝ) +
      (n : ℝ) * (variance (fun k : ℕ ↦ (k : ℝ)) μ + 1) ≤
      (n : ℝ) ^ (7 / 4 : ℝ) + (n : ℝ) ^ (7 / 4 : ℝ) +
        (n : ℝ) ^ (7 / 4 : ℝ) * (variance (fun k : ℕ ↦ (k : ℝ)) μ + 1) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hnle (by linarith))
  exact hdiff.trans ((hstep1.trans hstep2).trans_eq (by ring))

private lemma ae_eventually_kestenGenSize_le_rpow (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∀ᵐ p : KestenOmega ∂kestenTreeProdMeasure μ, ∀ᶠ n in atTop,
      (kestenGenSize p n : ℝ) ≤
        (variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (n : ℝ) ^ (7 / 4 : ℝ) := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  have hlt : ∀ᵐ s : ℕ → ℕ × ℕ ∂Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ),
      ∀ k : ℕ, (s k).2 < (s k).1 := by
    rw [ae_all_iff]; intro k
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ) k
      ).quasiMeasurePreserving.ae (ae_snd_lt_fst_kestenSpineStepMeasure μ)
  have hmeas_evt : MeasurableSet {p : KestenOmega | ∀ᶠ n in atTop,
      (kestenGenSize p n : ℝ) ≤
        (variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (n : ℝ) ^ (7 / 4 : ℝ)} := by
    rw [show {p : KestenOmega | ∀ᶠ n in atTop, (kestenGenSize p n : ℝ) ≤
        (variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (n : ℝ) ^ (7 / 4 : ℝ)} =
        ⋃ N : ℕ, ⋂ n ≥ N, {p : KestenOmega | (kestenGenSize p n : ℝ) ≤
          (variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (n : ℝ) ^ (7 / 4 : ℝ)}
        by ext; simp [eventually_atTop]]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((measurable_of_countable Nat.cast).comp (measurable_kestenGenSize n))
        measurable_const
  rw [kestenTreeProdMeasure_def]
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : KestenOmega ↦ ∀ᶠ n in atTop,
      (kestenGenSize p n : ℝ) ≤
        (variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (n : ℝ) ^ (7 / 4 : ℝ)) hmeas_evt).mpr ?_
  filter_upwards [hlt, ae_tendsto_spineNormalSum_div μ hm h2] with s hs_lt hs_lim
  exact ae_eventually_kestenGenSize_le_rpow_slice μ hm h2 hs_lt hs_lim

private lemma exists_wlln_spineNormal_block (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (hv : 0 < variance (fun k : ℕ ↦ (k : ℝ)) μ) :
    ∃ N₀ ≥ 1, ∀ a N : ℕ, N₀ ≤ N →
      (1 / 2 : ℝ) ≤ (Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)).real
        {s : ℕ → ℕ × ℕ | (N : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ / 2 ≤
          ∑ k ∈ Finset.Ico a (a + N), (((s k).1 - 1 : ℕ) : ℝ)} := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  let P₁ := Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)
  let σ2 := variance (fun k : ℕ ↦ (k : ℝ)) μ
  let A : ℕ → Set (ℕ → ℕ × ℕ) := fun N ↦
    {s : ℕ → ℕ × ℕ | (N : ℝ) * σ2 / 2 ≤ ∑ k ∈ Finset.range N, (((s k).1 - 1 : ℕ) : ℝ)}
  have hae : liminf A atTop =ᵐ[P₁] (Set.univ : Set (ℕ → ℕ × ℕ)) := by
    filter_upwards [ae_tendsto_spineNormalSum_div μ hm h2] with s hs
    simp only [Set.mem_univ, iff_true, mem_liminf_iff_eventually_mem]
    filter_upwards [hs.eventually (le_mem_nhds (by linarith : σ2 / 2 < σ2)),
      eventually_ge_atTop 1] with N hN hN1
    have hmul := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg N)
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul] at hmul
    change (N : ℝ) * σ2 / 2 ≤ _; linarith
  have h1 : (1 : ℝ) ≤ liminf (fun N ↦ P₁.real (A N)) atTop := by
    rw [show (1 : ℝ) = P₁.real (liminf A atTop) by
      rw [measureReal_def, measure_congr hae, measure_univ, ENNReal.toReal_one]]
    exact measureReal_liminf_le_liminf_measureReal A
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf
      (show (1 / 2 : ℝ) < liminf (fun N ↦ P₁.real (A N)) atTop by linarith)
      (isBoundedUnder_ge_measureReal (μ := P₁) A))
  refine ⟨max N₀ 1, le_max_right _ _, fun a N hN ↦ ?_⟩
  let sh : (ℕ → ℕ × ℕ) → (ℕ → ℕ × ℕ) := fun s i ↦ s (a + i)
  have hmp : MeasurePreserving sh P₁ P₁ :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (a + i),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j h ↦ by omega)⟩
  have hAN_m : MeasurableSet (A N) := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun k _ ↦ (measurable_of_countable
      (fun step : ℕ × ℕ ↦ ((step.1 - 1 : ℕ) : ℝ))).comp (measurable_pi_apply k))
  have hpre : sh ⁻¹' A N =
      {s : ℕ → ℕ × ℕ | (N : ℝ) * σ2 / 2 ≤ ∑ k ∈ Finset.Ico a (a + N), (((s k).1 - 1 : ℕ) : ℝ)} := by
    ext s; simp only [Set.mem_preimage, mem_ofPred, A, sh]
    have hsum : ∑ i ∈ Finset.range N, (((s (a + i)).1 - 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Ico a (a + N), (((s k).1 - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_image (f := fun k ↦ (((s k).1 - 1 : ℕ) : ℝ)) (g := fun i ↦ a + i)
        fun _ _ _ _ h ↦ by dsimp at h; omega]
      congr 1; ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun ⟨i, _, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨k - a, by omega, by omega⟩⟩
    rw [hsum]
  rw [← hpre, ← map_measureReal_apply hmp.measurable hAN_m, hmp.map_eq]
  exact (hN₀ N (le_trans (le_max_left _ _) hN)).le

private lemma kesten_single_block_pz (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {s : ℕ → ℕ × ℕ} (hs_lt : ∀ k : ℕ, (s k).2 < (s k).1) (B : Finset ℕ)
    (f : ℕ → (List ℕ → ℕ) → ℝ) (hfm : ∀ k, Measurable (f k))
    (hf_nn : ∀ k ω, 0 ≤ f k ω) (hf2 : ∀ k ∈ B, MemLp (f k) 2 (gwTreeMeasure μ))
    {a A K₀ : ℝ} (ha : 0 < a) (hA : 0 < A) (hK₀ : 0 < K₀)
    (hmean : ∀ k ∈ B, ∫ ω, f k ω ∂gwTreeMeasure μ = a)
    (hsq : ∀ k ∈ B, ∫ ω, (f k ω) ^ 2 ∂gwTreeMeasure μ ≤ A)
    (hKj : K₀ ≤ ∑ k ∈ B, (((s k).1 - 1 : ℕ) : ℝ)) :
    (gwTreeMeasure μ) {ω : List ℕ → ℕ | ∑ k ∈ B, ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
        f k (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω) ≤ (1 / 2 : ℝ) * K₀ * a} ≤
      ENNReal.ofReal (1 - ((1 / 4 : ℝ) / (1 + A / (K₀ * a ^ 2)))) := by
  let P₂ := gwTreeMeasure μ
  let U : (List ℕ → ℕ) → ℝ := fun ω ↦ ∑ k ∈ B,
    ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
      f k (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω)
  have hU_m : Measurable U := Finset.measurable_sum B fun k _ ↦ Finset.measurable_sum _ fun i _ ↦
    (hfm k).comp (measurable_ulamHarrisShift _)
  have hmom := spineBranchSum_moments μ hs_lt B f hfm hf2
  let K_B := ∑ k ∈ B, (((s k).1 - 1 : ℕ) : ℝ)
  have hU_mean : ∫ ω, U ω ∂P₂ = K_B * a := by
    rw [hmom.2.1, Finset.sum_congr rfl fun k hk ↦ by rw [hmean k hk], ← Finset.sum_mul]
  have hU_var : Var[U; P₂] ≤ K_B * A := by
    rw [hmom.2.2, show K_B * A = ∑ k ∈ B, (((s k).1 - 1 : ℕ) : ℝ) * A from Finset.sum_mul ..]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      ((variance_le_expectation_sq (hf2 k hk).aestronglyMeasurable).trans (hsq k hk))
      (Nat.cast_nonneg _)
  have hsub := variance_eq_sub hmom.1; rw [hU_mean] at hsub
  have hsq_eq : ∫ ω, U ω ^ 2 ∂P₂ = Var[U; P₂] + (K_B * a) ^ 2 := by
    dsimp only [Pi.pow_apply] at hsub; linarith
  have hK_pos : 0 < K_B := lt_of_lt_of_le hK₀ hKj
  have hU_sq : ∫ ω, U ω ^ 2 ∂P₂ ≤ (K_B * a) ^ 2 * (1 + A / (K₀ * a ^ 2)) := by
    rw [hsq_eq]
    calc Var[U; P₂] + (K_B * a) ^ 2 ≤ K_B * A + (K_B * a) ^ 2 := by gcongr
      _ = (K_B * a) ^ 2 * (1 + A / (K_B * a ^ 2)) := by field_simp [hK_pos.ne', ha.ne']; ring
      _ ≤ (K_B * a) ^ 2 * (1 + A / (K₀ * a ^ 2)) := by gcongr
  have hsq_pos : 0 < ∫ ω, U ω ^ 2 ∂P₂ := by
    have : (K_B * a) ^ 2 ≤ ∫ ω, U ω ^ 2 ∂P₂ := by rw [hsq_eq]; linarith [variance_nonneg U P₂]
    exact lt_of_lt_of_le (sq_pos_of_pos (mul_pos hK_pos ha)) this
  have hpz := paley_zygmund_gt_of_integral_sq_pos hU_m
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      hf_nn k _) (hmom.1.integrable one_le_two)
    ((memLp_two_iff_integrable_sq hmom.1.aestronglyMeasurable).mp hmom.1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hsq_pos
  rw [hU_mean] at hpz
  have hc₀_le : (1 / 4 : ℝ) / (1 + A / (K₀ * a ^ 2)) ≤
      P₂.real {ω : List ℕ → ℕ | (1 / 2 : ℝ) * K₀ * a < U ω} := by
    have hfrac : (1 / 4 : ℝ) / (1 + A / (K₀ * a ^ 2)) ≤
        (1 - (1 / 2 : ℝ)) ^ 2 * ((K_B * a) ^ 2 / ∫ ω, U ω ^ 2 ∂P₂) := by
      rw [show (1 - (1 / 2 : ℝ)) ^ 2 = (1 / 4 : ℝ) by norm_num, mul_div_assoc',
        div_le_div_iff₀ (by positivity) hsq_pos]
      have h14 : (1 / 4 : ℝ) * ∫ ω, U ω ^ 2 ∂P₂ ≤
          (1 / 4 : ℝ) * ((K_B * a) ^ 2 * (1 + A / (K₀ * a ^ 2))) :=
        mul_le_mul_of_nonneg_left hU_sq (by norm_num)
      linarith
    exact hfrac.trans (hpz.trans (measureReal_mono (fun ω hω ↦ by
      simpa only [mem_ofPred, mul_assoc] using lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKj ha.le) (by norm_num)) hω)
      (measure_ne_top P₂ _)))
  rw [← ofReal_measureReal,
    show {ω : List ℕ → ℕ | U ω ≤ (1 / 2 : ℝ) * K₀ * a} =
      {ω : List ℕ → ℕ | (1 / 2 : ℝ) * K₀ * a < U ω}ᶜ by ext; simp [not_lt],
    probReal_compl_eq_one_sub (measurableSet_lt measurable_const hU_m)]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hc₀_le 1)

private lemma kesten_disjoint_block_lower_bound (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {J : Finset ℕ} {B : ℕ → Finset ℕ} (hB_disj : (J : Set ℕ).Pairwise (Function.onFun Disjoint B))
    (f : ℕ → ℕ → (List ℕ → ℕ) → ℝ) (hf_meas : ∀ j k, Measurable (f j k))
    (hf_nn : ∀ j k ω, 0 ≤ f j k ω)
    (hf2 : ∀ j ∈ J, ∀ k ∈ B j, MemLp (f j k) 2 (gwTreeMeasure μ))
    {a A K₀ : ℝ} (ha : 0 < a) (hA : 0 < A) (hK₀ : 0 < K₀)
    (hmean : ∀ j ∈ J, ∀ k ∈ B j, ∫ ω, f j k ω ∂gwTreeMeasure μ = a)
    (hsq : ∀ j ∈ J, ∀ k ∈ B j, ∫ ω, (f j k ω) ^ 2 ∂gwTreeMeasure μ ≤ A)
    (hP1_good : ∀ j ∈ J, (1 / 2 : ℝ) ≤
      (Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)).real
        {s : ℕ → ℕ × ℕ | K₀ ≤ ∑ k ∈ B j, (((s k).1 - 1 : ℕ) : ℝ)}) :
    (kestenTreeProdMeasure μ) {p : KestenOmega | ∀ j ∈ J,
      ∑ k ∈ B j, ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
        f j k (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) ≤ (1 / 2 : ℝ) * K₀ * a} ≤
      ENNReal.ofReal ((1 - ((1 / 4 : ℝ) / (1 + A / (K₀ * a ^ 2))) / 2) ^ J.card) := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  let P₁ := Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)
  let c₀ : ℝ := (1 / 4 : ℝ) / (1 + A / (K₀ * a ^ 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : c₀ ≤ 1 / 4 := div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))
  let U : ℕ → KestenOmega → ℝ := fun j p ↦
    ∑ k ∈ B j, ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
      f j k (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)
  have hU_meas : ∀ j, Measurable (U j) := fun j ↦ measurable_spineBranchSum (B j) (f j) (hf_meas j)
  let S : Set KestenOmega := {p : KestenOmega | ∀ j ∈ J, U j p ≤ (1 / 2 : ℝ) * K₀ * a}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ j ∈ J, {p : KestenOmega | U j p ≤ (1 / 2 : ℝ) * K₀ * a} by ext; simp [S]]
    exact Finset.measurableSet_biInter J fun j _ ↦ measurableSet_le (hU_meas j) measurable_const
  rw [kestenTreeProdMeasure_def, Measure.prod_apply hS_meas]
  let G : ℕ → Set (ℕ → ℕ × ℕ) := fun j ↦ {s : ℕ → ℕ × ℕ | K₀ ≤ ∑ k ∈ B j, (((s k).1 - 1 : ℕ) : ℝ)}
  have hlt_ae : ∀ᵐ s : ℕ → ℕ × ℕ ∂P₁, ∀ k : ℕ, (s k).2 < (s k).1 := by
    rw [ae_all_iff]; intro k
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ) k
      ).quasiMeasurePreserving.ae (ae_snd_lt_fst_kestenSpineStepMeasure μ)
  have h_inner : ∀ᵐ s : ℕ → ℕ × ℕ ∂P₁, (gwTreeMeasure μ) (Prod.mk s ⁻¹' S) ≤
      ∏ j ∈ J, (if s ∈ G j then ENNReal.ofReal (1 - c₀) else 1) := by
    filter_upwards [hlt_ae] with s hs_lt
    let SB : ℕ → Set (List ℕ) := fun j ↦ ⋃ k ∈ B j, ⋃ i ∈ {i : ℕ | i ≠ (s k).2},
      {u : List ℕ | kestenSpineWord s k ++ [i] <+: u}
    have hSB_disj : (J : Set ℕ).Pairwise (Function.onFun Disjoint SB) := by
      intro j₁ hj₁ j₂ hj₂ hjne
      simp only [Function.onFun, SB, Set.disjoint_iUnion₂_left, Set.disjoint_iUnion₂_right]
      intro k₁ hk₁ i₁ (hi₁ : i₁ ≠ (s k₁).2) k₂ hk₂ i₂ (hi₂ : i₂ ≠ (s k₂).2)
      refine subtreeWordSet_disjoint hi₂ hi₁ fun heq ↦ ?_
      have hk_eq : k₂ = k₁ := congrArg Prod.fst heq
      exact Finset.disjoint_left.mp (hB_disj hj₁ hj₂ hjne) hk₂ (hk_eq ▸ hk₁)
    have hA_b : ∀ j ∈ J, MeasurableSet[TauCeti.Probability.blockSigma
        (fun u (ω : List ℕ → ℕ) ↦ ω u) (SB j)]
        {ω : List ℕ → ℕ | U j (s, ω) ≤ (1 / 2 : ℝ) * K₀ * a} := fun j _ ↦ by
      refine (measurable_blockSigma_of_eqOn (fun _ ↦ 0) (SB j)
        ((hU_meas j).comp measurable_prodMk_left) fun ω₁ ω₂ h ↦ ?_) measurableSet_Iic
      dsimp only [Function.comp_apply, U]
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      congr 1; ext w; rw [ulamHarrisShift_apply, ulamHarrisShift_apply]
      exact h _ (Set.mem_iUnion₂.mpr ⟨k, hk, Set.mem_iUnion₂.mpr
        ⟨i, (Finset.mem_erase.mp hi).1, ⟨w, by simp [List.append_assoc]⟩⟩⟩)
    rw [show Prod.mk s ⁻¹' S = ⋂ j ∈ J, {ω : List ℕ → ℕ | U j (s, ω) ≤ (1 / 2 : ℝ) * K₀ * a}
        by ext ω; simp [S],
      measure_biInter_eq_prod_of_disjoint_blockSigma (iIndepFun_eval_gwTreeMeasure μ)
        (fun u ↦ measurable_pi_apply u) hSB_disj hA_b]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    split_ifs with hsj
    · exact kesten_single_block_pz μ hs_lt (B j) (f j) (hf_meas j) (hf_nn j) (hf2 j hj)
        ha hA hK₀ (hmean j hj) (hsq j hj) hsj
    · exact prob_le_one
  refine (lintegral_mono_ae h_inner).trans ?_
  let f1 : ℕ → (ℕ → ℕ × ℕ) → ℝ≥0∞ := fun j s ↦ if s ∈ G j then ENNReal.ofReal (1 - c₀) else 1
  have hGj_m : ∀ j, MeasurableSet (G j) := fun j ↦ measurableSet_le measurable_const
    (Finset.measurable_sum (B j) fun k _ ↦ (measurable_of_countable
      (fun step : ℕ × ℕ ↦ ((step.1 - 1 : ℕ) : ℝ))).comp (measurable_pi_apply k))
  have hf1_m : ∀ j ∈ J, Measurable[TauCeti.Probability.blockSigma
      (fun k (s : ℕ → ℕ × ℕ) ↦ s k) (B j : Set ℕ)] (f1 j) := fun j _ ↦ by
    refine measurable_blockSigma_of_eqOn (fun _ ↦ (0, 0)) (B j : Set ℕ)
      (Measurable.ite (hGj_m j) measurable_const measurable_const) fun s₁ s₂ h ↦ ?_
    have hsum : ∑ k ∈ B j, (((s₁ k).1 - 1 : ℕ) : ℝ) = ∑ k ∈ B j, (((s₂ k).1 - 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_coe.mpr hk)]
    simp only [f1, G, mem_ofPred, hsum]
  rw [lintegral_prod_eq_prod_lintegral_of_disjoint_blockSigma
    (iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
    (fun k ↦ measurable_pi_apply k)
    (fun _ h1 _ h2 hne ↦ Finset.disjoint_coe.mpr (hB_disj h1 h2 hne)) hf1_m]
  have h_each : ∀ j ∈ J, ∫⁻ s : ℕ → ℕ × ℕ, f1 j s ∂P₁ ≤ ENNReal.ofReal (1 - c₀ / 2) := fun j hj ↦ by
    have hf1_eq : f1 j = (G j).indicator (fun _ ↦ ENNReal.ofReal (1 - c₀)) +
        (G j)ᶜ.indicator (fun _ ↦ 1) := by ext s; by_cases hs : s ∈ G j <;> simp [f1, hs]
    have hGj_le1 : P₁.real (G j) ≤ 1 := by
      have := measureReal_mono (μ := P₁) (Set.subset_univ (G j)); rwa [probReal_univ] at this
    rw [hf1_eq, Pi.add_def, lintegral_add_left (measurable_const.indicator (hGj_m j)),
      lintegral_indicator (hGj_m j), lintegral_indicator (hGj_m j).compl,
      setLIntegral_const, setLIntegral_const, one_mul,
      ← ofReal_measureReal (s := G j), ← ofReal_measureReal (s := (G j)ᶜ),
      probReal_compl_eq_one_sub (hGj_m j), ← ENNReal.ofReal_mul (sub_nonneg.mpr (by linarith)),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (by linarith)) measureReal_nonneg)
        (sub_nonneg.mpr hGj_le1)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hP1_good j hj])
  calc ∏ j ∈ J, ∫⁻ s : ℕ → ℕ × ℕ, f1 j s ∂P₁
      ≤ ∏ _j ∈ J, ENNReal.ofReal (1 - c₀ / 2) := Finset.prod_le_prod h_each
    _ = ENNReal.ofReal ((1 - c₀ / 2) ^ J.card) := by
        rw [Finset.prod_const, ← ENNReal.ofReal_pow (by linarith)]

private lemma kesten_Ico_block_lower_bound (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (hv : 0 < variance (fun k : ℕ ↦ (k : ℝ)) μ) {J : Finset ℕ} {L : ℕ}
    (hL_WLLN : ∀ j ∈ J, (1 / 2 : ℝ) ≤
      (Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)).real
        {s : ℕ → ℕ × ℕ | (L : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ / 2 ≤
          ∑ k ∈ Finset.Ico (j * L) ((j + 1) * L), (((s k).1 - 1 : ℕ) : ℝ)})
    (f : ℕ → ℕ → (List ℕ → ℕ) → ℝ) (hf_m : ∀ j k, Measurable (f j k))
    (hf_nn : ∀ j k ω, 0 ≤ f j k ω)
    (hf2 : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * L) ((j + 1) * L), MemLp (f j k) 2 (gwTreeMeasure μ))
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (hL_pos : 0 < L)
    (hmean : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * L) ((j + 1) * L), ∫ ω, f j k ω ∂gwTreeMeasure μ = a)
    (hsq : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * L) ((j + 1) * L),
      ∫ ω, (f j k ω) ^ 2 ∂gwTreeMeasure μ ≤ A)
    {S : Set KestenOmega}
    (hsub : S ∩ {p : KestenOmega | ∀ k : ℕ, (p.1 k).2 < (p.1 k).1} ⊆
      {p : KestenOmega | ∀ j ∈ J,
        ∑ k ∈ Finset.Ico (j * L) ((j + 1) * L),
          ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
            f j k (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) ≤
          (1 / 2 : ℝ) * ((L : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ / 2) * a}) :
    (kestenTreeProdMeasure μ) S ≤
      ENNReal.ofReal ((1 - ((1 / 4 : ℝ) / (1 + A /
        (((L : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ / 2) * a ^ 2))) / 2) ^ J.card) := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have hB_disj : (J : Set ℕ).Pairwise
      (Function.onFun Disjoint fun j ↦ Finset.Ico (j * L) ((j + 1) * L)) :=
    fun j₁ _ j₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro k hk₁ hk₂
      rcases Finset.mem_Ico.mp hk₁ with ⟨_, _⟩; rcases Finset.mem_Ico.mp hk₂ with ⟨_, _⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j₁ + 1) * L ≤ j₂ * L := Nat.mul_le_mul_right _ hlt; omega
      · have : (j₂ + 1) * L ≤ j₁ * L := Nat.mul_le_mul_right _ hgt; omega
  have hPZ := kesten_disjoint_block_lower_bound μ hm h2 hB_disj f hf_m hf_nn hf2
    ha hA (by positivity : 0 < (L : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ / 2) hmean hsq hL_WLLN
  have hlt_m : MeasurableSet {p : KestenOmega | ∀ k : ℕ, (p.1 k).2 < (p.1 k).1} := by
    rw [show {p : KestenOmega | ∀ k : ℕ, (p.1 k).2 < (p.1 k).1} =
        ⋂ k : ℕ, (fun p : KestenOmega ↦ p.1 k) ⁻¹' {step : ℕ × ℕ | step.2 < step.1} by ext; simp]
    exact MeasurableSet.iInter fun k ↦ ((measurable_pi_apply k).comp measurable_fst)
      MeasurableSet.of_discrete
  have hnull : (kestenTreeProdMeasure μ)
      (S \ {p : KestenOmega | ∀ k : ℕ, (p.1 k).2 < (p.1 k).1}) = 0 :=
    measure_mono_null (fun _ hp ↦ hp.2)
      (ae_iff.mp (ae_forall_snd_lt_fst_kestenTreeProdMeasure μ hm_pos))
  rw [← measure_inter_add_sdiff S hlt_m, hnull, add_zero]
  exact (measure_mono hsub).trans hPZ

private lemma eventually_log2_rpow_le (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, K * ((Nat.log 2 (m + 1) : ℝ) + 1) ≤ (2 * (m + 1 : ℝ)) ^ (1 / 16 : ℝ) := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 16 (by norm_num : (1 : ℝ) < 2)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (max K 1) ^ 16)))
  filter_upwards [eventually_ge_atTop (2 ^ B)] with m hm
  have hlog_ge : B ≤ Nat.log 2 (m + 1) + 1 :=
    (Nat.le_log_of_pow_le (by norm_num) (hm.trans (Nat.le_succ m))).trans (Nat.le_succ _)
  have hpow_le : (((Nat.log 2 (m + 1) : ℝ) + 1) ^ 16) / (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) ≤
      1 / (max K 1) ^ 16 := by
    simpa [Nat.cast_add, Nat.cast_one] using (hB (Nat.log 2 (m + 1) + 1) hlog_ge).le
  have hmax_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpow2 : (max K 1 * ((Nat.log 2 (m + 1) : ℝ) + 1)) ^ 16 ≤
      (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
    rw [mul_pow, mul_comm]
    have hm16 := (div_le_div_iff₀ (by positivity) (pow_pos hmax_pos 16)).mp hpow_le
    linarith
  have h2m : (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) ≤ 2 * (m + 1 : ℝ) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero m))
      (by norm_num)
  have hrpow := Real.rpow_le_rpow (by positivity) (hpow2.trans h2m) (by norm_num : (0 : ℝ) ≤ 1 / 16)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrpow; norm_num at hrpow
  exact (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)).trans hrpow

private lemma kestenOddGenSum_branch_le {p : KestenOmega} (hp_lt : ∀ k : ℕ, (p.1 k).2 < (p.1 k).1)
    {m M N H j : ℕ} (hj : j < M) (hMN : M * N ≤ m) (h2H : 2 * H ≤ N) (hN_le : N ≤ m) :
    ∑ k ∈ Finset.Ico (j * N) ((j + 1) * N),
      ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
        ∑ t ∈ Finset.range H, (ulamHarrisGenSize
          (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) (2 * t + k % 2) : ℝ) ≤
      (kestenOddGenSum p (m + 1) : ℝ) := by
  have h_in : ∀ k ∈ Finset.Ico (j * N) ((j + 1) * N),
      ∀ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
        ∑ t ∈ Finset.range H, (ulamHarrisGenSize
          (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) (2 * t + k % 2) : ℝ) ≤
        ∑ r ∈ (Finset.range (m + 1)).filter (fun r ↦ k < 2 * r + 1),
          (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)
            (2 * r + 1 - k - 1) : ℝ) := fun k hk i _ ↦ by
    have hk_m : k < m := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2
      ((Nat.mul_le_mul_right N hj).trans hMN)
    have hlhs : ∑ t ∈ Finset.range H, (ulamHarrisGenSize
        (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) (2 * t + k % 2) : ℝ) =
        ∑ t ∈ Finset.range H, (ulamHarrisGenSize
          (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)
          (2 * ((k + 1) / 2 + t) + 1 - k - 1) : ℝ) :=
      Finset.sum_congr rfl fun t _ ↦ by congr 2; omega
    rw [hlhs, ← Finset.sum_image (f := fun r ↦ (ulamHarrisGenSize
        (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) (2 * r + 1 - k - 1) : ℝ))
      (g := fun t ↦ (k + 1) / 2 + t) (fun _ _ _ _ h ↦ by dsimp at h; omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) fun _ _ _ ↦ Nat.cast_nonneg _
    rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
    have := Finset.mem_range.mp ht; rw [Finset.mem_filter, Finset.mem_range]; omega
  calc _ ≤ ∑ k ∈ Finset.Ico (j * N) ((j + 1) * N),
          ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
            ∑ r ∈ (Finset.range (m + 1)).filter (fun r ↦ k < 2 * r + 1),
              (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)
                (2 * r + 1 - k - 1) : ℝ) :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun i hi ↦ h_in k hk i hi
    _ = ∑ k ∈ Finset.Ico (j * N) ((j + 1) * N), ∑ r ∈ Finset.range (m + 1),
          if k < 2 * r + 1 then ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
            (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)
              (2 * r + 1 - k - 1) : ℝ) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_comm, Finset.sum_filter]
    _ = ∑ r ∈ Finset.range (m + 1),
          ∑ k ∈ (Finset.Ico (j * N) ((j + 1) * N)).filter (fun k ↦ k < 2 * r + 1),
            ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
              (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)
                (2 * r + 1 - k - 1) : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    _ ≤ ∑ r ∈ Finset.range (m + 1), (kestenGenSize p (2 * r + 1) : ℝ) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        simp only [kestenGenSize_eq_one_add_sum hp_lt (2 * r + 1), Nat.cast_add, Nat.cast_one,
          Nat.cast_sum]
        exact le_add_of_nonneg_of_le zero_le_one (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = (kestenOddGenSum p (m + 1) : ℝ) := by rw [kestenOddGenSum_apply, Nat.cast_sum]

private lemma ae_eventually_kestenOddGenSum_ge (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (hv : 0 < variance (fun k : ℕ ↦ (k : ℝ)) μ) :
    ∃ c > 0, ∀ᵐ p : KestenOmega ∂kestenTreeProdMeasure μ, ∀ᶠ m : ℕ in atTop,
      c * (m : ℝ) ^ (15 / 8 : ℝ) ≤ (kestenOddGenSum p (m + 1) : ℝ) := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  let P := kestenTreeProdMeasure μ
  let σ2 := variance (fun k : ℕ ↦ (k : ℝ)) μ
  obtain ⟨N₀, _, hWLLN⟩ := exists_wlln_spineNormal_block μ hm h2 hv
  let c_odd : ℝ := (1 / 4 : ℝ) / (1 + (2 + 2 / σ2))
  have hc_lt : 1 - c_odd / 2 < 1 := by linarith [show 0 < c_odd by positivity]
  have h01 : 0 ≤ 1 - c_odd / 2 := by
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2 + 2 / σ2))]
  obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hc_lt
  let K₁' := max K₁ 1
  have hK₁' : (1 - c_odd / 2) ^ K₁' ≤ 1 / 4 :=
    (pow_le_pow_of_le_one h01 hc_lt.le (le_max_left K₁ 1)).trans hK₁.le
  let L : ℕ → ℕ := fun m ↦ Nat.log 2 (m + 1) + 1
  let M : ℕ → ℕ := fun m ↦ K₁' * L m
  let N : ℕ → ℕ := fun m ↦ m / M m
  let H : ℕ → ℕ := fun m ↦ N m / 2
  have hM_ev : ∀ᶠ m in atTop, 4 * M m ≤ m ∧ N₀ ≤ N m ∧ 6 ≤ N m ∧
      (M m : ℝ) ≤ (4 * (m : ℝ)) ^ (1 / 16 : ℝ) := by
    have hlog := eventually_log2_rpow_le (max (4 : ℝ) (max (N₀ : ℝ) 6) * (K₁' : ℝ))
    have h16 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15 / 16)).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < (4 : ℝ) ^ (-(1 / 16 : ℝ))))
    filter_upwards [hlog, h16, eventually_ge_atTop 2] with m hlog_m hrpow_m hm2
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h4m : (2 * (m + 1 : ℝ)) ^ (1 / 16 : ℝ) ≤ (4 * (m : ℝ)) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]) (by norm_num)
    have hrpow_le : (4 * (m : ℝ)) ^ (1 / 16 : ℝ) ≤ (m : ℝ) := by
      have h16_le : (m : ℝ) ^ (-(15 / 16 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 16 : ℝ)) := hrpow_m.le
      calc (4 * (m : ℝ)) ^ (1 / 16 : ℝ)
          = (4 : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) hm0.le
        _ = (4 : ℝ) ^ (1 / 16 : ℝ) * ((m : ℝ) ^ (-(15 / 16 : ℝ)) * (m : ℝ)) := by
            rw [← Real.rpow_add_one hm0.ne', show -(15 / 16 : ℝ) + 1 = 1 / 16 by norm_num]
        _ ≤ (4 : ℝ) ^ (1 / 16 : ℝ) * ((4 : ℝ) ^ (-(1 / 16 : ℝ)) * (m : ℝ)) := by gcongr
        _ = (m : ℝ) * ((4 : ℝ) ^ (1 / 16 : ℝ) * (4 : ℝ) ^ (-(1 / 16 : ℝ))) := by ring
        _ = (m : ℝ) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; norm_num
    have hprod : max (4 : ℝ) (max (N₀ : ℝ) 6) * (M m : ℝ) ≤ (m : ℝ) := by
      have : max (4 : ℝ) (max (N₀ : ℝ) 6) * (M m : ℝ) =
          max (4 : ℝ) (max (N₀ : ℝ) 6) * (K₁' : ℝ) * ((Nat.log 2 (m + 1) : ℝ) + 1) := by
        simp [M, L, mul_assoc]
      exact this ▸ hlog_m.trans (h4m.trans hrpow_le)
    have hM_pos : 0 < M m :=
      Nat.mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Nat.succ_pos _)
    refine ⟨?_, (Nat.le_div_iff_mul_le hM_pos).mpr ?_, (Nat.le_div_iff_mul_le hM_pos).mpr ?_, ?_⟩
    · exact_mod_cast (mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) _)
        (Nat.cast_nonneg _)).trans hprod
    · exact_mod_cast (mul_le_mul_of_nonneg_right ((le_max_left (N₀ : ℝ) 6).trans
        (le_max_right (4 : ℝ) _)) (Nat.cast_nonneg _)).trans hprod
    · exact_mod_cast (mul_le_mul_of_nonneg_right ((le_max_right (N₀ : ℝ) 6).trans
        (le_max_right (4 : ℝ) _)) (Nat.cast_nonneg _)).trans hprod
    · have : (M m : ℝ) ≤ max (4 : ℝ) (max (N₀ : ℝ) 6) * (M m : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (le_trans (by norm_num) (le_max_left _ _))
      exact this.trans (by
        have h' : max (4 : ℝ) (max (N₀ : ℝ) 6) * (M m : ℝ) =
            max (4 : ℝ) (max (N₀ : ℝ) 6) * (K₁' : ℝ) * ((Nat.log 2 (m + 1) : ℝ) + 1) := by
          simp [M, L, mul_assoc]
        exact h' ▸ hlog_m.trans h4m)
  let E : ℕ → Set KestenOmega := fun m ↦ if 4 * M m ≤ m ∧ N₀ ≤ N m ∧ 6 ≤ N m then
    {p : KestenOmega | (kestenOddGenSum p (m + 1) : ℝ) ≤ (1 / 4 : ℝ) * (N m : ℝ) * (H m : ℝ) * σ2}
    else ∅
  have hbound : ∀ m : ℕ, P (E m) ≤ ENNReal.ofReal (1 / ((m + 1 : ℝ) ^ 2)) := fun m ↦ by
    by_cases hm_cond : 4 * M m ≤ m ∧ N₀ ≤ N m ∧ 6 ≤ N m
    · rcases hm_cond with ⟨h4M, hN0_N, h6_N⟩
      simp only [E, h4M, hN0_N, h6_N, and_self, ↓reduceIte]
      have hH_pos : 0 < H m := Nat.div_pos (by omega) (by norm_num)
      have hN_pos : 0 < N m := by omega
      let J := Finset.range (M m)
      let f : ℕ → ℕ → (List ℕ → ℕ) → ℝ := fun _ k ω ↦
        ∑ t ∈ Finset.range (H m), (ulamHarrisGenSize ω (2 * t + k % 2) : ℝ)
      have hf_m : ∀ j k, Measurable (f j k) := fun _ k ↦ Finset.measurable_sum _ fun t _ ↦
        (measurable_of_countable Nat.cast).comp (measurable_ulamHarrisGenSize _)
      have hf2 : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * N m) ((j + 1) * N m),
          MemLp (f j k) 2 (gwTreeMeasure μ) := fun _ _ k _ ↦
        memLp_finsetSum (Finset.range (H m)) fun t _ ↦
          (gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (2 * t + k % 2)).1
      have hmean : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * N m) ((j + 1) * N m),
          ∫ ω, f j k ω ∂gwTreeMeasure μ = (H m : ℝ) := fun _ _ k _ ↦ by
        rw [integral_finsetSum _ fun t _ ↦
            (gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (2 * t + k % 2)).1.integrable
              one_le_two]
        simp only [fun t ↦ (gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (2 * t + k % 2)).2.1,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hsq : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * N m) ((j + 1) * N m),
          ∫ ω, (f j k ω) ^ 2 ∂gwTreeMeasure μ ≤ (H m : ℝ) ^ 2 * ((N m : ℝ) * σ2 + 1) :=
        fun j hj k hk ↦ by
          have hsq_t : ∀ t ∈ Finset.range (H m),
              Integrable (fun ω ↦ (ulamHarrisGenSize ω (2 * t + k % 2) : ℝ) ^ 2)
                (gwTreeMeasure μ) ∧
              ∫ ω, (ulamHarrisGenSize ω (2 * t + k % 2) : ℝ) ^ 2 ∂gwTreeMeasure μ ≤
                (N m : ℝ) * σ2 + 1 := fun t ht ↦ by
            have hmom := gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (2 * t + k % 2)
            have hsub := variance_eq_sub hmom.1; rw [hmom.2.1, hmom.2.2] at hsub
            have hlt_N : 2 * t + k % 2 ≤ N m := by
              have ht' := Finset.mem_range.mp ht
              have h2H : 2 * H m ≤ N m := Nat.mul_div_le (N m) 2
              have := Nat.mod_lt k (by norm_num : 0 < 2); omega
            refine ⟨(memLp_two_iff_integrable_sq hmom.1.aestronglyMeasurable).mp hmom.1, ?_⟩
            have : ((2 * t + k % 2 : ℕ) : ℝ) * σ2 ≤ (N m : ℝ) * σ2 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt_N) hv.le
            dsimp only [Pi.pow_apply] at hsub; linarith
          have hcs : ∀ ω, (f j k ω) ^ 2 ≤ (H m : ℝ) *
              ∑ t ∈ Finset.range (H m), (ulamHarrisGenSize ω (2 * t + k % 2) : ℝ) ^ 2 := fun ω ↦ by
            have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (H m))
              (f := fun t ↦ (ulamHarrisGenSize ω (2 * t + k % 2) : ℝ))
            simpa [f, Finset.card_range] using h
          refine (integral_mono ((memLp_two_iff_integrable_sq (hf_m j k).aestronglyMeasurable).mp
            (hf2 j hj k hk)) ((integrable_finsetSum _ fun t ht ↦ (hsq_t t ht).1).const_mul _)
            hcs).trans ?_
          rw [integral_const_mul, integral_finsetSum _ fun t ht ↦ (hsq_t t ht).1]
          calc (H m : ℝ) * ∑ t ∈ Finset.range (H m),
                  ∫ ω, (ulamHarrisGenSize ω (2 * t + k % 2) : ℝ) ^ 2 ∂gwTreeMeasure μ
              ≤ (H m : ℝ) * ∑ _t ∈ Finset.range (H m), ((N m : ℝ) * σ2 + 1) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ (hsq_t t ht).2)
                  (Nat.cast_nonneg _)
            _ = (H m : ℝ) ^ 2 * ((N m : ℝ) * σ2 + 1) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hPZ := kesten_Ico_block_lower_bound μ hm h2 hv
        (fun j _ ↦ by simpa [add_mul, one_mul] using hWLLN (j * N m) (N m) hN0_N)
        f hf_m (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hf2
        (Nat.cast_pos.mpr hH_pos) (by positivity) hN_pos hmean hsq
        (S := {p : KestenOmega | (kestenOddGenSum p (m + 1) : ℝ) ≤
          (1 / 4 : ℝ) * (N m : ℝ) * (H m : ℝ) * σ2})
        fun p ⟨hp_odd, hp_lt⟩ j hj ↦
          (kestenOddGenSum_branch_le hp_lt (Finset.mem_range.mp hj) (Nat.mul_div_le m (M m))
            (Nat.mul_div_le (N m) 2) (Nat.div_le_self m (M m))).trans (hp_odd.trans_eq (by ring))
      refine hPZ.trans (ENNReal.ofReal_le_ofReal ?_)
      have hH0 : (H m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hH_pos).ne'
      have hσ2 : σ2 ≠ 0 := hv.ne'
      have hfrac : ((H m : ℝ) ^ 2 * ((N m : ℝ) * σ2 + 1)) /
          (((N m : ℝ) * σ2 / 2) * (H m : ℝ) ^ 2) ≤ 2 + 2 / σ2 := by
        have hfeq : ((H m : ℝ) ^ 2 * ((N m : ℝ) * σ2 + 1)) /
            (((N m : ℝ) * σ2 / 2) * (H m : ℝ) ^ 2) = 2 + 2 / ((N m : ℝ) * σ2) := by
          have hN0_ne : (N m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
          field_simp [hH0, hσ2, hN0_ne]
        rw [hfeq]; gcongr
        exact le_mul_of_one_le_left hv.le (by exact_mod_cast (by omega : 1 ≤ N m))
      have hc_ge : c_odd ≤ (1 / 4 : ℝ) / (1 + ((H m : ℝ) ^ 2 * ((N m : ℝ) * σ2 + 1)) /
          (((N m : ℝ) * σ2 / 2) * (H m : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h1 : 0 ≤ 1 - ((1 / 4 : ℝ) / (1 + ((H m : ℝ) ^ 2 * ((N m : ℝ) * σ2 + 1)) /
          (((N m : ℝ) * σ2 / 2) * (H m : ℝ) ^ 2))) / 2 := by
        linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 4) (le_add_of_nonneg_right
          (by positivity : 0 ≤ ((H m : ℝ) ^ 2 * ((N m : ℝ) * σ2 + 1)) /
            (((N m : ℝ) * σ2 / 2) * (H m : ℝ) ^ 2)))]
      have hpow_le : (1 - ((1 / 4 : ℝ) / (1 + ((H m : ℝ) ^ 2 * ((N m : ℝ) * σ2 + 1)) /
          (((N m : ℝ) * σ2 / 2) * (H m : ℝ) ^ 2))) / 2) ^ J.card ≤ (1 / 4 : ℝ) ^ L m :=
        calc (1 - _ / 2) ^ J.card
            ≤ (1 - c_odd / 2) ^ (K₁' * L m) := by
              simpa [J, M] using pow_le_pow_left₀ h1
                (sub_le_sub_left (div_le_div_of_nonneg_right hc_ge (by norm_num)) 1) (K₁' * L m)
          _ = ((1 - c_odd / 2) ^ K₁') ^ L m := pow_mul _ _ _
          _ ≤ (1 / 4 : ℝ) ^ L m := pow_le_pow_left₀ (by positivity) hK₁' _
      refine hpow_le.trans ?_
      have hlt2 : (m + 1 : ℝ) < (2 : ℝ) ^ L m := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
      calc (1 / 4 : ℝ) ^ L m = ((2 : ℝ) ^ L m)⁻¹ ^ 2 := by
            rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul, mul_comm,
              pow_mul, inv_pow]
        _ ≤ (m + 1 : ℝ)⁻¹ ^ 2 := by gcongr
        _ = 1 / ((m + 1 : ℝ) ^ 2) := by rw [inv_pow, one_div]
    · simp [E, hm_cond]
  have hsum_r : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℝ) ^ 2)) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
  have h0 : ∀ᵐ p ∂P, ∀ᶠ m in atTop, p ∉ E m := by
    rw [ae_iff]
    have hnot : {p : KestenOmega | ¬∀ᶠ m in atTop, p ∉ E m} = limsup E atTop := by
      ext p; simp [mem_limsup_iff_frequently_mem, Filter.Frequently]
    rw [hnot]
    exact measure_limsup_atTop_eq_zero
      (ne_top_of_le_ne_top hsum_r.tsum_ofReal_ne_top (tsum_le_tsum hbound))
  refine ⟨σ2 / (48 * (4 : ℝ) ^ (1 / 8 : ℝ)), by positivity, ?_⟩
  filter_upwards [h0] with p hp
  filter_upwards [hp, hM_ev] with m hm_not ⟨h4M, hN0_N, h6N, hM_le⟩
  simp only [E, h4M, hN0_N, h6N, and_self, ↓reduceIte, mem_ofPred, not_le] at hm_not
  have hM_pos : 0 < M m :=
    Nat.mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Nat.succ_pos _)
  have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN_ge : (m : ℝ) / (2 * (M m : ℝ)) ≤ (N m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hle1 : 1 ≤ m / M m := Nat.div_pos (by omega) hM_pos
    have : m ≤ 2 * (M m * (m / M m)) := by
      nlinarith [Nat.div_add_mod m (M m), Nat.mod_lt m hM_pos]
    exact_mod_cast this.trans_eq (by ring)
  have hH_ge : (N m : ℝ) / 3 ≤ (H m : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show N m ≤ H m * 3 by dsimp only [H]; omega)
  have hM_sq : (M m : ℝ) ^ 2 ≤ (4 : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) :=
    calc (M m : ℝ) ^ 2 ≤ ((4 * (m : ℝ)) ^ (1 / 16 : ℝ)) ^ 2 := by gcongr
      _ = (4 * (m : ℝ)) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ = (4 : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hm_pos'.le
  have hNH : (m : ℝ) ^ (15 / 8 : ℝ) / (12 * (4 : ℝ) ^ (1 / 8 : ℝ)) ≤ (N m : ℝ) * (H m : ℝ) := by
    calc (m : ℝ) ^ (15 / 8 : ℝ) / (12 * (4 : ℝ) ^ (1 / 8 : ℝ))
        = (m : ℝ) ^ 2 / (12 * ((4 : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ))) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          calc (m : ℝ) ^ (15 / 8 : ℝ) * (12 * ((4 : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ)))
              = ((m : ℝ) ^ (15 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ)) *
                  (12 * (4 : ℝ) ^ (1 / 8 : ℝ)) := by ring
            _ = (m : ℝ) ^ 2 * (12 * (4 : ℝ) ^ (1 / 8 : ℝ)) := by
                  rw [← Real.rpow_add hm_pos', show (15 / 8 : ℝ) + 1 / 8 = 2 by norm_num,
                    Real.rpow_two]
      _ ≤ (m : ℝ) ^ 2 / (12 * (M m : ℝ) ^ 2) := by gcongr
      _ = ((m : ℝ) / (2 * (M m : ℝ))) * (((m : ℝ) / (2 * (M m : ℝ))) / 3) := by ring
      _ ≤ (N m : ℝ) * ((N m : ℝ) / 3) := by gcongr
      _ ≤ (N m : ℝ) * (H m : ℝ) := by gcongr
  calc σ2 / (48 * (4 : ℝ) ^ (1 / 8 : ℝ)) * (m : ℝ) ^ (15 / 8 : ℝ)
      = (1 / 4 : ℝ) * ((m : ℝ) ^ (15 / 8 : ℝ) / (12 * (4 : ℝ) ^ (1 / 8 : ℝ))) * σ2 := by ring
    _ ≤ (1 / 4 : ℝ) * ((N m : ℝ) * (H m : ℝ)) * σ2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNH (by norm_num : (0 : ℝ) ≤ 1 / 4)) hv.le
    _ = (1 / 4 : ℝ) * (N m : ℝ) * (H m : ℝ) * σ2 := by ring
    _ ≤ (kestenOddGenSum p (m + 1) : ℝ) := hm_not.le

/-- **Vanishing odd-generation ratio**: for a critical positive-finite-variance
offspring law `μ`, `(kestenGenSize p (2 * n + 1) : ℝ) / (kestenOddGenSum p (n + 1) : ℝ) → 0`
almost surely under `ProbabilityTheory.kestenTreeProdMeasure μ`. -/
theorem kesten_ae_tendsto_oddGenSize_div_oddGenSum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (hv : 0 < variance (fun k : ℕ ↦ (k : ℝ)) μ) :
    ∀ᵐ p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ∂kestenTreeProdMeasure μ,
      Tendsto (fun n ↦ (kestenGenSize p (2 * n + 1) : ℝ) / (kestenOddGenSum p (n + 1) : ℝ))
        atTop (𝓝 0) := by
  obtain ⟨c, _, hlow⟩ := ae_eventually_kestenOddGenSum_ge μ hm h2 hv
  filter_upwards [ae_eventually_kestenGenSize_le_rpow μ hm h2, hlow] with p hup hlo
  have hlim : Tendsto (fun n : ℕ ↦ ((variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) *
      (3 : ℝ) ^ (7 / 4 : ℝ) / c) * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul ((variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) *
        (3 : ℝ) ^ (7 / 4 : ℝ) / c)
    rw [mul_zero] at ht; exact ht
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  have h2n_tendsto : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  filter_upwards [h2n_tendsto.eventually hup, hlo, eventually_ge_atTop 1]
    with n hn_up hn_lo hn1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h2n3 : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show 2 * n + 1 ≤ 3 * n by omega)
  have hnum : (kestenGenSize p (2 * n + 1) : ℝ) ≤ (variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) *
      (3 : ℝ) ^ (7 / 4 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ) :=
    hn_up.trans (by
      rw [mul_assoc, ← Real.mul_rpow (by norm_num) hn0.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2n3 (by norm_num))
        (by positivity))
  calc (kestenGenSize p (2 * n + 1) : ℝ) / (kestenOddGenSum p (n + 1) : ℝ)
      ≤ ((variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (3 : ℝ) ^ (7 / 4 : ℝ) *
          (n : ℝ) ^ (7 / 4 : ℝ)) / (c * (n : ℝ) ^ (15 / 8 : ℝ)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hn_lo
    _ = ((variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (3 : ℝ) ^ (7 / 4 : ℝ) / c) *
          (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hn0,
          show (7 / 4 : ℝ) - 15 / 8 = -(1 / 8 : ℝ) by norm_num]

/-- **Vanishing generation-to-ball ratio**: for a critical positive-finite-variance
offspring law `μ`, `(kestenGenSize p n : ℝ) / (kestenBallSize p n : ℝ) → 0` almost surely under
`ProbabilityTheory.kestenTreeProdMeasure μ`. -/
theorem kesten_ae_tendsto_genSize_div_ballSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (hv : 0 < variance (fun k : ℕ ↦ (k : ℝ)) μ) :
    ∀ᵐ p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ∂kestenTreeProdMeasure μ,
      Tendsto (fun n ↦ (kestenGenSize p n : ℝ) / (kestenBallSize p n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hlow⟩ := ae_eventually_kestenOddGenSum_ge μ hm h2 hv
  filter_upwards [ae_eventually_kestenGenSize_le_rpow μ hm h2, hlow] with p hup hlo
  have hodd : ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) / 3) ^ (15 / 8 : ℝ) ≤ (kestenBallSize p n : ℝ) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n - 1) / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + 1, fun n hn ↦
        (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩
    filter_upwards [hdiv.eventually hlo, eventually_ge_atTop 5] with n hn_lo hn5
    have hle3 : (n : ℝ) / 3 ≤ (((n - 1) / 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show n ≤ (n - 1) / 2 * 3 by omega)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle3 (by norm_num))
      hc.le).trans (LE.le.trans hn_lo (Nat.cast_le.mpr (kestenOddGenSum_le_kestenBallSize p
        (by omega))))
  have hlim : Tendsto (fun n : ℕ ↦ ((variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) /
      (c * (1 / 3 : ℝ) ^ (15 / 8 : ℝ))) * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul ((variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) /
        (c * (1 / 3 : ℝ) ^ (15 / 8 : ℝ)))
    rw [mul_zero] at ht; exact ht
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hup, hodd, eventually_ge_atTop 3] with n hn_up hn_lo hn3
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc (kestenGenSize p n : ℝ) / (kestenBallSize p n : ℝ)
      ≤ ((variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) * (n : ℝ) ^ (7 / 4 : ℝ)) /
          (c * ((1 / 3 : ℝ) * (n : ℝ)) ^ (15 / 8 : ℝ)) :=
        div_le_div₀ (by positivity) hn_up (by positivity)
          (by simpa [div_eq_mul_inv, mul_comm] using hn_lo)
    _ = ((variance (fun k : ℕ ↦ (k : ℝ)) μ + 3) / (c * (1 / 3 : ℝ) ^ (15 / 8 : ℝ))) *
          (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hn0.le, ← mul_assoc, div_mul_eq_div_div_swap,
          mul_div_assoc, ← Real.rpow_sub hn0,
          show (7 / 4 : ℝ) - 15 / 8 = -(1 / 8 : ℝ) by norm_num]
        ring

/-- **Frequent divergence of odd generations**: for a critical positive-finite-variance
offspring law `μ`, `limsup_{n → ∞} kestenGenSize p (2 * n + 1) = ∞` almost surely under
`ProbabilityTheory.kestenTreeProdMeasure μ`. -/
theorem kesten_ae_limsup_oddGenSize_eq_top (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (hv : 0 < variance (fun k : ℕ ↦ (k : ℝ)) μ) :
    ∀ᵐ p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ∂kestenTreeProdMeasure μ,
      ∀ M : ℕ, ∃ᶠ n in atTop, M ≤ kestenGenSize p (2 * n + 1) := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  have := isProbabilityMeasure_kestenTreeProdMeasure μ hm_pos
  let σ2 := variance (fun k : ℕ ↦ (k : ℝ)) μ
  obtain ⟨N₀, _, hWLLN⟩ := exists_wlln_spineNormal_block μ hm h2 hv
  rw [ae_all_iff]; intro T; simp_rw [Filter.frequently_atTop]
  rw [ae_all_iff]; intro J₀; rw [ae_iff]
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((2 * ((T : ℝ) + 1)) / σ2)
  let L := max L₀ (max N₀ 1)
  have hL_ge : N₀ ≤ L := (le_max_left N₀ 1).trans (le_max_right L₀ _)
  have hL_pos : 1 ≤ L := (le_max_right N₀ 1).trans (le_max_right L₀ _)
  have hL_big : (T : ℝ) + 1 ≤ (L : ℝ) * σ2 / 2 := by
    have hL₀_le : 2 * ((T : ℝ) + 1) / σ2 ≤ (L : ℝ) :=
      hL₀.le.trans (Nat.cast_le.mpr (le_max_left L₀ (max N₀ 1)))
    linarith [(div_le_iff₀ hv).mp hL₀_le]
  let A : ℝ := (2 * L : ℝ) * σ2 + 1
  let K₀ : ℝ := (2 * L : ℝ) * σ2 / 2
  let cT : ℝ := (1 / 4 : ℝ) / (1 + A / (K₀ * 1 ^ 2))
  have hcT_le : cT ≤ 1 / 4 := div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - cT / 2)
      (by linarith [show 0 < cT by positivity] : 1 - cT / 2 < 1)).comp
      (tendsto_sub_atTop_nat J₀))
  rw [ENNReal.ofReal_zero] at ht
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun m ↦ ?_) zero_le
  rcases le_or_gt m J₀ with hm_le | hm_gt
  · change _ ≤ ENNReal.ofReal ((1 - cT / 2) ^ (m - J₀))
    rw [Nat.sub_eq_zero_of_le hm_le, pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  · let J := Finset.Ico J₀ m
    let f : ℕ → ℕ → (List ℕ → ℕ) → ℝ := fun j k ω ↦ (ulamHarrisGenSize ω (2 * (j + 1) * L - k) : ℝ)
    have hf2 : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * (2 * L)) ((j + 1) * (2 * L)),
        MemLp (f j k) 2 (gwTreeMeasure μ) := fun j _ k _ ↦ by
      simpa [f] using (gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (2 * (j + 1) * L - k)).1
    have hmean : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * (2 * L)) ((j + 1) * (2 * L)),
        ∫ ω, f j k ω ∂gwTreeMeasure μ = 1 := fun j _ k _ ↦ by
      simpa [f] using (gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (2 * (j + 1) * L - k)).2.1
    have hsq : ∀ j ∈ J, ∀ k ∈ Finset.Ico (j * (2 * L)) ((j + 1) * (2 * L)),
        ∫ ω, (f j k ω) ^ 2 ∂gwTreeMeasure μ ≤ A := fun j _ k hk ↦ by
      have hmom := gwTreeMeasure_ulamHarrisGenSize_moments μ hm h2 (2 * (j + 1) * L - k)
      have hsub := variance_eq_sub hmom.1; rw [hmom.2.1, hmom.2.2] at hsub
      have hk_ge := (Finset.mem_Ico.mp hk).1
      have hle_2L : 2 * (j + 1) * L - k ≤ 2 * L := by
        have : 2 * (j + 1) * L = j * (2 * L) + 2 * L := by ring
        omega
      have : ((2 * (j + 1) * L - k : ℕ) : ℝ) * σ2 ≤ (2 * L : ℝ) * σ2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle_2L) hv.le
      dsimp only [Pi.pow_apply, f] at hsub ⊢; linarith
    have hWLLN_j : ∀ j ∈ J, (1 / 2 : ℝ) ≤
        (Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)).real
          {s : ℕ → ℕ × ℕ | ((2 * L : ℕ) : ℝ) * σ2 / 2 ≤
            ∑ k ∈ Finset.Ico (j * (2 * L)) ((j + 1) * (2 * L)), (((s k).1 - 1 : ℕ) : ℝ)} :=
      fun j _ ↦ by
        have h := hWLLN (j * (2 * L)) (2 * L) (hL_ge.trans (by omega))
        rwa [show j * (2 * L) + 2 * L = (j + 1) * (2 * L) by ring] at h
    have hPZ := kesten_Ico_block_lower_bound μ hm h2 hv hWLLN_j f
      (fun _ _ ↦ (measurable_of_countable Nat.cast).comp (measurable_ulamHarrisGenSize _))
      (fun _ _ _ ↦ Nat.cast_nonneg _) hf2 one_pos (by positivity) (by omega : 0 < 2 * L) hmean hsq
      (S := {p : KestenOmega | ¬∃ n ≥ J₀, T ≤ kestenGenSize p (2 * n + 1)})
      fun p ⟨hp_bad, hp_lt⟩ j hj ↦ by
        simp only [mem_ofPred, not_exists, not_and, not_le] at hp_bad
        have hj_ge : J₀ ≤ (j + 1) * L :=
          (Finset.mem_Ico.mp hj).1.trans (by calc j ≤ (j + 1) * 1 := by omega
            _ ≤ (j + 1) * L := Nat.mul_le_mul_left _ hL_pos)
        have hlt_T : kestenGenSize p (2 * ((j + 1) * L) + 1) < T := hp_bad ((j + 1) * L) hj_ge
        have hU_le : ∑ k ∈ Finset.Ico (j * (2 * L)) ((j + 1) * (2 * L)),
            ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
              f j k (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) ≤
            (kestenGenSize p (2 * ((j + 1) * L) + 1) : ℝ) := by
          simp only [kestenGenSize_eq_one_add_sum hp_lt (2 * ((j + 1) * L) + 1),
            Nat.cast_add, Nat.cast_one, Nat.cast_sum]
          refine le_add_of_nonneg_of_le zero_le_one ?_
          have hB_sub : Finset.Ico (j * (2 * L)) ((j + 1) * (2 * L)) ⊆
              Finset.range (2 * ((j + 1) * L) + 1) := fun k hk ↦
            Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; nlinarith)
          refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_).le.trans
            (Finset.sum_le_sum_of_subset_of_nonneg hB_sub
              fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          dsimp only [f]; congr 2
          have : 2 * ((j + 1) * L) = 2 * (j + 1) * L := by ring
          omega
        exact hU_le.trans ((Nat.cast_le.mpr hlt_T.le).trans (by linarith) |>.trans
          (hL_big.trans_eq (by push_cast; ring)))
    simpa [J, Nat.card_Ico, K₀, A, cT] using hPZ

end AsymptoticRatios

/-! ### 2. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness (critical binary branching)**: for
`μ = binaryOffspringMeasure (1 / 2) 0 (1 / 2)`, `offspringMean μ = 1`, `Integrable (· ^ 2) μ`,
and `variance (fun k : ℕ ↦ (k : ℝ)) μ = 1 > 0`, so both the martingale drift and asymptotic ratio
and divergence laws hold. -/
theorem kestenTree_binary_half_witness :
    let μ := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
    IsProbabilityMeasure μ ∧ offspringMean μ = 1 ∧
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧ variance (fun k : ℕ ↦ (k : ℝ)) μ = 1 ∧
      (∀ {m n : ℕ}, m ≤ n →
        (kestenTreeProdMeasure μ)[fun p ↦ (kestenGenSize p n : ℝ) | kestenTreeFiltration m]
          =ᵐ[kestenTreeProdMeasure μ] fun p ↦ (kestenGenSize p m : ℝ) + ((n - m : ℕ) : ℝ)) ∧
      (∀ᵐ p ∂kestenTreeProdMeasure μ,
        Tendsto (fun n ↦ (kestenGenSize p n : ℝ) / (kestenBallSize p n : ℝ)) atTop (𝓝 0)) ∧
      (∀ᵐ p ∂kestenTreeProdMeasure μ,
        Tendsto (fun n ↦ (kestenGenSize p (2 * n + 1) : ℝ) / (kestenOddGenSum p (n + 1) : ℝ))
          atTop (𝓝 0)) ∧
      (∀ᵐ p ∂kestenTreeProdMeasure μ, ∀ M : ℕ, ∃ᶠ n in atTop, M ≤ kestenGenSize p (2 * n + 1)) := by
  intro μ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hm : offspringMean μ = 1 := by
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]; norm_num
  have hbin : μ = (ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
      ENNReal.ofReal 0 • Measure.dirac 1) + ENNReal.ofReal (1 / 2) • Measure.dirac 2 :=
    binaryOffspringMeasure_def _ _ _
  have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ := by
    rw [hbin]
    exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hv : variance (fun k : ℕ ↦ (k : ℝ)) μ = 1 := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
      ← offspringMean_def, hm, hbin]
    have hi : ∀ (c : ℝ) (k : ℕ), Integrable (fun j : ℕ ↦ ((j : ℝ) - 1) ^ 2)
        (ENNReal.ofReal c • Measure.dirac k) := fun _ _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
      integral_add_measure (hi _ _) (hi _ _)]
    simp [integral_smul_measure]; norm_num
  have hv_pos : 0 < variance (fun k : ℕ ↦ (k : ℝ)) μ := by linarith
  refine ⟨hprob, hm, h2, hv, fun hmn ↦ by simpa [hv] using kesten_condExp_genSize μ hm h2 hmn,
    kesten_ae_tendsto_genSize_div_ballSize μ hm h2 hv_pos,
    kesten_ae_tendsto_oddGenSize_div_oddGenSum μ hm h2 hv_pos,
    kesten_ae_limsup_oddGenSize_eq_top μ hm h2 hv_pos⟩

/-- **Sharpness witness (zero-variance deterministic spine)**: for `μ = Measure.dirac 1`,
`offspringMean μ = 1` and `Integrable (· ^ 2) μ`, yet `variance (fun k : ℕ ↦ (k : ℝ)) μ = 0` and
`kestenTreeProdMeasure μ` is concentrated on the constant unit-ray tree with `kestenGenSize p n = 1`
for all `n`, showing that `0 < variance (fun k : ℕ ↦ (k : ℝ)) μ` is sharp. -/
theorem kestenTree_dirac_one_witness :
    offspringMean (Measure.dirac 1) = 1 ∧
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (Measure.dirac 1) ∧
      variance (fun k : ℕ ↦ (k : ℝ)) (Measure.dirac 1) = 0 ∧
      (∀ᵐ p ∂kestenTreeProdMeasure (Measure.dirac 1),
        (∀ n : ℕ, kestenGenSize p n = 1) ∧
          ¬(∀ M : ℕ, ∃ᶠ n in atTop, M ≤ kestenGenSize p (2 * n + 1))) := by
  have hm : offspringMean (Measure.dirac 1) = 1 := by simp [offspringMean_def]
  have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (Measure.dirac 1) := integrable_dirac (by simp)
  have hns : natSizeBias (Measure.dirac 1) = Measure.dirac 1 := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [natSizeBias_def, Measure.weighted_apply _ _ (measurableSet_singleton k),
      lintegral_singleton]
    by_cases hk : k = 1 <;> simp [hk]
  have hstep : kestenSpineStepMeasure (Measure.dirac 1) = Measure.dirac (1, 0) := by
    refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
    rw [kestenSpineStepMeasure_def, hns, Measure.dirac_compProd_apply (measurableSet_singleton _),
      kestenSpineChoiceKernel_of_ne_zero one_ne_zero,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases ha : a = 1
    · subst ha; rw [show Prod.mk 1 ⁻¹' {(1, b)} = {b} by ext; simp,
        Measure.uniformOfFinset_apply_singleton]
      by_cases hb : b = 0 <;> simp [hb]
    · simp [show Prod.mk 1 ⁻¹' {(a, b)} = ∅ by ext; simp [Ne.symm ha], ha]
  have hkt : kestenTreeProdMeasure (Measure.dirac 1) =
      Measure.dirac (fun _ : ℕ ↦ (1, 0), fun _ : List ℕ ↦ 1) := by
    rw [kestenTreeProdMeasure_def, hstep, gwTreeMeasure_def, Measure.infinitePi_dirac,
      Measure.infinitePi_dirac, Measure.dirac_prod_dirac]
  refine ⟨hm, h2, by simp, ?_⟩
  rw [hkt, ae_dirac_iff (by
    have h1 : MeasurableSet {p : KestenOmega | ∀ n : ℕ, kestenGenSize p n = 1} := by
      rw [show {p : KestenOmega | ∀ n : ℕ, kestenGenSize p n = 1} =
          ⋂ n : ℕ, (fun p : KestenOmega ↦ kestenGenSize p n) ⁻¹' {1} by ext; simp]
      exact MeasurableSet.iInter fun n ↦ (measurable_kestenGenSize n) (measurableSet_singleton 1)
    have h2' : MeasurableSet {p : KestenOmega |
        ¬∀ M : ℕ, ∃ᶠ n in atTop, M ≤ kestenGenSize p (2 * n + 1)} := by
      rw [show {p : KestenOmega | ¬∀ M : ℕ, ∃ᶠ n in atTop, M ≤ kestenGenSize p (2 * n + 1)} =
          ⋃ M : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, (fun p : KestenOmega ↦ kestenGenSize p (2 * n + 1)) ⁻¹'
            Set.Iio M by ext; simp [Filter.frequently_atTop]]
      exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
          (measurable_kestenGenSize _) measurableSet_Iio
    exact h1.inter h2')]
  have hgen : ∀ n : ℕ, kestenGenSize (fun _ : ℕ ↦ (1, 0), fun _ : List ℕ ↦ 1) n = 1 := fun n ↦ by
    have hs0 : ∀ k : ℕ, ((1, 0) : ℕ × ℕ).2 < ((1, 0) : ℕ × ℕ).1 := fun _ ↦ by norm_num
    rw [kestenGenSize_eq_one_add_sum hs0 n]; simp
  refine ⟨hgen, fun h ↦ ?_⟩
  obtain ⟨n, _, hn⟩ := (h 2).forall_exists_of_atTop 0
  have := hgen (2 * n + 1); omega

end Witnesses

end ProbabilityTheory
