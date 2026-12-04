module

public import PaperLib.Probability.Combinatorics.StochasticBlockModel.MotifMoments
public import Mathlib.Probability.Independence.Basic

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.ConditionalProbability

/-!
# Subgraph Pullback and Disjoint-Block Conditional Independence in SBMs

This module establishes vertex-embedding pullback invariance and disjoint-block conditional
independence for symmetric stochastic block models (`PaperLib.SimpleGraph.sbmMeasure`):

1. **Subgraph pullback along vertex embeddings**: measure-preserving restriction
   `PaperLib.SimpleGraph.sbmRestrict`
   ($(z, G) \mapsto (z \circ \varphi, G.\mathrm{comap}\,\varphi)$)
   for any vertex embedding $\varphi : U \hookrightarrow V$, preserving both the unconditional
   SBM measure and the pair-conditioned measures $\mathbb{P}_{\varphi(u_1)\varphi(u_2)}$ and
   $\mathbb{P}_{\neq \varphi(u_1)\varphi(u_2)}$, together with pullback compatibility
   `PaperLib.SimpleGraph.sbmMotifSum_comp_embedding` for motif sums.
2. **Disjoint-block conditional independence**: mutual independence
   (`ProbabilityTheory.iIndepFun`) of graph observables supported on pairwise-disjoint vertex/edge
   blocks $\{i, j\} \cup J_\ell$ under fixed endpoint colors, under $\mathbb{P}_{ij}$, and under
   $\mathbb{P}_{\not ij}$, specialized in `PaperLib.SimpleGraph.iIndepFun_sbmMotifSum_same` and
   `PaperLib.SimpleGraph.iIndepFun_sbmMotifSum_ne` to disjoint-block motif counts when
   $v_1 \not\sim v_2$.

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.sbmRestrict`:
  measurable subgraph pullback map $(z, G) \mapsto (z \circ \varphi, G.\mathrm{comap}\,\varphi)$
  along a vertex embedding $\varphi : U \hookrightarrow V$.

## Main results

- `PaperLib.SimpleGraph.measurable_sbmRestrict`,
  `PaperLib.SimpleGraph.sbmMeasure_map_sbmRestrict`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_same_map_sbmRestrict`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_ne_map_sbmRestrict`,
  `PaperLib.SimpleGraph.sbmMotifSum_comp_embedding`.
- `PaperLib.SimpleGraph.iIndepFun_sbm_disjoint_blocks_pair`,
  `PaperLib.SimpleGraph.iIndepFun_sbm_disjoint_blocks_same`,
  `PaperLib.SimpleGraph.iIndepFun_sbm_disjoint_blocks_ne`,
  `PaperLib.SimpleGraph.iIndepFun_sbmMotifSum_same`,
  `PaperLib.SimpleGraph.iIndepFun_sbmMotifSum_ne`.

## References

- E. Abbe, *Community Detection and Stochastic Block Models*, Foundations and Trends in
  Communications and Information Theory 14 (2018), Now Publishers,
  doi:10.1561/9781680834772.
- S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, Wiley, 2000,
  doi:10.1002/9781118032718.
- B. Karrer and M. E. J. Newman, *Stochastic blockmodels and community structure in networks*,
  Physical Review E 83 (2011), 016107, doi:10.1103/physreve.83.016107.
- P. Erdős and A. Rényi, *On the evolution of random graphs*, in *The Structure and Dynamics of
  Networks*, Princeton University Press, 2011, 38–82, doi:10.1515/9781400841356.38.
- E. Mossel, J. Neeman, and A. Sly, *Reconstruction and estimation in the planted partition model*,
  Probability Theory and Related Fields 162 (2014), 431–461, doi:10.1007/s00440-014-0576-6.
- J. Lei and A. Rinaldo, *Consistency of spectral clustering in stochastic block models*,
  The Annals of Statistics 43 (2015), 215–237, doi:10.1214/14-aos1274.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset Function ProbabilityTheory

private lemma filter_nonDiag_mem_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [Fintype G.edgeSet] :
    (nonDiagSym2Finset V).filter (· ∈ G.edgeSet) = G.edgeFinset := by
  ext e
  simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩

/-! ### 4. Subgraph pullback and disjoint-block conditional independence -/

section PullbackAndIndependence

/-- Restriction map `(z, G) ↦ (z ∘ φ, G.comap φ)` along a vertex embedding `φ : U ↪ V`. -/
@[expose]
def sbmRestrict {U V κ : Type*} (φ : U ↪ V) (x : (V → κ) × SimpleGraph V) :
    (U → κ) × SimpleGraph U :=
  (x.1 ∘ φ, x.2.comap φ)

/-- `sbmRestrict φ` is measurable with respect to the product discrete σ-algebras. -/
theorem measurable_sbmRestrict {U V κ : Type*} [MeasurableSpace κ] (φ : U ↪ V) :
    Measurable (sbmRestrict (κ := κ) φ) := by
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun u ↦ (measurable_pi_apply (φ u)).comp measurable_fst
  · exact (_root_.SimpleGraph.measurable_comap φ).comp measurable_snd

private noncomputable def restrictLabelFiberEquiv
    {U V κ : Type*} [Fintype U] [DecidableEq V]
    (φ : U ↪ V) (zU : U → κ) :
    {zV : V → κ // zV ∘ φ = zU} ≃ (({v : V | v ∉ Set.range φ} : Set V) → κ) where
  toFun zV v := zV.1 v.1
  invFun f := ⟨fun v ↦
      if hv : ∃ u : U, φ u = v then zU (Classical.choose hv) else f ⟨v, hv⟩,
    funext fun u ↦ by
      dsimp only [Function.comp_apply]
      split_ifs with hex
      · exact congrArg zU (φ.injective (Classical.choose_spec hex))
      · exact (hex ⟨u, rfl⟩).elim⟩
  left_inv zV := Subtype.ext <| funext fun v ↦ by
    dsimp only
    split_ifs with hv
    · have hspec := Classical.choose_spec hv
      exact (congrFun zV.2 (Classical.choose hv)).symm.trans (congrArg zV.1 hspec)
    · rfl
  right_inv f := funext fun ⟨v, hv⟩ ↦ by
    dsimp only
    split_ifs with h
    · exact (hv h).elim
    · rfl

private lemma card_restrictLabelFiber
    {U V κ : Type*} [Fintype U] [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (φ : U ↪ V) (zU : U → κ) :
    (Finset.univ.filter (fun zV : V → κ ↦ zV ∘ φ = zU)).card =
      Fintype.card κ ^ (Fintype.card V - Fintype.card U) := by
  classical
  have heq : (Finset.univ.filter (fun zV : V → κ ↦ zV ∘ φ = zU)).card =
      Fintype.card {zV : V → κ // zV ∘ φ = zU} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
      fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [heq, Fintype.card_congr (restrictLabelFiberEquiv φ zU), Fintype.card_fun]
  congr 1
  have hset : ({v : V | v ∉ Set.range φ} : Set V).toFinset =
      Finset.univ \ Finset.univ.image φ := by ext v; simp
  have hsub : Finset.univ.image φ ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  rw [← Set.toFinset_card, hset, Finset.card_sdiff_of_subset hsub, Finset.card_univ,
    Finset.card_image_of_injective _ φ.injective, Finset.card_univ]

private lemma inhomogeneousRandomMeasure_map_comap
    {U V : Type*} [Fintype U] [Fintype V]
    (φ : U ↪ V) (ρ : Sym2 V → unitInterval) (GU : SimpleGraph U) :
    (inhomogeneousRandomMeasure V ρ).real {GV : SimpleGraph V | GV.comap φ = GU} =
      inhomogeneousWeight (ρ ∘ Sym2.map φ) GU := by
  classical
  let A : Finset (Sym2 V) := GU.edgeFinset.image (Sym2.map φ)
  let B : Finset (Sym2 V) := (nonDiagSym2Finset U \ GU.edgeFinset).image (Sym2.map φ)
  have hA : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | _ u₁ u₂ =>
    simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using
      φ.injective.ne (GU.ne_of_adj (mem_edgeFinset.mp he₀))
  have hB : ∀ e ∈ B, ¬ e.IsDiag := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | _ u₁ u₂ =>
    have hnd : ¬ s(u₁, u₂).IsDiag := mem_nonDiagSym2Finset_iff.mp (Finset.mem_sdiff.mp he₀).1
    simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using
      φ.injective.ne (Sym2.mk_isDiag_iff.not.mp hnd)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp heA
    obtain ⟨e₂, he₂, hEq⟩ := Finset.mem_image.mp heB
    have h12 : e₂ = e₁ := Sym2.map.injective φ.injective hEq
    exact (Finset.mem_sdiff.mp he₂).2 (h12 ▸ he₁)
  have hset : {GV : SimpleGraph V | GV.comap φ = GU} =
      {GV : SimpleGraph V | (∀ e ∈ A, e ∈ GV.edgeSet) ∧ (∀ e ∈ B, e ∉ GV.edgeSet)} := by
    ext GV
    simp only [Set.mem_ofPred_eq, A, B, Finset.forall_mem_image, Finset.mem_sdiff,
      mem_nonDiagSym2Finset_iff, mem_edgeFinset]
    constructor
    · rintro rfl
      refine ⟨fun e he ↦ ?_, fun e ⟨_, hnot⟩ he ↦ hnot ?_⟩
      · induction e using Sym2.ind with | _ u₁ u₂ => simpa using he
      · induction e using Sym2.ind with | _ u₁ u₂ => simpa using he
    · rintro ⟨hin, hout⟩
      ext u₁ u₂
      by_cases hu : u₁ = u₂
      · subst hu; simp
      · have hnd : ¬ s(u₁, u₂).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hu
        by_cases hadj : GU.Adj u₁ u₂
        · have hmem := @hin s(u₁, u₂) hadj
          simpa [hadj] using hmem
        · have hmem := @hout s(u₁, u₂) ⟨hnd, hadj⟩
          simpa [hadj] using hmem
  rw [hset, measureReal_def, inhomogeneousRandomMeasure_cylinder ρ hA hB hdisj,
    ENNReal.toReal_ofReal (mul_nonneg
      (Finset.prod_nonneg fun e _ ↦ (ρ e).2.1)
      (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (ρ e).2.2)),
    inhomogeneousWeight_def]
  dsimp only [Function.comp_apply]
  have hpart := Finset.prod_filter_mul_prod_filter_not (nonDiagSym2Finset U) (· ∈ GU.edgeSet)
    (fun e ↦ if e ∈ GU.edgeSet then (ρ (Sym2.map φ e) : ℝ) else 1 - (ρ (Sym2.map φ e) : ℝ))
  rw [← hpart]
  have hf1 : (nonDiagSym2Finset U).filter (· ∈ GU.edgeSet) = GU.edgeFinset :=
    filter_nonDiag_mem_edgeSet GU
  have hf2 : (nonDiagSym2Finset U).filter (· ∉ GU.edgeSet) =
      nonDiagSym2Finset U \ GU.edgeFinset := by
    ext e; simp [mem_edgeFinset]
  rw [hf1, hf2, Finset.prod_image (Sym2.map.injective φ.injective).injOn,
    Finset.prod_image (Sym2.map.injective φ.injective).injOn]
  congr 1
  · exact Finset.prod_congr rfl fun e he ↦ by simp [mem_edgeFinset.mp he]
  · exact Finset.prod_congr rfl fun e he ↦ by
      have hn : e ∉ GU.edgeSet := fun h ↦ (Finset.mem_sdiff.mp he).2 (mem_edgeFinset.mpr h)
      simp [hn]

/-- Pushing `sbmMeasure V κ p q` forward along `sbmRestrict φ` for any vertex embedding
`φ : U ↪ V` yields `sbmMeasure U κ p q` whenever `κ` is nonempty. -/
theorem sbmMeasure_map_sbmRestrict {U V κ : Type*} [Fintype U] [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (φ : U ↪ V) (p q : unitInterval) :
    (sbmMeasure V κ p q).map (sbmRestrict φ) = sbmMeasure U κ p q := by
  classical
  refine Measure.ext_of_singleton fun y ↦ ?_
  rcases y with ⟨zU, GU⟩
  have hm_sing : MeasurableSet ({(zU, GU)} : Set ((U → κ) × SimpleGraph U)) :=
    measurableSet_singleton _
  have hpre : sbmRestrict φ ⁻¹' {(zU, GU)} =
      {x : (V → κ) × SimpleGraph V | x.1 ∘ φ = zU ∧ x.2.comap φ = GU} := by
    ext x; simp [sbmRestrict, Prod.ext_iff]
  rw [Measure.map_apply (measurable_sbmRestrict φ) hm_sing, hpre, sbmMeasure_singleton]
  have hreal : ((sbmMeasure V κ p q).real
      {x : (V → κ) × SimpleGraph V | x.1 ∘ φ = zU ∧ x.2.comap φ = GU}) =
      sbmWeight p q zU GU := by
    rw [measureReal_def, sbmMeasure_apply, Fintype.sum_prod_type]
    have hterm : ∀ zV : V → κ,
        (∑ GV : SimpleGraph V,
            {x : (V → κ) × SimpleGraph V | x.1 ∘ φ = zU ∧ x.2.comap φ = GU}.indicator
              (fun x ↦ ENNReal.ofReal (sbmWeight p q x.1 x.2)) (zV, GV)).toReal =
          if zV ∘ φ = zU then
            ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ *
              inhomogeneousWeight (sbmEdgeProb p q zU) GU
          else 0 := by
      intro zV
      by_cases hz : zV ∘ φ = zU
      · split_ifs
        have hind : ∀ GV : SimpleGraph V,
            {x : (V → κ) × SimpleGraph V | x.1 ∘ φ = zU ∧ x.2.comap φ = GU}.indicator
              (fun x ↦ ENNReal.ofReal (sbmWeight p q x.1 x.2)) (zV, GV) =
            ENNReal.ofReal (((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹) *
              ({GV : SimpleGraph V | GV.comap φ = GU}.indicator
                (fun GV ↦ ENNReal.ofReal (inhomogeneousWeight (sbmEdgeProb p q zV) GV)) GV) := by
          intro GV
          by_cases hG : GV.comap φ = GU
          · have hx : (zV, GV) ∈
                {x : (V → κ) × SimpleGraph V | x.1 ∘ φ = zU ∧ x.2.comap φ = GU} := ⟨hz, hG⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hG, sbmWeight_def,
              ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))]
          · have hx : (zV, GV) ∉
                {x : (V → κ) × SimpleGraph V | x.1 ∘ φ = zU ∧ x.2.comap φ = GU} :=
              fun h ↦ hG h.2
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hG, mul_zero]
        simp_rw [hind, ← Finset.mul_sum, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))]
        congr 1
        have hmeas := inhomogeneousRandomMeasure_map_comap φ (sbmEdgeProb p q zV) GU
        rw [measureReal_def, inhomogeneousRandomMeasure_apply] at hmeas
        refine (congrArg ENNReal.toReal (Finset.sum_congr rfl fun _ _ ↦ rfl)).trans (hmeas.trans ?_)
        congr 1
        ext e
        induction e using Sym2.ind with | _ u₁ u₂ =>
        have h1 : zV (φ u₁) = zU u₁ := congrFun hz u₁
        have h2 : zV (φ u₂) = zU u₂ := congrFun hz u₂
        simp [sbmEdgeProb_mk, h1, h2]
      · split_ifs
        have hzero : ∀ GV ∈ (Finset.univ : Finset (SimpleGraph V)),
            {x : (V → κ) × SimpleGraph V | x.1 ∘ φ = zU ∧ x.2.comap φ = GU}.indicator
              (fun x ↦ ENNReal.ofReal (sbmWeight p q x.1 x.2)) (zV, GV) = 0 := fun GV _ ↦ by
          rw [Set.indicator_of_notMem
            (fun (h : (zV, GV) ∈ {x : (V → κ) × SimpleGraph V |
              x.1 ∘ φ = zU ∧ x.2.comap φ = GU}) ↦ hz h.1)]
        rw [Finset.sum_eq_zero hzero, ENNReal.toReal_zero]
    rw [ENNReal.toReal_sum (fun zV _ ↦ ENNReal.sum_ne_top.mpr fun GV _ ↦ by
      simp only [Set.indicator_apply]
      split_ifs
      · exact ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top)]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_restrictLabelFiber φ zU, Nat.cast_pow, sbmWeight_def]
    have hUV : Fintype.card U ≤ Fintype.card V := Fintype.card_le_of_injective φ φ.injective
    have hk_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hpow : (Fintype.card κ : ℝ) ^ (Fintype.card V - Fintype.card U) *
        ((Fintype.card κ : ℝ)⁻¹) ^ Fintype.card V =
        ((Fintype.card κ : ℝ)⁻¹) ^ Fintype.card U := by
      nth_rw 2 [← Nat.sub_add_cancel hUV]
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hk_ne, one_pow, one_mul]
    simp only [← inv_pow]
    rw [← mul_assoc, hpow]
  have hfin : sbmMeasure V κ p q
      {x : (V → κ) × SimpleGraph V | x.1 ∘ φ = zU ∧ x.2.comap φ = GU} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hreal]

/-- Pushing the same-community conditional law
`(sbmMeasure V κ p q)[|{x | x.1 (φ u₁) = x.1 (φ u₂)}]` forward along `sbmRestrict φ` gives
`(sbmMeasure U κ p q)[|{y | y.1 u₁ = y.1 u₂}]`. -/
theorem sbmMeasure_cond_same_map_sbmRestrict {U V κ : Type*} [Fintype U] [Fintype V]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (φ : U ↪ V) (p q : unitInterval) (u₁ u₂ : U) :
    ((sbmMeasure V κ p q)[|{x | x.1 (φ u₁) = x.1 (φ u₂)}]).map (sbmRestrict φ) =
      (sbmMeasure U κ p q)[|{y | y.1 u₁ = y.1 u₂}] := by
  let t : Set ((U → κ) × SimpleGraph U) := {y | y.1 u₁ = y.1 u₂}
  have ht : MeasurableSet t := (Set.toFinite t).measurableSet
  have hpre : sbmRestrict φ ⁻¹' t = {x : (V → κ) × SimpleGraph V | x.1 (φ u₁) = x.1 (φ u₂)} := by
    ext x; simp [t, sbmRestrict]
  have hmp : MeasurePreserving (sbmRestrict (κ := κ) φ) (sbmMeasure V κ p q) (sbmMeasure U κ p q) :=
    ⟨measurable_sbmRestrict φ, sbmMeasure_map_sbmRestrict φ p q⟩
  have hscale : ∀ A, MeasurableSet A →
      sbmMeasure V κ p q (sbmRestrict φ ⁻¹' A) = 1 * sbmMeasure U κ p q A := fun A hA ↦ by
    rw [one_mul]
    exact hmp.measure_preimage hA.nullMeasurableSet
  have hcond := map_cond_preimage (measurable_sbmRestrict (κ := κ) φ)
    one_ne_zero ENNReal.one_ne_top hscale ht
  rw [hpre] at hcond
  exact hcond

/-- Pushing the distinct-community conditional law
`(sbmMeasure V κ p q)[|{x | x.1 (φ u₁) ≠ x.1 (φ u₂)}]` forward along `sbmRestrict φ` gives
`(sbmMeasure U κ p q)[|{y | y.1 u₁ ≠ y.1 u₂}]`. -/
theorem sbmMeasure_cond_ne_map_sbmRestrict {U V κ : Type*} [Fintype U] [Fintype V]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (φ : U ↪ V) (p q : unitInterval) (u₁ u₂ : U) :
    ((sbmMeasure V κ p q)[|{x | x.1 (φ u₁) ≠ x.1 (φ u₂)}]).map (sbmRestrict φ) =
      (sbmMeasure U κ p q)[|{y | y.1 u₁ ≠ y.1 u₂}] := by
  let t : Set ((U → κ) × SimpleGraph U) := {y | y.1 u₁ ≠ y.1 u₂}
  have ht : MeasurableSet t := (Set.toFinite t).measurableSet
  have hpre : sbmRestrict φ ⁻¹' t = {x : (V → κ) × SimpleGraph V | x.1 (φ u₁) ≠ x.1 (φ u₂)} := by
    ext x; simp [t, sbmRestrict]
  have hmp : MeasurePreserving (sbmRestrict (κ := κ) φ) (sbmMeasure V κ p q) (sbmMeasure U κ p q) :=
    ⟨measurable_sbmRestrict φ, sbmMeasure_map_sbmRestrict φ p q⟩
  have hscale : ∀ A, MeasurableSet A →
      sbmMeasure V κ p q (sbmRestrict φ ⁻¹' A) = 1 * sbmMeasure U κ p q A := fun A hA ↦ by
    rw [one_mul]
    exact hmp.measure_preimage hA.nullMeasurableSet
  have hcond := map_cond_preimage (measurable_sbmRestrict (κ := κ) φ)
    one_ne_zero ENNReal.one_ne_top hscale ht
  rw [hpre] at hcond
  exact hcond

/-- Pullback compatibility of `sbmMotifSum`: summing over `S.image (φ ∘ ·)` on `G : SimpleGraph V`
coincides with summing over `S` on `G.comap φ`. -/
theorem sbmMotifSum_comp_embedding {W U V : Type*} [Fintype W]
    [DecidableEq V]
    (H : SimpleGraph W) [DecidableRel H.Adj] (q : unitInterval) (φ : U ↪ V) (S : Finset (W → U))
    (G : SimpleGraph V) :
    sbmMotifSum H q (S.image (fun π ↦ φ ∘ π)) G = sbmMotifSum H q S (G.comap φ) := by
  classical
  have hinj : Function.Injective (fun π : W → U ↦ (φ ∘ π : W → V)) :=
    fun π₁ π₂ h ↦ funext fun w ↦ φ.injective (congrFun h w)
  rw [sbmMotifSum_def, sbmMotifSum_def, Finset.sum_image hinj.injOn]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [sbmMotifProd_def, sbmMotifProd_def]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ w₁ w₂ =>
  have hmem : s(φ (π w₁), φ (π w₂)) ∈ G.edgeSet ↔ s(π w₁, π w₂) ∈ (G.comap φ).edgeSet := by
    simp
  by_cases h : s(π w₁, π w₂) ∈ (G.comap φ).edgeSet
  · rw [Sym2.map_mk, Function.comp_apply, Function.comp_apply,
      sbmCenteredEdge_of_mem q (hmem.mpr h), Sym2.map_mk, sbmCenteredEdge_of_mem q h]
  · rw [Sym2.map_mk, Function.comp_apply, Function.comp_apply,
      sbmCenteredEdge_of_notMem q (fun hm ↦ h (hmem.mp hm)), Sym2.map_mk,
      sbmCenteredEdge_of_notMem q h]

private lemma observable_eq_sum_powerset
    {V : Type*} [DecidableEq V] (E₀ : Finset (Sym2 V))
    (hEnd : ∀ e ∈ E₀, ¬ e.IsDiag) (h : SimpleGraph V → ℝ)
    (hdep : ∀ G₁ G₂, (∀ e ∈ E₀, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → h G₁ = h G₂)
    (G : SimpleGraph V) :
    h G = ∑ U ∈ E₀.powerset,
      h (fromEdgeSet (U : Set (Sym2 V))) *
        (∏ e ∈ U, G.edgeSet.indicator (fun _ ↦ (1 : ℝ)) e) *
        (∏ e ∈ E₀ \ U, (G.edgeSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) e) := by
  classical
  let UG : Finset (Sym2 V) := E₀.filter (· ∈ G.edgeSet)
  have hUG_mem : UG ∈ E₀.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.sum_eq_single UG]
  · have hprod1 : (∏ e ∈ UG, G.edgeSet.indicator (fun _ ↦ (1 : ℝ)) e) = 1 :=
      Finset.prod_eq_one fun e he ↦ Set.indicator_of_mem (Finset.mem_filter.mp he).2 _
    have hprod2 : (∏ e ∈ E₀ \ UG, (G.edgeSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) e) = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        have hn : e ∉ G.edgeSet := fun hm ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, hm⟩)
        exact Set.indicator_of_mem (Set.mem_compl hn) _
    rw [hprod1, hprod2, mul_one, mul_one]
    refine hdep G (fromEdgeSet (UG : Set (Sym2 V))) fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (hEnd s(u, v) he)
    simp [UG, he, huv]
  · intro U hU hne
    have hdiff : ¬ (∀ e ∈ E₀, (e ∈ U ↔ e ∈ G.edgeSet)) := by
      intro hall
      apply hne
      ext e
      simp only [UG, Finset.mem_filter]
      exact ⟨fun heU ↦ ⟨Finset.mem_powerset.mp hU heU,
          (hall e (Finset.mem_powerset.mp hU heU)).mp heU⟩,
        fun ⟨heE, heG⟩ ↦ (hall e heE).mpr heG⟩
    push Not at hdiff
    obtain ⟨e, heE, hiff⟩ := hdiff
    rcases hiff with ⟨heU, hnG⟩ | ⟨heU, hmG⟩
    · rw [Finset.prod_eq_zero heU (Set.indicator_of_notMem hnG _), mul_zero, zero_mul]
    · have hes : e ∈ E₀ \ U := Finset.mem_sdiff.mpr ⟨heE, heU⟩
      have hnc : e ∉ (G.edgeSet)ᶜ := Set.notMem_compl_iff.mpr hmG
      rw [Finset.prod_eq_zero hes (Set.indicator_of_notMem hnc _), mul_zero]
  · intro h'; exact (h' hUG_mem).elim

private lemma integral_cyl_inhomogeneous
    {V : Type*} [Fintype V] (ρ : Sym2 V → unitInterval)
    (A B : Finset (Sym2 V)) (hAnd : ∀ e ∈ A, ¬ e.IsDiag) (hBnd : ∀ e ∈ B, ¬ e.IsDiag)
    (hAB : Disjoint A B) :
    ∫ G, ((∏ e ∈ A, G.edgeSet.indicator (fun _ ↦ (1 : ℝ)) e) *
        (∏ e ∈ B, (G.edgeSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) e))
      ∂(inhomogeneousRandomMeasure V ρ) =
      (∏ e ∈ A, (ρ e : ℝ)) * (∏ e ∈ B, (1 - (ρ e : ℝ))) := by
  classical
  have hind : ∀ G : SimpleGraph V,
      (∏ e ∈ A, G.edgeSet.indicator (fun _ ↦ (1 : ℝ)) e) *
        (∏ e ∈ B, (G.edgeSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) e) =
      ({G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)}).indicator
        (fun _ ↦ (1 : ℝ)) G := by
    intro G
    by_cases hG : (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)
    · rw [Set.indicator_of_mem hG,
        Finset.prod_eq_one fun e he ↦ Set.indicator_of_mem (hG.1 e he) _,
        Finset.prod_eq_one fun e he ↦ Set.indicator_of_mem (Set.mem_compl (hG.2 e he)) _, mul_one]
    · rw [Set.indicator_of_notMem hG]
      push Not at hG
      by_cases hA_all : ∀ e ∈ A, e ∈ G.edgeSet
      · obtain ⟨e, heB, heG⟩ := hG hA_all
        have hnc : e ∉ (G.edgeSet)ᶜ := Set.notMem_compl_iff.mpr heG
        rw [Finset.prod_eq_zero heB (Set.indicator_of_notMem hnc _), mul_zero]
      · push Not at hA_all
        obtain ⟨e, heA, heG⟩ := hA_all
        rw [Finset.prod_eq_zero heA (Set.indicator_of_notMem heG _), zero_mul]
  simp_rw [hind, integral_indicator (Set.toFinite _).measurableSet, setIntegral_const,
    Measure.real, smul_eq_mul, mul_one,
    inhomogeneousRandomMeasure_cylinder ρ hAnd hBnd hAB,
    ENNReal.toReal_ofReal (mul_nonneg
      (Finset.prod_nonneg fun e _ ↦ (ρ e).2.1)
      (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (ρ e).2.2))]

private lemma integral_prod_disjoint_edgeSet_inhomogeneous
    {V : Type*} [Fintype V] (ρ : Sym2 V → unitInterval)
    {Λ : ℕ} (E : Fin Λ → Finset (Sym2 V))
    (hEnd : ∀ ℓ, ∀ e ∈ E ℓ, ¬ e.IsDiag) (hEdisj : Pairwise (Disjoint on E))
    (h : Fin Λ → SimpleGraph V → ℝ)
    (hdep : ∀ ℓ G₁ G₂, (∀ e ∈ E ℓ, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → h ℓ G₁ = h ℓ G₂)
    (S : Finset (Fin Λ)) :
    ∫ G, (∏ ℓ ∈ S, h ℓ G) ∂(inhomogeneousRandomMeasure V ρ) =
      ∏ ℓ ∈ S, ∫ G, h ℓ G ∂(inhomogeneousRandomMeasure V ρ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [integral_const, probReal_univ]
  | @insert ℓ₀ S' hℓ₀ ih =>
    simp_rw [Finset.prod_insert hℓ₀]
    let E' : Finset (Sym2 V) := S'.biUnion E
    have hdisj0 : Disjoint (E ℓ₀) E' := by
      rw [Finset.disjoint_biUnion_right]
      intro ℓ hℓ
      exact hEdisj (fun h ↦ hℓ₀ (h.symm ▸ hℓ))
    have hE'nd : ∀ e ∈ E', ¬ e.IsDiag := by
      intro e he
      obtain ⟨ℓ, _, heℓ⟩ := Finset.mem_biUnion.mp he
      exact hEnd ℓ e heℓ
    have hdep' : ∀ G₁ G₂, (∀ e ∈ E', (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) →
        (∏ ℓ ∈ S', h ℓ G₁) = ∏ ℓ ∈ S', h ℓ G₂ := fun G₁ G₂ hall ↦
      Finset.prod_congr rfl fun ℓ hℓ ↦
        hdep ℓ G₁ G₂ fun e he ↦ hall e (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, he⟩)
    let coeff0 : Finset (Sym2 V) → ℝ := fun U ↦ h ℓ₀ (fromEdgeSet (U : Set (Sym2 V)))
    let coeff' : Finset (Sym2 V) → ℝ := fun U ↦ ∏ ℓ ∈ S', h ℓ (fromEdgeSet (U : Set (Sym2 V)))
    have h0_eval : ∫ G, h ℓ₀ G ∂(inhomogeneousRandomMeasure V ρ) =
        ∑ U ∈ (E ℓ₀).powerset,
          coeff0 U * ((∏ e ∈ U, (ρ e : ℝ)) * (∏ e ∈ E ℓ₀ \ U, (1 - (ρ e : ℝ)))) := by
      rw [funext fun G ↦ observable_eq_sum_powerset (E ℓ₀) (hEnd ℓ₀) (h ℓ₀) (hdep ℓ₀) G]
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hU_sub : U ⊆ E ℓ₀ := Finset.mem_powerset.mp hU
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_cyl_inhomogeneous ρ U (E ℓ₀ \ U)
        (fun e he ↦ hEnd ℓ₀ e (hU_sub he))
        (fun e he ↦ hEnd ℓ₀ e (Finset.mem_sdiff.mp he).1) Finset.sdiff_disjoint.symm]
    have h'_eval : ∫ G, (∏ ℓ ∈ S', h ℓ G) ∂(inhomogeneousRandomMeasure V ρ) =
        ∑ U ∈ E'.powerset,
          coeff' U * ((∏ e ∈ U, (ρ e : ℝ)) * (∏ e ∈ E' \ U, (1 - (ρ e : ℝ)))) := by
      rw [funext fun G ↦ observable_eq_sum_powerset E' hE'nd (fun G ↦ ∏ ℓ ∈ S', h ℓ G) hdep' G]
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hU_sub : U ⊆ E' := Finset.mem_powerset.mp hU
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_cyl_inhomogeneous ρ U (E' \ U)
        (fun e he ↦ hE'nd e (hU_sub he))
        (fun e he ↦ hE'nd e (Finset.mem_sdiff.mp he).1) Finset.sdiff_disjoint.symm]
    have hboth_eval : ∫ G, h ℓ₀ G * (∏ ℓ ∈ S', h ℓ G) ∂(inhomogeneousRandomMeasure V ρ) =
        ∑ U₁ ∈ (E ℓ₀).powerset, ∑ U₂ ∈ E'.powerset,
          (coeff0 U₁ * coeff' U₂) *
            (((∏ e ∈ U₁, (ρ e : ℝ)) * (∏ e ∈ E ℓ₀ \ U₁, (1 - (ρ e : ℝ)))) *
              ((∏ e ∈ U₂, (ρ e : ℝ)) * (∏ e ∈ E' \ U₂, (1 - (ρ e : ℝ))))) := by
      have hexp : ∀ G : SimpleGraph V,
          h ℓ₀ G * (∏ ℓ ∈ S', h ℓ G) =
            ∑ U₁ ∈ (E ℓ₀).powerset, ∑ U₂ ∈ E'.powerset,
              (coeff0 U₁ * coeff' U₂) *
                ((∏ e ∈ U₁ ∪ U₂, G.edgeSet.indicator (fun _ ↦ (1 : ℝ)) e) *
                  (∏ e ∈ (E ℓ₀ \ U₁) ∪ (E' \ U₂), (G.edgeSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) e)) := by
        intro G
        rw [observable_eq_sum_powerset (E ℓ₀) (hEnd ℓ₀) (h ℓ₀) (hdep ℓ₀) G,
          observable_eq_sum_powerset E' hE'nd (fun G ↦ ∏ ℓ ∈ S', h ℓ G) hdep' G,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun U₁ hU₁ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U₂ hU₂ ↦ ?_
        have hdU : Disjoint U₁ U₂ :=
          hdisj0.mono (Finset.mem_powerset.mp hU₁) (Finset.mem_powerset.mp hU₂)
        have hdS : Disjoint (E ℓ₀ \ U₁) (E' \ U₂) :=
          hdisj0.mono Finset.sdiff_subset Finset.sdiff_subset
        rw [Finset.prod_union hdU, Finset.prod_union hdS]
        ring
      simp_rw [hexp]
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun U₁ hU₁ ↦ ?_
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun U₂ hU₂ ↦ ?_
      have hU₁_sub : U₁ ⊆ E ℓ₀ := Finset.mem_powerset.mp hU₁
      have hU₂_sub : U₂ ⊆ E' := Finset.mem_powerset.mp hU₂
      have hdU : Disjoint U₁ U₂ := hdisj0.mono hU₁_sub hU₂_sub
      have hdS : Disjoint (E ℓ₀ \ U₁) (E' \ U₂) :=
        hdisj0.mono Finset.sdiff_subset Finset.sdiff_subset
      have hdUS : Disjoint (U₁ ∪ U₂) ((E ℓ₀ \ U₁) ∪ (E' \ U₂)) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        refine ⟨⟨Finset.sdiff_disjoint.symm, hdisj0.mono hU₁_sub Finset.sdiff_subset⟩,
          ⟨hdisj0.symm.mono hU₂_sub Finset.sdiff_subset, Finset.sdiff_disjoint.symm⟩⟩
      rw [mul_assoc, integral_const_mul]
      rw [integral_cyl_inhomogeneous ρ (U₁ ∪ U₂) ((E ℓ₀ \ U₁) ∪ (E' \ U₂))
        (fun e he ↦ by
          rcases Finset.mem_union.mp he with he1 | he2
          · exact hEnd ℓ₀ e (hU₁_sub he1)
          · exact hE'nd e (hU₂_sub he2))
        (fun e he ↦ by
          rcases Finset.mem_union.mp he with he1 | he2
          · exact hEnd ℓ₀ e (Finset.mem_sdiff.mp he1).1
          · exact hE'nd e (Finset.mem_sdiff.mp he2).1)
        hdUS, Finset.prod_union hdU, Finset.prod_union hdS]
      ring
    rw [hboth_eval, h0_eval, ← ih, h'_eval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U₂ _ ↦ ?_
    ring

private noncomputable def splitBlockLabelEquiv
    {V κ : Type*} [DecidableEq V] {i j : V} {c₁ c₂ : κ}
    (J₀ : Finset V) (hi : i ∉ J₀) (hj : j ∉ J₀) (z₀ : {z : V → κ // z i = c₁ ∧ z j = c₂}) :
    {z : V → κ // z i = c₁ ∧ z j = c₂} ≃
      (J₀ → κ) × {w : V → κ // w i = c₁ ∧ w j = c₂ ∧ ∀ v ∈ J₀, w v = z₀.1 v} where
  toFun z :=
    (fun u ↦ z.1 u.1,
      ⟨fun v ↦ if v ∈ J₀ then z₀.1 v else z.1 v,
        by simp [hi, z.2.1], by simp [hj, z.2.2], fun v hv ↦ by simp [hv]⟩)
  invFun p :=
    ⟨fun v ↦ if hv : v ∈ J₀ then p.1 ⟨v, hv⟩ else p.2.1 v,
      by simp [hi, p.2.2.1], by simp [hj, p.2.2.2.1]⟩
  left_inv z := Subtype.ext <| funext fun v ↦ by
    by_cases hv : v ∈ J₀
    · simp [hv]
    · simp [hv]
  right_inv p := Prod.ext
    (funext fun ⟨v, hv⟩ ↦ by simp [hv])
    (Subtype.ext <| funext fun v ↦ by
      by_cases hv : v ∈ J₀
      · simp [hv, p.2.2.2.2 v hv]
      · simp [hv])

private lemma sum_prod_disjoint_label_blocks
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    {i j : V} {c₁ c₂ : κ}
    (hz_ne : (Finset.univ.filter (fun z : V → κ ↦ z i = c₁ ∧ z j = c₂)).Nonempty)
    {Λ : ℕ} (J : Fin Λ → Finset V)
    (hJdisj : Pairwise (Disjoint on J)) (hJij : ∀ ℓ, i ∉ J ℓ ∧ j ∉ J ℓ)
    (g : Fin Λ → (V → κ) → ℝ)
    (hg : ∀ ℓ, ∀ z₁ ∈ Finset.univ.filter (fun z : V → κ ↦ z i = c₁ ∧ z j = c₂),
      ∀ z₂ ∈ Finset.univ.filter (fun z : V → κ ↦ z i = c₁ ∧ z j = c₂),
      (∀ v ∈ J ℓ, z₁ v = z₂ v) → g ℓ z₁ = g ℓ z₂)
    (S : Finset (Fin Λ)) :
    let Z : Finset (V → κ) := Finset.univ.filter (fun z : V → κ ↦ z i = c₁ ∧ z j = c₂)
    (Z.card : ℝ)⁻¹ * ∑ z ∈ Z, (∏ ℓ ∈ S, g ℓ z) =
      ∏ ℓ ∈ S, ((Z.card : ℝ)⁻¹ * ∑ z ∈ Z, g ℓ z) := by
  classical
  intro Z
  have hZpos : (Z.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos hz_ne).ne'
  obtain ⟨z₀_raw, hz₀_mem⟩ := hz_ne
  let z₀ : {z : V → κ // z i = c₁ ∧ z j = c₂} :=
    ⟨z₀_raw, (Finset.mem_filter.mp hz₀_mem).2⟩
  induction S using Finset.induction_on with
  | empty =>
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hZpos]
  | @insert ℓ₀ S' hℓ₀ ih =>
    simp_rw [Finset.prod_insert hℓ₀]
    rw [← ih]
    let e := splitBlockLabelEquiv (J ℓ₀) (hJij ℓ₀).1 (hJij ℓ₀).2 z₀
    let W := {w : V → κ // w i = c₁ ∧ w j = c₂ ∧ ∀ v ∈ J ℓ₀, w v = z₀.1 v}
    have hsum_Z : ∀ φ : (V → κ) → ℝ,
        ∑ z ∈ Z, φ z = ∑ u : J ℓ₀ → κ, ∑ w : W, φ (e.symm (u, w)).1 := fun φ ↦ by
      have hprod : (∑ u : J ℓ₀ → κ, ∑ w : W, φ (e.symm (u, w)).1) =
          ∑ p : (J ℓ₀ → κ) × W, φ (e.symm p).1 :=
        (Fintype.sum_prod_type (fun p : (J ℓ₀ → κ) × W ↦ φ (e.symm p).1)).symm
      rw [hprod, ← Finset.sum_coe_sort Z]
      refine (Fintype.sum_equiv ⟨fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
        fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩,
        fun z ↦ Subtype.ext rfl, fun z ↦ Subtype.ext rfl⟩
        (fun z : Z ↦ φ z.1) (fun z : {z : V → κ // z i = c₁ ∧ z j = c₂} ↦ φ z.1)
        (fun _ ↦ rfl)).trans ?_
      exact Fintype.sum_equiv e (fun z : {z : V → κ // z i = c₁ ∧ z j = c₂} ↦ φ z.1)
        (fun p : (J ℓ₀ → κ) × W ↦ φ (e.symm p).1) (fun z ↦ by simp)
    let G0 : (J ℓ₀ → κ) → ℝ := fun u ↦
      g ℓ₀ (fun v ↦ if hv : v ∈ J ℓ₀ then u ⟨v, hv⟩ else z₀.1 v)
    let G' : W → ℝ := fun w ↦ ∏ ℓ ∈ S', g ℓ w.1
    have hmem_symm : ∀ (u : J ℓ₀ → κ) (w : W), (e.symm (u, w)).1 ∈ Z := fun u w ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm (u, w)).2⟩
    have hmem_u : ∀ (u : J ℓ₀ → κ),
        (fun v ↦ if hv : v ∈ J ℓ₀ then u ⟨v, hv⟩ else z₀.1 v) ∈ Z := fun u ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [(hJij ℓ₀).1, z₀.2.1], by simp [(hJij ℓ₀).2, z₀.2.2]⟩
    have hmem_w : ∀ (w : W), w.1 ∈ Z := fun w ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2.1, w.2.2.1⟩
    have h0_eval : ∀ (u : J ℓ₀ → κ) (w : W), g ℓ₀ (e.symm (u, w)).1 = G0 u := fun u w ↦ by
      refine hg ℓ₀ _ (hmem_symm u w) _ (hmem_u u) fun v hv ↦ ?_
      simp [e, splitBlockLabelEquiv, hv]
    have h'_eval : ∀ (u : J ℓ₀ → κ) (w : W), (∏ ℓ ∈ S', g ℓ (e.symm (u, w)).1) = G' w :=
      fun u w ↦ by
        refine Finset.prod_congr rfl fun ℓ hℓ ↦ hg ℓ _ (hmem_symm u w) _ (hmem_w w) fun v hv ↦ ?_
        have hn0 : v ∉ J ℓ₀ :=
          Finset.disjoint_left.mp (hJdisj (fun h ↦ by subst h; exact hℓ₀ hℓ)) hv
        simp [e, splitBlockLabelEquiv, hn0]
    have hcard : (Z.card : ℝ) = (Fintype.card (J ℓ₀ → κ) : ℝ) * (Fintype.card W : ℝ) := by
      have h1 := hsum_Z (fun _ ↦ 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h1
      exact_mod_cast h1
    have hs_both : ∑ z ∈ Z, (g ℓ₀ z * ∏ ℓ ∈ S', g ℓ z) =
        (∑ u : J ℓ₀ → κ, G0 u) * (∑ w : W, G' w) := by
      rw [hsum_Z]
      simp_rw [fun u w ↦ congrArg₂ (· * ·) (h0_eval u w) (h'_eval u w),
        ← Finset.mul_sum, ← Finset.sum_mul]
    have hs_0 : ∑ z ∈ Z, g ℓ₀ z = (Fintype.card W : ℝ) * (∑ u : J ℓ₀ → κ, G0 u) := by
      rw [hsum_Z]
      simp only [h0_eval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hs_' : ∑ z ∈ Z, (∏ ℓ ∈ S', g ℓ z) = (Fintype.card (J ℓ₀ → κ) : ℝ) * (∑ w : W, G' w) := by
      rw [hsum_Z]
      simp only [h'_eval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hs_both, hs_0, hs_']
    have hJ0_ne : (Fintype.card (J ℓ₀ → κ) : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hcard
      exact hZpos hcard
    have hW_ne : (Fintype.card W : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hcard
      exact hZpos hcard
    calc
      (Z.card : ℝ)⁻¹ * ((∑ u, G0 u) * ∑ w, G' w)
        = (Z.card : ℝ)⁻¹ * (Z.card : ℝ)⁻¹ *
            (((Fintype.card W : ℝ) * ∑ u, G0 u) * ((Fintype.card (J ℓ₀ → κ) : ℝ) * ∑ w, G' w)) := by
          rw [hcard]
          field_simp [hJ0_ne, hW_ne]
      _ = ((Z.card : ℝ)⁻¹ * ((Fintype.card W : ℝ) * ∑ u, G0 u)) *
            ((Z.card : ℝ)⁻¹ * ((Fintype.card (J ℓ₀ → κ) : ℝ) * ∑ w, G' w)) := by ring

private theorem iIndepFun_sbm_disjoint_blocks_of_nonempty
    {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p q : unitInterval) (i j : V) (c₁ c₂ : κ)
    (hz_ne : ∃ z : V → κ, z i = c₁ ∧ z j = c₂)
    {Λ : ℕ} (J : Fin Λ → Finset V) (E : Fin Λ → Finset (Sym2 V))
    (hJdisj : Pairwise (Disjoint on J)) (hJij : ∀ ℓ, i ∉ J ℓ ∧ j ∉ J ℓ)
    (hEnd : ∀ ℓ, ∀ e ∈ E ℓ, ¬ e.IsDiag) (hEdisj : Pairwise (Disjoint on E))
    (hEsupp : ∀ ℓ, ∀ e ∈ E ℓ, ∀ u ∈ e, u = i ∨ u = j ∨ u ∈ J ℓ)
    (f : Fin Λ → SimpleGraph V → ℝ)
    (hfdep : ∀ ℓ G₁ G₂, (∀ e ∈ E ℓ, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → f ℓ G₁ = f ℓ G₂) :
    ProbabilityTheory.iIndepFun (fun ℓ (x : (V → κ) × SimpleGraph V) ↦ f ℓ x.2)
      ((sbmMeasure V κ p q)[|{x | x.1 i = c₁ ∧ x.1 j = c₂}]) := by
  classical
  let Z : Finset (V → κ) := Finset.univ.filter (fun z : V → κ ↦ z i = c₁ ∧ z j = c₂)
  have hz_ne' : Z.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hz_ne
    exact ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩⟩
  let μ := (sbmMeasure V κ p q)[|{x | x.1 i = c₁ ∧ x.1 j = c₂}]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine cond_isProbabilityMeasure ?_
    intro h0
    obtain ⟨z₀, hz₀⟩ := hz_ne'
    have hpos : 0 < sbmMeasure V κ p q {x : (V → κ) × SimpleGraph V | x.1 = z₀} := by
      have hk : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨z₀ i⟩
      rw [sbmMeasure_label_singleton]
      exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hk) _))
    have hsub : {x : (V → κ) × SimpleGraph V | x.1 = z₀} ⊆
        {x : (V → κ) × SimpleGraph V | x.1 i = c₁ ∧ x.1 j = c₂} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq] at hx ⊢
      rw [hx]
      exact (Finset.mem_filter.mp hz₀).2
    exact hpos.ne' (le_antisymm (h0 ▸ measure_mono hsub) bot_le)
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let h : Fin Λ → SimpleGraph V → ℝ := fun ℓ G ↦ if f ℓ G ∈ sets ℓ then 1 else 0
  have hhdep : ∀ ℓ G₁ G₂, (∀ e ∈ E ℓ, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → h ℓ G₁ = h ℓ G₂ :=
    fun ℓ G₁ G₂ heq ↦ by simp [h, hfdep ℓ G₁ G₂ heq]
  have hZset : {x : (V → κ) × SimpleGraph V | x.1 i = c₁ ∧ x.1 j = c₂} =
      {x : (V → κ) × SimpleGraph V | x.1 ∈ Z} := by ext x; simp [Z]
  have hint_single : ∀ ℓ, μ.real ((fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) =
      (Z.card : ℝ)⁻¹ * ∑ z ∈ Z, ∫ G, h ℓ G ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) := by
    intro ℓ
    have hm : MeasurableSet ((fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) :=
      (Set.toFinite _).measurableSet
    have hind : ∀ x : (V → κ) × SimpleGraph V,
        ((fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ).indicator
          (fun _ ↦ (1 : ℝ)) x = h ℓ x.2 := fun x ↦ by
      by_cases hx : f ℓ x.2 ∈ sets ℓ <;> simp [h, hx]
    have h1 : μ.real ((fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) =
        ∫ x, h ℓ x.2 ∂μ := by
      rw [← mul_one (μ.real _), ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
      simp_rw [hind]
    rw [h1]
    dsimp only [μ]
    rw [hZset, integral_sbmMeasure_cond_fst p q hz_ne', smul_eq_mul]
  have hint_inter : μ.real (⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) =
      (Z.card : ℝ)⁻¹ * ∑ z ∈ Z, ∏ ℓ ∈ S,
        ∫ G, h ℓ G ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) := by
    have hm : MeasurableSet (⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) :=
      (Set.toFinite _).measurableSet
    have hind : ∀ x : (V → κ) × SimpleGraph V,
        (⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ).indicator
          (fun _ ↦ (1 : ℝ)) x = ∏ ℓ ∈ S, h ℓ x.2 := fun x ↦ by
      by_cases hx : ∀ ℓ ∈ S, f ℓ x.2 ∈ sets ℓ
      · have hx' : x ∈ ⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ := by
          simpa using hx
        rw [Set.indicator_of_mem hx', Finset.prod_eq_one fun ℓ hℓ ↦ by simp [h, hx ℓ hℓ]]
      · have hx' : x ∉ ⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ := by
          simpa using hx
        push Not at hx
        obtain ⟨ℓ, hℓ, hnot⟩ := hx
        rw [Set.indicator_of_notMem hx', Finset.prod_eq_zero hℓ (by simp [h, hnot])]
    have h1 : μ.real (⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) =
        ∫ x, (∏ ℓ ∈ S, h ℓ x.2) ∂μ := by
      rw [← mul_one (μ.real _), ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
      simp_rw [hind]
    rw [h1]
    dsimp only [μ]
    rw [hZset, integral_sbmMeasure_cond_fst p q hz_ne', smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    exact integral_prod_disjoint_edgeSet_inhomogeneous (sbmEdgeProb p q z) E hEnd hEdisj h hhdep S
  let g : Fin Λ → (V → κ) → ℝ := fun ℓ z ↦
    ∑ U ∈ (E ℓ).powerset,
      h ℓ (fromEdgeSet (U : Set (Sym2 V))) *
        ((∏ e ∈ U, (sbmEdgeProb p q z e : ℝ)) *
          (∏ e ∈ E ℓ \ U, (1 - (sbmEdgeProb p q z e : ℝ))))
  have hg_eq : ∀ ℓ z,
      ∫ G, h ℓ G ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) = g ℓ z := fun ℓ z ↦ by
    rw [funext fun G ↦ observable_eq_sum_powerset (E ℓ) (hEnd ℓ) (h ℓ) (hhdep ℓ) G]
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hU_sub : U ⊆ E ℓ := Finset.mem_powerset.mp hU
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_cyl_inhomogeneous (sbmEdgeProb p q z) U (E ℓ \ U)
      (fun e he ↦ hEnd ℓ e (hU_sub he))
      (fun e he ↦ hEnd ℓ e (Finset.mem_sdiff.mp he).1) Finset.sdiff_disjoint.symm]
  have hg_dep : ∀ ℓ, ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, (∀ v ∈ J ℓ, z₁ v = z₂ v) → g ℓ z₁ = g ℓ z₂ := by
    intro ℓ z₁ hz₁ z₂ hz₂ hzJ
    have hz₁_ij : z₁ i = c₁ ∧ z₁ j = c₂ := (Finset.mem_filter.mp hz₁).2
    have hz₂_ij : z₂ i = c₁ ∧ z₂ j = c₂ := (Finset.mem_filter.mp hz₂).2
    have hprob_eq : ∀ e ∈ E ℓ, sbmEdgeProb p q z₁ e = sbmEdgeProb p q z₂ e := fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have heq_u : z₁ u = z₂ u := by
        rcases hEsupp ℓ s(u, v) he u (Sym2.mem_mk_left u v) with rfl | rfl | huJ
        · exact hz₁_ij.1.trans hz₂_ij.1.symm
        · exact hz₁_ij.2.trans hz₂_ij.2.symm
        · exact hzJ u huJ
      have heq_v : z₁ v = z₂ v := by
        rcases hEsupp ℓ s(u, v) he v (Sym2.mem_mk_right u v) with rfl | rfl | hvJ
        · exact hz₁_ij.1.trans hz₂_ij.1.symm
        · exact hz₁_ij.2.trans hz₂_ij.2.symm
        · exact hzJ v hvJ
      simp [sbmEdgeProb_mk, heq_u, heq_v]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hU_sub : U ⊆ E ℓ := Finset.mem_powerset.mp hU
    congr 2
    · exact Finset.prod_congr rfl fun e he ↦ congrArg Subtype.val (hprob_eq e (hU_sub he))
    · exact Finset.prod_congr rfl fun e he ↦
        congrArg (fun x : unitInterval ↦ 1 - (x : ℝ)) (hprob_eq e (Finset.mem_sdiff.mp he).1)
  have hreal_eq : μ.real (⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) =
      ∏ ℓ ∈ S, μ.real ((fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) := by
    rw [hint_inter]
    simp_rw [hint_single, hg_eq]
    exact sum_prod_disjoint_label_blocks hz_ne' J hJdisj hJij g hg_dep S
  have hfin1 : μ (⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) ≠ ⊤ :=
    measure_ne_top _ _
  have hfin2 : ∀ ℓ ∈ S, μ ((fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) ≠ ⊤ :=
    fun ℓ _ ↦ measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin1, ← measureReal_def, hreal_eq,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  exact Finset.prod_congr rfl fun ℓ hℓ ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (hfin2 ℓ hℓ)]

/-- Mutual independence (`iIndepFun`) of graph observables supported on pairwise-disjoint blocks
`{i, j} ∪ J ℓ` under the fixed-endpoint-color conditional SBM measure
`(sbmMeasure V κ p q)[|{x | x.1 i = c₁ ∧ x.1 j = c₂}]` for distinct vertices `i ≠ j`. -/
theorem iIndepFun_sbm_disjoint_blocks_pair
    {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p q : unitInterval) {i j : V} (hij : i ≠ j) (c₁ c₂ : κ)
    {Λ : ℕ} (J : Fin Λ → Finset V) (E : Fin Λ → Finset (Sym2 V))
    (hJdisj : Pairwise (Disjoint on J)) (hJij : ∀ ℓ, i ∉ J ℓ ∧ j ∉ J ℓ)
    (hEnd : ∀ ℓ, ∀ e ∈ E ℓ, ¬ e.IsDiag) (hEdisj : Pairwise (Disjoint on E))
    (hEsupp : ∀ ℓ, ∀ e ∈ E ℓ, ∀ u ∈ e, u = i ∨ u = j ∨ u ∈ J ℓ)
    (f : Fin Λ → SimpleGraph V → ℝ)
    (hfdep : ∀ ℓ G₁ G₂, (∀ e ∈ E ℓ, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → f ℓ G₁ = f ℓ G₂) :
    ProbabilityTheory.iIndepFun (fun ℓ (x : (V → κ) × SimpleGraph V) ↦ f ℓ x.2)
      ((sbmMeasure V κ p q)[|{x | x.1 i = c₁ ∧ x.1 j = c₂}]) := by
  classical
  exact iIndepFun_sbm_disjoint_blocks_of_nonempty p q i j c₁ c₂
    ⟨fun v ↦ if v = i then c₁ else c₂, by simp [hij.symm]⟩ J E
    hJdisj hJij hEnd hEdisj hEsupp f hfdep

private lemma iIndepFun_snd_of_map_snd_eq
    {V κ : Type*} [Finite V] [MeasurableSpace κ]
    {μ ν : Measure ((V → κ) × SimpleGraph V)}
    (hmap : μ.map Prod.snd = ν.map Prod.snd)
    {Λ : ℕ} (f : Fin Λ → SimpleGraph V → ℝ)
    (hind : ProbabilityTheory.iIndepFun (fun ℓ (x : (V → κ) × SimpleGraph V) ↦ f ℓ x.2) ν) :
    ProbabilityTheory.iIndepFun (fun ℓ (x : (V → κ) × SimpleGraph V) ↦ f ℓ x.2) μ := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hev : ∀ (T : Set (SimpleGraph V)),
      μ (Prod.snd ⁻¹' T) = ν (Prod.snd ⁻¹' T) := fun T ↦ by
    have hm : MeasurableSet T := (Set.toFinite T).measurableSet
    rw [← Measure.map_apply measurable_snd hm, hmap, Measure.map_apply measurable_snd hm]
  have hpre1 : (⋂ ℓ ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ) =
      Prod.snd ⁻¹' (⋂ ℓ ∈ S, (f ℓ) ⁻¹' sets ℓ) := by
    ext x; simp
  have hpre2 : ∀ ℓ, (fun x : (V → κ) × SimpleGraph V ↦ f ℓ x.2) ⁻¹' sets ℓ =
      Prod.snd ⁻¹' ((f ℓ) ⁻¹' sets ℓ) := fun _ ↦ rfl
  rw [hpre1, hev]
  simp_rw [hpre2, hev]
  rw [← hpre1]
  simp_rw [← hpre2]
  exact hind S hsets

/-- Mutual independence (`iIndepFun`) of graph observables supported on pairwise-disjoint blocks
`{i, j} ∪ J ℓ` under the same-community conditional SBM measure
`(sbmMeasure V κ p q)[|{x | x.1 i = x.1 j}]` when `κ` is nonempty. -/
theorem iIndepFun_sbm_disjoint_blocks_same
    {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p q : unitInterval) (i j : V)
    {Λ : ℕ} (J : Fin Λ → Finset V) (E : Fin Λ → Finset (Sym2 V))
    (hJdisj : Pairwise (Disjoint on J)) (hJij : ∀ ℓ, i ∉ J ℓ ∧ j ∉ J ℓ)
    (hEnd : ∀ ℓ, ∀ e ∈ E ℓ, ¬ e.IsDiag) (hEdisj : Pairwise (Disjoint on E))
    (hEsupp : ∀ ℓ, ∀ e ∈ E ℓ, ∀ u ∈ e, u = i ∨ u = j ∨ u ∈ J ℓ)
    (f : Fin Λ → SimpleGraph V → ℝ)
    (hfdep : ∀ ℓ G₁ G₂, (∀ e ∈ E ℓ, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → f ℓ G₁ = f ℓ G₂) :
    ProbabilityTheory.iIndepFun (fun ℓ (x : (V → κ) × SimpleGraph V) ↦ f ℓ x.2)
      ((sbmMeasure V κ p q)[|{x | x.1 i = x.1 j}]) := by
  let c₀ := Classical.arbitrary κ
  exact iIndepFun_snd_of_map_snd_eq
    (sbmMeasure_cond_eq_pair_map_snd p q i j (rfl : c₀ = c₀)).symm f
    (iIndepFun_sbm_disjoint_blocks_of_nonempty p q i j c₀ c₀ ⟨fun _ ↦ c₀, rfl, rfl⟩ J E
      hJdisj hJij hEnd hEdisj hEsupp f hfdep)

/-- Mutual independence (`iIndepFun`) of graph observables supported on pairwise-disjoint blocks
`{i, j} ∪ J ℓ` under the distinct-community conditional SBM measure
`(sbmMeasure V κ p q)[|{x | x.1 i ≠ x.1 j}]` for `i ≠ j` and `2 ≤ Fintype.card κ`. -/
theorem iIndepFun_sbm_disjoint_blocks_ne
    {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hk : 2 ≤ Fintype.card κ) (p q : unitInterval) {i j : V} (hij : i ≠ j)
    {Λ : ℕ} (J : Fin Λ → Finset V) (E : Fin Λ → Finset (Sym2 V))
    (hJdisj : Pairwise (Disjoint on J)) (hJij : ∀ ℓ, i ∉ J ℓ ∧ j ∉ J ℓ)
    (hEnd : ∀ ℓ, ∀ e ∈ E ℓ, ¬ e.IsDiag) (hEdisj : Pairwise (Disjoint on E))
    (hEsupp : ∀ ℓ, ∀ e ∈ E ℓ, ∀ u ∈ e, u = i ∨ u = j ∨ u ∈ J ℓ)
    (f : Fin Λ → SimpleGraph V → ℝ)
    (hfdep : ∀ ℓ G₁ G₂, (∀ e ∈ E ℓ, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → f ℓ G₁ = f ℓ G₂) :
    ProbabilityTheory.iIndepFun (fun ℓ (x : (V → κ) × SimpleGraph V) ↦ f ℓ x.2)
      ((sbmMeasure V κ p q)[|{x | x.1 i ≠ x.1 j}]) := by
  obtain ⟨c₁, c₂, hc⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card κ)
  exact iIndepFun_snd_of_map_snd_eq
    (sbmMeasure_cond_ne_pair_map_snd p q i j hc).symm f
    (iIndepFun_sbm_disjoint_blocks_pair p q hij c₁ c₂ J E hJdisj hJij hEnd hEdisj hEsupp f hfdep)

private lemma sbmMotifSum_block_props
    {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {v₁ v₂ : W} (hadj : ¬ H.Adj v₁ v₂)
    (q : unitInterval) (i j : V) {Λ : ℕ} (J : Fin Λ → Finset V)
    (hJdisj : Pairwise (Disjoint on J))
    (S : Fin Λ → Finset (W → V))
    (hS : ∀ ℓ, ∀ π ∈ S ℓ, Function.Injective π ∧ π v₁ = i ∧ π v₂ = j ∧
      ∀ w : W, w ≠ v₁ → w ≠ v₂ → π w ∈ J ℓ) :
    let E : Fin Λ → Finset (Sym2 V) := fun ℓ ↦
      (nonDiagSym2Finset V).filter (fun e ↦ e ≠ s(i, j) ∧ ∀ u ∈ e, u = i ∨ u = j ∨ u ∈ J ℓ)
    (∀ ℓ, ∀ e ∈ E ℓ, ¬ e.IsDiag) ∧
      Pairwise (Disjoint on E) ∧
      (∀ ℓ, ∀ e ∈ E ℓ, ∀ u ∈ e, u = i ∨ u = j ∨ u ∈ J ℓ) ∧
      (∀ ℓ G₁ G₂, (∀ e ∈ E ℓ, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) →
        sbmMotifSum H q (S ℓ) G₁ = sbmMotifSum H q (S ℓ) G₂) := by
  classical
  intro E
  refine ⟨fun ℓ e he ↦ mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp he).1, ?_,
    fun ℓ e he ↦ (Finset.mem_filter.mp he).2.2, ?_⟩
  · intro ℓ₁ ℓ₂ hne
    change Disjoint (E ℓ₁) (E ℓ₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hnd : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp he1).1
    have hne_ij : e ≠ s(i, j) := (Finset.mem_filter.mp he1).2.1
    have hsupp1 := (Finset.mem_filter.mp he1).2.2
    have hsupp2 := (Finset.mem_filter.mp he2).2.2
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    have hnot_both : ¬ ((u = i ∨ u = j) ∧ (v = i ∨ v = j)) := by
      rintro ⟨hu | hu, hv | hv⟩
      · exact huv (hu.trans hv.symm)
      · exact hne_ij (by simp [hu, hv])
      · exact hne_ij (by rw [Sym2.eq_swap]; simp [hu, hv])
      · exact huv (hu.trans hv.symm)
    by_cases hu : u = i ∨ u = j
    · have hv : ¬ (v = i ∨ v = j) := fun hv ↦ hnot_both ⟨hu, hv⟩
      have hv1 : v ∈ J ℓ₁ := (hsupp1 v (Sym2.mem_mk_right u v)).resolve_left (fun h ↦ hv (Or.inl h))
        |>.resolve_left (fun h ↦ hv (Or.inr h))
      have hv2 : v ∈ J ℓ₂ := (hsupp2 v (Sym2.mem_mk_right u v)).resolve_left (fun h ↦ hv (Or.inl h))
        |>.resolve_left (fun h ↦ hv (Or.inr h))
      exact Finset.disjoint_left.mp (hJdisj hne) hv1 hv2
    · have hu1 : u ∈ J ℓ₁ := (hsupp1 u (Sym2.mem_mk_left u v)).resolve_left (fun h ↦ hu (Or.inl h))
        |>.resolve_left (fun h ↦ hu (Or.inr h))
      have hu2 : u ∈ J ℓ₂ := (hsupp2 u (Sym2.mem_mk_left u v)).resolve_left (fun h ↦ hu (Or.inl h))
        |>.resolve_left (fun h ↦ hu (Or.inr h))
      exact Finset.disjoint_left.mp (hJdisj hne) hu1 hu2
  · intro ℓ G₁ G₂ heq
    rw [sbmMotifSum_def, sbmMotifSum_def]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    obtain ⟨hinj, h1, h2, hJ⟩ := hS ℓ π hπ
    rw [sbmMotifProd_def, sbmMotifProd_def]
    refine Finset.prod_congr rfl fun e₀ he₀ ↦ ?_
    have heE : Sym2.map π e₀ ∈ E ℓ := by
      have hm : Sym2.map π e₀ ∈ sbmMappedEdges H π := Finset.mem_image_of_mem _ he₀
      obtain ⟨hnd, hne_ij, hsupp⟩ := mem_sbmMappedEdges_block_props hadj hinj h1 h2 hJ hm
      exact Finset.mem_filter.mpr ⟨mem_nonDiagSym2Finset_iff.mpr hnd, hne_ij, hsupp⟩
    by_cases hm1 : Sym2.map π e₀ ∈ G₁.edgeSet
    · rw [sbmCenteredEdge_of_mem q hm1, sbmCenteredEdge_of_mem q ((heq _ heE).mp hm1)]
    · rw [sbmCenteredEdge_of_notMem q hm1,
        sbmCenteredEdge_of_notMem q (fun hm2 ↦ hm1 ((heq _ heE).mpr hm2))]

/-- Mutual independence (`iIndepFun`) of disjoint-block motif counts `sbmMotifSum H q (S ℓ)`
under `ℙ_{ij}` whenever `¬ H.Adj v₁ v₂` and `κ` is nonempty. -/
theorem iIndepFun_sbmMotifSum_same
    {W V κ : Type*} [Fintype W] [Fintype V]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {H : SimpleGraph W} [DecidableRel H.Adj] {v₁ v₂ : W} (hadj : ¬ H.Adj v₁ v₂)
    (p q : unitInterval) (i j : V) {Λ : ℕ} (J : Fin Λ → Finset V)
    (hJdisj : Pairwise (Disjoint on J)) (hJij : ∀ ℓ, i ∉ J ℓ ∧ j ∉ J ℓ)
    (S : Fin Λ → Finset (W → V))
    (hS : ∀ ℓ, ∀ π ∈ S ℓ, Function.Injective π ∧ π v₁ = i ∧ π v₂ = j ∧
      ∀ w : W, w ≠ v₁ → w ≠ v₂ → π w ∈ J ℓ) :
    ProbabilityTheory.iIndepFun (fun ℓ (x : (V → κ) × SimpleGraph V) ↦ sbmMotifSum H q (S ℓ) x.2)
      ((sbmMeasure V κ p q)[|{x | x.1 i = x.1 j}]) := by
  classical
  obtain ⟨hEnd, hEdisj, hEsupp, hfdep⟩ :=
    sbmMotifSum_block_props hadj q i j J hJdisj S hS
  exact iIndepFun_sbm_disjoint_blocks_same p q i j J _ hJdisj hJij hEnd hEdisj hEsupp _ hfdep

/-- Mutual independence (`iIndepFun`) of disjoint-block motif counts `sbmMotifSum H q (S ℓ)`
under `ℙ_{\not ij}` whenever `¬ H.Adj v₁ v₂`, `i ≠ j`, and `2 ≤ Fintype.card κ`. -/
theorem iIndepFun_sbmMotifSum_ne
    {W V κ : Type*} [Fintype W] [Fintype V]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {H : SimpleGraph W} [DecidableRel H.Adj] {v₁ v₂ : W} (hadj : ¬ H.Adj v₁ v₂)
    (hk : 2 ≤ Fintype.card κ) (p q : unitInterval) {i j : V} (hij : i ≠ j)
    {Λ : ℕ} (J : Fin Λ → Finset V)
    (hJdisj : Pairwise (Disjoint on J)) (hJij : ∀ ℓ, i ∉ J ℓ ∧ j ∉ J ℓ)
    (S : Fin Λ → Finset (W → V))
    (hS : ∀ ℓ, ∀ π ∈ S ℓ, Function.Injective π ∧ π v₁ = i ∧ π v₂ = j ∧
      ∀ w : W, w ≠ v₁ → w ≠ v₂ → π w ∈ J ℓ) :
    ProbabilityTheory.iIndepFun (fun ℓ (x : (V → κ) × SimpleGraph V) ↦ sbmMotifSum H q (S ℓ) x.2)
      ((sbmMeasure V κ p q)[|{x | x.1 i ≠ x.1 j}]) := by
  classical
  obtain ⟨hEnd, hEdisj, hEsupp, hfdep⟩ :=
    sbmMotifSum_block_props hadj q i j J hJdisj S hS
  exact iIndepFun_sbm_disjoint_blocks_ne hk p q hij J _ hJdisj hJij hEnd hEdisj hEsupp _ hfdep

end PullbackAndIndependence

end PaperLib.SimpleGraph
