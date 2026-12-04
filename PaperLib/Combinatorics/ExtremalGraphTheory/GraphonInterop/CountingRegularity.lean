/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphonInterop.CutNormEquivalences
public import PaperLib.Combinatorics.ExtremalGraphTheory.OneSidedRegularity
public import PaperLib.Combinatorics.ExtremalGraphTheory.SidorenkoConjecture
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Approximation

import PaperLib.Combinatorics.ExtremalGraphTheory.TreeHomomorphismBound
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.CutNormLimit
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Closeness
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.CutDistance
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Lovász–Sós Counting, Frieze–Kannan Weak Regularity, and Tree Sidorenko Graphon Bridges

This module establishes cross-stack bridges connecting the Lovász–Sós counting lemma, Frieze–Kannan
weak regularity, Conlon–Fox strict-interval `ε`-regularity (`SimpleGraph.IsEpsRegular`), and
Sidorenko's homomorphism bounds (`SimpleGraph.IsSidorenko`, `SimpleGraph.IsTree`) between finite
simple graphs and analytic graphons under standard Lean axioms:

1. **Lovász–Sós Counting Lemma and Finite Homomorphism-Density Continuity**:
   `|t(F, W) - t(F, U)| ≤ |E(F)| · ‖W - U‖_□` and `|t(F, W) - t(F, U)| ≤ |E(F)| · δ_□(W, U)`,
   plus discrete `homDensityFin` and `injHomDensity` Lipschitz bounds in `matrixCutNormRect`.
2. **Frieze–Kannan Weak Regularity and One-Sided Regularity Bridges**:
   step-graphon weak regularity approximation of `simpleGraphToGraphon G` with at most
   `4 ^ ⌈1 / ε²⌉` parts and homomorphism-density error `≤ |E(F)| · ε`; pure combinatorial
   `Finpartition (Finset.univ : Finset V)` transfer bounding all rectangle edge count
   discrepancies by `ε · |V|²`, plus `IsEpsRegular` rectangle-integral control and canonical
   refining-partition convergence.
3. **Sidorenko's Inequality for Finite Trees and Graphon Transfer**:
   unconditional proof that every finite tree satisfies `SimpleGraph.IsSidorenko` via the
   degree-weighted leaf-peeling identity and relative-entropy bounds; equivalence of
   `H.IsSidorenko` with the universal graphon inequality via random-graph cut distance sampling,
   yielding `t(K₂, W) ^ |E(T)| ≤ t(T, W) ≤ t(starGraph r, W)` for every finite tree `T` and
   graphon `W`, degree-moment bounds, and a triangle non-Sidorenko counterexample.

## Main results

* `PaperLib.SimpleGraph.GraphonInterop.homDensity_lipschitz_cutNorm`,
  `PaperLib.SimpleGraph.GraphonInterop.homDensity_lipschitz_cutDist`,
  `PaperLib.SimpleGraph.GraphonInterop.homDensityFin_lipschitz_matrixCutNorm`,
  `PaperLib.SimpleGraph.GraphonInterop.injHomDensity_lipschitz_matrixCutNorm`.
* `PaperLib.SimpleGraph.GraphonInterop.weakRegularity_stepGraphon_bridge`,
  `PaperLib.SimpleGraph.GraphonInterop.weakRegularity_finpartition_simpleGraph`,
  `PaperLib.SimpleGraph.GraphonInterop.rectIntegral_sub_edgeDensity_lt_of_isEpsRegular`.
* `PaperLib.SimpleGraph.GraphonInterop.tendsto_cutNorm_countableStepGraphonAvg_simpleGraphToGraphon`
  (canonical refining-partition convergence and cut-norm contraction).
* `PaperLib.SimpleGraph.GraphonInterop.exists_simpleGraph_cutDist_lt`,
  `PaperLib.SimpleGraph.GraphonInterop.isSidorenko_iff_forall_graphon`,
  `PaperLib.SimpleGraph.GraphonInterop.isSidorenko_of_isTree`,
  `PaperLib.SimpleGraph.GraphonInterop.homDensity_le_starGraph_of_isTree`,
  `PaperLib.SimpleGraph.GraphonInterop.treeHomDensity_sidorenko_bridge`,
  `PaperLib.SimpleGraph.GraphonInterop.homDensity_tree_degree_moment_sandwich`,
  `PaperLib.SimpleGraph.GraphonInterop.triangle_homDensity_lt_completeGraph_fin_two`.

## References

* A. Frieze and R. Kannan, *Quick approximation to matrices and applications*, Combinatorica 19
  (1999), 175–220, `doi:10.1007/s004930050052`.
* L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012), §§9.2, 10.5,
  16.2, `doi:10.1090/coll/060`.
* A. Sidorenko, *A correlation inequality for bipartite graphs*, Graphs and Combinatorics 9 (1993),
  201–204, `doi:10.1007/bf02988307`.
* D. Conlon and J. Fox, *Graph removal lemmas*, Surveys in Combinatorics 2013, Cambridge University
  Press (2013), 1–50, `doi:10.1017/cbo9781139506748.002`.

## Tags

graphon, counting lemma, weak regularity, Sidorenko conjecture, tree homomorphism
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped BigOperators ENNReal Topology unitInterval

namespace PaperLib.SimpleGraph.GraphonInterop

open _root_.SimpleGraph.GraphonInterop

/-! ### 1. Lovász–Sós Counting Lemma and Finite Homomorphism-Density Continuity -/

section CountingLemma

/-- **Lovász–Sós Counting Lemma (cut-norm form)**: for any probability space `(Ω, μ)`, finite
pattern graph `F : SimpleGraph U`, and graphons `W, U' : Graphon Ω μ`,
`|homDensity F W - homDensity F U'| ≤ |E(F)| · cutNorm μ (W.toSymmKernel - U'.toSymmKernel)`. -/
theorem homDensity_lipschitz_cutNorm {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype U] (F : _root_.SimpleGraph U) [DecidableRel F.Adj]
    (W U' : Graphon Ω μ) :
    |homDensity F W - homDensity F U'| ≤
      (F.edgeFinset.card : ℝ) * cutNorm μ (W.toSymmKernel - U'.toSymmKernel) := by
  classical
  exact counting_lemma F W U'

/-- **Lovász–Sós Counting Lemma (cut-distance form)** across arbitrary probability carriers. -/
theorem homDensity_lipschitz_cutDist {Ω₁ Ω₂ U : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [Fintype U] (F : _root_.SimpleGraph U) [DecidableRel F.Adj]
    (W : Graphon Ω₁ μ₁) (U' : Graphon Ω₂ μ₂) :
    |homDensity F W - homDensity F U'| ≤ (F.edgeFinset.card : ℝ) * cutDist W U' :=
  abs_homDensity_sub_le_cutDist F W U'

private lemma homDensityFin_comap_equiv {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (F : _root_.SimpleGraph U) (G : _root_.SimpleGraph V) (e : W ≃ V) :
    homDensityFin F G = homDensityFin F (G.comap e) := by
  let φ : G.comap e ≃g G := ⟨e, fun {_ _} ↦ Iff.rfl⟩
  rw [homDensityFin_def, homDensityFin_def, Fintype.card_congr e]
  congr 2
  exact Nat.card_congr
    { toFun := fun f ↦ φ.symm.toHom.comp f
      invFun := fun g ↦ φ.toHom.comp g
      left_inv := fun f ↦ DFunLike.ext _ _ fun x ↦ e.apply_symm_apply (f x)
      right_inv := fun g ↦ DFunLike.ext _ _ fun x ↦ e.symm_apply_apply (g x) }

/-- **Finite-graph counting lemma in `matrixCutNormRect`**: on any nonempty finite vertex set `V`,
`|homDensityFin F G₁ - homDensityFin F G₂| ≤ |E(F)| · matrixCutNormRect (A_{G₁} - A_{G₂})`. -/
theorem homDensityFin_lipschitz_matrixCutNorm {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj] (G₁ G₂ : _root_.SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    |homDensityFin F G₁ - homDensityFin F G₂| ≤
      (F.edgeFinset.card : ℝ) * matrixCutNormRect (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
  let G₁' : _root_.SimpleGraph (Fin (Fintype.card V)) := G₁.comap e.symm
  let G₂' : _root_.SimpleGraph (Fin (Fintype.card V)) := G₂.comap e.symm
  let : DecidableRel G₁'.Adj := fun i j ↦ ‹DecidableRel G₁.Adj› (e.symm i) (e.symm j)
  let : DecidableRel G₂'.Adj := fun i j ↦ ‹DecidableRel G₂.Adj› (e.symm i) (e.symm j)
  have hhom1 := homDensityFin_comap_equiv F G₁ e.symm
  have hhom2 := homDensityFin_comap_equiv F G₂ e.symm
  have hmat :
      matrixCutNormRect (G₁'.adjMatrix ℝ - G₂'.adjMatrix ℝ) =
        matrixCutNormRect (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ) := by
    classical
    refine le_antisymm (matrixCutNormRect_le fun S' T' ↦ ?_) (matrixCutNormRect_le fun S T ↦ ?_)
    · let S : Finset V := S'.map e.symm.toEmbedding
      let T : Finset V := T'.map e.symm.toEmbedding
      have heq : matrixRectPairing (G₁'.adjMatrix ℝ - G₂'.adjMatrix ℝ) S' T' =
          matrixRectPairing (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ) S T := by
        simp only [matrixRectPairing_def, S, T, Finset.sum_map, Equiv.coe_toEmbedding,
          Matrix.sub_apply, _root_.SimpleGraph.adjMatrix_apply, Fintype.card_fin]
        rfl
      rw [heq]
      exact abs_matrixRectPairing_le_matrixCutNormRect _ S T
    · let S' : Finset (Fin (Fintype.card V)) := S.map e.toEmbedding
      let T' : Finset (Fin (Fintype.card V)) := T.map e.toEmbedding
      have heq : matrixRectPairing (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ) S T =
          matrixRectPairing (G₁'.adjMatrix ℝ - G₂'.adjMatrix ℝ) S' T' := by
        simp only [matrixRectPairing_def, S', T', Finset.sum_map, Equiv.coe_toEmbedding,
          Matrix.sub_apply, _root_.SimpleGraph.adjMatrix_apply, Fintype.card_fin]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h1 : G₁.Adj u v <;> by_cases h2 : G₂.Adj u v <;>
          simp [G₁', G₂', _root_.SimpleGraph.comap_adj, h1, h2]
      rw [heq]
      exact abs_matrixRectPairing_le_matrixCutNormRect _ S' T'
  rw [hhom1, hhom2, ← homDensity_simpleGraphToGraphon F hpos,
    ← homDensity_simpleGraphToGraphon F hpos, ← hmat, ← cutNorm_graphon_eq_matrixCutNorm]
  exact homDensity_lipschitz_cutNorm F (simpleGraphToGraphon G₁') (simpleGraphToGraphon G₂')

/-- **Injective homomorphism-density counting bound**: comparing `injHomDensity F G₁` and
`injHomDensity F G₂` adds at most the `2 * (|U| choose 2) / |V|` non-injective collision term. -/
theorem injHomDensity_lipschitz_matrixCutNorm {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj] (G₁ G₂ : _root_.SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    |injHomDensity F G₁ - injHomDensity F G₂| ≤
      (F.edgeFinset.card : ℝ) * matrixCutNormRect (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ) +
        2 * (((Fintype.card U).choose 2 : ℝ) / (Fintype.card V : ℝ)) := by
  have h1 := homDensityFin_sub_injHomDensity_le F G₁
  have h2 := homDensityFin_sub_injHomDensity_le F G₂
  have hcount := homDensityFin_lipschitz_matrixCutNorm F G₁ G₂
  rw [abs_le] at h1 h2 hcount ⊢
  constructor <;> linarith

end CountingLemma

/-! ### 2. Frieze–Kannan Weak Regularity and One-Sided Regularity Bridges -/

section WeakRegularity

/-- **Frieze–Kannan step-graphon weak regularity bridge**: for every finite graph
`G : SimpleGraph (Fin n)` and `0 < ε`, there exists a measurable finite partition `P` of `I` into at
most `4 ^ ⌈1 / ε²⌉` parts whose block-average step-graphon approximates `simpleGraphToGraphon G`
within `ε` in cut norm and approximates every pattern density `homDensity F` within `|E(F)| · ε`. -/
theorem weakRegularity_stepGraphon_bridge {n : ℕ} (G : _root_.SimpleGraph (Fin n)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (P : Finpartition (Set.univ : Set I)) (hP : ∀ p ∈ P.parts, MeasurableSet p),
      P.parts.card ≤ 4 ^ Nat.ceil (1 / ε ^ 2) ∧
        cutNorm volume ((simpleGraphToGraphon G).toSymmKernel -
            (stepGraphonAvg (μ := volume) P hP (simpleGraphToGraphon G)).toSymmKernel) ≤ ε ∧
        ∀ {U : Type*} [Fintype U] (F : _root_.SimpleGraph U) [DecidableRel F.Adj],
          |homDensity F (simpleGraphToGraphon G) -
              homDensity F (stepGraphonAvg (μ := volume) P hP (simpleGraphToGraphon G))| ≤
            (F.edgeFinset.card : ℝ) * ε := by
  obtain ⟨P, hP, hcard, hcut⟩ := weak_regularity_frieze_kannan volume (simpleGraphToGraphon G) hε
  refine ⟨P, hP, hcard, hcut, fun F _ ↦ ?_⟩
  exact (homDensity_lipschitz_cutNorm F _ _).trans
    (mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _))

/-- **Combinatorial Frieze–Kannan weak regularity for finite graphs** transferred from
`weak_regularity_frieze_kannan`: for every finite simple graph `G : SimpleGraph V` and `0 < ε`,
there exists `P : Finpartition (Finset.univ : Finset V)` with `#P.parts ≤ 4 ^ ⌈1 / ε²⌉` such that
every vertex rectangle `S × T` satisfies
`|#(G.interedges S T) - ∑_{X, Y ∈ P} #(S ∩ X) * #(T ∩ Y) * G.edgeDensity X Y| ≤ ε * |V|²`. -/
theorem weakRegularity_finpartition_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      P.parts.card ≤ 4 ^ Nat.ceil (1 / ε ^ 2) ∧
        ∀ S T : Finset V,
          |(#(G.interedges S T) : ℝ) -
              ∑ X ∈ P.parts, ∑ Y ∈ P.parts,
                (#(S ∩ X) : ℝ) * (#(T ∩ Y) : ℝ) * (G.edgeDensity X Y : ℝ)| ≤
            ε * (Fintype.card V : ℝ) ^ 2 := by
  by_cases hV : Nonempty V
  · classical
    have : Nonempty V := hV
    let _ : MeasurableSpace V := ⊤
    have : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    set ν : Measure V := uniformOn Set.univ
    obtain ⟨Q, hQ, hQcard, hQcut⟩ :=
      weak_regularity_frieze_kannan ν (simpleGraphOfMatrix ν G) hε
    let emb : Set V ↪ Finset V :=
      ⟨fun s ↦ s.toFinset, fun a b h ↦ by
        ext x
        simpa [Set.mem_toFinset] using Finset.ext_iff.mp h x⟩
    let P : Finpartition (Finset.univ : Finset V) :=
      { parts := Q.parts.map emb
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro X hX Y hY hXY
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hX
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hY
          exact Set.disjoint_toFinset.mpr (Q.disjoint ha hb fun h ↦ hXY (congrArg emb h))
        sup_parts := by
          ext x
          simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
          refine ⟨emb (Q.indexedPartition.index x : Set V),
            Finset.mem_map.mpr ⟨_, (Q.indexedPartition.index x).property, rfl⟩, ?_⟩
          exact Set.mem_toFinset.mpr (Q.indexedPartition.mem_index x)
        bot_notMem := by
          intro hbot
          obtain ⟨a, ha, ha0⟩ := Finset.mem_map.mp hbot
          have hempty : a.toFinset = ∅ := Finset.bot_eq_empty ▸ ha0
          have habot : a = ⊥ := Set.bot_eq_empty ▸ Set.toFinset_eq_empty.mp hempty
          exact Q.bot_notMem (habot ▸ ha) }
    have hPcard : P.parts.card ≤ 4 ^ Nat.ceil (1 / ε ^ 2) := by
      simpa [P] using hQcard
    refine ⟨P, hPcard, fun S T ↦ ?_⟩
    have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
    have hsingle : ∀ x : V, ν.real {x} = (Fintype.card V : ℝ)⁻¹ :=
      fun x ↦ by simp [ν, measureReal_def, uniformOn_univ, ENNReal.toReal_inv]
    have hmeas_set : ∀ A : Finset V, ν.real (A : Set V) = (#A : ℝ) / (Fintype.card V : ℝ) := by
      intro A
      have h1 : ν.real (A : Set V) = ∑ x ∈ A, ν.real {x} := by
        have hint := setIntegral_finset (μ := ν) (f := fun _ : V ↦ (1 : ℝ)) A
          Integrable.of_finite.integrableOn
        simp only [setIntegral_const, smul_eq_mul, mul_one] at hint
        exact hint
      rw [h1]
      simp [hsingle, div_eq_mul_inv]
    have hblock : ∀ p q : Q.parts,
        (blockAverage (μ := ν) Q (simpleGraphOfMatrix ν G) p q : ℝ) =
          (G.edgeDensity (p : Set V).toFinset (q : Set V).toFinset : ℝ) := by
      intro p q
      have hp_ne : (p : Set V).toFinset.Nonempty := by
        rw [Set.toFinset_nonempty]
        exact Set.nonempty_iff_ne_empty.mpr (Q.ne_bot p.property)
      have hq_ne : (q : Set V).toFinset.Nonempty := by
        rw [Set.toFinset_nonempty]
        exact Set.nonempty_iff_ne_empty.mpr (Q.ne_bot q.property)
      have hpX_ne : (#(p : Set V).toFinset : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr hp_ne.card_pos).ne'
      have hqY_ne : (#(q : Set V).toFinset : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr hq_ne.card_pos).ne'
      rw [coe_blockAverage_eq_inv_mul_rectIntegral]
      conv_lhs =>
        rw [← Set.coe_toFinset (p : Set V), ← Set.coe_toFinset (q : Set V),
          hmeas_set, hmeas_set, rectIntegral_simpleGraphOfMatrix_eq_edgeDensity]
      field_simp
    have hbiU : ∀ A : Finset V, A = P.parts.biUnion fun X ↦ A ∩ X := by
      intro A
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      have hmem : x ∈ P.parts.sup id := P.sup_parts.symm ▸ Finset.mem_univ x
      obtain ⟨X, hX, hxX⟩ := Finset.mem_sup.mp hmem
      exact ⟨X, hX, hx, hxX⟩
    have hdisj : ∀ A : Finset V,
        Set.PairwiseDisjoint (P.parts : Set (Finset V)) (fun X ↦ A ∩ X) :=
      fun A X hX Y hY hXY ↦
        (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep hX hY hXY).mono
          Finset.inter_subset_right Finset.inter_subset_right
    have hstep_sum :
        (∑ u ∈ S, ∑ v ∈ T, stepGraphonAvg (μ := ν) Q hQ (simpleGraphOfMatrix ν G) u v) =
          ∑ X ∈ P.parts, ∑ Y ∈ P.parts,
            (#(S ∩ X) : ℝ) * (#(T ∩ Y) : ℝ) * (G.edgeDensity X Y : ℝ) := by
      conv_lhs => rw [hbiU S, Finset.sum_biUnion (hdisj S)]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs => rw [hbiU T, Finset.sum_biUnion (hdisj T)]
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      rw [Finset.sum_comm]
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hX
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hY
      have hval : ∀ u ∈ S ∩ emb p, ∀ v ∈ T ∩ emb q,
          stepGraphonAvg (μ := ν) Q hQ (simpleGraphOfMatrix ν G) u v =
            (G.edgeDensity (emb p) (emb q) : ℝ) := by
        intro u hu v hv
        have hu' : u ∈ p := Set.mem_toFinset.mp (Finset.mem_inter.mp hu).2
        have hv' : v ∈ q := Set.mem_toFinset.mp (Finset.mem_inter.mp hv).2
        exact (stepGraphonAvg_apply Q hQ _ (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hu' hv').trans
          ((coe_blockAverage Q (simpleGraphOfMatrix ν G) ⟨p, hp⟩ ⟨q, hq⟩).symm.trans
            (hblock ⟨p, hp⟩ ⟨q, hq⟩))
      rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hval u hu v hv]
      simp [mul_assoc]
    have hG_rect :
        (simpleGraphOfMatrix ν G).toSymmKernel.rectIntegral ν S T =
          (#(G.interedges S T) : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
      rw [rectIntegral_simpleGraphOfMatrix_eq_edgeDensity, div_mul_eq_mul_div,
        G.card_mul_card_mul_edgeDensity_real]
    have hstep_rect :
        (stepGraphonAvg (μ := ν) Q hQ (simpleGraphOfMatrix ν G)).toSymmKernel.rectIntegral ν S T =
          (∑ X ∈ P.parts, ∑ Y ∈ P.parts,
            (#(S ∩ X) : ℝ) * (#(T ∩ Y) : ℝ) * (G.edgeDensity X Y : ℝ)) /
              (Fintype.card V : ℝ) ^ 2 := by
      rw [SymmKernel.rectIntegral_uniformOn_univ]
      exact congrArg (· / (Fintype.card V : ℝ) ^ 2) hstep_sum
    have hrect_le := abs_rectIntegral_le_cutNorm ν
      ((simpleGraphOfMatrix ν G).toSymmKernel -
        (stepGraphonAvg (μ := ν) Q hQ (simpleGraphOfMatrix ν G)).toSymmKernel) S T
    rw [SymmKernel.rectIntegral_sub, hG_rect, hstep_rect, ← sub_div, abs_div,
      abs_of_pos (sq_pos_of_pos hN_pos), div_le_iff₀ (sq_pos_of_pos hN_pos)] at hrect_le
    exact hrect_le.trans (mul_le_mul_of_nonneg_right hQcut (sq_nonneg _))
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    let P₀ : Finpartition (Finset.univ : Finset V) :=
      { parts := ∅
        supIndep := Finset.supIndep_empty _
        sup_parts := (Finset.eq_empty_of_isEmpty _).symm
        bot_notMem := Finset.notMem_empty ⊥ }
    refine ⟨P₀, by simp [P₀], fun S T ↦ ?_⟩
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    have hT : T = ∅ := Finset.eq_empty_of_isEmpty T
    subst hS hT
    simp [P₀]

/-- **One-sided `IsEpsRegular` rectangle-integral bridge**: if `(X, Y)` is `ε`-regular in `G`
(`ε ≤ 1`), then for all `A ⊆ X`, `B ⊆ Y` with `ε * |X| ≤ |A|` and `ε * |Y| ≤ |B|`, the rectangle
integral of `simpleGraphOfMatrix (uniformOn Set.univ) G` over `A × B` deviates from
`(|A| * |B| / |V|²) * G.edgeDensity X Y` by strictly less than `ε * (|A| * |B| / |V|²)`. -/
theorem rectIntegral_sub_edgeDensity_lt_of_isEpsRegular {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} {X Y A B : Finset V} (hε : ε ≤ 1) (hreg : G.IsEpsRegular ε X Y)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hA : ε * (#X : ℝ) ≤ #A) (hB : ε * (#Y : ℝ) ≤ #B) :
    |(simpleGraphOfMatrix (uniformOn Set.univ) G).toSymmKernel.rectIntegral
          (uniformOn Set.univ) A B -
        ((#A : ℝ) * (#B : ℝ) / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity X Y : ℝ)| <
      ε * ((#A : ℝ) * (#B : ℝ) / (Fintype.card V : ℝ) ^ 2) := by
  have hε_pos : 0 < ε := hreg.pos
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hreg.nonempty_left.card_pos
  have hY_pos : (0 : ℝ) < #Y := Nat.cast_pos.mpr hreg.nonempty_right.card_pos
  have hA_pos : (0 : ℝ) < #A := lt_of_lt_of_le (mul_pos hε_pos hX_pos) hA
  have hB_pos : (0 : ℝ) < #B := lt_of_lt_of_le (mul_pos hε_pos hY_pos) hB
  have hunif : G.IsUniform ε X Y := G.isUniform_of_isEpsRegular hε hreg
  have hdens : |(G.edgeDensity A B : ℝ) - (G.edgeDensity X Y : ℝ)| < ε :=
    hunif hAX hBY (by linarith) (by linarith)
  have hw_pos : 0 < (#A : ℝ) * (#B : ℝ) / (Fintype.card V : ℝ) ^ 2 := by positivity
  rw [rectIntegral_simpleGraphOfMatrix_eq_edgeDensity, ← mul_sub, abs_mul, abs_of_pos hw_pos,
    mul_comm]
  exact mul_lt_mul_of_pos_right hdens hw_pos

/-- Canonical refining-partition block averages of `simpleGraphToGraphon G` converge to
`simpleGraphToGraphon G` in cut norm and satisfy cut-norm contraction. -/
theorem tendsto_cutNorm_countableStepGraphonAvg_simpleGraphToGraphon {n : ℕ}
    (G₁ G₂ : _root_.SimpleGraph (Fin n)) :
    Tendsto (fun k ↦ cutNorm volume
        ((simpleGraphToGraphon G₁).toSymmKernel -
          (countableStepGraphonAvg (simpleGraphToGraphon G₁) k).toSymmKernel))
      atTop (𝓝 0) ∧
      ∀ k : ℕ,
        cutNorm volume
          ((countableStepGraphonAvg (simpleGraphToGraphon G₁) k).toSymmKernel -
            (countableStepGraphonAvg (simpleGraphToGraphon G₂) k).toSymmKernel) ≤
          cutNorm volume
            ((simpleGraphToGraphon G₁).toSymmKernel - (simpleGraphToGraphon G₂).toSymmKernel) := by
  refine ⟨tendsto_cutNorm_sub_countableStepGraphonAvg (simpleGraphToGraphon G₁), fun k ↦ ?_⟩
  rw [countableStepGraphonAvg_def, countableStepGraphonAvg_def]
  exact cutNorm_stepGraphonAvg_sub_stepGraphonAvg_le _ _ _ _

end WeakRegularity

/-! ### 3. Sidorenko's Inequality for Finite Trees and Graphon Transfer -/

section TreeSidorenko

/-- **Finite-graph density in graphon space via `W`-random graph sampling**: for every graphon
`W : Graphon Ω μ` on a probability space and every `0 < ε`, there exists a nonempty finite simple
graph `G : SimpleGraph (Fin n)` (`0 < n`) with `cutDist (simpleGraphToGraphon G) W < ε`. -/
theorem exists_simpleGraph_cutDist_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ G : _root_.SimpleGraph (Fin n), cutDist (simpleGraphToGraphon G) W < ε := by
  have htend := sampleGraph_cutDist_tendsto_inProbability W hε
  have hev := (htend.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)
  obtain ⟨n, hlt1, hn1⟩ := hev.exists
  refine ⟨n, by omega, ?_⟩
  by_contra hnone
  push Not at hnone
  have huniv :
      {G : _root_.SimpleGraph (Fin n) | ε ≤ cutDist (finiteGraphGraphon G) W} = Set.univ := by
    ext G
    simpa [simpleGraphToGraphon_def] using hnone G
  rw [huniv, probReal_univ] at hlt1
  exact lt_irrefl (1 : ℝ) hlt1

private lemma abs_pow_sub_pow_le_of_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  have hmax : max |x| |y| ≤ 1 := by
    rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    exact max_le hx.2 hy.2
  have hpow : max |x| |y| ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (le_max_of_le_left (abs_nonneg x)) hmax
  calc |x ^ k - y ^ k|
      ≤ |x - y| * (k : ℝ) * max |x| |y| ^ (k - 1) := abs_pow_sub_pow_le x y k
    _ ≤ |x - y| * (k : ℝ) * 1 := by gcongr
    _ = (k : ℝ) * |x - y| := by ring

/-- **Graphon characterization of `SimpleGraph.IsSidorenko`**: a finite simple graph `H` satisfies
`H.IsSidorenko` if and only if `t(K₂, W) ^ |E(H)| ≤ t(H, W)` holds for every graphon `W` on every
probability space `(Ω, μ)` in the same universe. -/
theorem isSidorenko_iff_forall_graphon.{u} {U : Type*} [Fintype U] (H : _root_.SimpleGraph U)
    [DecidableRel H.Adj] :
    H.IsSidorenko ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Graphon Ω μ),
        homDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^ H.edgeFinset.card ≤ homDensity H W := by
  refine ⟨fun hH {Ω} _ μ _ W ↦ ?_, fun hW ↦ ?_⟩
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    set e : ℕ := H.edgeFinset.card
    set ε : ℝ := δ / (2 * (e : ℝ) + 1)
    have hden_pos : (0 : ℝ) < 2 * (e : ℝ) + 1 := by positivity
    have hε : 0 < ε := div_pos hδ hden_pos
    obtain ⟨n, hn, G, hcut⟩ := exists_simpleGraph_cutDist_lt W hε
    have hG_sid :
        homDensity (⊤ : _root_.SimpleGraph (Fin 2)) (simpleGraphToGraphon G) ^ e ≤
          homDensity H (simpleGraphToGraphon G) := by
      rw [homDensity_simpleGraphToGraphon _ hn, homDensity_simpleGraphToGraphon _ hn]
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      exact hH.homDensityFin_le G
    have hK2 :
        |homDensity (⊤ : _root_.SimpleGraph (Fin 2)) W -
            homDensity (⊤ : _root_.SimpleGraph (Fin 2)) (simpleGraphToGraphon G)| ≤ ε := by
      have h :=
        abs_homDensity_sub_le_cutDist (⊤ : _root_.SimpleGraph (Fin 2)) W (simpleGraphToGraphon G)
      have hedge2 : (⊤ : _root_.SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
      rw [hedge2, Nat.cast_one, one_mul, cutDist_comm] at h
      exact h.trans hcut.le
    have hpow :
        |homDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^ e -
            homDensity (⊤ : _root_.SimpleGraph (Fin 2)) (simpleGraphToGraphon G) ^ e| ≤
          (e : ℝ) * ε := by
      refine (abs_pow_sub_pow_le_of_mem_Icc
        ⟨homDensity_nonneg _ _, homDensity_le_one _ _⟩
        ⟨homDensity_nonneg _ _, homDensity_le_one _ _⟩ e).trans ?_
      exact mul_le_mul_of_nonneg_left hK2 (Nat.cast_nonneg _)
    have hH_lip :
        |homDensity H (simpleGraphToGraphon G) - homDensity H W| ≤ (e : ℝ) * ε := by
      exact (abs_homDensity_sub_le_cutDist H (simpleGraphToGraphon G) W).trans
        (mul_le_mul_of_nonneg_left hcut.le (Nat.cast_nonneg _))
    have hsum_lt : 2 * (e : ℝ) * ε < δ := by
      rw [show 2 * (e : ℝ) * ε = (2 * (e : ℝ)) * δ / (2 * (e : ℝ) + 1) by
        dsimp [ε]; ring, div_lt_iff₀ hden_pos]
      linarith
    linarith [(abs_le.mp hpow).2, (abs_le.mp hH_lip).2]
  · rw [_root_.SimpleGraph.isSidorenko_iff_fin]
    intro n G
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · by_cases hU : Fintype.card U = 0
      · have hEU : Nat.card H.edgeSet = 0 := by
          rw [Nat.card_eq_fintype_card, H.card_edgeSet]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro edge
          induction edge using Sym2.ind with
          | _ a _ => exact absurd (Fintype.card_pos_iff.mpr ⟨a⟩) (by omega)
        have hI : IsEmpty U := Fintype.card_eq_zero_iff.mp hU
        have hhom : Nat.card (H →g G) = 1 := by
          have : Unique (H →g G) :=
            { default := ⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩
              uniq := fun φ ↦ by ext a; exact isEmptyElim a }
          exact Nat.card_unique
        rw [Nat.card_eq_fintype_card (α := U), hU, hEU, hhom]
        norm_num
      · rw [Nat.card_eq_fintype_card (α := U), Nat.cast_zero, zero_pow hU, zero_mul]
        positivity
    · classical
      let e : ULift.{u} I ≃ᵐ I := MeasurableEquiv.ulift
      let ν : Measure (ULift.{u} I) := Measure.map e.symm volume
      have : IsProbabilityMeasure ν :=
        ⟨by rw [Measure.map_apply e.symm.measurable MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩
      have hmp : MeasurePreserving e ν volume :=
        ⟨e.measurable, by
          rw [Measure.map_map e.measurable e.symm.measurable]
          have hcomp : (e : ULift.{u} I → I) ∘ e.symm = id := funext e.apply_symm_apply
          rw [hcomp, Measure.map_id]⟩
      let W' : Graphon (ULift.{u} I) ν := (simpleGraphToGraphon G).comap e e.measurable ν
      have hineq := hW ν W'
      rw [homDensity_comap _ _ hmp, homDensity_comap _ _ hmp,
        homDensity_simpleGraphToGraphon _ hn, homDensity_simpleGraphToGraphon _ hn,
        homDensityFin_top_fin_two, homDensityFin_def, Fintype.card_fin] at hineq
      have hpos : (0 : ℝ) < (n : ℝ) ^ Fintype.card U := pow_pos (Nat.cast_pos.mpr hn) _
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 * H.edgeFinset.card) :=
        pow_pos (Nat.cast_pos.mpr hn) _
      rw [le_div_iff₀ hpos, div_pow, ← pow_mul, div_mul_eq_mul_div, div_le_iff₀ hpow_pos] at hineq
      rw [Nat.card_eq_fintype_card (α := U), Nat.card_eq_fintype_card (α := G.edgeSet),
        Nat.card_eq_fintype_card (α := H.edgeSet), G.card_edgeSet, H.card_edgeSet]
      linarith

private lemma toDigraph_outDegree_eq_degree {W : Type*} [Fintype W] (G : _root_.SimpleGraph W)
    [DecidableRel G.Adj] (w : W) :
    G.toDigraph.outDegree w = G.degree w := by
  classical
  rw [G.toDigraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext z
  simp [_root_.SimpleGraph.mem_neighborFinset]

private lemma natCard_neighborSet_eq_degree {U : Type*} [Fintype U] (T : _root_.SimpleGraph U)
    [DecidableRel T.Adj] (u : U) :
    Nat.card (T.neighborSet u) = T.degree u := by
  rw [Nat.card_eq_fintype_card, ← T.card_neighborFinset_eq_degree, T.neighborFinset_def,
    Set.toFinset_card]

private lemma degree_entropy_lower_bound {W : Type*} [Fintype W] (G : _root_.SimpleGraph W)
    [DecidableRel G.Adj] (hN : 0 < Fintype.card W) (hm : 0 < G.edgeFinset.card) :
    let M : ℝ := 2 * (G.edgeFinset.card : ℝ)
    Real.log M - Real.log (Fintype.card W : ℝ) ≤
      (∑ w : W, (G.degree w : ℝ) * Real.log (G.degree w : ℝ)) / M := by
  classical
  set N : ℕ := Fintype.card W
  set M : ℝ := 2 * (G.edgeFinset.card : ℝ)
  set L : ℝ := (∑ w : W, (G.degree w : ℝ) * Real.log (G.degree w : ℝ)) / M
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM_pos : 0 < M := by positivity
  have hsum_deg : ∑ w : W, (G.degree w : ℝ) = M := by
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  let Spos : Finset W := Finset.univ.filter fun w ↦ 0 < G.degree w
  have hSpos_sum : ∑ w ∈ Spos, (G.degree w : ℝ) = M := by
    rw [← hsum_deg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : 0 < G.degree w
    · simp [hw]
    · have hw0 : G.degree w = 0 := Nat.eq_zero_of_not_pos hw
      simp [hw0]
  have hSpos_L : (∑ w ∈ Spos, (G.degree w : ℝ) * Real.log (G.degree w : ℝ)) / M = L := by
    dsimp [L]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : 0 < G.degree w
    · simp [hw]
    · have hw0 : G.degree w = 0 := Nat.eq_zero_of_not_pos hw
      simp [hw0]
  have hterm : ∀ w ∈ Spos,
      ((G.degree w : ℝ) / M) * (Real.log M - Real.log N - Real.log (G.degree w : ℝ)) ≤
        1 / (N : ℝ) - (G.degree w : ℝ) / M := by
    intro w hw
    have hdw : 0 < (G.degree w : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hw).2
    have hlog := Real.log_le_sub_one_of_pos (div_pos hM_pos (mul_pos hN_pos hdw))
    rw [Real.log_div hM_pos.ne' (mul_pos hN_pos hdw).ne',
      Real.log_mul hN_pos.ne' hdw.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hdw.le hM_pos.le)
    have hrhs : ((G.degree w : ℝ) / M) * (M / ((N : ℝ) * (G.degree w : ℝ)) - 1) =
        1 / (N : ℝ) - (G.degree w : ℝ) / M := by
      field_simp
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs :
      (∑ w ∈ Spos, ((G.degree w : ℝ) / M) *
          (Real.log M - Real.log N - Real.log (G.degree w : ℝ))) =
        (Real.log M - Real.log N) - L := by
    rw [← hSpos_L]
    have hsplit : ∀ w ∈ Spos,
        ((G.degree w : ℝ) / M) * (Real.log M - Real.log N - Real.log (G.degree w : ℝ)) =
          ((G.degree w : ℝ) * (Real.log M - Real.log N)) / M -
            ((G.degree w : ℝ) * Real.log (G.degree w : ℝ)) / M :=
      fun w _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_mul, hSpos_sum, mul_div_cancel_left₀ _ hM_pos.ne']
  have hrhs : (∑ w ∈ Spos, (1 / (N : ℝ) - (G.degree w : ℝ) / M)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, hSpos_sum,
      div_self hM_pos.ne']
    have hcardS : (#Spos : ℝ) ≤ N := by exact_mod_cast Finset.card_le_univ Spos
    have hdiv1 : (#Spos : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hN_pos]
      exact hcardS
    linarith
  linarith

private lemma gibbs_entropy_le_log_card {α : Type*} [Fintype α] [Nonempty α]
    (P : α → ℝ) (hP_pos : ∀ a, 0 < P a) (hP_sum : ∑ a, P a = 1) :
    -∑ a : α, P a * Real.log (P a) ≤ Real.log (Fintype.card α : ℝ) := by
  set K : ℝ := (Fintype.card α : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ a : α, P a * (-Real.log K - Real.log (P a)) ≤ 1 / K - P a := by
    intro a
    have hPa := hP_pos a
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos hK_pos hPa))
    rw [Real.log_div one_ne_zero (mul_pos hK_pos hPa).ne', Real.log_one,
      Real.log_mul hK_pos.ne' hPa.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hPa.le
    have hrhs : P a * (1 / (K * P a) - 1) = 1 / K - P a := by field_simp
    linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
  have hrhs : (∑ a : α, (1 / K - P a)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hP_sum]
    change K * (1 / K) - 1 = 0
    field_simp
    ring
  have hlhs : (∑ a : α, P a * (-Real.log K - Real.log (P a))) =
      -Real.log K - ∑ a : α, P a * Real.log (P a) := by
    have hsp : ∀ a : α,
        P a * (-Real.log K - Real.log (P a)) = -(P a * Real.log K) - P a * Real.log (P a) :=
      fun _ ↦ by ring
    simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hP_sum,
      one_mul]
  linarith

/-- **Sidorenko's theorem for all finite trees**: every finite tree `T : SimpleGraph U` satisfies
`T.IsSidorenko`. -/
theorem isSidorenko_of_isTree {U : Type*} [Finite U] {T : _root_.SimpleGraph U} (hT : T.IsTree) :
    T.IsSidorenko := by
  classical
  let _ := Fintype.ofFinite U
  have : Nonempty U := hT.connected.nonempty
  set n : ℕ := Fintype.card U
  set e : ℕ := T.edgeFinset.card
  have hne_eq : e + 1 = n := hT.card_edgeFinset
  rcases Nat.eq_zero_or_pos e with he0 | he_pos
  · have hbot : T = ⊥ := by
      ext u v
      simp only [_root_.SimpleGraph.bot_adj, iff_false]
      intro huv
      have hmem : s(u, v) ∈ T.edgeFinset := T.mem_edgeFinset.mpr huv
      have hempty : T.edgeFinset = ∅ := Finset.card_eq_zero.mp he0
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    rw [hbot]
    intro V _ G
    exact _root_.SimpleGraph.isSidorenko_bot U G
  · rw [_root_.SimpleGraph.isSidorenko_iff_edgeFinset.{_, 0}]
    intro W _ G _
    set N : ℕ := Fintype.card W
    set m : ℕ := G.edgeFinset.card
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · change (N : ℝ) ^ n * (2 * (m : ℝ)) ^ e ≤ (Nat.card (T →g G) : ℝ) * (N : ℝ) ^ (2 * e)
      rw [hm0, Nat.cast_zero, mul_zero, zero_pow he_pos.ne', mul_zero]
      positivity
    · have hN_pos_nat : 0 < N := by
        obtain ⟨edge, hedge⟩ := Finset.card_pos.mp hm_pos
        induction edge using Sym2.ind with
        | _ a _ => exact Fintype.card_pos_iff.mpr ⟨a⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
      set M : ℝ := 2 * (m : ℝ)
      have hM_pos : 0 < M := by positivity
      have hn_ge2 : 2 ≤ n := by omega
      have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hdegT_ge1 : ∀ u : U, 1 ≤ T.degree u :=
        fun u ↦ hT.minDegree_eq_one_of_nontrivial ▸ T.minDegree_le_degree u
      let RelHomTG := {f : U → W // PaperLib.SimpleGraph.IsRelHom T G.toDigraph.Adj f}
      have hcard_hom : Nat.card (T →g G) = Fintype.card RelHomTG := by
        rw [← Nat.card_eq_fintype_card]
        refine Nat.card_congr
          ((PaperLib.SimpleGraph.homEquivIsRelHom T G).trans
            (Equiv.subtypeEquivRight fun f ↦ ?_))
        simp only [PaperLib.SimpleGraph.isRelHom_iff, _root_.SimpleGraph.toDigraph_adj]
      let wT : RelHomTG → ℝ :=
        fun f ↦ ∏ u : U, (G.degree (f.1 u) : ℝ) ^ (1 - (T.degree u : ℤ))
      have hid_gen : ∀ (v : U) (g : W → ℝ),
          ∑ f : RelHomTG, wT f * g (f.1 v) = ∑ w : W, (G.degree w : ℝ) * g w := by
        intro v g
        have hraw := hT.sum_degree_zpow_mul_isRelHom v G.isSymmetric_toDigraph g
        simp_rw [toDigraph_outDegree_eq_degree, natCard_neighborSet_eq_degree] at hraw
        exact hraw
      have hsum_deg : ∑ w : W, (G.degree w : ℝ) = M := by
        rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
      obtain ⟨u₀⟩ := ‹Nonempty U›
      have hsum_wT : ∑ f : RelHomTG, wT f = M := by
        simpa [hsum_deg] using hid_gen u₀ (fun _ ↦ 1)
      have hdegG_pos : ∀ (f : RelHomTG) (u : U), 0 < (G.degree (f.1 u) : ℝ) := by
        intro f u
        obtain ⟨u', hu'⟩ := (T.degree_pos_iff_exists_adj u).mp (by have := hdegT_ge1 u; omega)
        have hadj : G.Adj (f.1 u) (f.1 u') := f.2 hu'
        exact Nat.cast_pos.mpr ((G.degree_pos_iff_exists_adj (f.1 u)).mpr ⟨f.1 u', hadj⟩)
      have hwT_pos : ∀ f : RelHomTG, 0 < wT f :=
        fun f ↦ Finset.prod_pos fun u _ ↦ zpow_pos (hdegG_pos f u) _
      let P : RelHomTG → ℝ := fun f ↦ wT f / M
      have hP_pos : ∀ f : RelHomTG, 0 < P f := fun f ↦ div_pos (hwT_pos f) hM_pos
      have hP_sum : ∑ f : RelHomTG, P f = 1 := by
        simp only [P, ← Finset.sum_div, hsum_wT, div_self hM_pos.ne']
      have : Nonempty RelHomTG := by
        by_contra hnone
        rw [not_nonempty_iff] at hnone
        simp at hP_sum
      set K : ℝ := (Fintype.card RelHomTG : ℝ)
      have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
      -- Step A: Degree-distribution entropy lower bound
      set L : ℝ := (∑ w : W, (G.degree w : ℝ) * Real.log (G.degree w : ℝ)) / M
      have hineqA : Real.log M - Real.log N ≤ L :=
        degree_entropy_lower_bound G hN_pos_nat hm_pos
      -- Step B: Gibbs relative-entropy bound on RelHomTG
      have hineqB : -∑ f : RelHomTG, P f * Real.log (P f) ≤ Real.log K :=
        gibbs_entropy_le_log_card P hP_pos hP_sum
      -- Step C: Evaluate -∑ P(f) log P(f) via the leaf-peeling identity
      have hentropy :
          -∑ f : RelHomTG, P f * Real.log (P f) = Real.log M + ((e : ℝ) - 1) * L := by
        have hlogP : ∀ f : RelHomTG,
            Real.log (P f) =
              (∑ u : U, (1 - (T.degree u : ℝ)) * Real.log (G.degree (f.1 u) : ℝ)) -
                Real.log M := by
          intro f
          rw [Real.log_div (hwT_pos f).ne' hM_pos.ne']
          congr 1
          rw [Real.log_prod (fun u _ ↦ (zpow_pos (hdegG_pos f u) _).ne')]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Real.log_zpow]
          push_cast
          rfl
        have hsp : ∀ f : RelHomTG,
            -(P f * Real.log (P f)) =
              P f * Real.log M +
                ∑ u : U, ((T.degree u : ℝ) - 1) * (P f * Real.log (G.degree (f.1 u) : ℝ)) := by
          intro f
          rw [hlogP f, mul_sub, Finset.mul_sum]
          have hsum_neg :
              -(∑ u : U, P f * ((1 - (T.degree u : ℝ)) * Real.log (G.degree (f.1 u) : ℝ))) =
                ∑ u : U, ((T.degree u : ℝ) - 1) * (P f * Real.log (G.degree (f.1 u) : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          linarith
        rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun f _ ↦ hsp f,
          Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum, one_mul, Finset.sum_comm]
        congr 1
        have hinner : ∀ u : U,
            (∑ f : RelHomTG, ((T.degree u : ℝ) - 1) * (P f * Real.log (G.degree (f.1 u) : ℝ))) =
              ((T.degree u : ℝ) - 1) * L := by
          intro u
          rw [← Finset.mul_sum]
          congr 1
          simp only [P, div_mul_eq_mul_div, ← Finset.sum_div]
          rw [hid_gen u (fun w ↦ Real.log (G.degree w : ℝ))]
        rw [Finset.sum_congr rfl fun u _ ↦ hinner u, ← Finset.sum_mul]
        congr 1
        have hdeg_sum : (∑ u : U, (T.degree u : ℝ)) = 2 * (e : ℝ) := by
          rw [← Nat.cast_sum, T.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
        rw [Finset.sum_sub_distrib, hdeg_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one]
        have hn_real : (n : ℝ) = (e : ℝ) + 1 := by exact_mod_cast hne_eq.symm
        change 2 * (e : ℝ) - (n : ℝ) = (e : ℝ) - 1
        linarith
      have he1_nn : 0 ≤ (e : ℝ) - 1 := by
        have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
        linarith
      have hlog_main :
          (n : ℝ) * Real.log N + (e : ℝ) * Real.log M ≤
            Real.log K + ((2 * e : ℕ) : ℝ) * Real.log N := by
        have hmulL := mul_le_mul_of_nonneg_left hineqA he1_nn
        have hn_real : (n : ℝ) = (e : ℝ) + 1 := by exact_mod_cast hne_eq.symm
        have halg : (n : ℝ) * Real.log N + (e : ℝ) * Real.log M =
            Real.log M + ((e : ℝ) - 1) * (Real.log M - Real.log N) +
              ((2 * e : ℕ) : ℝ) * Real.log N := by
          rw [hn_real]
          push_cast
          ring
        linarith [hineqB, hentropy, hmulL, halg]
      have hlhs_pos : 0 < (N : ℝ) ^ n * M ^ e := by positivity
      have hrhs_pos : 0 < K * (N : ℝ) ^ (2 * e) := by positivity
      have hlog_pow :
          Real.log ((N : ℝ) ^ n * M ^ e) ≤ Real.log (K * (N : ℝ) ^ (2 * e)) := by
        rw [Real.log_mul (pow_pos hN_pos n).ne' (pow_pos hM_pos e).ne',
          Real.log_mul hK_pos.ne' (pow_pos hN_pos (2 * e)).ne',
          Real.log_pow, Real.log_pow, Real.log_pow]
        exact hlog_main
      have hexp_ineq := (Real.log_le_log_iff hlhs_pos hrhs_pos).mp hlog_pow
      rwa [hcard_hom]

/-- **Graphon tree-to-star homomorphism upper bound**: for any finite tree `T : SimpleGraph U`,
center `r : U`, and graphon `W : Graphon Ω μ`, `homDensity T W ≤ homDensity (starGraph r) W`. -/
theorem homDensity_le_starGraph_of_isTree {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype U] [DecidableEq U] {T : _root_.SimpleGraph U}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : U) (W : Graphon Ω μ) :
    homDensity T W ≤ homDensity (_root_.SimpleGraph.starGraph r) W := by
  classical
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set k : ℕ := T.edgeFinset.card + (_root_.SimpleGraph.starGraph r).edgeFinset.card
  set ε : ℝ := δ / ((k : ℝ) + 1)
  have hden_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden_pos
  obtain ⟨n, hn, G, hcut⟩ := exists_simpleGraph_cutDist_lt W hε
  have hG_le :
      homDensity T (simpleGraphToGraphon G) ≤
        homDensity (_root_.SimpleGraph.starGraph r) (simpleGraphToGraphon G) := by
    rw [homDensity_simpleGraphToGraphon _ hn, homDensity_simpleGraphToGraphon _ hn,
      homDensityFin_def, homDensityFin_def]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    exact_mod_cast hT.card_hom_le_starGraph r G
  have h1 : |homDensity T W - homDensity T (simpleGraphToGraphon G)| ≤
      (T.edgeFinset.card : ℝ) * ε := by
    refine (abs_homDensity_sub_le_cutDist T W (simpleGraphToGraphon G)).trans ?_
    rw [cutDist_comm]
    exact mul_le_mul_of_nonneg_left hcut.le (Nat.cast_nonneg _)
  have h2 : |homDensity (_root_.SimpleGraph.starGraph r) (simpleGraphToGraphon G) -
      homDensity (_root_.SimpleGraph.starGraph r) W| ≤
      ((_root_.SimpleGraph.starGraph r).edgeFinset.card : ℝ) * ε :=
    (abs_homDensity_sub_le_cutDist (_root_.SimpleGraph.starGraph r)
      (simpleGraphToGraphon G) W).trans
      (mul_le_mul_of_nonneg_left hcut.le (Nat.cast_nonneg _))
  have hk_eq : (T.edgeFinset.card : ℝ) * ε +
      ((_root_.SimpleGraph.starGraph r).edgeFinset.card : ℝ) * ε = (k : ℝ) * ε := by
    dsimp [k]
    push_cast
    ring
  have hlt : (k : ℝ) * ε < δ := by
    rw [show (k : ℝ) * ε = (k : ℝ) * δ / ((k : ℝ) + 1) by dsimp [ε]; ring,
      div_lt_iff₀ hden_pos]
    linarith
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).2, hk_eq]

/-- **Two-sided tree homomorphism-density graphon sandwich** (`treeHomDensity_sidorenko_bridge`):
for every finite tree `T : SimpleGraph U`, center vertex `r : U`, and graphon `W : Graphon Ω μ`,
`t(K₂, W) ^ |E(T)| ≤ t(T, W) ≤ t(starGraph r, W)`. -/
theorem treeHomDensity_sidorenko_bridge {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype U] [DecidableEq U] {T : _root_.SimpleGraph U}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : U) (W : Graphon Ω μ) :
    homDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^ T.edgeFinset.card ≤ homDensity T W ∧
      homDensity T W ≤ homDensity (_root_.SimpleGraph.starGraph r) W := by
  classical
  exact ⟨(isSidorenko_iff_forall_graphon T).mp (isSidorenko_of_isTree hT) μ W,
    homDensity_le_starGraph_of_isTree hT r W⟩

/-- **Degree-moment sandwich for `(k + 1)`-vertex trees**: for any tree `T` on `Fin (k + 1)` and
graphon `W : Graphon Ω μ`, `(∫ x, W.degree x ∂μ) ^ k ≤ homDensity T W ≤ ∫ x, W.degree x ^ k ∂μ`. -/
theorem homDensity_tree_degree_moment_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {T : _root_.SimpleGraph (Fin (k + 1))}
    [DecidableRel T.Adj] (hT : T.IsTree) (W : Graphon Ω μ) :
    (∫ x, W.degree x ∂μ) ^ k ≤ homDensity T W ∧ homDensity T W ≤ ∫ x, W.degree x ^ k ∂μ := by
  classical
  obtain ⟨hlo, hhi⟩ := treeHomDensity_sidorenko_bridge hT (0 : Fin (k + 1)) W
  have hedge : T.edgeFinset.card = k := by
    have hc := hT.card_edgeFinset
    rw [Fintype.card_fin] at hc
    omega
  rw [hedge, ← W.integral_degree] at hlo
  exact ⟨hlo, hhi.trans_eq (homDensity_starGraph W k)⟩

/-- Non-bipartite counterexample: the triangle `K₃ = (⊤ : SimpleGraph (Fin 3))` violates the
graphon Sidorenko lower bound on `simpleGraphToGraphon (⊤ : SimpleGraph (Fin 2))`, where
`t(K₃, W_{K₂}) = 0 < 1 / 8 = t(K₂, W_{K₂}) ^ 3`. -/
theorem triangle_homDensity_lt_completeGraph_fin_two :
    let W := simpleGraphToGraphon (⊤ : _root_.SimpleGraph (Fin 2))
    homDensity (⊤ : _root_.SimpleGraph (Fin 3)) W = 0 ∧
      homDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^
          (⊤ : _root_.SimpleGraph (Fin 3)).edgeFinset.card = 1 / 8 ∧
      homDensity (⊤ : _root_.SimpleGraph (Fin 3)) W <
        homDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^
          (⊤ : _root_.SimpleGraph (Fin 3)).edgeFinset.card := by
  intro W
  have hK3 : homDensity (⊤ : _root_.SimpleGraph (Fin 3)) W = 0 := by
    rw [homDensity_simpleGraphToGraphon _ (by decide), homDensityFin_top_fin_three]
    have hcl : #((⊤ : _root_.SimpleGraph (Fin 2)).cliqueFinset 3) = 0 := by decide
    simp [hcl]
  have hK2 : homDensity (⊤ : _root_.SimpleGraph (Fin 2)) W = 1 / 2 := by
    rw [homDensity_top_fin_two_simpleGraphToGraphon]
    have he2 : (⊤ : _root_.SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    rw [he2]
    norm_num
  have he3 : (⊤ : _root_.SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  refine ⟨hK3, ?_, ?_⟩
  · rw [hK2, he3]
    norm_num
  · rw [hK3, hK2, he3]
    norm_num

end TreeSidorenko

end PaperLib.SimpleGraph.GraphonInterop

end
