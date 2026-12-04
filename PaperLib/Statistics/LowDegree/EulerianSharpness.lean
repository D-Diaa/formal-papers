module

public import PaperLib.Statistics.LowDegree.Conjecture

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Eulerian Graph Sharpness Counterexample for Un-Noised Low-Degree Hardness

This module constructs, under standard Lean axioms, the canonical sharpness counterexample proving
that $\delta$-edge resampling noise (`SimpleGraph.edgeResampleMeasure`) is essential in
`SimpleGraph.HopkinsLowDegreeConjecture`:

- `SimpleGraph.evenDegreeGraphs`, `SimpleGraph.eulerianMeasure`: the uniform probability
  distribution $\nu^{\mathrm{Eul}}_n$ on all Eulerian (everywhere even-degree) simple graphs on
  `Fin n`, proved vertex-permutation invariant (`isVertexPermInvariant_eulerianMeasure`).
- `SimpleGraph.evenDegreeLanguage`, `SimpleGraph.inP_evenDegreeLanguage`: the decision language of
  even-degree simple graphs lies in deterministic polynomial time `InP encodeFinGraph` and
  separates `G(n, 1/2)` from `eulerianMeasure n` with $\mathrm{Type\ I} + \mathrm{Type\ II}$ risk
  at most $2^{-(n - 1)}$ (`hasDetPolyTimeStrongDetector_half_eulerianMeasure`,
  `hasPolyTimeStrongDetector_half_eulerianMeasure`).
- `SimpleGraph.integral_graphChar_half_eulerianMeasure`,
  `SimpleGraph.probNorm_lowDegreeLikelihoodRatio_half_eulerianMeasure`: via an odd triangle-edge
  flip involution, $\mathbb{E}_{G \sim \nu^{\mathrm{Eul}}_n}[\chi_S(G)] = 0$ for every
  $1 \le |S| \le n - 2$ at baseline $q = 1/2$, so $\|L_{\le D}(1/2, \nu^{\mathrm{Eul}}_n)\| = 1$
  for every $D \le n - 2$.
- `SimpleGraph.not_forall_isLowDegreeHard_eulerian`: unconditional refutation (under standard Lean
  axioms) of the un-noised analogue of Hopkins's conjecture at $D(n) = n - 2 \ge (\log n)^2$.

## Main declarations

- `SimpleGraph.evenDegreeGraphs`, `SimpleGraph.eulerianMeasure`,
  `SimpleGraph.isVertexPermInvariant_eulerianMeasure`, `SimpleGraph.evenDegreeLanguage`,
  `SimpleGraph.inP_evenDegreeLanguage`,
  `SimpleGraph.hasDetPolyTimeStrongDetector_half_eulerianMeasure`,
  `SimpleGraph.hasPolyTimeStrongDetector_half_eulerianMeasure`,
  `SimpleGraph.integral_graphChar_half_eulerianMeasure`,
  `SimpleGraph.probNorm_lowDegreeLikelihoodRatio_half_eulerianMeasure`,
  `SimpleGraph.not_forall_isLowDegreeHard_eulerian`.
-/

@[expose] public section

open scoped Finset BigOperators

namespace SimpleGraph

open Computability MeasureTheory ProbabilityTheory

private lemma even_degree_iff_of_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (f₁ f₂ : Fintype (G.neighborSet v)) :
    Even (@SimpleGraph.degree V G v f₁) ↔ Even (@SimpleGraph.degree V G v f₂) := by
  have hdeg : @SimpleGraph.degree V G v f₁ = @SimpleGraph.degree V G v f₂ := by
    simp only [SimpleGraph.degree]
    exact congrArg Finset.card (Finset.ext fun w ↦ by simp [mem_neighborFinset])
  rw [hdeg]

private lemma degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) : G.degree z = ∑ y : V, if G.Adj z y then (1 : ℕ) else 0 := by
  rw [SimpleGraph.degree, ← Finset.card_filter]
  congr 1
  ext y
  simp [mem_neighborFinset]

/-- The finite set of all Eulerian (even-degree at every vertex) simple graphs on `Fin n`. -/
noncomputable def evenDegreeGraphs (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  let _ := Classical.decEq (SimpleGraph (Fin n))
  let _ := Classical.propDecidable
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter fun G ↦
    let _ := Classical.decRel G.Adj
    ∀ v : Fin n, Even (G.degree v)

lemma mem_evenDegreeGraphs_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ evenDegreeGraphs n ↔ ∀ v : Fin n, Even (G.degree v) := by
  classical
  simp only [evenDegreeGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun v ↦ even_degree_iff_of_fintype G v _ _

lemma bot_mem_evenDegreeGraphs (n : ℕ) : (⊥ : SimpleGraph (Fin n)) ∈ evenDegreeGraphs n := by
  classical
  rw [mem_evenDegreeGraphs_iff]
  intro v
  simp

/-- The uniform probability measure on all Eulerian simple graphs on `Fin n`. -/
noncomputable def eulerianMeasure (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  ProbabilityTheory.uniformOn (evenDegreeGraphs n : Set (SimpleGraph (Fin n)))

lemma eulerianMeasure_def (n : ℕ) :
    eulerianMeasure n =
      ProbabilityTheory.uniformOn (evenDegreeGraphs n : Set (SimpleGraph (Fin n))) := rfl

instance instIsProbabilityMeasureEulerianMeasure (n : ℕ) :
    IsProbabilityMeasure (eulerianMeasure n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (evenDegreeGraphs n).finite_toSet
    ⟨⊥, by simpa using bot_mem_evenDegreeGraphs n⟩

private lemma degree_comap_perm {V : Type*} [Fintype V] (π : Equiv.Perm V)
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G.comap ⇑π).Adj] (v : V) :
    (G.comap ⇑π).degree v = G.degree (π v) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun w _ ↦ π w) ?_ ?_ ?_
  · intro w hw
    simpa [mem_neighborFinset, SimpleGraph.comap_adj] using hw
  · intro w₁ _ w₂ _ hEq; exact π.injective hEq
  · intro u hu
    refine ⟨π.symm u, ?_, π.apply_symm_apply u⟩
    simpa [mem_neighborFinset, SimpleGraph.comap_adj] using hu

/-- `eulerianMeasure n` is vertex-permutation invariant for every `n`. -/
theorem isVertexPermInvariant_eulerianMeasure (n : ℕ) :
    IsVertexPermInvariant (eulerianMeasure n) := by
  refine isVertexPermInvariant_uniformOn fun π G ↦ ?_
  classical
  simp only [Finset.mem_coe, mem_evenDegreeGraphs_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (π.symm v)
    rwa [degree_comap_perm π G (π.symm v), π.apply_symm_apply v] at hv
  · rw [degree_comap_perm π G v]
    exact h (π v)

/-- The canonical decision language of finite simple graphs all of whose vertices have even degree.
-/
def evenDegreeLanguage : Set FinGraph :=
  {J : FinGraph | let _ := Classical.decRel J.2.Adj; ∀ v : Fin J.1, Even (J.2.degree v)}

@[simp, grind =]
lemma mem_evenDegreeLanguage_iff (J : FinGraph) [DecidableRel J.2.Adj] :
    J ∈ evenDegreeLanguage ↔ ∀ v : Fin J.1, Even (J.2.degree v) := by
  change (let _ := Classical.decRel J.2.Adj; ∀ v : Fin J.1, Even (J.2.degree v)) ↔ _
  exact forall_congr' fun v ↦ even_degree_iff_of_fintype J.2 v _ _

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (J : FinGraph) (i j : Fin J.1) :
    (encodeFinGraph J).getD (i.1 * J.1 + j.1) false =
      let _ := Classical.decRel J.2.Adj; decide (J.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := J.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

/-- Recognizing `evenDegreeLanguage` belongs to `Computability.InP SimpleGraph.encodeFinGraph`. -/
theorem inP_evenDegreeLanguage : InP encodeFinGraph evenDegreeLanguage := by
  let encU := encodeProdList encodeFinGraph unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hbits : ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool) encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn : ComputableInPolyTime encodeFinGraph unaryUnit (fun J : FinGraph ↦ J.1) :=
    ((computableInPolyTime_length encodeFinGraph).comp computableInPolyTime_isqrt_unary).of_eq
      fun J ↦ by simp [length_encodeFinGraph, Nat.sqrt_eq]
  have hf : ComputableInPolyTime encU unaryUnit (fun p : FinGraph × ℕ ↦ p.1.1) :=
    (computableInPolyTime_fst encodeFinGraph unaryUnit).comp hn
  have hbitsU : ComputableInPolyTime encU (id : List Bool → List Bool)
      (fun p : FinGraph × ℕ ↦ encodeFinGraph p.1) :=
    (computableInPolyTime_fst encodeFinGraph unaryUnit).comp hbits
  have hbitsUV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q : (FinGraph × ℕ) × ℕ ↦ encodeFinGraph q.1.1) :=
    (computableInPolyTime_fst encU unaryUnit).comp hbitsU
  have huUV : ComputableInPolyTime encUV unaryUnit (fun q : (FinGraph × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst encU unaryUnit).comp
      (computableInPolyTime_snd encodeFinGraph unaryUnit)
  have hnUV : ComputableInPolyTime encUV unaryUnit (fun q : (FinGraph × ℕ) × ℕ ↦ q.1.1.1) :=
    (computableInPolyTime_fst encU unaryUnit).comp hf
  have hvUV : ComputableInPolyTime encUV unaryUnit (fun q : (FinGraph × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encU unaryUnit
  have hidxUV : ComputableInPolyTime encUV unaryUnit
      (fun q : (FinGraph × ℕ) × ℕ ↦ q.1.2 * q.1.1.1 + q.2) :=
    (((huUV.prodMk hnUV).comp computableInPolyTime_mul_unary).prodMk hvUV).comp
      computableInPolyTime_add_unary
  have hadjUV : ComputableInPolyTime encUV encodeBool
      (fun q : (FinGraph × ℕ) × ℕ ↦ (encodeFinGraph q.1.1).getD (q.1.2 * q.1.1.1 + q.2) false) :=
    (hbitsUV.prodMk hidxUV).comp computableInPolyTime_list_getD
  have hdeg : ComputableInPolyTime encU unaryUnit
      (fun p : FinGraph × ℕ ↦
        ((List.range p.1.1).filter
          (fun v ↦ (encodeFinGraph p.1).getD (p.2 * p.1.1 + v) false)).length) :=
    hf.count_lt hadjUV
  have hmod : ComputableInPolyTime encU unaryUnit
      (fun p : FinGraph × ℕ ↦
        ((List.range p.1.1).filter
          (fun v ↦ (encodeFinGraph p.1).getD (p.2 * p.1.1 + v) false)).length % 2) :=
    (hdeg.prodMk (computableInPolyTime_const encU unaryUnit 2)).comp
      computableInPolyTime_mod_unary
  have heven : ComputableInPolyTime encU encodeBool
      (fun p : FinGraph × ℕ ↦
        decide
          (((List.range p.1.1).filter
            (fun v ↦ (encodeFinGraph p.1).getD (p.2 * p.1.1 + v) false)).length % 2 = 0)) :=
    (hmod.prodMk (computableInPolyTime_const encU unaryUnit 0)).comp
      computableInPolyTime_eq_unary
  refine inP_iff.mpr ⟨_, fun J ↦ ?_, hn.forall_lt heven⟩
  classical
  simp only [mem_evenDegreeLanguage_iff, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  have hdegEq : ∀ u : Fin J.1,
      ((List.range J.1).filter
        (fun v ↦ (encodeFinGraph J).getD (u.1 * J.1 + v) false)).length = J.2.degree u := by
    intro u
    have hflt :
        (List.range J.1).filter (fun v ↦ (encodeFinGraph J).getD (u.1 * J.1 + v) false) =
          (List.range J.1).filter
            (fun v ↦ if h : v < J.1 then decide (J.2.Adj u ⟨v, h⟩) else false) := by
      refine List.filter_congr fun v hv ↦ ?_
      have hlt : v < J.1 := List.mem_range.mp hv
      rw [encodeFinGraph_getD_entry J u ⟨v, hlt⟩]
      simp only [hlt, ↓reduceDIte]
    rw [hflt, count_range_finset_filter J.1 (fun v ↦ decide (J.2.Adj u v)), SimpleGraph.degree]
    congr 1; ext v; simp [mem_neighborFinset]
  exact ⟨fun h u hu ↦ Nat.even_iff.mp (by rw [hdegEq ⟨u, hu⟩]; exact h ⟨u, hu⟩),
    fun h u ↦ by rw [Nat.even_iff, ← hdegEq u]; exact h u.1 u.2⟩

private lemma evenDegreeGraphs_succ_card_le (m : ℕ) :
    (evenDegreeGraphs (m + 1)).card ≤ 2 ^ (m.choose 2) := by
  classical
  have hinj : ∀ G₁ ∈ evenDegreeGraphs (m + 1), ∀ G₂ ∈ evenDegreeGraphs (m + 1),
      G₁.comap Fin.succ = G₂.comap Fin.succ → G₁ = G₂ := by
    intro G₁ h1 G₂ h2 hEq
    rw [mem_evenDegreeGraphs_iff] at h1 h2
    have h12 : ∀ a b : Fin m, G₁.Adj a.succ b.succ ↔ G₂.Adj a.succ b.succ := fun a b ↦ by
      have hc := congrArg (fun H : SimpleGraph (Fin m) ↦ H.Adj a b) hEq
      simpa using hc
    have h0 : ∀ a : Fin m, G₁.Adj 0 a.succ ↔ G₂.Adj 0 a.succ := fun a ↦ by
      have hd1 := h1 a.succ
      have hd2 := h2 a.succ
      have hsplit : ∀ (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj],
          G.degree a.succ =
            (if G.Adj 0 a.succ then 1 else 0) +
              ((Finset.univ : Finset (Fin m)).filter (fun b ↦ G.Adj a.succ b.succ)).card := by
        intro G _
        simp only [SimpleGraph.degree]
        have hpart : G.neighborFinset a.succ =
            (Finset.univ.filter (fun v : Fin (m + 1) ↦ v = 0 ∧ G.Adj a.succ v)) ∪
              (Finset.univ.filter (fun v : Fin (m + 1) ↦ v ≠ 0 ∧ G.Adj a.succ v)) := by
          ext v; simp [mem_neighborFinset]; tauto
        have hdisj : Disjoint
            (Finset.univ.filter (fun v : Fin (m + 1) ↦ v = 0 ∧ G.Adj a.succ v))
            (Finset.univ.filter (fun v : Fin (m + 1) ↦ v ≠ 0 ∧ G.Adj a.succ v)) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2; simp_all
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        congr 1
        · by_cases hga : G.Adj 0 a.succ
          · have hset : Finset.univ.filter (fun v : Fin (m + 1) ↦ v = 0 ∧ G.Adj a.succ v) =
                {0} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, hv ▸ hga.symm⟩⟩
            rw [hset, Finset.card_singleton]
            simp [hga]
          · have hset : Finset.univ.filter (fun v : Fin (m + 1) ↦ v = 0 ∧ G.Adj a.succ v) =
                ∅ := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro hv
              rw [hv]
              exact fun hadj ↦ hga hadj.symm
            rw [hset, Finset.card_empty]
            simp [hga]
        · refine Finset.card_bij (fun v _ ↦ Fin.pred v (by simp_all)) ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            simpa [Fin.succ_pred] using hv.2
          · intro v₁ hv₁ v₂ hv₂ hEq'
            have hv1n : v₁ ≠ 0 := (Finset.mem_filter.mp hv₁).2.1
            have hv2n : v₂ ≠ 0 := (Finset.mem_filter.mp hv₂).2.1
            rw [← Fin.succ_pred v₁ hv1n, ← Fin.succ_pred v₂ hv2n, hEq']
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact ⟨b.succ, by simp [hb, Fin.succ_ne_zero], by simp⟩
      have hev1 : Even ((if G₁.Adj 0 a.succ then 1 else 0) +
          ((Finset.univ : Finset (Fin m)).filter (fun b ↦ G₁.Adj a.succ b.succ)).card) := by
        simpa [← hsplit G₁] using hd1
      have hev2 : Even ((if G₂.Adj 0 a.succ then 1 else 0) +
          ((Finset.univ : Finset (Fin m)).filter (fun b ↦ G₂.Adj a.succ b.succ)).card) := by
        simpa [← hsplit G₂] using hd2
      have hcardEq :
          ((Finset.univ : Finset (Fin m)).filter (fun b ↦ G₁.Adj a.succ b.succ)).card =
            ((Finset.univ : Finset (Fin m)).filter (fun b ↦ G₂.Adj a.succ b.succ)).card := by
        congr 1; ext b; simp [h12]
      rw [hcardEq] at hev1
      rcases hev1 with ⟨r1, hr1⟩
      rcases hev2 with ⟨r2, hr2⟩
      by_cases h1a : G₁.Adj 0 a.succ <;> by_cases h2a : G₂.Adj 0 a.succ <;>
        simp [h1a, h2a] at hr1 hr2 ⊢ <;> omega
    ext x y
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => simp [SimpleGraph.irrefl]
      | succ b => exact h0 b
    | succ a =>
      induction y using Fin.cases with
      | zero => simpa [G₁.adj_comm, G₂.adj_comm] using h0 a
      | succ b => exact h12 a b
  have hle : (evenDegreeGraphs (m + 1)).card ≤ (Finset.univ : Finset (SimpleGraph (Fin m))).card :=
    Finset.card_le_card_of_injOn (fun G ↦ G.comap Fin.succ) (fun _ _ ↦ Finset.mem_univ _)
      (fun G₁ h1 G₂ h2 h ↦ hinj G₁ h1 G₂ h2 h)
  refine hle.trans_eq ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_simpleGraph, Fintype.card_fin]

/-- Even without edge resampling noise, `evenDegreeLanguage` separates `G(n, 1/2)` from
`eulerianMeasure n` with $\mathrm{Type\ I} + \mathrm{Type\ II}$ risk bounded by `2 ^ (-(n - 1))`. -/
theorem hasDetPolyTimeStrongDetector_half_eulerianMeasure :
    HasDetPolyTimeStrongDetector
      (fun n ↦ binomialRandomMeasure (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩)
      eulerianMeasure := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨evenDegreeLanguage, inP_evenDegreeLanguage, ?_⟩
  have hbound : ∀ᶠ n in Filter.atTop,
      (binomialRandomMeasure (Fin n) half).real {G | (⟨n, G⟩ : FinGraph) ∈ evenDegreeLanguage} +
        (eulerianMeasure n).real {G | (⟨n, G⟩ : FinGraph) ∉ evenDegreeLanguage} ≤
        (1 / 2 : ℝ) ^ (n - 1) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have htype2 : (eulerianMeasure (m + 1)).real
        {G | (⟨m + 1, G⟩ : FinGraph) ∉ evenDegreeLanguage} = 0 := by
      have hsub : Disjoint ({G : SimpleGraph (Fin (m + 1)) |
          (⟨m + 1, G⟩ : FinGraph) ∉ evenDegreeLanguage}) (evenDegreeGraphs (m + 1)) := by
        rw [Set.disjoint_left]
        intro G hG hev
        rw [Finset.mem_coe, mem_evenDegreeGraphs_iff] at hev
        exact hG ((mem_evenDegreeLanguage_iff _).mpr hev)
      rw [eulerianMeasure_def, measureReal_def,
        (ProbabilityTheory.uniformOn_eq_zero_iff (evenDegreeGraphs (m + 1)).finite_toSet).mpr
          (by rw [Set.inter_comm, hsub.inter_eq]),
        ENNReal.toReal_zero]
    have htype1 : (binomialRandomMeasure (Fin (m + 1)) half).real
        {G | (⟨m + 1, G⟩ : FinGraph) ∈ evenDegreeLanguage} ≤ (1 / 2 : ℝ) ^ m := by
      have hset : {G : SimpleGraph (Fin (m + 1)) |
          (⟨m + 1, G⟩ : FinGraph) ∈ evenDegreeLanguage} = (evenDegreeGraphs (m + 1) : Set _) := by
        ext G; simp [mem_evenDegreeGraphs_iff, mem_evenDegreeLanguage_iff]
      rw [hset, measureReal_def, ← sum_measure_singleton]
      have hm : (∑ G ∈ evenDegreeGraphs (m + 1),
          (binomialRandomMeasure (Fin (m + 1)) half) {G}).toReal =
          ∑ G ∈ evenDegreeGraphs (m + 1), (binomialRandomMeasure (Fin (m + 1)) half).real {G} := by
        rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
        rfl
      have hsing : ∀ G : SimpleGraph (Fin (m + 1)),
          (binomialRandomMeasure (Fin (m + 1)) half).real {G} =
            (1 / 2 : ℝ) ^ ((m + 1).choose 2) := fun G ↦ by
        rw [binomialRandomMeasure_real_singleton_eq_pBiasedWeight,
          BooleanFunction.pBiasedWeight_def, card_nonDiagPair, Fintype.card_fin]
        have hsub : #(simpleGraphEquivNonDiagSubset (Fin (m + 1)) G) ≤ (m + 1).choose 2 :=
          (Finset.card_le_univ _).trans_eq (by rw [card_nonDiagPair, Fintype.card_fin])
        have hq : (half : ℝ) = 1 / 2 := rfl
        have h1q : 1 - (half : ℝ) = 1 / 2 := by simp [half]; norm_num
        rw [hq, h1q, ← pow_add, Nat.add_sub_cancel' hsub]
      rw [hm]
      simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]
      have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]
      rw [hchoose, pow_add, ← mul_assoc]
      have hmul1 : ((evenDegreeGraphs (m + 1)).card : ℝ) * ((1 / 2 : ℝ) ^ m.choose 2) ≤ 1 := by
        have hcardR : ((evenDegreeGraphs (m + 1)).card : ℝ) ≤ (2 : ℝ) ^ m.choose 2 := by
          exact_mod_cast evenDegreeGraphs_succ_card_le m
        have hpow : (2 : ℝ) ^ m.choose 2 * (1 / 2 : ℝ) ^ m.choose 2 = 1 := by
          rw [← mul_pow]; norm_num
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m.choose 2)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
    rw [htype2, add_zero, Nat.add_sub_cancel]
    exact htype1
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n - 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_sub_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ hbound
  exact Filter.Eventually.of_forall fun _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg

/-- Randomized polynomial-time strong detector for `G(n, 1/2)` vs `eulerianMeasure n`. -/
theorem hasPolyTimeStrongDetector_half_eulerianMeasure :
    HasPolyTimeStrongDetector
      (fun n ↦ binomialRandomMeasure (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩)
      eulerianMeasure :=
  hasDetPolyTimeStrongDetector_half_eulerianMeasure.hasPolyTimeStrongDetector
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

private def flipEdges {n : ℕ} (T : Finset (Sym2 (Fin n))) (hnd : ∀ e ∈ T, ¬ e.IsDiag)
    (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := ¬ (G.Adj x y ↔ s(x, y) ∈ T)
  symm := ⟨fun {x y} h ↦ by simpa [Sym2.eq_swap, G.adj_comm] using h⟩
  loopless := ⟨fun {x} h ↦ by
    have hx : s(x, x) ∉ T := fun hm ↦ hnd _ hm rfl
    exact h (iff_of_false (G.loopless.irrefl x) hx)⟩

private lemma flipEdges_involutive {n : ℕ} (T : Finset (Sym2 (Fin n)))
    (hnd : ∀ e ∈ T, ¬ e.IsDiag) (G : SimpleGraph (Fin n)) :
    flipEdges T hnd (flipEdges T hnd G) = G := by
  ext x y
  change (¬ (¬ (G.Adj x y ↔ s(x, y) ∈ T) ↔ s(x, y) ∈ T)) ↔ G.Adj x y
  by_cases h1 : G.Adj x y <;> by_cases h2 : s(x, y) ∈ T <;> simp [h1, h2]

private lemma flipEdges_mem_evenDegreeGraphs {n : ℕ} {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (G : SimpleGraph (Fin n)) :
    let T : Finset (Sym2 (Fin n)) := {s(u, v), s(u, w), s(v, w)}
    have hnd : ∀ e ∈ T, ¬ e.IsDiag := by
      intro e he
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [huv, huw, hvw]
    flipEdges T hnd G ∈ evenDegreeGraphs n ↔ G ∈ evenDegreeGraphs n := by
  classical
  dsimp only
  let T : Finset (Sym2 (Fin n)) := {s(u, v), s(u, w), s(v, w)}
  have hnd : ∀ e ∈ T, ¬ e.IsDiag := by
    intro e he
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [huv, huw, hvw]
  have hparity : ∀ P Q : Prop, [Decidable P] → [Decidable Q] →
      (if ¬ (P ↔ Q) then (1 : ℕ) else 0) + 2 * (if P ∧ Q then 1 else 0) =
        (if P then 1 else 0) + (if Q then 1 else 0) := by
    intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  have hT_deg : ∀ z : Fin n, Even (∑ y : Fin n, if s(z, y) ∈ T then (1 : ℕ) else 0) := by
    intro z
    rw [← Finset.card_filter]
    by_cases hzu : z = u
    · subst hzu
      have hset : Finset.univ.filter (fun y : Fin n ↦ s(z, y) ∈ T) = {v, w} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro (⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) <;>
            tauto
        · rintro (rfl | rfl) <;> simp
      rw [hset, Finset.card_pair hvw]
      exact even_two
    · by_cases hzv : z = v
      · subst hzv
        have hset : Finset.univ.filter (fun y : Fin n ↦ s(z, y) ∈ T) = {u, w} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_insert,
            Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩) <;>
              tauto
          · rintro (rfl | rfl) <;> simp
        rw [hset, Finset.card_pair huw]
        exact even_two
      · by_cases hzw : z = w
        · subst hzw
          have hset : Finset.univ.filter (fun y : Fin n ↦ s(z, y) ∈ T) = {u, v} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_insert,
              Finset.mem_singleton, Sym2.eq_iff]
            constructor
            · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) <;>
                tauto
            · rintro (rfl | rfl) <;> simp
          rw [hset, Finset.card_pair huv]
          exact even_two
        · have hset : Finset.univ.filter (fun y : Fin n ↦ s(z, y) ∈ T) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, T, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
            tauto
          rw [hset, Finset.card_empty]
          exact Even.zero
  have hdeg_flip : ∀ (H : SimpleGraph (Fin n)) (z : Fin n),
      let _ := Classical.decRel (flipEdges T hnd H).Adj
      let _ := Classical.decRel H.Adj
      Even ((flipEdges T hnd H).degree z) ↔ Even (H.degree z) := fun H z ↦ by
    let _ := Classical.decRel (flipEdges T hnd H).Adj
    let _ := Classical.decRel H.Adj
    have hdH : H.degree z = ∑ y : Fin n, if H.Adj z y then (1 : ℕ) else 0 :=
      degree_eq_sum_ite H z
    have hdF : (flipEdges T hnd H).degree z =
        ∑ y : Fin n, if ¬ (H.Adj z y ↔ s(z, y) ∈ T) then (1 : ℕ) else 0 := by
      rw [degree_eq_sum_ite]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h1 : H.Adj z y <;> by_cases h2 : s(z, y) ∈ T <;> simp [flipEdges, h1, h2]
    have hsumEq :
        (flipEdges T hnd H).degree z +
            2 * ∑ y : Fin n, (if H.Adj z y ∧ s(z, y) ∈ T then (1 : ℕ) else 0) =
          H.degree z + ∑ y : Fin n, (if s(z, y) ∈ T then (1 : ℕ) else 0) := by
      rw [hdF, hdH, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ hparity (H.Adj z y) (s(z, y) ∈ T)
    rcases hT_deg z with ⟨k, hk⟩
    have h2m : ∃ m, 2 * ∑ y : Fin n,
        (if H.Adj z y ∧ s(z, y) ∈ T then (1 : ℕ) else 0) = 2 * m := ⟨_, rfl⟩
    rcases h2m with ⟨m, hm⟩
    rw [hm, hk] at hsumEq
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r + m - k, by omega⟩
    · rintro ⟨r, hr⟩; exact ⟨r + k - m, by omega⟩
  simp only [mem_evenDegreeGraphs_iff]
  exact forall_congr' fun z ↦ hdeg_flip G z

private lemma exists_odd_triangle_inter {n : ℕ} {S : Finset (NonDiagPair (Fin n))}
    (hpos : 1 ≤ S.card) (hle : S.card ≤ n - 2) :
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      Odd ((S.filter fun e ↦
        e.1 ∈ ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n)))).card) := by
  classical
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
  rcases e₀ with ⟨e₀Val, he₀nd⟩
  induction e₀Val using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using he₀nd
    let rest : Finset (Fin n) := Finset.univ \ {u, v}
    have hrest_card : rest.card = n - 2 := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair huv]
    by_contra hnone
    push Not at hnone
    have hpair : ∀ w ∈ rest, ∃ e : NonDiagPair (Fin n),
        e ∈ S.erase ⟨s(u, v), he₀nd⟩ ∧ (e.1 = s(u, w) ∨ e.1 = s(v, w)) := by
      intro w hw
      have hwu : w ≠ u := fun h ↦ by simp [rest, h] at hw
      have hwv : w ≠ v := fun h ↦ by simp [rest, h] at hw
      have heven : Even ((S.filter fun e ↦
          e.1 ∈ ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n)))).card) := by
        simpa [Nat.not_odd_iff_even] using hnone u v w huv hwu.symm hwv.symm
      let euw : NonDiagPair (Fin n) := ⟨s(u, w), by simpa using hwu.symm⟩
      let evw : NonDiagPair (Fin n) := ⟨s(v, w), by simpa using hwv.symm⟩
      have hsub : S.filter (fun e ↦
          e.1 ∈ ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n)))) ⊆
          {⟨s(u, v), he₀nd⟩, euw, evw} := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        rcases he.2 with h1 | h2 | h3
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Or.inl (Subtype.ext h2))
        · exact Or.inr (Or.inr (Subtype.ext h3))
      have h0in : ⟨s(u, v), he₀nd⟩ ∈ S.filter (fun e ↦
          e.1 ∈ ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n)))) := by simp [he₀]
      by_cases huwS : euw ∈ S
      · refine ⟨euw, Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, huwS⟩, Or.inl rfl⟩
        have hEq1 := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.mp hEq1 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hwv h2
        · exact hwu h2
      · by_cases hvwS : evw ∈ S
        · refine ⟨evw, Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, hvwS⟩, Or.inr rfl⟩
          have hEq1 := congrArg Subtype.val hEq
          rcases Sym2.eq_iff.mp hEq1 with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hwv h2
          · exact hwu h2
        · have honly : S.filter (fun e ↦
              e.1 ∈ ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n)))) =
              {⟨s(u, v), he₀nd⟩} := by
            ext e
            constructor
            · intro he
              have hm := hsub he
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · simp
              · exact absurd (Finset.mem_filter.mp he).1 huwS
              · exact absurd (Finset.mem_filter.mp he).1 hvwS
            · intro he
              rw [Finset.mem_singleton.mp he]
              exact h0in
          rw [honly, Finset.card_singleton] at heven
          exact absurd heven Nat.not_even_one
    let g : Fin n → NonDiagPair (Fin n) := fun w ↦
      if hw : w ∈ rest then (hpair w hw).choose else ⟨s(u, v), he₀nd⟩
    have hfS : ∀ w ∈ rest, g w ∈ S.erase ⟨s(u, v), he₀nd⟩ := fun w hw ↦ by
      simp only [g, hw, ↓reduceDIte]
      exact (hpair w hw).choose_spec.1
    have hfEq : ∀ w ∈ rest, (g w).1 = s(u, w) ∨ (g w).1 = s(v, w) := fun w hw ↦ by
      simp only [g, hw, ↓reduceDIte]
      exact (hpair w hw).choose_spec.2
    have hinj : ∀ w₁ ∈ rest, ∀ w₂ ∈ rest, g w₁ = g w₂ → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hw2n : w₂ ≠ u ∧ w₂ ≠ v := by simp [rest] at hw₂; tauto
      have hval := congrArg Subtype.val hEq
      rcases hfEq w₁ hw₁ with h1 | h1 <;> rcases hfEq w₂ hw₂ with h2 | h2 <;>
        rw [h1, h2] at hval <;> rcases Sym2.eq_iff.mp hval with ⟨a, b⟩ | ⟨a, b⟩
      all_goals first
        | exact b
        | exact absurd a.symm hw2n.1
        | exact absurd a.symm hw2n.2
    have hle_rest : rest.card ≤ (S.erase ⟨s(u, v), he₀nd⟩).card :=
      Finset.card_le_card_of_injOn g (fun w hw ↦ Finset.mem_coe.mpr (hfS w hw))
        (fun w₁ hw₁ w₂ hw₂ h ↦ hinj w₁ hw₁ w₂ hw₂ h)
    rw [hrest_card, Finset.card_erase_of_mem he₀] at hle_rest
    omega

/-- Exact Fourier–Walsh vanishing of `eulerianMeasure n` at baseline $q = 1/2$ for all
nonempty edge subsets `S` of size $1 \le |S| \le n - 2$. -/
theorem integral_graphChar_half_eulerianMeasure (n : ℕ) {S : Finset (NonDiagPair (Fin n))}
    (hpos : 1 ≤ S.card) (hle : S.card ≤ n - 2) :
    ∫ G, graphChar (1 / 2 : ℝ) S G ∂(eulerianMeasure n) = 0 := by
  classical
  rcases exists_odd_triangle_inter hpos hle with ⟨u, v, w, huv, huw, hvw, hodd⟩
  let T : Finset (Sym2 (Fin n)) := {s(u, v), s(u, w), s(v, w)}
  have hnd : ∀ e ∈ T, ¬ e.IsDiag := by
    intro e he
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [huv, huw, hvw]
  have hflip_char : ∀ G : SimpleGraph (Fin n),
      graphChar (1 / 2 : ℝ) S (flipEdges T hnd G) = - graphChar (1 / 2 : ℝ) S G := by
    intro G
    have hSqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      have hsq : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hfac : ∀ e : NonDiagPair (Fin n),
        ((@ite ℝ (e.1 ∈ (flipEdges T hnd G).edgeSet) (Classical.propDecidable _) 1 0 - 1 / 2) /
          (1 / 2)) =
          (if e.1 ∈ T then (-1 : ℝ) else 1) *
            ((@ite ℝ (e.1 ∈ G.edgeSet) (Classical.propDecidable _) 1 0 - 1 / 2) / (1 / 2)) := by
      intro e
      rcases e with ⟨eVal, _⟩
      induction eVal using Sym2.ind with
      | _ x y =>
        have hadj : s(x, y) ∈ (flipEdges T hnd G).edgeSet ↔ ¬ (G.Adj x y ↔ s(x, y) ∈ T) := by
          simp [flipEdges]
        by_cases hg : G.Adj x y <;> by_cases ht : s(x, y) ∈ T
        · have hf : s(x, y) ∉ (flipEdges T hnd G).edgeSet := by simp [hadj, hg, ht]
          simp [hg, ht, hf]; norm_num
        · have hf : s(x, y) ∈ (flipEdges T hnd G).edgeSet := by simp [hadj, hg, ht]
          simp [hg, ht, hf]
        · have hf : s(x, y) ∈ (flipEdges T hnd G).edgeSet := by simp [hadj, hg, ht]
          simp [hg, ht, hf]; norm_num
        · have hf : s(x, y) ∉ (flipEdges T hnd G).edgeSet := by simp [hadj, hg, ht]
          simp [hg, ht, hf]
    rw [graphChar_eq_prod, graphChar_eq_prod]
    simp_rw [hSqrt, hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, hodd.neg_one_pow]
    ring
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ G : SimpleGraph (Fin n),
      (eulerianMeasure n).real {G} =
        if G ∈ evenDegreeGraphs n then (((evenDegreeGraphs n).card : ℝ))⁻¹ else 0 := fun G ↦ by
    rw [eulerianMeasure_def, measureReal_def, ← Finset.coe_singleton G,
      ProbabilityTheory.uniformOn_apply_finset]
    by_cases hG : G ∈ evenDegreeGraphs n
    · have hinter : evenDegreeGraphs n ∩ {G} = {G} := by
        ext H; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hG, h⟩⟩
      simp only [hG, ↓reduceIte]
      rw [hinter, Finset.card_singleton, Nat.cast_one, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
    · have hinter : evenDegreeGraphs n ∩ {G} = ∅ := by
        ext H; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; exact hG h1
      simp only [hG, ↓reduceIte]
      rw [hinter, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, ENNReal.toReal_zero]
  have hsum_eq :
      ∑ G : SimpleGraph (Fin n), (eulerianMeasure n).real {G} • graphChar (1 / 2 : ℝ) S G =
        (((evenDegreeGraphs n).card : ℝ))⁻¹ *
          ∑ G ∈ evenDegreeGraphs n, graphChar (1 / 2 : ℝ) S G := by
    simp_rw [smul_eq_mul, hsing, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  have hneg : ∑ G ∈ evenDegreeGraphs n, graphChar (1 / 2 : ℝ) S G =
      - ∑ G ∈ evenDegreeGraphs n, graphChar (1 / 2 : ℝ) S G := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun G _ ↦ flipEdges T hnd G) ?_ ?_ ?_ ?_
    · intro G hG; exact (flipEdges_mem_evenDegreeGraphs huv huw hvw G).mpr hG
    · intro G₁ _ G₂ _ hEq
      have h1 := congrArg (flipEdges T hnd) hEq
      rwa [flipEdges_involutive, flipEdges_involutive] at h1
    · intro G hG
      exact ⟨flipEdges T hnd G, (flipEdges_mem_evenDegreeGraphs huv huw hvw G).mpr hG,
        flipEdges_involutive T hnd G⟩
    · intro G _; rw [hflip_char G, neg_neg]
  have hsum0 : ∑ G ∈ evenDegreeGraphs n, graphChar (1 / 2 : ℝ) S G = 0 := by linarith
  rw [hsum_eq, hsum0, mul_zero]

/-- For every `D ≤ n - 2`, the degree-`D` low-degree likelihood ratio norm of `eulerianMeasure n`
against `G(n, 1/2)` is identically `1`. -/
theorem probNorm_lowDegreeLikelihoodRatio_half_eulerianMeasure (n D : ℕ) (hDn : D ≤ n - 2) :
    probNorm (binomialRandomMeasure (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩)
      (lowDegreeLikelihoodRatio ⟨1 / 2, by norm_num, by norm_num⟩ (eulerianMeasure n) D) = 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq : (half : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num [half]
  rw [probNorm_def, probNormSq_lowDegreeLikelihoodRatio_eq_one_add hq]
  have h0 : ∑ S ∈ (Finset.univ : Finset (Finset (NonDiagPair (Fin n)))).filter
      (fun S ↦ 1 ≤ S.card ∧ S.card ≤ D),
      (∫ G, graphChar (half : ℝ) S G ∂(eulerianMeasure n)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hmem := (Finset.mem_filter.mp hS).2
    have hhalf : (half : ℝ) = 1 / 2 := rfl
    rw [hhalf, integral_graphChar_half_eulerianMeasure n hmem.1 (hmem.2.trans hDn), sq, mul_zero]
  rw [h0, add_zero, Real.sqrt_one]

/-- **Sharpness counterexample (`Eulerian` witness)**: the un-noised analogue of Hopkins's
Low-Degree Conjecture (without $\delta$-edge resampling `edgeResampleMeasure`) is **false** under
standard Lean axioms, even under vertex-permutation invariance and degree $D(n) = n - 2 \ge
(\log n)^2$. -/
theorem not_forall_isLowDegreeHard_eulerian :
    ¬ ∀ (q : ℕ → unitInterval) (ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))) (D : ℕ → ℕ),
        (∀ n, IsProbabilityMeasure (ν n)) →
        (∀ n, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ n, IsVertexPermInvariant (ν n)) →
        (∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ (1 + ε) ≤ (D n : ℝ)) →
        IsLowDegreeHard q ν D →
          ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n)) ν := by
  intro hAll
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq : ∀ n : ℕ, (half : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by constructor <;> norm_num [half]
  have hDeg : ∃ ε > (0 : ℝ),
      ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ (1 + ε) ≤ ((n - 2 : ℕ) : ℝ) := by
    refine ⟨1, one_pos, ?_⟩
    have hlog := (_root_.isLittleO_log_rpow_atTop (r := (1 / 3 : ℝ)) (by norm_num)).bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hlogNat : ∀ᶠ n : ℕ in Filter.atTop,
        ‖Real.log (n : ℝ)‖ ≤ (1 / 2) * ‖(n : ℝ) ^ (1 / 3 : ℝ)‖ :=
      tendsto_natCast_atTop_atTop.eventually hlog
    filter_upwards [hlogNat, Filter.eventually_ge_atTop 4] with n hn h4
    have hn0 : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hrhs : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg hn0, Real.norm_of_nonneg hrhs] at hn
    have h2 : (Real.log (n : ℝ)) ^ (1 + 1 : ℝ) = (Real.log (n : ℝ)) ^ (2 : ℕ) := by norm_num
    rw [h2, Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hsq : (Real.log (n : ℝ)) ^ (2 : ℕ) ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hn0 hn 2
    have hpow : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have h23 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
    have hq4 : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 =
        (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)), hq4]
  have hHard : IsLowDegreeHard (fun _ ↦ half) eulerianMeasure (fun n ↦ n - 2) :=
    ⟨1, Filter.Eventually.of_forall fun n ↦
      (probNorm_lowDegreeLikelihoodRatio_half_eulerianMeasure n (n - 2) le_rfl).le⟩
  exact hAll (fun _ ↦ half) eulerianMeasure (fun n ↦ n - 2)
    (fun _ ↦ inferInstance) hq isVertexPermInvariant_eulerianMeasure hDeg hHard
    hasPolyTimeStrongDetector_half_eulerianMeasure

end SimpleGraph
