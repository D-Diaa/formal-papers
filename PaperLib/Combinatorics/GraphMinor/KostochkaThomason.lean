module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The Kostochka–Thomason Theorem for Clique-Minor-Free Graphs

This module proves the Kostochka–Thomason theorem (Kostochka 1982, 1984; Thomason 1984) under
standard Lean axioms: every finite simple graph with average degree at least
$C \, t \sqrt{\log_2 t}$ (with explicit universal constant $C = 10368$) contains the complete graph
$K_t$ as a graph minor for every $t \ge 2$. Equivalently, every $K_t$-minor-free finite graph on
$n$ vertices has average degree at most $10368 \, t \sqrt{\log_2 t}$ and at most
$5184 \, t \sqrt{\log_2 t} \cdot n$ edges.

The proof follows an elementary three-stage argument:
1. **Maximum-density minor reduction**: passing to a minor $H$ maximizing $|E(H)| / |V(H)| =: a^*$
   and taking the induced subgraph on the neighborhood of a vertex $v_0$ of degree at most $2 a^*$
   produces a minor $F$ on $m \in [a^*, 2 a^*]$ vertices with minimum degree at least $m / 2 - 1$.
2. **Short-path connectivity dichotomy**: either every set $S$ of size at most $m / 32$ leaves
   all remaining vertex pairs joined by a path of length at most $3$ avoiding $S$, or an
   obstruction pair $(x, y)$ exhibits disjoint non-adjacent neighborhoods whose induced subgraph
   $F'$ has order $m' \ge m / 3$ and minimum degree at least $\frac{5}{7} m'$, forcing common
   neighbors outside any set of size at most $m' / 32$.
3. **Iterative construction of pairwise-adjacent branch sets**: setting
   $k := \lceil 2 \sqrt{\log_2 t} \rceil + 6$, a double-counting / Markov averaging argument over
   $k$-tuples in the unused vertex set repeatedly finds a $k$-tuple adjacent to all previously
   built branch sets and missing at most $2 (5 / 8)^k m'$ vertices, which is then connected using
   $k - 1$ short paths of length at most $3$ to yield $t$ pairwise-adjacent disjoint connected
   branch sets modeling $K_t$.

## Main declarations

* `SimpleGraph.exists_isMinor_completeGraph_of_averageDegree_ge`: average degree at least
  $10368 \, t \sqrt{\log_2 t}$ forces a $K_t$-minor ($t \ge 2$).
* `SimpleGraph.averageDegree_le_of_not_isMinor_completeGraph`: contrapositive average-degree upper
  bound for $K_t$-minor-free finite simple graphs ($t \ge 2$).
* `SimpleGraph.card_edgeFinset_le_kostochkaThomason`: edge-count bound
  $|E(G)| \le 5184 \, t \sqrt{\log_2 t} \cdot |V(G)|$ for $K_t$-minor-free finite graphs
  ($t \ge 2$).
* `SimpleGraph.not_isMinor_completeGraph_fin5_completeGraph_fin4_and_averageDegree`,
  `SimpleGraph.not_isMinor_completeGraph_fin3_completeGraph_fin2_and_averageDegree`, and
  `SimpleGraph.isMinor_completeGraph_self_and_averageDegree`: concrete non-vacuity and sharpness
  witnesses.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Maximum-Density Minor and Dense Neighborhood Subgraph -/

section DensityMinor

private lemma card_edgeFinset_induce_compl_singleton_add_degree {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    #(H.induce ({v}ᶜ : Set V)).edgeFinset + H.degree v = #H.edgeFinset := by
  classical
  have hpart : #(H.edgeFinset.filter fun e ↦ v ∉ e) +
      #(H.edgeFinset.filter fun e ↦ v ∈ e) = #H.edgeFinset := by
    simpa [add_comm] using Finset.card_filter_add_card_filter_not
      (s := H.edgeFinset) (p := fun e ↦ v ∈ e)
  have hinc : H.edgeFinset.filter (fun e ↦ v ∈ e) = H.incidenceFinset v := by
    ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, and_comm]
  have hdeg : #(H.edgeFinset.filter fun e ↦ v ∈ e) = H.degree v := by
    rw [hinc, H.card_incidenceFinset_eq_degree v]
  have hind : #(H.induce ({v}ᶜ : Set V)).edgeFinset = #(H.edgeFinset.filter fun e ↦ v ∉ e) := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
    · induction e using Sym2.ind with
      | _ a b =>
        refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr (by simpa using he), fun hv ↦ ?_⟩
        rcases Sym2.mem_iff.mp hv with h | h
        · exact a.2 h.symm
        · exact b.2 h.symm
    · induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨heH, hv⟩ := Finset.mem_filter.mp he
        have ha : a ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)
        have hb : b ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simpa using H.mem_edgeFinset.mp heH, rfl⟩
  omega

private lemma degree_induce_neighborSet_eq_ncard_inter {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V) (u : (H.neighborSet v₀ : Set V)) :
    (H.induce (H.neighborSet v₀)).degree u = (H.neighborSet v₀ ∩ H.neighborSet u.1).ncard := by
  classical
  have hfin : (H.neighborSet v₀ ∩ H.neighborSet u.1) =
      ((H.neighborFinset v₀ ∩ H.neighborFinset u.1 : Finset V) : Set V) := by ext x; simp
  rw [hfin, Set.ncard_coe_finset, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
  · have hwu : H.Adj u.1 w.1 := ((H.induce (H.neighborSet v₀)).mem_neighborFinset u w).mp hw
    exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset v₀ w.1).mpr w.2,
      (H.mem_neighborFinset u.1 w.1).mpr hwu⟩
  · obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    exact ⟨⟨x, (H.mem_neighborFinset v₀ x).mp hx1⟩,
      ((H.induce (H.neighborSet v₀)).mem_neighborFinset u _).mpr
        ((H.mem_neighborFinset u.1 x).mp hx2), rfl⟩

private lemma finite_simpleGraph (α : Type*) [Finite α] : Finite (SimpleGraph α) :=
  Finite.of_injective (fun G : SimpleGraph α ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h

private lemma exists_dense_minor_of_averageDegree_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : ℝ} (ha : 0 < a)
    (havg : 2 * a ≤ G.averageDegree) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (_ : DecidableRel F.Adj),
      IsMinor F G ∧ a ≤ (m : ℝ) ∧ ∀ u : Fin m, (m : ℝ) / 2 - 1 ≤ (F.degree u : ℝ) := by
  classical
  have hV_nonempty : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : G.averageDegree = 0 := G.averageDegree_eq_zero_of_isEmpty
    linarith
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  let Carrier := Σ n : Fin (N + 1), SimpleGraph (Fin n.1)
  have : ∀ n : Fin (N + 1), Finite (SimpleGraph (Fin n.1)) := fun n ↦ finite_simpleGraph (Fin n.1)
  have : Finite Carrier := inferInstance
  let S : Set Carrier := {p | 1 ≤ p.1.1 ∧ IsMinor p.2 G}
  let dens : Carrier → ℝ := fun p ↦ (p.2.edgeSet.ncard : ℝ) / (p.1.1 : ℝ)
  have hS_fin : S.Finite := Set.toFinite S
  have hG_in : ∃ p ∈ S, a ≤ dens p := by
    let eV : V ≃ Fin N := Fintype.equivFin V
    let Gfin : SimpleGraph (Fin N) := G.map eV
    let isoG : G ≃g Gfin := Iso.map eV G
    refine ⟨⟨⟨N, Nat.lt_succ_self N⟩, Gfin⟩, ⟨hN_pos, isoG.isMinor_congr_left.mp (IsMinor.refl G)⟩,
      ?_⟩
    have havg' : 2 * a ≤ Gfin.averageDegree := isoG.averageDegree_eq ▸ havg
    rw [averageDegree_def, Fintype.card_fin] at havg'
    have hncard : Gfin.edgeSet.ncard = #Gfin.edgeFinset := by
      rw [← Gfin.coe_edgeFinset, Set.ncard_coe_finset]
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    dsimp only [dens]
    rw [hncard, le_div_iff₀ hN_real]
    rw [le_div_iff₀ hN_real] at havg'
    linarith
  obtain ⟨p₀, hp₀S, hp₀a⟩ := hG_in
  obtain ⟨p, hpS_fin, hp_max_fin⟩ :=
    Finset.exists_max_image hS_fin.toFinset dens ⟨p₀, hS_fin.mem_toFinset.mpr hp₀S⟩
  have hpS : p ∈ S := hS_fin.mem_toFinset.mp hpS_fin
  have hp_max : ∀ q ∈ S, dens q ≤ dens p := fun q hq ↦ hp_max_fin q (hS_fin.mem_toFinset.mpr hq)
  rcases p with ⟨⟨n₀, hn₀_lt⟩, H⟩
  have hn₀_pos : 1 ≤ n₀ := hpS.1
  have hHG : IsMinor H G := hpS.2
  have hH_ncard : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  let aStar : ℝ := (#H.edgeFinset : ℝ) / (n₀ : ℝ)
  have haStar_eq : dens ⟨⟨n₀, hn₀_lt⟩, H⟩ = aStar := by dsimp [dens, aStar]; rw [hH_ncard]
  have haStar_ge : a ≤ aStar := haStar_eq ▸ hp₀a.trans (hp_max p₀ hp₀S)
  have haStar_pos : 0 < aStar := lt_of_lt_of_le ha haStar_ge
  have hn₀_real_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
  have hedge_eq : (#H.edgeFinset : ℝ) = aStar * (n₀ : ℝ) :=
    (div_mul_cancel₀ _ hn₀_real_pos.ne').symm
  have hn₀_ge2 : 2 ≤ n₀ := by
    by_contra hlt
    have hn1 : n₀ = 1 := by omega
    have : Subsingleton (Fin n₀) := by rw [hn1]; infer_instance
    have hemp : H.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ x y => simp [Subsingleton.elim x y]
    have ha0 : aStar = 0 := by simp [aStar, hemp]
    linarith
  have hv₀_ex : ∃ v₀ : Fin n₀, (H.degree v₀ : ℝ) ≤ 2 * aStar := by
    by_contra! hall
    have hsum_gt : ∑ _v : Fin n₀, (2 * aStar) < ∑ v : Fin n₀, (H.degree v : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun v _ ↦ hall v
    have hsum_deg : ∑ v : Fin n₀, (H.degree v : ℝ) = 2 * (#H.edgeFinset : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
    linarith
  obtain ⟨v₀, hv₀_upper⟩ := hv₀_ex
  have hmax_minor : ∀ {W : Type} [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      IsMinor K G → Fintype.card W = n₀ - 1 →
      (#K.edgeFinset : ℝ) ≤ aStar * ((n₀ : ℝ) - 1) := by
    intro W _ K _ hKG hcardW
    let eW : W ≃ Fin (n₀ - 1) := Fintype.equivFinOfCardEq hcardW
    let Kfin : SimpleGraph (Fin (n₀ - 1)) := K.map eW
    let isoK : K ≃g Kfin := Iso.map eW K
    have hmem : (⟨⟨n₀ - 1, by omega⟩, Kfin⟩ : Carrier) ∈ S :=
      ⟨show 1 ≤ n₀ - 1 by omega, isoK.isMinor_congr_left.mp hKG⟩
    have hle : dens ⟨⟨n₀ - 1, by omega⟩, Kfin⟩ ≤ aStar := haStar_eq ▸ hp_max _ hmem
    have hK_ncard : Kfin.edgeSet.ncard = #K.edgeFinset := by
      rw [← Kfin.coe_edgeFinset, Set.ncard_coe_finset, isoK.card_edgeFinset_eq]
    have hpos1 : (0 : ℝ) < ((n₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [dens] at hle
    rw [hK_ncard, div_le_iff₀ hpos1] at hle
    have hsub : ((n₀ - 1 : ℕ) : ℝ) = (n₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n₀), Nat.cast_one]
    rwa [hsub] at hle
  have hv₀_lower : aStar ≤ (H.degree v₀ : ℝ) := by
    let H₁ := H.induce ({v₀}ᶜ : Set (Fin n₀))
    have hcard1 : Fintype.card ({v₀}ᶜ : Set (Fin n₀)) = n₀ - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle1 := hmax_minor H₁ ((H.isMinor_induce _).trans hHG) hcard1
    have hadd : (#H₁.edgeFinset : ℝ) + (H.degree v₀ : ℝ) = (#H.edgeFinset : ℝ) := by
      exact_mod_cast card_edgeFinset_induce_compl_singleton_add_degree H v₀
    linarith
  have hcommon : ∀ u : Fin n₀, H.Adj v₀ u →
      aStar - 1 ≤ ((H.neighborSet v₀ ∩ H.neighborSet u).ncard : ℝ) := by
    intro u hadj
    let H₂ := H.contractEdge s(v₀, u)
    have hcard2 : Fintype.card (Quotient (edgeSetoid s(v₀, u))) = n₀ - 1 := by
      have h := hadj.card_quotient_edgeSetoid_add_one
      rw [Fintype.card_fin] at h; dsimp only at h; omega
    have hle2 := hmax_minor H₂ (hadj.isMinor_contractEdge.trans hHG) hcard2
    have hncard := hadj.ncard_edgeSet_eq_ncard_contractEdge_add
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H₂.coe_edgeFinset, Set.ncard_coe_finset]
      at hncard
    have hcast : (#H.edgeFinset : ℝ) =
        (#H₂.edgeFinset : ℝ) + 1 + ((H.neighborSet v₀ ∩ H.neighborSet u).ncard : ℝ) := by
      exact_mod_cast hncard
    linarith
  let F₀ := H.induce (H.neighborSet v₀)
  let m := H.degree v₀
  have hcardF₀ : Fintype.card (H.neighborSet v₀ : Set (Fin n₀)) = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← H.coe_neighborFinset v₀,
      Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  let eF : (H.neighborSet v₀ : Set (Fin n₀)) ≃ Fin m := Fintype.equivFinOfCardEq hcardF₀
  let F : SimpleGraph (Fin m) := F₀.map eF
  let isoF : F₀ ≃g F := Iso.map eF F₀
  refine ⟨m, F, inferInstance, isoF.isMinor_congr_left.mp ((H.isMinor_induce _).trans hHG),
    haStar_ge.trans hv₀_lower, fun u ↦ ?_⟩
  let u₀ := eF.symm u
  have hdeg_eq : F.degree u = F₀.degree u₀ := (isoF.symm.degree_eq u).symm
  rw [hdeg_eq, degree_induce_neighborSet_eq_ncard_inter H v₀ u₀]
  have hcm := hcommon u₀.1 u₀.2
  have hm_upper : (m : ℝ) ≤ 2 * aStar := hv₀_upper
  linarith

end DensityMinor

/-! ### 2. Short-Path Connectivity Dichotomy -/

section ShortPathDichotomy

private def HasShortPathAvoid {W : Type*} (F : SimpleGraph W) (S : Finset W) (x y : W) : Prop :=
  x = y ∨ F.Adj x y ∨
    (∃ z, z ∉ S ∧ F.Adj x z ∧ F.Adj z y) ∨
    (∃ z₁ z₂, z₁ ∉ S ∧ z₂ ∉ S ∧ F.Adj x z₁ ∧ F.Adj z₁ z₂ ∧ F.Adj z₂ y)

private lemma degree_induce_finset_eq_card_inter {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (A : Finset W) (u : (A : Set W)) :
    (F.induce (A : Set W)).degree u = #(F.neighborFinset u.1 ∩ A) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
  · have hwu : F.Adj u.1 w.1 := ((F.induce (A : Set W)).mem_neighborFinset u w).mp hw
    exact Finset.mem_inter.mpr ⟨(F.mem_neighborFinset u.1 w.1).mpr hwu, w.2⟩
  · obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    exact ⟨⟨x, hx2⟩, ((F.induce (A : Set W)).mem_neighborFinset u _).mpr
      ((F.mem_neighborFinset u.1 x).mp hx1), rfl⟩

private lemma exists_shortPath_dense_induced_subgraph {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (hm : (64 : ℝ) ≤ (Fintype.card W : ℝ))
    (hdeg : ∀ u : W, (Fintype.card W : ℝ) / 2 - 1 ≤ (F.degree u : ℝ)) :
    ∃ (A : Finset W),
      (Fintype.card W : ℝ) / 3 ≤ (#A : ℝ) ∧
      (∀ u : (A : Set W), (7 / 16 : ℝ) * (#A : ℝ) ≤ ((F.induce (A : Set W)).degree u : ℝ)) ∧
      (∀ (S : Finset (A : Set W)), (#S : ℝ) ≤ (1 / 32 : ℝ) * (#A : ℝ) →
        ∀ x ∉ S, ∀ y ∉ S, HasShortPathAvoid (F.induce (A : Set W)) S x y) := by
  classical
  let m : ℝ := (Fintype.card W : ℝ)
  have hdeg31 : ∀ u : W, (31 / 64 : ℝ) * m ≤ (F.degree u : ℝ) := fun u ↦ by
    have hu := hdeg u; linarith
  by_cases hcase : ∀ (S : Finset W), (#S : ℝ) ≤ (1 / 32 : ℝ) * m →
      ∀ x ∉ S, ∀ y ∉ S, HasShortPathAvoid F S x y
  · refine ⟨Finset.univ, by simp; linarith, fun u ↦ ?_, fun S' hS' x hx y hy ↦ ?_⟩
    · rw [degree_induce_finset_eq_card_inter, Finset.inter_univ, card_neighborFinset_eq_degree]
      have hu := hdeg31 u.1; simp only [Finset.card_univ]; linarith
    · let S : Finset W := S'.map (Function.Embedding.subtype _)
      have hScard : (#S : ℝ) ≤ (1 / 32 : ℝ) * m := by simpa [S, m] using hS'
      have hnot : ∀ u : ((Finset.univ : Finset W) : Set W), u ∉ S' → u.1 ∉ S := fun u hu h ↦ by
        obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp h; exact hu (Subtype.ext haeq ▸ ha)
      rcases hcase S hScard x.1 (hnot x hx) y.1 (hnot y hy) with
        hxy | hadj | ⟨z, hz, hxz, hzy⟩ | ⟨z₁, z₂, hz₁, hz₂, hxz₁, hz₁z₂, hz₂y⟩
      · exact Or.inl (Subtype.ext hxy)
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨z, Finset.mem_univ z⟩,
          fun h ↦ hz (Finset.mem_map.mpr ⟨⟨z, Finset.mem_univ z⟩, h, rfl⟩), hxz, hzy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨z₁, Finset.mem_univ z₁⟩, ⟨z₂, Finset.mem_univ z₂⟩,
          fun h ↦ hz₁ (Finset.mem_map.mpr ⟨⟨z₁, Finset.mem_univ z₁⟩, h, rfl⟩),
          fun h ↦ hz₂ (Finset.mem_map.mpr ⟨⟨z₂, Finset.mem_univ z₂⟩, h, rfl⟩),
          hxz₁, hz₁z₂, hz₂y⟩))
  · push Not at hcase
    obtain ⟨S, hS, x, _, y, _, hno⟩ := hcase
    let Nx : Finset W := (F.neighborFinset x) \ S
    let Ny : Finset W := (F.neighborFinset y) \ S
    have hdisj : Disjoint Nx Ny := Finset.disjoint_left.mpr fun z hzx hzy ↦ by
      have hzx' := Finset.mem_sdiff.mp hzx
      have hzy' := Finset.mem_sdiff.mp hzy
      exact hno (Or.inr (Or.inr (Or.inl ⟨z, hzx'.2, (F.mem_neighborFinset x z).mp hzx'.1,
        ((F.mem_neighborFinset y z).mp hzy'.1).symm⟩)))
    have hno_edge : ∀ u ∈ Nx, ∀ v ∈ Ny, ¬ F.Adj u v := fun u hu v hv huv ↦ by
      have hu' := Finset.mem_sdiff.mp hu
      have hv' := Finset.mem_sdiff.mp hv
      exact hno (Or.inr (Or.inr (Or.inr ⟨u, v, hu'.2, hv'.2,
        (F.mem_neighborFinset x u).mp hu'.1, huv, ((F.mem_neighborFinset y v).mp hv'.1).symm⟩)))
    have hNx_ge : (29 / 64 : ℝ) * m ≤ (#Nx : ℝ) := by
      have hsub : #(F.neighborFinset x) ≤ #Nx + #S := Finset.card_le_card_sdiff_add_card
      rw [card_neighborFinset_eq_degree] at hsub
      have hsub' : (F.degree x : ℝ) ≤ (#Nx : ℝ) + (#S : ℝ) := by exact_mod_cast hsub
      have hdx := hdeg31 x; linarith
    have hNy_ge : (29 / 64 : ℝ) * m ≤ (#Ny : ℝ) := by
      have hsub : #(F.neighborFinset y) ≤ #Ny + #S := Finset.card_le_card_sdiff_add_card
      rw [card_neighborFinset_eq_degree] at hsub
      have hsub' : (F.degree y : ℝ) ≤ (#Ny : ℝ) + (#S : ℝ) := by exact_mod_cast hsub
      have hdy := hdeg31 y; linarith
    have hunion_card : (#(Nx ∪ Ny) : ℝ) = (#Nx : ℝ) + (#Ny : ℝ) := by
      exact_mod_cast Finset.card_union_of_disjoint hdisj
    have hunion_le : (#(Nx ∪ Ny) : ℝ) ≤ m := by
      dsimp only [m]; exact_mod_cast Finset.card_le_univ (Nx ∪ Ny)
    have hNx_le : (#Nx : ℝ) ≤ (35 / 64 : ℝ) * m := by linarith
    have hcompl_le : (#(Finset.univ \ (Nx ∪ Ny)) : ℝ) ≤ (6 / 64 : ℝ) * m := by
      have hsum : #(Finset.univ \ (Nx ∪ Ny)) + #(Nx ∪ Ny) = Fintype.card W := by
        simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ (Nx ∪ Ny))
      have hsum' : (#(Finset.univ \ (Nx ∪ Ny)) : ℝ) + (#(Nx ∪ Ny) : ℝ) = m := by
        dsimp only [m]; exact_mod_cast hsum
      linarith
    have hdeg_Nx : ∀ u : (Nx : Set W), (5 / 7 : ℝ) * (#Nx : ℝ) ≤
        ((F.induce (Nx : Set W)).degree u : ℝ) := fun u ↦ by
      rw [degree_induce_finset_eq_card_inter]
      have hsub : F.neighborFinset u.1 ⊆
          (F.neighborFinset u.1 ∩ Nx) ∪ (Finset.univ \ (Nx ∪ Ny)) := fun w hw ↦ by
        by_cases hwNx : w ∈ Nx
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwNx⟩)
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hmem ↦ ?_⟩)
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hwNx h1
          · exact hno_edge u.1 u.2 w h2 ((F.mem_neighborFinset u.1 w).mp hw)
      have hcard_le : F.degree u.1 ≤
          #(F.neighborFinset u.1 ∩ Nx) + #(Finset.univ \ (Nx ∪ Ny)) := by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcard_le' : (F.degree u.1 : ℝ) ≤
          (#(F.neighborFinset u.1 ∩ Nx) : ℝ) + (#(Finset.univ \ (Nx ∪ Ny)) : ℝ) := by
        exact_mod_cast hcard_le
      have hdu := hdeg31 u.1; linarith
    refine ⟨Nx, by linarith, fun u ↦ by have hu := hdeg_Nx u; linarith, fun S' hS' u _ v _ ↦ ?_⟩
    let F' := F.induce (Nx : Set W)
    let A₁ : Finset (Nx : Set W) := (F'.neighborFinset u) \ S'
    let A₂ : Finset (Nx : Set W) := (F'.neighborFinset v) \ S'
    have hA : ∀ (w : (Nx : Set W)), (5 / 7 : ℝ) * (#Nx : ℝ) - (#S' : ℝ) ≤
        (#((F'.neighborFinset w) \ S') : ℝ) := fun w ↦ by
      have hsub : #(F'.neighborFinset w) ≤ #((F'.neighborFinset w) \ S') + #S' :=
        Finset.card_le_card_sdiff_add_card
      rw [card_neighborFinset_eq_degree] at hsub
      have hsub' : (F'.degree w : ℝ) ≤ (#((F'.neighborFinset w) \ S') : ℝ) + (#S' : ℝ) := by
        exact_mod_cast hsub
      have hw := hdeg_Nx w; linarith
    have hA₁ := hA u; have hA₂ := hA v
    have hNx_pos : (0 : ℝ) < (#Nx : ℝ) := by linarith
    have hinter_pos : 0 < #(A₁ ∩ A₂) := by
      have hcard_u : #(A₁ ∪ A₂) ≤ #Nx := by
        simpa [Fintype.card_coe] using Finset.card_le_univ (A₁ ∪ A₂)
      have hadd := Finset.card_union_add_card_inter A₁ A₂
      have hcard_u' : (#(A₁ ∪ A₂) : ℝ) ≤ (#Nx : ℝ) := by exact_mod_cast hcard_u
      have hadd' : (#(A₁ ∪ A₂) : ℝ) + (#(A₁ ∩ A₂) : ℝ) = (#A₁ : ℝ) + (#A₂ : ℝ) := by
        exact_mod_cast hadd
      exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < (#(A₁ ∩ A₂) : ℝ))
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    obtain ⟨hz1n, hzS'⟩ := Finset.mem_sdiff.mp hz1
    obtain ⟨hz2n, _⟩ := Finset.mem_sdiff.mp hz2
    exact Or.inr (Or.inr (Or.inl ⟨z, hzS', (F'.mem_neighborFinset u z).mp hz1n,
      ((F'.mem_neighborFinset v z).mp hz2n).symm⟩))

end ShortPathDichotomy

/-! ### 3. Iterative Branch-Set Construction -/

section BranchSetConstruction

private lemma one_le_sqrt_logb_two {t : ℕ} (ht : 2 ≤ t) :
    (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (t : ℝ)) := by
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (t : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ht_ge2
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hlog_ge1

private lemma two_mul_nat_mul_three_pow_le_eight_fifths_pow_sq {t : ℕ} (ht : 2 ≤ t) :
    let k := Nat.ceil (2 * Real.sqrt (Real.logb 2 (t : ℝ))) + 6
    (2 : ℝ) * (t : ℝ) * (3 : ℝ) ^ k ≤ (8 / 5 : ℝ) ^ (k ^ 2) := by
  intro k
  set L : ℝ := Real.sqrt (Real.logb 2 (t : ℝ))
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hL_ge1 : (1 : ℝ) ≤ L := one_le_sqrt_logb_two ht
  have hlog_nn : (0 : ℝ) ≤ Real.logb 2 (t : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at *
    exact le_trans (by norm_num) (Real.logb_le_logb_of_le (by norm_num) (by norm_num) ht_ge2)
  have hL_sq : L ^ 2 = Real.logb 2 (t : ℝ) := Real.sq_sqrt hlog_nn
  have hk_ge : 2 * L + 6 ≤ (k : ℝ) := by
    have hceil : 2 * L ≤ (Nat.ceil (2 * L) : ℝ) := Nat.le_ceil (2 * L)
    simp only [k, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hexp_le : 2 + 2 * L ^ 2 + 4 * (k : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by
    have h4L2 : 4 * L ^ 2 ≤ ((k : ℝ) - 6) ^ 2 := by nlinarith
    push_cast; nlinarith
  have ht_eq : (t : ℝ) = (2 : ℝ) ^ (L ^ 2) := by
    rw [hL_sq, Real.rpow_logb (by norm_num) (by norm_num) ht_pos]
  have hsq : ((2 : ℝ) * (t : ℝ) * (3 : ℝ) ^ k) ^ 2 ≤ ((8 / 5 : ℝ) ^ (k ^ 2)) ^ 2 := by
    calc ((2 : ℝ) * (t : ℝ) * (3 : ℝ) ^ k) ^ 2
        = (2 : ℝ) ^ (2 : ℝ) * ((t : ℝ) ^ (2 : ℝ)) * ((9 : ℝ) ^ k) := by
          rw [mul_pow, mul_pow, show ((3 : ℝ) ^ k) ^ 2 = (9 : ℝ) ^ k by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          norm_cast
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) ^ (L ^ 2)) ^ (2 : ℝ) * ((16 : ℝ) ^ k) := by
          rw [ht_eq]; gcongr; norm_num
      _ = (2 : ℝ) ^ (2 + 2 * L ^ 2 + 4 * (k : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (L ^ 2) 2,
            show (16 : ℝ) ^ k = (2 : ℝ) ^ (4 * (k : ℝ)) by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)],
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ (k ^ 2) := Real.rpow_natCast 2 (k ^ 2)
      _ ≤ ((8 / 5 : ℝ) ^ 2) ^ (k ^ 2) := by gcongr; norm_num
      _ = ((8 / 5 : ℝ) ^ (k ^ 2)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  nlinarith [sq_nonneg ((8 / 5 : ℝ) ^ (k ^ 2) - (2 : ℝ) * (t : ℝ) * (3 : ℝ) ^ k),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) (k ^ 2),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k]

private lemma exists_connected_shortPath_finset {W : Type*} [DecidableEq W]
    {F : SimpleGraph W} {S : Finset W} {x y : W}
    (hx : x ∉ S) (hy : y ∉ S) (hp : HasShortPathAvoid F S x y) :
    ∃ P : Finset W, (∀ v ∈ P, v ∉ S) ∧ x ∈ P ∧ y ∈ P ∧
      (F.induce (P : Set W)).Connected ∧ #(P \ {x}) ≤ 3 := by
  rcases hp with rfl | hadj | ⟨z, hz, hxz, hzy⟩ | ⟨z₁, z₂, hz₁, hz₂, hxz₁, hz₁z₂, hz₂y⟩
  · refine ⟨{x}, by simp [hx], by simp, by simp, ?_, by simp⟩
    rw [connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨x, by simp⟩⟩⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    subst ha; subst hb; exact .refl _
  · refine ⟨{x, y}, by simp [hx, hy], by simp, by simp, ?_, ?_⟩
    · rw [connected_iff]
      have hxy : (F.induce (({x, y} : Finset W) : Set W)).Adj ⟨x, by simp⟩ ⟨y, by simp⟩ := hadj
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨x, by simp⟩⟩⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact .refl _
      · exact hxy.reachable
      · exact hxy.symm.reachable
      · exact .refl _
    · have hsub : ({x, y} : Finset W) \ {x} ⊆ {y} := fun w hw ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
      exact (Finset.card_le_card hsub).trans (by simp)
  · refine ⟨{x, z, y}, by simp [hx, hy, hz], by simp, by simp, ?_, ?_⟩
    · rw [connected_iff]
      have h1 : (F.induce (({x, z, y} : Finset W) : Set W)).Adj ⟨x, by simp⟩ ⟨z, by simp⟩ := hxz
      have h2 : (F.induce (({x, z, y} : Finset W) : Set W)).Adj ⟨z, by simp⟩ ⟨y, by simp⟩ := hzy
      have hreach_x : ∀ a : (({x, z, y} : Finset W) : Set W),
          (F.induce (({x, z, y} : Finset W) : Set W)).Reachable ⟨x, by simp⟩ a := by
        rintro ⟨a, ha⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl
        · exact .refl _
        · exact h1.reachable
        · exact h1.reachable.trans h2.reachable
      exact ⟨fun a b ↦ (hreach_x a).symm.trans (hreach_x b), ⟨⟨x, by simp⟩⟩⟩
    · have hsub : ({x, z, y} : Finset W) \ {x} ⊆ {z, y} := fun w hw ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))
  · refine ⟨{x, z₁, z₂, y}, by simp [hx, hy, hz₁, hz₂], by simp, by simp, ?_, ?_⟩
    · rw [connected_iff]
      let P : Finset W := {x, z₁, z₂, y}
      have h1 : (F.induce (P : Set W)).Adj ⟨x, by simp [P]⟩ ⟨z₁, by simp [P]⟩ := hxz₁
      have h2 : (F.induce (P : Set W)).Adj ⟨z₁, by simp [P]⟩ ⟨z₂, by simp [P]⟩ := hz₁z₂
      have h3 : (F.induce (P : Set W)).Adj ⟨z₂, by simp [P]⟩ ⟨y, by simp [P]⟩ := hz₂y
      have hreach_x : ∀ a : (P : Set W),
          (F.induce (P : Set W)).Reachable ⟨x, by simp [P]⟩ a := by
        rintro ⟨a, ha⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact .refl _
        · exact h1.reachable
        · exact h1.reachable.trans h2.reachable
        · exact (h1.reachable.trans h2.reachable).trans h3.reachable
      exact ⟨fun a b ↦ (hreach_x a).symm.trans (hreach_x b), ⟨⟨x, by simp⟩⟩⟩
    · have hsub : ({x, z₁, z₂, y} : Finset W) \ {x} ⊆ {z₁, z₂, y} := fun w hw ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
      exact (Finset.card_le_card hsub).trans Finset.card_le_three

private lemma exists_good_tuple {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {t k r : ℕ}
    (hrt : r < t) (hm_pos : 0 < Fintype.card W)
    (hdeg : ∀ u : W, (7 / 16 : ℝ) * (Fintype.card W : ℝ) ≤ (F.degree u : ℝ))
    (hkt : 3 * (k : ℝ) * (t : ℝ) ≤ (1 / 64 : ℝ) * (Fintype.card W : ℝ))
    (hexp : (2 : ℝ) * (t : ℝ) * (3 : ℝ) ^ k ≤ (8 / 5 : ℝ) ^ (k ^ 2))
    (B : Fin r → Finset W)
    (hB_card : ∀ i, #(B i) ≤ 3 * k)
    (hB_miss : ∀ i, (#(Finset.univ.filter fun w : W ↦ ∀ b ∈ B i, ¬ F.Adj b w) : ℝ) ≤
      2 * (5 / 8 : ℝ) ^ k * (Fintype.card W : ℝ)) :
    let U := Finset.univ.biUnion B
    let R := Finset.univ \ U
    ∃ f : Fin k → W, (∀ j, f j ∈ R) ∧
      (#(Finset.univ.filter fun w : W ↦ ∀ j : Fin k, ¬ F.Adj (f j) w) : ℝ) ≤
        2 * (5 / 8 : ℝ) ^ k * (Fintype.card W : ℝ) ∧
      ∀ i : Fin r, ∃ j : Fin k, ∃ b ∈ B i, F.Adj b (f j) := by
  classical
  intro U R
  let m : ℝ := (Fintype.card W : ℝ)
  have hm_real_pos : 0 < m := Nat.cast_pos.mpr hm_pos
  have hU_card : (#U : ℝ) ≤ (1 / 64 : ℝ) * m := by
    have h1 : #U ≤ ∑ i : Fin r, #(B i) := Finset.card_biUnion_le
    have h2 : ∑ i : Fin r, #(B i) ≤ ∑ _i : Fin r, (3 * k) :=
      Finset.sum_le_sum fun i _ ↦ hB_card i
    have h3 : #U ≤ r * (3 * k) := by simpa using h1.trans h2
    have h3' : (#U : ℝ) ≤ (r : ℝ) * (3 * (k : ℝ)) := by exact_mod_cast h3
    have hrt' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt.le
    nlinarith
  have hR_add : (#R : ℝ) + (#U : ℝ) = m := by
    have h : #R + #U = Fintype.card W := by
      simpa [R, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    dsimp only [m]; exact_mod_cast h
  have hR_ge : (63 / 64 : ℝ) * m ≤ (#R : ℝ) := by linarith
  have hR_le : (#R : ℝ) ≤ m := by
    dsimp only [m]; exact_mod_cast Finset.card_le_univ R
  have hR_pos : (0 : ℝ) < (#R : ℝ) := by linarith
  have h2m_le_3R : 2 * m ≤ 3 * (#R : ℝ) := by linarith
  let RSub := (R : Set W)
  have hcardRSub : Fintype.card RSub = #R := Fintype.card_coe R
  let Ω : Finset (Fin k → RSub) := Finset.univ
  have hΩ_card : (#Ω : ℝ) = (#R : ℝ) ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardRSub, Nat.cast_pow]
  have hNonN_le : ∀ w : W, (#(R.filter fun x ↦ ¬ F.Adj x w) : ℝ) ≤ (5 / 8 : ℝ) * (#R : ℝ) := by
    intro w
    have hsub : (F.neighborFinset w) \ U ⊆ R.filter fun x ↦ F.Adj x w := fun x hx ↦ by
      obtain ⟨hxn, hxU⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩,
        ((F.mem_neighborFinset w x).mp hxn).symm⟩
    have hdeg_le : F.degree w ≤ #(R.filter fun x ↦ F.Adj x w) + #U := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card_sdiff_add_card.trans
        (Nat.add_le_add_right (Finset.card_le_card hsub) _)
    have hpart := Finset.card_filter_add_card_filter_not (s := R) (p := fun x ↦ F.Adj x w)
    have hdeg_le' : (F.degree w : ℝ) ≤ (#(R.filter fun x ↦ F.Adj x w) : ℝ) + (#U : ℝ) := by
      exact_mod_cast hdeg_le
    have hpart' : (#(R.filter fun x ↦ F.Adj x w) : ℝ) +
        (#(R.filter fun x ↦ ¬ F.Adj x w) : ℝ) = (#R : ℝ) := by exact_mod_cast hpart
    have hdw := hdeg w; linarith
  let Miss : (Fin k → RSub) → Finset W :=
    fun f ↦ Finset.univ.filter fun w : W ↦ ∀ j : Fin k, ¬ F.Adj (f j).1 w
  have hsum_miss : ∑ f ∈ Ω, (#(Miss f) : ℝ) ≤ m * (5 / 8 : ℝ) ^ k * (#R : ℝ) ^ k := by
    have hnat_sum : ∑ f : Fin k → RSub, #(Miss f) =
        ∑ w : W, (#(R.filter fun x ↦ ¬ F.Adj x w)) ^ k := by
      calc ∑ f : Fin k → RSub, #(Miss f)
          = ∑ f : Fin k → RSub, ∑ w : W, if (∀ j : Fin k, ¬ F.Adj (f j).1 w) then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
        _ = ∑ w : W, ∑ f : Fin k → RSub, if (∀ j : Fin k, ¬ F.Adj (f j).1 w) then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ w : W, (#(R.filter fun x ↦ ¬ F.Adj x w)) ^ k := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← Finset.card_filter]
            let T : Finset RSub := Finset.univ.filter fun x : RSub ↦ ¬ F.Adj x.1 w
            have hfilter_eq : (Finset.univ.filter fun f : Fin k → RSub ↦
                ∀ j : Fin k, ¬ F.Adj (f j).1 w) = Fintype.piFinset fun _ : Fin k ↦ T := by
              ext f; simp [T, Fintype.mem_piFinset]
            rw [hfilter_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
            congr 1
            refine Finset.card_bij (fun x _ ↦ x.1)
              (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
            obtain ⟨hxR, hxn⟩ := Finset.mem_filter.mp hx
            exact ⟨⟨x, hxR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxn⟩, rfl⟩
    have hreal_sum : ∑ f ∈ Ω, (#(Miss f) : ℝ) =
        ∑ w : W, (#(R.filter fun x ↦ ¬ F.Adj x w) : ℝ) ^ k := by exact_mod_cast hnat_sum
    rw [hreal_sum]
    calc ∑ w : W, (#(R.filter fun x ↦ ¬ F.Adj x w) : ℝ) ^ k
        ≤ ∑ _w : W, ((5 / 8 : ℝ) * (#R : ℝ)) ^ k :=
          Finset.sum_le_sum fun w _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hNonN_le w) k
      _ = m * (5 / 8 : ℝ) ^ k * (#R : ℝ) ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, m]; ring
  let Bad₀ : Finset (Fin k → RSub) :=
    Ω.filter fun f ↦ 2 * (5 / 8 : ℝ) ^ k * m < (#(Miss f) : ℝ)
  have hBad₀_lt : (#Bad₀ : ℝ) < (1 / 2 : ℝ) * (#R : ℝ) ^ k := by
    rcases Bad₀.eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · have hgt : ∑ _f ∈ Bad₀, (2 * (5 / 8 : ℝ) ^ k * m) < ∑ f ∈ Bad₀, (#(Miss f) : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne fun f hf ↦ (Finset.mem_filter.mp hf).2
      have hle : ∑ f ∈ Bad₀, (#(Miss f) : ℝ) ≤ ∑ f ∈ Ω, (#(Miss f) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hcomb : (#Bad₀ : ℝ) * (2 * (5 / 8 : ℝ) ^ k * m) <
          m * (5 / 8 : ℝ) ^ k * (#R : ℝ) ^ k := by
        simpa [Finset.sum_const, nsmul_eq_mul] using lt_of_lt_of_le hgt (hle.trans hsum_miss)
      have hpos_fac : 0 < (5 / 8 : ℝ) ^ k * m := by positivity
      nlinarith
  let Bad : Fin r → Finset (Fin k → RSub) := fun i ↦
    Ω.filter fun f ↦ ¬ ∃ j : Fin k, ∃ b ∈ B i, F.Adj b (f j).1
  have hBad_le : ∀ i : Fin r,
      (#(Bad i) : ℝ) ≤ (3 : ℝ) ^ k * (5 / 8 : ℝ) ^ (k ^ 2) * (#R : ℝ) ^ k := fun i ↦ by
    let Mi : Finset W := Finset.univ.filter fun w : W ↦ ∀ b ∈ B i, ¬ F.Adj b w
    let Ti : Finset RSub := Finset.univ.filter fun x : RSub ↦ x.1 ∈ Mi
    have hBad_eq : Bad i = Fintype.piFinset fun _ : Fin k ↦ Ti := by
      ext f
      simp only [Bad, Ω, Ti, Mi, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, not_exists, not_and]
    have hTi_le : #Ti ≤ #Mi := Finset.card_le_card_of_injOn Subtype.val
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    have hBad_card : #(Bad i) ≤ (#Mi) ^ k := by
      rw [hBad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left hTi_le k
    have hBad_real : (#(Bad i) : ℝ) ≤ (#Mi : ℝ) ^ k := by exact_mod_cast hBad_card
    have hMi_le : (#Mi : ℝ) ≤ 3 * (5 / 8 : ℝ) ^ k * (#R : ℝ) := by
      have h1 : (#Mi : ℝ) ≤ 2 * (5 / 8 : ℝ) ^ k * m := hB_miss i
      have hpow : (0 : ℝ) ≤ (5 / 8 : ℝ) ^ k := by positivity
      nlinarith
    calc (#(Bad i) : ℝ)
        ≤ (#Mi : ℝ) ^ k := hBad_real
      _ ≤ (3 * (5 / 8 : ℝ) ^ k * (#R : ℝ)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hMi_le k
      _ = (3 : ℝ) ^ k * (5 / 8 : ℝ) ^ (k ^ 2) * (#R : ℝ) ^ k := by
          rw [mul_pow, mul_pow, ← pow_mul, sq]
  let BadAll : Finset (Fin k → RSub) := Bad₀ ∪ Finset.univ.biUnion Bad
  have hBadAll_lt : (#BadAll : ℝ) < (#Ω : ℝ) := by
    have h12 : (#BadAll : ℝ) ≤ (#Bad₀ : ℝ) + ∑ i : Fin r, (#(Bad i) : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hsum_bad : ∑ i : Fin r, (#(Bad i) : ℝ) ≤
        (r : ℝ) * ((3 : ℝ) ^ k * (5 / 8 : ℝ) ^ (k ^ 2) * (#R : ℝ) ^ k) :=
      (Finset.sum_le_sum fun i _ ↦ hBad_le i).trans (by simp [Finset.sum_const, nsmul_eq_mul])
    have hcoeff : (r : ℝ) * ((3 : ℝ) ^ k * (5 / 8 : ℝ) ^ (k ^ 2)) ≤ (1 / 2 : ℝ) := by
      have hrt' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt.le
      have hprod1 : (8 / 5 : ℝ) ^ (k ^ 2) * (5 / 8 : ℝ) ^ (k ^ 2) = 1 := by
        rw [← mul_pow]; norm_num
      have h2t : (2 : ℝ) * (t : ℝ) * (3 : ℝ) ^ k * (5 / 8 : ℝ) ^ (k ^ 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hexp (by positivity)).trans hprod1.le
      have : (0 : ℝ) ≤ (3 : ℝ) ^ k * (5 / 8 : ℝ) ^ (k ^ 2) := by positivity
      nlinarith
    have hRk_pos : (0 : ℝ) < (#R : ℝ) ^ k := pow_pos hR_pos k
    have hsum_half : ∑ i : Fin r, (#(Bad i) : ℝ) ≤ (1 / 2 : ℝ) * (#R : ℝ) ^ k := by
      calc ∑ i : Fin r, (#(Bad i) : ℝ)
          ≤ ((r : ℝ) * ((3 : ℝ) ^ k * (5 / 8 : ℝ) ^ (k ^ 2))) * (#R : ℝ) ^ k := by
            linarith [hsum_bad]
        _ ≤ (1 / 2 : ℝ) * (#R : ℝ) ^ k := mul_le_mul_of_nonneg_right hcoeff hRk_pos.le
    rw [hΩ_card]; linarith
  have hdiff_pos : 0 < #(Ω \ BadAll) := by
    have hcard_lt : #BadAll < #Ω := Nat.cast_lt.mp hBadAll_lt
    have hadd : #(Ω \ BadAll) + #BadAll = #Ω :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ BadAll)
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hdiff_pos
  have hf_not : f ∉ BadAll := (Finset.mem_sdiff.mp hf).2
  have hf0 : f ∉ Bad₀ := fun h ↦ hf_not (Finset.mem_union_left _ h)
  have hf_miss : (#(Miss f) : ℝ) ≤ 2 * (5 / 8 : ℝ) ^ k * m := by
    simpa [Bad₀, Ω, not_lt] using hf0
  refine ⟨fun j ↦ (f j).1, fun j ↦ (f j).2, hf_miss, fun i ↦ ?_⟩
  have hfi : f ∉ Bad i := fun h ↦
    hf_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))
  simpa [Bad, Ω] using hfi

private lemma exists_clique_minor_of_shortPath_dense {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hm : 1728 * (t : ℝ) * Real.sqrt (Real.logb 2 (t : ℝ)) ≤ (Fintype.card W : ℝ))
    (hdeg : ∀ u : W, (7 / 16 : ℝ) * (Fintype.card W : ℝ) ≤ (F.degree u : ℝ))
    (hpath : ∀ (S : Finset W), (#S : ℝ) ≤ (1 / 32 : ℝ) * (Fintype.card W : ℝ) →
      ∀ x ∉ S, ∀ y ∉ S, HasShortPathAvoid F S x y) :
    IsMinor (completeGraph (Fin t)) F := by
  classical
  set L : ℝ := Real.sqrt (Real.logb 2 (t : ℝ))
  let k : ℕ := Nat.ceil (2 * L) + 6
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hL_ge1 : (1 : ℝ) ≤ L := one_le_sqrt_logb_two ht
  have hk_ge1 : 1 ≤ k := by omega
  have hk_le : (k : ℝ) ≤ 9 * L := by
    have hceil : (Nat.ceil (2 * L) : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    simp only [k, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hkt : 3 * (k : ℝ) * (t : ℝ) ≤ (1 / 64 : ℝ) * (Fintype.card W : ℝ) := by
    have : 3 * (k : ℝ) * (t : ℝ) ≤ 27 * (t : ℝ) * L := by nlinarith
    linarith
  have hm_pos : 0 < Fintype.card W := by
    have hpos_r : (0 : ℝ) < (Fintype.card W : ℝ) := by nlinarith
    exact Nat.cast_pos.mp hpos_r
  have hexp := two_mul_nat_mul_three_pow_le_eight_fifths_pow_sq ht
  have hind : ∀ r ≤ t, ∃ B : Fin r → Finset W,
      (∀ i, (B i).Nonempty) ∧
      (∀ i, (F.induce (B i : Set W)).Connected) ∧
      (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ i, #(B i) ≤ 3 * k) ∧
      (∀ i j, i ≠ j → ∃ a ∈ B i, ∃ b ∈ B j, F.Adj a b) ∧
      (∀ i, (#(Finset.univ.filter fun w : W ↦ ∀ b ∈ B i, ¬ F.Adj b w) : ℝ) ≤
        2 * (5 / 8 : ℝ) ^ k * (Fintype.card W : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ r ih =>
      intro hr_le
      have hrt : r < t := by omega
      obtain ⟨B, hB_ne, hB_conn, hB_disj, hB_card, hB_adj, hB_miss⟩ := ih (by omega)
      let U : Finset W := Finset.univ.biUnion B
      obtain ⟨f, hfR, hf_miss, hf_adj⟩ :=
        exists_good_tuple hrt hm_pos hdeg hkt hexp B hB_card hB_miss
      have hU_card : (#U : ℝ) ≤ (1 / 32 : ℝ) * (Fintype.card W : ℝ) := by
        have h1 : #U ≤ ∑ i : Fin r, #(B i) := Finset.card_biUnion_le
        have h2 : ∑ i : Fin r, #(B i) ≤ ∑ _i : Fin r, (3 * k) :=
          Finset.sum_le_sum fun i _ ↦ hB_card i
        have h3 : #U ≤ r * (3 * k) := by simpa using h1.trans h2
        have h3' : (#U : ℝ) ≤ (r : ℝ) * (3 * (k : ℝ)) := by exact_mod_cast h3
        have hrt' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt.le
        nlinarith
      let j0 : Fin k := ⟨0, by omega⟩
      have hf_notU : ∀ j : Fin k, f j ∉ U := fun j ↦ (Finset.mem_sdiff.mp (hfR j)).2
      have hP_ex : ∀ j : Fin k, ∃ P : Finset W,
          (∀ v ∈ P, v ∉ U) ∧ f j0 ∈ P ∧ f j ∈ P ∧
          (F.induce (P : Set W)).Connected ∧ #(P \ {f j0}) ≤ 3 := fun j ↦
        exists_connected_shortPath_finset (hf_notU j0) (hf_notU j)
          (hpath U hU_card (f j0) (hf_notU j0) (f j) (hf_notU j))
      let P : Fin k → Finset W := fun j ↦ if j = j0 then {f j0} else (hP_ex j).choose
      have hP_notU : ∀ j v, v ∈ P j → v ∉ U := fun j v hv ↦ by
        by_cases hj : j = j0
        · subst hj; simp only [P, ↓reduceIte, Finset.mem_singleton] at hv; exact hv ▸ hf_notU j0
        · simp only [P, hj, ↓reduceIte] at hv; exact (hP_ex j).choose_spec.1 v hv
      have hP_j0 : ∀ j, f j0 ∈ P j := fun j ↦ by
        by_cases hj : j = j0
        · subst hj; simp [P]
        · simp only [P, hj, ↓reduceIte]; exact (hP_ex j).choose_spec.2.1
      have hP_fj : ∀ j, f j ∈ P j := fun j ↦ by
        by_cases hj : j = j0
        · subst hj; simp [P]
        · simp only [P, hj, ↓reduceIte]; exact (hP_ex j).choose_spec.2.2.1
      have hP_conn : ∀ j, (F.induce (P j : Set W)).Connected := fun j ↦ by
        by_cases hj : j = j0
        · have hPe : P j = {f j0} := by simp [P, hj]
          rw [hPe, connected_iff]
          refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨f j0, by simp⟩⟩⟩
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          subst ha; subst hb; exact .refl _
        · have hPe : P j = (hP_ex j).choose := by simp [P, hj]
          rw [hPe]; exact (hP_ex j).choose_spec.2.2.2.1
      have hP_card : ∀ j, j ≠ j0 → #(P j \ {f j0}) ≤ 3 := fun j hj ↦ by
        have hPe : P j = (hP_ex j).choose := by simp [P, hj]
        rw [hPe]; exact (hP_ex j).choose_spec.2.2.2.2
      let Bnew : Finset W := Finset.univ.biUnion P
      have hBnew_notU : ∀ v ∈ Bnew, v ∉ U := fun v hv ↦ by
        obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv; exact hP_notU j v hvj
      have hBnew_fj : ∀ j, f j ∈ Bnew := fun j ↦
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hP_fj j⟩
      have hBnew_ne : Bnew.Nonempty := ⟨f j0, hBnew_fj j0⟩
      have hBnew_conn : (F.induce (Bnew : Set W)).Connected := by
        rw [connected_iff]
        have hreach : ∀ a : (Bnew : Set W),
            (F.induce (Bnew : Set W)).Reachable ⟨f j0, hBnew_fj j0⟩ a := by
          rintro ⟨a, ha⟩
          obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp ha
          have hsub : (P j : Set W) ⊆ (Bnew : Set W) := fun x hx ↦
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩
          exact ((hP_conn j).preconnected ⟨f j0, hP_j0 j⟩ ⟨a, haj⟩).map (F.induceHomOfLE hsub).toHom
        exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨⟨f j0, hBnew_fj j0⟩⟩⟩
      have hBnew_card : #Bnew ≤ 3 * k := by
        have hsub : Bnew ⊆ {f j0} ∪ (Finset.univ.erase j0).biUnion (fun j ↦ P j \ {f j0}) := by
          intro v hv
          by_cases hv0 : v = f j0
          · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hv0)
          · refine Finset.mem_union_right _ ?_
            obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
            have hjne : j ≠ j0 := fun hj ↦ by
              subst hj; simp only [P, ↓reduceIte, Finset.mem_singleton] at hvj; exact hv0 hvj
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩,
              Finset.mem_sdiff.mpr ⟨hvj, by simp [hv0]⟩⟩
        have h1 : #Bnew ≤ 1 + #((Finset.univ.erase j0).biUnion (fun j ↦ P j \ {f j0})) :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
        have h2 : #((Finset.univ.erase j0).biUnion (fun j ↦ P j \ {f j0})) ≤ (k - 1) * 3 := by
          calc _ ≤ ∑ j ∈ Finset.univ.erase j0, #(P j \ {f j0}) := Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ Finset.univ.erase j0, 3 :=
                Finset.sum_le_sum fun j hj ↦ hP_card j (Finset.ne_of_mem_erase hj)
            _ = (k - 1) * 3 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j0)]
        omega
      have hBnew_miss : (#(Finset.univ.filter fun w : W ↦ ∀ b ∈ Bnew, ¬ F.Adj b w) : ℝ) ≤
          2 * (5 / 8 : ℝ) ^ k * (Fintype.card W : ℝ) := by
        have hsub : (Finset.univ.filter fun w : W ↦ ∀ b ∈ Bnew, ¬ F.Adj b w) ⊆
            (Finset.univ.filter fun w : W ↦ ∀ j : Fin k, ¬ F.Adj (f j) w) := fun w hw ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun j ↦
            (Finset.mem_filter.mp hw).2 (f j) (hBnew_fj j)⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hf_miss
      have hBnew_disj : ∀ i : Fin r, Disjoint (B i) Bnew := fun i ↦
        Finset.disjoint_left.mpr fun v hvi hvnew ↦
          hBnew_notU v hvnew (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩)
      let B' : Fin (r + 1) → Finset W := Fin.snoc B Bnew
      refine ⟨B', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [B'] using hBnew_ne
        · simpa [B'] using hB_ne j
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [show B' (Fin.last r) = Bnew by simp [B']]; exact hBnew_conn
        · rw [show B' j.castSucc = B j by simp [B']]; exact hB_conn j
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact absurd rfl hij
        · simp only [B', Fin.snoc_last, Fin.snoc_castSucc]; exact (hBnew_disj j').symm
        · simp only [B', Fin.snoc_last, Fin.snoc_castSucc]; exact hBnew_disj i'
        · simp only [B', Fin.snoc_castSucc]
          exact hB_disj fun h ↦ hij (congrArg Fin.castSucc h)
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [B'] using hBnew_card
        · simpa [B'] using hB_card j
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact absurd rfl hij
        · simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
          obtain ⟨l, b, hb, hbf⟩ := hf_adj j'
          exact ⟨f l, hBnew_fj l, b, hb, hbf.symm⟩
        · simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
          obtain ⟨l, b, hb, hbf⟩ := hf_adj i'
          exact ⟨b, hb, f l, hBnew_fj l, hbf⟩
        · simp only [B', Fin.snoc_castSucc]
          exact hB_adj i' j' fun h ↦ hij (congrArg Fin.castSucc h)
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [B'] using hBnew_miss
        · simpa [B'] using hB_miss j
  obtain ⟨B, hB_ne, hB_conn, hB_disj, _, hB_adj, _⟩ := hind t le_rfl
  exact isMinor_iff _ _ |>.mpr ⟨fun i ↦ (B i : Set W), isMinorModel_iff _ _ _ |>.mpr
    ⟨fun i ↦ hB_ne i, hB_conn, fun i j hij ↦ Finset.disjoint_coe.mpr (hB_disj hij),
      fun i j hij ↦ hB_adj i j hij⟩⟩

end BranchSetConstruction

/-! ### 4. Main Kostochka–Thomason Theorems -/

section MainTheorems

variable {V : Type*}

/-- **Kostochka–Thomason theorem** (existence form): for every integer $t \ge 2$, any finite simple
graph `G` with `G.averageDegree ≥ 10368 * t * √(log₂ t)` contains the complete graph
`completeGraph (Fin t)` as a graph minor. -/
theorem exists_isMinor_completeGraph_of_averageDegree_ge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (havg : 10368 * (t : ℝ) * Real.sqrt (Real.logb 2 (t : ℝ)) ≤ G.averageDegree) :
    IsMinor (completeGraph (Fin t)) G := by
  classical
  set L : ℝ := Real.sqrt (Real.logb 2 (t : ℝ))
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hL_ge1 : (1 : ℝ) ≤ L := one_le_sqrt_logb_two ht
  let a : ℝ := 5184 * (t : ℝ) * L
  have ha_pos : 0 < a := by positivity
  have havg' : 2 * a ≤ G.averageDegree := by linarith
  obtain ⟨m, F, _, hFG, hm_ge, hF_deg⟩ := exists_dense_minor_of_averageDegree_ge ha_pos havg'
  have hm_ge64 : (64 : ℝ) ≤ (Fintype.card (Fin m) : ℝ) := by
    rw [Fintype.card_fin]; nlinarith
  have hF_deg' : ∀ u : Fin m, (Fintype.card (Fin m) : ℝ) / 2 - 1 ≤ (F.degree u : ℝ) := by
    simpa [Fintype.card_fin] using hF_deg
  obtain ⟨A, hA_card, hA_deg, hA_path⟩ :=
    exists_shortPath_dense_induced_subgraph hm_ge64 hF_deg'
  have hcardA : Fintype.card (A : Set (Fin m)) = #A := Fintype.card_coe A
  have hA_ge : 1728 * (t : ℝ) * L ≤ (Fintype.card (A : Set (Fin m)) : ℝ) := by
    rw [hcardA]; rw [Fintype.card_fin] at hA_card; linarith
  have hA_deg' : ∀ u : (A : Set (Fin m)),
      (7 / 16 : ℝ) * (Fintype.card (A : Set (Fin m)) : ℝ) ≤
        ((F.induce (A : Set (Fin m))).degree u : ℝ) := by
    simpa [hcardA] using hA_deg
  have hA_path' : ∀ (S : Finset (A : Set (Fin m))),
      (#S : ℝ) ≤ (1 / 32 : ℝ) * (Fintype.card (A : Set (Fin m)) : ℝ) →
      ∀ x ∉ S, ∀ y ∉ S, HasShortPathAvoid (F.induce (A : Set (Fin m))) S x y := by
    simpa [hcardA] using hA_path
  have hKt_F' : IsMinor (completeGraph (Fin t)) (F.induce (A : Set (Fin m))) :=
    exists_clique_minor_of_shortPath_dense ht hA_ge hA_deg' hA_path'
  exact (hKt_F'.trans (F.isMinor_induce (A : Set (Fin m)))).trans hFG

/-- **Kostochka–Thomason theorem** (average-degree upper bound): for every integer $t \ge 2$, any
finite simple graph `G` with no `completeGraph (Fin t)` minor satisfies
`G.averageDegree ≤ 10368 * t * √(log₂ t)`. -/
theorem averageDegree_le_of_not_isMinor_completeGraph [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.averageDegree ≤ 10368 * (t : ℝ) * Real.sqrt (Real.logb 2 (t : ℝ)) := by
  by_contra! hlt
  exact hfree (exists_isMinor_completeGraph_of_averageDegree_ge ht hlt.le)

/-- **Kostochka–Thomason theorem** (edge-count upper bound): for every integer $t \ge 2$, any
finite simple graph `G` with no `completeGraph (Fin t)` minor has at most
`5184 * t * √(log₂ t) * |V|` edges. -/
theorem card_edgeFinset_le_kostochkaThomason [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    (#G.edgeFinset : ℝ) ≤
      5184 * (t : ℝ) * Real.sqrt (Real.logb 2 (t : ℝ)) * (Fintype.card V : ℝ) := by
  cases isEmpty_or_nonempty V
  · have hemp : G.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
    simp [hemp]
  · have havg := averageDegree_le_of_not_isMinor_completeGraph ht hfree
    have hmul := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith

end MainTheorems

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete $K_5$-minor-free witness: `completeGraph (Fin 4)` ($K_4$) excludes $K_5$ as a minor
and has average degree `3`. -/
theorem not_isMinor_completeGraph_fin5_completeGraph_fin4_and_averageDegree :
    ¬ IsMinor (completeGraph (Fin 5)) (completeGraph (Fin 4)) ∧
      (completeGraph (Fin 4)).averageDegree = 3 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle := h.card_le; simp at hle
  · simpa [completeGraph] using (averageDegree_top (V := Fin 4)).trans (by norm_num)

/-- Concrete $K_3$-minor-free witness: `completeGraph (Fin 2)` ($K_2$) excludes $K_3$ as a minor
and has average degree `1`. -/
theorem not_isMinor_completeGraph_fin3_completeGraph_fin2_and_averageDegree :
    ¬ IsMinor (completeGraph (Fin 3)) (completeGraph (Fin 2)) ∧
      (completeGraph (Fin 2)).averageDegree = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle := h.card_le; simp at hle
  · simpa [completeGraph] using (averageDegree_top (V := Fin 2)).trans (by norm_num)

/-- Concrete positive clique-minor witness: for every `1 ≤ t`, `completeGraph (Fin t)` ($K_t$)
contains itself as a minor and has average degree `t - 1`. -/
theorem isMinor_completeGraph_self_and_averageDegree {t : ℕ} (ht : 1 ≤ t) :
    IsMinor (completeGraph (Fin t)) (completeGraph (Fin t)) ∧
      (completeGraph (Fin t)).averageDegree = (t : ℝ) - 1 := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  refine ⟨IsMinor.refl _, ?_⟩
  simpa [completeGraph] using averageDegree_top (V := Fin t)

end Witnesses

end SimpleGraph
