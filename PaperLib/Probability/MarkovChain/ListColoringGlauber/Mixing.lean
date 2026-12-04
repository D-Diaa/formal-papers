module

public import PaperLib.Probability.MarkovChain.ListColoringGlauber.Basic

import PaperLib.Probability.MarkovChain.DisjointDecomposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi

/-!
# Recoloring Connectivity, Spectral Mixing Bounds, and the Jerrum–Vigoda Conjecture

Develops $(\deg + 2)$-list-recoloring reachability
(`PaperLib.SimpleGraph.ListColoring.RecolorReachable`,
`PaperLib.SimpleGraph.ListColoring.recolorReachable_of_degree_add_two_le`), irreducibility and
primitivity of heat-bath Glauber dynamics
(`PaperLib.ProbabilityTheory.isIrreducible_glauberMatrix_of_degree_add_two_le`,
`PaperLib.ProbabilityTheory.isPrimitive_glauberMatrix_of_degree_add_two_le`), variational Laplacian
gap and quarter-variation mixing bounds
(`PaperLib.ProbabilityTheory.secondEigenvalue_glauberMatrix_le_one_sub_iff`,
`PaperLib.ProbabilityTheory.isPrimitive_glauberMatrix_of_secondEigenvalue_lt_one`,
`PaperLib.ProbabilityTheory.mixingTime_glauberMatrix_quarter_le_log_four_div`,
`PaperLib.ProbabilityTheory.mixingTime_glauberMatrix_quarter_le_three_mul_log_div`,
`PaperLib.ProbabilityTheory.mixingTime_glauberMatrix_quarter_le_three_mul_card_mul_log_div`), and
the Jerrum–Vigoda $(\Delta + 2)$ Glauber mixing conjecture
(`PaperLib.ProbabilityTheory.GlauberListColoringMixingConjectureFor`,
`PaperLib.ProbabilityTheory.GlauberListColoringMixingConjecture`) together with its unconditional
$\Delta = 0$ coupon-collector base case
(`PaperLib.ProbabilityTheory.glauberListColoringMixingConjectureFor_zero`) and $q = \Delta + 1$
frozen counterexample on $K_2$ (`PaperLib.ProbabilityTheory.glauberMatrix_top_fin_two_eq_one`,
`PaperLib.ProbabilityTheory.maxTvDist_glauberMatrix_top_fin_two`).

## Main definitions

* `PaperLib.SimpleGraph.ListColoring.RecolorReachable`: reflexive-transitive single-vertex
  recoloring reachability on proper list colorings.
* `PaperLib.ProbabilityTheory.GlauberListColoringMixingConjectureFor`,
  `PaperLib.ProbabilityTheory.GlauberListColoringMixingConjecture`: the open Jerrum–Vigoda
  $(\Delta + 2)$ polynomial mixing-time conjecture for heat-bath Glauber dynamics on list colorings.

## Main results

* `PaperLib.SimpleGraph.ListColoring.recolorReachable_of_degree_add_two_le`: connectivity of the
  single-vertex recoloring graph when $|L(v)| \ge \deg_G(v) + 2$ for every vertex $v$.
* `PaperLib.ProbabilityTheory.isIrreducible_glauberMatrix_of_degree_add_two_le`,
  `PaperLib.ProbabilityTheory.isPrimitive_glauberMatrix_of_degree_add_two_le`: irreducibility and
  primitivity under $(\deg + 2)$-list palettes.
* `PaperLib.ProbabilityTheory.secondEigenvalue_glauberMatrix_le_one_sub_iff`,
  `PaperLib.ProbabilityTheory.isPrimitive_glauberMatrix_of_secondEigenvalue_lt_one`,
  `PaperLib.ProbabilityTheory.le_absSpectralGap_glauberMatrix`,
  `PaperLib.ProbabilityTheory.mixingTime_glauberMatrix_quarter_le_log_four_div`,
  `PaperLib.ProbabilityTheory.mixingTime_glauberMatrix_quarter_le_three_mul_log_div`,
  `PaperLib.ProbabilityTheory.mixingTime_glauberMatrix_quarter_le_three_mul_card_mul_log_div`:
  variational Laplacian gap characterization, spectral primitivity, and mixing-time upper bounds.
* `PaperLib.ProbabilityTheory.tvDistVec_glauberMatrix_pow_le_of_maxDegree_eq_zero`,
  `PaperLib.ProbabilityTheory.glauberListColoringMixingConjectureFor_zero`: unconditional
  $\Delta = 0$ base case via coupon-collector product mixing.
* `PaperLib.ProbabilityTheory.glauberMatrix_top_fin_two_eq_one`,
  `PaperLib.ProbabilityTheory.maxTvDist_glauberMatrix_top_fin_two`: sharpness counterexample on
  $K_2$ at $q = \Delta + 1$.

## References

* M. Jerrum, *A very simple algorithm for estimating the number of $k$-colorings of a low-degree
  graph*, Random Structures & Algorithms 7 (1995), 157–165, doi:10.1002/rsa.3240070205.
* E. Vigoda, *Improved bounds for sampling colorings*, J. Math. Phys. 41 (2000), 1555–1569,
  doi:10.1063/1.533196.
* M. Dyer and A. Frieze, *Randomly coloring graphs with lower bounds on girth and maximum degree*,
  Random Structures & Algorithms 23 (2003), 167–178, doi:10.1002/rsa.10087.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, AMS, 2008,
  doi:10.1090/mbk/058.
* D. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge Univ. Press, 2009, doi:10.1017/cbo9780511581274.

## Tags

Markov chain, Glauber dynamics, list coloring, mixing time, Jerrum-Vigoda conjecture
-/

public section

open scoped BigOperators Matrix Finset
open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Single-vertex list-recoloring reachability under `deg + 2` -/

section RecolorReachability

private def finsetSubEmb' {V : Type*} {S' S : Finset V} (hsub : S' ⊆ S) : S' ↪ S where
  toFun w := ⟨w.1, hsub w.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : S ↦ z.1) h)

private lemma degree_comap_finsetSubEmb'_le {V : Type*} {S : Finset V} {H : SimpleGraph S}
    [DecidableRel H.Adj] {S' : Finset V} (hsub : S' ⊆ S) (v : S') :
    (H.comap (finsetSubEmb' hsub)).degree v ≤ H.degree (finsetSubEmb' hsub v) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine (Finset.card_map (finsetSubEmb' hsub)).symm.trans_le (card_le_card fun w hw ↦ ?_)
  rcases mem_map.mp hw with ⟨z, hz, rfl⟩
  exact (H.mem_neighborFinset _ _).mpr
    (((H.comap (finsetSubEmb' hsub)).mem_neighborFinset _ _).mp hz)

private lemma degree_comap_univ' {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : (Finset.univ : Finset V)) :
    (G.comap (Function.Embedding.subtype _)).degree v = G.degree v.1 := by
  let H₀ := G.comap (Function.Embedding.subtype (· ∈ (Finset.univ : Finset V)))
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ (G.mem_neighborFinset _ _).mpr ((H₀.mem_neighborFinset _ _).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
      ⟨⟨w, mem_univ w⟩, (H₀.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw), rfl⟩

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Reflexive-transitive reachability relation generated by single-vertex `ListColoring.recolor`
steps on `ListColoring G L`. -/
inductive ListColoring.RecolorReachable {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} : ListColoring G L → ListColoring G L → Prop
  | refl (x : ListColoring G L) : ListColoring.RecolorReachable x x
  | step {x z : ListColoring G L} (v : V) (a : C) (ha : a ∈ availColors G L x v) :
      ListColoring.RecolorReachable (x.recolor v a ha) z → ListColoring.RecolorReachable x z

/-- Transitivity of `PaperLib.SimpleGraph.ListColoring.RecolorReachable`. -/
lemma ListColoring.RecolorReachable.trans {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} {x y z : ListColoring G L} (h₁ : x.RecolorReachable y)
    (h₂ : y.RecolorReachable z) : x.RecolorReachable z := by
  induction h₁ with | refl => exact h₂ | step v a ha _ ih => exact .step v a ha (ih h₂)

/-- Single-step constructor for `PaperLib.SimpleGraph.ListColoring.RecolorReachable`. -/
lemma ListColoring.RecolorReachable.single {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : ListColoring G L) (v : V) (a : C) (ha : a ∈ availColors G L x v) :
    x.RecolorReachable (x.recolor v a ha) := .step v a ha (.refl _)

/-- Under `∀ v, G.degree v + 2 ≤ (L v).card`, any two proper list colorings in `ListColoring G L`
are connected by single-vertex `ListColoring.recolor` steps. -/
theorem ListColoring.recolorReachable_of_degree_add_two_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset C} (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    (x y : ListColoring G L) : x.RecolorReachable y := by
  have haux : ∀ n : ℕ, ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj]
      (M : S → Finset C), S.card = n → (∀ v : S, H.degree v + 2 ≤ (M v).card) →
      ∀ x₁ x₂ : ListColoring H M, x₁.RecolorReachable x₂ := by
    intro n; induction n with
    | zero =>
      intro S H _ M hcard _ x₁ x₂
      have hE : IsEmpty S := Fintype.card_eq_zero_iff.mp ((Fintype.card_coe S).trans hcard)
      rw [show x₁ = x₂ from ListColoring.ext (funext fun v ↦ (hE.false v).elim)]; exact .refl _
    | succ m ih =>
      intro S H _ M hcard hM x₁ x₂
      obtain ⟨u₀, hu₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
      let u : S := ⟨u₀, hu₀⟩
      have hsub : S.erase u₀ ⊆ S := erase_subset u₀ S
      let emb := finsetSubEmb' hsub
      let H' : SimpleGraph (S.erase u₀) := H.comap emb
      let res : ListColoring H M → ListColoring H' (fun v ↦ M (emb v)) := fun z ↦
        ⟨fun v ↦ z (emb v), fun v ↦ z.mem_list (emb v),
          fun {v₁ v₂} hadj ↦ z.adj_ne (u := emb v₁) (v := emb v₂) hadj⟩
      have hreach' := ih (S.erase u₀) H' (fun v ↦ M (emb v)) (by rw [card_erase_of_mem hu₀]; omega)
        (fun v ↦
          (Nat.add_le_add_right (degree_comap_finsetSubEmb'_le hsub v) 2).trans (hM (emb v)))
        (res x₁) (res x₂)
      have hlift : ∀ {z₁' z₂' : ListColoring H' (fun v ↦ M (emb v))},
          z₁'.RecolorReachable z₂' → ∀ z₁ : ListColoring H M, res z₁ = z₁' →
          ∃ z₂ : ListColoring H M, res z₂ = z₂' ∧ z₁.RecolorReachable z₂ := by
        intro z₁' z₂' hr; induction hr with
        | refl => intro z₁ hz₁; exact ⟨z₁, hz₁, .refl z₁⟩
        | @step w₁' _ v' a ha' _ ih_step =>
          intro z₁ hz₁
          have ha_non_u : ∀ w : S, w ≠ u → H.Adj (emb v') w → z₁ w ≠ a := fun w hw hadj ↦ by
            have hw1 : w.1 ≠ u₀ := fun h ↦ hw (Subtype.ext h)
            let w' : S.erase u₀ := ⟨w.1, mem_erase.mpr ⟨hw1, w.2⟩⟩
            have hzw : z₁ (emb w') = w₁' w' := congrArg (fun q : ListColoring H' _ ↦ q w') hz₁
            rw [show emb w' = w from Subtype.ext rfl] at hzw
            exact hzw ▸ (mem_availColors_iff.mp ha').2 w' hadj
          by_cases hconflict : H.Adj (emb v') u ∧ z₁ u = a
          · let F : Finset C := insert a ((H.neighborFinset u).image z₁)
            have hF_card : F.card ≤ H.degree u + 1 := (card_insert_le _ _).trans
              (Nat.add_le_add_right (card_image_le.trans_eq (H.card_neighborFinset_eq_degree u)) 1)
            obtain ⟨b, hb⟩ : (M u \ F).Nonempty := card_pos.mp
              (by have := le_card_sdiff F (M u); have := hM u; omega)
            have hb_ne_a : b ≠ a := fun hba ↦ (mem_sdiff.mp hb).2 (hba ▸ mem_insert_self a _)
            have hb_av : b ∈ availColors H M z₁ u := mem_availColors_iff.mpr
              ⟨(mem_sdiff.mp hb).1, fun w hadj hzw ↦ (mem_sdiff.mp hb).2
                (mem_insert_of_mem (mem_image.mpr ⟨w, (H.mem_neighborFinset u w).mpr hadj, hzw⟩))⟩
            let z_mid := z₁.recolor u b hb_av
            have ha_mid : a ∈ availColors H M z_mid (emb v') := mem_availColors_iff.mpr
              ⟨(mem_availColors_iff.mp ha').1, fun w hadj ↦ by
                by_cases hwu : w = u
                · subst hwu; simpa [z_mid] using hb_ne_a
                · rw [ListColoring.recolor_of_ne _ _ _ _ hwu]; exact ha_non_u w hwu hadj⟩
            let z_next := z_mid.recolor (emb v') a ha_mid
            have hres_next : res z_next = w₁'.recolor v' a ha' := by
              ext w'; by_cases hwv : w' = v'
              · subst hwv; simp [res, z_next]
              · change z_next (emb w') = (w₁'.recolor v' a ha') w'
                rw [z_mid.recolor_of_ne _ _ _ (fun h ↦ hwv (emb.injective h)),
                  z₁.recolor_of_ne _ _ _ (fun h ↦ (mem_erase.mp w'.2).1 (congrArg (·.1) h)),
                  w₁'.recolor_of_ne _ _ _ hwv]
                exact congrArg (fun q : ListColoring H' _ ↦ q w') hz₁
            obtain ⟨z₂, hz₂, htail⟩ := ih_step z_next hres_next
            exact ⟨z₂, hz₂, (ListColoring.RecolorReachable.single z₁ u b hb_av).trans
              ((ListColoring.RecolorReachable.single z_mid (emb v') a ha_mid).trans htail)⟩
          · have ha_z₁ : a ∈ availColors H M z₁ (emb v') := mem_availColors_iff.mpr
              ⟨(mem_availColors_iff.mp ha').1, fun w hadj ↦ by
                by_cases hwu : w = u
                · subst hwu; exact fun hzu ↦ hconflict ⟨hadj, hzu⟩
                · exact ha_non_u w hwu hadj⟩
            let z_next := z₁.recolor (emb v') a ha_z₁
            have hres_next : res z_next = w₁'.recolor v' a ha' := by
              ext w'; by_cases hwv : w' = v'
              · subst hwv; simp [res, z_next]
              · change z_next (emb w') = (w₁'.recolor v' a ha') w'
                rw [z₁.recolor_of_ne _ _ _ (fun h ↦ hwv (emb.injective h)),
                  w₁'.recolor_of_ne _ _ _ hwv]
                exact congrArg (fun q : ListColoring H' _ ↦ q w') hz₁
            obtain ⟨z₂, hz₂, htail⟩ := ih_step z_next hres_next
            exact ⟨z₂, hz₂,
              (ListColoring.RecolorReachable.single z₁ (emb v') a ha_z₁).trans htail⟩
      obtain ⟨z₂, hz₂, hreach₁⟩ := hlift hreach' x₁ rfl
      have heq_non_u : ∀ w : S, w ≠ u → z₂ w = x₂ w := fun w hw ↦ by
        have hw1 : w.1 ≠ u₀ := fun h ↦ hw (Subtype.ext h)
        let w' : S.erase u₀ := ⟨w.1, mem_erase.mpr ⟨hw1, w.2⟩⟩
        have hzw : z₂ (emb w') = x₂ (emb w') := congrArg (fun q : ListColoring H' _ ↦ q w') hz₂
        rwa [show emb w' = w from Subtype.ext rfl] at hzw
      have hx₂_av : x₂ u ∈ availColors H M z₂ u := by
        rw [availColors_congr_of_adj (G := H) (L := M) (v := u)
          (fun w hadj ↦ heq_non_u w hadj.ne.symm)]
        exact x₂.self_mem_availColors u
      have hfinal : z₂.recolor u (x₂ u) hx₂_av = x₂ := by
        ext w; by_cases hwu : w = u <;>
          [subst hwu; rw [ListColoring.recolor_of_ne _ _ _ _ hwu, heq_non_u w hwu]]; simp
      exact hreach₁.trans (hfinal ▸ ListColoring.RecolorReachable.single z₂ u (x₂ u) hx₂_av)
  let H₀ := G.comap (Function.Embedding.subtype (· ∈ (Finset.univ : Finset V)))
  let toUniv : ListColoring G L → ListColoring H₀ (fun v ↦ L v.1) := fun z ↦
    ⟨fun v ↦ z v.1, fun v ↦ z.mem_list v.1, fun {u v} hadj ↦ z.adj_ne (u := u.1) (v := v.1) hadj⟩
  let fromUniv : ListColoring H₀ (fun v ↦ L v.1) → ListColoring G L := fun z ↦
    ⟨fun v ↦ z ⟨v, mem_univ v⟩, fun v ↦ z.mem_list ⟨v, mem_univ v⟩,
      fun {u v} hadj ↦ z.adj_ne (u := ⟨u, mem_univ u⟩) (v := ⟨v, mem_univ v⟩) hadj⟩
  have hmap : ∀ {z₁ z₂ : ListColoring H₀ (fun v ↦ L v.1)},
      z₁.RecolorReachable z₂ → (fromUniv z₁).RecolorReachable (fromUniv z₂) := by
    intro z₁ z₂ hr; induction hr with
    | refl => exact .refl _
    | @step w₁ _ v a ha _ ih_m =>
      have haG : a ∈ availColors G L (fromUniv w₁) v.1 := mem_availColors_iff.mpr
        ⟨(mem_availColors_iff.mp ha).1,
          fun u hadj ↦ (mem_availColors_iff.mp ha).2 ⟨u, mem_univ u⟩ hadj⟩
      have hrec : (fromUniv w₁).recolor v.1 a haG = fromUniv (w₁.recolor v a ha) := by
        ext u; simp only [ListColoring.coe_recolor, fromUniv]
        by_cases huv : u = v.1
        · subst huv; rw [Function.update_self,
            show (⟨v.1, mem_univ v.1⟩ : (Finset.univ : Finset V)) = v from Subtype.ext rfl,
            Function.update_self]
        · rw [Function.update_of_ne huv,
            Function.update_of_ne (fun h ↦ huv (congrArg Subtype.val h))]
      exact (hrec ▸ ListColoring.RecolorReachable.single (fromUniv w₁) v.1 a haG).trans ih_m
  exact hmap (haux (Finset.univ : Finset V).card Finset.univ H₀ (fun v ↦ L v.1) rfl
    (fun v ↦ by rw [degree_comap_univ']; exact hL v.1) (toUniv x) (toUniv y))

end RecolorReachability

end PaperLib.SimpleGraph

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory _root_.SimpleGraph PaperLib.SimpleGraph Matrix

/-! ### 2. `(deg + 2)`-irreducibility, primitivity, and spectral-gap mixing bounds -/

section ConnectivityAndSpectralMixing
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

private lemma glauberMatrix_recolor_pos [Nonempty V] (x : ListColoring G L) (v : V) (a : C)
    (ha : a ∈ availColors G L x v) : 0 < glauberMatrix G L x (x.recolor v a ha) := by
  rw [glauberMatrix_apply]
  refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (sum_pos'
    (fun i _ ↦ (isStochasticMatrix_glauberSiteProj G L i).nonneg x (x.recolor v a ha))
    ⟨v, mem_univ v, ?_⟩)
  rw [glauberSiteProj_apply]
  split_ifs with hcond
  · exact one_div_pos.mpr (Nat.cast_pos.mpr (x.card_availColors_pos v))
  · exact (hcond fun j hj ↦ x.recolor_of_ne v a ha hj).elim

/-- Under `∀ v, G.degree v + 2 ≤ (L v).card` and `[Nonempty V]`, `glauberMatrix G L` is
irreducible. -/
theorem isIrreducible_glauberMatrix_of_degree_add_two_le [Nonempty V]
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) : (glauberMatrix G L).IsIrreducible := by
  have hnn := (isStochasticMatrix_glauberMatrix G L).nonneg
  rw [isIrreducible_iff_forall_hasAccess hnn]; intro x y
  induction ListColoring.recolorReachable_of_degree_add_two_le hL x y with
  | refl z => exact hasAccess_of_pos (glauberMatrix_diag_pos G L z)
  | step v a ha _ ih => exact (hasAccess_of_pos (glauberMatrix_recolor_pos _ v a ha)).trans hnn ih

/-- Under `∀ v, G.degree v + 2 ≤ (L v).card` and `[Nonempty V]`, `glauberMatrix G L` is
primitive. -/
theorem isPrimitive_glauberMatrix_of_degree_add_two_le [Nonempty V]
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) : (glauberMatrix G L).IsPrimitive := by
  have hIrr := isIrreducible_glauberMatrix_of_degree_add_two_le (G := G) (L := L) hL
  rw [isPrimitive_iff_isIrreducible_and_isAperiodic]
  refine ⟨hIrr, fun x ↦ ⟨1, fun k hk ↦ ?_⟩⟩
  induction k with
  | zero => omega
  | succ r ihr =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using glauberMatrix_diag_pos G L x
    · exact pow_apply_add_pos_of_pos (m := r) (n := 1) hIrr.nonneg (ihr (by omega))
        (by simpa using glauberMatrix_diag_pos G L x)

/-- Variational characterization of `secondEigenvalue ≤ 1 - ε` via `glauberNormalizedLaplacian`. -/
theorem secondEigenvalue_glauberMatrix_le_one_sub_iff [Nonempty V]
    [Nontrivial (ListColoring G L)] {ε : ℝ} :
    (glauberMatrix G L).secondEigenvalue ≤ 1 - ε ↔
      ∀ g : ListColoring G L → ℝ,
        l2Inner (uniformListColoringDist G L) g (fun _ ↦ 1) = 0 →
        ε * l2Inner (uniformListColoringDist G L) g g ≤
          l2Inner (uniformListColoringDist G L) (glauberNormalizedLaplacian G L *ᵥ g) g := by
  have hP := isStochasticMatrix_glauberMatrix G L
  have hrev := isReversibleMeasure_glauberMatrix G L
  have hprob := isProbDist_uniformListColoringDist G L
  have hpos := uniformListColoringDist_pos G L
  have hgap : (glauberMatrix G L).secondEigenvalue ≤ 1 - ε ↔ ε ≤ (glauberMatrix G L).spectralGap :=
    by rw [spectralGap_def]; constructor <;> intro h <;> linarith
  rw [hgap, le_spectralGap_iff_forall_mul_l2Var_le hP hrev hprob hpos]
  have hlap (g : ListColoring G L → ℝ) :
      (glauberMatrix G L).dirichletEnergy (uniformListColoringDist G L) g =
        l2Inner (uniformListColoringDist G L) (glauberNormalizedLaplacian G L *ᵥ g) g := by
    rw [dirichletEnergy_def, dirichletForm_def, l2Inner_comm]
    congr 1; ext x; simp [glauberNormalizedLaplacian_def, sub_mulVec]
  refine ⟨fun hall g hg0 ↦ ?_, fun hmean f ↦ ?_⟩
  · have h := hall g; rwa [l2Var_def, hg0, zero_pow two_ne_zero, sub_zero, hlap] at h
  · set c : ℝ := l2Inner (uniformListColoringDist G L) f (fun _ ↦ 1)
    have hg0 : l2Inner (uniformListColoringDist G L) (fun x ↦ f x - c) (fun _ ↦ 1) = 0 := by
      simp only [c, l2Inner_def, mul_one, mul_sub, sum_sub_distrib, ← sum_mul,
        hprob.sum_eq_one, one_mul, sub_self]
    have h := hmean (fun x ↦ f x - c) hg0
    rwa [← l2Var_eq_l2Inner_sub_mean hprob f, ← hlap,
      dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP) f c] at h

/-- Strict spectral gap `secondEigenvalue < 1` implies `(glauberMatrix G L).IsPrimitive`. -/
theorem isPrimitive_glauberMatrix_of_secondEigenvalue_lt_one [Nonempty V]
    [Nonempty (ListColoring G L)] (hlt : (glauberMatrix G L).secondEigenvalue < 1) :
    (glauberMatrix G L).IsPrimitive := by
  have hP := isStochasticMatrix_glauberMatrix G L
  have hrev := isReversibleMeasure_glauberMatrix G L
  have hprob := isProbDist_uniformListColoringDist G L
  have hpos := uniformListColoringDist_pos G L
  set r : ℝ := (glauberMatrix G L).secondEigenvalueAbs
  have hr_nn : 0 ≤ r := secondEigenvalueAbs_nonneg _
  have habs : r < 1 := by rwa [show r = _ from secondEigenvalueAbs_glauberMatrix G L]
  set N : ℝ := (Fintype.card (ListColoring G L) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn habs))
    (1 / (2 * N * √N)) (by positivity)
  refine ⟨hP.nonneg, max K 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1), fun x y ↦ ?_⟩
  set t : ℕ := max K 1
  have hrt : r ^ t < 1 / (2 * N * √N) := by
    have hd := hK t (le_max_left K 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nn t)] at hd
  have htv := tvDistVec_pow_row_le_sqrt_inv hP hrev hprob hpos t x
  rw [uniformListColoringDist_apply, one_div_one_div] at htv
  have hpt : |(glauberMatrix G L ^ t) x y - 1 / N| ≤
      2 * tvDistVec ((glauberMatrix G L ^ t) x) (uniformListColoringDist G L) := by
    rw [tvDistVec_apply, show 2 * ((1 / 2 : ℝ) * _) = _ by ring]
    simpa [uniformListColoringDist_apply, N] using
      single_le_sum (f := fun z ↦ |(glauberMatrix G L ^ t) x z - uniformListColoringDist G L z|)
        (fun _ _ ↦ abs_nonneg _) (mem_univ y)
  have hlt_inv : |(glauberMatrix G L ^ t) x y - 1 / N| < 1 / N := calc
    |(glauberMatrix G L ^ t) x y - 1 / N| ≤ √N * r ^ t := by linarith
    _ < √N * (1 / (2 * N * √N)) := mul_lt_mul_of_pos_left hrt (Real.sqrt_pos.mpr hN_pos)
    _ = 1 / (2 * N) := by
        have hs : √N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'; field_simp [hs, hN_pos.ne']
    _ < 1 / N := (one_div_lt_one_div (by positivity) hN_pos).mpr (by linarith)
  linarith [(abs_lt.mp hlt_inv).1]

/-- Spectral gap transfer: `secondEigenvalue ≤ 1 - ε` implies `ε ≤ absSpectralGap`. -/
theorem le_absSpectralGap_glauberMatrix [Nonempty V] [Nonempty (ListColoring G L)] {ε : ℝ}
    (hgap : (glauberMatrix G L).secondEigenvalue ≤ 1 - ε) :
    ε ≤ (glauberMatrix G L).absSpectralGap := by
  rw [absSpectralGap_def, secondEigenvalueAbs_glauberMatrix G L]; linarith

/-- Quarter-variation mixing bound `(1 / ε) * log (4 / μ_min)` from `secondEigenvalue ≤ 1 - ε`. -/
theorem mixingTime_glauberMatrix_quarter_le_log_four_div [Nonempty V]
    [Nonempty (ListColoring G L)] {ε : ℝ} (hε : 0 < ε)
    (hgap : (glauberMatrix G L).secondEigenvalue ≤ 1 - ε) :
    ((glauberMatrix G L).mixingTime (uniformListColoringDist G L) (1 / 4) : ℝ) ≤
      (1 / ε) * Real.log (4 / univ.inf' univ_nonempty (uniformListColoringDist G L)) := by
  have hP := isStochasticMatrix_glauberMatrix G L
  have hrev := isReversibleMeasure_glauberMatrix G L
  have hprob := isProbDist_uniformListColoringDist G L
  have hPrim := isPrimitive_glauberMatrix_of_secondEigenvalue_lt_one (G := G) (L := L) (by linarith)
  have hbd := mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one hP hPrim hrev hprob
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hm_pos : 0 < univ.inf' univ_nonempty (uniformListColoringDist G L) :=
    (lt_inf'_iff univ_nonempty).mpr fun x _ ↦ uniformListColoringDist_pos G L x
  have hrel : (glauberMatrix G L).relaxationTime ≤ 1 / ε := by
    rw [relaxationTime_def]
    exact one_div_le_one_div_of_le hε (le_absSpectralGap_glauberMatrix hgap)
  rw [show ((1 / 4 : ℝ) * univ.inf' univ_nonempty (uniformListColoringDist G L))⁻¹ =
    4 / univ.inf' univ_nonempty (uniformListColoringDist G L) by field_simp [hm_pos.ne']] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_right hrel
    (Real.log_nonneg ((one_le_div hm_pos).mpr (by linarith [hprob.inf'_le_one]))))

/-- Simplified quarter-variation mixing bound `3 * log (1 / μ_min) / ε`. -/
theorem mixingTime_glauberMatrix_quarter_le_three_mul_log_div [Nonempty V]
    [Nonempty (ListColoring G L)] {ε : ℝ} (hε : 0 < ε)
    (hgap : (glauberMatrix G L).secondEigenvalue ≤ 1 - ε) :
    ((glauberMatrix G L).mixingTime (uniformListColoringDist G L) (1 / 4) : ℝ) ≤
      3 * Real.log (1 / univ.inf' univ_nonempty (uniformListColoringDist G L)) / ε := by
  by_cases hsub : Subsingleton (ListColoring G L)
  · obtain ⟨x₀⟩ := ‹Nonempty (ListColoring G L)›
    have hcard : Fintype.card (ListColoring G L) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨x₀, fun y ↦ Subsingleton.elim y x₀⟩
    have htmix : (glauberMatrix G L).mixingTime (uniformListColoringDist G L) (1 / 4) = 0 :=
      Nat.eq_zero_of_le_zero <| mixingTime_le_of_le <| maxTvDist_le_of_forall (by norm_num)
        fun ν hν ↦ by
          have hν_eq : ν ᵥ* (glauberMatrix G L) ^ 0 = uniformListColoringDist G L := by
            ext y; rw [pow_zero, vecMul_one, Subsingleton.elim y x₀, uniformListColoringDist_apply,
              hcard, Nat.cast_one, div_one]
            have hsum := hν.sum_eq_one
            rwa [show (univ : Finset (ListColoring G L)) = {x₀} by
              ext z; simp [Subsingleton.elim z x₀], sum_singleton] at hsum
          rw [hν_eq, tvDistVec_self]; norm_num
    rw [htmix, Nat.cast_zero, inf'_uniformListColoringDist_eq, hcard, Nat.cast_one, div_one,
      div_one, Real.log_one, mul_zero, zero_div]
  · have : Nontrivial (ListColoring G L) := not_subsingleton_iff_nontrivial.mp hsub
    set m : ℝ := univ.inf' univ_nonempty (uniformListColoringDist G L)
    have hm_pos : 0 < m :=
      (lt_inf'_iff univ_nonempty).mpr fun x _ ↦ uniformListColoringDist_pos G L x
    have h2_le : 2 ≤ 1 / m :=
      (le_div_iff₀ hm_pos).mpr (by linarith [(isProbDist_uniformListColoringDist G L).inf'_le_half])
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have hlog_bd : Real.log (4 / m) ≤ 3 * Real.log (1 / m) := by
      rw [show 4 / m = 4 * (1 / m) by ring, Real.log_mul (by norm_num) (by positivity), hlog4]
      linarith [Real.log_le_log (by norm_num) h2_le]
    exact (mixingTime_glauberMatrix_quarter_le_log_four_div hε hgap).trans
      ((one_div_mul_eq_div _ _).trans_le (div_le_div_of_nonneg_right hlog_bd hε.le))

/-- Vertex-scaled quarter-variation mixing bound `3 * |V| * log (1 / μ_min) / ε`, obtained as an
immediate `|V| ≥ 1` weakening of `mixingTime_glauberMatrix_quarter_le_three_mul_log_div`. -/
theorem mixingTime_glauberMatrix_quarter_le_three_mul_card_mul_log_div [Nonempty V]
    [Nonempty (ListColoring G L)] {ε : ℝ} (hε : 0 < ε)
    (hgap : (glauberMatrix G L).secondEigenvalue ≤ 1 - ε) :
    ((glauberMatrix G L).mixingTime (uniformListColoringDist G L) (1 / 4) : ℝ) ≤
      3 * (Fintype.card V : ℝ) *
        Real.log (1 / univ.inf' univ_nonempty (uniformListColoringDist G L)) / ε := by
  set m : ℝ := univ.inf' univ_nonempty (uniformListColoringDist G L)
  have hm_pos : 0 < m :=
    (lt_inf'_iff univ_nonempty).mpr fun x _ ↦ uniformListColoringDist_pos G L x
  have hlog_nn : 0 ≤ Real.log (1 / m) :=
    Real.log_nonneg ((one_le_div hm_pos).mpr (isProbDist_uniformListColoringDist G L).inf'_le_one)
  have hV : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  exact (mixingTime_glauberMatrix_quarter_le_three_mul_log_div hε hgap).trans
    (div_le_div_of_nonneg_right (by nlinarith) hε.le)

end ConnectivityAndSpectralMixing

/-! ### 3. Jerrum–Vigoda `(Δ + 2)` Glauber mixing conjecture, `Δ = 0` base case, and `K_2`
sharpness -/

section OpenConjectureAndBenchmarks

/-- The Jerrum–Vigoda `(Δ + 2)` polynomial mixing conjecture at maximum degree `Δ : ℕ` for
heat-bath Glauber dynamics on proper list colorings (M. Jerrum, *Random Structures & Algorithms*
7(2), 157–165, 1995; E. Vigoda, *J. Math. Phys.* 41(3), 1555–1569, 2000). The uniform palette
size parameter `q ≥ Δ + 2` is logically equivalent to `Δ + 2 ≤ (L v).card` for all `v`, and is
retained to match the standard `q`-list-coloring formulation in the literature. -/
def GlauberListColoringMixingConjectureFor (Δ : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
    ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → ∀ (q : ℕ), Δ + 2 ≤ q → ∀ (L : Fin n → Finset ℕ), (∀ v, q ≤ (L v).card) →
      ((glauberMatrix G L).mixingTime (uniformListColoringDist G L) (1 / 4) : ℝ) ≤ C * (n : ℝ) ^ d

lemma glauberListColoringMixingConjectureFor_def (Δ : ℕ) :
    GlauberListColoringMixingConjectureFor Δ =
      (∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
        ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.maxDegree ≤ Δ → ∀ (q : ℕ), Δ + 2 ≤ q →
          ∀ (L : Fin n → Finset ℕ), (∀ v, q ≤ (L v).card) →
          ((glauberMatrix G L).mixingTime (uniformListColoringDist G L) (1 / 4) : ℝ) ≤
            C * (n : ℝ) ^ d) := by rfl

lemma glauberListColoringMixingConjectureFor_iff {Δ : ℕ} :
    GlauberListColoringMixingConjectureFor Δ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
        ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.maxDegree ≤ Δ → ∀ (q : ℕ), Δ + 2 ≤ q →
          ∀ (L : Fin n → Finset ℕ), (∀ v, q ≤ (L v).card) →
          ((glauberMatrix G L).mixingTime (uniformListColoringDist G L) (1 / 4) : ℝ) ≤
            C * (n : ℝ) ^ d := by rfl

/-- The global Jerrum–Vigoda `(Δ + 2)` Glauber list-coloring mixing conjecture across all `Δ : ℕ`
(Jerrum, *Random Structures & Algorithms* 7(2), 157–165, 1995; Vigoda, *J. Math. Phys.* 41(3),
1555–1569, 2000). -/
def GlauberListColoringMixingConjecture : Prop :=
  ∀ Δ : ℕ, GlauberListColoringMixingConjectureFor Δ

lemma glauberListColoringMixingConjecture_def :
    GlauberListColoringMixingConjecture =
      ∀ Δ : ℕ, GlauberListColoringMixingConjectureFor Δ := by rfl

lemma glauberListColoringMixingConjecture_iff :
    GlauberListColoringMixingConjecture ↔ ∀ Δ : ℕ, GlauberListColoringMixingConjectureFor Δ :=
  by rfl

section EdgelessCouponCollector

private lemma isProperColoring_of_maxDegree_le_zero {V C : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 0) (c : V → C) :
    G.IsProperColoring c := fun u v hadj ↦ by
  have := (G.degree_le_maxDegree u).trans hmax
  have : 0 < G.degree u :=
    G.card_neighborFinset_eq_degree u ▸ card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  omega

private lemma availColors_eq_of_maxDegree_le_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 0) (L : Fin n → Finset ℕ)
    (x : Fin n → ℕ) (i : Fin n) : availColors G L x i = L i := by
  ext a; simp only [mem_availColors_iff, and_iff_left_iff_imp]
  intro _ u hadj
  exact absurd ((G.degree_le_maxDegree i).trans hmax) (not_le_of_gt
    (G.card_neighborFinset_eq_degree i ▸ card_pos.mpr ⟨u, (G.mem_neighborFinset i u).mpr hadj⟩))

private lemma card_listColoring_of_maxDegree_le_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 0) (L : Fin n → Finset ℕ) :
    Fintype.card (ListColoring G L) = ∏ v : Fin n, (L v).card := by
  rw [← Fintype.card_piFinset L, ← Fintype.card_coe (Fintype.piFinset L)]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x, Fintype.mem_piFinset.mpr x.mem_list⟩
      invFun := fun y ↦ ⟨y.1, Fintype.mem_piFinset.mp y.2,
        isProperColoring_of_maxDegree_le_zero hmax y.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def edgelessTrajLaw {n : ℕ} {G : SimpleGraph (Fin n)}
    (L : Fin n → Finset ℕ) (x₀ : ListColoring G L) {t : ℕ} (w : Fin t → Fin n) :
    ListColoring G L → ℝ :=
  fun y ↦ if ∀ v : Fin n, v ∉ univ.image w → y v = x₀ v then
    ∏ v ∈ univ.image w, (1 / ((L v).card : ℝ)) else 0

private lemma isProbDist_edgelessTrajLaw {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 0) {L : Fin n → Finset ℕ} (hL : ∀ v, 1 ≤ (L v).card)
    (x₀ : ListColoring G L) {t : ℕ} (w : Fin t → Fin n) :
    IsProbDist (edgelessTrajLaw L x₀ w) := by
  set S : Finset (Fin n) := univ.image w
  refine ⟨fun y ↦ by simp only [edgelessTrajLaw]; split_ifs <;> positivity, ?_⟩
  simp only [edgelessTrajLaw, ← sum_filter]
  let Pset := Fintype.piFinset fun v : S ↦ L v.1
  have hcard : (univ.filter fun y : ListColoring G L ↦ ∀ v, v ∉ S → y v = x₀ v).card = Pset.card :=
    by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun y ↦ ⟨fun v ↦ y.1 v.1, Fintype.mem_piFinset.mpr fun v ↦ y.1.mem_list v.1⟩
        invFun := fun z ↦
          let fn : Fin n → ℕ := fun v ↦ if hv : v ∈ S then z.1 ⟨v, hv⟩ else x₀ v
          have hmem : ∀ v, fn v ∈ L v := fun v ↦ by
            by_cases hv : v ∈ S
            · simpa [fn, hv] using Fintype.mem_piFinset.mp z.2 ⟨v, hv⟩
            · simp [fn, hv, x₀.mem_list v]
          ⟨⟨fn, hmem, isProperColoring_of_maxDegree_le_zero hmax fn⟩,
            mem_filter.mpr ⟨mem_univ _, fun v hv ↦ by simp [fn, hv]⟩⟩
        left_inv := fun y ↦ Subtype.ext <| ListColoring.ext <| funext fun v ↦ by
          by_cases hv : v ∈ S <;> [simp [hv]; simp [hv, ((mem_filter.mp y.2).2 v hv).symm]]
        right_inv := fun z ↦ Subtype.ext <| funext fun v ↦ by simp [v.2] }
  rw [sum_const, hcard, Fintype.card_piFinset, prod_coe_sort S (fun v ↦ (L v).card),
    nsmul_eq_mul, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact prod_eq_one fun v _ ↦ mul_one_div_cancel (Nat.cast_ne_zero.mpr (by have := hL v; omega))

private lemma edgelessTrajLaw_step {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 0) {L : Fin n → Finset ℕ} (x₀ : ListColoring G L) {t : ℕ}
    (w : Fin t → Fin n) (i : Fin n) :
    edgelessTrajLaw L x₀ w ᵥ* glauberSiteProj G L i = edgelessTrajLaw L x₀ (Fin.snoc w i) := by
  have himg_snoc : univ.image (Fin.snoc w i) = insert i (univ.image w) := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_insert]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
    · cases k using Fin.lastCases with
      | last => left; simpa using hk.symm
      | cast j => right; exact ⟨j, by simpa using hk⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last t, by simp⟩
      · exact ⟨j.castSucc, by simp⟩
  ext z; simp only [vecMul, dotProduct, glauberSiteProj_apply,
    availColors_eq_of_maxDegree_le_zero hmax L _ i, edgelessTrajLaw, himg_snoc]
  split_ifs with hz
  · by_cases hiS : i ∈ univ.image w
    · rw [insert_eq_of_mem hiS] at hz ⊢
      have hterm (y : ListColoring G L) :
          (if ∀ v, v ∉ univ.image w → y v = x₀ v then
            ∏ v ∈ univ.image w, 1 / ((L v).card : ℝ) else 0) *
            (if ∀ j, j ≠ i → z j = y j then 1 / ((L i).card : ℝ) else 0) =
          (∏ v ∈ univ.image w, 1 / ((L v).card : ℝ)) * glauberSiteProj G L i z y := by
        have hs := (isSymm_glauberSiteProj G L i).apply z y
        rw [← hs, glauberSiteProj_apply, availColors_eq_of_maxDegree_le_zero hmax L y i]
        split_ifs with h1 h2 h2
        · rfl
        · ring
        · exact (h1 fun v hvS ↦ (h2 v fun hvi ↦ hvS (hvi ▸ hiS)).symm.trans (hz v hvS)).elim
        · ring
      simp_rw [hterm, ← mul_sum, (isStochasticMatrix_glauberSiteProj G L i).row_sum z, mul_one]
    · let y₀ : ListColoring G L := ⟨Function.update z i (x₀ i),
        fun v ↦ by by_cases hvi : v = i <;> simp [hvi, x₀.mem_list, z.mem_list],
        isProperColoring_of_maxDegree_le_zero hmax _⟩
      rw [sum_eq_single y₀ (fun y _ hy ↦ ?_) (fun h ↦ (h (mem_univ y₀)).elim)]
      · have hy₀1 : ∀ v, v ∉ univ.image w → y₀ v = x₀ v := fun v hvS ↦ by
          by_cases hvi : v = i
          · subst hvi; simp [y₀]
          · simpa [y₀, hvi] using hz v (by simp [hvi, hvS])
        have hy₀2 : ∀ j, j ≠ i → z j = y₀ j := fun j hji ↦ by simp [y₀, hji]
        split_ifs; rw [prod_insert hiS, mul_comm]
      · split_ifs with h1 h2
        · exfalso; apply hy; ext k
          by_cases hki : k = i
          · subst hki; simpa [y₀] using h1 k hiS
          · simpa [y₀, hki] using (h2 k hki).symm
        all_goals ring
  · refine sum_eq_zero fun y _ ↦ ?_
    split_ifs with h1 h2
    · exfalso; refine hz fun v hv ↦ ?_
      exact (h2 v fun h ↦ hv (h ▸ mem_insert_self i (univ.image w))).trans
        (h1 v fun h ↦ hv (mem_insert_of_mem h))
    all_goals ring

private lemma glauberMatrix_pow_row_eq_edgelessTrajLaw {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 0)
    (L : Fin n → Finset ℕ) (x₀ : ListColoring G L) (t : ℕ) :
    (glauberMatrix G L ^ t) x₀ =
      fun y ↦ (1 / (n : ℝ) ^ t) * ∑ w : Fin t → Fin n, edgelessTrajLaw L x₀ w y := by
  induction t with
  | zero =>
    ext y
    have himg0 (w : Fin 0 → Fin n) : univ.image w = ∅ := by ext v; simp
    simp only [pow_zero, Matrix.one_apply, edgelessTrajLaw, himg0, notMem_empty, prod_empty,
      one_div_one, one_mul, sum_ite_irrel, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, pow_zero, one_smul]
    by_cases hxy : x₀ = y
    · subst hxy; simp
    · have hyx : ¬ ∀ v, y v = x₀ v := fun h ↦ hxy (ListColoring.ext (funext fun v ↦ (h v).symm))
      simp [hxy, hyx]
  | succ t ih =>
    have hrow : (glauberMatrix G L ^ (t + 1)) x₀ =
        (glauberMatrix G L ^ t) x₀ ᵥ* glauberMatrix G L := by
      ext z; simp [pow_succ, Matrix.mul_apply, vecMul, dotProduct]
    rw [hrow, ih]; ext z
    simp only [vecMul, dotProduct, glauberMatrix_apply, Fintype.card_fin]
    have hswap :
        (∑ y : ListColoring G L,
          (1 / (n : ℝ) ^ t * ∑ w : Fin t → Fin n, edgelessTrajLaw L x₀ w y) *
            (1 / (n : ℝ) * ∑ i : Fin n, glauberSiteProj G L i y z)) =
        (1 / (n : ℝ) ^ (t + 1)) * ∑ w : Fin t → Fin n, ∑ i : Fin n,
          (edgelessTrajLaw L x₀ w ᵥ* glauberSiteProj G L i) z := calc
      _ = ∑ y : ListColoring G L, ∑ w : Fin t → Fin n,
            ((1 / (n : ℝ) ^ t * edgelessTrajLaw L x₀ w y) *
              (1 / (n : ℝ) * ∑ i : Fin n, glauberSiteProj G L i y z)) :=
          sum_congr rfl fun y _ ↦ by rw [mul_sum, sum_mul]
      _ = ∑ w : Fin t → Fin n, ∑ y : ListColoring G L, ∑ i : Fin n,
            (1 / (n : ℝ) ^ (t + 1)) * (edgelessTrajLaw L x₀ w y * glauberSiteProj G L i y z) := by
          rw [sum_comm]; refine sum_congr rfl fun w _ ↦ sum_congr rfl fun y _ ↦ ?_
          rw [mul_sum, mul_sum, pow_succ]
          exact sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
          rw [mul_sum]; refine sum_congr rfl fun w _ ↦ ?_
          rw [mul_sum, sum_comm]
          exact sum_congr rfl fun i _ ↦ (mul_sum ..).symm
    rw [hswap]; congr 1
    simp_rw [edgelessTrajLaw_step hmax x₀]
    let e : (Fin t → Fin n) × Fin n ≃ (Fin (t + 1) → Fin n) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun f ↦ (Fin.init f, f (Fin.last t))
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun f ↦ Fin.snoc_init_self f }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ rfl

/-- Coupon-collector total-variation bound on edgeless graphs (`G.maxDegree ≤ 0`). -/
theorem tvDistVec_glauberMatrix_pow_le_of_maxDegree_eq_zero {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 0)
    {L : Fin n → Finset ℕ} (hL : ∀ v, 1 ≤ (L v).card) (x₀ : ListColoring G L) (t : ℕ) :
    tvDistVec ((glauberMatrix G L ^ t) x₀) (uniformListColoringDist G L) ≤
      (n : ℝ) * (1 - 1 / (n : ℝ)) ^ t := by
  have : Nonempty (ListColoring G L) := ⟨x₀⟩
  have hprob_unif := isProbDist_uniformListColoringDist G L
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [glauberMatrix_pow_row_eq_edgelessTrajLaw hmax L x₀ t]
  have hconv :
      tvDistVec (fun y ↦ (1 / (n : ℝ) ^ t) * ∑ w : Fin t → Fin n, edgelessTrajLaw L x₀ w y)
        (uniformListColoringDist G L) ≤
      (1 / (n : ℝ) ^ t) *
        ∑ w : Fin t → Fin n, tvDistVec (edgelessTrajLaw L x₀ w) (uniformListColoringDist G L) := by
    simp only [tvDistVec_apply]
    have hdiff (y : ListColoring G L) :
        (1 / (n : ℝ) ^ t) * (∑ w : Fin t → Fin n, edgelessTrajLaw L x₀ w y) -
          uniformListColoringDist G L y =
        (1 / (n : ℝ) ^ t) *
          ∑ w : Fin t → Fin n, (edgelessTrajLaw L x₀ w y - uniformListColoringDist G L y) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_sub, ← mul_assoc,
        one_div_mul_cancel (pow_ne_zero t hn_pos.ne'), one_mul]
    simp_rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hn_pos t)), ← mul_sum]
    rw [mul_left_comm (1 / 2 : ℝ), ← sum_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
    exact sum_le_sum fun y _ ↦ abs_sum_le_sum_abs _ univ
  have hterm (w : Fin t → Fin n) :
      tvDistVec (edgelessTrajLaw L x₀ w) (uniformListColoringDist G L) ≤
        if univ.image w = univ then 0 else 1 := by
    split_ifs with hfull
    · have heq : edgelessTrajLaw L x₀ w = uniformListColoringDist G L := by
        ext y; simp only [edgelessTrajLaw, hfull, mem_univ, not_true_eq_false, IsEmpty.forall_iff,
          implies_true, ↓reduceIte, uniformListColoringDist_apply,
          card_listColoring_of_maxDegree_le_zero hmax L, Nat.cast_prod, prod_div_distrib,
          prod_const_one]
      rw [heq, tvDistVec_self]
    · exact tvDistVec_le_one (isProbDist_edgelessTrajLaw hmax hL x₀ w) hprob_unif
  have hmiss : ((univ.filter fun w : Fin t → Fin n ↦ univ.image w ≠ univ).card : ℝ) ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ t := by
    have hsub : (univ.filter fun w : Fin t → Fin n ↦ univ.image w ≠ univ) ⊆
        univ.biUnion fun v : Fin n ↦ univ.filter fun w : Fin t → Fin n ↦ v ∉ univ.image w := by
      intro w hw
      have hex : ∃ v : Fin n, v ∉ univ.image w := by
        by_contra hall; push Not at hall; exact (mem_filter.mp hw).2 (eq_univ_iff_forall.mpr hall)
      obtain ⟨v, hv⟩ := hex
      exact mem_biUnion.mpr ⟨v, mem_univ v, mem_filter.mpr ⟨mem_univ w, hv⟩⟩
    have hcard_v (v : Fin n) :
        (univ.filter fun w : Fin t → Fin n ↦ v ∉ univ.image w).card = (n - 1) ^ t := by
      let S_v := univ.filter fun w : Fin t → Fin n ↦ v ∉ univ.image w
      have heq_f : S_v.card = Fintype.card (Fin t → (univ.erase v : Finset (Fin n))) := by
        rw [← Fintype.card_coe S_v]
        exact Fintype.card_congr
          { toFun := fun w k ↦ ⟨w.1 k, mem_erase.mpr
              ⟨fun hkv ↦ (mem_filter.mp w.2).2 (mem_image.mpr ⟨k, mem_univ k, hkv⟩), mem_univ _⟩⟩
            invFun := fun f ↦ ⟨fun k ↦ (f k).1, mem_filter.mpr ⟨mem_univ _, fun himg ↦ by
              rcases mem_image.mp himg with ⟨k, _, hfk⟩; exact (mem_erase.mp (f k).2).1 hfk⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [heq_f, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hnat : (univ.filter fun w : Fin t → Fin n ↦ univ.image w ≠ univ).card ≤ n * (n - 1) ^ t :=
      (card_le_card hsub).trans (card_biUnion_le.trans (by
        simp_rw [hcard_v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; exact le_rfl))
    exact_mod_cast hnat
  have hn_sub : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub (NeZero.pos n), Nat.cast_one, sub_div, div_self hn_pos.ne']
  calc tvDistVec (fun y ↦ (1 / (n : ℝ) ^ t) * ∑ w : Fin t → Fin n, edgelessTrajLaw L x₀ w y)
        (uniformListColoringDist G L)
      ≤ (1 / (n : ℝ) ^ t) * ∑ w : Fin t → Fin n, (if univ.image w = univ then (0 : ℝ) else 1) :=
        hconv.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun w _ ↦ hterm w) (by positivity))
    _ = (1 / (n : ℝ) ^ t) *
          ((univ.filter fun w : Fin t → Fin n ↦ univ.image w ≠ univ).card : ℝ) := by
        congr 1; simp_rw [← ite_not (p := univ.image _ = univ), ← sum_filter, sum_const,
          nsmul_eq_mul, mul_one]
    _ ≤ (1 / (n : ℝ) ^ t) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hmiss (by positivity)
    _ = (n : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ t := by rw [div_pow]; field_simp [hn_pos.ne']
    _ = (n : ℝ) * (1 - 1 / (n : ℝ)) ^ t := by rw [hn_sub]

/-- Unconditional proof of `GlauberListColoringMixingConjectureFor 0` (`C = 3`, `d = 2`). -/
theorem glauberListColoringMixingConjectureFor_zero :
    GlauberListColoringMixingConjectureFor 0 := by
  refine ⟨3, by norm_num, 2, fun n _ G _ hmax q hq L hL ↦ ?_⟩
  have hL1 : ∀ v, 1 ≤ (L v).card := fun v ↦ by have := hL v; omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have : Nonempty (ListColoring G L) := nonempty_listColoring_of_degree_lt fun v ↦ by
    have := (G.degree_le_maxDegree v).trans hmax; have := hL v; omega
  suffices hnat : (glauberMatrix G L).mixingTime (uniformListColoringDist G L) (1 / 4) ≤ 3 * n ^ 2
    by exact_mod_cast hnat
  refine mixingTime_le_of_le ?_; rw [maxTvDist_eq_sup']
  refine sup'_le _ _ fun x₀ _ ↦
    (tvDistVec_glauberMatrix_pow_le_of_maxDegree_eq_zero hmax hL1 x₀ (3 * n ^ 2)).trans ?_
  rcases eq_or_ne n 1 with rfl | hn1
  · norm_num
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
    have h1_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
    have h1_exp : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
      have hex := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
    have hpow_exp : (1 - 1 / (n : ℝ)) ^ (3 * n ^ 2) ≤ Real.exp (-(3 * (n : ℝ))) :=
      (pow_le_pow_left₀ h1_nonneg h1_exp (3 * n ^ 2)).trans_eq (by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hn_pos.ne'])
    have hexp_le : (n : ℝ) * Real.exp (-(3 * (n : ℝ))) ≤ 1 / 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 3 * (n : ℝ))]
    exact (mul_le_mul_of_nonneg_left hpow_exp hn_pos.le).trans hexp_le

end EdgelessCouponCollector

section FrozenTwoClique

private lemma availColors_top_fin_two_eq_singleton
    (x : ListColoring (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ ({0, 1} : Finset ℕ))) (i : Fin 2) :
    availColors (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ ({0, 1} : Finset ℕ)) x i = {x i} := by
  ext a; refine ⟨fun ha ↦ ?_, fun ha ↦ mem_singleton.mp ha ▸ x.self_mem_availColors i⟩
  obtain ⟨haL, hadj⟩ := mem_availColors_iff.mp ha
  let j : Fin 2 := 1 - i
  have hij : (⊤ : SimpleGraph (Fin 2)).Adj i j := by fin_cases i <;> decide
  have hx01 : x i = 0 ∨ x i = 1 := by simpa using x.mem_list i
  have hxj01 : x j = 0 ∨ x j = 1 := by simpa using x.mem_list j
  have ha01 : a = 0 ∨ a = 1 := by simpa using haL
  have := x.adj_ne hij; have := hadj j hij
  rw [mem_singleton]; omega

/-- Sharpness counterexample at `q = Δ + 1 = 2` on `K_2` (`⊤ : SimpleGraph (Fin 2)`):
`glauberMatrix ⊤ (fun _ ↦ {0, 1}) = 1`. -/
theorem glauberMatrix_top_fin_two_eq_one :
    glauberMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ ({0, 1} : Finset ℕ)) = 1 := by
  let K₂ : SimpleGraph (Fin 2) := ⊤
  let L₂ : Fin 2 → Finset ℕ := fun _ ↦ {0, 1}
  have hsite (i : Fin 2) : glauberSiteProj K₂ L₂ i = 1 := by
    ext x y
    rw [glauberSiteProj_apply, Matrix.one_apply, availColors_top_fin_two_eq_singleton x i,
      card_singleton, Nat.cast_one, div_one]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hnot : ¬ ∀ j, j ≠ i → y j = x j := fun hcond ↦ hxy <| ListColoring.ext <| funext fun k ↦
        by by_cases hki : k = i
           · subst hki
             have hy_av : y k ∈ availColors K₂ L₂ x k := by
               rw [← availColors_congr_of_adj (G := K₂) (L := L₂) (v := k)
                 (fun u hadj ↦ hcond u hadj.ne.symm)]
               exact y.self_mem_availColors k
             exact (mem_singleton.mp (availColors_top_fin_two_eq_singleton x k ▸ hy_av)).symm
           · exact (hcond k hki).symm
      simp only [hxy, hnot, ↓reduceIte]
  change glauberMatrix K₂ L₂ = 1
  rw [glauberMatrix_def, glauberSumProj_def, Fin.sum_univ_two, hsite 0, hsite 1, Fintype.card_fin]
  ext x y; simp [Matrix.one_apply]; split_ifs <;> norm_num

/-- On `K_2` with constant lists `{0, 1}` (`q = 2 = Δ + 1`), `maxTvDist` equals `1 / 2` for all `t`.
-/
theorem maxTvDist_glauberMatrix_top_fin_two (t : ℕ) :
    (glauberMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ ({0, 1} : Finset ℕ))).maxTvDist
      (uniformListColoringDist (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ ({0, 1} : Finset ℕ))) t =
      1 / 2 := by
  let L₂ : Fin 2 → Finset ℕ := fun _ ↦ {0, 1}
  let c₀ : ListColoring (⊤ : SimpleGraph (Fin 2)) L₂ :=
    ⟨fun i ↦ i.val, fun i ↦ by fin_cases i <;> simp [L₂],
      fun {u v} hadj ↦ by fin_cases u <;> fin_cases v <;> simp at hadj ⊢⟩
  let c₁ : ListColoring (⊤ : SimpleGraph (Fin 2)) L₂ :=
    ⟨fun i ↦ 1 - i.val, fun i ↦ by fin_cases i <;> simp [L₂],
      fun {u v} hadj ↦ by fin_cases u <;> fin_cases v <;> simp at hadj ⊢⟩
  have hc_ne : c₀ ≠ c₁ := fun h ↦ by
    have := congrArg (fun x ↦ x (0 : Fin 2)) h; simp [c₀, c₁] at this
  have huniv : (univ : Finset (ListColoring (⊤ : SimpleGraph (Fin 2)) L₂)) = {c₀, c₁} := by
    ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    have hx0 : x 0 = 0 ∨ x 0 = 1 := by simpa [L₂] using x.mem_list 0
    have hx1 : x 1 = 0 ∨ x 1 = 1 := by simpa [L₂] using x.mem_list 1
    have hne : x 0 ≠ x 1 := x.adj_ne (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
    · exact (hne (h0.trans h1.symm)).elim
    · left; ext i; fin_cases i <;> [exact h0; exact h1]
    · right; ext i; fin_cases i <;> [exact h0; exact h1]
    · exact (hne (h0.trans h1.symm)).elim
  have hcard : Fintype.card (ListColoring (⊤ : SimpleGraph (Fin 2)) L₂) = 2 := by
    rw [← card_univ, huniv, card_pair hc_ne]
  have : Nonempty (ListColoring (⊤ : SimpleGraph (Fin 2)) L₂) := ⟨c₀⟩
  change (glauberMatrix (⊤ : SimpleGraph (Fin 2)) L₂).maxTvDist
    (uniformListColoringDist (⊤ : SimpleGraph (Fin 2)) L₂) t = 1 / 2
  rw [glauberMatrix_top_fin_two_eq_one, maxTvDist_eq_sup']
  have hrow (x : ListColoring (⊤ : SimpleGraph (Fin 2)) L₂) :
      tvDistVec (((1 : Matrix _ _ ℝ) ^ t) x)
        (uniformListColoringDist (⊤ : SimpleGraph (Fin 2)) L₂) = 1 / 2 := by
    rw [one_pow, tvDistVec_apply, huniv, sum_pair hc_ne]
    simp only [uniformListColoringDist_apply, hcard, Nat.cast_ofNat, Matrix.one_apply]
    rcases mem_insert.mp (huniv ▸ mem_univ x) with rfl | hx1
    · simp [hc_ne]; norm_num
    · rw [mem_singleton.mp hx1]; simp [hc_ne.symm]; norm_num
  simp_rw [hrow]; exact sup'_const univ_nonempty _

end FrozenTwoClique

end OpenConjectureAndBenchmarks

end PaperLib.ProbabilityTheory
