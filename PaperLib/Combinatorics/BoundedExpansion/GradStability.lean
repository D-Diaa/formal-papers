module

public import PaperLib.Combinatorics.BoundedExpansion.CenteredColoring
public import PaperLib.Combinatorics.BoundedExpansion.Grad
public import PaperLib.Combinatorics.GraphMinor.GridForcing.GridDegeneracy

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Minor Bounds, Tree-Depth Bounds, and Lexicographic Stability of Grad

This module establishes the minor-theoretic, tree-depth-chromatic, and lexicographic-product
stability properties of greatest reduced average density (`SimpleGraph.grad`,
`SimpleGraph.gradWithComplexity`, `SimpleGraph.maxGrad`):

1. **Unbounded-rank grad, minors, Hadwiger, and Mader bounds**: vertex-count stabilization
   `G.grad (Nat.card V) = G.maxGrad`, minor-density equivalence, minor monotonicity, Hadwiger lower
   bound `((G.hadwigerNumber : ℝ) - 1) / 2 ≤ G.maxGrad`, Mader's standard Lean axioms upper bound
   `G.maxGrad ≤ 2 ^ t` on $K_t$-minor-free graphs, and standard Lean axioms bounded expansion of all
   proper
   minor-closed and bounded-treewidth classes.
2. **Low tree-depth ancestor bound and lexicographic product stability**: the combinatorial
   strict-ancestor injection bounding `G.grad r` in terms of
   `PaperLib.BoundedExpansion.treedepthChromatic G (2 * r + 3)`, bounded expansion from low
   tree-depth colorings, and exact lexicographic blow-up stability
   `G.gradWithComplexity r c = (G.lexProd (completeGraph (Fin c))).grad r`.

## Main declarations

- `SimpleGraph.Connected.radius_le_natCard`, `SimpleGraph.grad_eq_grad_natCard_of_le`,
  `SimpleGraph.grad_natCard_eq_maxGrad`, `SimpleGraph.grad_le_maxGrad`,
  `SimpleGraph.maxGrad_eq_sSup_minor_density`, `SimpleGraph.IsMinor.maxGrad_le`,
  `SimpleGraph.hadwigerNumber_sub_one_div_two_le_maxGrad`,
  `SimpleGraph.maxGrad_le_two_pow_of_not_isMinor_completeGraph`,
  `SimpleGraph.IsMinorClosed.hasBoundedExpansion_of_ne_univ`,
  `SimpleGraph.hasBoundedExpansion_of_treewidth_le`
- `SimpleGraph.grad_le_of_treedepthChromatic`,
  `SimpleGraph.HasLowTreedepthColoring.hasBoundedExpansion`,
  `SimpleGraph.gradWithComplexity_eq_grad_lexProd_completeGraph`
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

private lemma edgeSet_ncard_le_sq_aux {α : Type*} [Fintype α] (H : SimpleGraph α) :
    H.edgeSet.ncard ≤ Fintype.card α * Fintype.card α := by
  classical
  have hsub : H.edgeSet ⊆ (fun xy : α × α ↦ s(xy.1, xy.2)) '' Set.univ := by
    intro e _
    induction e using Sym2.ind with
    | _ x y => exact ⟨(x, y), Set.mem_univ _, rfl⟩
  calc H.edgeSet.ncard
      ≤ ((fun xy : α × α ↦ s(xy.1, xy.2)) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.univ : Set (α × α)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Fintype.card α * Fintype.card α := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod]

private lemma sSup_mem_of_finite_nonempty_aux {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sSup S ∈ S ∧ ∀ x ∈ S, x ≤ sSup S := by
  classical
  let T : Finset ℝ := hfin.toFinset
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨m, hmT, hmax⟩ := exists_max_image T id hTne
  have hmS : m ∈ S := hfin.mem_toFinset.mp hmT
  have hall : ∀ x ∈ S, x ≤ m := fun x hx ↦ hmax x (hfin.mem_toFinset.mpr hx)
  have heq : sSup S = m := le_antisymm (csSup_le hne hall) (le_csSup hfin.bddAbove hmS)
  exact ⟨heq ▸ hmS, fun x hx ↦ heq ▸ hall x hx⟩

private lemma radius_le_of_bijective_hom_aux {A B : Type*} {H : SimpleGraph A} {G : SimpleGraph B}
    (f : H →g G) (hbij : Function.Bijective f) : G.radius ≤ H.radius := by
  let e : A ≃ B := Equiv.ofBijective f hbij
  by_cases hne : Nonempty A
  · have : Nonempty A := hne
    have : Nonempty B := e.symm.nonempty
    obtain ⟨u, hu⟩ := H.exists_eccent_eq_radius
    calc G.radius ≤ G.eccent (f u) := radius_le_eccent
      _ ≤ H.eccent u := by
          rw [eccent_def, eccent_def]
          refine iSup_le fun b ↦ ?_
          obtain ⟨v, rfl⟩ := hbij.2 b
          by_cases hreach : H.Reachable u v
          · obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_edist
            exact ((G.edist_le (w.map f)).trans (by simp [hw])).trans (le_iSup (H.edist u) v)
          · have htop : H.edist u v = ⊤ := edist_eq_top_of_not_reachable hreach
            exact le_top.trans (htop ▸ le_iSup (H.edist u) v)
      _ = H.radius := hu
  · have hEA : IsEmpty A := not_nonempty_iff.mp hne
    rw [@radius_eq_top_of_isEmpty _ H hEA]
    exact le_top

section MaxGradAndMinors

variable {V W : Type*}

/-- Every connected finite graph `H` on `W` has radius at most `(Nat.card W : ℕ∞)`. -/
theorem Connected.radius_le_natCard [Finite W] {H : SimpleGraph W} (hH : H.Connected) :
    H.radius ≤ (Nat.card W : ℕ∞) := by
  have : Nonempty W := hH.nonempty
  let instFT1 : Fintype W := Fintype.ofFinite _
  obtain ⟨u⟩ := hH.nonempty
  calc H.radius ≤ H.eccent u := radius_le_eccent
    _ ≤ (Nat.card W : ℕ∞) := by
        rw [eccent_le_iff]
        intro v
        obtain ⟨w⟩ := hH.preconnected u v
        classical
        let p := w.toPath
        have hp_len : p.1.length < Fintype.card W := by
          have hnd := p.2.support_nodup
          have hcard_sup : p.1.support.toFinset.card ≤ Fintype.card W :=
            Finset.card_le_univ _
          rw [List.toFinset_card_of_nodup hnd, Walk.length_support] at hcard_sup
          omega
        calc H.edist u v ≤ (p.1.length : ℕ∞) := H.edist_le p.1
          _ ≤ (Nat.card W : ℕ∞) := by
              rw [Nat.card_eq_fintype_card]
              exact_mod_cast hp_len.le

/-- For `Nat.card V ≤ r`, `G.grad r = G.grad (Nat.card V)`. -/
theorem grad_eq_grad_natCard_of_le [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : Nat.card V ≤ r) : G.grad r = G.grad (Nat.card V) := by
  apply le_antisymm
  · refine (gradWithComplexity_le_iff (G.grad_nonneg _)).mpr fun p P hP ↦ ?_
    refine le_gradWithComplexity_of_isRCBallFamily ⟨hP.1, hP.2.1, fun i ↦ ?_, hP.2.2.2⟩
    have hcard_le : Nat.card (P i) ≤ Nat.card V := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    exact (hP.2.1 i).radius_le_natCard.trans (Nat.cast_le.mpr hcard_le)
  · exact G.grad_mono_rank hr

/-- For every `r : ℕ`, `G.grad r ≤ G.grad (Nat.card V)`. -/
theorem grad_le_grad_natCard [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.grad r ≤ G.grad (Nat.card V) := by
  rcases le_total r (Nat.card V) with hr | hr
  · exact G.grad_mono_rank hr
  · exact (G.grad_eq_grad_natCard_of_le hr).le

/-- Vertex-count stabilization of grad: `G.grad (Nat.card V) = G.maxGrad` on every finite graph. -/
theorem grad_natCard_eq_maxGrad [Finite V] (G : SimpleGraph V) :
    G.grad (Nat.card V) = G.maxGrad := by
  rw [maxGrad_def]
  apply le_antisymm
  · exact le_csSup ⟨G.grad (Nat.card V), by rintro _ ⟨r, -, rfl⟩; exact G.grad_le_grad_natCard r⟩
      ⟨Nat.card V, Set.mem_univ _, rfl⟩
  · exact csSup_le (Set.Nonempty.image _ Set.univ_nonempty)
      (by rintro _ ⟨r, -, rfl⟩; exact G.grad_le_grad_natCard r)

/-- Every rank-`r` grad is bounded above by `G.maxGrad`. -/
theorem grad_le_maxGrad [Finite V] (G : SimpleGraph V) (r : ℕ) : G.grad r ≤ G.maxGrad :=
  (G.grad_le_grad_natCard r).trans (G.grad_natCard_eq_maxGrad).le

private lemma finite_minor_ratio_set [Finite V] (G : SimpleGraph V) :
    (insert (0 : ℝ)
      {q : ℝ | ∃ (p : ℕ) (H : SimpleGraph (Fin p)), 1 ≤ p ∧ IsMinor H G ∧
        q = (H.edgeSet.ncard : ℝ) / (p : ℝ)}).Finite := by
  let B := Nat.card V
  let S_grid : Set ℝ := insert (0 : ℝ)
    ((fun pm : Fin B × Fin (B * B + 1) ↦ ((pm.2 : ℕ) : ℝ) / (((pm.1 : ℕ) + 1 : ℕ) : ℝ)) ''
      Set.univ)
  refine (Set.toFinite S_grid).subset ?_
  rintro q (rfl | ⟨p, H, hp1, hmin, rfl⟩)
  · exact Set.mem_insert 0 _
  · refine Set.mem_insert_of_mem 0 ?_
    let instFT2 : Fintype V := Fintype.ofFinite _
    have hpB : p ≤ B := by simpa [B, Nat.card_eq_fintype_card] using hmin.card_le
    have hm : H.edgeSet.ncard ≤ B * B := by
      have hsq := edgeSet_ncard_le_sq_aux H
      rw [Fintype.card_fin] at hsq
      exact hsq.trans (Nat.mul_le_mul hpB hpB)
    refine ⟨(⟨p - 1, by omega⟩, ⟨H.edgeSet.ncard, by omega⟩), Set.mem_univ _, ?_⟩
    have hp_eq : p - 1 + 1 = p := by omega
    simp [hp_eq]

/-- Minor-density characterization: `G.maxGrad` equals the supremum of `|E(H)| / |V(H)|` over all
nonempty finite minors `H` of `G` on `Fin p` (`1 ≤ p`). -/
theorem maxGrad_eq_sSup_minor_density [Finite V] (G : SimpleGraph V) :
    G.maxGrad =
      sSup (insert (0 : ℝ)
        {q : ℝ | ∃ (p : ℕ) (H : SimpleGraph (Fin p)), 1 ≤ p ∧ IsMinor H G ∧
          q = (H.edgeSet.ncard : ℝ) / (p : ℝ)}) := by
  rw [← G.grad_natCard_eq_maxGrad]
  have hfin_min := finite_minor_ratio_set G
  apply le_antisymm
  · refine (gradWithComplexity_le_iff ?_).mpr fun p P hP ↦ ?_
    · exact (sSup_mem_of_finite_nonempty_aux hfin_min ⟨0, Set.mem_insert 0 _⟩).2
        0 (Set.mem_insert 0 _)
    · exact le_csSup hfin_min.bddAbove
        (Set.mem_insert_of_mem 0 ⟨p, G.ballQuotient P, hP.1, hP.isMinor_ballQuotient_of_one, rfl⟩)
  · refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro q (rfl | ⟨p, H, hp1, hmin, rfl⟩)
    · exact G.grad_nonneg _
    · obtain ⟨P, hP_mod⟩ := (isMinor_iff H G).mp hmin
      rw [isMinorModel_iff] at hP_mod
      obtain ⟨_, hconn, hdisj, hadj⟩ := hP_mod
      have hP : G.IsRCBallFamily (Nat.card V) 1 P := by
        refine ⟨hp1, hconn, fun i ↦ ?_,
          (forall_ncard_mem_le_one_iff_pairwise_disjoint P).mpr hdisj⟩
        have hcard_le : Nat.card (P i) ≤ Nat.card V := by
          rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        exact (hconn i).radius_le_natCard.trans (Nat.cast_le.mpr hcard_le)
      have hH_le : H ≤ G.ballQuotient P := fun i j hij ↦ by
        obtain ⟨x, hx, y, hy, hxy⟩ := hadj hij
        exact ⟨hij.ne, x, hx, y, hy, .inr hxy⟩
      have hedge_le : H.edgeSet.ncard ≤ (G.ballQuotient P).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono hH_le) (Set.toFinite _)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hedge_le) (Nat.cast_nonneg p)).trans
        (le_gradWithComplexity_of_isRCBallFamily hP)

/-- Graph minor monotonicity of `SimpleGraph.maxGrad` on finite vertex types. -/
theorem IsMinor.maxGrad_le [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) : H.maxGrad ≤ G.maxGrad := by
  rw [H.maxGrad_eq_sSup_minor_density, G.maxGrad_eq_sSup_minor_density]
  have hfin_G := finite_minor_ratio_set G
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro q (rfl | ⟨p, M, hp1, hMH, rfl⟩)
  · exact le_csSup hfin_G.bddAbove (Set.mem_insert 0 _)
  · exact le_csSup hfin_G.bddAbove (Set.mem_insert_of_mem 0 ⟨p, M, hp1, hMH.trans h, rfl⟩)

/-- Hadwiger lower bound on `G.maxGrad`: `((G.hadwigerNumber : ℝ) - 1) / 2 ≤ G.maxGrad`. -/
theorem hadwigerNumber_sub_one_div_two_le_maxGrad [Finite V] (G : SimpleGraph V) :
    ((G.hadwigerNumber : ℝ) - 1) / 2 ≤ G.maxGrad := by
  let instFT3 : Fintype V := Fintype.ofFinite _
  have hne : {k : ℕ | IsMinor (completeGraph (Fin k)) G}.Nonempty := by
    refine ⟨0, ?_⟩
    change IsMinor (completeGraph (Fin 0)) G
    rw [isMinor_iff]
    exact ⟨fun i ↦ i.elim0, by rw [isMinorModel_iff]; exact ⟨fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  have hbdd : BddAbove {k : ℕ | IsMinor (completeGraph (Fin k)) G} := by
    refine ⟨Fintype.card V, fun k hk ↦ ?_⟩
    simpa using hk.card_le
  have hmem : G.hadwigerNumber ∈ {k : ℕ | IsMinor (completeGraph (Fin k)) G} := by
    rw [hadwigerNumber_def]
    exact Nat.sSup_mem hne hbdd
  set h := G.hadwigerNumber
  by_cases hh : 1 ≤ h
  · rw [G.maxGrad_eq_sSup_minor_density]
    have hfin_G := finite_minor_ratio_set G
    have hK_edges : 2 * (completeGraph (Fin h)).edgeSet.ncard = h * (h - 1) := by
      classical
      have hhand := (completeGraph (Fin h)).sum_degrees_eq_twice_card_edges
      have hdeg : ∀ v : Fin h, (completeGraph (Fin h)).degree v = h - 1 := fun v ↦ by
        simp
      have hsum : ∑ v : Fin h, (completeGraph (Fin h)).degree v = h * (h - 1) := by
        simp [hdeg]
      have hncard : (completeGraph (Fin h)).edgeFinset.card =
          (completeGraph (Fin h)).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]
      omega
    have hq_eq : ((completeGraph (Fin h)).edgeSet.ncard : ℝ) / (h : ℝ) = ((h : ℝ) - 1) / 2 := by
      have hh_pos : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2_real : 2 * ((completeGraph (Fin h)).edgeSet.ncard : ℝ) =
          (h : ℝ) * ((h : ℝ) - 1) := by
        have hcast : ((2 * (completeGraph (Fin h)).edgeSet.ncard : ℕ) : ℝ) =
            ((h * (h - 1) : ℕ) : ℝ) := by exact_mod_cast hK_edges
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hh] at hcast
        simpa using hcast
      rw [div_eq_div_iff hh_pos two_ne_zero]
      linarith
    rw [← hq_eq]
    exact le_csSup hfin_G.bddAbove
      (Set.mem_insert_of_mem 0 ⟨h, completeGraph (Fin h), hh, hmem, rfl⟩)
  · have hh0 : h = 0 := by omega
    have hnonneg : 0 ≤ G.maxGrad := (G.grad_nonneg 0).trans (G.grad_le_maxGrad 0)
    rw [hh0]
    linarith

/-- Mader's standard Lean axioms upper bound on `G.maxGrad`: if `1 ≤ t` and `G` excludes
`completeGraph (Fin t)` as a minor, then `G.maxGrad ≤ (2 ^ t : ℝ)`. -/
theorem maxGrad_le_two_pow_of_not_isMinor_completeGraph [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.maxGrad ≤ (2 ^ t : ℝ) := by
  rw [G.maxGrad_eq_sSup_minor_density]
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro q (rfl | ⟨p, H, hp1, hHG, rfl⟩)
  · positivity
  · classical
    have : Nonempty (Fin p) := ⟨⟨0, hp1⟩⟩
    have hH_free : ¬ IsMinor (completeGraph (Fin t)) H :=
      fun hKH ↦ hfree (hKH.trans hHG)
    have hlt := card_edgeFinset_lt_of_not_isMinor_completeGraph ht inferInstance hH_free
    rw [Fintype.card_fin] at hlt
    have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    rw [div_le_iff₀ hp_pos, hncard]
    have hle_nat : H.edgeFinset.card ≤ 2 ^ t * p := hlt.le
    exact_mod_cast hle_nat

/-- Standard Lean axioms bounded expansion of proper minor-closed graph classes: every minor-closed
  class
`𝒞 ≠ Set.univ` has bounded expansion. -/
theorem IsMinorClosed.hasBoundedExpansion_of_ne_univ
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hmc : IsMinorClosed 𝒞) (hne : 𝒞 ≠ Set.univ) :
    HasBoundedExpansion 𝒞 := by
  have hex : ∃ H₀ : Σ n : ℕ, SimpleGraph (Fin n), H₀ ∉ 𝒞 := by
    by_contra! hall
    exact hne (Set.eq_univ_of_forall hall)
  obtain ⟨⟨t, H₀⟩, hnotMem⟩ := hex
  by_cases ht : t = 0
  · subst ht
    intro r
    refine ⟨0, fun G hG ↦ ?_⟩
    exfalso
    apply hnotMem
    have hmin : IsMinor H₀ G.2 := by
      rw [isMinor_iff]
      exact ⟨fun i ↦ i.elim0, by rw [isMinorModel_iff]; exact ⟨fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
    exact hmc hG hmin
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    intro r
    refine ⟨(2 ^ t : ℝ), fun G hG ↦ ?_⟩
    have hfree : ¬ IsMinor (completeGraph (Fin t)) G.2 := by
      intro hKG
      have hHK : IsMinor H₀ (completeGraph (Fin t)) := IsMinor.of_le le_top
      exact hnotMem (hmc hG (hHK.trans hKG))
    exact (G.2.grad_le_maxGrad r).trans
      (maxGrad_le_two_pow_of_not_isMinor_completeGraph ht1 hfree)

/-- Standard Lean axioms bounded expansion of bounded-treewidth graph classes: if every `G ∈ 𝒞` has
`G.2.treewidth ≤ k`, then `𝒞` has bounded expansion. -/
theorem hasBoundedExpansion_of_treewidth_le {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} (k : ℕ)
    (htw : ∀ G ∈ 𝒞, G.2.treewidth ≤ k) : HasBoundedExpansion 𝒞 := by
  intro r
  refine ⟨(2 ^ (k + 2) : ℝ), fun G hG ↦ ?_⟩
  have hfree : ¬ IsMinor (completeGraph (Fin (k + 2))) G.2 := by
    intro hmin
    have hle := hmin.treewidth_le
    rw [treewidth_completeGraph_fin] at hle
    have hGk := htw G hG
    omega
  exact (G.2.grad_le_maxGrad r).trans
    (maxGrad_le_two_pow_of_not_isMinor_completeGraph (by omega) hfree)

end MaxGradAndMinors

section TreedepthBoundAndLexProd

open PaperLib.BoundedExpansion

variable {V : Type*}

private lemma walk_support_connected {G : SimpleGraph V} {a b : V} (W : G.Walk a b) :
    (G.induce {z : V | z ∈ W.support}).Connected := by
  have hreach : ∀ {u v : V} (p : G.Walk u v) (z : V) (hz : z ∈ p.support),
      (G.induce {w : V | w ∈ p.support}).Reachable ⟨u, p.start_mem_support⟩ ⟨z, hz⟩ := by
    intro u v p
    induction p with
    | nil =>
      intro z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact Reachable.refl _
    | @cons x y c hxy W' ih =>
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      let yS : {w : V | w ∈ (Walk.cons hxy W').support} :=
        ⟨y, List.mem_cons_of_mem x W'.start_mem_support⟩
      have hxy_ind : (G.induce {w : V | w ∈ (Walk.cons hxy W').support}).Adj
          ⟨x, List.mem_cons_self⟩ yS := hxy
      let step := Walk.cons hxy_ind Walk.nil
      rcases hz with rfl | hz'
      · exact Reachable.refl _
      · obtain ⟨q⟩ := ih z hz'
        let g : G.induce {w : V | w ∈ W'.support} →g
            G.induce {w : V | w ∈ (Walk.cons hxy W').support} :=
          ⟨fun w ↦ ⟨w.1, List.mem_cons_of_mem x w.2⟩, fun hab ↦ hab⟩
        exact ⟨step.append (q.map g)⟩
  exact (G.induce {z : V | z ∈ W.support}).connected_iff_exists_forall_reachable.mpr
    ⟨⟨a, W.start_mem_support⟩, fun z ↦ hreach W z.1 z.2⟩

private lemma exists_padded_treedepth_coloring {V : Type*} [Finite V]
    (G : SimpleGraph V) (r : ℕ) :
    ∃ c : V → Fin (max (treedepthChromatic G (2 * r + 3)) (2 * r + 2)),
      ∀ J : Finset (Fin (max (treedepthChromatic G (2 * r + 3)) (2 * r + 2))),
        J.card ≤ 2 * r + 2 → (G.induce (c ⁻¹' (J : Set _))).treedepth ≤ J.card := by
  classical
  let N := max (treedepthChromatic G (2 * r + 3)) (2 * r + 2)
  obtain ⟨c₀, hc₀⟩ := exists_coloring_treedepthChromatic G (2 * r + 3)
  let emb : Fin (treedepthChromatic G (2 * r + 3)) ↪ Fin N := Fin.castLEEmb (le_max_left _ _)
  refine ⟨emb ∘ c₀, fun J hJ ↦ ?_⟩
  let J₀ : Finset (Fin (treedepthChromatic G (2 * r + 3))) :=
    Finset.univ.filter fun j ↦ emb j ∈ J
  have hJ₀_card : J₀.card ≤ J.card := by
    have himg : J₀.image emb ⊆ J := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    rw [← Finset.card_image_of_injective J₀ emb.injective]
    exact Finset.card_le_card himg
  have hpre : (emb ∘ c₀) ⁻¹' (J : Set (Fin N)) = c₀ ⁻¹' (J₀ : Set _) := by
    ext v; simp [J₀, Function.comp_apply]
  rw [hpre]
  exact (hc₀ J₀ (by omega)).trans hJ₀_card

private lemma card_strict_ancestors_in_forest_le {V : Type*} [Finite V] {S : Set V}
    (Y : Digraph S) {H : ℕ} (hY_ht : Y.forestHeight ≤ H + 1) (x : V) :
    Nat.card {w : S // ∃ hk : x ∈ S, w.1 ≠ x ∧ Relation.ReflTransGen Y.Adj w ⟨x, hk⟩} ≤
      H := by
  classical
  let instFT4 : Fintype S := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  by_cases hk : x ∈ S
  · let xk : S := ⟨x, hk⟩
    let S_strict : Set S := {w | w ≠ xk ∧ Relation.ReflTransGen Y.Adj w xk}
    have heq_card : Fintype.card {w : S //
        ∃ hk' : x ∈ S, w.1 ≠ x ∧ Relation.ReflTransGen Y.Adj w ⟨x, hk'⟩} = S_strict.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      refine Fintype.card_congr
        { toFun := fun w ↦ ⟨w.1, fun heq ↦ w.2.choose_spec.1 (congrArg Subtype.val heq),
            w.2.choose_spec.2⟩
          invFun := fun w ↦ ⟨w.1, hk, fun heq ↦ w.2.1 (Subtype.ext heq), w.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq_card]
    have hins : insert xk S_strict ⊆ {w | Relation.ReflTransGen Y.Adj w xk} := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact Relation.ReflTransGen.refl
      · exact hw'.2
    have hnotMem : xk ∉ S_strict := fun h ↦ h.1 rfl
    have h1 : S_strict.ncard + 1 ≤ Y.rootedHeight xk := by
      rw [Digraph.rootedHeight_def, ← Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)]
      exact Set.ncard_le_ncard hins (Set.toFinite _)
    have h2 : Y.rootedHeight xk ≤ H + 1 := (Y.rootedHeight_le_forestHeight xk).trans hY_ht
    omega
  · have hEmpty : IsEmpty {w : S //
        ∃ hk' : x ∈ S, w.1 ≠ x ∧ Relation.ReflTransGen Y.Adj w ⟨x, hk'⟩} :=
      ⟨fun w ↦ hk w.2.choose⟩
    rw [@Fintype.card_eq_zero _ _ hEmpty]
    omega

/-- Combinatorial ancestor upper bound on `G.grad r` via `treedepthChromatic`:
for every finite graph `G` and `r : ℕ`, with
`N := max (treedepthChromatic G (2 * r + 3)) (2 * r + 2)`,
`G.grad r ≤ (2 * r + 1 : ℝ) * (Nat.choose N (2 * r + 2) : ℝ)`. -/
theorem grad_le_of_treedepthChromatic [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.grad r ≤
      ((2 * r + 1 : ℕ) : ℝ) *
        (Nat.choose (max (treedepthChromatic G (2 * r + 3)) (2 * r + 2)) (2 * r + 2) : ℝ) := by
  classical
  let instFT5 : Fintype V := Fintype.ofFinite _
  let N := max (treedepthChromatic G (2 * r + 3)) (2 * r + 2)
  have hN_ge : 2 * r + 2 ≤ N := le_max_right _ _
  refine (gradWithComplexity_le_iff (by positivity)).mpr fun p P hP ↦ ?_
  by_cases hE : IsEmpty V
  · obtain ⟨v, _⟩ := hP.2.1.nonempty ⟨0, hP.1⟩
    exact (hE.false v).elim
  · obtain ⟨c, hc_td⟩ := exists_padded_treedepth_coloring G r
    let Pow := (Finset.univ : Finset (Fin N)).powersetCard (2 * r + 2)
    have hforest_ex : ∀ J : Pow,
        ∃ Y : Digraph (c ⁻¹' (J.1 : Set (Fin N))),
          Y.IsRootedForest ∧ G.induce (c ⁻¹' (J.1 : Set (Fin N))) ≤ Y.forestClosure ∧
            Y.forestHeight ≤ 2 * r + 2 := by
      intro J
      have hJ_card : J.1.card = 2 * r + 2 := (Finset.mem_powersetCard.mp J.2).2
      exact treedepth_le_iff.mp ((hc_td J.1 hJ_card.le).trans hJ_card.le)
    choose Y hY_rf hY_clos hY_ht using hforest_ex
    have hcenter_ex : ∀ i : Fin p, ∃ x : P i, (G.induce (P i)).eccent x ≤ (r : ℕ∞) := fun i ↦ by
      have : Nonempty (P i) := (hP.2.1 i).nonempty
      obtain ⟨x, hx⟩ := (G.induce (P i)).exists_eccent_eq_radius
      exact ⟨x, hx.trans_le (hP.2.2.1 i)⟩
    choose xc hxc using hcenter_ex
    have hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j) :=
      (forall_ncard_mem_le_one_iff_pairwise_disjoint P).mp hP.2.2.2
    let Q := G.ballQuotient P
    let AncType := Σ (J : Pow) (k : Fin p),
      {w : c ⁻¹' (J.1 : Set (Fin N)) //
        ∃ hk : (xc k).1 ∈ c ⁻¹' (J.1 : Set (Fin N)),
          w.1 ≠ (xc k).1 ∧ Relation.ReflTransGen (Y J).Adj w ⟨(xc k).1, hk⟩}
    have hedge_wit : ∀ e : Q.edgeSet,
        ∃ a : AncType, ∃ j : Fin p, j ≠ a.2.1 ∧ a.2.2.1.1 ∈ P j ∧ e.1 = s(a.2.1, j) := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ i j =>
        rw [mem_edgeSet] at he
        obtain ⟨hij, u, huP, v, hvP, rfl | huv⟩ := he
        · exact (Set.disjoint_left.mp (hdisj hij) huP hvP).elim
        · have hdu : (G.induce (P i)).edist (xc i) ⟨u, huP⟩ ≤ (r : ℕ∞) :=
            (G.induce (P i)).edist_le_eccent.trans (hxc i)
          have hdv : (G.induce (P j)).edist (xc j) ⟨v, hvP⟩ ≤ (r : ℕ∞) :=
            (G.induce (P j)).edist_le_eccent.trans (hxc j)
          obtain ⟨wu, hwu_len⟩ :=
            ((hP.2.1 i).preconnected (xc i) ⟨u, huP⟩).exists_walk_length_eq_edist
          obtain ⟨wv, hwv_len⟩ :=
            ((hP.2.1 j).preconnected (xc j) ⟨v, hvP⟩).exists_walk_length_eq_edist
          have hwu_le : wu.length ≤ r := by exact_mod_cast hwu_len.trans_le hdu
          have hwv_le : wv.length ≤ r := by exact_mod_cast hwv_len.trans_le hdv
          let wuG : G.Walk (xc i).1 u := wu.map ⟨Subtype.val, fun h ↦ h⟩
          let wvG : G.Walk v (xc j).1 := (wv.map ⟨Subtype.val, fun h ↦ h⟩).reverse
          let Wwalk : G.Walk (xc i).1 (xc j).1 := wuG.append (Walk.cons huv wvG)
          have hW_len : Wwalk.length ≤ 2 * r + 1 := by
            dsimp [Wwalk, wuG, wvG]
            rw [Walk.length_append, Walk.length_cons, Walk.length_reverse,
              Walk.length_map, Walk.length_map]
            omega
          let Sw : Finset V := Wwalk.support.toFinset
          have hSw_card : Sw.card ≤ 2 * r + 2 := by
            calc Sw.card ≤ Wwalk.support.length := List.toFinset_card_le _
              _ = Wwalk.length + 1 := Walk.length_support _
              _ ≤ 2 * r + 2 := by omega
          have hSw_sub : ∀ z ∈ Wwalk.support, z ∈ P i ∪ P j := by
            intro z hz
            rw [Walk.support_append] at hz
            rcases List.mem_append.mp hz with hz1 | hz2
            · dsimp [wuG] at hz1
              rw [Walk.support_map] at hz1
              rcases List.mem_map.mp hz1 with ⟨a, _, rfl⟩
              exact .inl a.2
            · have hz2' : z ∈ (Walk.cons huv wvG).support := List.mem_of_mem_tail hz2
              simp only [Walk.support_cons, List.mem_cons] at hz2'
              rcases hz2' with rfl | hz3
              · exact .inl huP
              · dsimp [wvG] at hz3
                rw [Walk.support_reverse, List.mem_reverse, Walk.support_map] at hz3
                rcases List.mem_map.mp hz3 with ⟨b, _, rfl⟩
                exact .inr b.2
          let C_Sw : Finset (Fin N) := Sw.image c
          have hCSw_card : C_Sw.card ≤ 2 * r + 2 := Finset.card_image_le.trans hSw_card
          obtain ⟨J_fin, hC_sub_J, hJ_card⟩ :=
            Finset.exists_superset_card_eq hCSw_card (by simpa using hN_ge)
          let J : Pow := ⟨J_fin, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ_card⟩⟩
          have hSw_in_J : ∀ z ∈ Wwalk.support, z ∈ c ⁻¹' (J.1 : Set (Fin N)) := fun z hz ↦
            Finset.mem_coe.mpr (hC_sub_J (Finset.mem_image_of_mem c (List.mem_toFinset.mpr hz)))
          let T_sub : Set (c ⁻¹' (J.1 : Set (Fin N))) := {z | z.1 ∈ Wwalk.support}
          have hT_conn : ((G.induce (c ⁻¹' (J.1 : Set (Fin N)))).induce T_sub).Connected := by
            let φ : G.induce {z : V | z ∈ Wwalk.support} →g
                (G.induce (c ⁻¹' (J.1 : Set (Fin N)))).induce T_sub :=
              ⟨fun z ↦ ⟨⟨z.1, hSw_in_J z.1 z.2⟩, z.2⟩, fun hab ↦ hab⟩
            have hsurj : Function.Surjective φ := fun ⟨⟨z, _⟩, hz⟩ ↦ ⟨⟨z, hz⟩, rfl⟩
            exact (walk_support_connected Wwalk).map φ hsurj
          obtain ⟨wJ, hwJ_T, hwJ_anc⟩ :=
            (hY_rf J).exists_min_ancestor_of_connected (hY_clos J) hT_conn
          have hxi_J : (xc i).1 ∈ c ⁻¹' (J.1 : Set (Fin N)) :=
            hSw_in_J (xc i).1 Wwalk.start_mem_support
          have hxj_J : (xc j).1 ∈ c ⁻¹' (J.1 : Set (Fin N)) :=
            hSw_in_J (xc j).1 Wwalk.end_mem_support
          rcases hSw_sub wJ.1 hwJ_T with hwPi | hwPj
          · have hw_ne_xj : wJ.1 ≠ (xc j).1 := fun heq ↦
              Set.disjoint_left.mp (hdisj hij) hwPi (heq ▸ (xc j).2)
            exact ⟨⟨J, j, ⟨wJ, hxj_J, hw_ne_xj, hwJ_anc ⟨(xc j).1, hxj_J⟩ Wwalk.end_mem_support⟩⟩,
              i, hij, hwPi, Sym2.eq_swap⟩
          · have hw_ne_xi : wJ.1 ≠ (xc i).1 := fun heq ↦
              Set.disjoint_left.mp (hdisj hij.symm) hwPj (heq ▸ (xc i).2)
            exact ⟨⟨J, i, ⟨wJ, hxi_J, hw_ne_xi, hwJ_anc ⟨(xc i).1, hxi_J⟩ Wwalk.start_mem_support⟩⟩,
              j, hij.symm, hwPj, rfl⟩
    choose φ_anc j_wit hj_ne hj_mem he_eq using hedge_wit
    have hφ_inj : Function.Injective φ_anc := by
      intro e₁ e₂ hφ
      have hk_eq : (φ_anc e₁).2.1 = (φ_anc e₂).2.1 := congrArg (fun a : AncType ↦ a.2.1) hφ
      have hw_eq : (φ_anc e₁).2.2.1.1 = (φ_anc e₂).2.2.1.1 :=
        congrArg (fun a : AncType ↦ a.2.2.1.1) hφ
      have hj_eq : j_wit e₁ = j_wit e₂ := by
        by_contra hne_j
        exact Set.disjoint_left.mp (hdisj hne_j) (hj_mem e₁) (hw_eq ▸ hj_mem e₂)
      apply Subtype.ext
      rw [he_eq e₁, he_eq e₂, hk_eq, hj_eq]
    let instFT6 : Fintype Q.edgeSet := Fintype.ofFinite _
    let instFT7 : Fintype AncType := Fintype.ofFinite _
    have hfiber_le : ∀ (J : Pow) (k : Fin p),
        Fintype.card {w : c ⁻¹' (J.1 : Set (Fin N)) //
          ∃ hk : (xc k).1 ∈ c ⁻¹' (J.1 : Set (Fin N)),
            w.1 ≠ (xc k).1 ∧ Relation.ReflTransGen (Y J).Adj w ⟨(xc k).1, hk⟩} ≤ 2 * r + 1 :=
      fun J k ↦ by
        rw [← Nat.card_eq_fintype_card]; exact card_strict_ancestors_in_forest_le (Y J) (hY_ht J) _
    have hcard_anc : Fintype.card AncType ≤ Nat.choose N (2 * r + 2) * p * (2 * r + 1) := by
      calc Fintype.card AncType
          = ∑ J : Pow, ∑ k : Fin p, Fintype.card {w : c ⁻¹' (J.1 : Set (Fin N)) //
              ∃ hk : (xc k).1 ∈ c ⁻¹' (J.1 : Set (Fin N)),
                w.1 ≠ (xc k).1 ∧ Relation.ReflTransGen (Y J).Adj w ⟨(xc k).1, hk⟩} := by
            simp [AncType, Fintype.card_sigma]
        _ ≤ ∑ _J : Pow, ∑ _k : Fin p, (2 * r + 1) :=
            Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun k _ ↦ hfiber_le J k
        _ = Nat.choose N (2 * r + 2) * p * (2 * r + 1) := by simp [Pow, Nat.mul_assoc]
    have hQ_le : Q.edgeSet.ncard ≤ (2 * r + 1) * Nat.choose N (2 * r + 2) * p := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      calc Fintype.card Q.edgeSet
          ≤ Fintype.card AncType := Fintype.card_le_of_injective φ_anc hφ_inj
        _ ≤ Nat.choose N (2 * r + 2) * p * (2 * r + 1) := hcard_anc
        _ = (2 * r + 1) * Nat.choose N (2 * r + 2) * p := by ring
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hP.1
    rw [div_le_iff₀ hp_pos]
    exact_mod_cast hQ_le

/-- Every graph class with low tree-depth colorings has bounded expansion. -/
theorem HasLowTreedepthColoring.hasBoundedExpansion
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} (h : HasLowTreedepthColoring 𝒞) :
    HasBoundedExpansion 𝒞 := by
  have hchi := hasLowTreedepthColoring_iff_hasBoundedTreedepthChromatic.mp h
  intro r
  obtain ⟨M, hM⟩ := hchi (2 * r + 3)
  refine ⟨((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (max M (2 * r + 2)) (2 * r + 2) : ℝ),
    fun G hG ↦ ?_⟩
  refine (G.2.grad_le_of_treedepthChromatic r).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Nat.cast_le.mpr (Nat.choose_mono (2 * r + 2) (max_le_max_right (2 * r + 2) (hM G hG)))

/-- Lexicographic blow-up stability of grad: for every finite simple graph `G` and `r, c : ℕ`,
`G.gradWithComplexity r c = (G.lexProd (completeGraph (Fin c))).grad r`. -/
theorem gradWithComplexity_eq_grad_lexProd_completeGraph [Finite V] (G : SimpleGraph V)
    (r c : ℕ) :
    G.gradWithComplexity r c = (G.lexProd (completeGraph (Fin c))).grad r := by
  classical
  by_cases hc0 : c = 0
  · subst hc0
    have hE : IsEmpty (V × Fin 0) := ⟨fun x ↦ x.2.elim0⟩
    rw [G.gradWithComplexity_zero_right, @grad_of_isEmpty _ hE]
  · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
    let L := G.lexProd (completeGraph (Fin c))
    apply le_antisymm
    · refine (gradWithComplexity_le_iff (L.grad_nonneg r)).mpr fun p P hP ↦ ?_
      have hemb_ex : ∀ v : V, ∃ emb : {i : Fin p | v ∈ P i} ↪ Fin c, True := fun v ↦ by
        let Sv := {i : Fin p | v ∈ P i}
        let instFT8 : Fintype Sv := Fintype.ofFinite _
        have hle_c : Fintype.card Sv ≤ c := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          exact hP.2.2.2 v
        exact ⟨(Fintype.equivFin Sv).toEmbedding.trans (Fin.castLEEmb hle_c), trivial⟩
      choose emb _ using hemb_ex
      let P' : Fin p → Set (V × Fin c) := fun i ↦
        {va | ∃ hx : va.1 ∈ P i, va.2 = emb va.1 ⟨i, hx⟩}
      have hiso_ball : ∀ i : Fin p, Nonempty (G.induce (P i) ≃g L.induce (P' i)) := fun i ↦ by
        refine ⟨{
          toEquiv :=
            { toFun := fun x ↦ ⟨(x.1, emb x.1 ⟨i, x.2⟩), ⟨x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨y.1.1, y.2.choose⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun y ↦ by
                rcases y with ⟨⟨v, a⟩, ⟨hv, ha⟩⟩
                exact Subtype.ext (Prod.ext rfl ha.symm) }
          map_rel_iff' := by
            intro x y
            simp only [induce_adj, L, lexProd_adj, top_adj]
            refine ⟨fun hor ↦ ?_, fun hadj ↦ .inl hadj⟩
            rcases hor with hadj | ⟨heq, hne⟩
            · exact hadj
            · exfalso
              have hx_eq : x = y := Subtype.ext heq
              subst hx_eq
              exact hne rfl }⟩
      have hP' : L.IsRCBallFamily r 1 P' := by
        refine ⟨hP.1, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
        · obtain ⟨φ⟩ := hiso_ball i
          exact (hP.2.1 i).map φ.toHom φ.surjective
        · obtain ⟨φ⟩ := hiso_ball i
          exact (radius_le_of_bijective_hom_aux φ.toHom φ.bijective).trans (hP.2.2.1 i)
        · rw [forall_ncard_mem_le_one_iff_pairwise_disjoint]
          intro i j hij
          refine Set.disjoint_left.mpr ?_
          rintro ⟨v, a⟩ ⟨hvi, hai⟩ ⟨hvj, haj⟩
          have heq_emb : emb v ⟨i, hvi⟩ = emb v ⟨j, hvj⟩ := hai.symm.trans haj
          exact hij (congrArg Subtype.val ((emb v).injective heq_emb))
      have hquot_le : G.ballQuotient P ≤ L.ballQuotient P' := by
        intro i j ⟨hij, x, hxi, y, hyj, hor⟩
        refine ⟨hij, (x, emb x ⟨i, hxi⟩), ⟨hxi, rfl⟩, (y, emb y ⟨j, hyj⟩), ⟨hyj, rfl⟩, ?_⟩
        right
        simp only [L, lexProd_adj, top_adj]
        rcases hor with rfl | hxy
        · right
          refine ⟨rfl, fun heq ↦ hij ?_⟩
          exact congrArg Subtype.val ((emb x).injective heq)
        · exact .inl hxy
      have hedge_le : (G.ballQuotient P).edgeSet.ncard ≤ (L.ballQuotient P').edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono hquot_le) (Set.toFinite _)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hedge_le) (Nat.cast_nonneg p)).trans
        (le_gradWithComplexity_of_isRCBallFamily hP')
    · refine (gradWithComplexity_le_iff (G.gradWithComplexity_nonneg r c)).mpr fun q P' hP' ↦ ?_
      let P : Fin q → Set V := fun i ↦ Prod.fst '' P' i
      have hwalk_proj : ∀ (i : Fin q) {a b : P' i} (w : (L.induce (P' i)).Walk a b),
          ∃ wG : (G.induce (P i)).Walk ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩ ⟨b.1.1, ⟨b.1, b.2, rfl⟩⟩,
            wG.length ≤ w.length := by
        intro i a b w
        induction w with
        | nil => exact ⟨Walk.nil, le_rfl⟩
        | @cons x y z hxy _ ih =>
          obtain ⟨wG, hwG⟩ := ih
          simp only [induce_adj, L, lexProd_adj, top_adj] at hxy
          rcases hxy with hxyG | ⟨heq_fst, _⟩
          · have hxy_ind : (G.induce (P i)).Adj
                ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ := hxyG
            refine ⟨Walk.cons hxy_ind wG, by simp [hwG]⟩
          · have hsub_eq : (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : P i) = ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ :=
              Subtype.ext heq_fst
            refine ⟨wG.copy hsub_eq.symm rfl, ?_⟩
            simp only [Walk.length_copy, Walk.length_cons]
            omega
      have hed_proj : ∀ (i : Fin q) (a b : P' i),
          (G.induce (P i)).edist ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩ ⟨b.1.1, ⟨b.1, b.2, rfl⟩⟩ ≤
            (L.induce (P' i)).edist a b := by
        intro i a b
        obtain ⟨w, hw⟩ := ((hP'.2.1 i).preconnected a b).exists_walk_length_eq_edist
        obtain ⟨wG, hwG⟩ := hwalk_proj i w
        calc (G.induce (P i)).edist _ _ ≤ (wG.length : ℕ∞) := (G.induce (P i)).edist_le wG
          _ ≤ (w.length : ℕ∞) := Nat.cast_le.mpr hwG
          _ = (L.induce (P' i)).edist a b := hw
      have hP : G.IsRCBallFamily r c P := by
        refine ⟨hP'.1, fun i ↦ ?_, fun i ↦ ?_, fun v ↦ ?_⟩
        · have : Nonempty (P' i) := (hP'.2.1 i).nonempty
          obtain ⟨a₀⟩ := (hP'.2.1 i).nonempty
          refine (G.induce (P i)).connected_iff_exists_forall_reachable.mpr
            ⟨⟨a₀.1.1, ⟨a₀.1, a₀.2, rfl⟩⟩, ?_⟩
          rintro ⟨v, b, hb, rfl⟩
          obtain ⟨w⟩ := (hP'.2.1 i).preconnected a₀ ⟨b, hb⟩
          obtain ⟨wG, _⟩ := hwalk_proj i w
          exact ⟨wG⟩
        · have : Nonempty (P' i) := (hP'.2.1 i).nonempty
          obtain ⟨u₀, hu₀⟩ := (L.induce (P' i)).exists_eccent_eq_radius
          calc (G.induce (P i)).radius
              ≤ (G.induce (P i)).eccent ⟨u₀.1.1, ⟨u₀.1, u₀.2, rfl⟩⟩ := radius_le_eccent
            _ ≤ (L.induce (P' i)).eccent u₀ := by
                rw [eccent_le_iff]
                rintro ⟨v, b, hb, rfl⟩
                exact (hed_proj i u₀ ⟨b, hb⟩).trans (L.induce (P' i)).edist_le_eccent
            _ = (L.induce (P' i)).radius := hu₀
            _ ≤ (r : ℕ∞) := hP'.2.2.1 i
        · have hdisj' : Pairwise fun i j ↦ Disjoint (P' i) (P' j) :=
            (forall_ncard_mem_le_one_iff_pairwise_disjoint P').mp hP'.2.2.2
          have hex_sec : ∀ i : {i : Fin q | v ∈ P i}, ∃ a : Fin c, (v, a) ∈ P' i.1 := by
            rintro ⟨i, x, hx, rfl⟩
            exact ⟨x.2, hx⟩
          choose sec hsec using hex_sec
          have hsec_inj : Function.Injective sec := by
            intro i₁ i₂ heq
            by_contra hne_i
            have hne_val : i₁.1 ≠ i₂.1 := fun h ↦ hne_i (Subtype.ext h)
            exact Set.disjoint_left.mp (hdisj' hne_val) (hsec i₁) (heq ▸ hsec i₂)
          have : Fintype {i : Fin q | v ∈ P i} := Fintype.ofFinite _
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          exact (Fintype.card_le_of_injective sec hsec_inj).trans (by simp)
      have hquot_le : L.ballQuotient P' ≤ G.ballQuotient P := by
        intro i j ⟨hij, x, hxi, y, hyj, hor⟩
        refine ⟨hij, x.1, ⟨x, hxi, rfl⟩, y.1, ⟨y, hyj, rfl⟩, ?_⟩
        rcases hor with rfl | hxy
        · exact .inl rfl
        · simp only [L, lexProd_adj] at hxy
          exact hxy.elim .inr (fun h ↦ .inl h.1)
      have hedge_le : (L.ballQuotient P').edgeSet.ncard ≤ (G.ballQuotient P).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono hquot_le) (Set.toFinite _)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hedge_le) (Nat.cast_nonneg q)).trans
        (le_gradWithComplexity_of_isRCBallFamily hP)

end TreedepthBoundAndLexProd

end SimpleGraph
