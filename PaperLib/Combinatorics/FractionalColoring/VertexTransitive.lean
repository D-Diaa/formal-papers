module

public import PaperLib.Combinatorics.FractionalColoring.Duality
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fractional Chromatic Number and Greedy Coloring Bounds on Vertex-Transitive Graphs

This module establishes the foundational relationship between fractional chromatic number,
independence number, and integral chromatic number on finite vertex-transitive simple graphs
(Scheinerman and Ullman, *Fractional Graph Theory*, Proposition 3.1.1 and Corollary 1.3.2):

1. **Universal fractional clique lower bound**: the constant vertex weight `1 / α(G)`
   (`SimpleGraph.constantFractionalClique`) is a fractional clique of any finite simple graph `G`,
   giving `|V| / α(G) ≤ χ_f(G)` (`SimpleGraph.card_div_indepNum_le_fractionalChromaticNumber`),
   while proper coloring gives `χ_f(G) ≤ χ(G)`
   (`SimpleGraph.fractionalChromaticNumber_le_chromaticNumber_toNat`).
2. **Scheinerman--Ullman vertex-transitive identity**: when `G.IsVertexTransitive`, averaging
   automorphism translates of a maximum independent set yields
   `χ_f(G) = |V| / α(G)` (`SimpleGraph.IsVertexTransitive.fractionalChromaticNumber_eq`).
3. **Greedy vertex-transitive chromatic bound**: iteratively extracting automorphism translates of
   a maximum independent set yields `χ(G) ≤ χ_f(G) log |V| + 2`
   (`SimpleGraph.IsVertexTransitive.chromaticNumber_toNat_le`).
4. **Hypothesis-sharpness counterexample**: the single-edge graph on `Fin 3` is not
   vertex-transitive and satisfies `|V| / α(G) = 3 / 2 < 2 = χ_f(G)`
   (`SimpleGraph.exists_not_isVertexTransitive_fractionalChromaticNumber_gt`).

## Main declarations

- `SimpleGraph.constantFractionalClique`, `SimpleGraph.indepNum_pos`,
  `SimpleGraph.isFractionalClique_constantFractionalClique`,
  `SimpleGraph.card_div_indepNum_le_fractionalChromaticNumber`,
  `SimpleGraph.fractionalChromaticNumber_le_chromaticNumber_toNat`.
- `SimpleGraph.IsVertexTransitive.fractionalChromaticNumber_eq`,
  `SimpleGraph.IsVertexTransitive.chromaticNumber_toNat_le`.
- `SimpleGraph.exists_not_isVertexTransitive_fractionalChromaticNumber_gt`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

section GeneralGraph

variable {V : Type*}

/-- The constant vertex weight assigning `1 / α(G)` to every vertex of a simple graph `G`. -/
noncomputable def constantFractionalClique (G : SimpleGraph V) : V → ℝ :=
  fun _ ↦ 1 / (G.indepNum : ℝ)

theorem constantFractionalClique_def (G : SimpleGraph V) :
    G.constantFractionalClique = fun _ ↦ 1 / (G.indepNum : ℝ) := rfl

@[simp, grind =]
theorem constantFractionalClique_apply (G : SimpleGraph V) (v : V) :
    G.constantFractionalClique v = 1 / (G.indepNum : ℝ) := rfl

/-- When `V` is finite and nonempty, the independence number of `G` is positive. -/
theorem indepNum_pos [Finite V] [Nonempty V] (G : SimpleGraph V) : 0 < G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hind : G.IsIndepSet ({v} : Finset V) := by simp
  have hle : 1 ≤ G.indepNum := by simpa using hind.card_le_indepNum
  omega

/-- The constant weight `1 / α(G)` is a fractional clique of any finite simple graph `G`. -/
theorem isFractionalClique_constantFractionalClique [Fintype V] (G : SimpleGraph V) :
    G.IsFractionalClique G.constantFractionalClique := by
  refine ⟨fun _ ↦ by dsimp [constantFractionalClique]; positivity, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hle : S.card ≤ G.indepNum := (G.mem_indepSets_iff.mp hS).card_le_indepNum
    have hpos : (0 : ℝ) < G.indepNum := by
      exact_mod_cast (Finset.card_pos.mpr hSne).trans_le hle
    calc
      ∑ _v ∈ S, G.constantFractionalClique _v = (S.card : ℝ) / (G.indepNum : ℝ) := by
        simp [div_eq_mul_inv]
      _ ≤ (G.indepNum : ℝ) / (G.indepNum : ℝ) := by gcongr
      _ = 1 := div_self hpos.ne'

/-- Universal lower bound `|V| / α(G) ≤ χ_f(G)` for any finite simple graph `G`. -/
theorem card_div_indepNum_le_fractionalChromaticNumber [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ G.fractionalChromaticNumber := by
  rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber]
  have h := G.le_fractionalCliqueNumber_of_isFractionalClique
    G.isFractionalClique_constantFractionalClique
  simpa [constantFractionalClique, div_eq_mul_inv] using h

/-- The fractional chromatic number of a finite simple graph is at most its chromatic number. -/
theorem fractionalChromaticNumber_le_chromaticNumber_toNat [Fintype V] (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  simpa using C.fractionalChromaticNumber_le

end GeneralGraph

section VertexTransitive

variable {V : Type*}

private noncomputable instance instFintypeAutOfFintype [Fintype V] (G : SimpleGraph V) :
    Fintype (G ≃g G) := by
  classical
  exact Fintype.ofInjective (fun φ : G ≃g G ↦ (φ : V → V))
    (fun _ _ h ↦ RelIso.ext (congrFun h))

private lemma isIndepSet_map_aut {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (φ : G ≃g G) :
    G.IsIndepSet ((S.map φ.toEquiv.toEmbedding : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  exact hS hx' hy' (fun h ↦ hxy (congrArg φ h)) (φ.map_rel_iff.mp hadj)

private lemma aut_cover_card_mul_card_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {S₀ : Finset V} (hS₀ : G.IsNIndepSet G.indepNum S₀) (v : V) :
    (Finset.univ.filter (fun φ : G ≃g G ↦ v ∈ S₀.map φ.toEquiv.toEmbedding)).card *
      Fintype.card V = Fintype.card (G ≃g G) * G.indepNum := by
  let A : V → Finset (G ≃g G) := fun u ↦
    Finset.univ.filter (fun φ : G ≃g G ↦ u ∈ S₀.map φ.toEquiv.toEmbedding)
  have hA_eq : ∀ u : V, (A u).card = (A v).card := fun u ↦ by
    obtain ⟨ψ, hψ⟩ := hvt v u
    refine Finset.card_bij (fun φ _ ↦ RelIso.trans φ (RelIso.symm ψ)) (fun φ hφ ↦ ?_)
      (fun φ₁ _ φ₂ _ h ↦ ?_) (fun φ hφ ↦ ⟨RelIso.trans φ ψ, ?_, by ext x; simp⟩)
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding] at hφ ⊢
      rcases hφ with ⟨w, hw, hwv⟩
      refine ⟨w, hw, ?_⟩
      change ψ.symm (φ w) = v
      rw [show φ w = u from hwv, ← hψ]
      exact ψ.symm_apply_apply v
    · ext x; exact ψ.symm.injective (congrFun (congrArg DFunLike.coe h) x)
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding] at hφ ⊢
      rcases hφ with ⟨w, hw, hwv⟩
      refine ⟨w, hw, ?_⟩
      change ψ (φ w) = u
      rw [show φ w = v from hwv, hψ]
  calc
    (A v).card * Fintype.card V = ∑ u : V, (A u).card := by
      rw [Finset.sum_congr rfl fun u _ ↦ hA_eq u]; simp [mul_comm]
    _ = ∑ u : V, ∑ φ : G ≃g G, (if u ∈ S₀.map φ.toEquiv.toEmbedding then 1 else 0) :=
      Finset.sum_congr rfl fun u _ ↦ by simp [A]
    _ = ∑ φ : G ≃g G, ∑ u : V, (if u ∈ S₀.map φ.toEquiv.toEmbedding then 1 else 0) :=
      Finset.sum_comm
    _ = ∑ φ : G ≃g G, (S₀.map φ.toEquiv.toEmbedding).card :=
      Finset.sum_congr rfl fun φ _ ↦ by rw [← Finset.card_filter, Finset.filter_univ_mem]
    _ = Fintype.card (G ≃g G) * G.indepNum := by simp [hS₀.card_eq]

/-- **Scheinerman--Ullman Proposition 3.1.1**: for any finite vertex-transitive simple graph `G`,
its fractional chromatic number equals `|V| / α(G)`. -/
theorem IsVertexTransitive.fractionalChromaticNumber_eq [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) :
    G.fractionalChromaticNumber = (Fintype.card V : ℝ) / (G.indepNum : ℝ) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hEmpty =>
    rw [G.fractionalChromaticNumber_of_isEmpty, Fintype.card_eq_zero, Nat.cast_zero, zero_div]
  | inr hNonempty =>
    refine le_antisymm ?_ G.card_div_indepNum_le_fractionalChromaticNumber
    obtain ⟨S₀, hS₀⟩ := G.exists_isNIndepSet_indepNum
    let v₀ : V := Classical.choice hNonempty
    let img : (G ≃g G) → Finset V := fun φ ↦ S₀.map φ.toEquiv.toEmbedding
    let A : V → Finset (G ≃g G) := fun v ↦ Finset.univ.filter (fun φ : G ≃g G ↦ v ∈ img φ)
    have hrel : ∀ v : V, (A v).card * Fintype.card V = Fintype.card (G ≃g G) * G.indepNum :=
      aut_cover_card_mul_card_eq hvt hS₀
    have hAut_pos : 0 < Fintype.card (G ≃g G) := Fintype.card_pos_iff.mpr ⟨RelIso.refl _⟩
    have hInd_pos : 0 < G.indepNum := G.indepNum_pos
    have hAv₀_pos : 0 < (A v₀).card :=
      Nat.pos_of_mul_pos_right ((hrel v₀).symm ▸ Nat.mul_pos hAut_pos hInd_pos)
    let k : ℝ := ((A v₀).card : ℝ)
    have hk_pos : 0 < k := Nat.cast_pos.mpr hAv₀_pos
    let γ : Finset V → ℝ := fun S ↦
      ((Finset.univ.filter (fun φ : G ≃g G ↦ img φ = S)).card : ℝ) / k
    have himg_indep : ∀ φ : G ≃g G, img φ ∈ G.indepSets := fun φ ↦
      G.mem_indepSets_iff.mpr (isIndepSet_map_aut hS₀.isIndepSet φ)
    have hγ_vw : ∀ v : V, G.vertexWeight γ v = 1 := fun v ↦ by
      have hAv_eq : ((A v).card : ℝ) = k := by
        have h1 : ((A v).card : ℝ) * (Fintype.card V : ℝ) =
            ((A v₀).card : ℝ) * (Fintype.card V : ℝ) := by
          exact_mod_cast (hrel v).trans (hrel v₀).symm
        exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h1
      rw [vertexWeight_def]
      have hsum_card :
          (∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset,
            (Finset.univ.filter (fun φ : G ≃g G ↦ img φ = S)).card) = (A v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext φ
          simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            Finset.mem_filter, Finset.mem_univ, true_and, A]
          exact ⟨fun ⟨S, ⟨_, hvS⟩, hφS⟩ ↦ hφS ▸ hvS,
            fun hv ↦ ⟨img φ, ⟨G.mem_indepSets_iff.mp (himg_indep φ), hv⟩, rfl⟩⟩
        · intro S₁ _ S₂ _ hne
          refine Finset.disjoint_left.mpr fun φ h₁ h₂ ↦ hne ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact h₁.symm.trans h₂
      have hsum_real :
          (∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset,
              γ S) =
            ((∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset,
              (Finset.univ.filter (fun φ : G ≃g G ↦ img φ = S)).card : ℕ) : ℝ) / k := by
        simp only [γ, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
      rw [hsum_real, hsum_card, hAv_eq, div_self hk_pos.ne']
    have hγ : G.IsFractionalColoring γ :=
      ⟨fun S _ ↦ by dsimp [γ]; positivity, fun v ↦ (hγ_vw v).ge⟩
    have htot : G.totalWeight γ = (Fintype.card V : ℝ) / (G.indepNum : ℝ) := by
      rw [totalWeight_def]
      have hsum_all :
          (∑ S ∈ G.indepSets, (Finset.univ.filter (fun φ : G ≃g G ↦ img φ = S)).card) =
            Fintype.card (G ≃g G) := by
        rw [← Finset.card_biUnion, ← Finset.card_univ]
        · congr 1; ext φ
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨img φ, himg_indep φ, rfl⟩
        · intro S₁ _ S₂ _ hne
          refine Finset.disjoint_left.mpr fun φ h₁ h₂ ↦ hne ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact h₁.symm.trans h₂
      have hrel_real : k * (Fintype.card V : ℝ) =
          (Fintype.card (G ≃g G) : ℝ) * (G.indepNum : ℝ) := by
        dsimp [k]; exact_mod_cast hrel v₀
      have hInd_ne : (G.indepNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hInd_pos.ne'
      have hsum_real :
          (∑ S ∈ G.indepSets, γ S) =
            ((∑ S ∈ G.indepSets,
              (Finset.univ.filter (fun φ : G ≃g G ↦ img φ = S)).card : ℕ) : ℝ) / k := by
        simp only [γ, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
      rw [hsum_real, hsum_all, div_eq_div_iff hk_pos.ne' hInd_ne]; linarith
    exact (G.fractionalChromaticNumber_le_totalWeight hγ).trans_eq htot

private lemma exists_indepSet_sdiff_card_le [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (U : Finset V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ((U \ I).card : ℝ) ≤ (1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) * (U.card : ℝ) := by
  obtain ⟨S₀, hS₀⟩ := G.exists_isNIndepSet_indepNum
  let img : (G ≃g G) → Finset V := fun φ ↦ S₀.map φ.toEquiv.toEmbedding
  let A : V → Finset (G ≃g G) := fun v ↦ Finset.univ.filter (fun φ : G ≃g G ↦ v ∈ img φ)
  have hrel : ∀ v : V, (A v).card * Fintype.card V = Fintype.card (G ≃g G) * G.indepNum :=
    aut_cover_card_mul_card_eq hvt hS₀
  have hsum_eq :
      ∑ φ : G ≃g G, (U ∩ img φ).card * Fintype.card V =
        ∑ _φ : G ≃g G, U.card * G.indepNum := by
    calc
      ∑ φ : G ≃g G, (U ∩ img φ).card * Fintype.card V
          = (∑ φ : G ≃g G, ∑ v ∈ U, if v ∈ img φ then 1 else 0) * Fintype.card V := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun φ _ ↦ ?_
            have hfilt : U ∩ img φ = U.filter (fun v ↦ v ∈ img φ) := by ext v; simp
            rw [hfilt, Finset.card_filter]
      _ = (∑ v ∈ U, (A v).card) * Fintype.card V := by
            rw [Finset.sum_comm]; congr 1
            exact Finset.sum_congr rfl fun v _ ↦ by simp [A]
      _ = ∑ v ∈ U, (A v).card * Fintype.card V := Finset.sum_mul ..
      _ = ∑ _v ∈ U, Fintype.card (G ≃g G) * G.indepNum :=
            Finset.sum_congr rfl fun v _ ↦ hrel v
      _ = ∑ _φ : G ≃g G, U.card * G.indepNum := by simp; ring
  have hne : (Finset.univ : Finset (G ≃g G)).Nonempty := ⟨RelIso.refl _, Finset.mem_univ _⟩
  obtain ⟨φ, _, hφ_ge⟩ := Finset.exists_le_of_sum_le hne hsum_eq.ge
  refine ⟨img φ, isIndepSet_map_aut hS₀.isIndepSet φ, ?_⟩
  have hsdiff : (U \ img φ).card + (U ∩ img φ).card = U.card :=
    Finset.card_sdiff_add_card_inter U (img φ)
  have hV_pos : (0 : ℝ) < Fintype.card V := by positivity
  have hφ_real : (U.card : ℝ) * (G.indepNum : ℝ) ≤
      ((U ∩ img φ).card : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hφ_ge
  have hinter_ge : (G.indepNum : ℝ) / (Fintype.card V : ℝ) * (U.card : ℝ) ≤
      ((U ∩ img φ).card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hV_pos]; linarith
  have hsdiff_real : ((U \ img φ).card : ℝ) + ((U ∩ img φ).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hsdiff
  linarith

private lemma colorable_comap_of_sdiff_indepSet [DecidableEq V] {G : SimpleGraph V}
    {U I : Finset V} (hI : G.IsIndepSet (I : Set V)) {m : ℕ}
    (hm : (G.comap (Function.Embedding.subtype (· ∈ (U \ I : Finset V)))).Colorable m) :
    (G.comap (Function.Embedding.subtype (· ∈ U))).Colorable (m + 1) := by
  obtain ⟨c⟩ := hm
  refine ⟨Coloring.mk
    (fun x ↦ if hx : x.1 ∈ U \ I then (c ⟨x.1, hx⟩).castSucc else Fin.last m) ?_⟩
  intro x y hadj
  have hadjG : G.Adj x.1 y.1 := SimpleGraph.comap_adj.mp hadj
  split_ifs with hx hy hy
  · have hadj' :
        (G.comap (Function.Embedding.subtype (· ∈ (U \ I : Finset V)))).Adj
          ⟨x.1, hx⟩ ⟨y.1, hy⟩ := SimpleGraph.comap_adj.mpr hadjG
    exact fun h ↦ c.valid hadj' (Fin.castSucc_inj.mp h)
  · exact Fin.castSucc_ne_last _
  · exact (Fin.castSucc_ne_last _).symm
  · have hxI : x.1 ∈ I := by have hxU := x.2; simpa [hxU] using hx
    have hyI : y.1 ∈ I := by have hyU := y.2; simpa [hyU] using hy
    exact False.elim (hI hxI hyI (Subtype.coe_ne_coe.mpr hadj.ne) hadjG)

private lemma exists_sdiff_cover_steps [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (k : ℕ) :
    ∃ U : Finset V,
      (U.card : ℝ) ≤
        (1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) ^ k * (Fintype.card V : ℝ) ∧
      ∀ m : ℕ, (G.comap (Function.Embedding.subtype (· ∈ U))).Colorable m →
        (G.comap (Function.Embedding.subtype
          (· ∈ (Finset.univ : Finset V)))).Colorable (m + k) := by
  classical
  induction k with
  | zero => exact ⟨Finset.univ, by simp, fun m hm ↦ by simpa using hm⟩
  | succ k ih =>
    rcases ih with ⟨U, hU_card, hU_col⟩
    obtain ⟨I, hI_ind, hI_card⟩ := exists_indepSet_sdiff_card_le hvt U
    have hfactor_nonneg : 0 ≤ 1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ) := by
      obtain ⟨S₀, hS₀⟩ := G.exists_isNIndepSet_indepNum
      have hle : G.indepNum ≤ Fintype.card V := hS₀.card_eq ▸ S₀.card_le_univ
      have hdiv : (G.indepNum : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hle
      linarith
    refine ⟨U \ I, ?_, fun m hm ↦ ?_⟩
    · calc
        ((U \ I).card : ℝ)
            ≤ (1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) * (U.card : ℝ) := hI_card
        _ ≤ (1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) *
              ((1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) ^ k * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left hU_card hfactor_nonneg
        _ = (1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) ^ (k + 1) * (Fintype.card V : ℝ) := by
            rw [pow_succ', mul_assoc]
    · simpa [Nat.add_right_comm, Nat.add_assoc] using
        hU_col (m + 1) (colorable_comap_of_sdiff_indepSet hI_ind hm)

/-- **Greedy vertex-transitive chromatic number bound** (Lovász; Scheinerman--Ullman Corollary
1.3.2): for any nonempty finite vertex-transitive simple graph `G`,
`χ(G) ≤ χ_f(G) log |V| + 2`. -/
theorem IsVertexTransitive.chromaticNumber_toNat_le [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) :
    (G.chromaticNumber.toNat : ℝ) ≤
      G.fractionalChromaticNumber * Real.log (Fintype.card V : ℝ) + 2 := by
  classical
  let k : ℕ := ⌈G.fractionalChromaticNumber * Real.log (Fintype.card V : ℝ)⌉₊
  obtain ⟨U, hU_card, hU_col⟩ := exists_sdiff_cover_steps hvt k
  have huniv_col :
      (G.comap (Function.Embedding.subtype (· ∈ (Finset.univ : Finset V)))).Colorable
        (U.card + k) :=
    hU_col U.card
      (by simpa using (G.comap (Function.Embedding.subtype (· ∈ U))).colorable_of_fintype)
  have hG_col : G.Colorable (U.card + k) := by
    obtain ⟨c⟩ := huniv_col
    exact ⟨Coloring.mk (fun v ↦ c ⟨v, Finset.mem_univ v⟩)
      (fun hadj ↦ c.valid (SimpleGraph.comap_adj.mpr hadj))⟩
  have hchi_le_nat : G.chromaticNumber.toNat ≤ U.card + k :=
    (ENat.toNat_le_toNat hG_col.chromaticNumber_le (ENat.natCast_ne_top _)).trans_eq
      (ENat.toNat_natCast _)
  have hV_pos : (0 : ℝ) < Fintype.card V := by positivity
  have hV_ge_one : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hInd_pos : (0 : ℝ) < G.indepNum := Nat.cast_pos.mpr G.indepNum_pos
  have hfc_eq : G.fractionalChromaticNumber = (Fintype.card V : ℝ) / (G.indepNum : ℝ) :=
    hvt.fractionalChromaticNumber_eq
  have hfc_pos : 0 < G.fractionalChromaticNumber := by rw [hfc_eq]; positivity
  have hfactor_nonneg : 0 ≤ 1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ) := by
    obtain ⟨S₀, hS₀⟩ := G.exists_isNIndepSet_indepNum
    have hle : G.indepNum ≤ Fintype.card V := hS₀.card_eq ▸ S₀.card_le_univ
    have hdiv : (G.indepNum : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
      (div_le_one hV_pos).mpr (by exact_mod_cast hle)
    linarith
  have hfactor_le_exp :
      1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ) ≤
        Real.exp (-((G.indepNum : ℝ) / (Fintype.card V : ℝ))) := by
    simpa [sub_eq_add_neg, add_comm] using
      Real.add_one_le_exp (-((G.indepNum : ℝ) / (Fintype.card V : ℝ)))
  have hpow_le_exp :
      (1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) ^ k ≤
        Real.exp (-(k : ℝ) * ((G.indepNum : ℝ) / (Fintype.card V : ℝ))) := by
    calc
      (1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) ^ k
          ≤ (Real.exp (-((G.indepNum : ℝ) / (Fintype.card V : ℝ)))) ^ k :=
            pow_le_pow_left₀ hfactor_nonneg hfactor_le_exp k
      _ = Real.exp (-(k : ℝ) * ((G.indepNum : ℝ) / (Fintype.card V : ℝ))) := by
            rw [← Real.exp_nat_mul]; ring_nf
  have hk_ge : G.fractionalChromaticNumber * Real.log (Fintype.card V : ℝ) ≤ (k : ℝ) :=
    Nat.le_ceil _
  have hexp_arg_le :
      -(k : ℝ) * ((G.indepNum : ℝ) / (Fintype.card V : ℝ)) ≤
        -Real.log (Fintype.card V : ℝ) := by
    have hinv : (G.indepNum : ℝ) / (Fintype.card V : ℝ) = (G.fractionalChromaticNumber)⁻¹ := by
      rw [hfc_eq, inv_div]
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_right hk_ge (inv_nonneg.mpr hfc_pos.le)
    rw [mul_right_comm, mul_inv_cancel₀ hfc_pos.ne', one_mul] at hmul
    linarith
  have hU_le_one : (U.card : ℝ) ≤ 1 := by
    calc
      (U.card : ℝ)
          ≤ (1 - (G.indepNum : ℝ) / (Fintype.card V : ℝ)) ^ k * (Fintype.card V : ℝ) := hU_card
      _ ≤ Real.exp (-(k : ℝ) * ((G.indepNum : ℝ) / (Fintype.card V : ℝ))) *
            (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hpow_le_exp hV_pos.le
      _ ≤ Real.exp (-Real.log (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg_le) hV_pos.le
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hV_pos, inv_mul_cancel₀ hV_pos.ne']
  have hlog_nonneg : 0 ≤ G.fractionalChromaticNumber * Real.log (Fintype.card V : ℝ) :=
    mul_nonneg hfc_pos.le (Real.log_nonneg hV_ge_one)
  have hk_le : (k : ℝ) ≤ G.fractionalChromaticNumber * Real.log (Fintype.card V : ℝ) + 1 :=
    (Nat.ceil_lt_add_one hlog_nonneg).le
  have hchi_real : (G.chromaticNumber.toNat : ℝ) ≤ (U.card : ℝ) + (k : ℝ) := by
    exact_mod_cast hchi_le_nat
  linarith

end VertexTransitive

section Sharpness

/-- Hypothesis-sharpness witness for `SimpleGraph.IsVertexTransitive.fractionalChromaticNumber_eq`:
there exists a finite simple graph `G` on `Fin 3` that is not vertex-transitive and satisfies
`|V| / α(G) = 3 / 2 < 2 = χ_f(G)`. -/
theorem exists_not_isVertexTransitive_fractionalChromaticNumber_gt :
    ∃ G : SimpleGraph (Fin 3),
      ¬ G.IsVertexTransitive ∧
        (Fintype.card (Fin 3) : ℝ) / (G.indepNum : ℝ) = 3 / 2 ∧
        G.fractionalChromaticNumber = 2 := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
      loopless := ⟨by rintro x (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> revert h <;> decide⟩ }
  have hnot_vt : ¬ G.IsVertexTransitive := by
    intro hvt
    obtain ⟨φ, hφ⟩ := hvt 0 2
    have hadj01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have hadj2 : G.Adj 2 (φ 1) := hφ ▸ φ.map_rel_iff.mpr hadj01
    rcases hadj2 with ⟨h, _⟩ | ⟨h, _⟩ <;> revert h <;> decide
  have hind : G.indepNum = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      by_contra! hgt
      have h3 : S.card = 3 := le_antisymm (by simpa using S.card_le_univ) (hS.card_eq.symm ▸ hgt)
      have huniv : S = Finset.univ := Finset.eq_univ_of_card S h3
      have h0 : (0 : Fin 3) ∈ S := huniv ▸ Finset.mem_univ 0
      have h1 : (1 : Fin 3) ∈ S := huniv ▸ Finset.mem_univ 1
      exact hS.isIndepSet h0 h1 (by decide) (Or.inl ⟨rfl, rfl⟩)
    · have h02 : G.IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
        intro x hx y hy _ hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
      simpa using h02.card_le_indepNum
  have hfc : G.fractionalChromaticNumber = 2 := by
    refine le_antisymm ?_ ?_
    · let c : G.Coloring (Fin 2) :=
        Coloring.mk (fun v ↦ if v = 0 then 0 else 1) (by
          rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
      simpa using c.fractionalChromaticNumber_le
    · rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber]
      let μ : Fin 3 → ℝ := ![1, 1, 0]
      have hμ : G.IsFractionalClique μ := by
        refine ⟨fun i ↦ by fin_cases i <;> norm_num [μ], fun S hS ↦ ?_⟩
        have hS_ind := G.mem_indepSets_iff.mp hS
        have hnot_both : ¬ ((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S) := fun ⟨h0, h1⟩ ↦
          hS_ind h0 h1 (by decide) (Or.inl ⟨rfl, rfl⟩)
        by_cases h0 : (0 : Fin 3) ∈ S
        · have h1 : (1 : Fin 3) ∉ S := fun h1 ↦ hnot_both ⟨h0, h1⟩
          have hsub02 : S ⊆ ({0, 2} : Finset (Fin 3)) := fun x hx ↦ by
            fin_cases x <;> simp_all
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub02
            (fun i _ _ ↦ by fin_cases i <;> norm_num [μ])).trans_eq (by norm_num [μ])
        · have hsub12 : S ⊆ ({1, 2} : Finset (Fin 3)) := fun x hx ↦ by
            fin_cases x <;> simp_all
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub12
            (fun i _ _ ↦ by fin_cases i <;> norm_num [μ])).trans_eq (by norm_num [μ])
      have hsum : ∑ v : Fin 3, μ v = 2 := by norm_num [Fin.sum_univ_three, μ]
      exact hsum ▸ G.le_fractionalCliqueNumber_of_isFractionalClique hμ
  refine ⟨G, hnot_vt, ?_, hfc⟩
  rw [hind]; norm_num

end Sharpness

end SimpleGraph
