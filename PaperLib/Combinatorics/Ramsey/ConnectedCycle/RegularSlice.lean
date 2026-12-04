module

public import PaperLib.Combinatorics.Ramsey.ConnectedCycle.CodegreeClean
public import PaperLib.Combinatorics.Ramsey.ConnectedCycle.SliceInduced

import PaperLib.Combinatorics.Ramsey.ConnectedCycle.SliceComplex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyadic Slice Averaging and Codegree-Dense Reduced Hypergraph Extraction

Combines the Rödl–Skokan–Gowers strong `k`-uniform polyadic regularity lemma
(`rodl_skokan_gowers_regularity`) on an exact `T₀!`-multiple vertex subset `V' ⊆ V` with uniform
averaging over slice cell choices (`CCSliceOmega`) and top-down codegree cleaning
(`exists_isCodegreeDense_of_sdiff_le`) to extract:

1. Equal-sized pairwise-disjoint vertex clusters `P : Fin t → Finset V` (`#(P i) = m`) covering at
   least `(1 - η_rem) * |V|` vertices.
2. A `(1 - ε, ε)`-codegree dense reduced `k`-uniform hypergraph `R` on `Fin t` equipped with a
   majority two-colouring `col_R : Finset (Fin t) → Bool`.
3. Monochromatic `t`-partite `k`-complexes `J false, J true : HypergraphComplex k V` on `P` that are
   `(δ_low a, 1 / a j, 1)`-regular at every lower level `2 ≤ j ≤ k - 1` and
   `(δk, dke I, r_sched a)`-regular with `dke I ∈ [1/2, 1]` in colour `col_R I` on every
   `I ∈ R.edges`.

## Main declarations

- `Combinatorics.exists_regularSlice_codegreeDense`
-/

@[expose] public section

open Finset

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph TauCeti.HypergraphComplex

section RegularSlice

private def canonComplexity (k : ℕ) (a : ℕ → ℕ) : ℕ → ℕ :=
  fun j ↦ if j ∈ Icc 2 (k - 1) then a j else 1

private lemma one_le_canonComplexity {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) (j : ℕ) :
    1 ≤ canonComplexity k a j := by
  dsimp [canonComplexity]
  split_ifs with hj
  · obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
    exact ha j (mem_Icc.mpr ⟨by omega, hjk⟩)
  · exact le_rfl

private noncomputable def boundedComplexities (k T₀ : ℕ) : Finset (ℕ → ℕ) := by
  classical
  exact (univ : Finset (Icc 2 (k - 1) → Fin T₀)).image fun g j ↦
    if hj : j ∈ Icc 2 (k - 1) then (g ⟨j, hj⟩).1 + 1 else 1

private lemma canonComplexity_mem_boundedComplexities {k T₀ : ℕ} {a : ℕ → ℕ}
    (ha1 : ∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) (haT : ∀ i ∈ Icc 1 (k - 1), a i ≤ T₀) :
    canonComplexity k a ∈ boundedComplexities k T₀ := by
  classical
  unfold boundedComplexities
  let g : Icc 2 (k - 1) → Fin T₀ := fun x ↦
    have hx2 := (mem_Icc.mp x.2).1
    have hxk := (mem_Icc.mp x.2).2
    have hx1 : x.1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, hxk⟩
    ⟨a x.1 - 1, by
      have h1 := ha1 x.1 hx1
      have h2 := haT x.1 hx1
      omega⟩
  refine mem_image.mpr ⟨g, mem_univ g, funext fun j ↦ ?_⟩
  dsimp [canonComplexity, g]
  split_ifs with hj
  · obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
    have hj1 : 1 ≤ a j := ha1 j (mem_Icc.mpr ⟨by omega, hjk⟩)
    omega
  · rfl

private lemma card_part_eq_div_of_dvd {W : Type*} [Fintype W] [DecidableEq W]
    {P₁ : Finpartition (univ : Finset W)} (hEq : P₁.IsEquipartition)
    (hdvd : #P₁.parts ∣ Fintype.card W) {A : Finset W} (hA : A ∈ P₁.parts) :
    #A = Fintype.card W / #P₁.parts := by
  have hmod : #(univ : Finset W) % #P₁.parts = 0 := by
    rw [card_univ]
    exact Nat.mod_eq_zero_of_dvd hdvd
  obtain ⟨f, hf⟩ := hEq.exists_partsEquiv
  have hnot : ¬ (#A = #(univ : Finset W) / #P₁.parts + 1) := by
    intro h
    have hlt := (hf ⟨A, hA⟩).mp h
    rw [hmod] at hlt
    exact Nat.not_lt_zero _ hlt
  have hcard := (hEq.card_part_eq_average_iff hA).mpr hnot
  rwa [card_univ] at hcard

private lemma exists_majorityColor_polyadRegular {k r : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (P₁ : Finpartition (univ : Finset W)) (c' : Finset W → Bool)
    {δk : ℝ} {Phat : Finset (Finset W)}
    (hne : (polyadSupportedCliques P₁ k Phat).Nonempty)
    (hself : IsPolyadSelfRegular P₁ k δk r
      ((complete k W).colorClass c' false).edges Phat) :
    ∃ (b : Bool) (d : ℝ), 1 / 2 ≤ d ∧ d ≤ 1 ∧
      IsPolyadRegular P₁ k δk d r (((complete k W).colorClass c' b).edges) Phat := by
  set K := polyadSupportedCliques P₁ k Phat
  let Hb : Bool → Finset (Finset W) := fun b ↦ ((complete k W).colorClass c' b).edges
  have hpart_T : ∀ {T : Finset (Finset W)}, T ⊆ crossEdges P₁ k →
      #(Hb false ∩ T) + #(Hb true ∩ T) = #T := by
    intro T hT
    have hdisj : Disjoint (Hb false ∩ T) (Hb true ∩ T) :=
      (disjoint_edges_colorClass (complete k W) c').mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint hdisj]
    congr 1
    ext e
    simp only [Hb, mem_union, mem_inter, mem_edges_colorClass_iff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.2), fun heT ↦ ?_⟩
    have he_comp : e ∈ (complete k W).edges :=
      mem_edges_complete.mpr (mem_powersetCard.mp (mem_crossEdges.mp (hT heT)).1).2
    cases hce : c' e
    · exact Or.inl ⟨⟨he_comp, rfl⟩, heT⟩
    · exact Or.inr ⟨⟨he_comp, rfl⟩, heT⟩
  have hK_pos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  set d_red : ℝ := (#(Hb false ∩ K) : ℝ) / (#K : ℝ)
  have hd_red_nn : 0 ≤ d_red := div_nonneg (Nat.cast_nonneg _) hK_pos.le
  have hd_red_le1 : d_red ≤ 1 := by
    refine (div_le_one hK_pos).mpr ?_
    exact_mod_cast card_le_card inter_subset_right
  have hreg_red : IsPolyadRegular P₁ k δk d_red r (Hb false) Phat :=
    isPolyadSelfRegular_iff.mp hself
  by_cases hmaj : 1 / 2 ≤ d_red
  · exact ⟨false, d_red, hmaj, hd_red_le1, hreg_red⟩
  · refine ⟨true, 1 - d_red, by linarith, by linarith, ?_⟩
    rw [isPolyadRegular_iff] at hreg_red ⊢
    intro Qtup hQtup hUpos hUge
    set U := univ.biUnion fun s ↦ polyadSupportedCliques P₁ k (Qtup s)
    have hU_cross : U ⊆ crossEdges P₁ k := by
      intro e he
      rcases mem_biUnion.mp he with ⟨s, _, hes⟩
      exact (mem_polyadSupportedCliques.mp hes).2
    have hU_pos_r : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hUpos
    have hsum_U : (#(Hb false ∩ U) : ℝ) + (#(Hb true ∩ U) : ℝ) = (#U : ℝ) := by
      exact_mod_cast hpart_T hU_cross
    have hdens_true : (#(Hb true ∩ U) : ℝ) / (#U : ℝ) =
        1 - (#(Hb false ∩ U) : ℝ) / (#U : ℝ) := by
      have hsub : (#(Hb true ∩ U) : ℝ) = (#U : ℝ) - (#(Hb false ∩ U) : ℝ) := by linarith
      rw [hsub, sub_div, div_self hU_pos_r.ne']
    have hdiff : (#(Hb true ∩ U) : ℝ) / (#U : ℝ) - (1 - d_red) =
        -((#(Hb false ∩ U) : ℝ) / (#U : ℝ) - d_red) := by
      rw [hdens_true]
      ring
    rw [hdiff, abs_neg]
    exact hreg_red Qtup hQtup hUpos hUge

private lemma card_fiber_slicePolyad_mul_le {k t : ℕ} (hk : 3 ≤ k) {W : Type*} [Fintype W]
    [DecidableEq W] {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W)
    {I : Finset (Fin t)} (hI : I ∈ (univ : Finset (Fin t)).powersetCard k)
    {Phat : Finset (Finset W)} (hne : (polyadSupportedCliques P₁ k Phat).Nonempty) :
    (∏ j ∈ Icc 2 (k - 1), (a j) ^ (k.choose j)) *
      #(univ.filter fun ω : CCSliceOmega k t a ↦ ccSlicePolyad P_W cell ω (k - 2) I = Phat) ≤
      Fintype.card (CCSliceOmega k t a) := by
  classical
  have hIc : #I = k := (mem_powersetCard.mp hI).2
  obtain ⟨e₀, he₀⟩ := hne
  have hinj_compl : Set.InjOn
      (fun (ω : CCSliceOmega k t a) (idx : {idx : CCSliceIdx k t // ¬ idx.2.1 ⊆ I}) ↦ ω idx.1)
      ((univ.filter fun ω : CCSliceOmega k t a ↦
        ccSlicePolyad P_W cell ω (k - 2) I = Phat) : Set (CCSliceOmega k t a)) := by
    intro ω₁ hω₁ ω₂ hω₂ hEq_c
    have hP₁_eq : ccSlicePolyad P_W cell ω₁ (k - 2) I = Phat := (mem_filter.mp hω₁).2
    have hP₂_eq : ccSlicePolyad P_W cell ω₂ (k - 2) I = Phat := (mem_filter.mp hω₂).2
    have hmem_cell : ∀ (ω : CCSliceOmega k t a),
        ccSlicePolyad P_W cell ω (k - 2) I = Phat →
        ∀ u : ℕ, u + 2 ≤ k - 1 → ∀ S ⊆ I, #S = u + 2 →
          e₀ ∩ S.biUnion P_W ∈ ccSliceCell P_W cell ω u S := by
      intro ω hP_eq
      have he₀_poly : e₀ ∈ polyadSupportedCliques P₁ k (ccSlicePolyad P_W cell ω (k - 2) I) :=
        hP_eq.symm ▸ he₀
      have hk2 : k - 2 + 2 = k := by omega
      have hprops_I :=
        ccSlicePolyad_props hFam hPW_mem hPW_inj ω (k - 2) (by omega) I (hk2.symm ▸ hI)
      have he₀_pce : e₀ ∈ partCrossEdges (I.image P_W) k :=
        (hk2 ▸ hprops_I.2.1) he₀_poly
      have hII_sub : I.image P_W ⊆ P₁.parts := by
        intro A hA
        rcases mem_image.mp hA with ⟨i, _, rfl⟩
        exact hPW_mem i
      have htop_mem : ∀ T ⊆ I, #T = k - 1 →
          e₀ ∩ T.biUnion P_W ∈ ccSliceCell P_W cell ω (k - 3) T := by
        intro T hTI hTc
        have hf_pce : e₀ ∩ (T.image P_W).biUnion id ∈ partCrossEdges (T.image P_W) (k - 1) := by
          have hTimg_c : #(T.image P_W) = k - 1 := by
            rw [card_image_of_injective T hPW_inj, hTc]
          simpa only [hTimg_c] using
            inter_biUnion_mem_partCrossEdges hII_sub (image_subset_image hTI) he₀_pce
        rw [ccBiUnion_image_eq_biUnion] at hf_pce
        have hf_pow : e₀ ∩ T.biUnion P_W ∈ e₀.powersetCard (k - 1) :=
          mem_powersetCard.mpr ⟨inter_subset_left,
            (mem_powersetCard.mp (mem_partCrossEdges.mp hf_pce).1).2⟩
        have hf_poly := (mem_supportedCliques.mp
          (mem_polyadSupportedCliques.mp he₀_poly).1).2 hf_pow
        have hk2_eq : k - 2 = (k - 3) + 1 := by omega
        have hk1_eq : (k - 3) + 2 = k - 1 := by omega
        rw [hk2_eq, ccSlicePolyad_succ, hk1_eq] at hf_poly
        rcases mem_biUnion.mp hf_poly with ⟨T', hT'I, hfT'⟩
        have hT'_univ : T' ∈ (univ : Finset (Fin t)).powersetCard ((k - 3) + 2) :=
          mem_powersetCard.mpr ⟨subset_univ T', by rw [hk1_eq, (mem_powersetCard.mp hT'I).2]⟩
        have hprops' := ccSlicePolyad_props hFam hPW_mem hPW_inj ω (k - 3) (by omega) T' hT'_univ
        have hf_pce' : e₀ ∩ T.biUnion P_W ∈ partCrossEdges (T'.image P_W) (k - 1) := by
          simpa only [hk1_eq] using hprops'.2.1 ((hprops'.2.2 (by omega)).2 hfT')
        have hTT'_img : T'.image P_W = T.image P_W := by
          by_contra hne_T
          exact Finset.disjoint_left.mp
            (partCrossEdges_disjoint
              ((image_subset_image (mem_powersetCard.mp hT'I).1).trans hII_sub)
              ((image_subset_image hTI).trans hII_sub) hne_T (k - 1))
            hf_pce' hf_pce
        have hTT' : T' = T := by
          ext i
          have h1 : P_W i ∈ T'.image P_W ↔ P_W i ∈ T.image P_W := by rw [hTT'_img]
          simpa only [mem_image, hPW_inj.eq_iff, exists_eq_right] using h1
        exact hTT' ▸ hfT'
      intro u hu S hSI hSc
      set d_gap := (k - 1) - (u + 2)
      suffices hdown : ∀ (dg u' : ℕ), u' + 2 ≤ k - 1 → (k - 1) - (u' + 2) = dg →
          ∀ S' ⊆ I, #S' = u' + 2 → e₀ ∩ S'.biUnion P_W ∈ ccSliceCell P_W cell ω u' S' by
        exact hdown d_gap u hu rfl S hSI hSc
      intro dg
      induction dg with
      | zero =>
        intro u' hu' hdg0 S' hS'I hS'c
        have hu'_eq : u' = k - 3 := by omega
        subst hu'_eq
        exact htop_mem S' hS'I (by omega)
      | succ dg ih =>
        intro u' hu' hdg S' hS'I hS'c
        have hne_IS : (I \ S').Nonempty := by
          rw [← card_pos, card_sdiff_of_subset hS'I, hIc, hS'c]
          omega
        obtain ⟨i₀, hi₀⟩ := hne_IS
        let U := insert i₀ S'
        have hUI : U ⊆ I := insert_subset (mem_sdiff.mp hi₀).1 hS'I
        have hUc : #U = u' + 3 := by
          rw [card_insert_of_notMem (mem_sdiff.mp hi₀).2, hS'c]
        have hU_mem := ih (u' + 1) (by omega) (by omega) U hUI hUc
        have hU_univ : U ∈ (univ : Finset (Fin t)).powersetCard (u' + 3) :=
          mem_powersetCard.mpr ⟨subset_univ U, hUc⟩
        have hprops_U := ccSlicePolyad_props hFam hPW_mem hPW_inj ω (u' + 1) (by omega) U hU_univ
        have heU_poly := (hprops_U.2.2 (by omega)).2 hU_mem
        have heU_pce := hprops_U.2.1 heU_poly
        have hf_pce : e₀ ∩ S'.biUnion P_W ∈ partCrossEdges (S'.image P_W) (u' + 2) := by
          have hS'img_c : #(S'.image P_W) = u' + 2 := by
            rw [card_image_of_injective S' hPW_inj, hS'c]
          simpa only [hS'img_c, ccBiUnion_image_eq_biUnion] using
            inter_biUnion_mem_partCrossEdges hII_sub (image_subset_image hS'I) he₀_pce
        have hinter_sub : e₀ ∩ S'.biUnion P_W ⊆ e₀ ∩ U.biUnion P_W :=
          inter_subset_inter Subset.rfl
            (biUnion_subset_biUnion_of_subset_left P_W (subset_insert _ _))
        have hf_pow : e₀ ∩ S'.biUnion P_W ∈ (e₀ ∩ U.biUnion P_W).powersetCard (u' + 2) :=
          mem_powersetCard.mpr ⟨hinter_sub,
            (mem_powersetCard.mp (mem_partCrossEdges.mp hf_pce).1).2⟩
        have hf_in_poly := (mem_supportedCliques.mp
          (mem_polyadSupportedCliques.mp heU_poly).1).2 hf_pow
        rw [ccSlicePolyad_succ] at hf_in_poly
        rcases mem_biUnion.mp hf_in_poly with ⟨S'', hS''U, hfS''⟩
        have hS''_univ : S'' ∈ (univ : Finset (Fin t)).powersetCard (u' + 2) :=
          mem_powersetCard.mpr ⟨subset_univ S'', (mem_powersetCard.mp hS''U).2⟩
        have hprops'' := ccSlicePolyad_props hFam hPW_mem hPW_inj ω u' (by omega) S'' hS''_univ
        have hf_pce'' := hprops''.2.1 ((hprops''.2.2 hu').2 hfS'')
        have hSS''_img : S''.image P_W = S'.image P_W := by
          by_contra hne_S
          exact Finset.disjoint_left.mp
            (partCrossEdges_disjoint
              ((image_subset_image ((mem_powersetCard.mp hS''U).1.trans hUI)).trans hII_sub)
              ((image_subset_image hS'I).trans hII_sub) hne_S (u' + 2))
            hf_pce'' hf_pce
        have hSS'' : S'' = S' := by
          ext i
          have h1 : P_W i ∈ S''.image P_W ↔ P_W i ∈ S'.image P_W := by rw [hSS''_img]
          simpa only [mem_image, hPW_inj.eq_iff, exists_eq_right] using h1
        exact hSS'' ▸ hfS''
    have hagree_I : ∀ (u : ℕ) (hu : u + 2 ≤ k - 1)
        (S : Finset (Fin t)) (hS : S ∈ (univ : Finset (Fin t)).powersetCard (u + 2)),
          S ⊆ I →
          ω₁ ⟨⟨u + 2, mem_Icc.mpr ⟨by omega, hu⟩⟩, ⟨S, hS⟩⟩ =
            ω₂ ⟨⟨u + 2, mem_Icc.mpr ⟨by omega, hu⟩⟩, ⟨S, hS⟩⟩ ∧
          ccSliceCell P_W cell ω₁ u S = ccSliceCell P_W cell ω₂ u S := by
      intro u
      induction u with
      | zero =>
        intro hu S hS hSI
        have hSc : #S = 2 := (mem_powersetCard.mp hS).2
        have hPeq : ccSlicePolyad P_W cell ω₁ 0 S = ccSlicePolyad P_W cell ω₂ 0 S := rfl
        have hm1 := hmem_cell ω₁ hP₁_eq 0 hu S hSI hSc
        have hm2 := hmem_cell ω₂ hP₂_eq 0 hu S hSI hSc
        rw [ccSliceCell_eq_of_mem P_W cell ω₁ 0 hu hS] at hm1
        rw [ccSliceCell_eq_of_mem P_W cell ω₂ 0 hu hS, ← hPeq] at hm2
        have hpoly := (ccSlicePolyad_props hFam hPW_mem hPW_inj ω₁ 0 (by omega) S hS).1
        have hdisj_c := ((isPolyadicPartitionFamily_iff.mp hFam).2.2.2.2 2
          (mem_Icc.mpr ⟨le_rfl, hu⟩) _ hpoly).2
        set idx₀ : CCSliceIdx k t := ⟨⟨2, mem_Icc.mpr ⟨le_rfl, hu⟩⟩, ⟨S, hS⟩⟩
        have hceq : (ω₁ idx₀).1 = (ω₂ idx₀).1 := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hdisj_c (ω₁ idx₀).1 (ω₁ idx₀).2 (ω₂ idx₀).1 (ω₂ idx₀).2 hne) hm1 hm2
        have hfin_eq : ω₁ idx₀ = ω₂ idx₀ := Fin.ext hceq
        refine ⟨hfin_eq, ?_⟩
        rw [ccSliceCell_eq_of_mem P_W cell ω₁ 0 hu hS, ccSliceCell_eq_of_mem P_W cell ω₂ 0 hu hS,
          ← hPeq, hfin_eq]
      | succ u ih =>
        intro hu S hS hSI
        have hSc : #S = u + 3 := (mem_powersetCard.mp hS).2
        have hPeq : ccSlicePolyad P_W cell ω₁ (u + 1) S = ccSlicePolyad P_W cell ω₂ (u + 1) S := by
          rw [ccSlicePolyad_succ, ccSlicePolyad_succ]
          refine biUnion_congr rfl fun T hTS ↦ ?_
          have hT_univ : T ∈ (univ : Finset (Fin t)).powersetCard (u + 2) :=
            mem_powersetCard.mpr ⟨subset_univ T, (mem_powersetCard.mp hTS).2⟩
          exact (ih (by omega) T hT_univ ((mem_powersetCard.mp hTS).1.trans hSI)).2
        have hm1 := hmem_cell ω₁ hP₁_eq (u + 1) hu S hSI hSc
        have hm2 := hmem_cell ω₂ hP₂_eq (u + 1) hu S hSI hSc
        rw [ccSliceCell_eq_of_mem P_W cell ω₁ (u + 1) hu hS] at hm1
        rw [ccSliceCell_eq_of_mem P_W cell ω₂ (u + 1) hu hS, ← hPeq] at hm2
        have hpoly := (ccSlicePolyad_props hFam hPW_mem hPW_inj ω₁ (u + 1) (by omega) S hS).1
        have hdisj_c := ((isPolyadicPartitionFamily_iff.mp hFam).2.2.2.2 (u + 3)
          (mem_Icc.mpr ⟨by omega, hu⟩) _ hpoly).2
        set idx_u : CCSliceIdx k t := ⟨⟨u + 3, mem_Icc.mpr ⟨by omega, hu⟩⟩, ⟨S, hS⟩⟩
        have hceq : (ω₁ idx_u).1 = (ω₂ idx_u).1 := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hdisj_c (ω₁ idx_u).1 (ω₁ idx_u).2 (ω₂ idx_u).1 (ω₂ idx_u).2 hne) hm1 hm2
        have hfin_eq : ω₁ idx_u = ω₂ idx_u := Fin.ext hceq
        refine ⟨hfin_eq, ?_⟩
        rw [ccSliceCell_eq_of_mem P_W cell ω₁ (u + 1) hu hS,
          ccSliceCell_eq_of_mem P_W cell ω₂ (u + 1) hu hS, ← hPeq, hfin_eq]
    funext idx
    by_cases hsub : idx.2.1 ⊆ I
    · rcases idx with ⟨⟨j, hj⟩, ⟨S, hS⟩⟩
      obtain ⟨hj2, hjk1⟩ := mem_Icc.mp hj
      obtain ⟨u, rfl⟩ : ∃ u, j = u + 2 := ⟨j - 2, by omega⟩
      exact (hagree_I u hjk1 S hS hsub).1
    · exact congrFun hEq_c ⟨idx, hsub⟩
  have hfib_le : #(univ.filter fun ω : CCSliceOmega k t a ↦
        ccSlicePolyad P_W cell ω (k - 2) I = Phat) ≤
      Fintype.card (∀ idx : {idx : CCSliceIdx k t // ¬ idx.2.1 ⊆ I}, Fin (a idx.1.1)) := by
    rw [← card_univ]
    exact card_le_card_of_injOn
      (fun (ω : CCSliceOmega k t a) (idx : {idx : CCSliceIdx k t // ¬ idx.2.1 ⊆ I}) ↦ ω idx.1)
      (fun _ _ ↦ mem_univ _) hinj_compl
  let subEquiv : (Σ j : Icc 2 (k - 1), I.powersetCard j.1) ≃
      {idx : CCSliceIdx k t // idx.2.1 ⊆ I} :=
    { toFun := fun p ↦
        ⟨⟨p.1, ⟨p.2.1, mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp p.2.2).2⟩⟩⟩,
          (mem_powersetCard.mp p.2.2).1⟩
      invFun := fun q ↦
        ⟨q.1.1, ⟨q.1.2.1, mem_powersetCard.mpr ⟨q.2, (mem_powersetCard.mp q.1.2.2).2⟩⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl }
  have hcard_sub : Fintype.card (∀ idx : {idx : CCSliceIdx k t // idx.2.1 ⊆ I}, Fin (a idx.1.1)) =
      ∏ j ∈ Icc 2 (k - 1), (a j) ^ (k.choose j) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [← Equiv.prod_comp subEquiv, Fintype.prod_sigma]
    change (∏ j : Icc 2 (k - 1), ∏ _S : I.powersetCard j.1, a j.1) = _
    have hinner : ∀ j : Icc 2 (k - 1),
        (∏ _S : I.powersetCard j.1, a j.1) = (a j.1) ^ (k.choose j.1) := by
      intro j
      rw [prod_const, card_univ, Fintype.card_coe, card_powersetCard, hIc]
    rw [prod_congr rfl fun j _ ↦ hinner j]
    exact prod_coe_sort (Icc 2 (k - 1)) fun j ↦ (a j) ^ (k.choose j)
  have hsplit_card : Fintype.card (CCSliceOmega k t a) =
      Fintype.card (∀ idx : {idx : CCSliceIdx k t // idx.2.1 ⊆ I}, Fin (a idx.1.1)) *
      Fintype.card (∀ idx : {idx : CCSliceIdx k t // ¬ idx.2.1 ⊆ I}, Fin (a idx.1.1)) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr
      (Equiv.piEquivPiSubtypeProd (fun idx : CCSliceIdx k t ↦ idx.2.1 ⊆ I)
        (fun idx ↦ Fin (a idx.1.1)))
  rw [hsplit_card, hcard_sub]
  exact Nat.mul_le_mul_left _ hfib_le

private lemma biUnion_comp_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : β → Finset γ) :
    s.biUnion (fun a ↦ g (f a)) = (s.image f).biUnion g := by
  ext c
  simp only [mem_biUnion, mem_image]
  exact ⟨fun ⟨a, ha, hc⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, hc⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, hc⟩ ↦ ⟨a, ha, hc⟩⟩

/-- **Polyadic slice averaging and codegree-dense reduced hypergraph extraction**: for every
uniformity `3 ≤ k`, minimum cluster count `1 ≤ t_min`, codegree tolerance `ε > 0`, vertex remainder
tolerance `η_rem > 0`, top-level regularity error `δk > 0`, lower-level error schedule `δ_low`,
top-level tuple rank schedule `r_sched`, and cluster size schedule `m_sched`, there exists a vertex
threshold `N₀ ≥ k` such that every two-coloured `complete k V` on `|V| ≥ N₀` vertices admits
equal-size clusters `P : Fin t → Finset V` (`#(P i) = m ≥ m_sched a`), a `(1 - ε, ε)`-codegree
dense reduced hypergraph `R` on `Fin t` with majority colouring `col_R`, and monochromatic
`t`-partite `k`-complexes `J false, J true` that are `(δ_low a, 1 / a j, 1)`-regular at lower
levels and `(δk, dke I, r_sched a)`-regular (`dke I ∈ [1/2, 1]`) in colour `col_R I` on every
`I ∈ R.edges`. -/
theorem exists_regularSlice_codegreeDense.{u} {k t_min : ℕ} (hk : 3 ≤ k) (ht_min : 1 ≤ t_min)
    {ε η_rem δk : ℝ} (hε : 0 < ε) (hη_rem : 0 < η_rem) (hδk : 0 < δk)
    (δ_low : (ℕ → ℕ) → ℝ)
    (hδ_low : ∀ a : ℕ → ℕ, (∀ j ∈ Icc 2 (k - 1), 1 ≤ a j) → 0 < δ_low a ∧ δ_low a ≤ 1)
    (r_sched : (ℕ → ℕ) → ℕ)
    (hr_sched : ∀ a : ℕ → ℕ, (∀ j ∈ Icc 2 (k - 1), 1 ≤ a j) → 1 ≤ r_sched a)
    (m_sched : (ℕ → ℕ) → ℕ) :
    ∃ N₀ T₀ : ℕ, k ≤ N₀ ∧ 1 ≤ T₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
        ∀ c : Finset V → Bool,
          ∃ (t m : ℕ) (a : ℕ → ℕ) (P : Fin t → Finset V)
            (R : UniformHypergraph k (Fin t)) (col_R : Finset (Fin t) → Bool)
            (J : Bool → HypergraphComplex k V) (dke : Finset (Fin t) → ℝ),
            max k t_min ≤ t ∧
            t ≤ T₀ ∧
            1 ≤ m ∧
            m_sched a ≤ m ∧
            (∀ j ∈ Icc 2 (k - 1), 1 ≤ a j) ∧
            Pairwise (fun i i' ↦ Disjoint (P i) (P i')) ∧
            (∀ i : Fin t, #(P i) = m) ∧
            (1 - η_rem) * (Fintype.card V : ℝ) ≤ (t * m : ℝ) ∧
            R.IsCodegreeDense (1 - ε) ε ∧
            (∀ b : Bool, (J b).IsPartiteComplex P ∧
              ∀ e ∈ (J b).faces k le_rfl, e ∈ ((complete k V).colorClass c b).edges) ∧
            (∀ (b : Bool) (j : ℕ), j ∈ Icc 2 (k - 1) →
              ∀ (S : Finset (Fin t)) (hSk : #S ≤ k), #S = j →
                (J b).IsPartitePolyadicRegular P S hSk (δ_low a) (1 / (a j : ℝ)) 1) ∧
            (∀ (I : Finset (Fin t)) (hIk : #I ≤ k), I ∈ R.edges →
              1 / 2 ≤ dke I ∧ dke I ≤ 1 ∧
                (J (col_R I)).IsPartitePolyadicRegular P I hIk δk (dke I) (r_sched a)) := by
  classical
  obtain ⟨ξ, t₀_clean, hξ_pos, _, hclean⟩ :=
    exists_isCodegreeDense_of_sdiff_le (by omega : 2 ≤ k) hε
  let δk' : ℝ := min δk (min 1 (ξ / ((2 : ℝ) ^ (k + 1))))
  have hδk'_pos : 0 < δk' := lt_min hδk (lt_min zero_lt_one (by positivity))
  have hδk'_le_δk : δk' ≤ δk := min_le_left _ _
  have hδk'_le_ξ : (2 : ℝ) ^ (k + 1) * δk' ≤ ξ := by
    have hle : δk' ≤ ξ / ((2 : ℝ) ^ (k + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc (2 : ℝ) ^ (k + 1) * δk'
        ≤ (2 : ℝ) ^ (k + 1) * (ξ / ((2 : ℝ) ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ξ := mul_div_cancel₀ ξ (by positivity)
  let t₀ : ℕ := max (max (2 * k) t_min) t₀_clean
  have ht₀_pos : 1 ≤ t₀ := by omega
  have hex_slice_cnt : ∀ a_c : ℕ → ℕ, ∃ ε_s : ℝ, 0 < ε_s ∧ ε_s ≤ 1 ∧
      ((∀ j ∈ Icc 2 (k - 1), 1 ≤ a_c j) →
        ∀ {W : Type u} [DecidableEq W] {J_I : HypergraphComplex (k - 1) W}
          {P_I : Fin k → Finset W},
          J_I.IsPartiteComplex P_I →
          ∀ {ε_in : ℝ}, 0 ≤ ε_in → ε_in ≤ ε_s →
          (∀ j (hj : j ∈ Icc 2 (k - 1)), ∀ T (hT : T ∈ (univ : Finset (Fin k)).powersetCard j),
            J_I.IsPartitePolyadicRegular P_I T
              ((mem_powersetCard.mp hT).2.le.trans (mem_Icc.mp hj).2) ε_in (1 / (a_c j : ℝ)) 1) →
          |(#(J_I.simplexCliques P_I) : ℝ) -
            (∏ r : Fin k, (#(P_I r) : ℝ)) *
              (∏ j ∈ Icc 2 (k - 1), (1 / (a_c j : ℝ)) ^ (k.choose j))| ≤
            (1 / 2) * ((∏ r : Fin k, (#(P_I r) : ℝ)) *
              (∏ j ∈ Icc 2 (k - 1), (1 / (a_c j : ℝ)) ^ (k.choose j)))) := by
    intro a_c
    by_cases ha_c : ∀ j ∈ Icc 2 (k - 1), 1 ≤ a_c j
    · let d₀ : ℝ := (Icc 2 (k - 1)).inf' ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ 1 / (a_c j : ℝ))
      have hd₀_pos : 0 < d₀ := (lt_inf'_iff _).mpr fun j hj ↦
        one_div_pos.mpr (Nat.cast_pos.mpr (ha_c j hj))
      obtain ⟨ε_s, hεs_pos, hεs_le1, hmain⟩ :=
        exists_eps_simplex_counting_uniform.{u} (k := k - 1) (ℓ := k) (by omega) (by omega)
          (by norm_num : (0 : ℝ) < 1 / 2) hd₀_pos
      refine ⟨ε_s, hεs_pos, hεs_le1, fun _ W _ J_I P_I hpart ε_in hε0 hε_le hreg ↦ ?_⟩
      exact hmain hpart hε0 hε_le
        (fun j hj ↦ ⟨inf'_le (fun u ↦ 1 / (a_c u : ℝ)) hj,
          (div_le_one (Nat.cast_pos.mpr (ha_c j hj))).mpr (by exact_mod_cast ha_c j hj)⟩)
        hreg
    · exact ⟨1, zero_lt_one, le_rfl, fun h ↦ (ha_c h).elim⟩
  choose ε_slice hε_slice using hex_slice_cnt
  let δF : ℕ → (ℕ → ℕ) → ℝ := fun _ a ↦
    min (δ_low (canonComplexity k a)) (ε_slice (canonComplexity k a))
  have hδF_valid : ∀ j ∈ Icc 2 (k - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) →
      0 < δF j a ∧ δF j a ≤ 1 := by
    intro j _ a ha
    have hac : ∀ u ∈ Icc 2 (k - 1), 1 ≤ canonComplexity k a u :=
      fun u _ ↦ one_le_canonComplexity ha u
    exact ⟨lt_min (hδ_low _ hac).1 (hε_slice _).1,
      (min_le_right _ _).trans (hε_slice _).2.1⟩
  let r_fn : (ℕ → ℕ) → ℕ := fun a ↦ r_sched (canonComplexity k a)
  have hr_valid : ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) → 1 ≤ r_fn a := by
    intro a ha
    exact hr_sched _ fun u _ ↦ one_le_canonComplexity ha u
  obtain ⟨T₀, N₀_RSG, ht₀_T₀, hk_N₀_RSG, hrsg⟩ :=
    rodl_skokan_gowers_regularity.{u} (by omega : 2 ≤ k) hδk'_pos ht₀_pos δF hδF_valid r_fn hr_valid
  let M_min : ℕ := max 1 ((boundedComplexities k T₀).sup m_sched)
  let F_T : ℕ := T₀.factorial
  have hFT_pos : 1 ≤ F_T := Nat.factorial_pos T₀
  let N₀ : ℕ := max (N₀_RSG + F_T) (max (M_min * T₀ + F_T) (⌈(F_T : ℝ) / η_rem⌉₊ + F_T))
  refine ⟨N₀, T₀, hk_N₀_RSG.trans ((Nat.le_add_right _ _).trans (le_max_left _ _)),
    ht₀_pos.trans ht₀_T₀, ?_⟩
  intro V _ _ hN₀_V c
  set N : ℕ := Fintype.card V
  let N' : ℕ := (N / F_T) * F_T
  have hN'_le_N : N' ≤ N := Nat.div_mul_le_self N F_T
  have hN_lt_add : N < N' + F_T := by
    have hdiv := Nat.div_add_mod N F_T
    have hmod : N % F_T < F_T := Nat.mod_lt N hFT_pos
    dsimp [N']
    rw [mul_comm (N / F_T) F_T]
    omega
  have hN'_ge_RSG : N₀_RSG ≤ N' := by
    have h1 : N₀_RSG + F_T ≤ N := (le_max_left _ _).trans hN₀_V
    omega
  have hN'_ge_M : M_min * T₀ ≤ N' := by
    have h1 : M_min * T₀ + F_T ≤ N :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hN₀_V
    omega
  have hN'_cov : (1 - η_rem) * (N : ℝ) ≤ (N' : ℝ) := by
    have h1 : ⌈(F_T : ℝ) / η_rem⌉₊ ≤ N :=
      (Nat.le_add_right _ F_T).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans hN₀_V)
    have h2 : (F_T : ℝ) / η_rem ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 : (F_T : ℝ) ≤ (N : ℝ) * η_rem := (div_le_iff₀ hη_rem).mp h2
    have h4 : (N : ℝ) ≤ (N' : ℝ) + (F_T : ℝ) := by exact_mod_cast hN_lt_add.le
    linarith
  obtain ⟨V', _, hV'_card⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (by rwa [card_univ] : N' ≤ #(univ : Finset V))
  let W := {v : V // v ∈ V'}
  let emb : W ↪ V := Function.Embedding.subtype (· ∈ V')
  have hcard_W : Fintype.card W = N' := by rw [Fintype.card_coe, hV'_card]
  let c' : Finset W → Bool := fun e ↦ c (e.image emb)
  let H_red : UniformHypergraph k W := (complete k W).colorClass c' false
  obtain ⟨a_raw, P₁, cell, hFam, ht₀_a1, ha_le_T₀, hcell_reg, hirreg_le⟩ :=
    admitsRegularPolyadicPartition_iff.mp (hrsg W H_red (hcard_W ▸ hN'_ge_RSG))
  obtain ⟨_, ha_ge1, hEq_P₁, hparts_eq_a1, _⟩ := isPolyadicPartitionFamily_iff.mp hFam
  set t : ℕ := a_raw 1
  have ht_ge_t₀ : t₀ ≤ t := ht₀_a1
  have ht_le_T₀ : t ≤ T₀ := ha_le_T₀ 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have ht_dvd_FT : t ∣ F_T := Nat.dvd_factorial (by omega) ht_le_T₀
  have ht_dvd_N' : t ∣ N' := dvd_trans ht_dvd_FT (dvd_mul_left F_T (N / F_T))
  set m : ℕ := N' / t
  have htm_eq : t * m = N' := Nat.mul_div_cancel' ht_dvd_N'
  let a' : ℕ → ℕ := canonComplexity k a_raw
  have ha'_ge1 : ∀ j ∈ Icc 2 (k - 1), 1 ≤ a' j :=
    fun j _ ↦ one_le_canonComplexity ha_ge1 j
  have ha'_eq_raw : ∀ j ∈ Icc 2 (k - 1), a' j = a_raw j := by
    intro j hj
    dsimp [a', canonComplexity]
    simp only [hj, ↓reduceIte]
  have hm_ge_sched : m_sched a' ≤ m := by
    have hmem_b : a' ∈ boundedComplexities k T₀ :=
      canonComplexity_mem_boundedComplexities ha_ge1 ha_le_T₀
    have hle_M : m_sched a' ≤ M_min := (le_sup hmem_b).trans (le_max_right 1 _)
    have hMt_le : M_min * t ≤ t * m := by
      rw [htm_eq]
      exact (Nat.mul_le_mul_left M_min ht_le_T₀).trans hN'_ge_M
    have hM_le_m : M_min ≤ m := by
      rw [mul_comm t m] at hMt_le
      exact Nat.le_of_mul_le_mul_right hMt_le (by omega : 0 < t)
    exact hle_M.trans hM_le_m
  have hm_ge1 : 1 ≤ m := by
    have h1 : 1 ≤ M_min := le_max_left 1 _
    have hMt_le : M_min * t ≤ m * t := by
      rw [mul_comm m t, htm_eq]
      exact (Nat.mul_le_mul_left M_min ht_le_T₀).trans hN'_ge_M
    exact h1.trans (Nat.le_of_mul_le_mul_right hMt_le (by omega : 0 < t))
  let eParts : Fin t ≃ P₁.parts :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hparts_eq_a1])).symm
  let P_W : Fin t → Finset W := fun i ↦ (eParts i).1
  have hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts := fun i ↦ (eParts i).2
  have hPW_inj : Function.Injective P_W := fun _ _ hEq ↦ eParts.injective (Subtype.ext hEq)
  have hPW_disj : Pairwise fun i i' : Fin t ↦ Disjoint (P_W i) (P_W i') :=
    fun i i' hne ↦ P₁.disjoint (hPW_mem i) (hPW_mem i') (fun h ↦ hne (hPW_inj h))
  have hPW_bi : univ.biUnion P_W = (univ : Finset W) := by
    ext w
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    obtain ⟨A, hA, hwA⟩ := P₁.exists_mem (mem_univ w)
    exact ⟨eParts.symm ⟨A, hA⟩, by simpa [P_W] using hwA⟩
  have hPW_card : ∀ i : Fin t, #(P_W i) = m := by
    intro i
    have h1 := card_part_eq_div_of_dvd hEq_P₁ (by rwa [hparts_eq_a1, hcard_W]) (hPW_mem i)
    rwa [hcard_W, hparts_eq_a1] at h1
  set W_k : ℕ := ∏ j ∈ Icc 2 (k - 1), (a_raw j) ^ (k.choose j)
  have hWk_pos : 1 ≤ W_k := by
    refine one_le_prod fun j hj ↦ one_le_pow₀ ?_
    obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
    exact ha_ge1 j (mem_Icc.mpr ⟨by omega, hjk⟩)
  set M_Ω : ℕ := Fintype.card (CCSliceOmega k t a_raw)
  have hΩ_nonempty : Nonempty (CCSliceOmega k t a_raw) := by
    refine ⟨fun idx ↦ ⟨0, ?_⟩⟩
    obtain ⟨hj2, hjk⟩ := mem_Icc.mp idx.1.2
    exact ha_ge1 idx.1.1 (mem_Icc.mpr ⟨by omega, hjk⟩)
  have hMΩ_pos : 1 ≤ M_Ω := Fintype.card_pos
  have hcliques_lb : ∀ (ω : CCSliceOmega k t a_raw)
      (I : Finset (Fin t)), I ∈ (univ : Finset (Fin t)).powersetCard k →
      (1 / 2) * (m : ℝ) ^ k ≤
        (W_k : ℝ) * (#(polyadSupportedCliques P₁ k (ccSlicePolyad P_W cell ω (k - 2) I)) : ℝ) ∧
      (polyadSupportedCliques P₁ k (ccSlicePolyad P_W cell ω (k - 2) I)).Nonempty := by
    intro ω I hI
    have hIc : #I = k := (mem_powersetCard.mp hI).2
    let J_base := ccSliceBaseComplex hFam hPW_mem hPW_inj ω
    have hJb_part := isPartiteComplex_ccSliceBase hFam hPW_mem hPW_inj hPW_bi ω
    let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIc])).symm
    let πI : Fin k → Fin t := fun r ↦ (eI r).1
    let P_I : Fin k → Finset W := fun r ↦ P_W (πI r)
    have hinj_πI : Function.Injective πI := fun _ _ hEq ↦ eI.injective (Subtype.ext hEq)
    have hPI_disj : Pairwise fun r r' : Fin k ↦ Disjoint (P_I r) (P_I r') :=
      fun _ _ hne ↦ hPW_disj fun h ↦ hne (hinj_πI h)
    let J_I : HypergraphComplex (k - 1) W := subpartComplex J_base P_I
    have hJI_part : J_I.IsPartiteComplex P_I :=
      isPartiteComplex_subpartComplex hJb_part hPI_disj (fun _ ↦ Subset.rfl)
    have himg_univ : (univ : Finset (Fin k)).image πI = I := by
      ext x
      simp only [mem_image, mem_univ, true_and, πI]
      exact ⟨fun ⟨r, hEq⟩ ↦ hEq ▸ (eI r).2, fun hx ↦ ⟨eI.symm ⟨x, hx⟩, by simp⟩⟩
    have hJI_reg : ∀ j (hj : j ∈ Icc 2 (k - 1)),
        ∀ T (hT : T ∈ (univ : Finset (Fin k)).powersetCard j),
        J_I.IsPartitePolyadicRegular P_I T
          ((mem_powersetCard.mp hT).2.le.trans (mem_Icc.mp hj).2)
          (δF 2 a_raw) (1 / (a' j : ℝ)) 1 := by
      intro j hj T hT
      have hTc : #T = j := (mem_powersetCard.mp hT).2
      have hTimg_univ : T.image πI ∈ (univ : Finset (Fin t)).powersetCard j := by
        refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
        rw [card_image_of_injective T hinj_πI, hTc]
      have hTk1 : #T ≤ k - 1 := hTc.le.trans (mem_Icc.mp hj).2
      have hTimg_k1 : #(T.image πI) ≤ k - 1 := by
        rw [card_image_of_injective T hinj_πI]
        exact hTk1
      have hreg_b := isPartitePolyadicRegular_ccSliceBase hFam hcell_reg hPW_mem hPW_inj ω hj
        hTimg_univ hTimg_k1
      have hδF_eq : δF j a_raw = δF 2 a_raw := rfl
      rw [hδF_eq, ← ha'_eq_raw j hj] at hreg_b
      have hcl_eq : ∀ G' : Finset (Finset W),
          partiteCliques P_I T (G' ∩ (completePartite (k - 1) P_I).faces (#T - 1)
            ((Nat.sub_le #T 1).trans hTk1)) =
          partiteCliques P_W (T.image πI) (G'.filter (· ⊆ T.biUnion P_I)) := by
        intro G'
        have h1 : partiteCliques P_I T (G' ∩ (completePartite (k - 1) P_I).faces (#T - 1)
            ((Nat.sub_le #T 1).trans hTk1)) =
            partiteCliques P_I T (G'.filter (· ⊆ T.biUnion P_I)) := by
          ext e
          rw [mem_partiteCliques, mem_partiteCliques]
          refine and_congr_right fun hep ↦ and_congr_right fun hcross ↦ ?_
          constructor
          · intro hsub f hf
            exact mem_filter.mpr ⟨(mem_inter.mp (hsub hf)).1,
              (mem_powersetCard.mp hf).1.trans (mem_powersetCard.mp hep).1⟩
          · intro hsub f hf
            have hf_T : f ⊆ T.biUnion P_I :=
              (mem_powersetCard.mp hf).1.trans (mem_powersetCard.mp hep).1
            refine mem_inter.mpr ⟨(mem_filter.mp (hsub hf)).1, ?_⟩
            refine (mem_faces_completePartite (k - 1) P_I (#T - 1) _).mpr
              ⟨mem_powersetCard.mpr ⟨hf_T.trans (biUnion_subset_biUnion_of_subset_left P_I
                (subset_univ T)), (mem_powersetCard.mp hf).2⟩, fun r ↦ ?_⟩
            by_cases hrT : r ∈ T
            · calc #(f ∩ P_I r) ≤ #(e ∩ P_I r) :=
                    card_le_card (inter_subset_inter (mem_powersetCard.mp hf).1 Subset.rfl)
                _ = 1 := hcross r hrT
            · have hdisj_f : Disjoint f (P_I r) := by
                refine Finset.disjoint_left.mpr fun w hwf hwPr ↦ ?_
                rcases mem_biUnion.mp (hf_T hwf) with ⟨r', hr'T, hwPr'⟩
                have hne_r : r' ≠ r := fun hEq ↦ hrT (by rwa [← hEq])
                exact Finset.disjoint_left.mp (hPI_disj hne_r) hwPr' hwPr
              rw [disjoint_iff_inter_eq_empty.mp hdisj_f, card_empty]
              omega
        rw [h1]
        have hcard_Timg : #(T.image πI) = #T := card_image_of_injective T hinj_πI
        ext e
        rw [mem_partiteCliques, mem_partiteCliques, hcard_Timg]
        have hbi_TI : T.biUnion P_I = (T.image πI).biUnion P_W :=
          biUnion_comp_image T πI P_W
        rw [hbi_TI]
        refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
        constructor
        · intro h i hi
          rcases mem_image.mp hi with ⟨r, hr, rfl⟩
          exact h r hr
        · intro h r hr
          exact h (πI r) (mem_image_of_mem πI hr)
      rw [isPartitePolyadicRegular_iff] at hreg_b ⊢
      intro Qtup hQtup hUpos hUge
      let Qtup' : Fin 1 → Finset (Finset W) := fun s ↦ (Qtup s).filter (· ⊆ T.biUnion P_I)
      have hQtup'_sub : ∀ s, Qtup' s ⊆ J_base.faces (#(T.image πI) - 1)
          ((Nat.sub_le _ 1).trans hTimg_k1) := by
        intro s f hf
        have hf1 := (mem_inter.mp (hQtup s (mem_filter.mp hf).1)).1
        rwa [PolyadicCounting.faces_eq_of_eq J_base (hb := (Nat.sub_le #T 1).trans hTk1)
          (by rw [card_image_of_injective T hinj_πI] : #(T.image πI) - 1 = #T - 1)]
      have hU_eq : (univ.biUnion fun s ↦ partiteCliques P_I T (Qtup s)) =
          (univ.biUnion fun s ↦ partiteCliques P_W (T.image πI) (Qtup' s)) := by
        refine biUnion_congr rfl fun s _ ↦ ?_
        have hsub_comp : Qtup s = Qtup s ∩ (completePartite (k - 1) P_I).faces (#T - 1)
            ((Nat.sub_le #T 1).trans hTk1) :=
          (inter_eq_left.mpr fun f hf ↦ (mem_inter.mp (hQtup s hf)).2).symm
        rw [hsub_comp, hcl_eq (Qtup s)]
      have hK_eq : J_I.partiteSupportedCliques P_I T hTk1 =
          J_base.partiteSupportedCliques P_W (T.image πI) hTimg_k1 := by
        have h1 : J_I.partiteSupportedCliques P_I T hTk1 =
            partiteCliques P_I T (J_base.faces (#T - 1) ((Nat.sub_le #T 1).trans hTk1) ∩
              (completePartite (k - 1) P_I).faces (#T - 1) ((Nat.sub_le #T 1).trans hTk1)) := by
          ext e
          rw [mem_partiteSupportedCliques, mem_partiteCliques]
          rfl
        rw [h1, hcl_eq]
        ext e
        rw [mem_partiteCliques, mem_partiteSupportedCliques]
        have hcard_Timg : #(T.image πI) = #T := card_image_of_injective T hinj_πI
        have hsub_Timg : #(T.image πI) - 1 = #T - 1 := congrArg (· - 1) hcard_Timg
        refine and_congr_right fun hep ↦ and_congr_right fun _ ↦ ?_
        constructor
        · intro hsub f hf
          have hf1 := (mem_filter.mp (hsub hf)).1
          rwa [PolyadicCounting.faces_eq_of_eq J_base (hb := (Nat.sub_le _ 1).trans hTimg_k1)
            hsub_Timg.symm] at hf1
        · intro hsub f hf
          have hf_e : f ⊆ (T.image πI).biUnion P_W :=
            (mem_powersetCard.mp hf).1.trans (mem_powersetCard.mp hep).1
          have hf_TI : f ⊆ T.biUnion P_I := by
            intro w hw
            rcases mem_biUnion.mp (hf_e hw) with ⟨_, hmem, hwP⟩
            rcases mem_image.mp hmem with ⟨r, hrT, rfl⟩
            exact mem_biUnion.mpr ⟨r, hrT, hwP⟩
          have hfJ := hsub hf
          rw [PolyadicCounting.faces_eq_of_eq J_base (hb := (Nat.sub_le _ 1).trans hTimg_k1)
            hsub_Timg.symm]
          exact mem_filter.mpr ⟨hfJ, hf_TI⟩
      have hnum_eq : J_I.faces #T hTk1 ∩ (univ.biUnion fun s ↦ partiteCliques P_I T (Qtup s)) =
          J_base.faces #(T.image πI) hTimg_k1 ∩
            (univ.biUnion fun s ↦ partiteCliques P_W (T.image πI) (Qtup' s)) := by
        have hcard_Timg : #(T.image πI) = #T := card_image_of_injective T hinj_πI
        rw [← hU_eq, PolyadicCounting.faces_eq_of_eq J_base (hb := hTk1) hcard_Timg]
        ext e
        simp only [J_I, faces_subpartComplex, mem_inter, mem_biUnion, mem_univ, true_and]
        refine ⟨fun ⟨⟨heJ, _⟩, hex⟩ ↦ ⟨heJ, hex⟩, fun ⟨heJ, ⟨s, hes⟩⟩ ↦ ⟨⟨heJ, ?_⟩, ⟨s, hes⟩⟩⟩
        rcases mem_partiteCliques.mp hes with ⟨hep, hcross, _⟩
        refine (mem_faces_completePartite (k - 1) P_I #T hTk1).mpr
          ⟨mem_powersetCard.mpr ⟨(mem_powersetCard.mp hep).1.trans
            (biUnion_subset_biUnion_of_subset_left P_I (subset_univ T)),
            (mem_powersetCard.mp hep).2⟩, fun r ↦ ?_⟩
        by_cases hrT : r ∈ T
        · exact (hcross r hrT).le
        · have hdisj_e : Disjoint e (P_I r) := by
            refine Finset.disjoint_left.mpr fun w hwe hwPr ↦ ?_
            rcases mem_biUnion.mp ((mem_powersetCard.mp hep).1 hwe) with ⟨r', hr'T, hwPr'⟩
            have hne_r : r' ≠ r := fun hEq ↦ hrT (by rwa [← hEq])
            exact Finset.disjoint_left.mp (hPI_disj hne_r) hwPr' hwPr
          rw [disjoint_iff_inter_eq_empty.mp hdisj_e, card_empty]
          omega
      rw [hnum_eq, hU_eq]
      rw [hK_eq, hU_eq] at hUge
      exact hreg_b Qtup' hQtup'_sub (hU_eq ▸ hUpos) hUge
    have hsimp_eq : J_I.simplexCliques P_I =
        polyadSupportedCliques P₁ k (ccSlicePolyad P_W cell ω (k - 2) I) := by
      have h1 : J_I.simplexCliques P_I = partiteCliques P_I univ (J_I.faces (k - 1) le_rfl) := by
        cases k with
        | zero => omega
        | succ k₀ => exact simplexCliques_eq_partiteCliques_univ J_I P_I
      have h2 : partiteCliques P_W I (J_base.faces (k - 1) le_rfl) =
          polyadSupportedCliques P₁ k (ccSlicePolyad P_W cell ω (k - 2) I) := by
        dsimp only [J_base]
        rw [partiteCliques_ccSliceBase_eq hFam hPW_mem hPW_inj ω (by omega) le_rfl hI Subset.rfl,
          inter_eq_right.mpr
            (ccSlicePolyad_subset_baseFaces hFam hPW_mem hPW_inj ω (by omega) le_rfl I)]
      rw [h1, ← h2]
      ext e
      rw [mem_partiteCliques, mem_partiteCliques]
      have hbi_eq : (univ : Finset (Fin k)).biUnion P_I = I.biUnion P_W := by
        rw [← himg_univ]
        exact biUnion_comp_image univ πI P_W
      rw [card_univ, Fintype.card_fin, hIc, hbi_eq]
      have hcross_iff : (∀ r ∈ (univ : Finset (Fin k)), #(e ∩ P_I r) = 1) ↔
          (∀ i ∈ I, #(e ∩ P_W i) = 1) := by
        constructor
        · intro h i hi
          rw [← himg_univ] at hi
          rcases mem_image.mp hi with ⟨r, _, rfl⟩
          exact h r (mem_univ r)
        · intro h r _
          exact h (πI r) (himg_univ ▸ mem_image_of_mem πI (mem_univ r))
      refine and_congr_right fun hep ↦ ?_
      constructor
      · rintro ⟨hcross, hsub⟩
        exact ⟨hcross_iff.mp hcross, fun f hf ↦ (mem_inter.mp (hsub hf)).1⟩
      · rintro ⟨hcross, hsub⟩
        have hcross' := hcross_iff.mpr hcross
        refine ⟨hcross', fun f hf ↦ mem_inter.mpr ⟨hsub hf, ?_⟩⟩
        refine (mem_faces_completePartite (k - 1) P_I (k - 1) le_rfl).mpr
          ⟨mem_powersetCard.mpr ⟨hbi_eq ▸ (mem_powersetCard.mp hf).1.trans
            (mem_powersetCard.mp hep).1, (mem_powersetCard.mp hf).2⟩, fun r ↦ ?_⟩
        calc #(f ∩ P_I r) ≤ #(e ∩ P_I r) :=
              card_le_card (inter_subset_inter (mem_powersetCard.mp hf).1 Subset.rfl)
          _ = 1 := hcross' r (mem_univ r)
    have hδF2_pos : 0 < δF 2 a_raw := (hδF_valid 2 (mem_Icc.mpr ⟨le_rfl, by omega⟩) a_raw ha_ge1).1
    have hδF2_le : δF 2 a_raw ≤ ε_slice a' := min_le_right _ _
    have hcnt := (hε_slice a').2.2 ha'_ge1 hJI_part hδF2_pos.le hδF2_le hJI_reg
    have hprod_PI : (∏ r : Fin k, (#(P_I r) : ℝ)) = (m : ℝ) ^ k := by
      have hr_c : ∀ r : Fin k, (#(P_I r) : ℝ) = (m : ℝ) :=
        fun r ↦ by exact_mod_cast hPW_card (πI r)
      rw [prod_congr rfl fun r _ ↦ hr_c r, prod_const, card_univ, Fintype.card_fin]
    have hWk_r_pos : (0 : ℝ) < (W_k : ℝ) := Nat.cast_pos.mpr hWk_pos
    have hprod_inv : (∏ j ∈ Icc 2 (k - 1), (1 / (a' j : ℝ)) ^ (k.choose j)) = 1 / (W_k : ℝ) := by
      have hmul1 : (∏ j ∈ Icc 2 (k - 1), (1 / (a' j : ℝ)) ^ (k.choose j)) * (W_k : ℝ) = 1 := by
        dsimp only [W_k]
        rw [Nat.cast_prod, ← prod_mul_distrib]
        refine prod_eq_one fun j hj ↦ ?_
        obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
        have haj_pos : (0 : ℝ) < (a_raw j : ℝ) :=
          Nat.cast_pos.mpr (ha_ge1 j (mem_Icc.mpr ⟨by omega, hjk⟩))
        rw [ha'_eq_raw j hj, Nat.cast_pow, one_div_pow,
          one_div_mul_cancel (pow_ne_zero _ haj_pos.ne')]
      exact (eq_one_div_of_mul_eq_one_left hmul1)
    rw [hsimp_eq, hprod_PI, hprod_inv] at hcnt
    set K_c : ℕ := #(polyadSupportedCliques P₁ k (ccSlicePolyad P_W cell ω (k - 2) I))
    have hlb_div : (1 / 2) * ((m : ℝ) ^ k * (1 / (W_k : ℝ))) ≤ (K_c : ℝ) := by
      linarith [(abs_le.mp hcnt).1]
    have hmul_lb : (1 / 2) * (m : ℝ) ^ k ≤ (W_k : ℝ) * (K_c : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlb_div hWk_r_pos.le
      have hrew : (W_k : ℝ) * ((1 / 2) * ((m : ℝ) ^ k * (1 / (W_k : ℝ)))) =
          (1 / 2) * (m : ℝ) ^ k := by
        have hne : (W_k : ℝ) ≠ 0 := hWk_r_pos.ne'
        field_simp
      linarith
    have hKc_pos_r : (0 : ℝ) < (W_k : ℝ) * (K_c : ℝ) :=
      lt_of_lt_of_le (by positivity) hmul_lb
    have hKc_pos : 0 < K_c := by
      by_contra h0
      have hEq0 : K_c = 0 := by omega
      rw [hEq0, Nat.cast_zero, mul_zero] at hKc_pos_r
      exact lt_irrefl 0 hKc_pos_r
    exact ⟨hmul_lb, card_pos.mp hKc_pos⟩
  let BadI : CCSliceOmega k t a_raw → Finset (Finset (Fin t)) := fun ω ↦
    ((univ : Finset (Fin t)).powersetCard k).filter fun I ↦
      ¬ IsPolyadSelfRegular P₁ k δk' (r_fn a_raw) H_red.edges (ccSlicePolyad P_W cell ω (k - 2) I)
  let IrregP : Finset (Finset (Finset W)) :=
    (polyads P₁ cell a_raw (k - 1)).filter fun Phat ↦
      ¬ IsPolyadSelfRegular P₁ k δk' (r_fn a_raw) H_red.edges Phat
  have hirreg_card_eq : ∑ Phat ∈ IrregP, #(polyadSupportedCliques P₁ k Phat) =
      #(irregularPolyadCliques P₁ cell a_raw k δk' (r_fn a_raw) H_red.edges) := by
    have hdisj_poly := ((isPolyadicPartitionFamily_structure hFam k (by omega) le_rfl).1).1
    have hbi_irreg : IrregP.biUnion (polyadSupportedCliques P₁ k) =
        irregularPolyadCliques P₁ cell a_raw k δk' (r_fn a_raw) H_red.edges := by
      ext e
      rw [mem_biUnion, mem_irregularPolyadCliques]
      simp only [IrregP, mem_filter, and_assoc]
    rw [← hbi_irreg, card_biUnion]
    intro P₁h h₁ P₂h h₂ hne
    exact hdisj_poly P₁h (mem_filter.mp h₁).1 P₂h (mem_filter.mp h₂).1 hne
  let BadPairs := (univ : Finset (CCSliceOmega k t a_raw)).sigma BadI
  have hsum_nat_le :
      (∑ p ∈ BadPairs, W_k * #(polyadSupportedCliques P₁ k
        (ccSlicePolyad P_W cell p.1 (k - 2) p.2))) ≤
      M_Ω * #(irregularPolyadCliques P₁ cell a_raw k δk' (r_fn a_raw) H_red.edges) := by
    let mapP : (Σ _ : CCSliceOmega k t a_raw, Finset (Fin t)) → Finset (Finset W) :=
      fun p ↦ ccSlicePolyad P_W cell p.1 (k - 2) p.2
    have hk2_eq : (k - 2) + 2 = k := by omega
    have hmaps_to : ∀ p ∈ BadPairs, mapP p ∈ IrregP := by
      intro p hp
      rcases mem_sigma.mp hp with ⟨_, hpI⟩
      obtain ⟨hI_pow, hnot_reg⟩ := mem_filter.mp hpI
      have hpoly := (ccSlicePolyad_props hFam hPW_mem hPW_inj p.1 (k - 2) (by omega) p.2
        (hk2_eq.symm ▸ hI_pow)).1
      have hk1 : (k - 2) + 1 = k - 1 := by omega
      rw [hk1] at hpoly
      exact mem_filter.mpr ⟨hpoly, hnot_reg⟩
    rw [← sum_fiberwise_of_maps_to hmaps_to, ← hirreg_card_eq, mul_sum]
    refine sum_le_sum fun Phat hPhat ↦ ?_
    by_cases hne_P : (polyadSupportedCliques P₁ k Phat).Nonempty
    · by_cases hne_fib : (BadPairs.filter (fun p ↦ mapP p = Phat)).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne_fib
        have hp₀_bad : p₀ ∈ BadPairs := (mem_filter.mp hp₀).1
        have hp₀_eq : ccSlicePolyad P_W cell p₀.1 (k - 2) p₀.2 = Phat := (mem_filter.mp hp₀).2
        have hI₀ : p₀.2 ∈ (univ : Finset (Fin t)).powersetCard k :=
          (mem_filter.mp (mem_sigma.mp hp₀_bad).2).1
        have hsame_I : ∀ p ∈ BadPairs.filter (fun p ↦ mapP p = Phat), p.2 = p₀.2 := by
          intro p hp
          have hp_bad : p ∈ BadPairs := (mem_filter.mp hp).1
          have hp_eq : ccSlicePolyad P_W cell p.1 (k - 2) p.2 = Phat := (mem_filter.mp hp).2
          have hIp : p.2 ∈ (univ : Finset (Fin t)).powersetCard k :=
            (mem_filter.mp (mem_sigma.mp hp_bad).2).1
          obtain ⟨e₀, he₀⟩ := hne_P
          have hsub_p := (ccSlicePolyad_props hFam hPW_mem hPW_inj p.1 (k - 2) (by omega) p.2
            (hk2_eq.symm ▸ hIp)).2.1
          have hsub_0 := (ccSlicePolyad_props hFam hPW_mem hPW_inj p₀.1 (k - 2) (by omega) p₀.2
            (hk2_eq.symm ▸ hI₀)).2.1
          rw [hk2_eq, hp_eq] at hsub_p
          rw [hk2_eq, hp₀_eq] at hsub_0
          have hsub1 : p.2.image P_W ⊆ P₁.parts := by
            intro A hA
            rcases mem_image.mp hA with ⟨i, _, rfl⟩
            exact hPW_mem i
          have hsub2 : p₀.2.image P_W ⊆ P₁.parts := by
            intro A hA
            rcases mem_image.mp hA with ⟨i, _, rfl⟩
            exact hPW_mem i
          have himg_eq : p.2.image P_W = p₀.2.image P_W := by
            by_contra hne_im
            exact Finset.disjoint_left.mp
              (partCrossEdges_disjoint hsub1 hsub2 hne_im k)
              (hsub_p he₀) (hsub_0 he₀)
          ext i
          have h1 : P_W i ∈ p.2.image P_W ↔ P_W i ∈ p₀.2.image P_W := by rw [himg_eq]
          simpa only [mem_image, hPW_inj.eq_iff, exists_eq_right] using h1
        have hfib_card_le : #(BadPairs.filter (fun p ↦ mapP p = Phat)) ≤
            #(univ.filter fun ω : CCSliceOmega k t a_raw ↦
              ccSlicePolyad P_W cell ω (k - 2) p₀.2 = Phat) := by
          refine card_le_card_of_injOn (fun p ↦ p.1) (fun p hp ↦ ?_) (fun p₁ h₁ p₂ h₂ hEq ↦ ?_)
          · have hp_f : p ∈ BadPairs.filter (fun p ↦ mapP p = Phat) := mem_coe.mp hp
            refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ p.1, ?_⟩)
            rw [← hsame_I p hp_f]
            exact (mem_filter.mp hp_f).2
          · exact Sigma.ext hEq
              (heq_of_eq ((hsame_I p₁ (mem_coe.mp h₁)).trans (hsame_I p₂ (mem_coe.mp h₂)).symm))
        have hcongr_sum : ∑ p ∈ BadPairs.filter (fun p ↦ mapP p = Phat),
            W_k * #(polyadSupportedCliques P₁ k (mapP p)) =
            #(BadPairs.filter (fun p ↦ mapP p = Phat)) *
              (W_k * #(polyadSupportedCliques P₁ k Phat)) := by
          rw [sum_congr rfl fun p hp ↦ by
            have hpeq : mapP p = Phat := (mem_filter.mp hp).2
            rw [hpeq], sum_const, smul_eq_mul]
        rw [hcongr_sum]
        have hmul_W := card_fiber_slicePolyad_mul_le hk hFam hPW_mem hPW_inj hI₀ hne_P
        calc #(BadPairs.filter (fun p ↦ mapP p = Phat)) *
              (W_k * #(polyadSupportedCliques P₁ k Phat))
            = (W_k * #(BadPairs.filter (fun p ↦ mapP p = Phat))) *
                #(polyadSupportedCliques P₁ k Phat) := by ring
          _ ≤ (W_k * #(univ.filter fun ω : CCSliceOmega k t a_raw ↦
                ccSlicePolyad P_W cell ω (k - 2) p₀.2 = Phat)) *
                #(polyadSupportedCliques P₁ k Phat) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left W_k hfib_card_le)
          _ ≤ M_Ω * #(polyadSupportedCliques P₁ k Phat) :=
              Nat.mul_le_mul_right _ hmul_W
      · rw [not_nonempty_iff_eq_empty.mp hne_fib, sum_empty]
        exact Nat.zero_le _
    · have h0 : #(polyadSupportedCliques P₁ k Phat) = 0 :=
        card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne_P)
      rw [sum_congr rfl fun p hp ↦ by
        have hpeq : ccSlicePolyad P_W cell p.1 (k - 2) p.2 = Phat := (mem_filter.mp hp).2
        rw [hpeq, h0, mul_zero], sum_const_zero, h0, mul_zero]
  obtain ⟨ω₀, _, hω₀_min⟩ := exists_min_image (univ : Finset (CCSliceOmega k t a_raw))
    (fun ω ↦ #(BadI ω)) ⟨Classical.arbitrary _, mem_univ _⟩
  have hBad_ω₀_le : (#(BadI ω₀) : ℝ) ≤ ξ * (t.choose k : ℝ) := by
    have hbp_card : #BadPairs = ∑ ω : CCSliceOmega k t a_raw, #(BadI ω) := card_sigma _ _
    have hmin_sum : M_Ω * #(BadI ω₀) ≤ #BadPairs := by
      rw [hbp_card, show M_Ω = #(univ : Finset (CCSliceOmega k t a_raw)) from card_univ.symm]
      calc #(univ : Finset (CCSliceOmega k t a_raw)) * #(BadI ω₀)
          = ∑ _ω : CCSliceOmega k t a_raw, #(BadI ω₀) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ ω : CCSliceOmega k t a_raw, #(BadI ω) := sum_le_sum fun ω hω ↦ hω₀_min ω hω
    have hlb_sum : (#BadPairs : ℝ) * ((1 / 2) * (m : ℝ) ^ k) ≤
        ((∑ p ∈ BadPairs, W_k * #(polyadSupportedCliques P₁ k
          (ccSlicePolyad P_W cell p.1 (k - 2) p.2)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc (#BadPairs : ℝ) * ((1 / 2) * (m : ℝ) ^ k)
          = ∑ _p ∈ BadPairs, (1 / 2) * (m : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ BadPairs, ((W_k * #(polyadSupportedCliques P₁ k
              (ccSlicePolyad P_W cell p.1 (k - 2) p.2)) : ℕ) : ℝ) := by
            refine sum_le_sum fun p hp ↦ ?_
            rw [Nat.cast_mul]
            exact (hcliques_lb p.1 p.2 (mem_filter.mp (mem_sigma.mp hp).2).1).1
    have hub_sum : ((∑ p ∈ BadPairs, W_k * #(polyadSupportedCliques P₁ k
          (ccSlicePolyad P_W cell p.1 (k - 2) p.2)) : ℕ) : ℝ) ≤
        (M_Ω : ℝ) * (δk' * ((t * m).choose k : ℝ)) := by
      have h1 : ((∑ p ∈ BadPairs, W_k * #(polyadSupportedCliques P₁ k
            (ccSlicePolyad P_W cell p.1 (k - 2) p.2)) : ℕ) : ℝ) ≤
          (M_Ω : ℝ) *
            (#(irregularPolyadCliques P₁ cell a_raw k δk' (r_fn a_raw) H_red.edges) : ℝ) :=
        by exact_mod_cast hsum_nat_le
      rw [hcard_W, ← htm_eq] at hirreg_le
      exact h1.trans (mul_le_mul_of_nonneg_left hirreg_le (Nat.cast_nonneg M_Ω))
    have hMΩ_r_pos : (0 : ℝ) < (M_Ω : ℝ) := Nat.cast_pos.mpr hMΩ_pos
    have hω₀_mk : (#(BadI ω₀) : ℝ) * ((1 / 2) * (m : ℝ) ^ k) ≤
        δk' * ((t * m).choose k : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hMΩ_r_pos
      have hmin_r : (M_Ω : ℝ) * (#(BadI ω₀) : ℝ) ≤ (#BadPairs : ℝ) := by exact_mod_cast hmin_sum
      calc (M_Ω : ℝ) * ((#(BadI ω₀) : ℝ) * ((1 / 2) * (m : ℝ) ^ k))
          = ((M_Ω : ℝ) * (#(BadI ω₀) : ℝ)) * ((1 / 2) * (m : ℝ) ^ k) := by ring
        _ ≤ (#BadPairs : ℝ) * ((1 / 2) * (m : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right hmin_r (by positivity)
        _ ≤ (M_Ω : ℝ) * (δk' * ((t * m).choose k : ℝ)) := hlb_sum.trans hub_sum
    have htm_choose : ((t * m).choose k : ℝ) ≤
        ((2 ^ k : ℝ) * (t.choose k : ℝ)) * (m : ℝ) ^ k := by
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h1_nat : k.factorial * (t * m).choose k ≤ t ^ k * m ^ k := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, ← mul_pow]
        exact Nat.descFactorial_le_pow (t * m) k
      have h1_r : (k.factorial : ℝ) * ((t * m).choose k : ℝ) ≤ (t : ℝ) ^ k * (m : ℝ) ^ k := by
        exact_mod_cast h1_nat
      have ht_2k : 2 * k ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht_ge_t₀
      have h2 := choose_ge_pow_div_factorial ht_2k
      have h2' : (t : ℝ) ^ k ≤ (2 ^ k : ℝ) * (k.factorial : ℝ) * (t.choose k : ℝ) := by
        rw [div_pow, div_le_iff₀ hfac_pos] at h2
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hmul := (div_le_iff₀ hpow_pos).mp h2
        linarith
      refine le_of_mul_le_mul_left ?_ hfac_pos
      calc (k.factorial : ℝ) * ((t * m).choose k : ℝ)
          ≤ (t : ℝ) ^ k * (m : ℝ) ^ k := h1_r
        _ ≤ ((2 ^ k : ℝ) * (k.factorial : ℝ) * (t.choose k : ℝ)) * (m : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right h2' (by positivity)
        _ = (k.factorial : ℝ) * (((2 ^ k : ℝ) * (t.choose k : ℝ)) * (m : ℝ) ^ k) := by ring
    have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hm_ge1) k
    have hBad_le_δ : (#(BadI ω₀) : ℝ) ≤ ((2 : ℝ) ^ (k + 1) * δk') * (t.choose k : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hmk_pos
      have hstep := hω₀_mk.trans (mul_le_mul_of_nonneg_left htm_choose hδk'_pos.le)
      have hrew : ((2 : ℝ) ^ (k + 1) * δk') * (t.choose k : ℝ) * (m : ℝ) ^ k =
          2 * (δk' * (((2 ^ k : ℝ) * (t.choose k : ℝ)) * (m : ℝ) ^ k)) := by
        rw [pow_succ]
        ring
      linarith
    exact hBad_le_δ.trans (mul_le_mul_of_nonneg_right hδk'_le_ξ (Nat.cast_nonneg _))
  let R₀ : UniformHypergraph k (Fin t) :=
    { edges := (univ : Finset (Fin t)).powersetCard k \ BadI ω₀
      edge_card := fun I hI ↦ (mem_powersetCard.mp (mem_sdiff.mp hI).1).2 }
  have hR₀_sdiff : (#((univ : Finset (Fin t)).powersetCard k \ R₀.edges) : ℝ) ≤
      ξ * (t.choose k : ℝ) := by
    have hsdiff_eq : (univ : Finset (Fin t)).powersetCard k \ R₀.edges = BadI ω₀ :=
      Finset.sdiff_sdiff_eq_self (filter_subset _ _)
    rw [hsdiff_eq]
    exact hBad_ω₀_le
  obtain ⟨R, hR_sub_R₀, hR_dense⟩ := hclean t ((le_max_right _ _).trans ht_ge_t₀) R₀ hR₀_sdiff
  have hex_maj : ∀ I : Finset (Fin t), ∃ (b : Bool) (d : ℝ),
      (I ∈ R.edges →
        1 / 2 ≤ d ∧ d ≤ 1 ∧
          IsPolyadRegular P₁ k δk' d (r_fn a_raw) (((complete k W).colorClass c' b).edges)
            (ccSlicePolyad P_W cell ω₀ (k - 2) I)) := by
    intro I
    by_cases hIR : I ∈ R.edges
    · have hIR₀ : I ∈ R₀.edges := hR_sub_R₀ hIR
      obtain ⟨hI_pow, hnot_bad⟩ := mem_sdiff.mp hIR₀
      have hself_I : IsPolyadSelfRegular P₁ k δk' (r_fn a_raw) H_red.edges
          (ccSlicePolyad P_W cell ω₀ (k - 2) I) := by
        by_contra hnr
        exact hnot_bad (mem_filter.mpr ⟨hI_pow, hnr⟩)
      obtain ⟨b, d, hd1, hd2, hreg_d⟩ := exists_majorityColor_polyadRegular P₁ c'
        (hcliques_lb ω₀ I hI_pow).2 hself_I
      exact ⟨b, d, fun _ ↦ ⟨hd1, hd2, hreg_d⟩⟩
    · exact ⟨false, 1, fun h ↦ (hIR h).elim⟩
  choose col_R dke hmaj_spec using hex_maj
  let J_W : Bool → HypergraphComplex k W :=
    fun b ↦ ccExtendSliceComplex hk hFam hPW_mem hPW_inj ω₀ c' b
  let J_V : Bool → HypergraphComplex k V := fun b ↦ ccImageComplex (J_W b) emb
  let P_V : Fin t → Finset V := fun i ↦ (P_W i).image emb
  refine ⟨t, m, a', P_V, R, col_R, J_V, dke, ?_, ht_le_T₀, hm_ge1, hm_ge_sched, ha'_ge1, ?_, ?_,
    ?_, hR_dense, ?_, ?_, ?_⟩
  · have ht_2k : 2 * k ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht_ge_t₀
    have ht_m : t_min ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht_ge_t₀
    exact max_le (by omega) ht_m
  · intro i i' hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases mem_image.mp hv1 with ⟨w1, hw1, rfl⟩
    rcases mem_image.mp hv2 with ⟨w2, hw2, hEq⟩
    exact Finset.disjoint_left.mp (hPW_disj hne) hw1 (emb.injective hEq ▸ hw2)
  · intro i
    rw [card_image_of_injective _ emb.injective, hPW_card i]
  · rw [← Nat.cast_mul, htm_eq]
    exact hN'_cov
  · intro b
    have hJW_part : (J_W b).IsPartiteComplex P_W := by
      have hJb_p := isPartiteComplex_ccSliceBase hFam hPW_mem hPW_inj hPW_bi ω₀
      obtain ⟨hd, hf, h1⟩ := isPartiteComplex_iff.mp hJb_p
      refine isPartiteComplex_iff.mpr ⟨hd, fun j hj f hff ↦ ?_, fun hk1 ↦ ?_⟩
      · dsimp [J_W, faces_ccExtendSliceComplex] at hff
        split_ifs at hff with hlt
        · exact hf j hlt f hff
        · have hcr := (mem_inter.mp (mem_filter.mp hff).1).2
          exact ⟨hPW_bi.symm ▸ subset_univ f,
            fun i ↦ (mem_crossEdges.mp hcr).2 (P_W i) (hPW_mem i)⟩
      · dsimp [J_W, faces_ccExtendSliceComplex]
        have h1_lt : 1 ≤ k - 1 := by omega
        simp only [h1_lt, ↓reduceDIte]
        exact h1 h1_lt
    refine ⟨isPartiteComplex_ccImageComplex hJW_part emb, fun g hg ↦ ?_⟩
    rcases mem_image.mp hg with ⟨e, he, rfl⟩
    dsimp [J_W, faces_ccExtendSliceComplex] at he
    have hnot_lt : ¬ (k ≤ k - 1) := by omega
    simp only [hnot_lt, ↓reduceDIte] at he
    have he_col := (mem_inter.mp (mem_filter.mp he).1).1
    obtain ⟨he_comp, hc'_eq⟩ := mem_edges_colorClass_iff.mp he_col
    refine mem_edges_colorClass_iff.mpr ⟨mem_edges_complete.mpr ?_, hc'_eq⟩
    rw [card_image_of_injective e emb.injective, mem_edges_complete.mp he_comp]
  · intro b j hj S hSk hSc
    have hS_pow : S ∈ (univ : Finset (Fin t)).powersetCard j :=
      mem_powersetCard.mpr ⟨subset_univ S, hSc⟩
    have hSk1 : #S ≤ k - 1 := hSc.symm ▸ (mem_Icc.mp hj).2
    have hreg_base := isPartitePolyadicRegular_ccSliceBase hFam hcell_reg hPW_mem hPW_inj ω₀ hj
      hS_pow hSk1
    rw [← ha'_eq_raw j hj] at hreg_base
    have hδF_le_low : δF j a_raw ≤ δ_low a' := min_le_left _ _
    have hreg_JW : (J_W b).IsPartitePolyadicRegular P_W S hSk (δ_low a') (1 / (a' j : ℝ)) 1 := by
      have h1 : (J_W b).IsPartitePolyadicRegular P_W S hSk (δF j a_raw) (1 / (a' j : ℝ)) 1 := by
        rw [isPartitePolyadicRegular_iff] at hreg_base ⊢
        intro Qtup hQtup hUpos hUge
        have hlt_j : #S ≤ k - 1 := hSk1
        have hlt_j1 : #S - 1 ≤ k - 1 := by omega
        have hfaces_top : (J_W b).faces #S hSk =
            (ccSliceBaseComplex hFam hPW_mem hPW_inj ω₀).faces #S hSk1 := by
          dsimp [J_W, faces_ccExtendSliceComplex]
          simp only [hlt_j, ↓reduceDIte]
        have hfaces_bot : (J_W b).faces (#S - 1) ((Nat.sub_le #S 1).trans hSk) =
            (ccSliceBaseComplex hFam hPW_mem hPW_inj ω₀).faces (#S - 1)
              ((Nat.sub_le #S 1).trans hSk1) := by
          dsimp [J_W, faces_ccExtendSliceComplex]
          simp only [hlt_j1, ↓reduceDIte]
        have hK_eq : (J_W b).partiteSupportedCliques P_W S hSk =
            (ccSliceBaseComplex hFam hPW_mem hPW_inj ω₀).partiteSupportedCliques P_W S hSk1 := by
          ext e
          rw [mem_partiteSupportedCliques, mem_partiteSupportedCliques, hfaces_bot]
        rw [hfaces_top]
        rw [hK_eq] at hUge
        exact hreg_base Qtup (fun s ↦ hfaces_bot ▸ hQtup s) hUpos hUge
      exact PolyadicCounting.isPartitePolyadicRegular_mono_delta hδF_le_low h1
    exact isPartitePolyadicRegular_ccImageComplex hreg_JW emb
  · intro I hIk hIR
    obtain ⟨hd1, hd2, hreg_poly⟩ := (hmaj_spec I) hIR
    refine ⟨hd1, hd2, ?_⟩
    set b := col_R I
    have hIc : #I = k := R.edge_card I hIR
    have hI_pow : I ∈ (univ : Finset (Fin t)).powersetCard k :=
      mem_powersetCard.mpr ⟨subset_univ I, hIc⟩
    let J_base := ccSliceBaseComplex hFam hPW_mem hPW_inj ω₀
    let Phat_I := ccSlicePolyad P_W cell ω₀ (k - 2) I
    have hreg_JW : (J_W b).IsPartitePolyadicRegular P_W I hIk δk' (dke I) (r_sched a') := by
      rw [isPolyadRegular_iff] at hreg_poly
      rw [isPartitePolyadicRegular_iff]
      intro Qtup hQtup hUpos hUge
      have hfaces_bot : (J_W b).faces (#I - 1) ((Nat.sub_le #I 1).trans hIk) =
          J_base.faces (k - 1) le_rfl := by
        rw [PolyadicCounting.faces_eq_of_eq (J_W b) (hb := (Nat.sub_le k 1))
          (by rw [hIc] : #I - 1 = k - 1)]
        dsimp [J_W, J_base, faces_ccExtendSliceComplex]
        simp only [le_rfl, ↓reduceDIte]
      have hQtup_b : ∀ s, Qtup s ⊆ J_base.faces (k - 1) le_rfl :=
        fun s ↦ hfaces_bot ▸ hQtup s
      let Qtup_P : Fin (r_sched a') → Finset (Finset W) := fun s ↦ Qtup s ∩ Phat_I
      have hU_eq : (univ.biUnion fun s ↦ partiteCliques P_W I (Qtup s)) =
          (univ.biUnion fun s ↦ polyadSupportedCliques P₁ k (Qtup_P s)) :=
        biUnion_congr rfl fun s _ ↦
          partiteCliques_ccSliceBase_eq hFam hPW_mem hPW_inj ω₀ (by omega) le_rfl hI_pow (hQtup_b s)
      have hK_eq : (J_W b).partiteSupportedCliques P_W I hIk =
          polyadSupportedCliques P₁ k Phat_I := by
        have h1 : (J_W b).partiteSupportedCliques P_W I hIk =
            partiteCliques P_W I (J_base.faces (k - 1) le_rfl) := by
          ext e
          rw [mem_partiteSupportedCliques, mem_partiteCliques, hfaces_bot]
        rw [h1, partiteCliques_ccSliceBase_eq hFam hPW_mem hPW_inj ω₀ (by omega) le_rfl hI_pow
          Subset.rfl, inter_eq_right.mpr
          (ccSlicePolyad_subset_baseFaces hFam hPW_mem hPW_inj ω₀ (by omega) le_rfl I)]
      have hnum_eq : (J_W b).faces #I hIk ∩
            (univ.biUnion fun s ↦ partiteCliques P_W I (Qtup s)) =
          ((complete k W).colorClass c' b).edges ∩
            (univ.biUnion fun s ↦ polyadSupportedCliques P₁ k (Qtup_P s)) := by
        rw [PolyadicCounting.faces_eq_of_eq (J_W b) (hb := le_rfl) hIc, hU_eq]
        have hnot_lt : ¬ (k ≤ k - 1) := by omega
        have htop_f : (J_W b).faces k le_rfl =
            (((complete k W).colorClass c' b).edges ∩ crossEdges P₁ k).filter fun e ↦
              e.powersetCard (k - 1) ⊆ J_base.faces (k - 1) le_rfl := by
          dsimp [J_W, J_base, faces_ccExtendSliceComplex]
          simp only [hnot_lt, ↓reduceDIte]
        rw [htop_f]
        ext e
        simp only [mem_inter, mem_filter, mem_biUnion, mem_univ, true_and]
        refine ⟨fun ⟨⟨⟨hecol, _⟩, _⟩, hex⟩ ↦ ⟨hecol, hex⟩,
          fun ⟨hecol, ⟨s, hes⟩⟩ ↦ ⟨⟨⟨hecol, ?_⟩, ?_⟩, ⟨s, hes⟩⟩⟩
        · exact (mem_polyadSupportedCliques.mp hes).2
        · exact ((mem_supportedCliques.mp (mem_polyadSupportedCliques.mp hes).1).2).trans
            (inter_subset_left.trans (hQtup_b s))
      rw [hnum_eq, hU_eq]
      rw [hK_eq, hU_eq] at hUge
      exact hreg_poly Qtup_P (fun _ ↦ inter_subset_right) (hU_eq ▸ hUpos) hUge
    exact isPartitePolyadicRegular_ccImageComplex
      (PolyadicCounting.isPartitePolyadicRegular_mono_delta hδk'_le_δk hreg_JW) emb

end RegularSlice

end Combinatorics
