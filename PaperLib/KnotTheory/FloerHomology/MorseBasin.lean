/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.Index
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Derivative

/-!
# Morse Basin Decomposition and Minimal Saddle Target Points on Surfaces

Given a Morse function `f` on a compact connected smooth 2-manifold `S` with at least two critical
points of index `0` and an adapted pseudo-gradient `X`, this file locates a saddle `q` of minimal
critical value lying in the closures of two distinct index-0 basins, and produces arbitrarily small
cross-section points `(±r, s₁)` and `(∓r, s₂)` in `q`'s Morse chart lying in two distinct index-0
basins `W^s(m₁)` and `W^s(m₂)` (`m₁ ≠ m₂`).
-/

noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Morse chart coordinate helpers on 2-manifolds -/

private lemma finrank_E2 : finrank ℝ E2 = 2 :=
  finrank_euclideanSpace_fin

private lemma weight_eq_one_of_index_zero {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {m : S} (φ : MorseChart E2 f m)
    (h0 : manifoldMorseIndex (𝓡 2) f m = 0) (i : Fin (finrank ℝ E2)) :
    φ.weight i = 1 := by
  rcases φ.weight_eq_neg_one_or_eq_one i with hneg | hpos
  · exfalso
    have hmem : i ∈ {j | φ.weight j < 0} := by simp [hneg]
    have hcard : {j | φ.weight j < 0}.ncard = 0 := φ.ncard_weight_neg.trans h0
    have hempty : {j | φ.weight j < 0} = ∅ :=
      (Set.ncard_eq_zero (s := {j | φ.weight j < 0}) (Set.toFinite _)).1 hcard
    rw [hempty] at hmem
    exact hmem
  · exact hpos

private lemma weight_eq_neg_one_of_index_two {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p)
    (h2 : manifoldMorseIndex (𝓡 2) f p = 2) (i : Fin (finrank ℝ E2)) :
    φ.weight i = -1 := by
  rcases φ.weight_eq_neg_one_or_eq_one i with hneg | hpos
  · exact hneg
  · exfalso
    have hsub : {j | φ.weight j < 0} ⊆ ({i}ᶜ : Set (Fin (finrank ℝ E2))) := by
      intro j hj hji
      rw [mem_singleton_iff] at hji
      rw [hji] at hj
      change φ.weight i < 0 at hj
      linarith
    have hle : {j | φ.weight j < 0}.ncard ≤ ({i}ᶜ : Set (Fin (finrank ℝ E2))).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcompl : ({i}ᶜ : Set (Fin (finrank ℝ E2))).ncard + ({i} : Set _).ncard =
        (univ : Set (Fin (finrank ℝ E2))).ncard := by
      rw [← Set.ncard_union_eq disjoint_compl_left (Set.toFinite _) (Set.toFinite _),
        compl_union_self]
    have huniv : (univ : Set (Fin (finrank ℝ E2))).ncard = 2 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, finrank_E2]
    have hsing : ({i} : Set (Fin (finrank ℝ E2))).ncard = 1 := Set.ncard_singleton i
    have hneg_card : {j | φ.weight j < 0}.ncard = 2 := φ.ncard_weight_neg.trans h2
    omega

private lemma exists_saddle_axes {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {q : S} (φ : MorseChart E2 f q)
    (h1 : manifoldMorseIndex (𝓡 2) f q = 1) :
    ∃ i_u i_s : Fin (finrank ℝ E2), i_u ≠ i_s ∧
      φ.weight i_u = -1 ∧ φ.weight i_s = 1 ∧
      ∀ i : Fin (finrank ℝ E2), i = i_u ∨ i = i_s := by
  have hneg_card : {j | φ.weight j < 0}.ncard = 1 := φ.ncard_weight_neg.trans h1
  obtain ⟨i_u, hi_u_eq⟩ := Set.ncard_eq_one.1 hneg_card
  have hi_u_neg : φ.weight i_u < 0 := by
    have : i_u ∈ {j | φ.weight j < 0} := by rw [hi_u_eq]; exact mem_singleton i_u
    exact this
  have hi_u_w : φ.weight i_u = -1 :=
    (φ.weight_eq_neg_one_or_eq_one i_u).resolve_right (by linarith)
  have hcard2 : Fintype.card (Fin (finrank ℝ E2)) = 2 := by
    rw [Fintype.card_fin, finrank_E2]
  obtain ⟨i_s, hi_ne⟩ : ∃ i_s : Fin (finrank ℝ E2), i_u ≠ i_s := by
    have hlt : 1 < Fintype.card (Fin (finrank ℝ E2)) := by omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hlt
    by_cases ha : i_u = a
    · exact ⟨b, ha ▸ hab⟩
    · exact ⟨a, ha⟩
  have hi_s_w : φ.weight i_s = 1 := by
    rcases φ.weight_eq_neg_one_or_eq_one i_s with hneg | hpos
    · exfalso
      have : i_s ∈ {j | φ.weight j < 0} := by simp [hneg]
      rw [hi_u_eq, mem_singleton_iff] at this
      exact hi_ne this.symm
    · exact hpos
  refine ⟨i_u, i_s, hi_ne, hi_u_w, hi_s_w, fun i => ?_⟩
  have hfin : ({i_u, i_s} : Finset (Fin (finrank ℝ E2))).card = 2 := Finset.card_pair hi_ne
  have huniv : ({i_u, i_s} : Finset (Fin (finrank ℝ E2))) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hfin, hcard2])
  have hmem : i ∈ ({i_u, i_s} : Finset (Fin (finrank ℝ E2))) := by
    rw [huniv]; exact Finset.mem_univ i
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private def axisVec (i_u i_s : Fin (finrank ℝ E2)) (u s : ℝ) : Fin (finrank ℝ E2) → ℝ :=
  u • Pi.single i_u 1 + s • Pi.single i_s 1

private lemma axisVec_u {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s) (u s : ℝ) :
    axisVec i_u i_s u s i_u = u := by
  simp [axisVec, Pi.single_eq_same, Pi.single_eq_of_ne hne]

private lemma axisVec_s {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s) (u s : ℝ) :
    axisVec i_u i_s u s i_s = s := by
  simp [axisVec, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]

private lemma axisVec_eq_self {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s)
    (hall : ∀ i, i = i_u ∨ i = i_s) (z : Fin (finrank ℝ E2) → ℝ) :
    axisVec i_u i_s (z i_u) (z i_s) = z := by
  ext i
  rcases hall i with rfl | rfl
  · exact axisVec_u hne _ _
  · exact axisVec_s hne _ _

private lemma norm_axisVec {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s)
    (hall : ∀ i, i = i_u ∨ i = i_s) (u s : ℝ) :
    ‖axisVec i_u i_s u s‖ = max |u| |s| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg u))]
    intro i
    rcases hall i with rfl | rfl
    · rw [axisVec_u hne, Real.norm_eq_abs]; exact le_max_left _ _
    · rw [axisVec_s hne, Real.norm_eq_abs]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · calc |u| = ‖axisVec i_u i_s u s i_u‖ := by rw [axisVec_u hne, Real.norm_eq_abs]
        _ ≤ ‖axisVec i_u i_s u s‖ := norm_le_pi_norm _ i_u
    · calc |s| = ‖axisVec i_u i_s u s i_s‖ := by rw [axisVec_s hne, Real.norm_eq_abs]
        _ ≤ ‖axisVec i_u i_s u s‖ := norm_le_pi_norm _ i_s

private lemma sum_fin2_eq {α : Type*} [AddCommMonoid α] {i_u i_s : Fin (finrank ℝ E2)}
    (hne : i_u ≠ i_s) (hall : ∀ i, i = i_u ∨ i = i_s) (g : Fin (finrank ℝ E2) → α) :
    ∑ i, g i = g i_u + g i_s := by
  have huniv : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {i_u, i_s} := by
    ext i
    simp [hall i]
  rw [huniv, Finset.sum_pair hne]

private lemma saddle_eq_quadratic {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {q : S} (φ : MorseChart E2 f q)
    {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s)
    (hwu : φ.weight i_u = -1) (hws : φ.weight i_s = 1)
    (hall : ∀ i, i = i_u ∨ i = i_s) {y : S} (hy : y ∈ φ.toChart.source) :
    f y = f q + (2 : ℝ)⁻¹ * ((φ.coord (φ.toChart y) i_s) ^ 2 -
      (φ.coord (φ.toChart y) i_u) ^ 2) := by
  rw [φ.eq_quadratic y hy, sum_fin2_eq hne hall, hwu, hws]
  ring

/-! ### Section 2: Basins of index-0, index-1, and index-2 critical points -/

section Basins

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S]

private lemma isOpen_stableSet_of_index_zero {f : S → ℝ}
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    (_hf : MDifferentiable (𝓡 2) 𝓘(ℝ) f) {m : S}
    (hm : mfderiv (𝓡 2) 𝓘(ℝ) f m = 0) (h0 : manifoldMorseIndex (𝓡 2) f m = 0) :
    IsOpen (hX.flow.stableSet m) := by
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart m hm
  obtain ⟨ε, hε, hεs⟩ := hX.exists_forall_mem_stableSet_iff φ hφ
  let U : Set S := {y ∈ φ.toChart.source | ‖φ.coord (φ.toChart y)‖ < ε}
  have hU_open : IsOpen U := by
    have hcont : ContinuousOn (fun y => ‖φ.coord (φ.toChart y)‖) φ.toChart.source :=
      (φ.continuous_coord.comp_continuousOn φ.toChart.continuousOn).norm
    exact hcont.isOpen_inter_preimage φ.toChart.open_source isOpen_Iio
  have hU_sub : U ⊆ hX.flow.stableSet m := by
    intro y hy
    refine (hεs y hy.1 hy.2).2 fun i hi => ?_
    have := weight_eq_one_of_index_zero φ h0 i
    linarith
  have hmU : m ∈ U := ⟨φ.mem_source, by simp [hε]⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have htend : Tendsto (fun t => hX.flow t y) atTop (𝓝 m) := Flow.mem_stableSet.1 hy
  obtain ⟨T, hT⟩ := (htend.eventually (hU_open.mem_nhds hmU)).exists
  have hpre_open : IsOpen ((hX.flow T) ⁻¹' U) := hU_open.preimage (hX.flow.continuous_toFun T)
  refine Filter.mem_of_superset (hpre_open.mem_nhds hT) fun z hz => ?_
  exact (Flow.apply_mem_stableSet_iff hX.flow T).1 (hU_sub hz)

private lemma stableSet_eq_singleton_of_index_two {f : S → ℝ}
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    (hf : MDifferentiable (𝓡 2) 𝓘(ℝ) f) {p : S}
    (hp : mfderiv (𝓡 2) 𝓘(ℝ) f p = 0) (h2 : manifoldMorseIndex (𝓡 2) f p = 2) :
    hX.flow.stableSet p = {p} := by
  obtain ⟨φ, -⟩ := hX.exists_morseChart p hp
  ext y
  constructor
  · intro hy
    have htend : Tendsto (fun t => hX.flow t y) atTop (𝓝 p) := Flow.mem_stableSet.1 hy
    obtain ⟨T, hT⟩ := (htend.eventually (φ.toChart.open_source.mem_nhds φ.mem_source)).exists
    have hge : f p ≤ f (hX.flow T y) :=
      Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff hX.flow T).2 hy)
        hf.continuous.continuousAt (hX.antitone_flow _)
    have hq := φ.eq_quadratic (hX.flow T y) hT
    have hsum_nonpos : ∑ i, φ.weight i * (φ.coord (φ.toChart (hX.flow T y)) i) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      rw [weight_eq_neg_one_of_index_two φ h2 i]
      nlinarith [sq_nonneg (φ.coord (φ.toChart (hX.flow T y)) i)]
    have hsum_zero : ∑ i, φ.weight i * (φ.coord (φ.toChart (hX.flow T y)) i) ^ 2 = 0 := by
      linarith
    have hcoord0 : φ.coord (φ.toChart (hX.flow T y)) = 0 := by
      ext i
      have hle0 : ∀ j ∈ Finset.univ,
          0 ≤ -(φ.weight j * (φ.coord (φ.toChart (hX.flow T y)) j) ^ 2) := by
        intro j _
        rw [weight_eq_neg_one_of_index_two φ h2 j]
        nlinarith [sq_nonneg (φ.coord (φ.toChart (hX.flow T y)) j)]
      have hnegsum :
          ∑ j ∈ Finset.univ, -(φ.weight j * (φ.coord (φ.toChart (hX.flow T y)) j) ^ 2) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hle0).1 hnegsum i (Finset.mem_univ i)
      rw [weight_eq_neg_one_of_index_two φ h2 i] at hi0
      simp only [Pi.zero_apply]
      exact sq_eq_zero_iff.1 (by linarith)
    have hT_eq : hX.flow T y = p :=
      (φ.toChart_eq_zero_iff hT).1 (φ.coord.map_eq_zero_iff.1 hcoord0)
    have hfix : hX.flow (-T) (hX.flow T y) = p := by
      rw [hT_eq, hX.flow_apply_of_mfderiv_eq_zero hp]
    exact mem_singleton_iff.2
      (by simpa only [← hX.flow.map_add, neg_add_cancel, hX.flow.map_zero_apply] using hfix)
  · rintro rfl
    exact Flow.self_mem_stableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hp)

private lemma dense_biUnion_stableSet_index_zero {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X) :
    Dense (⋃ m ∈ {m : S | mfderiv (𝓡 2) 𝓘(ℝ) f m = 0 ∧ manifoldMorseIndex (𝓡 2) f m = 0},
      hX.flow.stableSet m) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  let Ccrit : Set S := {p : S | mfderiv (𝓡 2) 𝓘(ℝ) f p = 0}
  have hCcrit_fin : Ccrit.Finite := by
    simpa only [criticalPoints_eq_setOf_mfderiv_eq_zero] using hf.finite_criticalPoints
  let A : Set S := {p ∈ Ccrit | (U ∩ hX.flow.stableSet p).Nonempty}
  have hA_fin : A.Finite := hCcrit_fin.subset fun _ hp => hp.1
  have hA_ne : A.Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    have : u ∈ ⋃ p ∈ Ccrit, hX.flow.stableSet p := by
      rw [hX.iUnion_stableSet hf]; exact mem_univ u
    obtain ⟨p, hpC, hup⟩ := mem_iUnion₂.1 this
    exact ⟨p, hpC, u, hu, hup⟩
  obtain ⟨p, hpA', hpmin'⟩ := hA_fin.toFinset.exists_min_image f
    (by obtain ⟨x, hx⟩ := hA_ne; exact ⟨x, hA_fin.mem_toFinset.2 hx⟩)
  have hpA : p ∈ A := hA_fin.mem_toFinset.1 hpA'
  have hpmin : ∀ q ∈ A, f p ≤ f q := fun q hq => hpmin' q (hA_fin.mem_toFinset.2 hq)
  have hp_crit : mfderiv (𝓡 2) 𝓘(ℝ) f p = 0 := hpA.1
  have hp0 : manifoldMorseIndex (𝓡 2) f p = 0 := by
    by_contra hne0
    obtain ⟨u, huU, hup⟩ := hpA.2
    obtain ⟨φ, hφ⟩ := hX.exists_morseChart p hp_crit
    obtain ⟨r, hr, hrT⟩ := φ.exists_pos_forall_norm_lt_mem_target
    have hneg_ne : {j | φ.weight j < 0}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 := φ.ncard_weight_neg
      rw [hempty, Set.ncard_empty] at h0
      omega
    obtain ⟨j, hj⟩ := hneg_ne
    let ε := r / (4 * ((finrank ℝ E2 : ℝ) + 1))
    have hε : 0 < ε := by positivity
    let B : Set S := {w ∈ φ.toChart.source | ‖φ.coord (φ.toChart w)‖ < ε}
    have hB_open : IsOpen B := by
      have hcont : ContinuousOn (fun y => ‖φ.coord (φ.toChart y)‖) φ.toChart.source :=
        (φ.continuous_coord.comp_continuousOn φ.toChart.continuousOn).norm
      exact hcont.isOpen_inter_preimage φ.toChart.open_source isOpen_Iio
    have hpB : p ∈ B := ⟨φ.mem_source, by simp [hε]⟩
    have htend : Tendsto (fun t => hX.flow t u) atTop (𝓝 p) := Flow.mem_stableSet.1 hup
    obtain ⟨T, hT⟩ := (htend.eventually (hB_open.mem_nhds hpB)).exists
    set w := hX.flow T u
    let V : Set S := hX.flow T '' U ∩ B
    have hV_open : IsOpen V := by
      have hopen_img : IsOpen (hX.flow T '' U) := by
        convert (hX.flowDiffeomorph T).toHomeomorph.isOpenMap U hU using 1
        ext y
        simp only [mem_image, Diffeomorph.coe_toHomeomorph, hX.flowDiffeomorph_apply]
      exact hopen_img.inter hB_open
    have hwV : w ∈ V := ⟨⟨u, huU, rfl⟩, hT⟩
    let z₀ : Fin (finrank ℝ E2) → ℝ := φ.coord (φ.toChart w)
    have hopen_coord : IsOpen {z : Fin (finrank ℝ E2) → ℝ |
        φ.coord.symm z ∈ φ.toChart.target ∧ φ.toChart.symm (φ.coord.symm z) ∈ V} := by
      have h1 : IsOpen {z : Fin (finrank ℝ E2) → ℝ | φ.coord.symm z ∈ φ.toChart.target} :=
        φ.toChart.open_target.preimage φ.coord.symm.toLinearMap.continuous_of_finiteDimensional
      have h2 : ContinuousOn (fun z => φ.toChart.symm (φ.coord.symm z))
          {z | φ.coord.symm z ∈ φ.toChart.target} :=
        φ.toChart.continuousOn_symm.comp
          φ.coord.symm.toLinearMap.continuous_of_finiteDimensional.continuousOn (fun _ hz => hz)
      exact h2.isOpen_inter_preimage h1 hV_open
    have hz₀_mem : z₀ ∈ {z : Fin (finrank ℝ E2) → ℝ |
        φ.coord.symm z ∈ φ.toChart.target ∧ φ.toChart.symm (φ.coord.symm z) ∈ V} :=
      ⟨by rw [LinearEquiv.symm_apply_apply]; exact φ.toChart.map_source hT.1,
        by rwa [φ.toChart_symm_coord_symm_coord hT.1]⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_coord z₀ hz₀_mem
    let z' : Fin (finrank ℝ E2) → ℝ :=
      z₀ + (if z₀ j = 0 then (δ / 2) else 0) • Pi.single j 1
    have hz'_dist : dist z' z₀ < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), Pi.norm_single, norm_one, mul_one]
        linarith
      · simp [hδ]
    have hz'_mem := hball hz'_dist
    set w' := φ.toChart.symm (φ.coord.symm z')
    have hw'V : w' ∈ V := hz'_mem.2
    have hw'coord : φ.coord (φ.toChart w') = z' := by
      rw [φ.toChart.right_inv hz'_mem.1, LinearEquiv.apply_symm_apply]
    have hjz' : φ.coord (φ.toChart w') j ≠ 0 := by
      rw [hw'coord]
      dsimp only [z']
      split_ifs with h0
      · simp [h0, hδ.ne']
      · simp [h0]
    obtain ⟨S_t, hSt⟩ := hX.exists_flow_lt_of_coord_ne_zero φ hφ hrT hw'V.2.1 hw'V.2.2 hj hjz'
    obtain ⟨u', hu'U, hu'eq⟩ := hw'V.1
    obtain ⟨p', hp'C, hp'lim⟩ := hX.exists_tendsto_atTop hf u'
    have hu'st : u' ∈ hX.flow.stableSet p' := Flow.mem_stableSet.2 hp'lim
    have hp'A : p' ∈ A := ⟨hp'C, u', hu'U, hu'st⟩
    have hfp'_le : f p' ≤ f (hX.flow S_t w') := by
      have hw'_st : hX.flow S_t w' ∈ hX.flow.stableSet p' := by
        rw [← hu'eq, ← hX.flow.map_add]
        exact (Flow.apply_mem_stableSet_iff hX.flow _).2 hu'st
      exact Flow.le_of_mem_stableSet_of_antitone hw'_st hf.contMDiff.continuous.continuousAt
        (hX.antitone_flow _)
    have hmin_le : f p ≤ f p' := hpmin p' hp'A
    linarith
  obtain ⟨u, huU, hup⟩ := hpA.2
  exact ⟨u, huU, mem_iUnion₂.2 ⟨p, ⟨hp_crit, hp0⟩, hup⟩⟩

private lemma isConnected_compl_singleton_ball {r : ℝ} (hr : 0 < r) :
    IsConnected (ball (0 : E2) r \ {0}) := by
  have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E2)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hne : (ball (0 : E2) r \ {0}).Nonempty := by
    let e0 : E2 := (r / 2) • EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨e0, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one]
      linarith
    · intro h0
      rw [mem_singleton_iff] at h0
      have := congrArg norm h0
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one, norm_zero] at this
      linarith
  refine ⟨hne, ?_⟩
  have h2 : 1 < Module.rank ℝ E2 := by
    rw [← Module.finrank_eq_rank, finrank_E2]
    norm_num
  have hS : IsConnected (sphere (0 : E2) 1) := isConnected_sphere h2 0 zero_le_one
  have hI : IsConnected (Ioo (0 : ℝ) r) :=
    ⟨⟨r / 2, by linarith, by linarith⟩, (convex_Ioo 0 r).isPreconnected⟩
  have hprod : IsPreconnected (Ioo (0 : ℝ) r ×ˢ sphere (0 : E2) 1) :=
    hI.isPreconnected.prod hS.isPreconnected
  have hcont : ContinuousOn (fun p : ℝ × E2 => p.1 • p.2) (Ioo (0 : ℝ) r ×ˢ sphere (0 : E2) 1) :=
    (continuous_fst.smul continuous_snd).continuousOn
  have himg : (fun p : ℝ × E2 => p.1 • p.2) '' (Ioo (0 : ℝ) r ×ˢ sphere (0 : E2) 1) =
      ball (0 : E2) r \ {0} := by
    ext v
    constructor
    · rintro ⟨⟨t, u⟩, ⟨⟨ht0, htr⟩, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one]; exact htr
      · intro h0
        rw [mem_singleton_iff] at h0
        have := congrArg norm h0
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one, norm_zero] at this
        linarith
    · rintro ⟨hv, hv0⟩
      rw [mem_ball_zero_iff] at hv
      have hn : 0 < ‖v‖ := norm_pos_iff.2 (by simpa using hv0)
      refine ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨⟨hn, hv⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
          inv_mul_cancel₀ hn.ne']
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← himg]
  exact hprod.image _ hcont

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] in
private lemma isConnected_open_diff_singleton {U : Set S} (hU : IsOpen U)
    (hUc : IsConnected U) (p : S) : IsConnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · let e := chartAt E2 p
    have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E2)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
    have hopen_img : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU)
    have hp_img : e p ∈ e.target ∩ e.symm ⁻¹' U :=
      ⟨e.map_source (mem_chart_source E2 p), by simp [e.left_inv (mem_chart_source E2 p), hp]⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen_img (e p) hp_img
    let B : Set S := e.symm '' ball (e p) r
    have hB_open : IsOpen B := by
      have hsub : ball (e p) r ⊆ e.target := fun v hv => (hball hv).1
      rw [show B = e.source ∩ e ⁻¹' ball (e p) r by
        ext x; constructor
        · rintro ⟨v, hv, rfl⟩
          refine ⟨e.map_target (hsub hv), ?_⟩
          change e (e.symm v) ∈ ball (e p) r
          rw [e.right_inv (hsub hv)]; exact hv
        · rintro ⟨hx, hxv⟩
          exact ⟨e x, hxv, e.left_inv hx⟩]
      exact e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
    have hB_sub : B ⊆ U := by
      rintro _ ⟨v, hv, rfl⟩; exact (hball hv).2
    have hpB : p ∈ B := ⟨e p, mem_ball_self hr, e.left_inv (mem_chart_source E2 p)⟩
    have hp_in_cl : p ∈ closure (B \ {p}) := by
      rw [_root_.mem_closure_iff]
      intro W hW hpW
      have hWB_open : IsOpen (e.target ∩ e.symm ⁻¹' (W ∩ B)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW.inter hB_open)
      obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.1 hWB_open (e p)
        ⟨e.map_source (mem_chart_source E2 p),
          by simp [e.left_inv (mem_chart_source E2 p), hpW, hpB]⟩
      let v : E2 := e p + (ρ / 2) • EuclideanSpace.single 0 (1 : ℝ)
      have hρ2 : 0 ≤ ρ / 2 := by positivity
      have hv : v ∈ ball (e p) ρ := by
        rw [mem_ball_iff_norm]
        simp only [v, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ2,
          he0_norm, mul_one]
        linarith
      refine ⟨e.symm v, (hρb hv).2.1, (hρb hv).2.2, ?_⟩
      intro hxp
      rw [mem_singleton_iff] at hxp
      have := congrArg e hxp
      rw [e.right_inv (hρb hv).1] at this
      have h0 : (ρ / 2) • EuclideanSpace.single 0 (1 : ℝ) = (0 : E2) := by
        have hsub0 := sub_eq_zero.2 this
        simpa [v] using hsub0
      have hnorm := congrArg norm h0
      rw [norm_smul, Real.norm_of_nonneg hρ2, he0_norm, mul_one, norm_zero] at hnorm
      linarith
    have hB_punct : IsConnected (B \ {p}) := by
      have hshift : (fun v : E2 => e.symm (e p + v)) '' (ball (0 : E2) r \ {0}) = B \ {p} := by
        ext x
        constructor
        · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
          have hmem : e p + v ∈ ball (e p) r := by simpa [dist_eq_norm] using hv
          refine ⟨⟨e p + v, hmem, rfl⟩, ?_⟩
          intro hxp
          rw [mem_singleton_iff] at hxp
          have := congrArg e hxp
          rw [e.right_inv (hball hmem).1] at this
          exact hv0 (mem_singleton_iff.2 (by simpa using sub_eq_zero.2 this))
        · rintro ⟨⟨w, hw, rfl⟩, hne⟩
          refine ⟨w - e p, ⟨by simpa [dist_eq_norm] using hw, ?_⟩, by simp⟩
          intro h0
          have hw_eq : w = e p := sub_eq_zero.1 (by simpa using h0)
          exact hne (mem_singleton_iff.2 (by rw [hw_eq, e.left_inv (mem_chart_source E2 p)]))
      rw [← hshift]
      refine (isConnected_compl_singleton_ball hr).image _ ?_
      refine e.continuousOn_symm.comp (continuous_const.add continuous_id).continuousOn ?_
      intro v hv
      exact (hball (by simpa [dist_eq_norm] using hv.1)).1
    refine ⟨hB_punct.nonempty.mono (sdiff_subset_sdiff_left hB_sub), ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro F₁ F₂ hF₁ hF₂ hcov hdisj
    have hstep : ∀ A B_set : Set S, IsClosed A → IsClosed B_set →
        U \ {p} ⊆ A ∪ B_set → U \ {p} ∩ (A ∩ B_set) = ∅ →
        B \ {p} ⊆ A → U \ {p} ⊆ A := by
      intro A B_set hA hB_s hcov' hdisj' hBpA
      have hp_cl : p ∈ A := hA.closure_subset (closure_mono hBpA hp_in_cl)
      have hU_sub : U ⊆ A ∪ (B_set \ B) := by
        intro x hx
        by_cases hxp : x = p
        · exact Or.inl (hxp ▸ hp_cl)
        · rcases hcov' ⟨hx, hxp⟩ with hx1 | hx2
          · exact Or.inl hx1
          · refine Or.inr ⟨hx2, fun hxB => ?_⟩
            have hmem : x ∈ U \ {p} ∩ (A ∩ B_set) := ⟨⟨hx, hxp⟩, hBpA ⟨hxB, hxp⟩, hx2⟩
            rw [hdisj'] at hmem
            exact hmem
      have hU_disj : U ∩ (A ∩ (B_set \ B)) = ∅ := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
        intro hx hx1 hx2 hnotB
        have hxp : x ≠ p := fun h => hnotB (h ▸ hpB)
        have hmem : x ∈ U \ {p} ∩ (A ∩ B_set) := ⟨⟨hx, hxp⟩, hx1, hx2⟩
        rw [hdisj'] at hmem
        exact hmem
      have hU_or := (isPreconnected_iff_subset_of_disjoint_closed.1 hUc.isPreconnected)
        A (B_set \ B) hA (hB_s.inter hB_open.isClosed_compl) hU_sub hU_disj
      rcases hU_or with hU1 | hU2
      · exact subset_trans sdiff_subset hU1
      · exact ((hU2 hp).2 hpB).elim
    have hB_disj : B \ {p} ∩ (F₁ ∩ F₂) = ∅ := by
      refine subset_empty_iff.1 ?_
      calc B \ {p} ∩ (F₁ ∩ F₂) ⊆ U \ {p} ∩ (F₁ ∩ F₂) :=
            inter_subset_inter_left _ (sdiff_subset_sdiff_left hB_sub)
        _ = ∅ := hdisj
    have hBp_or := (isPreconnected_iff_subset_of_disjoint_closed.1 hB_punct.isPreconnected)
      F₁ F₂ hF₁ hF₂ (subset_trans (sdiff_subset_sdiff_left hB_sub) hcov) hB_disj
    rcases hBp_or with hBp1 | hBp2
    · exact Or.inl (hstep F₁ F₂ hF₁ hF₂ hcov hdisj hBp1)
    · exact Or.inr (hstep F₂ F₁ hF₂ hF₁ (by rwa [union_comm])
        (by rw [inter_comm F₂ F₁]; exact hdisj) hBp2)
  · rwa [sdiff_singleton_eq_self hp]

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
private lemma isConnected_compl_finite [ConnectedSpace S] {F : Set S} (hF : F.Finite) :
    IsConnected Fᶜ := by
  refine Set.Finite.induction_on (motive := fun s _ => IsConnected sᶜ) F hF ?_ ?_
  · rw [compl_empty]
    exact isConnected_univ
  · intro a s _ hs ih
    have hopen : IsOpen sᶜ := hs.isClosed.isOpen_compl
    have heq : (insert a s)ᶜ = sᶜ \ {a} := by
      ext x; simp [not_or, and_comm]
    rw [heq]
    exact isConnected_open_diff_singleton hopen ih a

private lemma exists_min_saddle_two_closures [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    let MinS : Set S := {m | mfderiv (𝓡 2) 𝓘(ℝ) f m = 0 ∧ manifoldMorseIndex (𝓡 2) f m = 0}
    let C : Set S := {q | mfderiv (𝓡 2) 𝓘(ℝ) f q = 0 ∧ manifoldMorseIndex (𝓡 2) f q = 1 ∧
      ∃ m₁ ∈ MinS, ∃ m₂ ∈ MinS, m₁ ≠ m₂ ∧
        q ∈ closure (hX.flow.stableSet m₁) ∧ q ∈ closure (hX.flow.stableSet m₂)}
    ∃ q ∈ C, ∀ q' ∈ C, f q ≤ f q' := by
  intro MinS C
  have hdf : MDifferentiable (𝓡 2) 𝓘(ℝ) f := hf.contMDiff.mdifferentiable (by simp)
  have hCcrit_fin : {p : S | mfderiv (𝓡 2) 𝓘(ℝ) f p = 0}.Finite := by
    simpa only [criticalPoints_eq_setOf_mfderiv_eq_zero] using hf.finite_criticalPoints
  have hMin_fin : MinS.Finite := hCcrit_fin.subset fun _ hm => hm.1
  have hC_fin : C.Finite := hCcrit_fin.subset fun _ hq => hq.1
  have hMax_fin : {p : S | mfderiv (𝓡 2) 𝓘(ℝ) f p = 0 ∧ manifoldMorseIndex (𝓡 2) f p = 2}.Finite :=
    hCcrit_fin.subset fun _ hp => hp.1
  have hMin_card : 2 ≤ MinS.ncard := by
    have heq : criticalCount (𝓡 2) f 0 = MinS.encard := by
      rw [criticalCount_def]
      congr 1; ext x
      simp [MinS, criticalPoints_eq_setOf_mfderiv_eq_zero]
    rw [heq] at h2
    exact h2
  obtain ⟨m₁, hm₁, m₂, hm₂, hm_ne⟩ : ∃ m₁ ∈ MinS, ∃ m₂ ∈ MinS, m₁ ≠ m₂ := by
    obtain ⟨m₁, m₂, hm₁, hm₂, hm_ne⟩ := (Set.one_lt_ncard_iff hMin_fin).1 (by omega)
    exact ⟨m₁, hm₁, m₂, hm₂, hm_ne⟩
  have hC_ne : C.Nonempty := by
    by_contra hC_empty
    rw [Set.not_nonempty_iff_eq_empty] at hC_empty
    let MaxS : Set S := {p | mfderiv (𝓡 2) 𝓘(ℝ) f p = 0 ∧ manifoldMorseIndex (𝓡 2) f p = 2}
    let F₁ : Set S := closure (hX.flow.stableSet m₁)
    let F₂ : Set S := ⋃ m ∈ (MinS \ {m₁}), closure (hX.flow.stableSet m)
    have hF₁ : IsClosed F₁ := isClosed_closure
    have hF₂ : IsClosed F₂ :=
      (hMin_fin.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure
    have hcov : MaxSᶜ ⊆ F₁ ∪ F₂ := by
      intro x _
      have hd := (dense_biUnion_stableSet_index_zero hf hX).closure_eq
      have hx : x ∈ closure (⋃ m ∈ MinS, hX.flow.stableSet m) := by rw [hd]; exact mem_univ x
      rw [hMin_fin.closure_biUnion] at hx
      obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 hx
      by_cases hmeq : m = m₁
      · exact Or.inl (by rwa [hmeq] at hxm)
      · exact Or.inr (mem_iUnion₂.2 ⟨m, ⟨hm, hmeq⟩, hxm⟩)
    have hdisj : Disjoint MaxSᶜ (F₁ ∩ F₂) := by
      rw [Set.disjoint_left]
      intro x hxnotMax ⟨hx1, hx2⟩
      obtain ⟨m', ⟨hm', hm'ne⟩, hxm'⟩ := mem_iUnion₂.1 hx2
      have hxu : x ∈ ⋃ p ∈ {p : S | mfderiv (𝓡 2) 𝓘(ℝ) f p = 0}, hX.flow.stableSet p := by
        rw [hX.iUnion_stableSet hf]; exact mem_univ x
      obtain ⟨q, hq_crit, hxq⟩ := mem_iUnion₂.1 hxu
      have hind_le : manifoldMorseIndex (𝓡 2) f q ≤ 2 := by
        simpa only [finrank_E2] using manifoldMorseIndex_le_finrank (I := 𝓡 2) (f := f) (x := q)
      have hq_not0 : manifoldMorseIndex (𝓡 2) f q ≠ 0 := by
        intro hq0
        have hopen_q := isOpen_stableSet_of_index_zero hX hdf hq_crit hq0
        have hq_eq1 : q = m₁ := by
          by_contra hne
          have hdj := hX.flow.disjoint_stableSet hne
          exact (hopen_q.mem_nhds hxq |> fun hn =>
            mem_closure_iff_nhds.1 hx1 _ hn) |> fun ⟨y, hyq, hym₁⟩ => hdj.le_bot ⟨hyq, hym₁⟩
        have hq_eq2 : q = m' := by
          by_contra hne
          have hdj := hX.flow.disjoint_stableSet hne
          exact (hopen_q.mem_nhds hxq |> fun hn =>
            mem_closure_iff_nhds.1 hxm' _ hn) |> fun ⟨y, hyq, hym'⟩ => hdj.le_bot ⟨hyq, hym'⟩
        exact hm'ne (hq_eq2.symm.trans hq_eq1)
      have hq_not2 : manifoldMorseIndex (𝓡 2) f q ≠ 2 := by
        intro hq2
        have hsing := stableSet_eq_singleton_of_index_two hX hdf hq_crit hq2
        rw [hsing, mem_singleton_iff] at hxq
        exact hxnotMax (hxq ▸ ⟨hq_crit, hq2⟩)
      have hq1 : manifoldMorseIndex (𝓡 2) f q = 1 := by omega
      have hcl_inv : ∀ m, x ∈ closure (hX.flow.stableSet m) →
          q ∈ closure (hX.flow.stableSet m) := by
        intro m hxm
        have hfl : ∀ t : ℝ, hX.flow t x ∈ closure (hX.flow.stableSet m) := fun t => by
          have hsub : hX.flow t '' hX.flow.stableSet m ⊆ hX.flow.stableSet m := by
            rintro _ ⟨y, hy, rfl⟩; exact Flow.isInvariant_stableSet hX.flow m t hy
          exact closure_mono hsub
            (image_closure_subset_closure_image (hX.flow.continuous_toFun t) ⟨x, hxm, rfl⟩)
        exact isClosed_closure.mem_of_tendsto (Flow.mem_stableSet.1 hxq) (.of_forall hfl)
      have hqC : q ∈ C :=
        ⟨hq_crit, hq1, m₁, hm₁, m', hm', Ne.symm hm'ne, hcl_inv m₁ hx1, hcl_inv m' hxm'⟩
      rw [hC_empty] at hqC
      exact hqC
    have hconn := isConnected_compl_finite (S := S) hMax_fin
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hconn.isPreconnected)
        F₁ F₂ hF₁ hF₂ hcov (Set.disjoint_iff_inter_eq_empty.1 hdisj) with hsub1 | hsub2
    · have hm₂_notMax : m₂ ∈ MaxSᶜ := fun h => by have := hm₂.2; have := h.2; omega
      have hm₂_F₁ : m₂ ∈ F₁ := hsub1 hm₂_notMax
      have hopen2 := isOpen_stableSet_of_index_zero hX hdf hm₂.1 hm₂.2
      have hm₂_mem : m₂ ∈ hX.flow.stableSet m₂ :=
        Flow.self_mem_stableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hm₂.1)
      obtain ⟨y, hy2, hy1⟩ := mem_closure_iff_nhds.1 hm₂_F₁ _ (hopen2.mem_nhds hm₂_mem)
      exact (hX.flow.disjoint_stableSet hm_ne).le_bot ⟨hy1, hy2⟩
    · have hm₁_notMax : m₁ ∈ MaxSᶜ := fun h => by have := hm₁.2; have := h.2; omega
      have hm₁_F₂ : m₁ ∈ F₂ := hsub2 hm₁_notMax
      obtain ⟨m', ⟨hm', hm'ne⟩, hm₁_cl⟩ := mem_iUnion₂.1 hm₁_F₂
      have hopen1 := isOpen_stableSet_of_index_zero hX hdf hm₁.1 hm₁.2
      have hm₁_mem : m₁ ∈ hX.flow.stableSet m₁ :=
        Flow.self_mem_stableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hm₁.1)
      obtain ⟨y, hy1, hy'⟩ := mem_closure_iff_nhds.1 hm₁_cl _ (hopen1.mem_nhds hm₁_mem)
      exact (hX.flow.disjoint_stableSet (Ne.symm hm'ne)).le_bot ⟨hy1, hy'⟩
  obtain ⟨q, hq', hqmin'⟩ := hC_fin.toFinset.exists_min_image f
    (by obtain ⟨x, hx⟩ := hC_ne; exact ⟨x, hC_fin.mem_toFinset.2 hx⟩)
  exact ⟨q, hC_fin.mem_toFinset.1 hq', fun q' hq' => hqmin' q' (hC_fin.mem_toFinset.2 hq')⟩

/-! ### Section 3: Distinct basins on the two unstable branches of the minimal saddle -/

private lemma exists_unique_basin_of_below_min_saddle
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    {q : S}
    (hq_min : ∀ q', mfderiv (𝓡 2) 𝓘(ℝ) f q' = 0 → manifoldMorseIndex (𝓡 2) f q' = 1 →
      (∃ m₁ m₂, mfderiv (𝓡 2) 𝓘(ℝ) f m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f m₁ = 0 ∧
        mfderiv (𝓡 2) 𝓘(ℝ) f m₂ = 0 ∧ manifoldMorseIndex (𝓡 2) f m₂ = 0 ∧ m₁ ≠ m₂ ∧
        q' ∈ closure (hX.flow.stableSet m₁) ∧ q' ∈ closure (hX.flow.stableSet m₂)) →
      f q ≤ f q')
    {y : S} (hy_reg : mfderiv (𝓡 2) 𝓘(ℝ) f y ≠ 0) (hy_lt : f y < f q) :
    ∃ m : S, mfderiv (𝓡 2) 𝓘(ℝ) f m = 0 ∧ manifoldMorseIndex (𝓡 2) f m = 0 ∧
      ∃ U : Set S, IsOpen U ∧ y ∈ U ∧
        ∀ m' : S, mfderiv (𝓡 2) 𝓘(ℝ) f m' = 0 → manifoldMorseIndex (𝓡 2) f m' = 0 →
          m' ≠ m → Disjoint U (hX.flow.stableSet m') := by
  have hdf : MDifferentiable (𝓡 2) 𝓘(ℝ) f := hf.contMDiff.mdifferentiable (by simp)
  let MinS : Set S := {m | mfderiv (𝓡 2) 𝓘(ℝ) f m = 0 ∧ manifoldMorseIndex (𝓡 2) f m = 0}
  have hCcrit_fin : {p : S | mfderiv (𝓡 2) 𝓘(ℝ) f p = 0}.Finite := by
    simpa only [criticalPoints_eq_setOf_mfderiv_eq_zero] using hf.finite_criticalPoints
  have hMin_fin : MinS.Finite := hCcrit_fin.subset fun _ hm => hm.1
  obtain ⟨p, hp_crit, hplim⟩ := hX.exists_tendsto_atTop hf y
  have hyp : y ∈ hX.flow.stableSet p := Flow.mem_stableSet.2 hplim
  have hfp_lt : f p < f q :=
    (Flow.le_of_mem_stableSet_of_antitone hyp hf.contMDiff.continuous.continuousAt
      (hX.antitone_flow y)).trans_lt hy_lt
  have hp_not2 : manifoldMorseIndex (𝓡 2) f p ≠ 2 := by
    intro hp2
    have hsing := stableSet_eq_singleton_of_index_two hX hdf hp_crit hp2
    rw [hsing, mem_singleton_iff] at hyp
    exact hy_reg (hyp ▸ hp_crit)
  have hd := (dense_biUnion_stableSet_index_zero hf hX).closure_eq
  have hp_cl : p ∈ closure (⋃ m ∈ MinS, hX.flow.stableSet m) := by rw [hd]; exact mem_univ p
  rw [hMin_fin.closure_biUnion] at hp_cl
  obtain ⟨m, hm, hpm⟩ := mem_iUnion₂.1 hp_cl
  have huniq : ∀ m' ∈ MinS, p ∈ closure (hX.flow.stableSet m') → m' = m := by
    intro m' hm' hpm'
    by_contra hne
    have hind_le : manifoldMorseIndex (𝓡 2) f p ≤ 2 := by
      simpa only [finrank_E2] using manifoldMorseIndex_le_finrank (I := 𝓡 2) (f := f) (x := p)
    have hp_not0 : manifoldMorseIndex (𝓡 2) f p ≠ 0 := by
      intro hp0
      have hopen_p := isOpen_stableSet_of_index_zero hX hdf hp_crit hp0
      have hp_mem : p ∈ hX.flow.stableSet p :=
        Flow.self_mem_stableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hp_crit)
      have h1 : p = m := by
        by_contra h
        obtain ⟨z, hzp, hzm⟩ := mem_closure_iff_nhds.1 hpm _ (hopen_p.mem_nhds hp_mem)
        exact (hX.flow.disjoint_stableSet h).le_bot ⟨hzp, hzm⟩
      have h2 : p = m' := by
        by_contra h
        obtain ⟨z, hzp, hzm'⟩ := mem_closure_iff_nhds.1 hpm' _ (hopen_p.mem_nhds hp_mem)
        exact (hX.flow.disjoint_stableSet h).le_bot ⟨hzp, hzm'⟩
      exact hne (h2.symm.trans h1)
    have hp1 : manifoldMorseIndex (𝓡 2) f p = 1 := by omega
    have hle := hq_min p hp_crit hp1 ⟨m', m, hm'.1, hm'.2, hm.1, hm.2, hne, hpm', hpm⟩
    linarith
  let O : Set S := (⋃ m' ∈ (MinS \ {m}), closure (hX.flow.stableSet m'))ᶜ
  have hO_open : IsOpen O :=
    ((hMin_fin.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl
  have hpO : p ∈ O := by
    intro hmem
    obtain ⟨m', ⟨hm', hm'ne⟩, hpm'⟩ := mem_iUnion₂.1 hmem
    exact hm'ne (huniq m' hm' hpm')
  obtain ⟨T, hT⟩ := (hplim.eventually (hO_open.mem_nhds hpO)).exists
  refine ⟨m, hm.1, hm.2, (hX.flow T) ⁻¹' O, hO_open.preimage (hX.flow.continuous_toFun T), hT,
    fun m' hm'1 hm'2 hne => ?_⟩
  rw [Set.disjoint_left]
  intro z hzO hzm'
  have hzTm' : hX.flow T z ∈ hX.flow.stableSet m' :=
    Flow.isInvariant_stableSet hX.flow m' T hzm'
  exact hzO (mem_iUnion₂.2 ⟨m', ⟨⟨hm'1, hm'2⟩, hne⟩, subset_closure hzTm'⟩)

private lemma exists_stable_crossSection
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    {q : S} (φ : MorseChart E2 f q)
    {i_u i_s : Fin (finrank ℝ E2)} (hi_ne : i_u ≠ i_s)
    (hwu : φ.weight i_u = -1) (hws : φ.weight i_s = 1)
    (hall : ∀ i, i = i_u ∨ i = i_s)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y)) =
      fun i => -(φ.weight i * φ.coord (φ.toChart y) i))
    {r : ℝ} (hr : 0 < r)
    (hrT : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {m : S} {U : Set S} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hδ_s : ∀ p : ℝ × ℝ, dist p (sgn * r, 0) < δ →
      p ∈ Ioo (-2 * r) (2 * r) ×ˢ Ioo (-2 * r) (2 * r) ∧
        φ.toChart.symm (φ.coord.symm (axisVec i_u i_s p.1 p.2)) ∈ U)
    (hU_d : ∀ m' : S, mfderiv (𝓡 2) 𝓘(ℝ) f m' = 0 → manifoldMorseIndex (𝓡 2) f m' = 0 →
      m' ≠ m → Disjoint U (hX.flow.stableSet m')) :
    ∃ s : ℝ, |s| < η ∧
      φ.toChart.symm (φ.coord.symm (axisVec i_u i_s (sgn * r) s)) ∈ hX.flow.stableSet m := by
  let pt : ℝ → ℝ → S := fun u s => φ.toChart.symm (φ.coord.symm (axisVec i_u i_s u s))
  have hmem_target : ∀ u s : ℝ, |u| < 2 * r → |s| < 2 * r →
      φ.coord.symm (axisVec i_u i_s u s) ∈ φ.toChart.target := fun u s hu hs =>
    hrT _ (by rw [norm_axisVec hi_ne hall]; exact max_lt hu hs)
  have hpt_src : ∀ u s, |u| < 2 * r → |s| < 2 * r → pt u s ∈ φ.toChart.source :=
    fun u s hu hs => φ.toChart.map_target (hmem_target u s hu hs)
  have hpt_coord : ∀ u s, |u| < 2 * r → |s| < 2 * r →
      φ.coord (φ.toChart (pt u s)) = axisVec i_u i_s u s := fun u s hu hs => by
    simp only [pt]
    rw [φ.toChart.right_inv (hmem_target u s hu hs), LinearEquiv.apply_symm_apply]
  set ρ := min (min δ (r / 2)) (η / 2)
  have hρ : 0 < ρ := by positivity
  let Bbox : Set S :=
    (fun p : ℝ × ℝ => pt p.1 p.2) '' (Ioo (sgn * r - ρ) (sgn * r + ρ) ×ˢ Ioo (-ρ) ρ)
  have hBbox_sub_U : Bbox ⊆ U := by
    rintro _ ⟨⟨u, s⟩, ⟨⟨hu1, hu2⟩, ⟨hs1, hs2⟩⟩, rfl⟩
    have hdist : dist (u, s) (sgn * r, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      refine max_lt ?_ ?_
      · exact (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
      · exact (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
    exact (hδ_s (u, s) hdist).2
  have hBbox_open : IsOpen Bbox := by
    have heq : Bbox = {y ∈ φ.toChart.source |
        φ.coord (φ.toChart y) i_u ∈ Ioo (sgn * r - ρ) (sgn * r + ρ) ∧
        φ.coord (φ.toChart y) i_s ∈ Ioo (-ρ) ρ} := by
      ext y
      constructor
      · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        have hdist : dist (u, s) (sgn * r, 0) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
          refine max_lt ?_ ?_
          · exact (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans_le
              ((min_le_left _ _).trans (min_le_left _ _))
          · exact (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_le
              ((min_le_left _ _).trans (min_le_left _ _))
        have hbox := (hδ_s (u, s) hdist).1
        have habs_u : |u| < 2 * r := abs_lt.2 ⟨by linarith [hbox.1.1], hbox.1.2⟩
        have habs_s : |s| < 2 * r := abs_lt.2 ⟨by linarith [hbox.2.1], hbox.2.2⟩
        refine ⟨hpt_src u s habs_u habs_s, ?_, ?_⟩
        · rw [hpt_coord u s habs_u habs_s, axisVec_u hi_ne]; exact hu
        · rw [hpt_coord u s habs_u habs_s, axisVec_s hi_ne]; exact hs
      · rintro ⟨hy, hu, hs⟩
        refine ⟨(φ.coord (φ.toChart y) i_u, φ.coord (φ.toChart y) i_s), ⟨hu, hs⟩, ?_⟩
        simp only [pt]
        rw [axisVec_eq_self hi_ne hall, φ.toChart_symm_coord_symm_coord hy]
    rw [heq]
    have hcu : ContinuousOn (fun y => φ.coord (φ.toChart y) i_u) φ.toChart.source :=
      ((continuous_apply i_u).comp φ.continuous_coord).comp_continuousOn φ.toChart.continuousOn
    have hcs : ContinuousOn (fun y => φ.coord (φ.toChart y) i_s) φ.toChart.source :=
      ((continuous_apply i_s).comp φ.continuous_coord).comp_continuousOn φ.toChart.continuousOn
    have h1 := hcu.isOpen_inter_preimage φ.toChart.open_source
      (isOpen_Ioo (a := sgn * r - ρ) (b := sgn * r + ρ))
    have h2 := hcs.isOpen_inter_preimage φ.toChart.open_source (isOpen_Ioo (a := -ρ) (b := ρ))
    convert h1.inter h2 using 1
    ext y; simp; tauto
  have hBbox_ne : Bbox.Nonempty := ⟨pt (sgn * r) 0, (sgn * r, 0),
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  obtain ⟨w, hwB, hw_union⟩ :=
    (dense_iff_inter_open.1 (dense_biUnion_stableSet_index_zero hf hX)) Bbox hBbox_open hBbox_ne
  obtain ⟨m', ⟨hm'1, hm'2⟩, hwm'⟩ := mem_iUnion₂.1 hw_union
  have hm'_eq : m' = m := by
    by_contra hne
    exact (hU_d m' hm'1 hm'2 hne).le_bot ⟨hBbox_sub_U hwB, hwm'⟩
  rw [hm'_eq] at hwm'
  obtain ⟨⟨u₀, s₀⟩, ⟨⟨hu1, hu2⟩, ⟨hs1, hs2⟩⟩, rfl⟩ := hwB
  have hρ_le_r : ρ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_le_η : ρ ≤ η / 2 := min_le_right _ _
  have hsgn_u_pos : 0 < sgn * u₀ := by
    rcases hsgn with rfl | rfl <;> nlinarith
  have hsgn_u_bounds : r / 2 < sgn * u₀ ∧ sgn * u₀ < 3 * r / 2 := by
    rcases hsgn with rfl | rfl <;> constructor <;> nlinarith
  set t₀ := Real.log (r / (sgn * u₀))
  have hexp_t₀ : Real.exp t₀ = r / (sgn * u₀) := Real.exp_log (div_pos hr hsgn_u_pos)
  have hexp_neg_t₀ : Real.exp (-t₀) = (sgn * u₀) / r := by
    rw [Real.exp_neg, hexp_t₀, inv_div]
  have hstay : ∀ t ∈ uIcc 0 t₀,
      φ.coord.symm (φ.linearFlow t (axisVec i_u i_s u₀ s₀)) ∈ φ.toChart.target := by
    intro t ht
    refine hrT _ ?_
    rw [pi_norm_lt_iff (by positivity)]
    intro i
    rcases hall i with rfl | rfl
    · rw [φ.linearFlow_of_weight_eq_neg_one hwu, axisVec_u hi_ne, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos t)]
      have habs_u₀ : |u₀| = sgn * u₀ := by
        rcases hsgn with rfl | rfl
        · rw [one_mul, abs_of_pos (by linarith)]
        · rw [neg_one_mul, abs_of_neg (by linarith)]
      have hexp_le : Real.exp t ≤ max 1 (r / (sgn * u₀)) := by
        rw [mem_uIcc] at ht
        rcases ht with ⟨_, ht2⟩ | ⟨_, ht2⟩
        · exact (Real.exp_le_exp.2 ht2).trans (by rw [hexp_t₀]; exact le_max_right _ _)
        · exact (Real.exp_le_exp.2 ht2).trans (by rw [Real.exp_zero]; exact le_max_left _ _)
      rw [habs_u₀]
      rcases max_cases 1 (r / (sgn * u₀)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax] at hexp_le; nlinarith
      · rw [hmax] at hexp_le
        have : Real.exp t * (sgn * u₀) ≤ (r / (sgn * u₀)) * (sgn * u₀) := by gcongr
        rw [div_mul_cancel₀ _ hsgn_u_pos.ne'] at this
        linarith
    · rw [φ.linearFlow_of_weight_eq_one hws, axisVec_s hi_ne, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos (-t))]
      have hexp_le : Real.exp (-t) ≤ max 1 ((sgn * u₀) / r) := by
        rw [mem_uIcc] at ht
        rcases ht with ⟨ht1, _⟩ | ⟨ht1, _⟩
        · exact (Real.exp_le_exp.2 (neg_le_neg ht1)).trans
            (by rw [neg_zero, Real.exp_zero]; exact le_max_left _ _)
        · exact (Real.exp_le_exp.2 (neg_le_neg ht1)).trans
            (by rw [hexp_neg_t₀]; exact le_max_right _ _)
      have hle2 : max 1 ((sgn * u₀) / r) ≤ 3 / 2 := max_le (by norm_num) (by
        rw [div_le_iff₀ hr]; linarith)
      have : Real.exp (-t) * |s₀| ≤ (3 / 2) * ρ := by
        have habs_s : |s₀| ≤ ρ := (abs_lt.2 ⟨hs1, hs2⟩).le
        calc Real.exp (-t) * |s₀| ≤ (3 / 2) * |s₀| := by
              gcongr; exact hexp_le.trans hle2
          _ ≤ (3 / 2) * ρ := by gcongr
      linarith
  have hfl := hX.flow_toChart_symm_of_forall_mem_uIcc φ hφ hstay
  have hlin_u : φ.linearFlow t₀ (axisVec i_u i_s u₀ s₀) i_u = sgn * r := by
    rw [φ.linearFlow_of_weight_eq_neg_one hwu, axisVec_u hi_ne, hexp_t₀]
    rcases hsgn with rfl | rfl
    · simp only [one_mul]; exact div_mul_cancel₀ r (by linarith)
    · have hu₀_neg : u₀ ≠ 0 := by linarith
      field_simp
  set s_fin := φ.linearFlow t₀ (axisVec i_u i_s u₀ s₀) i_s
  have hlin_eq : φ.linearFlow t₀ (axisVec i_u i_s u₀ s₀) = axisVec i_u i_s (sgn * r) s_fin := by
    rw [← axisVec_eq_self hi_ne hall (φ.linearFlow t₀ (axisVec i_u i_s u₀ s₀)), hlin_u]
  rw [hlin_eq] at hfl
  have hs_fin_abs : |s_fin| < η := by
    dsimp only [s_fin]
    rw [φ.linearFlow_of_weight_eq_one hws, axisVec_s hi_ne, hexp_neg_t₀, abs_mul,
      abs_of_pos (div_pos hsgn_u_pos hr)]
    have hfac : (sgn * u₀) / r < 3 / 2 := by rw [div_lt_iff₀ hr]; linarith
    have habs_s : |s₀| < ρ := abs_lt.2 ⟨hs1, hs2⟩
    have h32 : (3 / 2 : ℝ) * ρ < η := by linarith
    calc (sgn * u₀) / r * |s₀| ≤ (3 / 2) * |s₀| := by gcongr
      _ ≤ (3 / 2) * ρ := by gcongr
      _ < η := h32
  refine ⟨s_fin, hs_fin_abs, ?_⟩
  rw [← hfl]
  exact Flow.isInvariant_stableSet hX.flow m t₀ hwm'

end Basins

/-- Locate a minimal saddle `q` between two distinct index-0 basins `m₁ ≠ m₂`, together with an
adapted Morse chart `φ` at `q` and arbitrarily small cross-section points on both unstable sides
lying inside `W^s(m₁)` and `W^s(m₂)`. -/
public theorem exists_saddle_target_points
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ (q m₁ m₂ : S) (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f q)
      (i_u i_s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (r : ℝ),
      mfderiv (𝓡 2) 𝓘(ℝ) f q = 0 ∧ manifoldMorseIndex (𝓡 2) f q = 1 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f m₁ = 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f m₂ = 0 ∧ manifoldMorseIndex (𝓡 2) f m₂ = 0 ∧
      m₁ ≠ m₂ ∧ i_u ≠ i_s ∧ φ.weight i_u = -1 ∧ φ.weight i_s = 1 ∧
      (∀ i, i = i_u ∨ i = i_s) ∧
      (∀ y ∈ φ.toChart.source, φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y)) =
        fun i => -(φ.weight i * φ.coord (φ.toChart y) i)) ∧
      0 < r ∧ (∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target) ∧
      (∀ η : ℝ, 0 < η →
        ∃ s₁ s₂ : ℝ, |s₁| < η ∧ |s₂| < η ∧
          φ.toChart.symm (φ.coord.symm (r • Pi.single i_u 1 + s₁ • Pi.single i_s 1)) ∈
            hX.flow.stableSet m₁ ∧
          φ.toChart.symm (φ.coord.symm ((-r) • Pi.single i_u 1 + s₂ • Pi.single i_s 1)) ∈
            hX.flow.stableSet m₂) := by
  obtain ⟨q, hqC, hq_min⟩ := exists_min_saddle_two_closures hf hX h2
  rcases hqC with ⟨hq_crit, hq1, ma, hma, mb, hmb, hmab, hq_ma, hq_mb⟩
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart q hq_crit
  obtain ⟨i_u, i_s, hi_ne, hwu, hws, hall⟩ := exists_saddle_axes φ hq1
  obtain ⟨R, hR, hRT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  set r := R / 2
  have hr : 0 < r := by positivity
  have hrT : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target := fun z hz =>
    hRT z (by dsimp only [r] at hz; linarith)
  have hmem_target : ∀ u s : ℝ, |u| < 2 * r → |s| < 2 * r →
      φ.coord.symm (axisVec i_u i_s u s) ∈ φ.toChart.target := fun u s hu hs =>
    hrT _ (by rw [norm_axisVec hi_ne hall]; exact max_lt hu hs)
  let pt : ℝ → ℝ → S := fun u s => φ.toChart.symm (φ.coord.symm (axisVec i_u i_s u s))
  have hpt_src : ∀ u s, |u| < 2 * r → |s| < 2 * r → pt u s ∈ φ.toChart.source :=
    fun u s hu hs => φ.toChart.map_target (hmem_target u s hu hs)
  have hpt_coord : ∀ u s, |u| < 2 * r → |s| < 2 * r →
      φ.coord (φ.toChart (pt u s)) = axisVec i_u i_s u s := fun u s hu hs => by
    simp only [pt]
    rw [φ.toChart.right_inv (hmem_target u s hu hs), LinearEquiv.apply_symm_apply]
  have hpt_f : ∀ u s, |u| < 2 * r → |s| < 2 * r →
      f (pt u s) = f q + (2 : ℝ)⁻¹ * (s ^ 2 - u ^ 2) := fun u s hu hs => by
    rw [saddle_eq_quadratic φ hi_ne hwu hws hall (hpt_src u s hu hs),
      hpt_coord u s hu hs, axisVec_u hi_ne, axisVec_s hi_ne]
  have hpt_reg : ∀ u s, |u| < 2 * r → |s| < 2 * r → (u ≠ 0 ∨ s ≠ 0) →
      mfderiv (𝓡 2) 𝓘(ℝ) f (pt u s) ≠ 0 := by
    intro u s hu hs hne0 h0
    have hq_eq : pt u s = q := (φ.mfderiv_eq_zero_iff (hpt_src u s hu hs)).1 h0
    have hz0 : axisVec i_u i_s u s = 0 := by
      rw [← hpt_coord u s hu hs, hq_eq, φ.apply_self, map_zero]
    rcases hne0 with hu0 | hs0
    · exact hu0 (by simpa [axisVec_u hi_ne] using congrFun hz0 i_u)
    · exact hs0 (by simpa [axisVec_s hi_ne] using congrFun hz0 i_s)
  have hq_min' : ∀ q', mfderiv (𝓡 2) 𝓘(ℝ) f q' = 0 → manifoldMorseIndex (𝓡 2) f q' = 1 →
      (∃ m₁ m₂, mfderiv (𝓡 2) 𝓘(ℝ) f m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f m₁ = 0 ∧
        mfderiv (𝓡 2) 𝓘(ℝ) f m₂ = 0 ∧ manifoldMorseIndex (𝓡 2) f m₂ = 0 ∧ m₁ ≠ m₂ ∧
        q' ∈ closure (hX.flow.stableSet m₁) ∧ q' ∈ closure (hX.flow.stableSet m₂)) →
      f q ≤ f q' := fun q' h1 h2 ⟨m₁, m₂, hm1, hm2, hm3, hm4, hne, hc1, hc2⟩ =>
    hq_min q' ⟨h1, h2, m₁, ⟨hm1, hm2⟩, m₂, ⟨hm3, hm4⟩, hne, hc1, hc2⟩
  obtain ⟨m₁, hm₁_crit, hm₁_0, U₁, hU₁_open, hy₁U₁, hU₁_disj⟩ :=
    exists_unique_basin_of_below_min_saddle hf hX hq_min'
      (hpt_reg r 0 (by rw [abs_of_pos hr]; linarith) (by simp [hr]) (Or.inl hr.ne'))
      (by rw [hpt_f r 0 (by rw [abs_of_pos hr]; linarith) (by simp [hr])]; nlinarith)
  obtain ⟨m₂, hm₂_crit, hm₂_0, U₂, hU₂_open, hy₂U₂, hU₂_disj⟩ :=
    exists_unique_basin_of_below_min_saddle hf hX hq_min'
      (hpt_reg (-r) 0 (by rw [abs_neg, abs_of_pos hr]; linarith) (by simp [hr])
        (Or.inl (neg_ne_zero.2 hr.ne')))
      (by rw [hpt_f (-r) 0 (by rw [abs_neg, abs_of_pos hr]; linarith) (by simp [hr])]; nlinarith)
  have hcont_pt : ContinuousOn (fun p : ℝ × ℝ => pt p.1 p.2)
      (Ioo (-2 * r) (2 * r) ×ˢ Ioo (-2 * r) (2 * r)) := by
    have hlin : Continuous (fun p : ℝ × ℝ => φ.coord.symm (axisVec i_u i_s p.1 p.2)) :=
      φ.coord.symm.toLinearMap.continuous_of_finiteDimensional.comp
        ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
    exact φ.toChart.continuousOn_symm.comp hlin.continuousOn fun p hp =>
      hmem_target p.1 p.2 (abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩)
        (abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩)
  have hU₁_open_box : IsOpen {p : ℝ × ℝ |
      p ∈ Ioo (-2 * r) (2 * r) ×ˢ Ioo (-2 * r) (2 * r) ∧ pt p.1 p.2 ∈ U₁} :=
    hcont_pt.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo) hU₁_open
  have hU₂_open_box : IsOpen {p : ℝ × ℝ |
      p ∈ Ioo (-2 * r) (2 * r) ×ˢ Ioo (-2 * r) (2 * r) ∧ pt p.1 p.2 ∈ U₂} :=
    hcont_pt.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo) hU₂_open
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.1 hU₁_open_box (r, 0)
    ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hy₁U₁⟩
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.1 hU₂_open_box (-r, 0)
    ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hy₂U₂⟩
  have hm_ne : m₁ ≠ m₂ := by
    intro hmeq
    subst hmeq
    set η := min (min δ₁ δ₂) r
    have hη : 0 < η := by positivity
    let W : Set S := {y ∈ φ.toChart.source |
      |φ.coord (φ.toChart y) i_u| < r ∧ |φ.coord (φ.toChart y) i_s| < η}
    have hW_open : IsOpen W := by
      have hcu : ContinuousOn (fun y => |φ.coord (φ.toChart y) i_u|) φ.toChart.source :=
        ((continuous_apply i_u).comp φ.continuous_coord).comp_continuousOn
          φ.toChart.continuousOn |>.abs
      have hcs : ContinuousOn (fun y => |φ.coord (φ.toChart y) i_s|) φ.toChart.source :=
        ((continuous_apply i_s).comp φ.continuous_coord).comp_continuousOn
          φ.toChart.continuousOn |>.abs
      have h1 := hcu.isOpen_inter_preimage φ.toChart.open_source (isOpen_Iio (a := r))
      have h2 := hcs.isOpen_inter_preimage φ.toChart.open_source (isOpen_Iio (a := η))
      convert h1.inter h2 using 1
      ext y; simp [W]
    have hqW : q ∈ W := ⟨φ.mem_source, by simp [hr, hη]⟩
    have hW_only : ∀ m' : S, mfderiv (𝓡 2) 𝓘(ℝ) f m' = 0 → manifoldMorseIndex (𝓡 2) f m' = 0 →
        m' ≠ m₁ → Disjoint W (hX.flow.stableSet m') := by
      intro m' hm'1 hm'2 hne
      rw [Set.disjoint_left]
      intro y hyW hym'
      set z := φ.coord (φ.toChart y)
      set u₀ := z i_u
      set s₀ := z i_s
      have hu₀_ne : u₀ ≠ 0 := by
        intro hu0
        have hyq : y ∈ hX.flow.stableSet q := by
          refine hX.mem_stableSet_of_forall_coord_eq_zero φ hφ (r := 2 * r) hrT hyW.1 ?_ ?_
          · change ‖z‖ < 2 * r / 2
            rw [← axisVec_eq_self hi_ne hall z, norm_axisVec hi_ne hall]
            have : η ≤ r := min_le_right _ _
            have hmax : max |u₀| |s₀| < r := max_lt hyW.2.1 (hyW.2.2.trans_le this)
            linarith
          · intro i hi
            rcases hall i with rfl | rfl
            · exact hu0
            · rw [hws] at hi; linarith
        have hqm' : q ≠ m' := fun h => by rw [h] at hq1; omega
        exact (hX.flow.disjoint_stableSet hqm').le_bot ⟨hyq, hym'⟩
      set t_ex := Real.log (r / |u₀|)
      have hu₀_pos : 0 < |u₀| := abs_pos.2 hu₀_ne
      have ht_ex_pos : 0 < t_ex := Real.log_pos (by rw [one_lt_div hu₀_pos]; exact hyW.2.1)
      have hstay : ∀ t ∈ uIcc 0 t_ex, φ.coord.symm (φ.linearFlow t z) ∈ φ.toChart.target := by
        intro t ht
        rw [uIcc_of_le ht_ex_pos.le] at ht
        refine hrT _ ?_
        rw [pi_norm_lt_iff (by positivity)]
        intro i
        rcases hall i with rfl | rfl
        · rw [φ.linearFlow_of_weight_eq_neg_one hwu, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos t)]
          have hexp : Real.exp t ≤ r / |u₀| := by
            calc Real.exp t ≤ Real.exp t_ex := Real.exp_le_exp.2 ht.2
              _ = r / |u₀| := Real.exp_log (div_pos hr hu₀_pos)
          have : Real.exp t * |u₀| ≤ r := by
            calc Real.exp t * |u₀| ≤ (r / |u₀|) * |u₀| := by gcongr
              _ = r := div_mul_cancel₀ r hu₀_pos.ne'
          linarith
        · rw [φ.linearFlow_of_weight_eq_one hws, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos (-t))]
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
          have hs_lt : |s₀| < r := hyW.2.2.trans_le (min_le_right _ _)
          have : Real.exp (-t) * |s₀| ≤ |s₀| := by nlinarith [abs_nonneg s₀]
          linarith
      have hflow_ex := hX.flow_toChart_symm_of_forall_mem_uIcc φ hφ hstay
      rw [φ.toChart_symm_coord_symm_coord hyW.1] at hflow_ex
      have hlin_u : φ.linearFlow t_ex z i_u = if 0 < u₀ then r else -r := by
        rw [φ.linearFlow_of_weight_eq_neg_one hwu, Real.exp_log (div_pos hr hu₀_pos)]
        split_ifs with hpos
        · rw [abs_of_pos hpos]; exact div_mul_cancel₀ r hpos.ne'
        · have hneg : u₀ < 0 := lt_of_le_of_ne (not_lt.1 hpos) hu₀_ne
          rw [abs_of_neg hneg]
          change r / -u₀ * u₀ = -r
          field_simp
      have hlin_s_abs : |φ.linearFlow t_ex z i_s| < η := by
        rw [φ.linearFlow_of_weight_eq_one hws, abs_mul, abs_of_pos (Real.exp_pos (-t_ex))]
        have hexp : Real.exp (-t_ex) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        calc Real.exp (-t_ex) * |s₀| ≤ 1 * |s₀| := by gcongr
          _ = |s₀| := one_mul _
          _ < η := hyW.2.2
      have hflow_m' : hX.flow t_ex y ∈ hX.flow.stableSet m' :=
        Flow.isInvariant_stableSet hX.flow m' t_ex hym'
      set s_ex := φ.linearFlow t_ex z i_s
      have hlin_eq : φ.linearFlow t_ex z = axisVec i_u i_s (if 0 < u₀ then r else -r) s_ex := by
        rw [← axisVec_eq_self hi_ne hall (φ.linearFlow t_ex z), hlin_u]
      rw [hlin_eq] at hflow_ex
      split_ifs at hflow_ex with hpos
      · have hdist : dist (r, s_ex) (r, 0) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero]
          exact hlin_s_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        exact (hU₁_disj m' hm'1 hm'2 hne).le_bot
          ⟨hflow_ex ▸ (hδ₁_sub hdist).2, hflow_m'⟩
      · have hdist : dist (-r, s_ex) (-r, 0) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero]
          exact hlin_s_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        exact (hU₂_disj m' hm'1 hm'2 hne).le_bot
          ⟨hflow_ex ▸ (hδ₂_sub hdist).2, hflow_m'⟩
    have hma_eq : ma = m₁ := by
      by_contra hne
      obtain ⟨y, hyW, hyma⟩ := mem_closure_iff_nhds.1 hq_ma _ (hW_open.mem_nhds hqW)
      exact (hW_only ma hma.1 hma.2 hne).le_bot ⟨hyW, hyma⟩
    have hmb_eq : mb = m₁ := by
      by_contra hne
      obtain ⟨y, hyW, hymb⟩ := mem_closure_iff_nhds.1 hq_mb _ (hW_open.mem_nhds hqW)
      exact (hW_only mb hmb.1 hmb.2 hne).le_bot ⟨hyW, hymb⟩
    exact hmab (hma_eq.trans hmb_eq.symm)
  refine ⟨q, m₁, m₂, φ, i_u, i_s, r, hq_crit, hq1, hm₁_crit, hm₁_0, hm₂_crit, hm₂_0, hm_ne,
    hi_ne, hwu, hws, hall, hφ, hr, hrT, fun η hη => ?_⟩
  obtain ⟨s₁, hs₁, hpt₁⟩ := exists_stable_crossSection hf hX φ hi_ne hwu hws hall hφ hr hrT
    (sgn := 1) (Or.inl rfl) hδ₁ hη
    (fun p hp => hδ₁_sub (by simpa [Metric.mem_ball] using hp)) hU₁_disj
  obtain ⟨s₂, hs₂, hpt₂⟩ := exists_stable_crossSection hf hX φ hi_ne hwu hws hall hφ hr hrT
    (sgn := -1) (Or.inr rfl) hδ₂ hη
    (fun p hp => hδ₂_sub (by simpa [Metric.mem_ball] using hp)) hU₂_disj
  exact ⟨s₁, s₂, hs₁, hs₂, by simpa [axisVec] using hpt₁, by simpa [axisVec] using hpt₂⟩

end TauCeti
