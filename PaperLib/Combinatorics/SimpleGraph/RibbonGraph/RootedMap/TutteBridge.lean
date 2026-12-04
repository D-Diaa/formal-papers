module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.TutteSplice

/-!
# Base Case and Bridge Fibers for Tutte's Multi-Marked Recurrence

This module establishes the one-edge base case (`markedMapCount_succ_zero`), the spliced
parameterization `SplicedMap` with its six-way topological regime partition `regimeOf`, and the
exact fiber counts for regimes `0` (leaf at `0`), `1` (leaf at `1`), and `2` (bridge).
-/

public section

namespace PaperLib.RootedMap

open Equiv TauCeti
open scoped Nat

/-! ### 1. Base Case `n = 0` (`markedMapCount g 1 S d₀ ds`) -/

section BaseCase

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma faceOf_congr {n : ℕ} {σ : Perm (Fin (2 * n))} {a b : Fin (2 * n)} (h : a = b) :
    (dartRibbonGraph n σ).faceOf a = (dartRibbonGraph n σ).faceOf b :=
  h ▸ rfl

lemma faceDegree_congr {n : ℕ} {σ : Perm (Fin (2 * n))} {a b : Fin (2 * n)} (h : a = b) :
    (dartRibbonGraph n σ).faceDegree ((dartRibbonGraph n σ).faceOf a) =
      (dartRibbonGraph n σ).faceDegree ((dartRibbonGraph n σ).faceOf b) :=
  h ▸ rfl

private lemma dartEdgeInvolution_one_eq_swap :
    dartEdgeInvolution 1 = Equiv.swap (0 : Fin 2) 1 := by
  apply Equiv.ext; intro x
  rcases fin_two_cases x with rfl | rfl
  · apply Fin.ext; rw [dartEdgeInvolution_val]; simp
  · apply Fin.ext; rw [dartEdgeInvolution_val]; simp

private lemma perm_fin2_cases (σ : Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  by_cases h0 : σ 0 = 0
  · left
    apply Equiv.ext; intro x
    rcases fin_two_cases x with rfl | rfl
    · exact h0
    · have h1 : σ 1 ≠ 0 := fun h ↦ by
        have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
      exact (fin_two_cases (σ 1)).resolve_left h1
  · right
    have h0' : σ 0 = 1 := (fin_two_cases (σ 0)).resolve_left h0
    apply Equiv.ext; intro x
    rcases fin_two_cases x with rfl | rfl
    · simpa using h0'
    · have h1 : σ 1 ≠ 1 := fun h ↦ by
        have := σ.injective (h.trans h0'.symm); exact absurd this (by decide)
      simpa using (fin_two_cases (σ 1)).resolve_right h1

private lemma one_edge_id_props :
    let M := dartRibbonGraph 1 (1 : Perm (Fin 2))
    IsCellularDartRotation 0 1 (1 : Perm (Fin 2)) ∧
    M.faceOf (1 : Fin 2) = M.faceOf (0 : Fin 2) ∧
    M.faceDegree (M.faceOf (0 : Fin 2)) = 2 := by
  intro M
  have hfp_dart : dartFacePerm 1 (1 : Perm (Fin 2)) = Equiv.swap (0 : Fin 2) 1 := by
    change (1 : Perm (Fin 2))⁻¹ * dartEdgeInvolution 1 = Equiv.swap 0 1
    rw [inv_one, one_mul, dartEdgeInvolution_one_eq_swap]
  have hfp_eq : M.facePerm = dartFacePerm 1 (1 : Perm (Fin 2)) :=
    (dartFacePerm_eq_facePerm 1 1).symm
  have h01 : M.faceOf (1 : Fin 2) = M.faceOf (0 : Fin 2) := by
    refine (M.faceOf_eq_faceOf_iff (d := (1 : Fin 2)) (d' := (0 : Fin 2))).mpr ?_
    refine ⟨1, ?_⟩
    rw [zpow_one]
    have h := congrArg (fun ρ : Perm (Fin 2) ↦ ρ 1) (hfp_eq.trans hfp_dart)
    exact h.trans (by simp)
  have hdeg : M.faceDegree (M.faceOf (0 : Fin 2)) = 2 := by
    rw [M.faceDegree_faceOf_eq_minimalPeriod (d := (0 : Fin 2))]
    have hmp : Function.minimalPeriod M.facePerm (0 : Fin 2) =
        Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) (0 : Fin 2) :=
      congrArg (fun ρ : Perm (Fin 2) ↦ Function.minimalPeriod ρ 0) (hfp_eq.trans hfp_dart)
    rw [hmp]
    have h1 : (Equiv.swap (0 : Fin 2) 1)^[1] 0 ≠ 0 := by decide
    have h2 : (Equiv.swap (0 : Fin 2) 1)^[2] 0 = 0 := by decide
    have hpos : 0 < Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 0 :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        ((Equiv.swap (0 : Fin 2) 1).injective.mem_periodicPts 0)
    have hdvd : Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 0 ∣ 2 :=
      Function.IsPeriodicPt.minimalPeriod_dvd h2
    have hne1 : Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 0 ≠ 1 := fun heq ↦
      h1 (by simpa [heq] using
        Function.iterate_minimalPeriod (f := Equiv.swap (0 : Fin 2) 1) (x := 0))
    have hle : Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 0 ≤ 2 :=
      Nat.le_of_dvd (by omega) hdvd
    omega
  have hD_cases : ∀ x : M.D, x = ((0 : Fin 2) : M.D) ∨ x = ((1 : Fin 2) : M.D) :=
    fun x ↦ fin_two_cases x
  have hconn : M.IsConnected := by
    rw [M.isConnected_iff_componentCount_eq_one, M.componentCount_def, ← Nat.card_eq_fintype_card,
      Nat.card_eq_one_iff_unique]
    have hc01 : M.componentOf (1 : Fin 2) = M.componentOf (0 : Fin 2) := by
      have hr : M.edgeRev (0 : Fin 2) = (1 : Fin 2) := by
        change dartEdgeInvolution 1 0 = 1; rw [dartEdgeInvolution_one_eq_swap]; simp
      have h := M.componentOf_edgeRev (0 : Fin 2)
      rwa [hr] at h
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨M.componentOf (0 : Fin 2)⟩⟩
    obtain ⟨x₁, rfl⟩ := M.componentOf_surjective c₁
    obtain ⟨x₂, rfl⟩ := M.componentOf_surjective c₂
    rcases hD_cases x₁ with rfl | rfl <;> rcases hD_cases x₂ with rfl | rfl
    · rfl
    · exact hc01.symm
    · exact hc01
    · rfl
  have hF : M.faceCount = 1 := by
    rw [M.faceCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun f₁ f₂ ↦ ?_⟩, ⟨M.faceOf (0 : Fin 2)⟩⟩
    obtain ⟨x₁, rfl⟩ := M.faceOf_surjective f₁
    obtain ⟨x₂, rfl⟩ := M.faceOf_surjective f₂
    rcases hD_cases x₁ with rfl | rfl <;> rcases hD_cases x₂ with rfl | rfl
    · rfl
    · exact h01.symm
    · exact h01
    · rfl
  have hV : M.vertexCount = 2 := by
    have hle : M.vertexCount ≤ 2 := by
      rw [M.vertexCount_def]
      have h1 : Fintype.card M.Vertex ≤ Fintype.card M.D :=
        Fintype.card_le_of_surjective M.vertexOf M.vertexOf_surjective
      exact h1.trans (by rw [show Fintype.card M.D = Fintype.card (Fin 2) from rfl]; simp)
    have hne : M.vertexOf (0 : Fin 2) ≠ M.vertexOf (1 : Fin 2) := fun h ↦ by
      have hsc := (M.vertexOf_eq_vertexOf_iff (d := (0 : Fin 2)) (d' := (1 : Fin 2))).mp h
      obtain ⟨k, hk⟩ := hsc
      change ((1 : Perm (Fin 2)) ^ k) 0 = 1 at hk
      simp at hk
    have hge : 2 ≤ M.vertexCount := by
      rw [M.vertexCount_def]
      have hsub : ({M.vertexOf (0 : Fin 2), M.vertexOf (1 : Fin 2)} : Finset M.Vertex) ⊆
          Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne, Finset.card_univ] at hc
      exact hc
    omega
  refine ⟨?_, h01, hdeg⟩
  rw [isCellularDartRotation_iff_isConnected_and_genus_eq (by omega)]
  refine ⟨hconn, ?_⟩
  have hχ := hconn.two_sub_two_mul_genus
  have hχ_def : M.eulerChar = (M.vertexCount : ℤ) - (M.edgeCount : ℤ) + (M.faceCount : ℤ) := rfl
  have hE : M.edgeCount = 1 := edgeCount_dartRibbonGraph 1 1
  change M.genus = 0
  omega

private lemma one_edge_swap_props :
    let σ := Equiv.swap (0 : Fin 2) 1
    let M := dartRibbonGraph 1 σ
    IsCellularDartRotation 0 1 σ ∧
    M.faceOf (1 : Fin 2) ≠ M.faceOf (0 : Fin 2) ∧
    M.faceDegree (M.faceOf (0 : Fin 2)) = 1 ∧
    M.faceDegree (M.faceOf (1 : Fin 2)) = 1 := by
  intro σ M
  have hfp_dart : dartFacePerm 1 σ = 1 := by
    change σ⁻¹ * dartEdgeInvolution 1 = 1
    rw [dartEdgeInvolution_one_eq_swap]
    exact inv_mul_cancel σ
  have hfp_eq : M.facePerm = dartFacePerm 1 σ := (dartFacePerm_eq_facePerm 1 σ).symm
  have h01 : M.faceOf (1 : Fin 2) ≠ M.faceOf (0 : Fin 2) := fun h ↦ by
    have hsc := (M.faceOf_eq_faceOf_iff (d := (1 : Fin 2)) (d' := (0 : Fin 2))).mp h
    obtain ⟨k, hk⟩ := hsc
    have h1 : (M.facePerm ^ k) (1 : Fin 2) = ((1 : Perm (Fin 2)) ^ k) (1 : Fin 2) :=
      congrArg (fun ρ : Perm (Fin 2) ↦ (ρ ^ k) 1) (hfp_eq.trans hfp_dart)
    rw [h1] at hk
    simp only [one_zpow, Perm.coe_one, id_eq] at hk
    exact absurd (show (1 : Fin 2) = 0 from hk) (by decide)
  have hdeg0 : M.faceDegree (M.faceOf (0 : Fin 2)) = 1 := by
    rw [M.faceDegree_faceOf_eq_minimalPeriod (d := (0 : Fin 2))]
    have hmp : Function.minimalPeriod M.facePerm (0 : Fin 2) =
        Function.minimalPeriod (1 : Perm (Fin 2)) (0 : Fin 2) :=
      congrArg (fun ρ : Perm (Fin 2) ↦ Function.minimalPeriod ρ 0) (hfp_eq.trans hfp_dart)
    rw [hmp]
    exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
  have hdeg1 : M.faceDegree (M.faceOf (1 : Fin 2)) = 1 := by
    rw [M.faceDegree_faceOf_eq_minimalPeriod (d := (1 : Fin 2))]
    have hmp : Function.minimalPeriod M.facePerm (1 : Fin 2) =
        Function.minimalPeriod (1 : Perm (Fin 2)) (1 : Fin 2) :=
      congrArg (fun ρ : Perm (Fin 2) ↦ Function.minimalPeriod ρ 1) (hfp_eq.trans hfp_dart)
    rw [hmp]
    exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
  have hD_cases : ∀ x : M.D, x = ((0 : Fin 2) : M.D) ∨ x = ((1 : Fin 2) : M.D) :=
    fun x ↦ fin_two_cases x
  have hconn : M.IsConnected := by
    rw [M.isConnected_iff_componentCount_eq_one, M.componentCount_def, ← Nat.card_eq_fintype_card,
      Nat.card_eq_one_iff_unique]
    have hc01 : M.componentOf (1 : Fin 2) = M.componentOf (0 : Fin 2) := by
      have hr : M.edgeRev (0 : Fin 2) = (1 : Fin 2) := by
        change dartEdgeInvolution 1 0 = 1; rw [dartEdgeInvolution_one_eq_swap]; simp
      have h := M.componentOf_edgeRev (0 : Fin 2)
      rwa [hr] at h
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨M.componentOf (0 : Fin 2)⟩⟩
    obtain ⟨x₁, rfl⟩ := M.componentOf_surjective c₁
    obtain ⟨x₂, rfl⟩ := M.componentOf_surjective c₂
    rcases hD_cases x₁ with rfl | rfl <;> rcases hD_cases x₂ with rfl | rfl
    · rfl
    · exact hc01.symm
    · exact hc01
    · rfl
  have hV : M.vertexCount = 1 := by
    rw [M.vertexCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
    have hv01 : M.vertexOf (1 : Fin 2) = M.vertexOf (0 : Fin 2) :=
      (M.vertexOf_eq_vertexOf_iff (d := (1 : Fin 2)) (d' := (0 : Fin 2))).mpr
        ⟨1, by change σ 1 = 0; simp [σ]⟩
    refine ⟨⟨fun v₁ v₂ ↦ ?_⟩, ⟨M.vertexOf (0 : Fin 2)⟩⟩
    obtain ⟨x₁, rfl⟩ := M.vertexOf_surjective v₁
    obtain ⟨x₂, rfl⟩ := M.vertexOf_surjective v₂
    rcases hD_cases x₁ with rfl | rfl <;> rcases hD_cases x₂ with rfl | rfl
    · rfl
    · exact hv01.symm
    · exact hv01
    · rfl
  have hF : M.faceCount = 2 := by
    have hle : M.faceCount ≤ 2 := by
      rw [M.faceCount_def]
      have h1 : Fintype.card M.Face ≤ Fintype.card M.D :=
        Fintype.card_le_of_surjective M.faceOf M.faceOf_surjective
      exact h1.trans (by rw [show Fintype.card M.D = Fintype.card (Fin 2) from rfl]; simp)
    have hge : 2 ≤ M.faceCount := by
      rw [M.faceCount_def]
      have hsub : ({M.faceOf (1 : Fin 2), M.faceOf (0 : Fin 2)} : Finset M.Face) ⊆
          Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair h01, Finset.card_univ] at hc
      exact hc
    omega
  refine ⟨?_, h01, hdeg0, hdeg1⟩
  rw [isCellularDartRotation_iff_isConnected_and_genus_eq (by omega)]
  refine ⟨hconn, ?_⟩
  have hχ := hconn.two_sub_two_mul_genus
  have hχ_def : M.eulerChar = (M.vertexCount : ℤ) - (M.edgeCount : ℤ) + (M.faceCount : ℤ) := rfl
  have hE : M.edgeCount = 1 := edgeCount_dartRibbonGraph 1 σ
  change M.genus = 0
  omega

/-- Base case `n = 0` of the multi-marked Tutte recurrence. -/
lemma markedMapCount_succ_zero (g : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ)
    {j₀ : ℕ} (_hj₀ : j₀ ∉ S) :
    markedMapCount g 1 S d₀ ds =
      (if 2 ≤ d₀ then
        ∑ n₁ ∈ Finset.range 1, ∑ g₁ ∈ Finset.range (g + 1),
          ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            markedMapCount g₁ n₁ S₁ a ds *
              markedMapCount (g - g₁) (0 - n₁) (S \ S₁) (d₀ - 2 - a) ds
      else 0) +
      (if 1 ≤ g ∧ 2 ≤ d₀ then
        ∑ a ∈ Finset.range (d₀ - 1),
          markedMapCount (g - 1) 0 (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a))
      else 0) +
      (if 1 ≤ d₀ then
        ∑ m ∈ Finset.Ico (d₀ - 1) 1, markedMapCount g 0 S m ds
      else 0) +
      (if 1 ≤ d₀ then
        ∑ j ∈ S, (ds j : ℚ) * markedMapCount g 0 (S.erase j) (d₀ + ds j - 2) ds
      else 0) := by
  classical
  have hT2 : (if 1 ≤ g ∧ 2 ≤ d₀ then
      ∑ a ∈ Finset.range (d₀ - 1),
        markedMapCount (g - 1) 0 (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a))
      else 0) = 0 := by
    split_ifs with h
    · apply Finset.sum_eq_zero
      intro a _
      rw [markedMapCount_zero]
      simp [Finset.insert_ne_empty]
    · rfl
  have hT1 : (if 2 ≤ d₀ then
      ∑ n₁ ∈ Finset.range 1, ∑ g₁ ∈ Finset.range (g + 1),
        ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
          markedMapCount g₁ n₁ S₁ a ds *
            markedMapCount (g - g₁) (0 - n₁) (S \ S₁) (d₀ - 2 - a) ds
      else 0) = if g = 0 ∧ S = ∅ ∧ d₀ = 2 then 1 else 0 := by
    split_ifs with hd hgsd
    · obtain ⟨rfl, rfl, rfl⟩ := hgsd
      simp [markedMapCount_zero]
    · simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, markedMapCount_zero]
      apply Finset.sum_eq_zero; intro g₁ _
      apply Finset.sum_eq_zero; intro S₁ hS1
      apply Finset.sum_eq_zero; intro a _
      split_ifs with h1 h2
      · exfalso
        have hS : S = ∅ := by
          have := Finset.mem_powerset.mp hS1
          rw [h1.2.1, Finset.sdiff_empty] at h2
          exact h2.2.1
        exact hgsd ⟨by omega, hS, by omega⟩
      all_goals simp
    · exfalso; omega
    · rfl
  have hT3 : (if 1 ≤ d₀ then
      ∑ m ∈ Finset.Ico (d₀ - 1) 1, markedMapCount g 0 S m ds
      else 0) = if g = 0 ∧ S = ∅ ∧ d₀ = 1 then 1 else 0 := by
    split_ifs with hd hgsd
    · obtain ⟨rfl, rfl, rfl⟩ := hgsd
      simp [markedMapCount_zero]
    · by_cases hd1 : d₀ = 1
      · subst hd1
        simp only [Nat.sub_self, show Finset.Ico 0 1 = {0} from rfl, Finset.sum_singleton,
          markedMapCount_zero]
        split_ifs with h
        · exfalso; exact hgsd ⟨h.1, h.2.1, rfl⟩
        · rfl
      · have hemp : Finset.Ico (d₀ - 1) 1 = ∅ := Finset.Ico_eq_empty (by omega)
        simp [hemp]
    · exfalso; omega
    · rfl
  have hT4 : (if 1 ≤ d₀ then
      ∑ j ∈ S, (ds j : ℚ) * markedMapCount g 0 (S.erase j) (d₀ + ds j - 2) ds
      else 0) = if g = 0 ∧ d₀ = 1 ∧ ∃ j, S = {j} ∧ ds j = 1 then 1 else 0 := by
    split_ifs with hd hcond
    · obtain ⟨rfl, rfl, j, rfl, hdj⟩ := hcond
      simp [markedMapCount_zero, hdj]
    · apply Finset.sum_eq_zero; intro j hj
      rw [markedMapCount_zero]
      split_ifs with h
      · by_cases hdj : ds j = 0
        · simp [hdj]
        · exfalso
          have hS : S = {j} := by
            ext x
            simp only [Finset.mem_singleton]
            constructor
            · intro hx
              by_contra hne
              have hx' : x ∈ S.erase j := Finset.mem_erase.mpr ⟨hne, hx⟩
              rw [h.2.1] at hx'; exact Finset.notMem_empty x hx'
            · rintro rfl; exact hj
          exact hcond ⟨h.1, by omega, j, hS, by omega⟩
      · simp
    · exfalso; omega
    · rfl
  rw [hT1, hT2, hT3, hT4, markedMapCount_of_pos g (by omega : 0 < 1)]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one, Nat.cast_one, div_one, add_zero]
  have hid := one_edge_id_props
  have hsw := one_edge_swap_props
  by_cases hg : g = 0
  · subst hg
    by_cases hd2 : d₀ = 2
    · subst hd2
      by_cases hS : S = ∅
      · subst hS
        simp only [true_and, ↓reduceIte, OfNat.ofNat_ne_one, false_and, add_zero]
        have huniq : Nat.card (LabeledMarkedMap 0 1 (by omega) ∅ 2 ds) = 1 := by
          rw [Nat.card_eq_one_iff_unique]
          refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨1, fun i ↦ absurd i.2 (Finset.notMem_empty _),
            hid.1, hid.2.2, fun i ↦ absurd i.2 (Finset.notMem_empty _),
            fun i _ _ ↦ absurd i.2 (Finset.notMem_empty _),
            fun i ↦ absurd i.2 (Finset.notMem_empty _)⟩⟩⟩
          have ha : a.rot = 1 := by
            rcases perm_fin2_cases a.rot with h | h
            · exact h
            · have hd := a.rootFaceDegree; rw [h] at hd
              exact absurd (hsw.2.2.1.symm.trans hd) (by omega)
          have hb : b.rot = 1 := by
            rcases perm_fin2_cases b.rot with h | h
            · exact h
            · have hd := b.rootFaceDegree; rw [h] at hd
              exact absurd (hsw.2.2.1.symm.trans hd) (by omega)
          refine LabeledMarkedMap.ext (ha.trans hb.symm) ?_
          funext i; exact absurd i.2 (Finset.notMem_empty _)
        simp [huniq]
      · simp only [true_and, hS, false_and, ↓reduceIte, OfNat.ofNat_ne_one, add_zero]
        have hemp : IsEmpty (LabeledMarkedMap 0 1 (by omega) S 2 ds) := ⟨fun a ↦ by
          rcases perm_fin2_cases a.rot with h | h
          · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
            have hne := a.marks_ne_root ⟨j, hj⟩
            rw [h] at hne
            rcases fin_two_cases (a.marks ⟨j, hj⟩) with hm | hm
            · exact hne (faceOf_congr hm)
            · exact hne ((faceOf_congr hm).trans hid.2.1)
          · have hdeg := a.rootFaceDegree; rw [h] at hdeg
            exact absurd (hsw.2.2.1.symm.trans hdeg) (by omega)⟩
        rw [Nat.card_eq_zero.mpr (Or.inl hemp)]; simp
    · by_cases hd1 : d₀ = 1
      · subst hd1
        by_cases hS : S = ∅
        · subst hS
          simp only [true_and, OfNat.one_ne_ofNat, and_false, ↓reduceIte, zero_add,
            Finset.empty_ne_singleton, false_and, exists_false, add_zero]
          have huniq : Nat.card (LabeledMarkedMap 0 1 (by omega) ∅ 1 ds) = 1 := by
            rw [Nat.card_eq_one_iff_unique]
            refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨Equiv.swap 0 1, fun i ↦ absurd i.2 (Finset.notMem_empty _),
              hsw.1, hsw.2.2.1, fun i ↦ absurd i.2 (Finset.notMem_empty _),
              fun i _ _ ↦ absurd i.2 (Finset.notMem_empty _),
              fun i ↦ absurd i.2 (Finset.notMem_empty _)⟩⟩⟩
            have ha : a.rot = Equiv.swap 0 1 := by
              rcases perm_fin2_cases a.rot with h | h
              · have hd := a.rootFaceDegree; rw [h] at hd
                exact absurd (hid.2.2.symm.trans hd) (by omega)
              · exact h
            have hb : b.rot = Equiv.swap 0 1 := by
              rcases perm_fin2_cases b.rot with h | h
              · have hd := b.rootFaceDegree; rw [h] at hd
                exact absurd (hid.2.2.symm.trans hd) (by omega)
              · exact h
            refine LabeledMarkedMap.ext (ha.trans hb.symm) ?_
            funext i; exact absurd i.2 (Finset.notMem_empty _)
          simp [huniq]
        · by_cases hsing : ∃ j, S = {j} ∧ ds j = 1
          · obtain ⟨j, rfl, hdj⟩ := hsing
            have hsing' : ∃ j', ({j} : Finset ℕ) = {j'} ∧ ds j' = 1 := ⟨j, rfl, hdj⟩
            simp only [true_and, Finset.singleton_ne_empty, OfNat.one_ne_ofNat, false_and,
              ↓reduceIte, zero_add, hsing']
            have huniq : Nat.card (LabeledMarkedMap 0 1 (by omega) {j} 1 ds) = 1 := by
              rw [Nat.card_eq_one_iff_unique]
              refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨Equiv.swap 0 1, fun _ ↦ 1,
                hsw.1, hsw.2.2.1, fun _ ↦ hsw.2.1,
                fun i₁ i₂ _ ↦ Subtype.ext (by
                  have h1 := Finset.mem_singleton.mp i₁.2
                  have h2 := Finset.mem_singleton.mp i₂.2
                  exact h1.trans h2.symm),
                fun i ↦ by
                  rw [hsw.2.2.2, Finset.mem_singleton.mp i.2, hdj]⟩⟩⟩
              have ha : a.rot = Equiv.swap 0 1 := by
                rcases perm_fin2_cases a.rot with h | h
                · have hd := a.rootFaceDegree; rw [h] at hd
                  exact absurd (hid.2.2.symm.trans hd) (by omega)
                · exact h
              have hb : b.rot = Equiv.swap 0 1 := by
                rcases perm_fin2_cases b.rot with h | h
                · have hd := b.rootFaceDegree; rw [h] at hd
                  exact absurd (hid.2.2.symm.trans hd) (by omega)
                · exact h
              refine LabeledMarkedMap.ext (ha.trans hb.symm) ?_
              funext i
              have hma : a.marks i = 1 :=
                (fin_two_cases (a.marks i)).resolve_left
                  (fun h0 ↦ a.marks_ne_root i (faceOf_congr h0))
              have hmb : b.marks i = 1 :=
                (fin_two_cases (b.marks i)).resolve_left
                  (fun h0 ↦ b.marks_ne_root i (faceOf_congr h0))
              exact hma.trans hmb.symm
            simp [huniq]
          · simp only [true_and, hS, hsing, OfNat.one_ne_ofNat, false_and, ↓reduceIte, add_zero]
            have hemp : IsEmpty (LabeledMarkedMap 0 1 (by omega) S 1 ds) := ⟨fun a ↦ by
              rcases perm_fin2_cases a.rot with h | h
              · have hdeg := a.rootFaceDegree; rw [h] at hdeg
                exact absurd (hid.2.2.symm.trans hdeg) (by omega)
              · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
                have hm : ∀ i : S, a.marks i = 1 := fun i ↦
                  (fin_two_cases (a.marks i)).resolve_left
                    (fun h0 ↦ a.marks_ne_root i (faceOf_congr h0))
                have hS_eq : S = {j} := by
                  ext x
                  simp only [Finset.mem_singleton]
                  constructor
                  · intro hx
                    have heq := a.marks_inj ⟨x, hx⟩ ⟨j, hj⟩
                      ((faceOf_congr (hm ⟨x, hx⟩)).trans (faceOf_congr (hm ⟨j, hj⟩)).symm)
                    exact congrArg (fun z : S ↦ z.1) heq
                  · rintro rfl; exact hj
                have hdj : ds j = 1 := by
                  have hdeg := a.marks_degree ⟨j, hj⟩
                  rw [h] at hdeg
                  have hd := (faceDegree_congr (hm ⟨j, hj⟩)).symm.trans hdeg
                  exact (hsw.2.2.2.symm.trans hd).symm
                exact hsing ⟨j, hS_eq, hdj⟩⟩
            rw [Nat.card_eq_zero.mpr (Or.inl hemp)]; simp
      · simp only [hd2, hd1, and_false, false_and, ↓reduceIte, add_zero]
        have hemp : IsEmpty (LabeledMarkedMap 0 1 (by omega) S d₀ ds) := ⟨fun a ↦ by
          rcases perm_fin2_cases a.rot with h | h
          · have hd := a.rootFaceDegree; rw [h] at hd; exact hd2 (hd.symm.trans hid.2.2)
          · have hd := a.rootFaceDegree; rw [h] at hd; exact hd1 (hd.symm.trans hsw.2.2.1)⟩
        rw [Nat.card_eq_zero.mpr (Or.inl hemp)]; simp
  · simp only [hg, false_and, ↓reduceIte, add_zero]
    have hemp : IsEmpty (LabeledMarkedMap g 1 (by omega) S d₀ ds) := ⟨fun a ↦ by
      have hg0 : (dartRibbonGraph 1 a.rot).genus = 0 := by
        rcases perm_fin2_cases a.rot with h | h
        · rw [h]
          exact ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hid.1).2
        · rw [h]
          exact ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hsw.1).2
      have hgg :=
        ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp a.isCellular).2
      exact hg (hgg.symm.trans hg0)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]; simp

end BaseCase

/-! ### 2. Spliced Parameterization and Six-Way Partition for `n ≥ 1` -/

section SplicedPartition

/-- Unnormalized count of `LabeledMarkedMap` (zero for `n = 0`), avoiding dependent positivity
arguments inside sums. -/
noncomputable def rawCount (g n : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) : ℕ :=
  if h : 0 < n then Nat.card (LabeledMarkedMap g n h S d₀ ds) else 0

lemma rawCount_of_pos (g : ℕ) {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    rawCount g n S d₀ ds = Nat.card (LabeledMarkedMap g n hn S d₀ ds) := by
  simp [rawCount, hn]

lemma card_labeledMarkedMapAt_eq_rawCount (g : ℕ) {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (u : Fin (2 * n)) (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card (LabeledMarkedMapAt g n S u d₀ ds) = rawCount g n S d₀ ds := by
  rw [rawCount_of_pos g hn, card_labeledMarkedMapAt g n hn]

/-- Bijection between dart rotations and face permutations on `n` edges. -/
private noncomputable def dartFacePermEquiv (n : ℕ) :
    Perm (Fin (2 * n)) ≃ Perm (Fin (2 * n)) where
  toFun τ := dartFacePerm n τ
  invFun ρ := (ρ * dartEdgeInvolution n)⁻¹
  left_inv τ := by
    change ((τ⁻¹ * dartEdgeInvolution n) * dartEdgeInvolution n)⁻¹ = τ
    rw [mul_assoc, dartEdgeInvolution_mul_self, mul_one, inv_inv]
  right_inv ρ := by
    change ((ρ * dartEdgeInvolution n)⁻¹)⁻¹ * dartEdgeInvolution n = ρ
    rw [inv_inv, mul_assoc, dartEdgeInvolution_mul_self, mul_one]

/-- Bijection between `(w, v, τ)` and `σ = spliceSigma n w v τ`. -/
private noncomputable def spliceEquiv (n : ℕ) :
    Fin (2 * (n + 1)) × {z : Fin (2 * (n + 1)) // z ≠ 0} × Perm (Fin (2 * n)) ≃
      Perm (Fin (2 * (n + 1))) :=
  ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (dartFacePermEquiv n))).trans
    ((psiSpliceEquiv n).trans
      { toFun := sigmaOfPsi n
        invFun := psiOfSigma n
        left_inv := psiOfSigma_sigmaOfPsi n
        right_inv := sigmaOfPsi_psiOfSigma n })

private lemma spliceEquiv_apply (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) :
    spliceEquiv n (w, v, τ) = spliceSigma n w v τ := by
  have h1 : dartFacePerm (n + 1) (spliceEquiv n (w, v, τ)) =
      dartFacePerm (n + 1) (spliceSigma n w v τ) := by
    rw [splice_dartFacePerm]
    change dartFacePerm (n + 1) (sigmaOfPsi n (psiSpliceEquiv n (w, v, dartFacePerm n τ))) = _
    rw [dartFacePerm_sigmaOfPsi, psiSpliceEquiv_apply]
    group
  exact (dartFacePermEquiv (n + 1)).injective h1

/-- Spliced presentation of `LabeledMarkedMap g (n + 1) _ S d₀ ds`. -/
@[ext]
structure SplicedMap (g n : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) : Type where
  /-- First splice attachment dart `w`. -/
  w : Fin (2 * (n + 1))
  /-- Second splice attachment dart `v ≠ 0`. -/
  v : {z : Fin (2 * (n + 1)) // z ≠ 0}
  /-- Smaller-map dart rotation permutation `τ`. -/
  τ : Perm (Fin (2 * n))
  /-- Marked darts for the additional distinguished faces indexed by `S`. -/
  marks : S → Fin (2 * (n + 1))
  /-- Cellular genus-`g` condition on `spliceSigma n w v τ`. -/
  isCellular : IsCellularDartRotation g (n + 1) (spliceSigma n w v τ)
  /-- Root face degree equals `d₀`. -/
  rootFaceDegree : (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).faceDegree
      ((dartRibbonGraph (n + 1) (spliceSigma n w v τ)).faceOf (0 : Fin (2 * (n + 1)))) = d₀
  /-- Marked faces are distinct from the root face. -/
  marks_ne_root : ∀ i : S, (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).faceOf (marks i) ≠
      (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).faceOf (0 : Fin (2 * (n + 1)))
  /-- Marked faces are pairwise distinct. -/
  marks_inj : ∀ i j : S, (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).faceOf (marks i) =
      (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).faceOf (marks j) → i = j
  /-- Marked face degrees match `ds`. -/
  marks_degree : ∀ i : S, (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).faceDegree
      ((dartRibbonGraph (n + 1) (spliceSigma n w v τ)).faceOf (marks i)) = ds i.1

noncomputable instance instFiniteSplicedMap (g n : ℕ) (S : Finset ℕ) (d₀ : ℕ)
    (ds : ℕ → ℕ) : Finite (SplicedMap g n S d₀ ds) :=
  Finite.of_injective (fun x ↦ (x.w, x.v, x.τ, x.marks)) (fun a b h ↦ by
    simp only [Prod.mk.injEq] at h
    exact SplicedMap.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

lemma card_splicedMap_eq (g n : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card (SplicedMap g n S d₀ ds) =
      Nat.card (LabeledMarkedMap g (n + 1) (Nat.succ_pos n) S d₀ ds) := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨spliceSigma n x.w x.v x.τ, x.marks, x.isCellular, x.rootFaceDegree,
        x.marks_ne_root, x.marks_inj, x.marks_degree⟩
      invFun := fun y ↦
        let q := (spliceEquiv n).symm y.rot
        have hq : spliceSigma n q.1 q.2.1 q.2.2 = y.rot := by
          rw [← spliceEquiv_apply]; exact (spliceEquiv n).apply_symm_apply y.rot
        ⟨q.1, q.2.1, q.2.2, y.marks, by rw [hq]; exact y.isCellular,
          by rw [hq]; exact y.rootFaceDegree, by rw [hq]; exact y.marks_ne_root,
          by rw [hq]; exact y.marks_inj, by rw [hq]; exact y.marks_degree⟩
      left_inv := fun x ↦ by
        dsimp only
        have hq : (spliceEquiv n).symm (spliceSigma n x.w x.v x.τ) = (x.w, x.v, x.τ) := by
          rw [← spliceEquiv_apply]; exact (spliceEquiv n).symm_apply_apply (x.w, x.v, x.τ)
        exact SplicedMap.ext (congrArg Prod.fst hq) (congrArg (fun p ↦ p.2.1) hq)
          (congrArg (fun p ↦ p.2.2) hq) rfl
      right_inv := fun y ↦ by
        dsimp only
        refine LabeledMarkedMap.ext ?_ rfl
        dsimp only
        rw [← spliceEquiv_apply]; exact (spliceEquiv n).apply_symm_apply y.rot }

/-- Six-way topological regime classifier on `SplicedMap`. -/
noncomputable def regimeOf {g n : ℕ} {S : Finset ℕ} {d₀ : ℕ} {ds : ℕ → ℕ}
    (x : SplicedMap g n S d₀ ds) : Fin 6 := by
  classical
  let M := dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)
  exact
    if x.w = 0 then 0
    else if x.v.1 = 1 then 1
    else if M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) then
      if (dartRibbonGraph n x.τ).IsConnected then 3 else 2
    else
      if ∃ j : S, M.faceOf (x.marks j) = M.faceOf (1 : Fin (2 * (n + 1))) then 5 else 4

lemma regimeOf_eq_zero_iff {g n : ℕ} {S : Finset ℕ} {d₀ : ℕ} {ds : ℕ → ℕ}
    (x : SplicedMap g n S d₀ ds) : regimeOf x = 0 ↔ x.w = 0 := by
  classical
  unfold regimeOf
  dsimp only
  split_ifs <;> simp_all

lemma regimeOf_eq_one_iff {g n : ℕ} {S : Finset ℕ} {d₀ : ℕ} {ds : ℕ → ℕ}
    (x : SplicedMap g n S d₀ ds) : regimeOf x = 1 ↔ x.w ≠ 0 ∧ x.v.1 = 1 := by
  classical
  unfold regimeOf
  dsimp only
  split_ifs <;> simp_all

lemma regimeOf_eq_two_iff {g n : ℕ} {S : Finset ℕ} {d₀ : ℕ} {ds : ℕ → ℕ}
    (x : SplicedMap g n S d₀ ds) : regimeOf x = 2 ↔
      x.w ≠ 0 ∧ x.v.1 ≠ 1 ∧
      (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (0 : Fin (2 * (n + 1))) =
        (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (1 : Fin (2 * (n + 1))) ∧
      ¬ (dartRibbonGraph n x.τ).IsConnected := by
  classical
  unfold regimeOf
  dsimp only
  split_ifs <;> simp_all

lemma regimeOf_eq_three_iff {g n : ℕ} {S : Finset ℕ} {d₀ : ℕ} {ds : ℕ → ℕ}
    (x : SplicedMap g n S d₀ ds) : regimeOf x = 3 ↔
      x.w ≠ 0 ∧ x.v.1 ≠ 1 ∧
      (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (0 : Fin (2 * (n + 1))) =
        (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (1 : Fin (2 * (n + 1))) ∧
      (dartRibbonGraph n x.τ).IsConnected := by
  classical
  unfold regimeOf
  dsimp only
  split_ifs <;> simp_all

lemma regimeOf_eq_four_iff {g n : ℕ} {S : Finset ℕ} {d₀ : ℕ} {ds : ℕ → ℕ}
    (x : SplicedMap g n S d₀ ds) : regimeOf x = 4 ↔
      x.w ≠ 0 ∧ x.v.1 ≠ 1 ∧
      (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (0 : Fin (2 * (n + 1))) ≠
        (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (1 : Fin (2 * (n + 1))) ∧
      ∀ j : S, (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (x.marks j) ≠
        (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (1 : Fin (2 * (n + 1))) := by
  classical
  unfold regimeOf
  dsimp only
  split_ifs <;> simp_all

lemma regimeOf_eq_five_iff {g n : ℕ} {S : Finset ℕ} {d₀ : ℕ} {ds : ℕ → ℕ}
    (x : SplicedMap g n S d₀ ds) : regimeOf x = 5 ↔
      x.w ≠ 0 ∧ x.v.1 ≠ 1 ∧
      (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (0 : Fin (2 * (n + 1))) ≠
        (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (1 : Fin (2 * (n + 1))) ∧
      ∃ j : S, (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (x.marks j) =
        (dartRibbonGraph (n + 1) (spliceSigma n x.w x.v x.τ)).faceOf
          (1 : Fin (2 * (n + 1))) := by
  classical
  unfold regimeOf
  dsimp only
  split_ifs <;> simp_all

private lemma fin_one_val_bridge (n : ℕ) : (1 : Fin (2 * (n + 1))).1 = 1 := by
  change 1 % (2 * (n + 1)) = 1
  exact Nat.mod_eq_of_lt (by omega)

/-- Helper: extracting the preimage under `shiftDart n` when `z ≠ 0` and `z ≠ 1`. -/
def unshiftDart {n : ℕ} (z : Fin (2 * (n + 1))) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    Fin (2 * n) :=
  ⟨z.1 - 2, by
    have hz0 : z.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hz1 : z.1 ≠ 1 := fun h ↦ h1 (Fin.ext (by rw [h, fin_one_val_bridge]))
    omega⟩

lemma shiftDart_unshiftDart {n : ℕ} (z : Fin (2 * (n + 1))) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    shiftDart n (unshiftDart z h0 h1) = z := by
  have hz0 : z.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hz1 : z.1 ≠ 1 := fun h ↦ h1 (Fin.ext (by rw [h, fin_one_val_bridge]))
  ext; simp [shiftDart_val, unshiftDart]; omega

lemma unshiftDart_shiftDart {n : ℕ} (u : Fin (2 * n)) :
    unshiftDart (shiftDart n u) (shiftDart_ne_zero n u) (shiftDart_ne_one n u) = u := by
  ext; simp [shiftDart_val, unshiftDart]

/-- When `w ≠ 0` and `v.1 = shiftDart n u`, `M.faceOf 0 = M.faceOf 1` iff `w = shiftDart n u₁`
with `M'.faceOf u₁ ≠ M'.faceOf u`, and `M.faceOf 0 ≠ M.faceOf 1` iff `w = (ψ₁ ^ k) 1`
for some `1 ≤ k ≤ M'.faceDegree (M'.faceOf u) + 1`. -/
lemma splice_faceOf_zero_eq_one_iff {n : ℕ} (hn : 0 < n) (w : Fin (2 * (n + 1)))
    (u : Fin (2 * n)) (τ : Perm (Fin (2 * n))) (hw0 : w ≠ 0) :
    let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u, shiftDart_ne_zero n u⟩
    let M := dartRibbonGraph (n + 1) (spliceSigma n w v τ)
    let M' := dartRibbonGraph n τ
    (M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) ↔
      ∃ u₁ : Fin (2 * n), w = shiftDart n u₁ ∧ M'.faceOf u₁ ≠ M'.faceOf u) ∧
    (M.faceOf (0 : Fin (2 * (n + 1))) ≠ M.faceOf (1 : Fin (2 * (n + 1))) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ M'.faceDegree (M'.faceOf u) + 1 ∧
        w = ((Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) *
          extendPerm n (dartFacePerm n τ)) ^ k) 1) := by
  intro v M M'
  set ψ₁ : Perm (Fin (2 * (n + 1))) :=
    Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) * extendPerm n (dartFacePerm n τ)
  have hstep1 := sameCycle_swap_mul_of_fix (extendPerm n (dartFacePerm n τ))
    (extendPerm_one n (dartFacePerm n τ)) (shiftDart_ne_one n u).symm
  have hmin_ψ1 : Function.minimalPeriod ψ₁ 1 = M'.faceDegree (M'.faceOf u) + 1 := by
    rw [hstep1.2.2, extendPerm_minimalPeriod_shiftDart]
    have hdeg := M'.faceDegree_faceOf_eq_minimalPeriod (d := u)
    have hfp : M'.facePerm = dartFacePerm n τ := (dartFacePerm_eq_facePerm n τ).symm
    rw [hdeg]
    exact congrArg (fun ρ : Perm (Fin (2 * n)) ↦ Function.minimalPeriod ρ u + 1) hfp
  have hsc_equiv : ψ₁.SameCycle w 1 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ M'.faceDegree (M'.faceOf u) + 1 ∧ w = (ψ₁ ^ k) 1 := by
    constructor
    · intro hsc
      obtain ⟨j, hj⟩ := hsc.symm
      obtain ⟨r, hr, hmod⟩ := perm_zpow_eq_pow_mod ψ₁ 1 j
      have hrw : (ψ₁ ^ r) 1 = w := hmod.trans hj
      rw [hmin_ψ1] at hr
      by_cases hr0 : r = 0
      · refine ⟨M'.faceDegree (M'.faceOf u) + 1, by omega, le_rfl, ?_⟩
        rw [← hmin_ψ1, Perm.coe_pow, Function.iterate_minimalPeriod]
        simpa [hr0] using hrw.symm
      · exact ⟨r, by omega, by omega, hrw.symm⟩
    · rintro ⟨k, _, _, rfl⟩
      have hsc1 : ψ₁.SameCycle 1 ((ψ₁ ^ k) 1) := ⟨(k : ℤ), by rw [zpow_natCast]⟩
      exact hsc1.symm
  have hnotsc_equiv : ¬ ψ₁.SameCycle w 1 ↔
      ∃ u₁ : Fin (2 * n), w = shiftDart n u₁ ∧ M'.faceOf u₁ ≠ M'.faceOf u := by
    constructor
    · intro hnc
      have hw1 : w ≠ 1 := fun h ↦ hnc (h ▸ Perm.SameCycle.refl _ _)
      refine ⟨unshiftDart w hw0 hw1, (shiftDart_unshiftDart w hw0 hw1).symm, fun hf ↦ hnc ?_⟩
      rw [← shiftDart_unshiftDart w hw0 hw1]
      refine (hstep1.2.1 _).mpr (Or.inr ((extendPerm_sameCycle_shiftDart_iff n _ _ _).mpr ?_))
      have h := (M'.faceOf_eq_faceOf_iff (d := unshiftDart w hw0 hw1) (d' := u)).mp hf
      have hfp : M'.facePerm = dartFacePerm n τ := (dartFacePerm_eq_facePerm n τ).symm
      rwa [hfp] at h
    · rintro ⟨u₁, rfl, hne⟩ hsc
      rcases (hstep1.2.1 _).mp hsc with h1 | h2
      · exact shiftDart_ne_one n u₁ h1
      · have hsc' := (extendPerm_sameCycle_shiftDart_iff n _ _ _).mp h2
        have hfp : M'.facePerm = dartFacePerm n τ := (dartFacePerm_eq_facePerm n τ).symm
        exact hne ((M'.faceOf_eq_faceOf_iff (d := u₁) (d' := u)).mpr (by rwa [hfp]))
  by_cases hsc : ψ₁.SameCycle w 1
  · obtain ⟨k, hk1, hkm, hwk⟩ := hsc_equiv.mp hsc
    have hprops := splice_faceSplit_props hn u τ hk1 hkm
    have hne : M.faceOf (0 : Fin (2 * (n + 1))) ≠ M.faceOf (1 : Fin (2 * (n + 1))) := by
      have hne' := hprops.2.2.1
      change (dartRibbonGraph (n + 1) (spliceSigma n ((ψ₁ ^ k) 1) v τ)).faceOf
          (0 : Fin (2 * (n + 1))) ≠
        (dartRibbonGraph (n + 1) (spliceSigma n ((ψ₁ ^ k) 1) v τ)).faceOf
          (1 : Fin (2 * (n + 1))) at hne'
      rwa [← hwk] at hne'
    refine ⟨⟨fun h ↦ absurd h hne, fun h ↦ absurd (hnotsc_equiv.mpr h) (not_not.mpr hsc)⟩,
      ⟨fun _ ↦ ⟨k, hk1, hkm, hwk⟩, fun _ ↦ hne⟩⟩
  · obtain ⟨u₁, hwu1, hne_f⟩ := hnotsc_equiv.mp hsc
    have hprops := splice_bridgeOrHandle_props hn u₁ u τ hne_f
    have heq : M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) := by
      have heq' := hprops.2.2.1
      change (dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u₁) v τ)).faceOf
          (0 : Fin (2 * (n + 1))) =
        (dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u₁) v τ)).faceOf
          (1 : Fin (2 * (n + 1))) at heq'
      rwa [← hwu1] at heq'
    refine ⟨⟨fun _ ↦ ⟨u₁, hwu1, hne_f⟩, fun _ ↦ heq⟩,
      ⟨fun h ↦ absurd heq h, fun h ↦ absurd (hsc_equiv.mpr h) hsc⟩⟩

/-! ### 3. Counting Regimes `0`, `1`, and `2` -/

/-- Fiber `0` (Leaf at `0`): `w = 0`. -/
lemma card_fiber_zero {g n : ℕ} (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 0} =
      if 2 ≤ d₀ then 2 * n * rawCount g n S (d₀ - 2) ds else 0 := by
  classical
  by_cases hd : 2 ≤ d₀
  · simp only [hd, ↓reduceIte]
    let T := Σ u : Fin (2 * n), LabeledMarkedMapAt g n S u (d₀ - 2) ds
    have hcardT : Nat.card T = 2 * n * rawCount g n S (d₀ - 2) ds := by
      rw [Nat.card_sigma]
      simp [card_labeledMarkedMapAt_eq_rawCount g hn]
    rw [← hcardT]
    let f : T → {x : SplicedMap g n S d₀ ds // regimeOf x = 0} :=
      fun ⟨u, ⟨τ, m', hcell', hdu, hne', hinj', hdeg'⟩⟩ ↦
        let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u, shiftDart_ne_zero n u⟩
        have hprops := splice_leafZero_props hn u τ
        have h1 := (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' τ).mp hcell'
        have hconn : (dartRibbonGraph (n + 1) (spliceSigma n 0 v τ)).IsConnected :=
          hprops.1.mpr h1.1
        ⟨⟨0, v, τ, fun i ↦ shiftDart n (m' i),
          (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mpr
            ⟨hconn, (hprops.2.1 hconn).trans h1.2⟩,
          by rw [hprops.2.2.2.1, hdu]; omega,
          fun i h ↦ hne' i ((hprops.2.2.2.2.1 (m' i)).mp h),
          fun i j h ↦ hinj' i j ((hprops.2.2.2.2.2.1 (m' i) (m' j) (hne' i)).mp h),
          fun i ↦ (hprops.2.2.2.2.2.2 (m' i) (hne' i)).trans (hdeg' i)⟩,
          (regimeOf_eq_zero_iff _).mpr rfl⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
    · rintro ⟨u₁, ⟨τ₁, m₁, _, _, _, _, _⟩⟩ ⟨u₂, ⟨τ₂, m₂, _, _, _, _, _⟩⟩ heq
      have hv := congrArg (fun z ↦ z.1.v.1) heq
      have hτ := congrArg (fun z ↦ z.1.τ) heq
      have hm := congrArg (fun z ↦ z.1.marks) heq
      dsimp only [f] at hv hτ hm
      have hu : u₁ = u₂ := shiftDart_injective n hv
      subst hu
      refine Sigma.ext rfl (heq_of_eq (LabeledMarkedMapAt.ext hτ (funext fun i ↦
        shiftDart_injective n (congrFun hm i))))
    · rintro ⟨⟨w, v, τ, m, hcell, hd0, hne, hinj, hdeg⟩, hr⟩
      have hw0 : w = 0 := (regimeOf_eq_zero_iff _).mp hr
      have hv1 : v.1 ≠ 1 := fun hv1 ↦
        splice_not_connected_of_v_one_of_w_lt_two hn w v τ hv1 (Or.inl hw0)
          ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell).1
      obtain ⟨u, hv_eq⟩ : ∃ u : Fin (2 * n), v = ⟨shiftDart n u, shiftDart_ne_zero n u⟩ :=
        ⟨unshiftDart v.1 v.2 hv1, Subtype.ext (shiftDart_unshiftDart v.1 v.2 hv1).symm⟩
      subst hw0; subst hv_eq
      have hprops := splice_leafZero_props hn u τ
      have hcell' : IsCellularDartRotation g n τ := by
        have h1 := (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell
        exact (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' _).mpr
          ⟨hprops.1.mp h1.1, (hprops.2.1 h1.1).symm.trans h1.2⟩
      have hdu : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) = d₀ - 2 := by
        have h1 : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 2 = d₀ :=
          hprops.2.2.2.1.symm.trans hd0
        omega
      have hm_ne0 : ∀ i : S, m i ≠ 0 := fun i h ↦ hne i (faceOf_congr h)
      have hm_ne1 : ∀ i : S, m i ≠ 1 := fun i h ↦
        hne i ((faceOf_congr h).trans hprops.2.2.1.symm)
      let m' : S → Fin (2 * n) := fun i ↦ unshiftDart (m i) (hm_ne0 i) (hm_ne1 i)
      have hshift : ∀ i : S, shiftDart n (m' i) = m i := fun i ↦
        shiftDart_unshiftDart (m i) (hm_ne0 i) (hm_ne1 i)
      have hne' : ∀ i : S, (dartRibbonGraph n τ).faceOf (m' i) ≠
          (dartRibbonGraph n τ).faceOf u := fun i h ↦
        hne i ((faceOf_congr (hshift i)).symm.trans ((hprops.2.2.2.2.1 (m' i)).mpr h))
      refine ⟨⟨u, ⟨τ, m', hcell', hdu, hne',
        fun i j h ↦ hinj i j ((faceOf_congr (hshift i)).symm.trans
          (((hprops.2.2.2.2.2.1 (m' i) (m' j) (hne' i)).mpr h).trans (faceOf_congr (hshift j)))),
        fun i ↦ ((hprops.2.2.2.2.2.2 (m' i) (hne' i)).symm.trans
          (faceDegree_congr (hshift i))).trans (hdeg i)⟩⟩, ?_⟩
      exact Subtype.ext (SplicedMap.ext rfl rfl rfl (funext hshift))
  · simp only [hd, ↓reduceIte]
    have hemp : IsEmpty {x : SplicedMap g n S d₀ ds // regimeOf x = 0} :=
      ⟨fun ⟨⟨w, v, τ, _, hcell, hd0, _, _, _⟩, hr⟩ ↦ by
        have hw0 : w = 0 := (regimeOf_eq_zero_iff _).mp hr
        have hv1 : v.1 ≠ 1 := fun hv1 ↦
          splice_not_connected_of_v_one_of_w_lt_two hn w v τ hv1 (Or.inl hw0)
            ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell).1
        obtain ⟨u, hv_eq⟩ : ∃ u : Fin (2 * n), v = ⟨shiftDart n u, shiftDart_ne_zero n u⟩ :=
          ⟨unshiftDart v.1 v.2 hv1, Subtype.ext (shiftDart_unshiftDart v.1 v.2 hv1).symm⟩
        subst hw0; subst hv_eq
        have h1 : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 2 = d₀ :=
          (splice_leafZero_props hn u τ).2.2.2.1.symm.trans hd0
        omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

/-- Fiber `1` (Leaf at `1`): `w ≠ 0 ∧ v.1 = 1`. -/
lemma card_fiber_one {g n : ℕ} (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 1} =
      if 2 ≤ d₀ then 2 * n * rawCount g n S (d₀ - 2) ds else 0 := by
  classical
  by_cases hd : 2 ≤ d₀
  · simp only [hd, ↓reduceIte]
    let T := Σ u : Fin (2 * n), LabeledMarkedMapAt g n S u (d₀ - 2) ds
    have hcardT : Nat.card T = 2 * n * rawCount g n S (d₀ - 2) ds := by
      rw [Nat.card_sigma]
      simp [card_labeledMarkedMapAt_eq_rawCount g hn]
    rw [← hcardT]
    let v₁ : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨1, (zero_ne_one_fin n).symm⟩
    let f : T → {x : SplicedMap g n S d₀ ds // regimeOf x = 1} :=
      fun ⟨u, ⟨τ, m', hcell', hdu, hne', hinj', hdeg'⟩⟩ ↦
        have hprops := splice_leafOne_props hn u τ
        have h1 := (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' τ).mp hcell'
        have hconn : (dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u) v₁ τ)).IsConnected :=
          hprops.1.mpr h1.1
        ⟨⟨shiftDart n u, v₁, τ, fun i ↦ shiftDart n (m' i),
          (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mpr
            ⟨hconn, (hprops.2.1 hconn).trans h1.2⟩,
          by rw [hprops.2.2.2.1, hdu]; omega,
          fun i h ↦ hne' i ((hprops.2.2.2.2.1 (m' i)).mp h),
          fun i j h ↦ hinj' i j ((hprops.2.2.2.2.2.1 (m' i) (m' j) (hne' i)).mp h),
          fun i ↦ (hprops.2.2.2.2.2.2 (m' i) (hne' i)).trans (hdeg' i)⟩,
          (regimeOf_eq_one_iff _).mpr ⟨shiftDart_ne_zero n u, rfl⟩⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
    · rintro ⟨u₁, ⟨τ₁, m₁, _, _, _, _, _⟩⟩ ⟨u₂, ⟨τ₂, m₂, _, _, _, _, _⟩⟩ heq
      have hw := congrArg (fun z ↦ z.1.w) heq
      have hτ := congrArg (fun z ↦ z.1.τ) heq
      have hm := congrArg (fun z ↦ z.1.marks) heq
      dsimp only [f] at hw hτ hm
      have hu : u₁ = u₂ := shiftDart_injective n hw
      subst hu
      refine Sigma.ext rfl (heq_of_eq (LabeledMarkedMapAt.ext hτ (funext fun i ↦
        shiftDart_injective n (congrFun hm i))))
    · rintro ⟨⟨w, v, τ, m, hcell, hd0, hne, hinj, hdeg⟩, hr⟩
      obtain ⟨hw0, hv1⟩ := (regimeOf_eq_one_iff _).mp hr
      have hw1 : w ≠ 1 := fun hw1 ↦
        splice_not_connected_of_v_one_of_w_lt_two hn w v τ hv1 (Or.inr hw1)
          ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell).1
      obtain ⟨u, hw_eq⟩ : ∃ u : Fin (2 * n), w = shiftDart n u :=
        ⟨unshiftDart w hw0 hw1, (shiftDart_unshiftDart w hw0 hw1).symm⟩
      have hv_eq : v = v₁ := Subtype.ext hv1
      subst hw_eq; subst hv_eq
      have hprops := splice_leafOne_props hn u τ
      have hcell' : IsCellularDartRotation g n τ := by
        have h1 := (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell
        exact (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' _).mpr
          ⟨hprops.1.mp h1.1, (hprops.2.1 h1.1).symm.trans h1.2⟩
      have hdu : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) = d₀ - 2 := by
        have h1 : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 2 = d₀ :=
          hprops.2.2.2.1.symm.trans hd0
        omega
      have hm_ne0 : ∀ i : S, m i ≠ 0 := fun i h ↦ hne i (faceOf_congr h)
      have hm_ne1 : ∀ i : S, m i ≠ 1 := fun i h ↦
        hne i ((faceOf_congr h).trans hprops.2.2.1.symm)
      let m' : S → Fin (2 * n) := fun i ↦ unshiftDart (m i) (hm_ne0 i) (hm_ne1 i)
      have hshift : ∀ i : S, shiftDart n (m' i) = m i := fun i ↦
        shiftDart_unshiftDart (m i) (hm_ne0 i) (hm_ne1 i)
      have hne' : ∀ i : S, (dartRibbonGraph n τ).faceOf (m' i) ≠
          (dartRibbonGraph n τ).faceOf u := fun i h ↦
        hne i ((faceOf_congr (hshift i)).symm.trans ((hprops.2.2.2.2.1 (m' i)).mpr h))
      refine ⟨⟨u, ⟨τ, m', hcell', hdu, hne',
        fun i j h ↦ hinj i j ((faceOf_congr (hshift i)).symm.trans
          (((hprops.2.2.2.2.2.1 (m' i) (m' j) (hne' i)).mpr h).trans (faceOf_congr (hshift j)))),
        fun i ↦ ((hprops.2.2.2.2.2.2 (m' i) (hne' i)).symm.trans
          (faceDegree_congr (hshift i))).trans (hdeg i)⟩⟩, ?_⟩
      exact Subtype.ext (SplicedMap.ext rfl rfl rfl (funext hshift))
  · simp only [hd, ↓reduceIte]
    have hemp : IsEmpty {x : SplicedMap g n S d₀ ds // regimeOf x = 1} :=
      ⟨fun ⟨⟨w, v, τ, _, hcell, hd0, _, _, _⟩, hr⟩ ↦ by
        obtain ⟨hw0, hv1⟩ := (regimeOf_eq_one_iff _).mp hr
        have hw1 : w ≠ 1 := fun hw1 ↦
          splice_not_connected_of_v_one_of_w_lt_two hn w v τ hv1 (Or.inr hw1)
            ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell).1
        obtain ⟨u, hw_eq⟩ : ∃ u : Fin (2 * n), w = shiftDart n u :=
          ⟨unshiftDart w hw0 hw1, (shiftDart_unshiftDart w hw0 hw1).symm⟩
        have hv_eq : v = ⟨1, (zero_ne_one_fin n).symm⟩ := Subtype.ext hv1
        subst hw_eq; subst hv_eq
        have h1 : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 2 = d₀ :=
          (splice_leafOne_props hn u τ).2.2.2.1.symm.trans hd0
        omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

/-- Helper: recovering `A` from `joinPerm A τ₁ τ₂` and any left dart `splitDartEquiv A (inl x₁)`.
-/
private lemma joinPerm_recover_set {n : ℕ} (A : Finset (Fin n))
    (hA1 : 0 < A.card) (hA2 : A.card < n)
    (τ₁ : Perm (Fin (2 * A.card))) (τ₂ : Perm (Fin (2 * (n - A.card))))
    (h1 : (dartRibbonGraph A.card τ₁).IsConnected)
    (h2 : (dartRibbonGraph (n - A.card) τ₂).IsConnected)
    (x₁ : Fin (2 * A.card)) :
    let M := dartRibbonGraph n (joinPerm A τ₁ τ₂)
    Finset.univ.filter (fun e : Fin n ↦
      M.componentOf ⟨2 * e.1, by omega⟩ = M.componentOf (splitDartEquiv A (Sum.inl x₁))) = A := by
  intro M
  have hjp := joinPerm_componentCount_and_eulerChar A hA1 hA2 τ₁ τ₂ h1 h2
  let y₀ : Fin (2 * (n - A.card)) := ⟨0, by omega⟩
  have hcomp_univ : (Finset.univ : Finset M.ConnectedComponent) =
      {M.componentOf (splitDartEquiv A (Sum.inl x₁)),
       M.componentOf (splitDartEquiv A (Sum.inr y₀))} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← M.componentCount_def, hjp.1, Finset.card_pair (hjp.2.1 x₁ y₀)]
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hsp : (splitDartEquiv A).symm ⟨2 * e.1, by omega⟩ with x | y
  · have hd : (⟨2 * e.1, by omega⟩ : Fin (2 * n)) = splitDartEquiv A (Sum.inl x) := by
      rw [← hsp, (splitDartEquiv A).apply_symm_apply]
    have heA : e ∈ A := by
      have hidx := congrArg dartEdgeIdx hd
      have : dartEdgeIdx (⟨2 * e.1, by omega⟩ : Fin (2 * n)) = e := by
        ext; rw [dartEdgeIdx_val]; simp
      rw [this] at hidx
      rw [hidx]
      exact dartEdgeIdx_splitDartEquiv_inl A x
    have hsame : M.componentOf (splitDartEquiv A (Sum.inl x)) =
        M.componentOf (splitDartEquiv A (Sum.inl x₁)) := by
      have hmem : M.componentOf (splitDartEquiv A (Sum.inl x)) ∈
          ({M.componentOf (splitDartEquiv A (Sum.inl x₁)),
            M.componentOf (splitDartEquiv A (Sum.inr y₀))} : Finset M.ConnectedComponent) := by
        rw [← hcomp_univ]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right (hjp.2.1 x y₀)
    rw [hd]
    exact iff_of_true hsame heA
  · have hd : (⟨2 * e.1, by omega⟩ : Fin (2 * n)) = splitDartEquiv A (Sum.inr y) := by
      rw [← hsp, (splitDartEquiv A).apply_symm_apply]
    have heA : e ∉ A := by
      have hidx := congrArg dartEdgeIdx hd
      have : dartEdgeIdx (⟨2 * e.1, by omega⟩ : Fin (2 * n)) = e := by
        ext; rw [dartEdgeIdx_val]; simp
      rw [this] at hidx
      rw [hidx]
      exact dartEdgeIdx_splitDartEquiv_inr A y
    rw [hd]
    exact iff_of_false (hjp.2.1 x₁ y).symm heA

private abbrev BridgeData (g n : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) : Type :=
  Σ (A : {A : Finset (Fin n) // 0 < A.card ∧ A.card < n})
    (g₁ : Finset.range (g + 1)) (S₁ : S.powerset) (a : Finset.range (d₀ - 1))
    (x₁ : Fin (2 * A.1.card)) (y₂ : Fin (2 * (n - A.1.card))),
    LabeledMarkedMapAt g₁.1 A.1.card S₁.1 x₁ a.1 ds ×
    LabeledMarkedMapAt (g - g₁.1) (n - A.1.card) (S \ S₁.1) y₂ (d₀ - 2 - a.1) ds

private noncomputable def bridgeFwd {g n : ℕ} (hn : 0 < n) (S : Finset ℕ) {d₀ : ℕ} (hd : 2 ≤ d₀)
    (ds : ℕ → ℕ) : BridgeData g n S d₀ ds → {x : SplicedMap g n S d₀ ds // regimeOf x = 2} :=
  fun ⟨A, g₁, S₁, a, x₁, y₂, h₁, h₂⟩ ↦
    have hA1 : 0 < A.1.card := A.2.1
    have hA2 : A.1.card < n := A.2.2
    have hg1 : g₁.1 ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp g₁.2)
    have ha : a.1 ≤ d₀ - 2 := by
      have := Finset.mem_range.mp a.2; omega
    have hc1 :=
      (isCellularDartRotation_iff_isConnected_and_genus_eq hA1.ne' h₁.rot).mp h₁.isCellular
    have hc2 :=
      (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) h₂.rot).mp h₂.isCellular
    let τ := joinPerm A.1 h₁.rot h₂.rot
    let u₁ := splitDartEquiv A.1 (Sum.inl x₁)
    let u₂ := splitDartEquiv A.1 (Sum.inr y₂)
    have hjp := joinPerm_componentCount_and_eulerChar A.1 hA1 hA2 h₁.rot h₂.rot hc1.1 hc2.1
    have hne_f : (dartRibbonGraph n τ).faceOf u₁ ≠ (dartRibbonGraph n τ).faceOf u₂ :=
      joinPerm_faceOf_inl_ne_inr A.1 h₁.rot h₂.rot x₁ y₂
    let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩
    have hbr := splice_bridgeOrHandle_props hn u₁ u₂ τ hne_f
    have hconnM : (dartRibbonGraph (n + 1)
        (spliceSigma n (shiftDart n u₁) v τ)).IsConnected :=
      hbr.1.mpr (Or.inr ⟨hjp.1, hjp.2.1 x₁ y₂⟩)
    have hcellM : IsCellularDartRotation g (n + 1) (spliceSigma n (shiftDart n u₁) v τ) := by
      rw [isCellularDartRotation_iff_isConnected_and_genus_eq (by omega)]
      refine ⟨hconnM, ?_⟩
      have hχM := hconnM.two_sub_two_mul_genus
      have hχ1 := h₁.isCellular.eulerChar_eq hA1.ne'
      have hχ2 := h₂.isCellular.eulerChar_eq (by omega)
      have hχ' : (dartRibbonGraph n τ).eulerChar =
          (dartRibbonGraph A.1.card h₁.rot).eulerChar +
          (dartRibbonGraph (n - A.1.card) h₂.rot).eulerChar := hjp.2.2
      have hχbr : (dartRibbonGraph n τ).eulerChar =
          (dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u₁) v τ)).eulerChar + 2 := hbr.2.1
      have heq : (2 : ℤ) - 2 *
          ((dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u₁) v τ)).genus : ℤ) + 2 =
          (2 - 2 * (g₁.1 : ℤ)) + (2 - 2 * ((g - g₁.1 : ℕ) : ℤ)) := by
        rw [hχM, ← hχbr, hχ', hχ1, hχ2]
      have hg_sub : ((g - g₁.1 : ℕ) : ℤ) = (g : ℤ) - (g₁.1 : ℤ) := Nat.cast_sub hg1
      omega
    let m' : S → Fin (2 * n) := fun i ↦
      if hi : i.1 ∈ S₁.1 then splitDartEquiv A.1 (Sum.inl (h₁.marks ⟨i.1, hi⟩))
      else splitDartEquiv A.1 (Sum.inr (h₂.marks ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩))
    have hm'_ne1 : ∀ i : S, (dartRibbonGraph n τ).faceOf (m' i) ≠
        (dartRibbonGraph n τ).faceOf u₁ := fun i ↦ by
      dsimp only [m']
      split_ifs with hi
      · intro h
        exact h₁.marks_ne_root ⟨i.1, hi⟩ ((joinPerm_faceOf_inl_eq_iff A.1 h₁.rot h₂.rot _ _).mp h)
      · exact (joinPerm_faceOf_inl_ne_inr A.1 h₁.rot h₂.rot _ _).symm
    have hm'_ne2 : ∀ i : S, (dartRibbonGraph n τ).faceOf (m' i) ≠
        (dartRibbonGraph n τ).faceOf u₂ := fun i ↦ by
      dsimp only [m']
      split_ifs with hi
      · exact joinPerm_faceOf_inl_ne_inr A.1 h₁.rot h₂.rot _ _
      · intro h
        exact h₂.marks_ne_root ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
          ((joinPerm_faceOf_inr_eq_iff A.1 h₁.rot h₂.rot _ _).mp h)
    have hnotconn' : ¬ (dartRibbonGraph n τ).IsConnected := by
      rw [(dartRibbonGraph n τ).isConnected_iff_componentCount_eq_one, hjp.1]; omega
    ⟨⟨shiftDart n u₁, v, τ, fun i ↦ shiftDart n (m' i),
      hcellM,
      by
        rw [hbr.2.2.2.1, joinPerm_faceDegree_inl A.1 h₁.rot h₂.rot x₁,
          joinPerm_faceDegree_inr A.1 h₁.rot h₂.rot y₂, h₁.rootFaceDegree, h₂.rootFaceDegree]
        omega,
      fun i h ↦ by
        rcases (hbr.2.2.2.2.1 (m' i)).mp h with h' | h'
        · exact hm'_ne1 i h'
        · exact hm'_ne2 i h',
      fun i j h ↦ by
        have hf := (hbr.2.2.2.2.2.1 (m' i) (m' j) (hm'_ne1 i) (hm'_ne2 i)).mp h
        dsimp only [m'] at hf
        split_ifs at hf with hi hj hj
        · have heq := h₁.marks_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩
            ((joinPerm_faceOf_inl_eq_iff A.1 h₁.rot h₂.rot _ _).mp hf)
          exact Subtype.ext (congrArg (fun z : S₁.1 ↦ z.1) heq)
        · exact absurd hf (joinPerm_faceOf_inl_ne_inr A.1 h₁.rot h₂.rot _ _)
        · exact absurd hf.symm (joinPerm_faceOf_inl_ne_inr A.1 h₁.rot h₂.rot _ _)
        · have heq := h₂.marks_inj ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
            ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
            ((joinPerm_faceOf_inr_eq_iff A.1 h₁.rot h₂.rot _ _).mp hf)
          exact Subtype.ext (congrArg (fun z : (S \ S₁.1 : Finset ℕ) ↦ z.1) heq),
      fun i ↦ by
        rw [hbr.2.2.2.2.2.2 (m' i) (hm'_ne1 i) (hm'_ne2 i)]
        dsimp only [m']
        split_ifs with hi
        · rw [joinPerm_faceDegree_inl]; exact h₁.marks_degree ⟨i.1, hi⟩
        · rw [joinPerm_faceDegree_inr]
          exact h₂.marks_degree ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩⟩,
      (regimeOf_eq_two_iff _).mpr ⟨shiftDart_ne_zero n u₁, shiftDart_ne_one n u₂,
        hbr.2.2.1, hnotconn'⟩⟩

private lemma card_bridgeData (g n : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card (BridgeData g n S d₀ ds) =
      ∑ n₁ ∈ Finset.Ioo 0 n,
        n.choose n₁ * (2 * n₁) * (2 * (n - n₁)) *
          ∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            rawCount g₁ n₁ S₁ a ds * rawCount (g - g₁) (n - n₁) (S \ S₁) (d₀ - 2 - a) ds := by
  classical
  have hstep : Nat.card (BridgeData g n S d₀ ds) =
      ∑ A : {A : Finset (Fin n) // 0 < A.card ∧ A.card < n},
        (2 * A.1.card) * (2 * (n - A.1.card)) *
          ∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            rawCount g₁ A.1.card S₁ a ds *
              rawCount (g - g₁) (n - A.1.card) (S \ S₁) (d₀ - 2 - a) ds := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hA1 : 0 < A.1.card := A.2.1
    have hA2 : 0 < n - A.1.card := by omega
    simp only [Nat.card_sigma, Nat.card_prod,
      card_labeledMarkedMapAt_eq_rawCount _ hA1,
      card_labeledMarkedMapAt_eq_rawCount _ hA2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_coe_sort (Finset.range (g + 1)) (fun g₁ ↦ ∑ S₁ : S.powerset,
      ∑ a : Finset.range (d₀ - 1),
        2 * A.1.card * (2 * (n - A.1.card) *
          (rawCount g₁ A.1.card S₁.1 a.1 ds *
            rawCount (g - g₁) (n - A.1.card) (S \ S₁.1) (d₀ - 2 - a.1) ds)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Finset.sum_coe_sort S.powerset (fun S₁ ↦ ∑ a : Finset.range (d₀ - 1),
      2 * A.1.card * (2 * (n - A.1.card) *
        (rawCount g₁ A.1.card S₁ a.1 ds *
          rawCount (g - g₁) (n - A.1.card) (S \ S₁) (d₀ - 2 - a.1) ds)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [Finset.sum_coe_sort (Finset.range (d₀ - 1)) (fun a ↦
      2 * A.1.card * (2 * (n - A.1.card) *
        (rawCount g₁ A.1.card S₁ a ds *
          rawCount (g - g₁) (n - A.1.card) (S \ S₁) (d₀ - 2 - a) ds)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hstep]
  let F := (Finset.univ : Finset (Finset (Fin n))).filter (fun A ↦ 0 < A.card ∧ A.card < n)
  have hsub : (∑ A : {A : Finset (Fin n) // 0 < A.card ∧ A.card < n},
        (2 * A.1.card) * (2 * (n - A.1.card)) *
          ∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            rawCount g₁ A.1.card S₁ a ds *
              rawCount (g - g₁) (n - A.1.card) (S \ S₁) (d₀ - 2 - a) ds) =
      ∑ A ∈ F,
        (2 * A.card) * (2 * (n - A.card)) *
          ∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            rawCount g₁ A.card S₁ a ds *
              rawCount (g - g₁) (n - A.card) (S \ S₁) (d₀ - 2 - a) ds := by
    rw [← Finset.sum_coe_sort F]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun A ↦ by simp [F]) _ _ (fun _ ↦ rfl)
  rw [hsub]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Ioo 0 n)
    (fun A hA ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact Finset.mem_Ioo.mpr hA)]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hcard_fib : (F.filter (fun A ↦ A.card = n₁)).card = n.choose n₁ := by
    have heq : F.filter (fun A ↦ A.card = n₁) =
        Finset.powersetCard n₁ (Finset.univ : Finset (Fin n)) := by
      ext A
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · exact fun h ↦ h.2
      · intro h; refine ⟨?_, h⟩; rw [h]; exact Finset.mem_Ioo.mp hn₁
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun A hA ↦ by
    rw [(Finset.mem_filter.mp hA).2]), Finset.sum_const, hcard_fib, smul_eq_mul]
  ring

/-- Fiber `2` (Bridge, `1 ≤ n₁ ≤ n - 1`). -/
lemma card_fiber_two {g n : ℕ} (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 2} =
      if 2 ≤ d₀ then
        ∑ n₁ ∈ Finset.Ioo 0 n,
          n.choose n₁ * (2 * n₁) * (2 * (n - n₁)) *
            ∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
              rawCount g₁ n₁ S₁ a ds * rawCount (g - g₁) (n - n₁) (S \ S₁) (d₀ - 2 - a) ds
      else 0 := by
  classical
  by_cases hd : 2 ≤ d₀
  · simp only [hd, ↓reduceIte]
    rw [← card_bridgeData g n S d₀ ds]
    refine (Nat.card_congr (Equiv.ofBijective (bridgeFwd hn S hd ds) ⟨?_, ?_⟩)).symm
    · rintro ⟨A, g₁, S₁, a, x₁, y₂, ⟨τ₁, m₁, h₁c, h₁d, _, _, _⟩, ⟨τ₂, m₂, h₂c, _, _, _, _⟩⟩
        ⟨A', g₁', S₁', a', x₁', y₂', ⟨τ₁', m₁', h₁c', h₁d', _, _, _⟩, ⟨τ₂', m₂', h₂c', _, _, _, _⟩⟩
        heq
      have hw := congrArg (fun z ↦ z.1.w) heq
      have hv := congrArg (fun z ↦ z.1.v.1) heq
      have hτ := congrArg (fun z ↦ z.1.τ) heq
      have hm := congrArg (fun z ↦ z.1.marks) heq
      dsimp only [bridgeFwd] at hw hv hτ hm
      have hu1 : splitDartEquiv A.1 (Sum.inl x₁) = splitDartEquiv A'.1 (Sum.inl x₁') :=
        shiftDart_injective n hw
      have hu2 : splitDartEquiv A.1 (Sum.inr y₂) = splitDartEquiv A'.1 (Sum.inr y₂') :=
        shiftDart_injective n hv
      have hc1 := ((isCellularDartRotation_iff_isConnected_and_genus_eq A.2.1.ne' τ₁).mp h₁c).1
      have hc2 := ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) τ₂).mp h₂c).1
      have hc1' :=
        ((isCellularDartRotation_iff_isConnected_and_genus_eq A'.2.1.ne' τ₁').mp h₁c').1
      have hc2' :=
        ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) τ₂').mp h₂c').1
      have hA_eq : A = A' := Subtype.ext (by
        rw [← joinPerm_recover_set A.1 A.2.1 A.2.2 τ₁ τ₂ hc1 hc2 x₁,
          ← joinPerm_recover_set A'.1 A'.2.1 A'.2.2 τ₁' τ₂' hc1' hc2' x₁', hτ, hu1])
      subst hA_eq
      have hx1 : x₁ = x₁' := Sum.inl.inj ((splitDartEquiv A.1).injective hu1)
      have hy2 : y₂ = y₂' := Sum.inr.inj ((splitDartEquiv A.1).injective hu2)
      subst hx1; subst hy2
      have hτ1 : τ₁ = τ₁' := by
        apply Equiv.ext; intro x
        have h := congrArg (fun ρ : Perm (Fin (2 * n)) ↦ ρ (splitDartEquiv A.1 (Sum.inl x))) hτ
        rw [joinPerm_apply_inl, joinPerm_apply_inl] at h
        exact Sum.inl.inj ((splitDartEquiv A.1).injective h)
      have hτ2 : τ₂ = τ₂' := by
        apply Equiv.ext; intro y
        have h := congrArg (fun ρ : Perm (Fin (2 * n)) ↦ ρ (splitDartEquiv A.1 (Sum.inr y))) hτ
        rw [joinPerm_apply_inr, joinPerm_apply_inr] at h
        exact Sum.inr.inj ((splitDartEquiv A.1).injective h)
      subst hτ1; subst hτ2
      have hg1_eq : g₁ = g₁' := Subtype.ext (by
        have h := ((isCellularDartRotation_iff_isConnected_and_genus_eq A.2.1.ne' τ₁).mp h₁c).2
        have h' := ((isCellularDartRotation_iff_isConnected_and_genus_eq A.2.1.ne' τ₁).mp h₁c').2
        exact h.symm.trans h')
      subst hg1_eq
      have ha_eq : a = a' := Subtype.ext (h₁d.symm.trans h₁d')
      subst ha_eq
      have hS1_eq : S₁ = S₁' := Subtype.ext (by
        ext i
        by_cases hiS : i ∈ S
        · have hmi := shiftDart_injective n (congrFun hm ⟨i, hiS⟩)
          dsimp only at hmi
          split_ifs at hmi with h1i h2i h2i
          · exact iff_of_true h1i h2i
          · exact absurd ((splitDartEquiv A.1).injective hmi) (by simp)
          · exact absurd ((splitDartEquiv A.1).injective hmi) (by simp)
          · exact iff_of_false h1i h2i
        · exact iff_of_false (fun h ↦ hiS (Finset.mem_powerset.mp S₁.2 h))
            (fun h ↦ hiS (Finset.mem_powerset.mp S₁'.2 h)))
      subst hS1_eq
      have hm1 : m₁ = m₁' := funext fun ⟨i, hi⟩ ↦ by
        have hiS : i ∈ S := Finset.mem_powerset.mp S₁.2 hi
        have hmi := shiftDart_injective n (congrFun hm ⟨i, hiS⟩)
        dsimp only at hmi
        simp only [hi, ↓reduceDIte] at hmi
        exact Sum.inl.inj ((splitDartEquiv A.1).injective hmi)
      have hm2 : m₂ = m₂' := funext fun ⟨i, hi⟩ ↦ by
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hi1 : i ∉ S₁.1 := (Finset.mem_sdiff.mp hi).2
        have hmi := shiftDart_injective n (congrFun hm ⟨i, hiS⟩)
        dsimp only at hmi
        simp only [hi1, ↓reduceDIte] at hmi
        exact Sum.inr.inj ((splitDartEquiv A.1).injective hmi)
      subst hm1; subst hm2
      rfl
    · rintro ⟨⟨w, v, τ, m, hcell, hd0, hne, hinj, hdeg⟩, hr⟩
      obtain ⟨hw0, hv1, h01, hnotconn'⟩ := (regimeOf_eq_two_iff _).mp hr
      obtain ⟨u₂, hv_eq⟩ : ∃ u₂ : Fin (2 * n), v = ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩ :=
        ⟨unshiftDart v.1 v.2 hv1, Subtype.ext (shiftDart_unshiftDart v.1 v.2 hv1).symm⟩
      subst hv_eq
      obtain ⟨u₁, hw_eq, hne_f⟩ := (splice_faceOf_zero_eq_one_iff hn w u₂ τ hw0).1.mp h01
      subst hw_eq
      have hbr := splice_bridgeOrHandle_props hn u₁ u₂ τ hne_f
      have hconnM : (dartRibbonGraph (n + 1)
          (spliceSigma n (shiftDart n u₁)
            ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩ τ)).IsConnected :=
        ((isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell).1
      have h2comp : (dartRibbonGraph n τ).componentCount = 2 ∧
          (dartRibbonGraph n τ).componentOf u₁ ≠ (dartRibbonGraph n τ).componentOf u₂ :=
        (hbr.1.mp hconnM).resolve_left hnotconn'
      obtain ⟨hA1, hA2, τ₁, τ₂, hτ_eq, hc1, hc2, ⟨x₁, hx₁⟩, ⟨y₂, hy₂⟩⟩ :=
        exists_joinPerm_of_componentCount_two τ h2comp.1 h2comp.2
      let A : Finset (Fin n) := Finset.univ.filter fun e ↦
        (dartRibbonGraph n τ).componentOf ⟨2 * e.1, by omega⟩ =
          (dartRibbonGraph n τ).componentOf u₁
      have hjp := joinPerm_componentCount_and_eulerChar A hA1 hA2 τ₁ τ₂ hc1 hc2
      set g₁ := (dartRibbonGraph A.card τ₁).genus
      set g₂ := (dartRibbonGraph (n - A.card) τ₂).genus
      have hg_sum : g₁ + g₂ = g := by
        have hχM := hcell.eulerChar_eq (by omega)
        have hχ1 := hc1.two_sub_two_mul_genus
        have hχ2 := hc2.two_sub_two_mul_genus
        have hχ' : (dartRibbonGraph n τ).eulerChar =
            (dartRibbonGraph A.card τ₁).eulerChar +
            (dartRibbonGraph (n - A.card) τ₂).eulerChar := by
          rw [hτ_eq]; exact hjp.2.2
        have hχbr := hbr.2.1
        dsimp only [A, g₁, g₂] at hχM hχ1 hχ2 hχ' hχbr ⊢
        omega
      have hcell1 : IsCellularDartRotation g₁ A.card τ₁ :=
        (isCellularDartRotation_iff_isConnected_and_genus_eq hA1.ne' τ₁).mpr ⟨hc1, rfl⟩
      have hcell2 : IsCellularDartRotation (g - g₁) (n - A.card) τ₂ :=
        (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) τ₂).mpr
          ⟨hc2, by dsimp only [A, g₁, g₂] at hg_sum ⊢; omega⟩
      set a := (dartRibbonGraph A.card τ₁).faceDegree ((dartRibbonGraph A.card τ₁).faceOf x₁)
      have hdeg_sum : a + (dartRibbonGraph (n - A.card) τ₂).faceDegree
          ((dartRibbonGraph (n - A.card) τ₂).faceOf y₂) + 2 = d₀ := by
        have h1 : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₁) +
            (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₂) + 2 = d₀ :=
          hbr.2.2.2.1.symm.trans hd0
        have hu1_deg : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₁) = a := by
          have h := faceDegree_congr (σ := τ) hx₁.symm
          have h2 := congrArg (fun ρ ↦ (dartRibbonGraph n ρ).faceDegree
            ((dartRibbonGraph n ρ).faceOf (splitDartEquiv A (Sum.inl x₁)))) hτ_eq
          exact (h.trans h2).trans (joinPerm_faceDegree_inl A τ₁ τ₂ x₁)
        have hu2_deg : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₂) =
            (dartRibbonGraph (n - A.card) τ₂).faceDegree
              ((dartRibbonGraph (n - A.card) τ₂).faceOf y₂) := by
          have h := faceDegree_congr (σ := τ) hy₂.symm
          have h2 := congrArg (fun ρ ↦ (dartRibbonGraph n ρ).faceDegree
            ((dartRibbonGraph n ρ).faceOf (splitDartEquiv A (Sum.inr y₂)))) hτ_eq
          exact (h.trans h2).trans (joinPerm_faceDegree_inr A τ₁ τ₂ y₂)
        omega
      have hm_ne0 : ∀ i : S, m i ≠ 0 := fun i h ↦ hne i (faceOf_congr h)
      have hm_ne1 : ∀ i : S, m i ≠ 1 := fun i h ↦
        hne i ((faceOf_congr h).trans hbr.2.2.1.symm)
      let m' : S → Fin (2 * n) := fun i ↦ unshiftDart (m i) (hm_ne0 i) (hm_ne1 i)
      have hshift : ∀ i : S, shiftDart n (m' i) = m i := fun i ↦
        shiftDart_unshiftDart (m i) (hm_ne0 i) (hm_ne1 i)
      have hm'_ne : ∀ i : S, (dartRibbonGraph n τ).faceOf (m' i) ≠ (dartRibbonGraph n τ).faceOf u₁ ∧
          (dartRibbonGraph n τ).faceOf (m' i) ≠ (dartRibbonGraph n τ).faceOf u₂ := fun i ↦ by
        have h : (dartRibbonGraph (n + 1) _).faceOf (shiftDart n (m' i)) ≠
            (dartRibbonGraph (n + 1) _).faceOf (0 : Fin (2 * (n + 1))) :=
          fun heq ↦ hne i ((faceOf_congr (hshift i)).symm.trans heq)
        have hiff := hbr.2.2.2.2.1 (m' i)
        exact ⟨fun h1 ↦ h (hiff.mpr (Or.inl h1)), fun h2 ↦ h (hiff.mpr (Or.inr h2))⟩
      let S₁ : Finset ℕ := S.filter fun j ↦
        if hj : j ∈ S then ((splitDartEquiv A).symm (m' ⟨j, hj⟩)).isLeft else false
      have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ _
      have hS₁_mem : ∀ i : S, i.1 ∈ S₁ ↔ ((splitDartEquiv A).symm (m' i)).isLeft := fun i ↦ by
        simp [S₁, i.2]
      let m₁ : S₁ → Fin (2 * A.card) := fun i ↦
        match h : (splitDartEquiv A).symm (m' ⟨i.1, hS₁_sub i.2⟩) with
        | Sum.inl x => x
        | Sum.inr _ => absurd h (by
            have hl := (hS₁_mem ⟨i.1, hS₁_sub i.2⟩).mp i.2
            intro h'; rw [h'] at hl; exact Bool.false_ne_true hl)
      let m₂ : (S \ S₁ : Finset ℕ) → Fin (2 * (n - A.card)) := fun i ↦
        match h : (splitDartEquiv A).symm (m' ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) with
        | Sum.inr y => y
        | Sum.inl _ => absurd h (by
            have hnl := mt (hS₁_mem ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩).mpr
              (Finset.mem_sdiff.mp i.2).2
            intro h'; rw [h'] at hnl; exact hnl rfl)
      have hm₁_eq : ∀ i : S₁, splitDartEquiv A (Sum.inl (m₁ i)) = m' ⟨i.1, hS₁_sub i.2⟩ :=
        fun i ↦ by
          dsimp only [m₁]
          split
          · next x hx => rw [← hx, (splitDartEquiv A).apply_symm_apply]
          · next y hy =>
            have hl := (hS₁_mem ⟨i.1, hS₁_sub i.2⟩).mp i.2
            rw [hy] at hl; exact absurd hl Bool.false_ne_true
      have hm₂_eq : ∀ i : (S \ S₁ : Finset ℕ),
          splitDartEquiv A (Sum.inr (m₂ i)) = m' ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ := fun i ↦ by
        dsimp only [m₂]
        split
        · next y hy => rw [← hy, (splitDartEquiv A).apply_symm_apply]
        · next x hx =>
          have hnl := mt (hS₁_mem ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩).mpr
            (Finset.mem_sdiff.mp i.2).2
          rw [hx] at hnl; exact absurd rfl hnl
      have hjoin_inl_eq : ∀ a b : Fin (2 * A.card),
          (dartRibbonGraph A.card τ₁).faceOf a = (dartRibbonGraph A.card τ₁).faceOf b →
          (dartRibbonGraph n τ).faceOf (splitDartEquiv A (Sum.inl a)) =
            (dartRibbonGraph n τ).faceOf (splitDartEquiv A (Sum.inl b)) := fun a b h ↦ by
        have h1 := (joinPerm_faceOf_inl_eq_iff A τ₁ τ₂ a b).mpr h
        exact (congrArg (fun ρ ↦ ((dartRibbonGraph n ρ).faceOf (splitDartEquiv A (Sum.inl a)) =
          (dartRibbonGraph n ρ).faceOf (splitDartEquiv A (Sum.inl b)))) hτ_eq).mpr h1
      have hjoin_inr_eq : ∀ a b : Fin (2 * (n - A.card)),
          (dartRibbonGraph (n - A.card) τ₂).faceOf a =
            (dartRibbonGraph (n - A.card) τ₂).faceOf b →
          (dartRibbonGraph n τ).faceOf (splitDartEquiv A (Sum.inr a)) =
            (dartRibbonGraph n τ).faceOf (splitDartEquiv A (Sum.inr b)) := fun a b h ↦ by
        have h1 := (joinPerm_faceOf_inr_eq_iff A τ₁ τ₂ a b).mpr h
        exact (congrArg (fun ρ ↦ ((dartRibbonGraph n ρ).faceOf (splitDartEquiv A (Sum.inr a)) =
          (dartRibbonGraph n ρ).faceOf (splitDartEquiv A (Sum.inr b)))) hτ_eq).mpr h1
      let hp1 : LabeledMarkedMapAt g₁ A.card S₁ x₁ a ds :=
        ⟨τ₁, m₁, hcell1, rfl,
          fun i h ↦ (hm'_ne ⟨i.1, hS₁_sub i.2⟩).1
            ((faceOf_congr (hm₁_eq i)).symm.trans
              ((hjoin_inl_eq _ _ h).trans (faceOf_congr hx₁))),
          fun i j h ↦ by
            have hij := hinj ⟨i.1, hS₁_sub i.2⟩ ⟨j.1, hS₁_sub j.2⟩
              ((faceOf_congr (hshift _)).symm.trans
                (((hbr.2.2.2.2.2.1 _ _ (hm'_ne _).1 (hm'_ne _).2).mpr
                  ((faceOf_congr (hm₁_eq i)).symm.trans
                    ((hjoin_inl_eq _ _ h).trans (faceOf_congr (hm₁_eq j))))).trans
                  (faceOf_congr (hshift _))))
            exact Subtype.ext (congrArg (fun z : S ↦ z.1) hij),
          fun i ↦ by
            have hd1 : (dartRibbonGraph A.card τ₁).faceDegree
                ((dartRibbonGraph A.card τ₁).faceOf (m₁ i)) =
                (dartRibbonGraph n τ).faceDegree
                  ((dartRibbonGraph n τ).faceOf (m' ⟨i.1, hS₁_sub i.2⟩)) := by
              have h2 := congrArg (fun ρ ↦ (dartRibbonGraph n ρ).faceDegree
                ((dartRibbonGraph n ρ).faceOf (splitDartEquiv A (Sum.inl (m₁ i))))) hτ_eq
              exact ((joinPerm_faceDegree_inl A τ₁ τ₂ (m₁ i)).symm.trans h2.symm).trans
                (faceDegree_congr (hm₁_eq i))
            exact (hd1.trans ((hbr.2.2.2.2.2.2 _ (hm'_ne _).1 (hm'_ne _).2).symm.trans
              (faceDegree_congr (hshift _)))).trans (hdeg _)⟩
      let hp2 : LabeledMarkedMapAt (g - g₁) (n - A.card) (S \ S₁) y₂ (d₀ - 2 - a) ds :=
        ⟨τ₂, m₂, hcell2, by omega,
          fun i h ↦ (hm'_ne ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩).2
            ((faceOf_congr (hm₂_eq i)).symm.trans
              ((hjoin_inr_eq _ _ h).trans (faceOf_congr hy₂))),
          fun i j h ↦ by
            have hij := hinj ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩
              ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩
              ((faceOf_congr (hshift _)).symm.trans
                (((hbr.2.2.2.2.2.1 _ _ (hm'_ne _).1 (hm'_ne _).2).mpr
                  ((faceOf_congr (hm₂_eq i)).symm.trans
                    ((hjoin_inr_eq _ _ h).trans (faceOf_congr (hm₂_eq j))))).trans
                  (faceOf_congr (hshift _))))
            exact Subtype.ext (congrArg (fun z : S ↦ z.1) hij),
          fun i ↦ by
            have hd1 : (dartRibbonGraph (n - A.card) τ₂).faceDegree
                ((dartRibbonGraph (n - A.card) τ₂).faceOf (m₂ i)) =
                (dartRibbonGraph n τ).faceDegree
                  ((dartRibbonGraph n τ).faceOf (m' ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)) := by
              have h2 := congrArg (fun ρ ↦ (dartRibbonGraph n ρ).faceDegree
                ((dartRibbonGraph n ρ).faceOf (splitDartEquiv A (Sum.inr (m₂ i))))) hτ_eq
              exact ((joinPerm_faceDegree_inr A τ₁ τ₂ (m₂ i)).symm.trans h2.symm).trans
                (faceDegree_congr (hm₂_eq i))
            exact (hd1.trans ((hbr.2.2.2.2.2.2 _ (hm'_ne _).1 (hm'_ne _).2).symm.trans
              (faceDegree_congr (hshift _)))).trans (hdeg _)⟩
      refine ⟨⟨⟨A, hA1, hA2⟩, ⟨g₁, Finset.mem_range.mpr (by omega)⟩,
        ⟨S₁, Finset.mem_powerset.mpr hS₁_sub⟩, ⟨a, Finset.mem_range.mpr (by omega)⟩,
        x₁, y₂, hp1, hp2⟩, ?_⟩
      exact Subtype.ext (SplicedMap.ext
        (by change shiftDart n (splitDartEquiv A (Sum.inl x₁)) = _; rw [hx₁])
        (Subtype.ext (by change shiftDart n (splitDartEquiv A (Sum.inr y₂)) = _; rw [hy₂]))
        (by change joinPerm A τ₁ τ₂ = τ; exact hτ_eq.symm)
        (funext fun i ↦ by
          change shiftDart n (if hi : i.1 ∈ S₁ then splitDartEquiv A (Sum.inl (m₁ ⟨i.1, hi⟩))
            else splitDartEquiv A (Sum.inr (m₂ ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩))) = m i
          split_ifs with hi
          · rw [hm₁_eq ⟨i.1, hi⟩, hshift i]
          · rw [hm₂_eq ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩, hshift i]))
  · simp only [hd, ↓reduceIte]
    have hemp : IsEmpty {x : SplicedMap g n S d₀ ds // regimeOf x = 2} :=
      ⟨fun ⟨⟨w, v, τ, _, _, hd0, _, _, _⟩, hr⟩ ↦ by
        obtain ⟨hw0, hv1, h01, _⟩ := (regimeOf_eq_two_iff _).mp hr
        obtain ⟨u₂, hv_eq⟩ : ∃ u₂ : Fin (2 * n), v = ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩ :=
          ⟨unshiftDart v.1 v.2 hv1, Subtype.ext (shiftDart_unshiftDart v.1 v.2 hv1).symm⟩
        subst hv_eq
        obtain ⟨u₁, hw_eq, hne_f⟩ := (splice_faceOf_zero_eq_one_iff hn w u₂ τ hw0).1.mp h01
        subst hw_eq
        have h1 : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₁) +
            (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₂) + 2 = d₀ :=
          (splice_bridgeOrHandle_props hn u₁ u₂ τ hne_f).2.2.2.1.symm.trans hd0
        omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

end SplicedPartition

end PaperLib.RootedMap
