module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.TutteBridge

import Mathlib.Algebra.BigOperators.Field

/-!
# Tutte's Root-Edge Deletion Recurrence for Multi-Marked Rooted Orientable Maps

This module completes the six-way partition of `SplicedMap` by counting regimes `3` (handle-cut),
`4` (unmarked face-split), and `5` (marked face-split), and assembles the full multi-marked
Tutte root-edge deletion recurrence `markedMapCount_succ`.
-/

public section

namespace PaperLib.RootedMap

open Equiv TauCeti
open scoped Nat

/-! ### 1. Counting Regimes `3`, `4`, and `5` -/

section HighRegimes

/-- Fiber `3` (Handle-cut). -/
private lemma card_fiber_three {g n : ℕ} (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ)
    {j₀ : ℕ} (hj₀ : j₀ ∉ S) :
    Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 3} =
      if 1 ≤ g ∧ 2 ≤ d₀ then
        2 * n * ∑ a ∈ Finset.range (d₀ - 1),
          rawCount (g - 1) n (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a))
      else 0 := by
  classical
  by_cases hgd : 1 ≤ g ∧ 2 ≤ d₀
  · simp only [hgd]
    let T := Σ (u₁ : Fin (2 * n)) (a : Finset.range (d₀ - 1)),
      LabeledMarkedMapAt (g - 1) n (insert j₀ S) u₁ a.1 (Function.update ds j₀ (d₀ - 2 - a.1))
    have hcardT : Nat.card T = 2 * n * ∑ a ∈ Finset.range (d₀ - 1),
        rawCount (g - 1) n (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a)) := by
      simp only [T, Nat.card_sigma, card_labeledMarkedMapAt_eq_rawCount _ hn,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Finset.sum_coe_sort (Finset.range (d₀ - 1)) (fun a ↦
        rawCount (g - 1) n (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a)))]
    rw [← hcardT]
    let f : T → {x : SplicedMap g n S d₀ ds // regimeOf x = 3} :=
      fun ⟨u₁, a, ⟨τ, m'', hcell', ha_deg, hne', hinj', hdeg'⟩⟩ ↦
        let u₂ : Fin (2 * n) := m'' ⟨j₀, Finset.mem_insert_self j₀ S⟩
        have hne_f : (dartRibbonGraph n τ).faceOf u₁ ≠ (dartRibbonGraph n τ).faceOf u₂ :=
          (hne' ⟨j₀, Finset.mem_insert_self j₀ S⟩).symm
        let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩
        have hbr := splice_bridgeOrHandle_props hn u₁ u₂ τ hne_f
        have hconn' := ((isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' τ).mp hcell').1
        have hconnM : (dartRibbonGraph (n + 1)
            (spliceSigma n (shiftDart n u₁) v τ)).IsConnected := hbr.1.mpr (Or.inl hconn')
        have hcellM : IsCellularDartRotation g (n + 1) (spliceSigma n (shiftDart n u₁) v τ) := by
          rw [isCellularDartRotation_iff_isConnected_and_genus_eq (by omega)]
          refine ⟨hconnM, ?_⟩
          have hχM := hconnM.two_sub_two_mul_genus
          have hχ' := hcell'.eulerChar_eq hn.ne'
          have hχbr : (dartRibbonGraph n τ).eulerChar =
              (dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u₁) v τ)).eulerChar + 2 :=
            hbr.2.1
          have heq : (2 : ℤ) - 2 *
              ((dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u₁) v τ)).genus : ℤ) + 2 =
              2 - 2 * ((g - 1 : ℕ) : ℤ) := by
            rw [hχM, ← hχbr, hχ']
          have hg_sub : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := Nat.cast_sub hgd.1
          omega
        have ha_le : a.1 ≤ d₀ - 2 := by have := Finset.mem_range.mp a.2; omega
        have hdu2 : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₂) =
            d₀ - 2 - a.1 := by
          have := hdeg' ⟨j₀, Finset.mem_insert_self j₀ S⟩
          simpa using this
        have hmi_ne1 : ∀ i : S, (dartRibbonGraph n τ).faceOf
            (m'' ⟨i.1, Finset.mem_insert_of_mem i.2⟩) ≠ (dartRibbonGraph n τ).faceOf u₁ :=
          fun i ↦ hne' ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        have hmi_ne2 : ∀ i : S, (dartRibbonGraph n τ).faceOf
            (m'' ⟨i.1, Finset.mem_insert_of_mem i.2⟩) ≠ (dartRibbonGraph n τ).faceOf u₂ :=
          fun i h ↦ by
            have heq := hinj' ⟨i.1, Finset.mem_insert_of_mem i.2⟩
              ⟨j₀, Finset.mem_insert_self j₀ S⟩ h
            have hval : i.1 = j₀ := congrArg (fun z : (insert j₀ S : Finset ℕ) ↦ z.1) heq
            exact hj₀ (hval ▸ i.2)
        ⟨⟨shiftDart n u₁, v, τ, fun i ↦ shiftDart n (m'' ⟨i.1, Finset.mem_insert_of_mem i.2⟩),
          hcellM,
          by rw [hbr.2.2.2.1, ha_deg, hdu2]; omega,
          fun i h ↦ by
            rcases (hbr.2.2.2.2.1 _).mp h with h1 | h2
            · exact hmi_ne1 i h1
            · exact hmi_ne2 i h2,
          fun i j h ↦ by
            have hf := (hbr.2.2.2.2.2.1 _ _ (hmi_ne1 i) (hmi_ne2 i)).mp h
            have heq := hinj' ⟨i.1, Finset.mem_insert_of_mem i.2⟩
              ⟨j.1, Finset.mem_insert_of_mem j.2⟩ hf
            exact Subtype.ext (congrArg (fun z : (insert j₀ S : Finset ℕ) ↦ z.1) heq),
          fun i ↦ by
            rw [hbr.2.2.2.2.2.2 _ (hmi_ne1 i) (hmi_ne2 i)]
            have hd' := hdeg' ⟨i.1, Finset.mem_insert_of_mem i.2⟩
            have hne_j0 : i.1 ≠ j₀ := fun h ↦ hj₀ (h ▸ i.2)
            simpa [Function.update_of_ne hne_j0] using hd'⟩,
          (regimeOf_eq_three_iff _).mpr ⟨shiftDart_ne_zero n u₁, shiftDart_ne_one n u₂,
            hbr.2.2.1, hconn'⟩⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
    · rintro ⟨u₁, a, ⟨τ, m'', _, h₁d, _, _, _⟩⟩ ⟨u₁', a', ⟨τ', m''', _, h₂d, _, _, _⟩⟩ heq
      have hw := congrArg (fun z ↦ z.1.w) heq
      have hv := congrArg (fun z ↦ z.1.v.1) heq
      have hτ := congrArg (fun z ↦ z.1.τ) heq
      have hm := congrArg (fun z ↦ z.1.marks) heq
      dsimp only [f] at hw hv hτ hm
      have hu1 : u₁ = u₁' := shiftDart_injective n hw
      subst hu1; subst hτ
      have ha_eq : a = a' := Subtype.ext (h₁d.symm.trans h₂d)
      subst ha_eq
      have hm_eq : m'' = m''' := funext fun ⟨k, hk⟩ ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact shiftDart_injective n hv
        · exact shiftDart_injective n (congrFun hm ⟨k, hkS⟩)
      subst hm_eq
      rfl
    · rintro ⟨⟨w, v, τ, m, hcell, hd0, hne, hinj, hdeg⟩, hr⟩
      obtain ⟨hw0, hv1, h01, hconn'⟩ := (regimeOf_eq_three_iff _).mp hr
      obtain ⟨u₂, hv_eq⟩ : ∃ u₂ : Fin (2 * n), v = ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩ :=
        ⟨unshiftDart v.1 v.2 hv1, Subtype.ext (shiftDart_unshiftDart v.1 v.2 hv1).symm⟩
      subst hv_eq
      obtain ⟨u₁, hw_eq, hne_f⟩ := (splice_faceOf_zero_eq_one_iff hn w u₂ τ hw0).1.mp h01
      subst hw_eq
      have hbr := splice_bridgeOrHandle_props hn u₁ u₂ τ hne_f
      have hcell' : IsCellularDartRotation (g - 1) n τ := by
        rw [isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne']
        refine ⟨hconn', ?_⟩
        have hχM := hcell.eulerChar_eq (by omega)
        have hχ' := hconn'.two_sub_two_mul_genus
        have hχbr : (dartRibbonGraph n τ).eulerChar =
            (dartRibbonGraph (n + 1)
              (spliceSigma n (shiftDart n u₁) ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩ τ)).eulerChar
              + 2 := hbr.2.1
        have heq : (2 : ℤ) - 2 * ((dartRibbonGraph n τ).genus : ℤ) =
            (2 - 2 * (g : ℤ)) + 2 := by
          rw [hχ', hχbr, hχM]
        have hg_sub : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := Nat.cast_sub hgd.1
        omega
      set a := (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₁)
      have hdeg_sum : a + (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₂) + 2 =
          d₀ := hbr.2.2.2.1.symm.trans hd0
      have hm_ne0 : ∀ i : S, m i ≠ 0 := fun i h ↦ hne i (faceOf_congr h)
      have hm_ne1 : ∀ i : S, m i ≠ 1 := fun i h ↦ hne i ((faceOf_congr h).trans hbr.2.2.1.symm)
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
      let m'' : ↥(insert j₀ S) → Fin (2 * n) := fun i ↦
        if hi : i.1 = j₀ then u₂
        else m' ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
      refine ⟨⟨u₁, ⟨a, Finset.mem_range.mpr (by omega)⟩, ⟨τ, m'', hcell', rfl,
        fun i ↦ by
          dsimp only [m'']
          split_ifs with hi
          · exact hne_f.symm
          · exact (hm'_ne _).1,
        fun i j h ↦ by
          dsimp only [m''] at h
          split_ifs at h with hi hj hj
          · exact Subtype.ext (hi.trans hj.symm)
          · exact absurd h.symm (hm'_ne _).2
          · exact absurd h (hm'_ne _).2
          · have hij := hinj ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
              ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩
              ((faceOf_congr (hshift _)).symm.trans
                (((hbr.2.2.2.2.2.1 _ _ (hm'_ne _).1 (hm'_ne _).2).mpr h).trans
                  (faceOf_congr (hshift _))))
            exact Subtype.ext (congrArg (fun z : S ↦ z.1) hij),
        fun i ↦ by
          dsimp only [m'']
          split_ifs with hi
          · rw [hi, Function.update_self]; omega
          · rw [Function.update_of_ne hi]
            have hd' := hdeg ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
            exact ((hbr.2.2.2.2.2.2 _ (hm'_ne _).1 (hm'_ne _).2).symm.trans
              (faceDegree_congr (hshift _))).trans hd'⟩⟩, ?_⟩
      exact Subtype.ext (SplicedMap.ext rfl (Subtype.ext (by
        dsimp only [f, m'']; simp)) rfl (funext fun i ↦ by
          have hne_j0 : i.1 ≠ j₀ := fun h ↦ hj₀ (h ▸ i.2)
          dsimp only [f, m'']
          simp [hne_j0, hshift i]))
  · simp only [hgd, ↓reduceIte]
    have hemp : IsEmpty {x : SplicedMap g n S d₀ ds // regimeOf x = 3} :=
      ⟨fun ⟨⟨w, v, τ, _, hcell, hd0, _, _, _⟩, hr⟩ ↦ by
        obtain ⟨hw0, hv1, h01, hconn'⟩ := (regimeOf_eq_three_iff _).mp hr
        obtain ⟨u₂, hv_eq⟩ : ∃ u₂ : Fin (2 * n), v = ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩ :=
          ⟨unshiftDart v.1 v.2 hv1, Subtype.ext (shiftDart_unshiftDart v.1 v.2 hv1).symm⟩
        subst hv_eq
        obtain ⟨u₁, hw_eq, hne_f⟩ := (splice_faceOf_zero_eq_one_iff hn w u₂ τ hw0).1.mp h01
        subst hw_eq
        have hbr := splice_bridgeOrHandle_props hn u₁ u₂ τ hne_f
        have hχM := hcell.eulerChar_eq (by omega)
        have hχ' := hconn'.two_sub_two_mul_genus
        have hχbr : (dartRibbonGraph n τ).eulerChar =
            (dartRibbonGraph (n + 1)
              (spliceSigma n (shiftDart n u₁) ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩ τ)).eulerChar
              + 2 := hbr.2.1
        have heq : (2 : ℤ) - 2 * ((dartRibbonGraph n τ).genus : ℤ) =
            (2 - 2 * (g : ℤ)) + 2 := by
          rw [hχ', hχbr, hχM]
        have hdeg : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₁) +
            (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u₂) + 2 = d₀ :=
          hbr.2.2.2.1.symm.trans hd0
        exact hgd ⟨by omega, by omega⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

/-- Fiber `4` (Unmarked face-split). -/
private lemma card_fiber_four {g n : ℕ} (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 4} =
      if 1 ≤ d₀ then
        2 * n * ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), rawCount g n S m ds
      else 0 := by
  classical
  by_cases hd : 1 ≤ d₀
  · simp only [hd, ↓reduceIte]
    let T := Σ (u : Fin (2 * n)) (m : Finset.Ico (d₀ - 1) (2 * n + 1)),
      LabeledMarkedMapAt g n S u m.1 ds
    have hcardT : Nat.card T = 2 * n *
        ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), rawCount g n S m ds := by
      simp only [T, Nat.card_sigma, card_labeledMarkedMapAt_eq_rawCount _ hn,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Finset.sum_coe_sort (Finset.Ico (d₀ - 1) (2 * n + 1)) (fun m ↦ rawCount g n S m ds)]
    rw [← hcardT]
    let f : T → {x : SplicedMap g n S d₀ ds // regimeOf x = 4} :=
      fun ⟨u, mdeg, ⟨τ, m', hcell', hdu, hne', hinj', hdeg'⟩⟩ ↦
        have hm_ge : d₀ - 1 ≤ mdeg.1 := (Finset.mem_Ico.mp mdeg.2).1
        have hkm : d₀ ≤ (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 1 := by
          omega
        let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u, shiftDart_ne_zero n u⟩
        let ψ₁ : Perm (Fin (2 * (n + 1))) :=
          Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) * extendPerm n (dartFacePerm n τ)
        let w : Fin (2 * (n + 1)) := (ψ₁ ^ d₀) 1
        have hfs := splice_faceSplit_props hn u τ hd hkm
        have h1 := (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' τ).mp hcell'
        have hconnM : (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).IsConnected :=
          hfs.1.mpr h1.1
        have hw_ne0 : w ≠ 0 := fun hw0 ↦ by
          have hψ1_0 : ψ₁ 0 = 0 := by
            dsimp only [ψ₁]
            rw [Perm.mul_apply, extendPerm_zero,
              Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin n) (shiftDart_ne_zero n u).symm]
          have hsc : ψ₁.SameCycle 1 0 := ⟨(d₀ : ℤ), by rw [zpow_natCast]; exact hw0⟩
          exact zero_ne_one_fin n (hsc.symm.eq_of_left hψ1_0)
        ⟨⟨w, v, τ, fun i ↦ shiftDart n (m' i),
          (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mpr
            ⟨hconnM, (hfs.2.1 hconnM).trans h1.2⟩,
          hfs.2.2.2.1,
          fun i h ↦ hne' i ((hfs.2.2.2.2.2.1 (m' i)).mp (Or.inl h)),
          fun i j h ↦ hinj' i j ((hfs.2.2.2.2.2.2.1 (m' i) (m' j) (hne' i)).mp h),
          fun i ↦ (hfs.2.2.2.2.2.2.2 (m' i) (hne' i)).trans (hdeg' i)⟩,
          (regimeOf_eq_four_iff _).mpr ⟨hw_ne0, shiftDart_ne_one n u, hfs.2.2.1,
            fun i h ↦ hne' i ((hfs.2.2.2.2.2.1 (m' i)).mp (Or.inr h))⟩⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
    · rintro ⟨u, mdeg, ⟨τ, m', _, h₁d, _, _, _⟩⟩ ⟨u', mdeg', ⟨τ', m'', _, h₂d, _, _, _⟩⟩ heq
      have hv := congrArg (fun z ↦ z.1.v.1) heq
      have hτ := congrArg (fun z ↦ z.1.τ) heq
      have hm := congrArg (fun z ↦ z.1.marks) heq
      dsimp only [f] at hv hτ hm
      have hu : u = u' := shiftDart_injective n hv
      subst hu; subst hτ
      have hmdeg : mdeg = mdeg' := Subtype.ext (h₁d.symm.trans h₂d)
      subst hmdeg
      have hm_eq : m' = m'' := funext fun i ↦ shiftDart_injective n (congrFun hm i)
      subst hm_eq
      rfl
    · rintro ⟨⟨w, v, τ, m, hcell, hd0, hne, hinj, hdeg⟩, hr⟩
      obtain ⟨hw0, hv1, h01_ne, hne1⟩ := (regimeOf_eq_four_iff _).mp hr
      obtain ⟨u, hv_eq⟩ : ∃ u : Fin (2 * n), v = ⟨shiftDart n u, shiftDart_ne_zero n u⟩ :=
        ⟨unshiftDart v.1 v.2 hv1, Subtype.ext (shiftDart_unshiftDart v.1 v.2 hv1).symm⟩
      subst hv_eq
      obtain ⟨k, hk1, hkm, hwk⟩ := (splice_faceOf_zero_eq_one_iff hn w u τ hw0).2.mp h01_ne
      subst hwk
      have hfs := splice_faceSplit_props hn u τ hk1 hkm
      have hk_eq : k = d₀ := hfs.2.2.2.1.symm.trans hd0
      subst k
      have hcell' : IsCellularDartRotation g n τ := by
        have h1 := (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell
        exact (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' _).mpr
          ⟨hfs.1.mp h1.1, (hfs.2.1 h1.1).symm.trans h1.2⟩
      set mdeg := (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u)
      have hm_le : mdeg ≤ 2 * n := faceDegree_le_two_mul_dartRibbonGraph τ u
      have hm_ne0 : ∀ i : S, m i ≠ 0 := fun i h ↦ hne i (faceOf_congr h)
      have hm_ne1 : ∀ i : S, m i ≠ 1 := fun i h ↦ hne1 i (faceOf_congr h)
      let m' : S → Fin (2 * n) := fun i ↦ unshiftDart (m i) (hm_ne0 i) (hm_ne1 i)
      have hshift : ∀ i : S, shiftDart n (m' i) = m i := fun i ↦
        shiftDart_unshiftDart (m i) (hm_ne0 i) (hm_ne1 i)
      have hne' : ∀ i : S, (dartRibbonGraph n τ).faceOf (m' i) ≠
          (dartRibbonGraph n τ).faceOf u := fun i h ↦ by
        rcases (hfs.2.2.2.2.2.1 (m' i)).mpr h with h0 | h1
        · exact hne i ((faceOf_congr (hshift i)).symm.trans h0)
        · exact hne1 i ((faceOf_congr (hshift i)).symm.trans h1)
      refine ⟨⟨u, ⟨mdeg, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩,
        ⟨τ, m', hcell', rfl, hne',
          fun i j h ↦ hinj i j ((faceOf_congr (hshift i)).symm.trans
            (((hfs.2.2.2.2.2.2.1 (m' i) (m' j) (hne' i)).mpr h).trans
              (faceOf_congr (hshift j)))),
          fun i ↦ ((hfs.2.2.2.2.2.2.2 (m' i) (hne' i)).symm.trans
            (faceDegree_congr (hshift i))).trans (hdeg i)⟩⟩, ?_⟩
      exact Subtype.ext (SplicedMap.ext rfl rfl rfl (funext hshift))
  · simp only [hd, ↓reduceIte]
    have hemp : IsEmpty {x : SplicedMap g n S d₀ ds // regimeOf x = 4} :=
      ⟨fun ⟨⟨w, v, τ, _, _, hd0, _, _, _⟩, _⟩ ↦ by
        have hpos := faceDegree_pos_dartRibbonGraph (spliceSigma n w v τ) (0 : Fin (2 * (n + 1)))
        omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

/-- Fiber `5` (Marked face-split). -/
private lemma card_fiber_five {g n : ℕ} (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 5} =
      if 1 ≤ d₀ then
        2 * n * ∑ j ∈ S, ds j * rawCount g n (S.erase j) (d₀ + ds j - 2) ds
      else 0 := by
  classical
  by_cases hd : 1 ≤ d₀
  · simp only [hd, ↓reduceIte]
    let T := Σ (u : Fin (2 * n)) (j : S) (r : Fin (ds j.1)),
      LabeledMarkedMapAt g n (S.erase j.1) u (d₀ + ds j.1 - 2) ds
    have hcardT : Nat.card T = 2 * n *
        ∑ j ∈ S, ds j * rawCount g n (S.erase j) (d₀ + ds j - 2) ds := by
      simp only [T, Nat.card_sigma, card_labeledMarkedMapAt_eq_rawCount _ hn,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Finset.sum_coe_sort S (fun j ↦ ds j * rawCount g n (S.erase j) (d₀ + ds j - 2) ds)]
    rw [← hcardT]
    let f : T → {x : SplicedMap g n S d₀ ds // regimeOf x = 5} :=
      fun ⟨u, j, r, ⟨τ, m', hcell', hdu, hne', hinj', hdeg'⟩⟩ ↦
        have hdj_pos : 1 ≤ ds j.1 := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ r))
        have hkm : d₀ ≤ (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 1 := by
          omega
        let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u, shiftDart_ne_zero n u⟩
        let ψ₁ : Perm (Fin (2 * (n + 1))) :=
          Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) * extendPerm n (dartFacePerm n τ)
        let w : Fin (2 * (n + 1)) := (ψ₁ ^ d₀) 1
        let M := dartRibbonGraph (n + 1) (spliceSigma n w v τ)
        have hfs := splice_faceSplit_props hn u τ hd hkm
        have hdeg1 : M.faceDegree (M.faceOf (1 : Fin (2 * (n + 1)))) = ds j.1 := by
          have h1 : M.faceDegree (M.faceOf (1 : Fin (2 * (n + 1)))) =
              (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 2 - d₀ :=
            hfs.2.2.2.2.1
          omega
        let zj : Fin (2 * (n + 1)) := (M.faceCycleEquiv (1 : Fin (2 * (n + 1)))
          (Fin.cast hdeg1.symm r)).1
        have hzj_face : M.faceOf zj = M.faceOf (1 : Fin (2 * (n + 1))) :=
          (M.faceCycleEquiv (1 : Fin (2 * (n + 1))) (Fin.cast hdeg1.symm r)).2
        have h1 := (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' τ).mp hcell'
        have hconnM : M.IsConnected := hfs.1.mpr h1.1
        have hw_ne0 : w ≠ 0 := fun hw0 ↦ by
          have hψ1_0 : ψ₁ 0 = 0 := by
            dsimp only [ψ₁]
            rw [Perm.mul_apply, extendPerm_zero,
              Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin n) (shiftDart_ne_zero n u).symm]
          have hsc : ψ₁.SameCycle 1 0 := ⟨(d₀ : ℤ), by rw [zpow_natCast]; exact hw0⟩
          exact zero_ne_one_fin n (hsc.symm.eq_of_left hψ1_0)
        let m : S → Fin (2 * (n + 1)) := fun i ↦
          if hi : i = j then zj
          else shiftDart n (m' ⟨i.1, Finset.mem_erase.mpr ⟨fun h ↦ hi (Subtype.ext h), i.2⟩⟩)
        ⟨⟨w, v, τ, m,
          (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mpr
            ⟨hconnM, (hfs.2.1 hconnM).trans h1.2⟩,
          hfs.2.2.2.1,
          fun i ↦ by
            dsimp only [m]
            split_ifs with hi
            · rw [hzj_face]; exact hfs.2.2.1.symm
            · intro h; exact hne' _ ((hfs.2.2.2.2.2.1 _).mp (Or.inl h)),
          fun i₁ i₂ h ↦ by
            dsimp only [m] at h
            split_ifs at h with h1i h2i h2i
            · exact h1i.trans h2i.symm
            · rw [hzj_face] at h
              exact absurd ((hfs.2.2.2.2.2.1 _).mp (Or.inr h.symm)) (hne' _)
            · rw [hzj_face] at h
              exact absurd ((hfs.2.2.2.2.2.1 _).mp (Or.inr h)) (hne' _)
            · have heq := hinj' _ _ ((hfs.2.2.2.2.2.2.1 _ _ (hne' _)).mp h)
              exact Subtype.ext (congrArg (fun z : (S.erase j.1 : Finset ℕ) ↦ z.1) heq),
          fun i ↦ by
            dsimp only [m]
            split_ifs with hi
            · subst hi; rw [hzj_face, hdeg1]
            · exact (hfs.2.2.2.2.2.2.2 _ (hne' _)).trans (hdeg' _)⟩,
          (regimeOf_eq_five_iff _).mpr ⟨hw_ne0, shiftDart_ne_one n u, hfs.2.2.1, j, by
            change M.faceOf (m j) = M.faceOf (1 : Fin (2 * (n + 1)))
            dsimp only [m]
            simp only [↓reduceDIte]
            exact hzj_face⟩⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
    · rintro ⟨u, j, r, ⟨τ, m', _, h₁d, _, _, _⟩⟩ ⟨u', j', r', ⟨τ', m'', _, _, h₂n, _, _⟩⟩ heq
      have hv := congrArg (fun z ↦ z.1.v.1) heq
      have hτ := congrArg (fun z ↦ z.1.τ) heq
      have hm := congrArg (fun z ↦ z.1.marks) heq
      dsimp only [f] at hv hτ hm
      have hu : u = u' := shiftDart_injective n hv
      subst hu; subst hτ
      have hj : j = j' := by
        by_contra hne_j
        have hdj_pos : 1 ≤ ds j.1 := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ r))
        have hkm : d₀ ≤ (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 1 := by
          omega
        have hfs := splice_faceSplit_props hn u τ hd hkm
        let M := dartRibbonGraph (n + 1)
          (spliceSigma n (((Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) *
            extendPerm n (dartFacePerm n τ)) ^ d₀) 1)
            ⟨shiftDart n u, shiftDart_ne_zero n u⟩ τ)
        have hmj := congrFun hm j
        simp only [↓reduceDIte, hne_j] at hmj
        have hf1 : M.faceOf
            (shiftDart n (m'' ⟨j.1, Finset.mem_erase.mpr ⟨fun h ↦ hne_j (Subtype.ext h), j.2⟩⟩)) =
            M.faceOf (1 : Fin (2 * (n + 1))) :=
          (faceOf_congr hmj.symm).trans
            ((M.faceCycleEquiv (1 : Fin (2 * (n + 1))) (Fin.cast _ r)).2)
        exact h₂n _ ((hfs.2.2.2.2.2.1 _).mp (Or.inr hf1))
      subst hj
      have hr_eq : r = r' := by
        let M := dartRibbonGraph (n + 1)
          (spliceSigma n (((Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) *
            extendPerm n (dartFacePerm n τ)) ^ d₀) 1)
            ⟨shiftDart n u, shiftDart_ne_zero n u⟩ τ)
        have hmj := congrFun hm j
        simp only [↓reduceDIte] at hmj
        have hinj_eq := (M.faceCycleEquiv (1 : Fin (2 * (n + 1)))).injective (Subtype.ext hmj)
        exact Fin.cast_injective _ hinj_eq
      subst hr_eq
      have hm_eq : m' = m'' := funext fun ⟨k, hk⟩ ↦ by
        have hkS : k ∈ S := Finset.mem_of_mem_erase hk
        have hkne : (⟨k, hkS⟩ : S) ≠ j := fun h ↦
          (Finset.mem_erase.mp hk).1 (congrArg (fun z : S ↦ z.1) h)
        have hmk := congrFun hm ⟨k, hkS⟩
        simp only [hkne, ↓reduceDIte] at hmk
        exact shiftDart_injective n hmk
      subst hm_eq
      rfl
    · rintro ⟨⟨w, v, τ, m, hcell, hd0, hne, hinj, hdeg⟩, hr⟩
      obtain ⟨hw0, hv1, h01_ne, j, hj_face⟩ := (regimeOf_eq_five_iff _).mp hr
      obtain ⟨u, hv_eq⟩ : ∃ u : Fin (2 * n), v = ⟨shiftDart n u, shiftDart_ne_zero n u⟩ :=
        ⟨unshiftDart v.1 v.2 hv1, Subtype.ext (shiftDart_unshiftDart v.1 v.2 hv1).symm⟩
      subst hv_eq
      obtain ⟨k, hk1, hkm, hwk⟩ := (splice_faceOf_zero_eq_one_iff hn w u τ hw0).2.mp h01_ne
      subst hwk
      have hfs := splice_faceSplit_props hn u τ hk1 hkm
      have hk_eq : k = d₀ := hfs.2.2.2.1.symm.trans hd0
      subst k
      have hcell' : IsCellularDartRotation g n τ := by
        have h1 := (isCellularDartRotation_iff_isConnected_and_genus_eq (by omega) _).mp hcell
        exact (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' _).mpr
          ⟨hfs.1.mp h1.1, (hfs.2.1 h1.1).symm.trans h1.2⟩
      set M := dartRibbonGraph (n + 1) (spliceSigma n
        (((Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) *
          extendPerm n (dartFacePerm n τ)) ^ d₀) 1)
        ⟨shiftDart n u, shiftDart_ne_zero n u⟩ τ)
      have hj_face' : M.faceOf (m j) = M.faceOf (1 : Fin (2 * (n + 1))) := hj_face
      have hdeg1 : M.faceDegree (M.faceOf (1 : Fin (2 * (n + 1)))) = ds j.1 := by
        have h1 : M.faceDegree (M.faceOf (m j)) = ds j.1 := hdeg j
        rwa [hj_face'] at h1
      have hdu : (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) =
          d₀ + ds j.1 - 2 := by
        have h2 : M.faceDegree (M.faceOf (1 : Fin (2 * (n + 1)))) =
            (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 2 - d₀ :=
          hfs.2.2.2.2.1
        have hpos : 0 < M.faceDegree (M.faceOf (1 : Fin (2 * (n + 1)))) :=
          faceDegree_pos_dartRibbonGraph _ (1 : Fin (2 * (n + 1)))
        omega
      let r : Fin (ds j.1) :=
        Fin.cast hdeg1 ((M.faceCycleEquiv (1 : Fin (2 * (n + 1)))).symm ⟨m j, hj_face'⟩)
      have hm_ne0 : ∀ i : (S.erase j.1 : Finset ℕ), m ⟨i.1, Finset.mem_of_mem_erase i.2⟩ ≠ 0 :=
        fun i h ↦ hne ⟨i.1, Finset.mem_of_mem_erase i.2⟩ (faceOf_congr h)
      have hm_ne1 : ∀ i : (S.erase j.1 : Finset ℕ), m ⟨i.1, Finset.mem_of_mem_erase i.2⟩ ≠ 1 :=
        fun i h ↦ by
          have heq := hinj ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
            ((faceOf_congr h).trans hj_face'.symm)
          exact (Finset.mem_erase.mp i.2).1 (congrArg (fun z : S ↦ z.1) heq)
      let m' : (S.erase j.1 : Finset ℕ) → Fin (2 * n) := fun i ↦
        unshiftDart (m ⟨i.1, Finset.mem_of_mem_erase i.2⟩) (hm_ne0 i) (hm_ne1 i)
      have hshift : ∀ i : (S.erase j.1 : Finset ℕ),
          shiftDart n (m' i) = m ⟨i.1, Finset.mem_of_mem_erase i.2⟩ := fun i ↦
        shiftDart_unshiftDart _ (hm_ne0 i) (hm_ne1 i)
      have hne' : ∀ i : (S.erase j.1 : Finset ℕ),
          (dartRibbonGraph n τ).faceOf (m' i) ≠ (dartRibbonGraph n τ).faceOf u := fun i h ↦ by
        rcases (hfs.2.2.2.2.2.1 (m' i)).mpr h with h0 | h1
        · exact hne ⟨i.1, Finset.mem_of_mem_erase i.2⟩ ((faceOf_congr (hshift i)).symm.trans h0)
        · have heq := hinj ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
            ((faceOf_congr (hshift i)).symm.trans (h1.trans hj_face'.symm))
          exact (Finset.mem_erase.mp i.2).1 (congrArg (fun z : S ↦ z.1) heq)
      refine ⟨⟨u, j, r, ⟨τ, m', hcell', hdu, hne',
        fun i₁ i₂ h ↦ by
          have heq := hinj ⟨i₁.1, Finset.mem_of_mem_erase i₁.2⟩
            ⟨i₂.1, Finset.mem_of_mem_erase i₂.2⟩
            ((faceOf_congr (hshift i₁)).symm.trans
              (((hfs.2.2.2.2.2.2.1 (m' i₁) (m' i₂) (hne' i₁)).mpr h).trans
                (faceOf_congr (hshift i₂))))
          exact Subtype.ext (congrArg (fun z : S ↦ z.1) heq),
        fun i ↦ ((hfs.2.2.2.2.2.2.2 (m' i) (hne' i)).symm.trans
          (faceDegree_congr (hshift i))).trans
            (hdeg ⟨i.1, Finset.mem_of_mem_erase i.2⟩)⟩⟩, ?_⟩
      exact Subtype.ext (SplicedMap.ext rfl rfl rfl (funext fun i ↦ by
        dsimp only [f]
        by_cases hi : i = j
        · subst hi
          simp only [↓reduceDIte]
          simp [r, M]
        · simp only [hi, ↓reduceDIte]
          exact hshift ⟨i.1, Finset.mem_erase.mpr ⟨fun h ↦ hi (Subtype.ext h), i.2⟩⟩))
  · simp only [hd, ↓reduceIte]
    have hemp : IsEmpty {x : SplicedMap g n S d₀ ds // regimeOf x = 5} :=
      ⟨fun ⟨⟨w, v, τ, _, _, hd0, _, _, _⟩, _⟩ ↦ by
        have hpos := faceDegree_pos_dartRibbonGraph (spliceSigma n w v τ) (0 : Fin (2 * (n + 1)))
        omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

end HighRegimes

/-! ### 2. Main Recurrence Theorem `markedMapCount_succ` -/

/-- **Multi-marked Tutte root-edge deletion recurrence** for rooted orientable maps of arbitrary
genus `g`, edge count `n + 1`, root face degree `d₀`, and `S`-indexed additional marked faces
with prescribed degrees `ds`. -/
theorem markedMapCount_succ (g n : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ)
    {j₀ : ℕ} (hj₀ : j₀ ∉ S) :
    markedMapCount g (n + 1) S d₀ ds =
      (if 2 ≤ d₀ then
        ∑ n₁ ∈ Finset.range (n + 1), ∑ g₁ ∈ Finset.range (g + 1),
          ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            markedMapCount g₁ n₁ S₁ a ds *
              markedMapCount (g - g₁) (n - n₁) (S \ S₁) (d₀ - 2 - a) ds
      else 0) +
      (if 1 ≤ g ∧ 2 ≤ d₀ then
        ∑ a ∈ Finset.range (d₀ - 1),
          markedMapCount (g - 1) n (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a))
      else 0) +
      (if 1 ≤ d₀ then
        ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), markedMapCount g n S m ds
      else 0) +
      (if 1 ≤ d₀ then
        ∑ j ∈ S, (ds j : ℚ) * markedMapCount g n (S.erase j) (d₀ + ds j - 2) ds
      else 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact markedMapCount_succ_zero g S d₀ ds hj₀
  have hden_pos : ((2 ^ n * n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hden_prev_pos : ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hden_step : (2 ^ n * n.factorial : ℕ) =
      2 * n * (2 ^ (n - 1) * (n - 1).factorial) := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [hn_eq, pow_succ]
      ring
    have hf : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [hn_eq, Nat.factorial_succ]
      rw [← hn_eq]
    rw [hp, hf]; ring
  have hraw_div : ∀ (g' : ℕ) (S' : Finset ℕ) (d' : ℕ) (ds' : ℕ → ℕ),
      (2 * n * rawCount g' n S' d' ds' : ℚ) / ((2 ^ n * n.factorial : ℕ) : ℚ) =
        markedMapCount g' n S' d' ds' := fun g' S' d' ds' ↦ by
    rw [markedMapCount_of_pos g' hn, rawCount_of_pos g' hn, hden_step]
    push_cast
    rw [mul_div_mul_left _ _ (by positivity : (2 : ℚ) * (n : ℚ) ≠ 0)]
  have hsplit_card : Nat.card (LabeledMarkedMap g (n + 1) (Nat.succ_pos n) S d₀ ds) =
      Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 0} +
      Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 1} +
      Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 2} +
      Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 3} +
      Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 4} +
      Nat.card {x : SplicedMap g n S d₀ ds // regimeOf x = 5} := by
    rw [← card_splicedMap_eq,
      ← Nat.card_congr (Equiv.sigmaFiberEquiv (regimeOf (g := g) (n := n) (S := S) (d₀ := d₀)
        (ds := ds))),
      Nat.card_sigma, Fin.sum_univ_six]
  rw [markedMapCount_of_pos g (Nat.succ_pos n)]
  rw [hsplit_card]
  push_cast
  simp only [add_div]
  rw [card_fiber_zero hn, card_fiber_one hn, card_fiber_two hn, card_fiber_three hn _ _ _ hj₀,
    card_fiber_four hn, card_fiber_five hn]
  have hT3 : ((if 1 ≤ d₀ then
        2 * n * ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), rawCount g n S m ds else 0 : ℕ) : ℚ) /
      ((2 ^ n * n.factorial : ℕ) : ℚ) =
      if 1 ≤ d₀ then
        ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), markedMapCount g n S m ds else 0 := by
    split_ifs with hd
    · push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simpa using hraw_div g S m ds
    · simp
  have hT4 : ((if 1 ≤ d₀ then
        2 * n * ∑ j ∈ S, ds j * rawCount g n (S.erase j) (d₀ + ds j - 2) ds else 0 : ℕ) : ℚ) /
      ((2 ^ n * n.factorial : ℕ) : ℚ) =
      if 1 ≤ d₀ then
        ∑ j ∈ S, (ds j : ℚ) * markedMapCount g n (S.erase j) (d₀ + ds j - 2) ds else 0 := by
    split_ifs with hd
    · push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := hraw_div g (S.erase j) (d₀ + ds j - 2) ds
      push_cast at h
      rw [← h]
      ring
    · simp
  have hT2 : ((if 1 ≤ g ∧ 2 ≤ d₀ then
        2 * n * ∑ a ∈ Finset.range (d₀ - 1),
          rawCount (g - 1) n (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a))
        else 0 : ℕ) : ℚ) /
      ((2 ^ n * n.factorial : ℕ) : ℚ) =
      if 1 ≤ g ∧ 2 ≤ d₀ then
        ∑ a ∈ Finset.range (d₀ - 1),
          markedMapCount (g - 1) n (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a))
      else 0 := by
    split_ifs with hgd
    · push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simpa using hraw_div (g - 1) (insert j₀ S) a (Function.update ds j₀ (d₀ - 2 - a))
    · simp
  have hT1 :
      ((if 2 ≤ d₀ then 2 * n * rawCount g n S (d₀ - 2) ds else 0 : ℕ) : ℚ) /
        ((2 ^ n * n.factorial : ℕ) : ℚ) +
      ((if 2 ≤ d₀ then 2 * n * rawCount g n S (d₀ - 2) ds else 0 : ℕ) : ℚ) /
        ((2 ^ n * n.factorial : ℕ) : ℚ) +
      ((if 2 ≤ d₀ then
          ∑ n₁ ∈ Finset.Ioo 0 n,
            n.choose n₁ * (2 * n₁) * (2 * (n - n₁)) *
              ∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
                rawCount g₁ n₁ S₁ a ds * rawCount (g - g₁) (n - n₁) (S \ S₁) (d₀ - 2 - a) ds
        else 0 : ℕ) : ℚ) /
        ((2 ^ n * n.factorial : ℕ) : ℚ) =
      if 2 ≤ d₀ then
        ∑ n₁ ∈ Finset.range (n + 1), ∑ g₁ ∈ Finset.range (g + 1),
          ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            markedMapCount g₁ n₁ S₁ a ds *
              markedMapCount (g - g₁) (n - n₁) (S \ S₁) (d₀ - 2 - a) ds
      else 0 := by
    split_ifs with hd
    · have hrange : Finset.range (n + 1) = insert 0 (insert n (Finset.Ioo 0 n)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        omega
      rw [hrange, Finset.sum_insert (by simp [hn.ne]),
        Finset.sum_insert (by simp)]
      have hterm0 : (∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            markedMapCount g₁ 0 S₁ a ds *
              markedMapCount (g - g₁) (n - 0) (S \ S₁) (d₀ - 2 - a) ds) =
          markedMapCount g n S (d₀ - 2) ds := by
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single ∅]
          · rw [Finset.sum_eq_single 0]
            · simp [markedMapCount_zero]
            · intro a _ ha0; simp [markedMapCount_zero, ha0]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · intro S₁ _ hS1; apply Finset.sum_eq_zero; intro a _; simp [markedMapCount_zero, hS1]
          · intro h; exact absurd (Finset.empty_mem_powerset S) h
        · intro g₁ _ hg1
          apply Finset.sum_eq_zero; intro S₁ _
          apply Finset.sum_eq_zero; intro a _
          simp [markedMapCount_zero, hg1]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos g)) h
      have htermN : (∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
            markedMapCount g₁ n S₁ a ds *
              markedMapCount (g - g₁) (n - n) (S \ S₁) (d₀ - 2 - a) ds) =
          markedMapCount g n S (d₀ - 2) ds := by
        rw [Finset.sum_eq_single g]
        · rw [Finset.sum_eq_single S]
          · rw [Finset.sum_eq_single (d₀ - 2)]
            · simp [markedMapCount_zero]
            · intro a ha ha_ne
              have ha_lt := Finset.mem_range.mp ha
              have hne0 : d₀ - 2 - a ≠ 0 := by omega
              simp [markedMapCount_zero, hne0]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · intro S₁ hS1 hS1_ne
            apply Finset.sum_eq_zero; intro a _
            have hdiff : S \ S₁ ≠ ∅ := fun h ↦ hS1_ne (Finset.Subset.antisymm
              (Finset.mem_powerset.mp hS1) (Finset.sdiff_eq_empty_iff_subset.mp h))
            simp [markedMapCount_zero, hdiff]
          · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h
        · intro g₁ hg1 hg1_ne
          have hg1_le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg1)
          have hsub : g - g₁ ≠ 0 := by omega
          apply Finset.sum_eq_zero; intro S₁ _
          apply Finset.sum_eq_zero; intro a _
          simp [markedMapCount_zero, hsub]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self g)) h
      have htermMid : ((∑ n₁ ∈ Finset.Ioo 0 n,
            n.choose n₁ * (2 * n₁) * (2 * (n - n₁)) *
              ∑ g₁ ∈ Finset.range (g + 1), ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
                rawCount g₁ n₁ S₁ a ds *
                  rawCount (g - g₁) (n - n₁) (S \ S₁) (d₀ - 2 - a) ds : ℕ) : ℚ) /
            ((2 ^ n * n.factorial : ℕ) : ℚ) =
          ∑ n₁ ∈ Finset.Ioo 0 n, ∑ g₁ ∈ Finset.range (g + 1),
            ∑ S₁ ∈ S.powerset, ∑ a ∈ Finset.range (d₀ - 1),
              markedMapCount g₁ n₁ S₁ a ds *
                markedMapCount (g - g₁) (n - n₁) (S \ S₁) (d₀ - 2 - a) ds := by
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
        obtain ⟨hn1_pos, hn1_lt⟩ := Finset.mem_Ioo.mp hn₁
        have hn2_pos : 0 < n - n₁ := by omega
        have hfac : n.choose n₁ * (2 * n₁) * (2 * (n - n₁)) *
            ((2 ^ (n₁ - 1) * (n₁ - 1).factorial) *
             (2 ^ (n - n₁ - 1) * (n - n₁ - 1).factorial)) =
            2 ^ n * n.factorial := by
          have h1 : n₁ * (n₁ - 1).factorial = n₁.factorial := by
            conv_rhs => rw [← Nat.sub_add_cancel hn1_pos, Nat.factorial_succ]
            rw [Nat.sub_add_cancel hn1_pos]
          have h2 : (n - n₁) * (n - n₁ - 1).factorial = (n - n₁).factorial := by
            conv_rhs => rw [← Nat.sub_add_cancel hn2_pos, Nat.factorial_succ]
            rw [Nat.sub_add_cancel hn2_pos]
          have hp : 2 * 2 * (2 ^ (n₁ - 1) * 2 ^ (n - n₁ - 1)) = 2 ^ n := by
            have hsum : (n₁ - 1) + (n - n₁ - 1) + 2 = n := by omega
            calc
              2 * 2 * (2 ^ (n₁ - 1) * 2 ^ (n - n₁ - 1)) =
                  2 ^ ((n₁ - 1) + (n - n₁ - 1) + 2) := by
                rw [pow_add, pow_add, pow_two]; ring
              _ = 2 ^ n := by rw [hsum]
          have hch : n.choose n₁ * n₁.factorial * (n - n₁).factorial = n.factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (le_of_lt hn1_lt)
            simpa [mul_assoc] using this
          calc
            n.choose n₁ * (2 * n₁) * (2 * (n - n₁)) *
                (2 ^ (n₁ - 1) * (n₁ - 1).factorial *
                  (2 ^ (n - n₁ - 1) * (n - n₁ - 1).factorial))
              = (2 * 2 * (2 ^ (n₁ - 1) * 2 ^ (n - n₁ - 1))) *
                (n.choose n₁ * (n₁ * (n₁ - 1).factorial) *
                  ((n - n₁) * (n - n₁ - 1).factorial)) := by ring
            _ = 2 ^ n * n.factorial := by rw [hp, h1, h2, hch]
        have hfacQ : ((n.choose n₁ * (2 * n₁) * (2 * (n - n₁)) : ℕ) : ℚ) /
            ((2 ^ n * n.factorial : ℕ) : ℚ) =
            1 / (((2 ^ (n₁ - 1) * (n₁ - 1).factorial : ℕ) : ℚ) *
                 ((2 ^ (n - n₁ - 1) * (n - n₁ - 1).factorial : ℕ) : ℚ)) := by
          have hd1 : ((2 ^ (n₁ - 1) * (n₁ - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
          have hd2 : ((2 ^ (n - n₁ - 1) * (n - n₁ - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
          rw [div_eq_div_iff hden_pos (mul_ne_zero hd1 hd2)]
          have hQ := congrArg (Nat.cast (R := ℚ)) hfac
          push_cast at hQ ⊢
          rw [one_mul]
          exact hQ
        rw [mul_div_right_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [markedMapCount_of_pos g₁ hn1_pos, markedMapCount_of_pos (g - g₁) hn2_pos,
          rawCount_of_pos g₁ hn1_pos, rawCount_of_pos (g - g₁) hn2_pos]
        have hfacQ' : ((n.choose n₁ : ℚ) * (2 * (n₁ : ℚ)) * (2 * ((n - n₁ : ℕ) : ℚ))) /
            (2 ^ n * (n.factorial : ℚ)) =
            1 / ((2 ^ (n₁ - 1) * ((n₁ - 1).factorial : ℚ)) *
                 (2 ^ (n - n₁ - 1) * ((n - n₁ - 1).factorial : ℚ))) := by
          simpa using hfacQ
        rw [hfacQ']
        push_cast
        ring
      have h0_eq : ((2 * n * rawCount g n S (d₀ - 2) ds : ℕ) : ℚ) /
          ((2 ^ n * n.factorial : ℕ) : ℚ) = markedMapCount g n S (d₀ - 2) ds := by
        simpa using hraw_div g S (d₀ - 2) ds
      rw [hterm0, htermN, ← htermMid, h0_eq]
      ring
    · simp
  have hden_cast : ((2 ^ n * n.factorial : ℕ) : ℚ) = 2 ^ n * (n.factorial : ℚ) := by push_cast; rfl
  rw [hden_cast] at hT1 hT2 hT3 hT4
  rw [hT3, hT4, hT2, ← hT1]

end PaperLib.RootedMap
