module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonTopology
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusCover
public import TauCeti.Topology.Homotopy.Isotopy.Basic

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonReduction
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.StripReduction
import Mathlib.Data.Set.Card

/-!
# Vertical Strip Bigon Elimination Fixing Horizontal Lines

This module implements Stage B (`exists_z2Equiv_strip_arc_disjoint_vert_of_transverse`) of the
bigon-reduction pipeline for a `ℤ²`-equivariant self-homeomorphism `H : ℂ ≃ₜ ℂ` fixing `ℝ × ℤ`
pointwise:

- Given `H((0, 1) * I) ⊆ ℝ × (0, 1)` crossing `(x₀ + ℤ) × ℝ` (`0 < x₀ < 1`) only transversely,
  inductively eliminates all vertical bigons by `ℤ²`-equivariant ambient isotopies fixing `ℝ × ℤ`
  pointwise until `H((0, 1) * I) ⊆ (x₀ - 1, x₀) × (0, 1)`.

## Main declarations

- `LowComplexityTorus.exists_z2Equiv_strip_arc_disjoint_vert_of_transverse`
-/

public section

noncomputable section

open Set Metric Topology Filter Function Complex
open scoped unitInterval

namespace LowComplexityTorus

open PaperLib.LowComplexityTorus

/-! ### 4. Stage B: Strip Vertical Bigon Elimination Fixing `ℝ × ℤ` -/

private lemma exists_stripCap_of_crossing {H : ℂ ≃ₜ ℂ}
    (hfix0 : H 0 = 0) (hfix1 : H Complex.I = Complex.I)
    {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    (htrans : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ,
      (H ((s : ℂ) * Complex.I)).re = x₀ + (k : ℝ) →
        HasLocalStrictCrossing (fun u : ℝ => (H ((u : ℂ) * Complex.I)).re) s (x₀ + (k : ℝ)))
    {s₀ : ℝ} {k₀ : ℤ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hgs₀ : (H ((s₀ : ℂ) * Complex.I)).re = x₀ + (k₀ : ℝ)) :
    ∃ (a b : ℝ) (k : ℤ) (dir : Bool), 0 < a ∧ a < b ∧ b < 1 ∧
      (H ((a : ℂ) * Complex.I)).re = x₀ + (k : ℝ) ∧
      (H ((b : ℂ) * Complex.I)).re = x₀ + (k : ℝ) ∧
      if dir then ∀ s ∈ Ioo a b,
          x₀ + (k : ℝ) < (H ((s : ℂ) * Complex.I)).re ∧
          (H ((s : ℂ) * Complex.I)).re < x₀ + (k : ℝ) + 1
      else ∀ s ∈ Ioo a b,
          x₀ + (k : ℝ) - 1 < (H ((s : ℂ) * Complex.I)).re ∧
          (H ((s : ℂ) * Complex.I)).re < x₀ + (k : ℝ) := by
  let g : ℝ → ℝ := fun s => (H ((s : ℂ) * Complex.I)).re
  have hg_cont : Continuous g := Complex.continuous_re.comp
    (H.continuous.comp (Complex.continuous_ofReal.mul continuous_const))
  have hg0 : g 0 = 0 := by simp [g, hfix0]
  have hg1 : g 1 = 0 := by simp [g, hfix1]
  by_cases hk0 : 0 ≤ k₀
  · obtain ⟨sM, hsM_mem, hsM_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg_cont.continuousOn
    have hk0r : (0 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk0
    have hsM_ge : x₀ + (k₀ : ℝ) ≤ g sM := hgs₀ ▸ hsM_max ⟨hs₀.1.le, hs₀.2.le⟩
    have hsM_pos : 0 < g sM := by linarith [hx₀.1]
    have hsM_oo : sM ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hsM_mem.1 fun h => by subst h; linarith,
       lt_of_le_of_ne hsM_mem.2 fun h => by subst h; linarith⟩
    let k : ℤ := ⌊g sM - x₀⌋
    have hk_le : x₀ + (k : ℝ) ≤ g sM := by linarith [Int.floor_le (g sM - x₀)]
    have hk_lt1 : g sM < x₀ + (k : ℝ) + 1 := by linarith [Int.lt_floor_add_one (g sM - x₀)]
    have hk_lt : x₀ + (k : ℝ) < g sM := lt_of_le_of_ne hk_le fun heq =>
      not_hasLocalStrictCrossing_of_isMax hsM_oo (fun s hs => by rw [heq]; exact hsM_max hs)
        (htrans sM hsM_oo k heq.symm)
    have hk_ge0 : 0 ≤ k := le_trans hk0 (Int.le_floor.mpr (by linarith))
    have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge0
    have h0_lt : g 0 < x₀ + (k : ℝ) := by rw [hg0]; linarith [hx₀.1]
    have h1_lt : g 1 < x₀ + (k : ℝ) := by rw [hg1]; linarith [hx₀.1]
    let AL : Set ℝ := {s ∈ Icc (0 : ℝ) sM | g s ≤ x₀ + (k : ℝ)}
    let AR : Set ℝ := {s ∈ Icc sM (1 : ℝ) | g s ≤ x₀ + (k : ℝ)}
    have hAL_cl : IsClosed AL := isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
    have hAR_cl : IsClosed AR := isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
    have hAL_ne : AL.Nonempty := ⟨0, left_mem_Icc.mpr hsM_oo.1.le, h0_lt.le⟩
    have hAR_ne : AR.Nonempty := ⟨1, right_mem_Icc.mpr hsM_oo.2.le, h1_lt.le⟩
    have hAL_bdd : BddAbove AL := ⟨sM, fun s hs => hs.1.2⟩
    have hAR_bdd : BddBelow AR := ⟨sM, fun s hs => hs.1.1⟩
    let a : ℝ := sSup AL
    let b : ℝ := sInf AR
    have ha_mem : a ∈ AL := hAL_cl.csSup_mem hAL_ne hAL_bdd
    have hb_mem : b ∈ AR := hAR_cl.csInf_mem hAR_ne hAR_bdd
    have ha_lt : a < sM := lt_of_le_of_ne ha_mem.1.2 fun h => by linarith [h ▸ ha_mem.2]
    have hb_gt : sM < b := lt_of_le_of_ne hb_mem.1.1 fun h => by linarith [h.symm ▸ hb_mem.2]
    have ha_gt : 0 < a := lt_of_le_of_ne ha_mem.1.1 fun h => by
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc hsM_oo.1.le hg_cont.continuousOn
        ⟨h0_lt.le, hk_lt.le⟩
      have hle : s ≤ a := le_csSup hAL_bdd ⟨hs, hseq.le⟩
      have hne : s ≠ 0 := fun h0 => by rw [h0] at hseq; linarith
      exact hne (le_antisymm (by linarith) hs.1)
    have hb_lt : b < 1 := lt_of_le_of_ne hb_mem.1.2 fun h => by
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' hsM_oo.2.le hg_cont.continuousOn
        ⟨h1_lt.le, hk_lt.le⟩
      have hle : b ≤ s := csInf_le hAR_bdd ⟨hs, hseq.le⟩
      have hne : s ≠ 1 := fun h1 => by rw [h1] at hseq; linarith
      exact hne (le_antisymm hs.2 (by linarith))
    have hgt_ab : ∀ s ∈ Ioo a b, x₀ + (k : ℝ) < g s := by
      intro s hs; by_contra hle; push Not at hle
      by_cases hleM : s ≤ sM
      · exact hs.1.not_ge (le_csSup hAL_bdd ⟨⟨le_trans ha_mem.1.1 hs.1.le, hleM⟩, hle⟩)
      · exact hs.2.not_ge (csInf_le hAR_bdd ⟨⟨le_of_not_ge hleM, le_trans hs.2.le hb_mem.1.2⟩, hle⟩)
    have hga : g a = x₀ + (k : ℝ) := le_antisymm ha_mem.2 (by
      have hcl : a ∈ closure (Ioo a b) := by
        rw [closure_Ioo (by linarith : a ≠ b)]; exact left_mem_Icc.mpr (by linarith)
      exact isClosed_Ici.closure_subset_iff.mpr
        (by rintro _ ⟨s, hs, rfl⟩; exact (hgt_ab s hs).le)
        (mem_closure_image hg_cont.continuousAt hcl))
    have hgb : g b = x₀ + (k : ℝ) := le_antisymm hb_mem.2 (by
      have hcl : b ∈ closure (Ioo a b) := by
        rw [closure_Ioo (by linarith : a ≠ b)]; exact right_mem_Icc.mpr (by linarith)
      exact isClosed_Ici.closure_subset_iff.mpr
        (by rintro _ ⟨s, hs, rfl⟩; exact (hgt_ab s hs).le)
        (mem_closure_image hg_cont.continuousAt hcl))
    refine ⟨a, b, k, true, ha_gt, by linarith, hb_lt, hga, hgb, fun s hs => ⟨hgt_ab s hs, ?_⟩⟩
    exact lt_of_le_of_lt (hsM_max ⟨by linarith [hs.1], by linarith [hs.2]⟩) hk_lt1
  · push Not at hk0
    have hk0_le : k₀ ≤ -1 := by omega
    have hk0r : (k₀ : ℝ) ≤ -1 := by exact_mod_cast hk0_le
    obtain ⟨sm, hsm_mem, hsm_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hg_cont.continuousOn
    have hsm_le : g sm ≤ x₀ + (k₀ : ℝ) := hgs₀ ▸ hsm_min ⟨hs₀.1.le, hs₀.2.le⟩
    have hsm_neg : g sm < 0 := by linarith [hx₀.2]
    have hsm_oo : sm ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hsm_mem.1 fun h => by subst h; linarith,
       lt_of_le_of_ne hsm_mem.2 fun h => by subst h; linarith⟩
    let k : ℤ := ⌈g sm - x₀⌉
    have hk_ge : g sm ≤ x₀ + (k : ℝ) := by linarith [Int.le_ceil (g sm - x₀)]
    have hk_gt1 : x₀ + (k : ℝ) - 1 < g sm := by linarith [Int.ceil_lt_add_one (g sm - x₀)]
    have hk_gt : g sm < x₀ + (k : ℝ) := lt_of_le_of_ne hk_ge fun heq =>
      not_hasLocalStrictCrossing_of_isMin hsm_oo (fun s hs => by rw [← heq]; exact hsm_min hs)
        (htrans sm hsm_oo k heq)
    have hk_le_neg : k ≤ -1 := le_trans (Int.ceil_le.mpr (by linarith)) hk0_le
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le_neg
    have h0_gt : x₀ + (k : ℝ) < g 0 := by rw [hg0]; linarith [hx₀.2]
    have h1_gt : x₀ + (k : ℝ) < g 1 := by rw [hg1]; linarith [hx₀.2]
    let AL : Set ℝ := {s ∈ Icc (0 : ℝ) sm | x₀ + (k : ℝ) ≤ g s}
    let AR : Set ℝ := {s ∈ Icc sm (1 : ℝ) | x₀ + (k : ℝ) ≤ g s}
    have hAL_cl : IsClosed AL := isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
    have hAR_cl : IsClosed AR := isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
    have hAL_ne : AL.Nonempty := ⟨0, left_mem_Icc.mpr hsm_oo.1.le, h0_gt.le⟩
    have hAR_ne : AR.Nonempty := ⟨1, right_mem_Icc.mpr hsm_oo.2.le, h1_gt.le⟩
    have hAL_bdd : BddAbove AL := ⟨sm, fun s hs => hs.1.2⟩
    have hAR_bdd : BddBelow AR := ⟨sm, fun s hs => hs.1.1⟩
    let a : ℝ := sSup AL
    let b : ℝ := sInf AR
    have ha_mem : a ∈ AL := hAL_cl.csSup_mem hAL_ne hAL_bdd
    have hb_mem : b ∈ AR := hAR_cl.csInf_mem hAR_ne hAR_bdd
    have ha_lt : a < sm := lt_of_le_of_ne ha_mem.1.2 fun h => by linarith [h ▸ ha_mem.2]
    have hb_gt : sm < b := lt_of_le_of_ne hb_mem.1.1 fun h => by linarith [h.symm ▸ hb_mem.2]
    have ha_gt : 0 < a := lt_of_le_of_ne ha_mem.1.1 fun h => by
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' hsm_oo.1.le hg_cont.continuousOn
        ⟨hk_gt.le, h0_gt.le⟩
      have hle : s ≤ a := le_csSup hAL_bdd ⟨hs, hseq.ge⟩
      have hne : s ≠ 0 := fun h0 => by rw [h0] at hseq; linarith
      exact hne (le_antisymm (by linarith) hs.1)
    have hb_lt : b < 1 := lt_of_le_of_ne hb_mem.1.2 fun h => by
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc hsm_oo.2.le hg_cont.continuousOn
        ⟨hk_gt.le, h1_gt.le⟩
      have hle : b ≤ s := csInf_le hAR_bdd ⟨hs, hseq.ge⟩
      have hne : s ≠ 1 := fun h1 => by rw [h1] at hseq; linarith
      exact hne (le_antisymm hs.2 (by linarith))
    have hlt_ab : ∀ s ∈ Ioo a b, g s < x₀ + (k : ℝ) := by
      intro s hs; by_contra hge; push Not at hge
      by_cases hlem : s ≤ sm
      · exact hs.1.not_ge (le_csSup hAL_bdd ⟨⟨le_trans ha_mem.1.1 hs.1.le, hlem⟩, hge⟩)
      · exact hs.2.not_ge (csInf_le hAR_bdd ⟨⟨le_of_not_ge hlem, le_trans hs.2.le hb_mem.1.2⟩, hge⟩)
    have hga : g a = x₀ + (k : ℝ) := le_antisymm (by
      have hcl : a ∈ closure (Ioo a b) := by
        rw [closure_Ioo (by linarith : a ≠ b)]; exact left_mem_Icc.mpr (by linarith)
      exact isClosed_Iic.closure_subset_iff.mpr
        (by rintro _ ⟨s, hs, rfl⟩; exact (hlt_ab s hs).le)
        (mem_closure_image hg_cont.continuousAt hcl))
      ha_mem.2
    have hgb : g b = x₀ + (k : ℝ) := le_antisymm (by
      have hcl : b ∈ closure (Ioo a b) := by
        rw [closure_Ioo (by linarith : a ≠ b)]; exact right_mem_Icc.mpr (by linarith)
      exact isClosed_Iic.closure_subset_iff.mpr
        (by rintro _ ⟨s, hs, rfl⟩; exact (hlt_ab s hs).le)
        (mem_closure_image hg_cont.continuousAt hcl))
      hb_mem.2
    refine ⟨a, b, k, false, ha_gt, by linarith, hb_lt, hga, hgb, fun s hs => ⟨?_, hlt_ab s hs⟩⟩
    exact lt_of_lt_of_le hk_gt1 (hsm_min ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- **Stage B (strip vertical bigon elimination fixing `ℝ × ℤ`)**: if a `ℤ²`-equivariant
homeomorphism `H : ℂ ≃ₜ ℂ` fixes `ℝ × ℤ` pointwise and maps `(0, 1) * I` into `ℝ × (0, 1)` crossing
`(x₀ + ℤ) × ℝ` (`0 < x₀ < 1`) transversely, then a `ℤ²`-equivariant ambient isotopy fixing `ℝ × ℤ`
pointwise pushes `H((0, 1) * I)` completely into `(x₀ - 1, x₀) × (0, 1)`. -/
theorem exists_z2Equiv_strip_arc_disjoint_vert_of_transverse
    {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H)
    (hfix : ∀ (x : ℝ) (n : ℤ),
      H ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I)
    (hstrip : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 < (H ((s : ℂ) * Complex.I)).im ∧ (H ((s : ℂ) * Complex.I)).im < 1)
    {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    (htrans : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ,
      (H ((s : ℂ) * Complex.I)).re = x₀ + (k : ℝ) →
        HasLocalStrictCrossing (fun u : ℝ => (H ((u : ℂ) * Complex.I)).re) s (x₀ + (k : ℝ))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Φ ∧
      (∀ (t : I) (x : ℝ) (n : ℤ),
        Φ.toContinuousMap (t, (x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        x₀ - 1 < (Φ.final (H ((s : ℂ) * Complex.I))).re ∧
        (Φ.final (H ((s : ℂ) * Complex.I))).re < x₀ ∧
        0 < (Φ.final (H ((s : ℂ) * Complex.I))).im ∧
        (Φ.final (H ((s : ℂ) * Complex.I))).im < 1) := by
  let Z (G : ℂ ≃ₜ ℂ) : Set ℝ :=
    {s ∈ Ioo (0 : ℝ) 1 | ∃ k : ℤ, (G ((s : ℂ) * Complex.I)).re = x₀ + (k : ℝ)}
  suffices hmain : ∀ N : ℕ, ∀ (G : ℂ ≃ₜ ℂ), IsZ2Equiv G →
      (∀ (x : ℝ) (n : ℤ), G ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I) →
      (∀ s ∈ Ioo (0 : ℝ) 1, 0 < (G ((s : ℂ) * Complex.I)).im ∧ (G ((s : ℂ) * Complex.I)).im < 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, (G ((s : ℂ) * Complex.I)).re = x₀ + (k : ℝ) →
        HasLocalStrictCrossing (fun u : ℝ => (G ((u : ℂ) * Complex.I)).re) s (x₀ + (k : ℝ))) →
      (Z G).ncard = N →
      ∃ Φ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Φ ∧
        (∀ (t : I) (x : ℝ) (n : ℤ),
          Φ.toContinuousMap (t, (x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          x₀ - 1 < (Φ.final (G ((s : ℂ) * Complex.I))).re ∧
          (Φ.final (G ((s : ℂ) * Complex.I))).re < x₀ ∧
          0 < (Φ.final (G ((s : ℂ) * Complex.I))).im ∧
          (Φ.final (G ((s : ℂ) * Complex.I))).im < 1) from
    hmain (Z H).ncard H hH hfix hstrip htrans rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G hG hG_fix hG_strip hG_trans hcard
    let γ : ℝ → ℂ := fun s => G ((s : ℂ) * Complex.I)
    have hγ_emb : IsClosedEmbedding γ := isClosedEmbedding_vert_curve G
    have hγ_cont : Continuous γ := hγ_emb.continuous
    have hγ_inj : Injective γ := hγ_emb.injective
    have hg_cont : Continuous (fun s => (γ s).re) := Complex.continuous_re.comp hγ_cont
    have hγ0 : γ 0 = 0 := by simpa [γ] using hG_fix 0 0
    have hγ1 : γ 1 = Complex.I := by simpa [γ] using hG_fix 0 1
    have h0_not_int : ∀ k : ℤ, (0 : ℝ) ≠ x₀ + (k : ℝ) := fun k hk => by
      have h1 : -1 < (k : ℝ) := by linarith [hx₀.2]
      have h2 : (k : ℝ) < 0 := by linarith [hx₀.1]
      have hk1 : (-1 : ℤ) < k := Int.cast_lt.mp (by exact_mod_cast h1)
      have hk2 : k < 0 := Int.cast_lt.mp (by exact_mod_cast h2)
      omega
    have hZ_fin : (Z G).Finite := by
      have htrans_Icc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, (γ s).re = x₀ + (k : ℝ) →
          HasLocalStrictCrossing (fun u => (γ u).re) s (x₀ + (k : ℝ)) := by
        intro s hs k hk
        by_cases h0 : s = 0
        · exfalso; rw [h0, hγ0] at hk; exact h0_not_int k (by simpa using hk)
        · by_cases h1 : s = 1
          · exfalso; rw [h1, hγ1] at hk; exact h0_not_int k (by simpa using hk)
          · exact hG_trans s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩ k hk
      exact (finite_crossings_Icc hg_cont x₀ 0 1 htrans_Icc).subset
        (fun s hs => ⟨⟨hs.1.1.le, hs.1.2.le⟩, hs.2⟩)
    by_cases hZ_empty : Z G = ∅
    · refine ⟨TauCeti.AmbientIsotopy.refl ℂ, isZ2EquivIsotopy_refl, fun t x n => by
        simp [TauCeti.AmbientIsotopy.refl_apply], fun s hs => ?_⟩
      simp only [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.refl_apply]
      have hno : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, (γ u).re ≠ x₀ + (k : ℝ) := fun u hu k hk => by
        have : u ∈ Z G := ⟨hu, k, hk⟩; rw [hZ_empty] at this; exact this
      have hγ0_re : (γ 0).re = 0 := by rw [hγ0]; simp
      refine ⟨?_, ?_, (hG_strip s hs).1, (hG_strip s hs).2⟩
      · by_contra hle; push Not at hle
        have hlt : (γ s).re < x₀ - 1 :=
          lt_of_le_of_ne hle fun heq => hno s hs (-1) (by push_cast; linarith)
        obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc' hs.1.le hg_cont.continuousOn
          ⟨hlt.le, by rw [hγ0_re]; linarith [hx₀.2]⟩
        have hu_oo : u ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu.1 fun h => by
              dsimp only at hueq; rw [← h, hγ0_re] at hueq; linarith [hx₀.2],
           lt_of_le_of_lt hu.2 hs.2⟩
        exact hno u hu_oo (-1) (by push_cast; linarith)
      · by_contra hge; push Not at hge
        have hgt : x₀ < (γ s).re :=
          lt_of_le_of_ne hge (Ne.symm (by simpa using hno s hs 0))
        obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc hs.1.le hg_cont.continuousOn
          ⟨by rw [hγ0_re]; linarith [hx₀.1], hgt.le⟩
        have hu_oo : u ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu.1 fun h => by
              dsimp only at hueq; rw [← h, hγ0_re] at hueq; linarith [hx₀.1],
           lt_of_le_of_lt hu.2 hs.2⟩
        exact hno u hu_oo 0 (by push_cast; linarith)
    · obtain ⟨s₀, hs₀_oo, k₀, hk₀⟩ := nonempty_iff_ne_empty.mpr hZ_empty
      let isCap (a b : ℝ) (k : ℤ) (dir : Bool) : Prop :=
        0 < a ∧ a < b ∧ b < 1 ∧ (γ a).re = x₀ + (k : ℝ) ∧ (γ b).re = x₀ + (k : ℝ) ∧
        if dir then ∀ s ∈ Ioo a b, x₀ + (k : ℝ) < (γ s).re ∧ (γ s).re < x₀ + (k : ℝ) + 1
        else ∀ s ∈ Ioo a b, x₀ + (k : ℝ) - 1 < (γ s).re ∧ (γ s).re < x₀ + (k : ℝ)
      let P : Set (ℝ × ℝ) := {p | ∃ (k : ℤ) (dir : Bool), isCap p.1 p.2 k dir}
      have hP_ne : P.Nonempty := by
        obtain ⟨a₁, b₁, k₁, d₁, h1, h2, h3, h4, h5, h6⟩ :=
          exists_stripCap_of_crossing (by simpa using hG_fix 0 0) (by simpa using hG_fix 0 1)
            hx₀ hG_trans hs₀_oo hk₀
        exact ⟨(a₁, b₁), k₁, d₁, h1, h2, h3, h4, h5, h6⟩
      have hP_fin : P.Finite := by
        refine (hZ_fin.prod hZ_fin).subset ?_
        rintro ⟨a, b⟩ ⟨k, _, ha0, hab, hb1, hga, hgb, -⟩
        exact ⟨⟨⟨ha0, lt_trans hab hb1⟩, k, hga⟩, ⟨⟨lt_trans ha0 hab, hb1⟩, k, hgb⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
        Finset.exists_min_image hP_fin.toFinset (fun p : ℝ × ℝ => |(γ p.2).im - (γ p.1).im|)
          (by rwa [Set.Finite.toFinset_nonempty])
      obtain ⟨k, dir, ha0, hab, hb1, hga, hgb, harc_band⟩ := hP_fin.mem_toFinset.mp hab_mem
      have hmin_cap : ∀ (a' b' : ℝ) (k' : ℤ) (d' : Bool), isCap a' b' k' d' →
          |(γ b).im - (γ a).im| ≤ |(γ b').im - (γ a').im| := fun a' b' k' d' hc =>
        hab_min (a', b') (hP_fin.mem_toFinset.mpr ⟨k', d', hc⟩)
      set B : Set ℂ := γ '' Icc a b ∪ segment ℝ (γ a) (γ b)
      have harc_side : if dir then ∀ s ∈ Ioo a b, x₀ + (k : ℝ) < (γ s).re
          else ∀ s ∈ Ioo a b, (γ s).re < x₀ + (k : ℝ) := by
        cases dir
        · exact fun s hs => (harc_band s hs).2
        · exact fun s hs => (harc_band s hs).1
      have hB : TauCeti.IsJordanCurve B :=
        isJordanCurve_vertBigon_of_ne hγ_cont hγ_inj hab hga hgb (by
          cases dir
          · exact Or.inr harc_side
          · exact Or.inl harc_side)
      have hB_im : ∀ z ∈ B, (0 : ℝ) < z.im ∧ z.im < 1 := by
        rintro z (⟨s, hs, rfl⟩ | hseg)
        · exact hG_strip s ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
        · rw [segment_eq_image] at hseg
          obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hseg
          have ha_im : (0 : ℝ) < (γ a).im ∧ (γ a).im < 1 := hG_strip a ⟨ha0, lt_trans hab hb1⟩
          have hb_im : (0 : ℝ) < (γ b).im ∧ (γ b).im < 1 := hG_strip b ⟨lt_trans ha0 hab, hb1⟩
          have him_eq : ((1 - u) • γ a + u • γ b).im = (1 - u) * (γ a).im + u * (γ b).im := by
            simp [Complex.real_smul]
          rw [him_eq]
          by_cases hu : u = 0
          · subst hu; simpa using ha_im
          · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
            have h1 : 0 ≤ (1 - u) * (γ a).im := mul_nonneg (by linarith) ha_im.1.le
            have h2 : 0 < u * (γ b).im := mul_pos hu_pos hb_im.1
            have h3 : (1 - u) * (γ a).im ≤ (1 - u) * 1 :=
              mul_le_mul_of_nonneg_left ha_im.2.le (by linarith)
            have h4 : u * (γ b).im < u * 1 := mul_lt_mul_of_pos_left hb_im.2 hu_pos
            exact ⟨by linarith, by linarith⟩
      have hfh_im : ∀ z ∈ TauCeti.filledHull B, (0 : ℝ) < z.im ∧ z.im < 1 := fun z hz =>
        ⟨filledHull_subset_gt_im_of_isCompact hB.isCompact (fun w hw => (hB_im w hw).1) z hz,
         filledHull_subset_lt_im_of_isCompact hB.isCompact (fun w hw => (hB_im w hw).2) z hz⟩
      have hB_re : ∀ z ∈ B, if dir then x₀ + (k : ℝ) ≤ z.re ∧ z.re < x₀ + (k : ℝ) + 1
          else x₀ + (k : ℝ) - 1 < z.re ∧ z.re ≤ x₀ + (k : ℝ) := by
        rintro z (⟨s, hs, rfl⟩ | hseg)
        · by_cases h1 : s = a
          · subst h1; cases dir <;> simp only [↓reduceIte, hga] <;> exact ⟨by linarith, by linarith⟩
          · by_cases h2 : s = b
            · subst h2
              cases dir <;> simp only [↓reduceIte, hgb] <;> exact ⟨by linarith, by linarith⟩
            · have hoo : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 (Ne.symm h1), lt_of_le_of_ne hs.2 h2⟩
              cases dir
              · exact ⟨(harc_band s hoo).1, (harc_band s hoo).2.le⟩
              · exact ⟨(harc_band s hoo).1.le, (harc_band s hoo).2⟩
        · rw [segment_eq_image] at hseg
          obtain ⟨u, -, rfl⟩ := hseg
          have hre : ((1 - u) • γ a + u • γ b).re = x₀ + (k : ℝ) := by simp [hga, hgb]; ring
          cases dir <;> simp only [↓reduceIte, hre] <;> exact ⟨by linarith, by linarith⟩
      have hfh_re : ∀ z ∈ TauCeti.filledHull B,
          if dir then x₀ + (k : ℝ) ≤ z.re ∧ z.re < x₀ + (k : ℝ) + 1
          else x₀ + (k : ℝ) - 1 < z.re ∧ z.re ≤ x₀ + (k : ℝ) := by
        cases dir
        · intro z hz
          exact ⟨filledHull_subset_gt_re_of_isCompact hB.isCompact
              (fun w hw => (hB_re w hw).1) z hz,
            filledHull_subset_le_re (fun w hw => (hB_re w hw).2) z hz⟩
        · intro z hz
          exact ⟨filledHull_subset_ge_re (fun w hw => (hB_re w hw).1) z hz,
            filledHull_subset_lt_re_of_isCompact hB.isCompact (fun w hw => (hB_re w hw).2) z hz⟩
      have hin_re : ∀ z ∈ TauCeti.jordanInside B,
          if dir then x₀ + (k : ℝ) < z.re ∧ z.re < x₀ + (k : ℝ) + 1
          else x₀ + (k : ℝ) - 1 < z.re ∧ z.re < x₀ + (k : ℝ) := by
        cases dir
        · intro z hz
          exact ⟨(hfh_re z (TauCeti.jordanInside_subset_filledHull _ hz)).1,
            jordanInside_subset_lt_re hB (fun w hw => (hB_re w hw).2) z hz⟩
        · intro z hz
          exact ⟨jordanInside_subset_gt_re hB (fun w hw => (hB_re w hw).1) z hz,
            (hfh_re z (TauCeti.jordanInside_subset_filledHull _ hz)).2⟩
      have htails : ∃ δa > 0, ∃ δb > 0,
          (if dir then ∀ s ∈ Ico (a - δa) a, (γ s).re < x₀ + (k : ℝ)
            else ∀ s ∈ Ico (a - δa) a, x₀ + (k : ℝ) < (γ s).re) ∧
          (if dir then ∀ s ∈ Ioc b (b + δb), (γ s).re < x₀ + (k : ℝ)
            else ∀ s ∈ Ioc b (b + δb), x₀ + (k : ℝ) < (γ s).re) := by
        obtain ⟨-, δa, hδa, hca⟩ := hG_trans a ⟨ha0, lt_trans hab hb1⟩ k hga
        obtain ⟨-, δb, hδb, hcb⟩ := hG_trans b ⟨lt_trans ha0 hab, hb1⟩ k hgb
        refine ⟨δa, hδa, δb, hδb, ?_, ?_⟩
        · cases dir
          · rcases hca with ⟨-, hr⟩ | ⟨hl, -⟩
            · exfalso
              let ε := min (δa / 2) ((b - a) / 2)
              have hε : 0 < ε := lt_min (half_pos hδa) (half_pos (by linarith))
              have hε1 : ε ≤ δa / 2 := min_le_left _ _
              have hε2 : ε ≤ (b - a) / 2 := min_le_right _ _
              have h1 := hr (a + ε) ⟨by linarith, by linarith⟩
              have h2 := harc_side (a + ε) ⟨by linarith, by linarith⟩
              linarith
            · exact hl
          · rcases hca with ⟨hl, -⟩ | ⟨-, hr⟩
            · exact hl
            · exfalso
              let ε := min (δa / 2) ((b - a) / 2)
              have hε : 0 < ε := lt_min (half_pos hδa) (half_pos (by linarith))
              have hε1 : ε ≤ δa / 2 := min_le_left _ _
              have hε2 : ε ≤ (b - a) / 2 := min_le_right _ _
              have h1 := hr (a + ε) ⟨by linarith, by linarith⟩
              have h2 := harc_side (a + ε) ⟨by linarith, by linarith⟩
              linarith
        · cases dir
          · rcases hcb with ⟨-, hr⟩ | ⟨hl, -⟩
            · exact hr
            · exfalso
              let ε := min (δb / 2) ((b - a) / 2)
              have hε : 0 < ε := lt_min (half_pos hδb) (half_pos (by linarith))
              have hε1 : ε ≤ δb / 2 := min_le_left _ _
              have hε2 : ε ≤ (b - a) / 2 := min_le_right _ _
              have h1 := hl (b - ε) ⟨by linarith, by linarith⟩
              have h2 := harc_side (b - ε) ⟨by linarith, by linarith⟩
              linarith
          · rcases hcb with ⟨hl, -⟩ | ⟨-, hr⟩
            · exfalso
              let ε := min (δb / 2) ((b - a) / 2)
              have hε : 0 < ε := lt_min (half_pos hδb) (half_pos (by linarith))
              have hε1 : ε ≤ δb / 2 := min_le_left _ _
              have hε2 : ε ≤ (b - a) / 2 := min_le_right _ _
              have h1 := hl (b - ε) ⟨by linarith, by linarith⟩
              have h2 := harc_side (b - ε) ⟨by linarith, by linarith⟩
              linarith
            · exact hr
      obtain ⟨δa, hδa_pos, δb, hδb_pos, hδa_side, hδb_side⟩ := htails
      let δa' : ℝ := min (δa / 2) (a / 2)
      let δb' : ℝ := min (δb / 2) ((1 - b) / 2)
      have hδa'_pos : 0 < δa' := lt_min (half_pos hδa_pos) (half_pos ha0)
      have hδb'_pos : 0 < δb' := lt_min (half_pos hδb_pos) (half_pos (by linarith))
      have hB_disj : ∀ s : ℝ, s ∉ Icc a b → γ s ∉ TauCeti.filledHull B := by
        intro s hs_not hmem
        have hs_oo : s ∈ Ioo (0 : ℝ) 1 := by
          by_contra hout
          have hnot_im : ¬ (0 < (γ s).im ∧ (γ s).im < 1) := by
            let n : ℤ := ⌊s⌋
            let s' : ℝ := s - (n : ℝ)
            have hs'_Ico : s' ∈ Ico (0 : ℝ) 1 :=
              ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
            have hγ_eq : γ s = γ s' + latticeVec 0 n := by
              have h1 := vert_curve_add_int hG s' n; rw [sub_add_cancel] at h1; exact h1
            have him_eq : (γ s).im = (γ s').im + (n : ℝ) := by rw [hγ_eq]; simp [latticeVec_apply]
            by_cases hs'0 : s' = 0
            · rw [him_eq, hs'0, hγ0]; simp only [Complex.zero_im, zero_add]
              rintro ⟨h0, h1⟩
              have hn0 : (0 : ℤ) < n := Int.cast_lt (R := ℝ).mp (by exact_mod_cast h0)
              have hn1 : n < 1 := Int.cast_lt (R := ℝ).mp (by exact_mod_cast h1)
              omega
            · have hs'_oo : s' ∈ Ioo (0 : ℝ) 1 :=
                ⟨lt_of_le_of_ne hs'_Ico.1 (Ne.symm hs'0), hs'_Ico.2⟩
              have hn_ne : n ≠ 0 := fun h0 => by
                have hs'_eq : s' = s := by dsimp only [s']; rw [h0]; simp
                rw [hs'_eq] at hs'_oo
                exact hout hs'_oo
              have hi' := hG_strip s' hs'_oo
              rintro ⟨h0, h1⟩
              rw [him_eq] at h0 h1
              rcases lt_or_gt_of_ne hn_ne with hn_neg | hn_pos
              · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
                linarith
              · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
                linarith
          exact hnot_im (hfh_im (γ s) hmem)
        have hout0 : γ 0 ∉ TauCeti.filledHull B := fun hm => by
          have hi := (hfh_im _ hm).1; rw [hγ0] at hi; simp at hi
        have hout1 : γ 1 ∉ TauCeti.filledHull B := fun hm => by
          have hi := (hfh_im _ hm).2; rw [hγ1] at hi; simp at hi
        have hex_sub : ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < s₂ ∧ s₂ < 1 ∧
            (γ s₁).re = x₀ + (k : ℝ) ∧ (γ s₂).re = x₀ + (k : ℝ) ∧
            (∀ u ∈ Ioo s₁ s₂, γ u ∈ TauCeti.jordanInside B) ∧
            |(γ s₂).im - (γ s₁).im| < |(γ b).im - (γ a).im| := by
          by_cases hlt_a : s < a
          · have hs_lt : s < a - δa' := by
              by_contra hge; push Not at hge
              have h1 := hfh_re (γ s) hmem
              have hδ1 : δa' ≤ δa / 2 := min_le_left _ _
              cases dir
              · linarith [hδa_side s ⟨by linarith, hlt_a⟩, h1.2]
              · linarith [hδa_side s ⟨by linarith, hlt_a⟩, h1.1]
            have houtR : γ (a - δa') ∉ TauCeti.filledHull B := fun hm => by
              have h1 := hfh_re _ hm
              have hδ1 : δa' ≤ δa / 2 := min_le_left _ _
              cases dir
              · linarith [hδa_side (a - δa') ⟨by linarith, by linarith⟩, h1.2]
              · linarith [hδa_side (a - δa') ⟨by linarith, by linarith⟩, h1.1]
            obtain ⟨s₁, s₂, hs1_gt, hs12, hs2_lt, h1, h2, h3, h4⟩ :=
              exists_subcap_vert_dir dir hγ_cont hγ_inj hγ_cont hab hga hgb harc_side
                hs_oo.1 hs_lt hmem
                (fun u hu ⟨t, ht, hteq⟩ => by have := hγ_inj hteq; linarith [hu.2, ht.1])
                hout0 houtR
                (fun u hu hxu => hG_trans u ⟨hu.1, lt_trans hu.2 (by linarith)⟩ k hxu)
            exact ⟨s₁, s₂, hs1_gt, hs12, lt_trans hs2_lt (by linarith), h1, h2, h3, h4⟩
          · have hgt_b : b < s := by
              by_contra hle; push Not at hle
              exact hs_not ⟨le_of_not_gt hlt_a, hle⟩
            have hs_gt : b + δb' < s := by
              by_contra hle; push Not at hle
              have h1 := hfh_re (γ s) hmem
              have hδ1 : δb' ≤ δb / 2 := min_le_left _ _
              cases dir
              · linarith [hδb_side s ⟨hgt_b, by linarith⟩, h1.2]
              · linarith [hδb_side s ⟨hgt_b, by linarith⟩, h1.1]
            have houtL : γ (b + δb') ∉ TauCeti.filledHull B := fun hm => by
              have h1 := hfh_re _ hm
              have hδ1 : δb' ≤ δb / 2 := min_le_left _ _
              cases dir
              · linarith [hδb_side (b + δb') ⟨by linarith, by linarith⟩, h1.2]
              · linarith [hδb_side (b + δb') ⟨by linarith, by linarith⟩, h1.1]
            obtain ⟨s₁, s₂, hs1_gt, hs12, hs2_lt, h1, h2, h3, h4⟩ :=
              exists_subcap_vert_dir dir hγ_cont hγ_inj hγ_cont hab hga hgb harc_side
                hs_gt hs_oo.2 hmem
                (fun u hu ⟨t, ht, hteq⟩ => by have := hγ_inj hteq; linarith [hu.1, ht.2])
                houtL hout1
                (fun u hu hxu => hG_trans u ⟨by linarith [hu.1], hu.2⟩ k hxu)
            exact ⟨s₁, s₂, by linarith, hs12, hs2_lt, h1, h2, h3, h4⟩
        obtain ⟨s₁, s₂, hs1_gt, hs12, hs2_lt, hgs₁, hgs₂, hin_s, hht⟩ := hex_sub
        have hcap' : isCap s₁ s₂ k dir :=
          ⟨hs1_gt, hs12, hs2_lt, hgs₁, hgs₂, by
            cases dir
            · exact fun u hu => hin_re _ (hin_s u hu)
            · exact fun u hu => hin_re _ (hin_s u hu)⟩
        linarith [hmin_cap s₁ s₂ k dir hcap']
      let SotherB : Set ℂ :=
        G '' {w : ℂ | (∃ m : ℤ, m ≠ 0 ∧ w.re = (m : ℝ)) ∧ w.im ∈ Icc (0 : ℝ) 1}
      have hSotherB_cl : IsClosed SotherB :=
        G.isClosedMap _
          ((isClosed_int_ne_zero.preimage Complex.continuous_re).inter
            (isClosed_Icc.preimage Complex.continuous_im))
      have hB_disj_other : Disjoint (TauCeti.filledHull B) SotherB := by
        rw [disjoint_left]
        rintro z hz ⟨w, ⟨⟨m, hm_ne, hw_re⟩, hw_im⟩, rfl⟩
        have hw_eq : G w = γ w.im + latticeVec m 0 := by
          have hw' : w = (w.im : ℂ) * Complex.I + latticeVec m 0 := by
            apply Complex.ext <;> simp [latticeVec_apply, hw_re]
          conv_lhs => rw [hw']
          rw [hG m 0 ((w.im : ℂ) * Complex.I)]
        have hw_oo : w.im ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne hw_im.1 fun h0 => ?_, lt_of_le_of_ne hw_im.2 fun h1 => ?_⟩
          · have hi := (hfh_im (G w) hz).1
            rw [hw_eq, ← h0, hγ0] at hi; simp [latticeVec_apply] at hi
          · have hi := (hfh_im (G w) hz).2
            rw [hw_eq, h1, hγ1] at hi; simp [latticeVec_apply] at hi
        let η : ℝ → ℂ := fun s => γ s + latticeVec m 0
        have hη_cont : Continuous η := hγ_cont.add continuous_const
        have hη_disj : ∀ s ∈ Icc (0 : ℝ) 1, η s ∉ γ '' Icc a b := by
          rintro s - ⟨t, -, hteq⟩
          have h1 : G ((s : ℂ) * Complex.I + latticeVec m 0) = G ((t : ℂ) * Complex.I) := by
            rw [hG m 0 ((s : ℂ) * Complex.I)]; exact hteq.symm
          have h2 := congrArg Complex.re (G.injective h1)
          have h2' : (m : ℝ) = 0 := by simpa [latticeVec_apply] using h2
          exact hm_ne (Int.cast_eq_zero.mp h2')
        have hη_out0 : η 0 ∉ TauCeti.filledHull B := fun hm => by
          have hi := (hfh_im _ hm).1; dsimp only [η] at hi; rw [hγ0] at hi
          simp [latticeVec_apply] at hi
        have hη_out1 : η 1 ∉ TauCeti.filledHull B := fun hm => by
          have hi := (hfh_im _ hm).2; dsimp only [η] at hi; rw [hγ1] at hi
          simp [latticeVec_apply] at hi
        have hη_cross : ∀ s ∈ Ioo (0 : ℝ) 1, (η s).re = x₀ + (k : ℝ) →
            HasLocalStrictCrossing (fun u => (η u).re) s (x₀ + (k : ℝ)) := by
          intro s hs hxs
          have hxs' : (γ s).re = x₀ + ((k - m : ℤ) : ℝ) := by
            dsimp only [η] at hxs; simp [latticeVec_apply] at hxs; push_cast; linarith
          have hc := hasLocalStrictCrossing_add_const (d := (m : ℝ)) (hG_trans s hs (k - m) hxs')
          have hfn : (fun u => (γ u).re + (m : ℝ)) = (fun u => (η u).re) := by
            ext u; dsimp only [η]; simp [latticeVec_apply]
          have hval : x₀ + ((k - m : ℤ) : ℝ) + (m : ℝ) = x₀ + (k : ℝ) := by push_cast; ring
          rwa [hfn, hval] at hc
        obtain ⟨s₁, s₂, hs1_gt, hs12, hs2_lt, hη1, hη2, hin_s, hht⟩ :=
          exists_subcap_vert_dir dir hγ_cont hγ_inj hη_cont hab hga hgb harc_side
            hw_oo.1 hw_oo.2 (by change γ w.im + latticeVec m 0 ∈ _; rwa [← hw_eq])
            hη_disj hη_out0 hη_out1 hη_cross
        have hgs₁ : (γ s₁).re = x₀ + ((k - m : ℤ) : ℝ) := by
          dsimp only [η] at hη1; simp [latticeVec_apply] at hη1; push_cast; linarith
        have hgs₂ : (γ s₂).re = x₀ + ((k - m : ℤ) : ℝ) := by
          dsimp only [η] at hη2; simp [latticeVec_apply] at hη2; push_cast; linarith
        have hcap' : isCap s₁ s₂ (k - m) dir := by
          refine ⟨hs1_gt, hs12, hs2_lt, hgs₁, hgs₂, ?_⟩
          cases dir
          · intro u hu
            have h1 := hin_re _ (hin_s u hu)
            have hre : (η u).re = (γ u).re + (m : ℝ) := by dsimp only [η]; simp [latticeVec_apply]
            rw [hre] at h1
            push_cast; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
          · intro u hu
            have h1 := hin_re _ (hin_s u hu)
            have hre : (η u).re = (γ u).re + (m : ℝ) := by dsimp only [η]; simp [latticeVec_apply]
            rw [hre] at h1
            push_cast; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        have him_eq : (η s₂).im - (η s₁).im = (γ s₂).im - (γ s₁).im := by
          dsimp only [η]; simp [latticeVec_apply]
        rw [him_eq] at hht
        linarith [hmin_cap s₁ s₂ (k - m) dir hcap']
      have hfh_disj_trans : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
          Disjoint (TauCeti.filledHull B)
            ((fun z : ℂ => z + latticeVec m n) '' TauCeti.filledHull B) := by
        intro m n hmn
        rw [disjoint_left]
        rintro z hz ⟨w, hw, hzw⟩
        by_cases hn : n ≠ 0
        · have hz_im := hfh_im z hz
          have hw_im := hfh_im w hw
          have him : z.im = w.im + (n : ℝ) := by rw [← hzw]; simp [latticeVec_apply]
          rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
          · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            linarith
          · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith
        · push Not at hn
          have hm : m ≠ 0 := hmn.resolve_right (not_not.mpr hn)
          have hz_re := hfh_re z hz
          have hw_re := hfh_re w hw
          have hre : z.re = w.re + (m : ℝ) := by rw [← hzw]; simp [latticeVec_apply]
          rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
          · have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte] at hz_re hw_re; linarith
            · simp only [↓reduceIte] at hz_re hw_re; linarith
          · have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte] at hz_re hw_re; linarith
            · simp only [↓reduceIte] at hz_re hw_re; linarith
      let W : Set ℂ :=
        {z : ℂ | (0 : ℝ) < z.im ∧ z.im < 1 ∧
          x₀ + (k : ℝ) - 1 < z.re ∧ z.re < x₀ + (k : ℝ) + 1} ∩ SotherBᶜ
      have hW_open : IsOpen W :=
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          ((isOpen_lt Complex.continuous_im continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt Complex.continuous_re continuous_const)))).inter
          hSotherB_cl.isOpen_compl
      have hB_W : TauCeti.filledHull B ⊆ W := fun z hz => by
        have hi := hfh_im z hz
        have hr := hfh_re z hz
        refine ⟨?_, fun hS => disjoint_left.mp hB_disj_other hz hS⟩
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte] at hr
          exact ⟨hi.1, hi.2, by linarith, by linarith⟩
        · simp only [↓reduceIte] at hr
          exact ⟨hi.1, hi.2, by linarith, by linarith⟩
      obtain ⟨U, hU_open, hB_U, hU_W, hU_disj⟩ :=
        exists_open_disjoint_translates hB.isCompact_filledHull hW_open hB_W hfh_disj_trans
      have hU_bdd : Bornology.IsBounded U := by
        refine (isBounded_ball (x := (0 : ℂ)) (r := |x₀ + (k : ℝ)| + 3)).subset fun z hz => ?_
        rcases (hU_W hz).1 with ⟨hW1, hW2, hW3, hW4⟩
        rw [mem_ball_zero_iff]
        have hre : |z.re| ≤ |x₀ + (k : ℝ)| + 1 := abs_le.mpr
          ⟨by linarith [neg_abs_le (x₀ + (k : ℝ))], by linarith [le_abs_self (x₀ + (k : ℝ))]⟩
        have him : |z.im| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          _ < |x₀ + (k : ℝ)| + 3 := by linarith
      obtain ⟨da, hda_pos, hda_bd⟩ :=
        Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := a)) (1 / 2) (by norm_num)
      obtain ⟨db, hdb_pos, hdb_bd⟩ :=
        Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := b)) (1 / 2) (by norm_num)
      let δ : ℝ := min (min δa' δb') (min (da / 2) (db / 2))
      have hδ_pos : 0 < δ :=
        lt_min (lt_min hδa'_pos hδb'_pos) (lt_min (half_pos hda_pos) (half_pos hdb_pos))
      have hδ_a' : δ ≤ δa' := le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ_b' : δ ≤ δb' := le_trans (min_le_left _ _) (min_le_right _ _)
      have hδ_da : δ ≤ da / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_db : δ ≤ db / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hδ_a : δ ≤ δa := le_trans hδ_a' (le_trans (min_le_left _ _) (by linarith))
      have hδ_b : δ ≤ δb := le_trans hδ_b' (le_trans (min_le_left _ _) (by linarith))
      have ha_sub_pos : 0 < a - δ := by
        have h1 : δa' ≤ a / 2 := min_le_right _ _; linarith
      have hb_add_lt1 : b + δ < 1 := by
        have h1 : δb' ≤ (1 - b) / 2 := min_le_right _ _; linarith
      have htail_a_bd : ∀ s ∈ Icc (a - δ) a,
          x₀ + (k : ℝ) - 1 < (γ s).re ∧ (γ s).re < x₀ + (k : ℝ) + 1 := fun s hs => by
        have hd : dist s a < da := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1]
        have h1 := abs_lt.mp (by simpa [Real.dist_eq, hga] using hda_bd hd)
        exact ⟨by linarith, by linarith⟩
      have htail_b_bd : ∀ s ∈ Icc b (b + δ),
          x₀ + (k : ℝ) - 1 < (γ s).re ∧ (γ s).re < x₀ + (k : ℝ) + 1 := fun s hs => by
        have hd : dist s b < db := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
        have h1 := abs_lt.mp (by simpa [Real.dist_eq, hgb] using hdb_bd hd)
        exact ⟨by linarith, by linarith⟩
      obtain ⟨Φ₀, hΦ₀_supp, hΦ₀_fix, hΦ₀_push⟩ := exists_eliminate_vert_dir dir hγ_emb hU_open hab
        hδ_pos hga hgb harc_side
        (by cases dir <;> exact fun s hs => hδa_side s ⟨by linarith [hs.1], hs.2⟩)
        (by cases dir <;> exact fun s hs => hδb_side s ⟨hs.1, by linarith [hs.2]⟩)
        hB_U hB_disj
      obtain ⟨Ψ, hΨ_eq, hΨ_U, hΨ_out⟩ :=
        exists_z2Equiv_ambientIsotopy_of_disjoint_translates hU_bdd
          (fun m n hne => hU_disj m n (by
            by_contra h0; push Not at h0; exact hne (Prod.ext h0.1 h0.2)))
          Φ₀ hΦ₀_supp
      have hΦ₀_maps_U : ∀ z ∈ U, Φ₀.final z ∈ U := by
        intro z hz; by_contra hnot
        have h1 : Φ₀.finalHomeomorph (Φ₀.finalHomeomorph z) = Φ₀.finalHomeomorph z := by
          rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply,
            TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
          exact hΦ₀_supp 1 _ hnot
        have h2 := Φ₀.finalHomeomorph.injective h1
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply] at h2
        exact hnot (h2.symm ▸ hz)
      have hΨ_fix_lines : ∀ (t : I) (x : ℝ) (n : ℤ),
          Ψ.toContinuousMap (t, (x : ℂ) + (n : ℂ) * Complex.I) =
            (x : ℂ) + (n : ℂ) * Complex.I := by
        intro t x n
        refine hΨ_out t _ fun m' n' hmem => ?_
        rcases (hU_W hmem).1 with ⟨hi1, hi2, -, -⟩
        have him : ((x : ℂ) + (n : ℂ) * Complex.I - latticeVec m' n').im = ((n - n' : ℤ) : ℝ) := by
          simp [latticeVec_apply]
        rw [him] at hi1 hi2
        have h1 : (0 : ℤ) < n - n' := Int.cast_lt (R := ℝ).mp (by exact_mod_cast hi1)
        have h2 : n - n' < 1 := Int.cast_lt (R := ℝ).mp (by exact_mod_cast hi2)
        omega
      have hΨ_eq_Φ₀ : ∀ s ∈ Ioo (0 : ℝ) 1, Ψ.final (γ s) = Φ₀.final (γ s) := by
        intro s hs
        by_cases hU' : γ s ∈ U
        · rw [TauCeti.AmbientIsotopy.final_apply, hΨ_U 1 _ hU',
            ← TauCeti.AmbientIsotopy.final_apply]
        · have hnot : ∀ m n : ℤ, γ s - latticeVec m n ∉ U := by
            intro m n hmem
            rcases (hU_W hmem).1 with ⟨hi1, hi2, -, -⟩
            have hi_s := hG_strip s hs
            have him : (γ s - latticeVec m n).im = (γ s).im - (n : ℝ) := by simp [latticeVec_apply]
            have hn0 : n = 0 := by
              by_contra hn
              rw [him] at hi1 hi2
              rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
              · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
                linarith
              · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
                linarith
            subst hn0
            have hm0 : m = 0 := by
              by_contra hm
              have hS : γ s - latticeVec m 0 ∈ SotherB := by
                refine ⟨(((-m : ℤ) : ℝ) : ℂ) + (s : ℂ) * Complex.I,
                  ⟨⟨-m, neg_ne_zero.mpr hm, by simp⟩,
                    by simpa using And.intro hs.1.le hs.2.le⟩, ?_⟩
                have hw : (((-m : ℤ) : ℝ) : ℂ) + (s : ℂ) * Complex.I =
                    (s : ℂ) * Complex.I + latticeVec (-m) 0 := by
                  simp [latticeVec_apply]; ring
                rw [hw, hG (-m) 0 ((s : ℂ) * Complex.I)]
                simp [γ, latticeVec_apply]; ring
              exact (hU_W hmem).2 hS
            subst hm0
            simp only [latticeVec_apply, Int.cast_zero, zero_mul, add_zero, sub_zero] at hmem
            exact hU' hmem
          rw [TauCeti.AmbientIsotopy.final_apply, hΨ_out 1 _ hnot,
            TauCeti.AmbientIsotopy.final_apply, hΦ₀_supp 1 _ hU']
      let G' : ℂ ≃ₜ ℂ := G.trans Ψ.finalHomeomorph
      have hG'_apply : ∀ z : ℂ, G' z = Ψ.final (G z) := fun z => by
        rw [Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply]
      have hG'_eq : IsZ2Equiv G' := fun m n z => by
        rw [hG'_apply, hG'_apply, hG m n z, TauCeti.AmbientIsotopy.final_apply,
          TauCeti.AmbientIsotopy.final_apply, hΨ_eq 1 m n (G z)]
      have hG'_fix : ∀ (x : ℝ) (n : ℤ),
          G' ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I := fun x n => by
        rw [hG'_apply, hG_fix x n, TauCeti.AmbientIsotopy.final_apply]
        exact hΨ_fix_lines 1 x n
      have hG'_strip : ∀ s ∈ Ioo (0 : ℝ) 1,
          0 < (G' ((s : ℂ) * Complex.I)).im ∧ (G' ((s : ℂ) * Complex.I)).im < 1 := by
        intro s hs
        rw [hG'_apply]
        change 0 < (Ψ.final (γ s)).im ∧ (Ψ.final (γ s)).im < 1
        rw [hΨ_eq_Φ₀ s hs]
        by_cases hU' : γ s ∈ U
        · have hi := (hU_W (hΦ₀_maps_U _ hU')).1; exact ⟨hi.1, hi.2.1⟩
        · rw [TauCeti.AmbientIsotopy.final_apply, hΦ₀_supp 1 _ hU']
          exact hG_strip s hs
      have hG'_avoid_Icc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ j : ℤ,
          (G' ((s : ℂ) * Complex.I)).re = x₀ + (j : ℝ) → s ∉ Icc (a - δ) (b + δ) := by
        intro s hs j hj hmem
        rw [hG'_apply] at hj
        change (Ψ.final (γ s)).re = x₀ + (j : ℝ) at hj
        rw [hΨ_eq_Φ₀ s hs] at hj
        by_cases hoo : s ∈ Ioo (a - δ) (b + δ)
        · have hbd_re : x₀ + (k : ℝ) - 1 < (Φ₀.final (γ s)).re ∧
              (Φ₀.final (γ s)).re < x₀ + (k : ℝ) + 1 := by
            by_cases hU' : γ s ∈ U
            · have hW := (hU_W (hΦ₀_maps_U _ hU')).1; exact ⟨hW.2.2.1, hW.2.2.2⟩
            · rw [TauCeti.AmbientIsotopy.final_apply, hΦ₀_supp 1 _ hU']
              have hnot_ab : s ∉ Icc a b := fun h =>
                hU' (hB_U (TauCeti.subset_filledHull (Or.inl ⟨s, h, rfl⟩)))
              by_cases hlt : s < a
              · exact htail_a_bd s ⟨hoo.1.le, hlt.le⟩
              · exact htail_b_bd s
                  ⟨by by_contra h; exact hnot_ab ⟨le_of_not_gt hlt, le_of_not_ge h⟩,
                  hoo.2.le⟩
          cases dir
          · simp only [Bool.false_eq_true, ↓reduceIte] at hΦ₀_push
            have hk1 : k < j := Int.cast_lt (R := ℝ).mp (by linarith [hΦ₀_push s hoo, hj])
            have hk2 : j < k + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hbd_re.2, hj])
            omega
          · simp only [↓reduceIte] at hΦ₀_push
            have hk1 : k - 1 < j := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hbd_re.1, hj])
            have hk2 : j < k := Int.cast_lt (R := ℝ).mp (by linarith [hΦ₀_push s hoo, hj])
            omega
        · have hfix_s : Φ₀.final (γ s) = γ s := hΦ₀_fix s hoo
          rw [hfix_s] at hj
          have hend : s = a - δ ∨ s = b + δ := by
            rcases eq_or_lt_of_le hmem.1 with h1 | h1
            · exact Or.inl h1.symm
            · rcases eq_or_lt_of_le hmem.2 with h2 | h2
              · exact Or.inr h2
              · exact False.elim (hoo ⟨h1, h2⟩)
          have hband_end : x₀ + (k : ℝ) - 1 < (γ s).re ∧ (γ s).re < x₀ + (k : ℝ) + 1 ∧
              (γ s).re ≠ x₀ + (k : ℝ) := by
            rcases hend with rfl | rfl
            · have hbd := htail_a_bd (a - δ) ⟨le_rfl, by linarith⟩
              refine ⟨hbd.1, hbd.2, ?_⟩
              cases dir
              · exact (hδa_side (a - δ) ⟨by linarith, by linarith⟩).ne'
              · exact (hδa_side (a - δ) ⟨by linarith, by linarith⟩).ne
            · have hbd := htail_b_bd (b + δ) ⟨by linarith, le_rfl⟩
              refine ⟨hbd.1, hbd.2, ?_⟩
              cases dir
              · exact (hδb_side (b + δ) ⟨by linarith, by linarith⟩).ne'
              · exact (hδb_side (b + δ) ⟨by linarith, by linarith⟩).ne
          have hk1 : k - 1 < j :=
            Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hband_end.1, hj])
          have hk2 : j < k + 1 :=
            Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hband_end.2.1, hj])
          have hne : j ≠ k := fun h => hband_end.2.2 (by rw [hj, h])
          omega
      have hG'_trans : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ j : ℤ,
          (G' ((s : ℂ) * Complex.I)).re = x₀ + (j : ℝ) →
            HasLocalStrictCrossing
              (fun u : ℝ => (G' ((u : ℂ) * Complex.I)).re) s (x₀ + (j : ℝ)) := by
        intro s hs j hj
        have hnot_Icc := hG'_avoid_Icc s hs j hj
        have hcase : s < a - δ ∨ b + δ < s := by
          by_contra hnot; push Not at hnot; exact hnot_Icc hnot
        have hγ_eq_s : (γ s).re = x₀ + (j : ℝ) := by
          rw [hG'_apply] at hj
          change (Ψ.final (γ s)).re = x₀ + (j : ℝ) at hj
          rwa [hΨ_eq_Φ₀ s hs, hΦ₀_fix s (fun h => hnot_Icc ⟨h.1.le, h.2.le⟩)] at hj
        rcases hcase with hlt | hgt
        · let r : ℝ := min (min s (1 - s)) (a - δ - s)
          have hr : 0 < r := lt_min (lt_min hs.1 (by linarith [hs.2])) (by linarith)
          have hr1 : r ≤ s := le_trans (min_le_left _ _) (min_le_left _ _)
          have hr2 : r ≤ 1 - s := le_trans (min_le_left _ _) (min_le_right _ _)
          have hr3 : r ≤ a - δ - s := min_le_right _ _
          refine hasLocalStrictCrossing_of_eqOn hr (fun u hu => ?_) (hG_trans s hs j hγ_eq_s)
          have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rw [hG'_apply]
          change (Ψ.final (γ u)).re = (γ u).re
          rw [hΨ_eq_Φ₀ u hu_oo, hΦ₀_fix u (fun h => by linarith [hu.2, h.1])]
        · let r : ℝ := min (min s (1 - s)) (s - (b + δ))
          have hr : 0 < r := lt_min (lt_min hs.1 (by linarith [hs.2])) (by linarith)
          have hr1 : r ≤ s := le_trans (min_le_left _ _) (min_le_left _ _)
          have hr2 : r ≤ 1 - s := le_trans (min_le_left _ _) (min_le_right _ _)
          have hr3 : r ≤ s - (b + δ) := min_le_right _ _
          refine hasLocalStrictCrossing_of_eqOn hr (fun u hu => ?_) (hG_trans s hs j hγ_eq_s)
          have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rw [hG'_apply]
          change (Ψ.final (γ u)).re = (γ u).re
          rw [hΨ_eq_Φ₀ u hu_oo, hΦ₀_fix u (fun h => by linarith [hu.1, h.2])]
      have hZ'_ssub : Z G' ⊂ Z G := by
        refine ssubset_iff_subset_ne.mpr ⟨fun s hs => ?_, fun heq => ?_⟩
        · obtain ⟨hs_oo, j, hj⟩ := hs
          have hnot_Icc := hG'_avoid_Icc s hs_oo j hj
          have h1 : G' ((s : ℂ) * Complex.I) = γ s := by
            rw [hG'_apply]
            change Ψ.final (γ s) = γ s
            rw [hΨ_eq_Φ₀ s hs_oo, hΦ₀_fix s (fun h => hnot_Icc ⟨h.1.le, h.2.le⟩)]
          exact ⟨hs_oo, j, by simpa [h1] using hj⟩
        · have ha_in : a ∈ Z G := ⟨⟨ha0, lt_trans hab hb1⟩, k, hga⟩
          rw [← heq] at ha_in
          obtain ⟨ha_oo, j, hj⟩ := ha_in
          exact hG'_avoid_Icc a ha_oo j hj ⟨by linarith, by linarith⟩
      have hcard_lt : (Z G').ncard < N := hcard ▸ Set.ncard_lt_ncard hZ'_ssub hZ_fin
      obtain ⟨Φ_rest, hΦ_rest_eq, hΦ_rest_fix, hΦ_rest_bd⟩ :=
        ih (Z G').ncard hcard_lt G' hG'_eq hG'_fix hG'_strip hG'_trans rfl
      refine ⟨Ψ.trans Φ_rest, isZ2EquivIsotopy_trans hΨ_eq hΦ_rest_eq,
        fun t x n => ?_, fun s hs => ?_⟩
      · simp only [TauCeti.AmbientIsotopy.trans_apply, hΨ_fix_lines t x n, hΦ_rest_fix t x n]
      · simpa [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.trans_apply,
          hG'_apply] using hΦ_rest_bd s hs

end LowComplexityTorus

end
