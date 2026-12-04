/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.SmoothCell

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform `C²` Fiber Parametrizations and Proper Exhaustion Functions

This module constructs uniform `D`-definable `C²` fiber parametrizations and proper exhaustion
functions on parameterized `C²` cells:

1. `IsSmoothCell.exists_fiber_param_and_proper`: every `C²` cell `C ⊆ Fin (p + n) → ℝ` admits a
   uniform `D`-definable fiber parametrization `Ψ(w, u)` (`C²` in `u`) and a `D`-definable
   exhaustion `ρ(w, u)` (`C²` in `u`) such that `{u ∈ V_w | ρ(w, u) + ⟨v, u⟩ ≤ M}` is compact for
   all `w`, `v`, `M`.
2. `exists_isMinOn_of_compact_sublevel`: any function with compact sublevel sets attains its
   global minimum on every nonempty relatively closed subset.
-/

@[expose] public section

open Set Filter Topology

namespace Real

namespace OMinimalStructure

/-! ### Uniform `C²` Fiber Parametrization and Proper Exhaustion Functions -/

private lemma isCompact_sublevel_band {m : ℕ}
    {V : Set (Fin m → ℝ)} (hVo : IsOpen V)
    {ρ : (Fin m → ℝ) → ℝ} (hρ_cont : ContinuousOn ρ V)
    (hρ_comp : ∀ (v : Fin m → ℝ) (M : ℝ), IsCompact {u ∈ V | ρ u + ∑ i : Fin m, v i * u i ≤ M})
    (hasL hasU : Bool) (a b : (Fin m → ℝ) → ℝ)
    (ha_cont : hasL = true → ContinuousOn a V)
    (hb_cont : hasU = true → ContinuousOn b V)
    (v : Fin (m + 1) → ℝ) (M : ℝ) :
    let W : Set (Fin (m + 1) → ℝ) := {z | Fin.init z ∈ V ∧
      (hasL = true → a (Fin.init z) < z (Fin.last m)) ∧
      (hasU = true → z (Fin.last m) < b (Fin.init z))}
    let ρ' : (Fin (m + 1) → ℝ) → ℝ := fun z ↦
      ρ (Fin.init z) + (z (Fin.last m)) ^ 2 +
      (if hasL = true then (z (Fin.last m) - a (Fin.init z))⁻¹ else 0) +
      (if hasU = true then (b (Fin.init z) - z (Fin.last m))⁻¹ else 0)
    IsCompact {z ∈ W | ρ' z + ∑ i : Fin (m + 1), v i * z i ≤ M} := by
  intro W ρ'
  let K : Set (Fin (m + 1) → ℝ) := {z ∈ W | ρ' z + ∑ i : Fin (m + 1), v i * z i ≤ M}
  let v₀ : Fin m → ℝ := Fin.init v
  let c : ℝ := v (Fin.last m)
  have hsum : ∀ z : Fin (m + 1) → ℝ,
      ∑ i : Fin (m + 1), v i * z i = (∑ i : Fin m, v₀ i * Fin.init z i) + c * z (Fin.last m) :=
    fun z ↦ Fin.sum_univ_castSucc (fun i ↦ v i * z i)
  have hquad : ∀ t : ℝ, -(c ^ 2 / 4) ≤ t ^ 2 + c * t := fun t ↦ by nlinarith [sq_nonneg (t + c / 2)]
  have hinvL_nn : ∀ z ∈ W, 0 ≤ (if hasL = true then (z (Fin.last m) - a (Fin.init z))⁻¹ else 0) :=
    fun z hz ↦ by
      split_ifs with hL
      · exact inv_nonneg.mpr (sub_pos.mpr (hz.2.1 hL)).le
      · exact le_rfl
  have hinvU_nn : ∀ z ∈ W, 0 ≤ (if hasU = true then (b (Fin.init z) - z (Fin.last m))⁻¹ else 0) :=
    fun z hz ↦ by
      split_ifs with hU
      · exact inv_nonneg.mpr (sub_pos.mpr (hz.2.2 hU)).le
      · exact le_rfl
  let M₀ : ℝ := M + c ^ 2 / 4
  let K₀ : Set (Fin m → ℝ) := {u ∈ V | ρ u + ∑ i : Fin m, v₀ i * u i ≤ M₀}
  have hK₀_comp : IsCompact K₀ := hρ_comp v₀ M₀
  have hinit_in_K₀ : ∀ z ∈ K, Fin.init z ∈ K₀ := fun z ⟨hzW, hzM⟩ ↦ by
    refine ⟨hzW.1, ?_⟩
    have h1 := hquad (z (Fin.last m))
    have h2 := hinvL_nn z hzW
    have h3 := hinvU_nn z hzW
    have hs := hsum z
    dsimp only [ρ', M₀] at hzM ⊢
    linarith
  by_cases hK₀_ne : K₀.Nonempty
  · have hlin_cont : ContinuousOn (fun u : Fin m → ℝ ↦ ρ u + ∑ i : Fin m, v₀ i * u i) K₀ :=
      (hρ_cont.mono fun (_ : Fin m → ℝ) (hu : _ ∈ K₀) ↦ hu.1).add
        (continuousOn_finsetSum _ fun i _ ↦
          continuousOn_const.mul (continuous_apply i).continuousOn)
    obtain ⟨u₀, hu₀K₀, hu₀min⟩ := hK₀_comp.exists_isMinOn hK₀_ne hlin_cont
    let L₀ : ℝ := ρ u₀ + ∑ i : Fin m, v₀ i * u₀ i
    let B₁ : ℝ := max 1 (M - L₀ + c ^ 2 / 4)
    have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hB₁_ge : M - L₀ + c ^ 2 / 4 ≤ B₁ := le_max_right _ _
    let R : ℝ := |c / 2| + B₁ + 1
    have hbound_t : ∀ z ∈ K, z (Fin.last m) ∈ Set.Icc (-R) R := fun z hzK ↦ by
      have hL₀ : L₀ ≤ ρ (Fin.init z) + ∑ i : Fin m, v₀ i * Fin.init z i :=
        hu₀min (hinit_in_K₀ z hzK)
      have h2 := hinvL_nn z hzK.1
      have h3 := hinvU_nn z hzK.1
      have hs := hsum z
      have hsq : (z (Fin.last m) + c / 2) ^ 2 ≤ B₁ := by
        have hzM := hzK.2
        dsimp only [ρ'] at hzM
        nlinarith
      have habs : |z (Fin.last m) + c / 2| ≤ B₁ + 1 := by
        by_contra hgt
        push Not at hgt
        have h1 : (B₁ + 1) ^ 2 < |z (Fin.last m) + c / 2| ^ 2 := by nlinarith
        rw [sq_abs] at h1
        nlinarith
      have htri : |z (Fin.last m)| ≤ R := by
        calc |z (Fin.last m)| = |(z (Fin.last m) + c / 2) - c / 2| := by ring_nf
          _ ≤ |z (Fin.last m) + c / 2| + |c / 2| := abs_sub _ _
          _ ≤ R := by dsimp only [R]; linarith
      exact abs_le.mp htri
    have hbound_L : hasL = true → ∀ z ∈ K, a (Fin.init z) + B₁⁻¹ ≤ z (Fin.last m) := by
      intro hL z hzK
      have hL₀ : L₀ ≤ ρ (Fin.init z) + ∑ i : Fin m, v₀ i * Fin.init z i :=
        hu₀min (hinit_in_K₀ z hzK)
      have h1 := hquad (z (Fin.last m))
      have h3 := hinvU_nn z hzK.1
      have hs := hsum z
      have hinv : (z (Fin.last m) - a (Fin.init z))⁻¹ ≤ B₁ := by
        have hzM := hzK.2
        dsimp only [ρ'] at hzM
        simp only [hL, ↓reduceIte] at hzM
        linarith
      have hpos : 0 < z (Fin.last m) - a (Fin.init z) := sub_pos.mpr (hzK.1.2.1 hL)
      have hle : B₁⁻¹ ≤ z (Fin.last m) - a (Fin.init z) := by
        have := (inv_le_comm₀ hpos hB₁_pos).mp hinv
        exact this
      linarith
    have hbound_U : hasU = true → ∀ z ∈ K, z (Fin.last m) + B₁⁻¹ ≤ b (Fin.init z) := by
      intro hU z hzK
      have hL₀ : L₀ ≤ ρ (Fin.init z) + ∑ i : Fin m, v₀ i * Fin.init z i :=
        hu₀min (hinit_in_K₀ z hzK)
      have h1 := hquad (z (Fin.last m))
      have h2 := hinvL_nn z hzK.1
      have hs := hsum z
      have hinv : (b (Fin.init z) - z (Fin.last m))⁻¹ ≤ B₁ := by
        have hzM := hzK.2
        dsimp only [ρ'] at hzM
        simp only [hU, ↓reduceIte] at hzM
        linarith
      have hpos : 0 < b (Fin.init z) - z (Fin.last m) := sub_pos.mpr (hzK.1.2.2 hU)
      have hle : B₁⁻¹ ≤ b (Fin.init z) - z (Fin.last m) :=
        (inv_le_comm₀ hpos hB₁_pos).mp hinv
      linarith
    let snocMap : (Fin m → ℝ) × ℝ → Fin (m + 1) → ℝ := fun p ↦ Fin.snoc p.1 p.2
    have hsnoc_cont : Continuous snocMap :=
      continuous_pi fun k ↦ Fin.lastCases
        (by simp only [snocMap, Fin.snoc_last]; exact continuous_snd)
        (fun i ↦ by
          simp only [snocMap, Fin.snoc_castSucc]
          exact (continuous_apply i).comp continuous_fst) k
    let Bcomp : Set (Fin (m + 1) → ℝ) := snocMap '' (K₀ ×ˢ Set.Icc (-R) R)
    have hBcomp : IsCompact Bcomp := (hK₀_comp.prod isCompact_Icc).image hsnoc_cont
    have hK_sub : K ⊆ Bcomp := fun z hzK ↦
      ⟨(Fin.init z, z (Fin.last m)), ⟨hinit_in_K₀ z hzK, hbound_t z hzK⟩, Fin.snoc_init_self z⟩
    have hK_closed : IsClosed K := by
      rw [← closure_subset_iff_isClosed]
      intro z hzcl
      have hzBcomp : z ∈ Bcomp := hBcomp.isClosed.closure_subset (closure_mono hK_sub hzcl)
      obtain ⟨⟨u, t⟩, ⟨huK₀, _⟩, hzut⟩ := hzBcomp
      have hinit_z : Fin.init z = u := by simp [← hzut, snocMap]
      have hzV : Fin.init z ∈ V := hinit_z ▸ huK₀.1
      have hinit_cont : Continuous (Fin.init : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
        continuous_pi fun i ↦ continuous_apply i.castSucc
      have hlast_cont : Continuous (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m)) :=
        continuous_apply (Fin.last m)
      have hW_zL : hasL = true → a (Fin.init z) < z (Fin.last m) := fun hL ↦ by
        have hcont_at : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦ a (Fin.init w) + B₁⁻¹) z :=
          (((ha_cont hL (Fin.init z) hzV).continuousAt (hVo.mem_nhds hzV)).comp
            hinit_cont.continuousAt).add continuousAt_const
        have hle : a (Fin.init z) + B₁⁻¹ ≤ z (Fin.last m) := by
          by_contra hgt
          push Not at hgt
          have hnhds : {w : Fin (m + 1) → ℝ | w (Fin.last m) < a (Fin.init w) + B₁⁻¹} ∈ 𝓝 z :=
            hlast_cont.continuousAt.eventually_lt hcont_at hgt
          obtain ⟨w, hw_lt, hwK⟩ := mem_closure_iff_nhds.mp hzcl _ hnhds
          dsimp only [mem_ofPred_eq] at hw_lt
          linarith [hbound_L hL w hwK]
        linarith [inv_pos.mpr hB₁_pos]
      have hW_zU : hasU = true → z (Fin.last m) < b (Fin.init z) := fun hU ↦ by
        have hcont_at : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦ b (Fin.init w)) z :=
          ((hb_cont hU (Fin.init z) hzV).continuousAt (hVo.mem_nhds hzV)).comp
            hinit_cont.continuousAt
        have hcont_lhs : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m) + B₁⁻¹) z :=
          hlast_cont.continuousAt.add continuousAt_const
        have hle : z (Fin.last m) + B₁⁻¹ ≤ b (Fin.init z) := by
          by_contra hgt
          push Not at hgt
          have hnhds : {w : Fin (m + 1) → ℝ | b (Fin.init w) < w (Fin.last m) + B₁⁻¹} ∈ 𝓝 z :=
            hcont_at.eventually_lt hcont_lhs hgt
          obtain ⟨w, hw_lt, hwK⟩ := mem_closure_iff_nhds.mp hzcl _ hnhds
          dsimp only [mem_ofPred_eq] at hw_lt
          linarith [hbound_U hU w hwK]
        linarith [inv_pos.mpr hB₁_pos]
      have hzW : z ∈ W := ⟨hzV, hW_zL, hW_zU⟩
      have hρ'_ca : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦
          ρ' w + ∑ i : Fin (m + 1), v i * w i) z := by
        have h1 : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦ ρ (Fin.init w)) z :=
          ((hρ_cont (Fin.init z) hzV).continuousAt (hVo.mem_nhds hzV)).comp hinit_cont.continuousAt
        have h2 : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦ (w (Fin.last m)) ^ 2) z :=
          (hlast_cont.pow 2).continuousAt
        have h3 : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦
            if hasL = true then (w (Fin.last m) - a (Fin.init w))⁻¹ else 0) z := by
          split_ifs with hL
          · refine (hlast_cont.continuousAt.sub
              (((ha_cont hL (Fin.init z) hzV).continuousAt (hVo.mem_nhds hzV)).comp
                hinit_cont.continuousAt)).inv₀ (sub_ne_zero.mpr (hW_zL hL).ne')
          · exact continuousAt_const
        have h4 : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦
            if hasU = true then (b (Fin.init w) - w (Fin.last m))⁻¹ else 0) z := by
          split_ifs with hU
          · refine ((((hb_cont hU (Fin.init z) hzV).continuousAt (hVo.mem_nhds hzV)).comp
              hinit_cont.continuousAt).sub hlast_cont.continuousAt).inv₀
              (sub_ne_zero.mpr (hW_zU hU).ne')
          · exact continuousAt_const
        have h5c : ContinuousOn (fun w : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), v i * w i)
            Set.univ :=
          continuousOn_finsetSum _ fun i _ ↦
            continuousOn_const.mul (continuous_apply i).continuousOn
        have h5 : ContinuousAt (fun w : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), v i * w i) z :=
          (h5c z (Set.mem_univ z)).continuousAt Filter.univ_mem
        exact (((h1.add h2).add h3).add h4).add h5
      refine ⟨hzW, ?_⟩
      by_contra hgt
      push Not at hgt
      have hnhds : {w : Fin (m + 1) → ℝ | M < ρ' w + ∑ i : Fin (m + 1), v i * w i} ∈ 𝓝 z :=
        continuousAt_const.eventually_lt hρ'_ca hgt
      obtain ⟨w, hw_gt, hwK⟩ := mem_closure_iff_nhds.mp hzcl _ hnhds
      dsimp only [mem_ofPred_eq] at hw_gt
      linarith [hwK.2]
    exact hBcomp.of_isClosed_subset hK_closed hK_sub
  · have hK_empty : K = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hzK ↦
      hK₀_ne ⟨Fin.init z, hinit_in_K₀ z hzK⟩
    change IsCompact K
    rw [hK_empty]
    exact isCompact_empty

private lemma contDiffOn_fiber_cellFun {D : OMinimalStructure} {p n : ℕ}
    {τB : CellType (p + n)} {B : Set (Fin (p + n) → ℝ)} {f : (Fin (p + n) → ℝ) → ℝ}
    (hf : D.IsCellFunOn 2 τB B f)
    {VfamB : Set (Fin (p + (CellType.rightSuffix (p := p) (n := n) τB).dim) → ℝ)}
    {ΨB : (Fin (p + (CellType.rightSuffix (p := p) (n := n) τB).dim) → ℝ) → Fin n → ℝ}
    (hVeq : ∀ w : Fin p → ℝ,
      {u : Fin (CellType.rightSuffix (p := p) (n := n) τB).dim → ℝ | Fin.append w u ∈ VfamB} =
      (CellType.rightSuffix (p := p) (n := n) τB).openProj ''
        {y : Fin n → ℝ | Fin.append w y ∈ B})
    (hΨin : ∀ w : Fin p → ℝ, ∀ u, Fin.append w u ∈ VfamB →
      Fin.append w (ΨB (Fin.append w u)) ∈ B ∧
      (CellType.rightSuffix (p := p) (n := n) τB).openProj (ΨB (Fin.append w u)) = u)
    (w : Fin p → ℝ) :
    ContDiffOn ℝ 2 (fun u ↦ f (Fin.append w (ΨB (Fin.append w u))))
      {u : Fin (CellType.rightSuffix (p := p) (n := n) τB).dim → ℝ | Fin.append w u ∈ VfamB} := by
  obtain ⟨_, gf, hgf_cd, hgf_eq⟩ := IsSmoothCell.isCellFunOn_fiber_left hf w
  have hEq : (CellType.rightSuffix (p := p) (n := n) τB).openProj ''
      {y : Fin n → ℝ | Fin.append w y ∈ B} =
      {u : Fin (CellType.rightSuffix (p := p) (n := n) τB).dim → ℝ | Fin.append w u ∈ VfamB} :=
    (hVeq w).symm
  rw [hEq] at hgf_cd
  refine hgf_cd.congr fun u hu ↦ ?_
  have h1 := hΨin w u hu
  have h2 := hgf_eq (ΨB (Fin.append w u)) h1.1
  rwa [h1.2] at h2

private lemma isDefinableFun_comp_fiberParam {D : OMinimalStructure} {p n m : ℕ}
    {B : Set (Fin (p + n) → ℝ)} {f : (Fin (p + n) → ℝ) → ℝ}
    (hf : D.IsDefinableFun B f)
    {VfamB : Set (Fin (p + m) → ℝ)} {ΨB : (Fin (p + m) → ℝ) → Fin n → ℝ}
    (hΨ_def : D.IsDefinableMap VfamB ΨB)
    (hmaps : ∀ z ∈ VfamB, Fin.append (splitLeft (p := p) (n := m) z) (ΨB z) ∈ B) :
    D.IsDefinableFun VfamB (fun z ↦ f (Fin.append (splitLeft (p := p) (n := m) z) (ΨB z))) := by
  have hmap : D.IsDefinableMap VfamB
      (fun z ↦ Fin.append (splitLeft (p := p) (n := m) z) (ΨB z)) := by
    refine ⟨hΨ_def.1, fun k ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k⟩
    · exact (IsDefinableFun.proj hΨ_def.1 (Fin.castAdd m i)).congr fun z _ ↦ by
        simp only [Fin.append_left]; rfl
    · exact (hΨ_def.2 i).congr fun z _ ↦ by simp [Fin.append_right]
  exact hf.comp_map hmap hmaps

private lemma fiber_param_and_proper_band_step {D : OMinimalStructure} {p n : ℕ}
    {τB : CellType (p + n)} {B : Set (Fin (p + n) → ℝ)}
    (_hB : D.IsSmoothCell 2 τB B)
    (hasL hasU : Bool) (a b : (Fin (p + n) → ℝ) → ℝ)
    (ha : hasL = true → D.IsCellFunOn 2 τB B a)
    (hb : hasU = true → D.IsCellFunOn 2 τB B b)
    (hC : Set (Fin (p + (n + 1)) → ℝ))
    (hC_eq : hC = {z : Fin (p + (n + 1)) → ℝ | Fin.init z ∈ B ∧
      (hasL = true → a (Fin.init z) < z (Fin.last (p + n))) ∧
      (hasU = true → z (Fin.last (p + n)) < b (Fin.init z))})
    (VfamB : Set (Fin (p + (CellType.rightSuffix (p := p) (n := n) τB).dim) → ℝ))
    (ΨB : (Fin (p + (CellType.rightSuffix (p := p) (n := n) τB).dim) → ℝ) → Fin n → ℝ)
    (ρB : (Fin (p + (CellType.rightSuffix (p := p) (n := n) τB).dim) → ℝ) → ℝ)
    (hVfamB_def : D.IsDefinable VfamB)
    (hΨB_def : D.IsDefinableMap VfamB ΨB)
    (hρB_def : D.IsDefinableFun VfamB ρB)
    (hVfamB_eq : ∀ w : Fin p → ℝ,
      {u | Fin.append w u ∈ VfamB} =
        (CellType.rightSuffix (p := p) (n := n) τB).openProj ''
          {y : Fin n → ℝ | Fin.append w y ∈ B})
    (hVfamB_open : ∀ w : Fin p → ℝ, IsOpen {u | Fin.append w u ∈ VfamB})
    (hΨB_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ ΨB (Fin.append w u))
      {u | Fin.append w u ∈ VfamB})
    (hΨB_in : ∀ w : Fin p → ℝ, ∀ u, Fin.append w u ∈ VfamB →
      Fin.append w (ΨB (Fin.append w u)) ∈ B ∧
      (CellType.rightSuffix (p := p) (n := n) τB).openProj (ΨB (Fin.append w u)) = u)
    (hΨB_inv : ∀ w : Fin p → ℝ, ∀ y : Fin n → ℝ, Fin.append w y ∈ B →
      ΨB (Fin.append w ((CellType.rightSuffix (p := p) (n := n) τB).openProj y)) = y)
    (hρB_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ ρB (Fin.append w u))
      {u | Fin.append w u ∈ VfamB})
    (hρB_comp : ∀ w : Fin p → ℝ, ∀ (v : Fin (CellType.rightSuffix (p := p) (n := n) τB).dim → ℝ)
      (M : ℝ), IsCompact {u | Fin.append w u ∈ VfamB ∧
        ρB (Fin.append w u) + ∑ i, v i * u i ≤ M}) :
    let m := (CellType.rightSuffix (p := p) (n := n + 1) (.band τB)).dim
    ∃ (Vfam : Set (Fin (p + m) → ℝ)) (Ψ : (Fin (p + m) → ℝ) → Fin (n + 1) → ℝ)
      (ρ : (Fin (p + m) → ℝ) → ℝ),
      D.IsDefinable Vfam ∧
      D.IsDefinableMap Vfam Ψ ∧
      D.IsDefinableFun Vfam ρ ∧
      (∀ w : Fin p → ℝ, {u : Fin m → ℝ | Fin.append w u ∈ Vfam} =
        (CellType.rightSuffix (p := p) (n := n + 1) (.band τB)).openProj ''
          {y : Fin (n + 1) → ℝ | Fin.append w y ∈ hC}) ∧
      (∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
        {u : Fin m → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ∀ u, Fin.append w u ∈ Vfam →
        Fin.append w (Ψ (Fin.append w u)) ∈ hC ∧
        (CellType.rightSuffix (p := p) (n := n + 1) (.band τB)).openProj (Ψ (Fin.append w u)) = u) ∧
      (∀ w : Fin p → ℝ, ∀ y : Fin (n + 1) → ℝ, Fin.append w y ∈ hC →
        Ψ (Fin.append w ((CellType.rightSuffix (p := p) (n := n + 1) (.band τB)).openProj y)) = y) ∧
      (∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ ρ (Fin.append w u))
        {u : Fin m → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ∀ (v : Fin m → ℝ) (M : ℝ),
        IsCompact {u : Fin m → ℝ | Fin.append w u ∈ Vfam ∧
          ρ (Fin.append w u) + ∑ i : Fin m, v i * u i ≤ M}) := by
  let m₀ := (CellType.rightSuffix (p := p) (n := n) τB).dim
  have hmapsB : ∀ z ∈ VfamB, Fin.append (splitLeft (p := p) (n := m₀) z) (ΨB z) ∈ B := fun z hz ↦ by
    have hzw : Fin.append (splitLeft (p := p) (n := m₀) z) (splitRight (p := p) (n := m₀) z) = z :=
      append_splitLeft_splitRight z
    have hz' : Fin.append (splitLeft (p := p) (n := m₀) z) (splitRight (p := p) (n := m₀) z) ∈
        VfamB := by rwa [hzw]
    simpa [hzw] using (hΨB_in (splitLeft (p := p) (n := m₀) z) (splitRight (p := p) (n := m₀) z)
      hz').1
  let a' : (Fin (p + m₀) → ℝ) → ℝ := fun z ↦
    a (Fin.append (splitLeft (p := p) (n := m₀) z) (ΨB z))
  let b' : (Fin (p + m₀) → ℝ) → ℝ := fun z ↦
    b (Fin.append (splitLeft (p := p) (n := m₀) z) (ΨB z))
  have ha'_def : hasL = true → D.IsDefinableFun VfamB a' := fun hL ↦
    isDefinableFun_comp_fiberParam (ha hL).1 hΨB_def hmapsB
  have hb'_def : hasU = true → D.IsDefinableFun VfamB b' := fun hU ↦
    isDefinableFun_comp_fiberParam (hb hU).1 hΨB_def hmapsB
  have ha'_cd : hasL = true → ∀ w : Fin p → ℝ,
      ContDiffOn ℝ 2 (fun u : Fin m₀ → ℝ ↦ a' (Fin.append w u))
        {u : Fin m₀ → ℝ | Fin.append w u ∈ VfamB} := fun hL w ↦ by
    refine (contDiffOn_fiber_cellFun (ha hL) hVfamB_eq hΨB_in w).congr fun u _ ↦ ?_
    simp [a', splitLeft_append]
  have hb'_cd : hasU = true → ∀ w : Fin p → ℝ,
      ContDiffOn ℝ 2 (fun u : Fin m₀ → ℝ ↦ b' (Fin.append w u))
        {u : Fin m₀ → ℝ | Fin.append w u ∈ VfamB} := fun hU w ↦ by
    refine (contDiffOn_fiber_cellFun (hb hU) hVfamB_eq hΨB_in w).congr fun u _ ↦ ?_
    simp [b', splitLeft_append]
  let Vfam : Set (Fin (p + (m₀ + 1)) → ℝ) := {z | Fin.init z ∈ VfamB ∧
    (hasL = true → a' (Fin.init z) < z (Fin.last (p + m₀))) ∧
    (hasU = true → z (Fin.last (p + m₀)) < b' (Fin.init z))}
  let Ψ : (Fin (p + (m₀ + 1)) → ℝ) → Fin (n + 1) → ℝ :=
    fun z ↦ Fin.snoc (ΨB (Fin.init z)) (z (Fin.last (p + m₀)))
  let ρ : (Fin (p + (m₀ + 1)) → ℝ) → ℝ := fun z ↦
    ρB (Fin.init z) + (z (Fin.last (p + m₀))) ^ 2 +
    (if hasL = true then (z (Fin.last (p + m₀)) - a' (Fin.init z))⁻¹ else 0) +
    (if hasU = true then (b' (Fin.init z) - z (Fin.last (p + m₀)))⁻¹ else 0)
  have hVfam_def : D.IsDefinable Vfam := by
    have hbase : D.IsDefinable {z : Fin (p + (m₀ + 1)) → ℝ | Fin.init z ∈ VfamB} :=
      hVfamB_def.preimage_init
    have hL_def : D.IsDefinable {z : Fin (p + (m₀ + 1)) → ℝ |
        Fin.init z ∈ VfamB ∧ (hasL = true → a' (Fin.init z) < z (Fin.last (p + m₀)))} := by
      cases hL : hasL with
      | false => simpa using hbase
      | true =>
        refine (ha'_def hL).band_lower.of_eq (Set.ext fun z ↦ ?_)
        simp only [mem_ofPred_eq, true_implies]
        exact Iff.rfl
    have hU_def : D.IsDefinable {z : Fin (p + (m₀ + 1)) → ℝ |
        Fin.init z ∈ VfamB ∧ (hasU = true → z (Fin.last (p + m₀)) < b' (Fin.init z))} := by
      cases hU : hasU with
      | false => simpa using hbase
      | true =>
        refine (hb'_def hU).band_upper.of_eq (Set.ext fun z ↦ ?_)
        simp only [mem_ofPred_eq, true_implies]
        exact Iff.rfl
    refine (hL_def.inter hU_def).of_eq (Set.ext fun z ↦ ?_)
    simp only [Vfam, mem_inter_iff, mem_ofPred_eq]; tauto
  have hinit_map : D.IsDefinableMap Vfam (Fin.init : (Fin (p + (m₀ + 1)) → ℝ) → Fin (p + m₀) → ℝ) :=
    ⟨hVfam_def, fun i ↦ IsDefinableFun.proj hVfam_def i.castSucc⟩
  have hΨ_def : D.IsDefinableMap Vfam Ψ := by
    refine ⟨hVfam_def, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
    · exact (IsDefinableFun.proj hVfam_def (Fin.last (p + m₀))).congr fun z _ ↦
        (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).symm
    · exact ((hΨB_def.2 i).comp_map hinit_map fun _ hz ↦ hz.1).congr fun z _ ↦
        (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i).symm
  have hρ_def : D.IsDefinableFun Vfam ρ := by
    have h1 : D.IsDefinableFun Vfam (fun z ↦ ρB (Fin.init z)) :=
      hρB_def.comp_map hinit_map fun _ hz ↦ hz.1
    have h2 : D.IsDefinableFun Vfam (fun z ↦ (z (Fin.last (p + m₀))) ^ 2) :=
      ((IsDefinableFun.proj hVfam_def (Fin.last (p + m₀))).mul
        (IsDefinableFun.proj hVfam_def (Fin.last (p + m₀)))).congr fun z _ ↦ (sq _).symm
    have h3 : D.IsDefinableFun Vfam (fun z ↦
        if hasL = true then (z (Fin.last (p + m₀)) - a' (Fin.init z))⁻¹ else 0) := by
      cases hL : hasL with
      | false => simpa using IsDefinableFun.const hVfam_def 0
      | true =>
        simp only [↓reduceIte]
        have hsub : D.IsDefinableFun Vfam (fun z ↦ z (Fin.last (p + m₀)) - a' (Fin.init z)) :=
          (IsDefinableFun.proj hVfam_def (Fin.last (p + m₀))).sub
            ((ha'_def hL).comp_map hinit_map fun _ hz ↦ hz.1)
        exact hsub.inv fun z hz ↦ sub_ne_zero.mpr (hz.2.1 hL).ne'
    have h4 : D.IsDefinableFun Vfam (fun z ↦
        if hasU = true then (b' (Fin.init z) - z (Fin.last (p + m₀)))⁻¹ else 0) := by
      cases hU : hasU with
      | false => simpa using IsDefinableFun.const hVfam_def 0
      | true =>
        simp only [↓reduceIte]
        have hsub : D.IsDefinableFun Vfam (fun z ↦ b' (Fin.init z) - z (Fin.last (p + m₀))) :=
          ((hb'_def hU).comp_map hinit_map fun _ hz ↦ hz.1).sub
            (IsDefinableFun.proj hVfam_def (Fin.last (p + m₀)))
        exact hsub.inv fun z hz ↦ sub_ne_zero.mpr (hz.2.2 hU).ne'
    exact ((h1.add h2).add h3).add h4
  have hfib_eq : ∀ w : Fin p → ℝ,
      {u : Fin (m₀ + 1) → ℝ | Fin.append w u ∈ Vfam} =
      {u : Fin (m₀ + 1) → ℝ | Fin.append w (Fin.init u) ∈ VfamB ∧
        (hasL = true → a' (Fin.append w (Fin.init u)) < u (Fin.last m₀)) ∧
        (hasU = true → u (Fin.last m₀) < b' (Fin.append w (Fin.init u)))} := fun w ↦ by
    ext u
    simp only [Vfam, mem_ofPred_eq, init_append, append_last]
  have hΨ_eval : ∀ (w : Fin p → ℝ) (u : Fin (m₀ + 1) → ℝ),
      Ψ (Fin.append w u) = Fin.snoc (ΨB (Fin.append w (Fin.init u))) (u (Fin.last m₀)) :=
    fun w u ↦ by simp only [Ψ, init_append, append_last]
  have hVfam_eq : ∀ w : Fin p → ℝ, {u : Fin (m₀ + 1) → ℝ | Fin.append w u ∈ Vfam} =
      (CellType.rightSuffix (p := p) (n := n + 1) (.band τB)).openProj ''
        {y : Fin (n + 1) → ℝ | Fin.append w y ∈ hC} := fun w ↦ by
    ext u
    rw [hfib_eq w]
    constructor
    · rintro ⟨huB, huL, huU⟩
      refine ⟨Ψ (Fin.append w u), ?_, ?_⟩
      · rw [hC_eq]
        have hinit : Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w
            (Ψ (Fin.append w u))) = Fin.append w (ΨB (Fin.append w (Fin.init u))) := by
          rw [init_append, hΨ_eval, Fin.init_snoc]
        have hlast : Fin.append (m := p) (n := n + 1) w (Ψ (Fin.append w u)) (Fin.last (p + n)) =
            u (Fin.last m₀) := by
          rw [append_last, hΨ_eval, Fin.snoc_last]
        change Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w (Ψ (Fin.append w u))) ∈
            B ∧ _
        rw [hinit, hlast]
        refine ⟨(hΨB_in w (Fin.init u) huB).1, fun hL ↦ ?_, fun hU ↦ ?_⟩
        · simpa [a', splitLeft_append] using huL hL
        · simpa [b', splitLeft_append] using huU hU
      · rw [hΨ_eval]
        change (CellType.band (CellType.rightSuffix (p := p) (n := n) τB)).openProj
          (Fin.snoc (ΨB (Fin.append w (Fin.init u))) (u (Fin.last m₀))) = u
        rw [CellType.openProj_snoc_band, (hΨB_in w (Fin.init u) huB).2, Fin.snoc_init_self]
    · rintro ⟨y, hyC, rfl⟩
      rw [hC_eq] at hyC
      have hyB : Fin.append w (Fin.init y) ∈ B := by simpa [init_append] using hyC.1
      change Fin.append w (Fin.init ((CellType.band
          (CellType.rightSuffix (p := p) (n := n) τB)).openProj y)) ∈ VfamB ∧
        (hasL = true → a' (Fin.append w (Fin.init ((CellType.band
          (CellType.rightSuffix (p := p) (n := n) τB)).openProj y))) <
          (CellType.band (CellType.rightSuffix (p := p) (n := n) τB)).openProj y (Fin.last m₀)) ∧
        (hasU = true → (CellType.band (CellType.rightSuffix (p := p) (n := n) τB)).openProj y
          (Fin.last m₀) < b' (Fin.append w (Fin.init ((CellType.band
          (CellType.rightSuffix (p := p) (n := n) τB)).openProj y))))
      rw [CellType.openProj_band_eq_snoc, Fin.init_snoc, Fin.snoc_last]
      have huB : Fin.append w ((CellType.rightSuffix (p := p) (n := n) τB).openProj (Fin.init y)) ∈
          VfamB := by
        change (CellType.rightSuffix (p := p) (n := n) τB).openProj (Fin.init y) ∈
          {u | Fin.append w u ∈ VfamB}
        rw [hVfamB_eq w]
        exact ⟨Fin.init y, hyB, rfl⟩
      have hΨy : ΨB (Fin.append w
          ((CellType.rightSuffix (p := p) (n := n) τB).openProj (Fin.init y))) = Fin.init y :=
        hΨB_inv w (Fin.init y) hyB
      refine ⟨huB, fun hL ↦ ?_, fun hU ↦ ?_⟩
      · simpa [a', splitLeft_append, hΨy, init_append, append_last] using hyC.2.1 hL
      · simpa [b', splitLeft_append, hΨy, init_append, append_last] using hyC.2.2 hU
  have hVfam_open : ∀ w : Fin p → ℝ, IsOpen {u : Fin (m₀ + 1) → ℝ | Fin.append w u ∈ Vfam} := by
    intro w
    rw [hfib_eq w]
    have hinit_cont : Continuous (Fin.init : (Fin (m₀ + 1) → ℝ) → Fin m₀ → ℝ) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hlast_cont : Continuous (fun u : Fin (m₀ + 1) → ℝ ↦ u (Fin.last m₀)) :=
      continuous_apply (Fin.last m₀)
    have hU0 : IsOpen {u : Fin (m₀ + 1) → ℝ | Fin.append w (Fin.init u) ∈ VfamB} :=
      (hVfamB_open w).preimage hinit_cont
    rw [isOpen_iff_mem_nhds]
    intro u ⟨huB, huL, huU⟩
    have h0 : {u' : Fin (m₀ + 1) → ℝ | Fin.append w (Fin.init u') ∈ VfamB} ∈ 𝓝 u :=
      hU0.mem_nhds huB
    have h1 : {u' : Fin (m₀ + 1) → ℝ |
        hasL = true → a' (Fin.append w (Fin.init u')) < u' (Fin.last m₀)} ∈ 𝓝 u := by
      cases hL : hasL with
      | false => exact Filter.univ_mem' fun _ h ↦ absurd h Bool.false_ne_true
      | true =>
        have hca : ContinuousAt (fun u' ↦ a' (Fin.append w (Fin.init u'))) u :=
          (((ha'_cd hL w).continuousOn (Fin.init u) huB).continuousAt
            ((hVfamB_open w).mem_nhds huB)).comp hinit_cont.continuousAt
        filter_upwards [hca.eventually_lt hlast_cont.continuousAt (huL hL)] with u' hu' _
        exact hu'
    have h2 : {u' : Fin (m₀ + 1) → ℝ |
        hasU = true → u' (Fin.last m₀) < b' (Fin.append w (Fin.init u'))} ∈ 𝓝 u := by
      cases hU : hasU with
      | false => exact Filter.univ_mem' fun _ h ↦ absurd h Bool.false_ne_true
      | true =>
        have hcb : ContinuousAt (fun u' ↦ b' (Fin.append w (Fin.init u'))) u :=
          (((hb'_cd hU w).continuousOn (Fin.init u) huB).continuousAt
            ((hVfamB_open w).mem_nhds huB)).comp hinit_cont.continuousAt
        filter_upwards [hlast_cont.continuousAt.eventually_lt hcb (huU hU)] with u' hu' _
        exact hu'
    filter_upwards [h0, h1, h2] with u' h0' h1' h2'
    exact ⟨h0', h1', h2'⟩
  have hinit_cd : ContDiff ℝ (2 : WithTop ℕ∞) (Fin.init : (Fin (m₀ + 1) → ℝ) → Fin m₀ → ℝ) :=
    contDiff_pi.mpr fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m₀ + 1) ↦ ℝ) i.castSucc).contDiff
  have hlast_cd : ContDiff ℝ (2 : WithTop ℕ∞) (fun u : Fin (m₀ + 1) → ℝ ↦ u (Fin.last m₀)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m₀ + 1) ↦ ℝ) (Fin.last m₀)).contDiff
  have hΨ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
      {u : Fin (m₀ + 1) → ℝ | Fin.append w u ∈ Vfam} := fun w ↦ by
    refine contDiffOn_pi.mpr fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
    · exact hlast_cd.contDiffOn.congr fun u _ ↦ by simp [Ψ, append_last]
    · have hmaps0 : Set.MapsTo (Fin.init : (Fin (m₀ + 1) → ℝ) → Fin m₀ → ℝ)
          {u | Fin.append w u ∈ Vfam} {u | Fin.append w u ∈ VfamB} := by
        intro u hu
        rw [hfib_eq w] at hu
        exact hu.1
      have h1 := (contDiffOn_pi.mp (hΨB_cd w) i).comp hinit_cd.contDiffOn hmaps0
      exact h1.congr fun u _ ↦ by simp [Ψ, init_append]
  have hΨ_in : ∀ w : Fin p → ℝ, ∀ u, Fin.append w u ∈ Vfam →
      Fin.append w (Ψ (Fin.append w u)) ∈ hC ∧
      (CellType.rightSuffix (p := p) (n := n + 1) (.band τB)).openProj
        (Ψ (Fin.append w u)) = u := fun w u hu ↦ by
    have hu' : Fin.append w (Fin.init u) ∈ VfamB ∧
        (hasL = true → a' (Fin.append w (Fin.init u)) < u (Fin.last m₀)) ∧
        (hasU = true → u (Fin.last m₀) < b' (Fin.append w (Fin.init u))) := by
      have hmem : u ∈ {u' : Fin (m₀ + 1) → ℝ | Fin.append w u' ∈ Vfam} := hu
      rw [hfib_eq w] at hmem
      exact hmem
    refine ⟨?_, ?_⟩
    · rw [hC_eq]
      have hinit : Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w
          (Ψ (Fin.append w u))) = Fin.append w (ΨB (Fin.append w (Fin.init u))) := by
        rw [init_append, hΨ_eval, Fin.init_snoc]
      have hlast : Fin.append (m := p) (n := n + 1) w (Ψ (Fin.append w u)) (Fin.last (p + n)) =
          u (Fin.last m₀) := by
        rw [append_last, hΨ_eval, Fin.snoc_last]
      change Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w (Ψ (Fin.append w u))) ∈
          B ∧ _
      rw [hinit, hlast]
      exact ⟨(hΨB_in w (Fin.init u) hu'.1).1,
        fun hL ↦ by simpa [a', splitLeft_append] using hu'.2.1 hL,
        fun hU ↦ by simpa [b', splitLeft_append] using hu'.2.2 hU⟩
    · rw [hΨ_eval]
      change (CellType.band (CellType.rightSuffix (p := p) (n := n) τB)).openProj
        (Fin.snoc (ΨB (Fin.append w (Fin.init u))) (u (Fin.last m₀))) = u
      rw [CellType.openProj_snoc_band, (hΨB_in w (Fin.init u) hu'.1).2, Fin.snoc_init_self]
  have hΨ_inv : ∀ w : Fin p → ℝ, ∀ y : Fin (n + 1) → ℝ, Fin.append w y ∈ hC →
      Ψ (Fin.append w
        ((CellType.rightSuffix (p := p) (n := n + 1) (.band τB)).openProj y)) = y := by
    intro w y hy
    rw [hC_eq] at hy
    have hyB : Fin.append w (Fin.init y) ∈ B := by simpa [init_append] using hy.1
    change Ψ (Fin.append w
        ((CellType.band (CellType.rightSuffix (p := p) (n := n) τB)).openProj y)) = y
    rw [CellType.openProj_band_eq_snoc]
    change Ψ (Fin.append (m := p) (n := m₀ + 1) w
        (Fin.snoc ((CellType.rightSuffix (p := p) (n := n) τB).openProj (Fin.init y))
          (y (Fin.last n)))) = y
    rw [hΨ_eval, Fin.init_snoc, Fin.snoc_last, hΨB_inv w (Fin.init y) hyB, Fin.snoc_init_self]
  have hρ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ ρ (Fin.append w u))
      {u : Fin (m₀ + 1) → ℝ | Fin.append w u ∈ Vfam} := fun w ↦ by
    have hmaps : Set.MapsTo (Fin.init : (Fin (m₀ + 1) → ℝ) → Fin m₀ → ℝ)
        {u | Fin.append w u ∈ Vfam} {u | Fin.append w u ∈ VfamB} := by
      intro u hu; rw [hfib_eq w] at hu; exact hu.1
    have h1 : ContDiffOn ℝ 2 (fun u ↦ ρB (Fin.append w (Fin.init u)))
        {u | Fin.append w u ∈ Vfam} := (hρB_cd w).comp hinit_cd.contDiffOn hmaps
    have h2 : ContDiffOn ℝ 2 (fun u : Fin (m₀ + 1) → ℝ ↦ (u (Fin.last m₀)) ^ 2)
        {u | Fin.append w u ∈ Vfam} := hlast_cd.contDiffOn.pow 2
    have h3 : ContDiffOn ℝ 2 (fun u : Fin (m₀ + 1) → ℝ ↦
        if hasL = true then (u (Fin.last m₀) - a' (Fin.append w (Fin.init u)))⁻¹ else 0)
        {u | Fin.append w u ∈ Vfam} := by
      cases hL : hasL with
      | false => simpa using contDiffOn_const
      | true =>
        simp only [↓reduceIte]
        refine (hlast_cd.contDiffOn.sub ((ha'_cd hL w).comp hinit_cd.contDiffOn hmaps)).inv
          fun u hu ↦ ?_
        rw [hfib_eq w] at hu
        exact sub_ne_zero.mpr (hu.2.1 hL).ne'
    have h4 : ContDiffOn ℝ 2 (fun u : Fin (m₀ + 1) → ℝ ↦
        if hasU = true then (b' (Fin.append w (Fin.init u)) - u (Fin.last m₀))⁻¹ else 0)
        {u | Fin.append w u ∈ Vfam} := by
      cases hU : hasU with
      | false => simpa using contDiffOn_const
      | true =>
        simp only [↓reduceIte]
        refine (((hb'_cd hU w).comp hinit_cd.contDiffOn hmaps).sub hlast_cd.contDiffOn).inv
          fun u hu ↦ ?_
        rw [hfib_eq w] at hu
        exact sub_ne_zero.mpr (hu.2.2 hU).ne'
    exact (((h1.add h2).add h3).add h4).congr fun u _ ↦ by
      simp only [ρ, init_append, append_last]
  have hρ_comp : ∀ w : Fin p → ℝ, ∀ (v : Fin (m₀ + 1) → ℝ) (M : ℝ),
      IsCompact {u : Fin (m₀ + 1) → ℝ | Fin.append w u ∈ Vfam ∧
        ρ (Fin.append w u) + ∑ i : Fin (m₀ + 1), v i * u i ≤ M} := fun w v M ↦ by
    have hc := isCompact_sublevel_band (hVfamB_open w) (hρB_cd w).continuousOn (hρB_comp w)
      hasL hasU (fun u ↦ a' (Fin.append w u)) (fun u ↦ b' (Fin.append w u))
      (fun hL ↦ (ha'_cd hL w).continuousOn) (fun hU ↦ (hb'_cd hU w).continuousOn) v M
    have hEq : {u : Fin (m₀ + 1) → ℝ | Fin.append w u ∈ Vfam ∧
        ρ (Fin.append w u) + ∑ i : Fin (m₀ + 1), v i * u i ≤ M} =
        {z : Fin (m₀ + 1) → ℝ | (Fin.init z ∈ {u | Fin.append w u ∈ VfamB} ∧
          (hasL = true → a' (Fin.append w (Fin.init z)) < z (Fin.last m₀)) ∧
          (hasU = true → z (Fin.last m₀) < b' (Fin.append w (Fin.init z)))) ∧
          (ρB (Fin.append w (Fin.init z)) + (z (Fin.last m₀)) ^ 2 +
            (if hasL = true then (z (Fin.last m₀) - a' (Fin.append w (Fin.init z)))⁻¹ else 0) +
            (if hasU = true then (b' (Fin.append w (Fin.init z)) - z (Fin.last m₀))⁻¹ else 0)) +
            ∑ i : Fin (m₀ + 1), v i * z i ≤ M} := by
      ext u
      have hmem : Fin.append w u ∈ Vfam ↔
          Fin.append w (Fin.init u) ∈ VfamB ∧
            (hasL = true → a' (Fin.append w (Fin.init u)) < u (Fin.last m₀)) ∧
            (hasU = true → u (Fin.last m₀) < b' (Fin.append w (Fin.init u))) :=
        Set.ext_iff.mp (hfib_eq w) u
      simp only [mem_ofPred_eq, hmem, ρ, init_append, append_last]
      exact Iff.rfl
    rw [hEq]
    exact hc
  exact ⟨Vfam, Ψ, ρ, hVfam_def, hΨ_def, hρ_def, hVfam_eq, hVfam_open, hΨ_cd, hΨ_in, hΨ_inv,
    hρ_cd, hρ_comp⟩

/-- **Uniform `C²` Fiber Parametrization and Proper Exhaustion**: for any `C²` cell
`C ⊆ Fin (p + n) → ℝ` of type `τ`, letting `m = τ.rightSuffix.dim`, there exist a `D`-definable
parameterized open domain `Vfam ⊆ Fin (p + m) → ℝ`, a `D`-definable fiber parametrization
`Ψ(w, u)` (`C²` in `u`, inverting `τ.rightSuffix.openProj` on `C_w`), and a `D`-definable proper
exhaustion `ρ(w, u)` (`C²` in `u`) such that `{u ∈ V_w | ρ(w, u) + ⟨v, u⟩ ≤ M}` is compact for
every `w`, `v`, and `M`. -/
theorem IsSmoothCell.exists_fiber_param_and_proper {D : OMinimalStructure} {p n : ℕ}
    {τ : CellType (p + n)} {C : Set (Fin (p + n) → ℝ)} (hC : D.IsSmoothCell 2 τ C) :
    let m := (CellType.rightSuffix (p := p) (n := n) τ).dim
    ∃ (Vfam : Set (Fin (p + m) → ℝ)) (Ψ : (Fin (p + m) → ℝ) → Fin n → ℝ)
      (ρ : (Fin (p + m) → ℝ) → ℝ),
      D.IsDefinable Vfam ∧
      D.IsDefinableMap Vfam Ψ ∧
      D.IsDefinableFun Vfam ρ ∧
      (∀ w : Fin p → ℝ, {u : Fin m → ℝ | Fin.append w u ∈ Vfam} =
        (CellType.rightSuffix (p := p) (n := n) τ).openProj ''
          {y : Fin n → ℝ | Fin.append w y ∈ C}) ∧
      (∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
        {u : Fin m → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ∀ u, Fin.append w u ∈ Vfam →
        Fin.append w (Ψ (Fin.append w u)) ∈ C ∧
        (CellType.rightSuffix (p := p) (n := n) τ).openProj (Ψ (Fin.append w u)) = u) ∧
      (∀ w : Fin p → ℝ, ∀ y : Fin n → ℝ, Fin.append w y ∈ C →
        Ψ (Fin.append w ((CellType.rightSuffix (p := p) (n := n) τ).openProj y)) = y) ∧
      (∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ ρ (Fin.append w u))
        {u : Fin m → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ∀ (v : Fin m → ℝ) (M : ℝ),
        IsCompact {u : Fin m → ℝ | Fin.append w u ∈ Vfam ∧
          ρ (Fin.append w u) + ∑ i : Fin m, v i * u i ≤ M}) := by
  induction n with
  | zero =>
    change ∃ (Vfam : Set (Fin (p + 0) → ℝ)) (Ψ : (Fin (p + 0) → ℝ) → Fin 0 → ℝ)
      (ρ : (Fin (p + 0) → ℝ) → ℝ),
      D.IsDefinable Vfam ∧ D.IsDefinableMap Vfam Ψ ∧ D.IsDefinableFun Vfam ρ ∧
      (∀ w : Fin p → ℝ, {u : Fin 0 → ℝ | Fin.append w u ∈ Vfam} =
        CellType.nil.openProj '' {y : Fin 0 → ℝ | Fin.append w y ∈ C}) ∧
      (∀ w : Fin p → ℝ, IsOpen {u : Fin 0 → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
        {u : Fin 0 → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ∀ u : Fin 0 → ℝ, Fin.append w u ∈ Vfam →
        Fin.append w (Ψ (Fin.append w u)) ∈ C ∧ CellType.nil.openProj (Ψ (Fin.append w u)) = u) ∧
      (∀ w : Fin p → ℝ, ∀ y : Fin 0 → ℝ, Fin.append w y ∈ C →
        Ψ (Fin.append w (CellType.nil.openProj y)) = y) ∧
      (∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ ρ (Fin.append w u))
        {u : Fin 0 → ℝ | Fin.append w u ∈ Vfam}) ∧
      (∀ w : Fin p → ℝ, ∀ (v : Fin 0 → ℝ) (M : ℝ),
        IsCompact {u : Fin 0 → ℝ | Fin.append w u ∈ Vfam ∧
          ρ (Fin.append w u) + ∑ i : Fin 0, v i * u i ≤ M})
    have h0eq : ∀ (w : Fin p → ℝ) (u : Fin 0 → ℝ), Fin.append w u = w := fun w u ↦ by
      ext i
      change Fin.append w u (Fin.castAdd 0 i) = w i
      exact Fin.append_left w u i
    refine ⟨C, fun _ ↦ Fin.elim0, fun _ ↦ 0, hC.isDefinable,
      ⟨hC.isDefinable, fun i ↦ Fin.elim0 i⟩, IsDefinableFun.const hC.isDefinable 0,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w; ext u
      constructor
      · intro hu
        refine ⟨Fin.elim0, ?_, funext fun i ↦ Fin.elim0 i⟩
        simpa only [mem_ofPred_eq, h0eq] using hu
      · rintro ⟨y, hy, _⟩
        simpa only [mem_ofPred_eq, h0eq] using hy
    · intro w
      by_cases hw : w ∈ C
      · have hEq : {u : Fin 0 → ℝ | Fin.append w u ∈ C} = Set.univ := by
          ext u; simp only [mem_ofPred_eq, h0eq, mem_univ, iff_true]; exact hw
        rw [hEq]; exact isOpen_univ
      · have hEq : {u : Fin 0 → ℝ | Fin.append w u ∈ C} = ∅ := by
          ext u; simp only [mem_ofPred_eq, h0eq, mem_empty_iff_false, iff_false]; exact hw
        rw [hEq]; exact isOpen_empty
    · intro _; exact contDiffOn_const
    · intro w u hu
      have h0 : Fin.append w (Fin.elim0 : Fin 0 → ℝ) = Fin.append w u :=
        congrArg (Fin.append w) (Subsingleton.elim _ _)
      exact ⟨h0.symm ▸ hu, funext fun i ↦ Fin.elim0 i⟩
    · intro _ y _; exact funext fun i ↦ Fin.elim0 i
    · intro _; exact contDiffOn_const
    · intro w v M
      exact (Set.toFinite _).isCompact
  | succ n ih =>
    cases hC with
    | @graph _ τB B f hB hf =>
      obtain ⟨VfamB, ΨB, ρB, hVdef, hΨdef, hρdef, hVeq, hVopen, hΨcd, hΨin, hΨinv,
        hρcd, hρcomp⟩ := ih hB
      let m := (CellType.rightSuffix (p := p) (n := n) τB).dim
      have hmapsB : ∀ z ∈ VfamB, Fin.append (splitLeft (p := p) (n := m) z) (ΨB z) ∈ B :=
        fun z hz ↦ by
          have hzw : Fin.append (splitLeft (p := p) (n := m) z)
              (splitRight (p := p) (n := m) z) = z := append_splitLeft_splitRight z
          have hz' : Fin.append (splitLeft (p := p) (n := m) z)
              (splitRight (p := p) (n := m) z) ∈ VfamB := by rwa [hzw]
          simpa [hzw] using (hΨin (splitLeft (p := p) (n := m) z)
            (splitRight (p := p) (n := m) z) hz').1
      let f' : (Fin (p + m) → ℝ) → ℝ := fun z ↦
        f (Fin.append (splitLeft (p := p) (n := m) z) (ΨB z))
      have hf'_def : D.IsDefinableFun VfamB f' :=
        isDefinableFun_comp_fiberParam hf.1 hΨdef hmapsB
      let Ψ : (Fin (p + m) → ℝ) → Fin (n + 1) → ℝ := fun z ↦ Fin.snoc (ΨB z) (f' z)
      have hΨ_def : D.IsDefinableMap VfamB Ψ := by
        refine ⟨hVdef, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
        · exact hf'_def.congr fun z _ ↦ (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).symm
        · exact (hΨdef.2 i).congr fun z _ ↦ (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i).symm
      refine ⟨VfamB, Ψ, ρB, hVdef, hΨ_def, hρdef, ?_, hVopen, ?_, ?_, ?_, hρcd, hρcomp⟩
      · intro w; ext u
        have hmem_iff : u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ VfamB} ↔
            u ∈ (CellType.rightSuffix (p := p) (n := n) τB).openProj ''
              {y : Fin n → ℝ | Fin.append w y ∈ B} := by rw [hVeq w]
        change u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ VfamB} ↔ _
        rw [hmem_iff]
        constructor
        · rintro ⟨y, hyB, rfl⟩
          refine ⟨Fin.snoc y (f (Fin.append w y)), ?_, ?_⟩
          · change Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w
                (Fin.snoc y (f (Fin.append w y)))) ∈ B ∧
              Fin.append (m := p) (n := n + 1) w (Fin.snoc y (f (Fin.append w y)))
                (Fin.last (p + n)) =
                f (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w
                  (Fin.snoc y (f (Fin.append w y)))))
            rw [init_append, append_last, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hyB, rfl⟩
          · exact CellType.openProj_snoc_graph _ y _
        · rintro ⟨y, hyC, rfl⟩
          have hyB : Fin.append w (Fin.init y) ∈ B := by
            have h1 := hyC.1
            rwa [init_append] at h1
          exact ⟨Fin.init y, hyB, (CellType.openProj_graph_eq_init _ y).symm⟩
      · intro w
        refine contDiffOn_pi.mpr fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
        · refine (contDiffOn_fiber_cellFun hf hVeq hΨin w).congr fun u _ ↦ ?_
          change Fin.snoc (α := fun _ ↦ ℝ) (ΨB (Fin.append w u)) (f' (Fin.append w u))
            (Fin.last n) = f (Fin.append w (ΨB (Fin.append w u)))
          rw [Fin.snoc_last]
          exact congrArg f (congrArg (fun x ↦ Fin.append x (ΨB (Fin.append w u)))
            (splitLeft_append w u))
        · refine (contDiffOn_pi.mp (hΨcd w) i).congr fun u _ ↦ ?_
          change Fin.snoc (α := fun _ ↦ ℝ) (ΨB (Fin.append w u)) (f' (Fin.append w u))
            i.castSucc = ΨB (Fin.append w u) i
          exact Fin.snoc_castSucc _ _ i
      · intro w u hu
        refine ⟨?_, ?_⟩
        · change Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w
              (Ψ (Fin.append w u))) ∈ B ∧
            Fin.append (m := p) (n := n + 1) w (Ψ (Fin.append w u)) (Fin.last (p + n)) =
              f (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w (Ψ (Fin.append w u))))
          rw [init_append, append_last]
          simp only [Ψ, Fin.init_snoc, Fin.snoc_last, f']
          exact ⟨(hΨin w u hu).1, congrArg f
            (congrArg (fun x ↦ Fin.append x (ΨB (Fin.append w u))) (splitLeft_append w u))⟩
        · exact (CellType.openProj_snoc_graph _ _ _).trans (hΨin w u hu).2
      · intro w y hyC
        have hyB : Fin.append w (Fin.init y) ∈ B := by
          have h1 := hyC.1
          rwa [init_append] at h1
        have hylast : y (Fin.last n) = f (Fin.append w (Fin.init y)) := by
          have h2 : Fin.append (m := p) (n := n + 1) w y (Fin.last (p + n)) =
              f (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w y)) := hyC.2
          rwa [init_append, append_last] at h2
        change Fin.snoc (ΨB (Fin.append w
            ((CellType.graph (CellType.rightSuffix (p := p) (n := n) τB)).openProj y)))
          (f' (Fin.append w
            ((CellType.graph (CellType.rightSuffix (p := p) (n := n) τB)).openProj y))) = y
        rw [CellType.openProj_graph_eq_init, hΨinv w (Fin.init y) hyB]
        simp only [f', splitLeft_append, hΨinv w (Fin.init y) hyB, ← hylast, Fin.snoc_init_self]
    | @bandOpen _ τB B hB =>
      obtain ⟨VfamB, ΨB, ρB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih hB
      exact fiber_param_and_proper_band_step hB false false (fun _ ↦ 0) (fun _ ↦ 0)
        (fun h ↦ absurd h Bool.false_ne_true) (fun h ↦ absurd h Bool.false_ne_true)
        _ (by ext z; change Fin.init z ∈ B ↔ Fin.init z ∈ B ∧ _ ∧ _; simp)
        VfamB ΨB ρB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    | @bandLower _ τB B f hB hf =>
      obtain ⟨VfamB, ΨB, ρB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih hB
      exact fiber_param_and_proper_band_step hB true false f (fun _ ↦ 0)
        (fun _ ↦ hf) (fun h ↦ absurd h Bool.false_ne_true)
        _ (by ext z; change (Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last (p + n))) ↔
          (Fin.init z ∈ B ∧ (true = true → f (Fin.init z) < z (Fin.last (p + n))) ∧
            (false = true → _)); simp)
        VfamB ΨB ρB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    | @bandUpper _ τB B g hB hg =>
      obtain ⟨VfamB, ΨB, ρB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih hB
      exact fiber_param_and_proper_band_step hB false true (fun _ ↦ 0) g
        (fun h ↦ absurd h Bool.false_ne_true) (fun _ ↦ hg)
        _ (by ext z; change (Fin.init z ∈ B ∧ z (Fin.last (p + n)) < g (Fin.init z)) ↔
          (Fin.init z ∈ B ∧ (false = true → _) ∧
            (true = true → z (Fin.last (p + n)) < g (Fin.init z))); simp)
        VfamB ΨB ρB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    | @bandBounded _ τB B f g hB hf hg _ =>
      obtain ⟨VfamB, ΨB, ρB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih hB
      exact fiber_param_and_proper_band_step hB true true f g
        (fun _ ↦ hf) (fun _ ↦ hg)
        _ (by ext z; change (Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last (p + n)) ∧
            z (Fin.last (p + n)) < g (Fin.init z)) ↔
          (Fin.init z ∈ B ∧ (true = true → f (Fin.init z) < z (Fin.last (p + n))) ∧
            (true = true → z (Fin.last (p + n)) < g (Fin.init z))); simp)
        VfamB ΨB ρB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- A continuous function on `V` whose sublevel sets `{u ∈ V | h u ≤ M}` are compact attains its
global minimum on every nonempty relatively closed subset `Z ⊆ V`. -/
theorem exists_isMinOn_of_compact_sublevel {m : ℕ} {V Z : Set (Fin m → ℝ)}
    {h : (Fin m → ℝ) → ℝ} (hZsub : Z ⊆ V) (hZne : Z.Nonempty)
    (hZcl : IsClosed (((↑) : V → Fin m → ℝ) ⁻¹' Z))
    (hh_cont : ContinuousOn h V)
    (hcomp : ∀ M : ℝ, IsCompact {u ∈ V | h u ≤ M}) :
    ∃ u₀ ∈ Z, IsMinOn h Z u₀ := by
  obtain ⟨u₁, hu₁Z⟩ := hZne
  let K : Set (Fin m → ℝ) := {u ∈ V | h u ≤ h u₁}
  have hK_comp : IsCompact K := hcomp (h u₁)
  have hZK_ne : (Z ∩ K).Nonempty := ⟨u₁, hu₁Z, hZsub hu₁Z, le_rfl⟩
  have hZK_comp : IsCompact (Z ∩ K) := by
    obtain ⟨F, hFcl, hZF⟩ := isClosed_induced_iff.mp hZcl
    have hEq : Z ∩ K = F ∩ K := by
      ext u
      constructor
      · rintro ⟨huZ, huK⟩
        have hmem : (⟨u, huK.1⟩ : V) ∈ ((↑) : V → Fin m → ℝ) ⁻¹' Z := huZ
        rw [← hZF] at hmem
        exact ⟨hmem, huK⟩
      · rintro ⟨huF, huK⟩
        have hmem : (⟨u, huK.1⟩ : V) ∈ ((↑) : V → Fin m → ℝ) ⁻¹' F := huF
        rw [hZF] at hmem
        exact ⟨hmem, huK⟩
    rw [hEq]
    exact hK_comp.inter_left hFcl
  obtain ⟨u₀, hu₀ZK, hu₀min⟩ :=
    hZK_comp.exists_isMinOn hZK_ne (hh_cont.mono fun _ hu ↦ hu.2.1)
  refine ⟨u₀, hu₀ZK.1, fun u huZ ↦ ?_⟩
  by_cases hle : h u ≤ h u₁
  · exact hu₀min ⟨huZ, hZsub huZ, hle⟩
  · push Not at hle
    exact (hu₀min ⟨hu₁Z, hZsub hu₁Z, le_rfl⟩).trans hle.le

end OMinimalStructure

end Real
