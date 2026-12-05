/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.Topology.Baire.Lemmas

import PaperLib.Dynamics.Ergodic.HopfDecomposition
import PaperLib.Dynamics.Ergodic.RankOne.Kakutani
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Group.Measure

/-!
# Infinite $\sigma$-Finite Kakutani Towers with Finite-Measure Levels

This module strengthens the infinite $\sigma$-finite Kakutani tower construction
(`PaperLib.Dynamics.Ergodic.RankOne.Kakutani`) by ensuring that every tower base `B h` (and
hence every rung `(T : X → X)^[i] '' B h` for `0 ≤ i ≤ h`) has finite `μ`-measure
(`MeasureTheory.exists_kakutani_tower_disjoint_top_finite_base`), together with concrete
`(ℝ, volume)` witnesses.

## Main declarations

- `MeasureTheory.exists_kakutani_tower_disjoint_top_finite_base`,
  `MeasureTheory.exists_kakutani_tower_disjoint_top_finite_base_add_one_real`,
  `MeasureTheory.not_exists_kakutani_tower_finite_base_id_real`.
-/

public section

open Set Filter Function
open scoped ENNReal symmDiff

namespace MeasureTheory

/-! ### 1. Orbit, Induced-Map, and Sparse-Grid Helpers -/

section FiniteBaseKakutaniTower

private lemma measurableEmbedding_iterate {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : MeasurableEmbedding f) : ∀ n : ℕ, MeasurableEmbedding (f^[n])
  | 0 => MeasurableEmbedding.id
  | n + 1 => (measurableEmbedding_iterate hf n).comp hf

private lemma equiv_iterate_symm_apply {X : Type*} (e : X ≃ X) (n : ℕ) (x : X) :
    (e : X → X)^[n] ((e.symm : X → X)^[n] x) = x := by
  induction n generalizing x with | zero => rfl | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply, ih (e.symm x), e.apply_symm_apply]

private lemma equiv_symm_iterate_apply {X : Type*} (e : X ≃ X) (n : ℕ) (x : X) :
    (e.symm : X → X)^[n] ((e : X → X)^[n] x) = x := equiv_iterate_symm_apply e.symm n x

private lemma measurableEquiv_iterate_image_null {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) (n : ℕ) {S : Set X} (hS : MeasurableSet S)
    (hS0 : μ S = 0) : μ ((e : X → X)^[n] '' S) = 0 := by
  have himg : (e : X → X)^[n] '' S = (e.symm : X → X)^[n] ⁻¹' S := by
    ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_,
      fun hx ↦ ⟨(e.symm : X → X)^[n] x, hx, equiv_iterate_symm_apply e.toEquiv n x⟩⟩
    rw [mem_preimage, ← hyx]; exact (equiv_symm_iterate_apply e.toEquiv n y).symm ▸ hy
  rw [himg, ((he.symm e).iterate n).measure_preimage hS.nullMeasurableSet, hS0]

private lemma zpow_preimage_eq_of_preimage_eq {X : Type*} (e : X ≃ X) {S : Set X}
    (hS : e ⁻¹' S = S) (n : ℤ) : ((e ^ n : Equiv.Perm X) : X → X) ⁻¹' S = S := by
  have hsymm : e.symm ⁻¹' S = S := by
    ext x; rw [mem_preimage]; simpa [mem_preimage] using (Set.ext_iff.mp hS (e.symm x)).symm
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    ext x; rw [mem_preimage, zpow_add, zpow_one, Equiv.Perm.mul_apply, ← mem_preimage, ih]
    simpa [mem_preimage] using Set.ext_iff.mp hS x
  | pred k ih =>
    ext x; rw [mem_preimage, sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      ← mem_preimage, ih]
    simpa [mem_preimage] using Set.ext_iff.mp hsymm x

private lemma orbitSaturation_subset_of_preimage_eq {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    {S C : Set X} (hSC : S ⊆ C) (hC : e ⁻¹' C = C) : orbitSaturation e S ⊆ C := by
  intro u hu; rw [orbitSaturation_eq_iUnion_zpow] at hu
  rcases mem_iUnion.mp hu with ⟨n, v, hv, rfl⟩
  rw [← mem_preimage, zpow_preimage_eq_of_preimage_eq e.toEquiv hC n]; exact hSC hv

private lemma firstReturnTime_sdiff_ne_top {X : Type*} (e : X ≃ X) {G N : Set X}
    (hN : e ⁻¹' N = N) {x : X} (hxN : x ∉ N)
    (hRet : ∃ n : ℕ, 1 ≤ n ∧ (e : X → X)^[n] x ∈ G) : firstReturnTime e (G \ N) x ≠ ⊤ := by
  obtain ⟨n, hn1, hnG⟩ := hRet
  refine firstReturnTime_ne_top_iff.mpr ⟨n, hn1, hnG, fun hnN ↦ hxN ?_⟩
  have hpre := zpow_preimage_eq_of_preimage_eq e hN n
  rw [zpow_natCast, Equiv.Perm.coe_pow] at hpre; exact hpre ▸ hnN

private lemma measure_eq_zero_of_forall_iterate_notMem {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hNoFinInv : ∀ I : Set X, MeasurableSet I → μ I < ⊤ → T ⁻¹' I = I → μ I = 0)
    {G : Set X} (hG : MeasurableSet G) (hGc : μ Gᶜ < ⊤) :
    μ {x : X | ∀ n : ℕ, 1 ≤ n → (T : X → X)^[n] x ∉ G} = 0 := by
  let E₀ : Set X := {x : X | ∀ n : ℕ, (T : X → X)^[n] x ∉ G}
  have hE₀_meas : MeasurableSet E₀ := by
    rw [show E₀ = ⋂ n : ℕ, (T : X → X)^[n] ⁻¹' Gᶜ from by ext x; simp [E₀]]
    exact MeasurableSet.iInter fun n ↦ (T.measurable.iterate n) hG.compl
  have hE₀_lt : μ E₀ < ⊤ := (measure_mono fun x hx ↦ by simpa using hx 0).trans_lt hGc
  let I : Set X := ⋃ k : ℕ, (T : X → X)^[k] ⁻¹' E₀
  have hI_meas : MeasurableSet I := MeasurableSet.iUnion fun k ↦ (T.measurable.iterate k) hE₀_meas
  have hI_inv : T ⁻¹' I = I := by
    ext x; simp only [I, mem_preimage, mem_iUnion, E₀, mem_ofPred_eq]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, fun n ↦ by simpa only [iterate_succ_apply] using hk n⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, fun n ↦ ?_⟩⟩
    have h1 := hk (n + 1); rw [← iterate_add_apply] at h1
    rw [← iterate_add_apply (T : X → X) n k (T x), ← iterate_succ_apply (T : X → X) (n + k) x,
      show (n + k).succ = n + 1 + k by omega]; exact h1
  have hI_mono : Monotone fun k : ℕ ↦ (T : X → X)^[k] ⁻¹' E₀ := fun j k hjk x hx n ↦ by
    rw [← Nat.add_sub_of_le hjk, add_comm j (k - j), iterate_add_apply, ← iterate_add_apply]
    exact hx (n + (k - j))
  have hI_meas_eq : μ I = μ E₀ := by
    have htend := tendsto_measure_iUnion_atTop (μ := μ) hI_mono
    rw [show (⇑μ ∘ fun k : ℕ ↦ (T : X → X)^[k] ⁻¹' E₀) = fun _ ↦ μ E₀ from
      funext fun k ↦ (hT.iterate k).measure_preimage hE₀_meas.nullMeasurableSet] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hE₀_zero : μ E₀ = 0 :=
    hI_meas_eq.symm.trans (hNoFinInv I hI_meas (hI_meas_eq ▸ hE₀_lt) hI_inv)
  have hpre_eq : {x : X | ∀ n : ℕ, 1 ≤ n → (T : X → X)^[n] x ∉ G} = T ⁻¹' E₀ := by
    ext x; simp only [E₀, mem_ofPred_eq, mem_preimage]
    refine ⟨fun h n ↦ by simpa only [← iterate_succ_apply] using h (n + 1) (Nat.succ_pos n),
      fun h n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa only [iterate_succ_apply] using h k
  rw [hpre_eq, hT.measure_preimage hE₀_meas.nullMeasurableSet, hE₀_zero]

private lemma measure_eq_zero_of_forall_symm_iterate_notMem {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hNoFinInv : ∀ I : Set X, MeasurableSet I → μ I < ⊤ → T ⁻¹' I = I → μ I = 0)
    {G : Set X} (hG : MeasurableSet G) (hGc : μ Gᶜ < ⊤) :
    μ {x : X | ∀ n : ℕ, 1 ≤ n → (T.symm : X → X)^[n] x ∉ G} = 0 :=
  measure_eq_zero_of_forall_iterate_notMem T.symm (hT.symm T) (fun I hI hIlt hIinv ↦
    hNoFinInv I hI hIlt (by ext x; simpa using (Set.ext_iff.mp hIinv (T x)).symm)) hG hGc

private lemma firstReturnTime_symm_of_firstReturnTime_eq {X : Type*} (e : X ≃ X) {S : Set X}
    {x : X} (hx : x ∈ S) {r : ℕ} (hret : firstReturnTime e S x = (r : ℕ∞)) :
    firstReturnTime e.symm S ((e : X → X)^[r] x) = (r : ℕ∞) := by
  obtain ⟨hr1, _, hmin⟩ := firstReturnTime_eq_nat_iff.mp hret
  refine firstReturnTime_eq_nat_iff.mpr ⟨hr1, by simpa [equiv_symm_iterate_apply] using hx,
    fun m hm1 hmr hmem ↦ ?_⟩
  rw [(Nat.add_sub_of_le hmr.le).symm, iterate_add_apply, equiv_symm_iterate_apply] at hmem
  exact hmin (r - m) (by omega) (by omega) hmem

private lemma induced_leftInverse {X : Type*} (e : X ≃ X) {G₀ : Set X} [DecidablePred (· ∈ G₀)]
    (hRet : ∀ x ∈ G₀, firstReturnTime e G₀ x ≠ ⊤) :
    LeftInverse (G₀.piecewise (inducedMap e.symm G₀) id)
      (G₀.piecewise (inducedMap e G₀) id) := by
  intro x; by_cases hx : x ∈ G₀
  · rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ (mapsTo_inducedMap e G₀ hx)]
    have hne := hRet x hx
    cases hret : firstReturnTime e G₀ x using ENat.recTopCoe with
    | top => exact (hne hret).elim
    | coe r =>
      rw [inducedMap_of_firstReturnTime_eq_nat hret, inducedMap_of_firstReturnTime_eq_nat
        (firstReturnTime_symm_of_firstReturnTime_eq e hx hret)]
      exact equiv_symm_iterate_apply e r x
  · rw [piecewise_eq_of_notMem _ _ _ hx, id_eq, piecewise_eq_of_notMem _ _ _ hx, id_eq]

private lemma kakutaniTower_subset_of_fwd_bwd_return {X : Type*} (e : X ≃ X) (S : Set X) :
    (⋃ n : ℕ, (e : X → X)^[n + 1] ⁻¹' S) ∩ (⋃ m : ℕ, (e.symm : X → X)^[m + 1] ⁻¹' S) ⊆
      ⋃ p : Σ l : ℕ, Fin l, (e : X → X)^[p.2.1] '' returnTimeSlice e S p.1 := by
  classical
  rintro z ⟨hz_fwd, hz_bwd⟩
  rcases mem_iUnion.mp hz_fwd with ⟨n, hn⟩; rcases mem_iUnion.mp hz_bwd with ⟨m, hm⟩
  by_cases hzS : z ∈ S
  · have hne : firstReturnTime e S z ≠ ⊤ :=
      firstReturnTime_ne_top_iff.mpr ⟨n + 1, Nat.succ_pos n, hn⟩
    cases hret : firstReturnTime e S z using ENat.recTopCoe with
    | top => exact (hne hret).elim
    | coe l =>
      exact mem_iUnion.mpr ⟨⟨l, ⟨0, (firstReturnTime_eq_nat_iff.mp hret).1⟩⟩, z, ⟨hzS, hret⟩, rfl⟩
  · have hex_m : ∃ k : ℕ, (e.symm : X → X)^[k + 1] z ∈ S := ⟨m, hm⟩
    have hex_n : ∃ k : ℕ, (e : X → X)^[k + 1] z ∈ S := ⟨n, hn⟩
    let m₀ := Nat.find hex_m; let n₀ := Nat.find hex_n
    let x := (e.symm : X → X)^[m₀ + 1] z; let L := (m₀ + 1) + (n₀ + 1)
    have hret : firstReturnTime e S x = (L : ℕ∞) := by
      refine firstReturnTime_eq_nat_iff.mpr ⟨by omega, ?_, fun j hj1 hjL hmem ↦ ?_⟩
      · have hL : L = (n₀ + 1) + (m₀ + 1) := by dsimp only [L]; omega
        rw [hL, iterate_add_apply, equiv_iterate_symm_apply]; exact Nat.find_spec hex_n
      · dsimp only [x] at hmem
        rcases lt_trichotomy j (m₀ + 1) with hj_lt | rfl | hj_gt
        · have hm0 : m₀ + 1 = j + ((m₀ - j) + 1) := by dsimp only [m₀]; omega
          rw [hm0, iterate_add_apply (e.symm : X → X) j _, equiv_iterate_symm_apply e j _] at hmem
          exact Nat.find_min hex_m (by dsimp only [m₀]; omega) hmem
        · rw [equiv_iterate_symm_apply e (m₀ + 1) z] at hmem; exact hzS hmem
        · have hj' : j = ((j - (m₀ + 2)) + 1) + (m₀ + 1) := by dsimp only [m₀]; omega
          rw [hj', iterate_add_apply (e : X → X) ((j - (m₀ + 2)) + 1) _,
            equiv_iterate_symm_apply e (m₀ + 1) z] at hmem
          exact Nat.find_min hex_n (by dsimp only [L, m₀, n₀] at hjL ⊢; omega) hmem
    exact mem_iUnion.mpr ⟨⟨L, ⟨m₀ + 1, by dsimp only [L]; omega⟩⟩, x, ⟨Nat.find_spec hex_m, hret⟩,
      equiv_iterate_symm_apply e (m₀ + 1) z⟩

private lemma conservative_measure_compl_orbitSweep_of_compl_orbitSaturation
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (e : X ≃ᵐ X)
    (he : MeasurePreserving e μ μ) (hCons : Conservative e μ) {S : Set X} (hSm : MeasurableSet S)
    (hSat : μ (Set.univ \ orbitSaturation e S) = 0) :
    μ (Set.univ \ ⋃ n : ℕ, (e : X → X)^[n + 1] ⁻¹' S) = 0 := by
  let N_rec : Set X := S ∩ (⋂ k : ℕ, ⋃ m : ℕ, ⋃ (_ : k ≤ m), (e : X → X)^[m] ⁻¹' S)ᶜ
  have hN_meas : MeasurableSet N_rec := hSm.inter (MeasurableSet.iInter fun k ↦
    MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ (e.measurable.iterate m) hSm).compl
  have hN_zero : μ N_rec = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hCons.ae_mem_imp_frequently_image_mem hSm.nullMeasurableSet] with y hy hyN
    exact hyN.2 (mem_iInter.mpr fun k ↦ by
      obtain ⟨m', hkm', hm'⟩ := frequently_atTop.mp (hy hyN.1) k
      exact mem_iUnion.mpr ⟨m', mem_iUnion.mpr ⟨hkm', hm'⟩⟩)
  have hdiff_sub : orbitSaturation e S \ (⋃ n : ℕ, (e : X → X)^[n + 1] ⁻¹' S) ⊆
      ⋃ k : ℕ, (e.symm : X → X)^[k] ⁻¹' N_rec := by
    intro z ⟨hz_sat, hz_not⟩
    have hnot_fwd : ∀ n : ℕ, (e : X → X)^[n + 1] z ∉ S := fun n hn ↦ hz_not (mem_iUnion.mpr ⟨n, hn⟩)
    rcases mem_orbitSaturation_iff.mp hz_sat with ⟨k, hk⟩ | ⟨k, hk⟩
    · cases k with
      | zero =>
        refine mem_iUnion.mpr ⟨0, hk, fun hfreq ↦ ?_⟩
        obtain ⟨m, hm1, hmS⟩ := mem_iUnion₂.mp (mem_iInter.mp hfreq 1)
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm1; exact hnot_fwd n hmS
      | succ n => exact (hnot_fwd n hk).elim
    · refine mem_iUnion.mpr ⟨k, hk, fun hfreq ↦ ?_⟩
      obtain ⟨m, hkm, hmS⟩ := mem_iUnion₂.mp (mem_iInter.mp hfreq (k + 1))
      change (e.toEquiv : X → X)^[m] ((e.toEquiv.symm : X → X)^[k] z) ∈ S at hmS
      have hm_eq : m = ((m - (k + 1)) + 1) + k := by omega
      rw [hm_eq, iterate_add_apply, equiv_iterate_symm_apply e.toEquiv k z] at hmS
      exact hnot_fwd (m - (k + 1)) hmS
  have hdiff_zero : μ (orbitSaturation e S \ ⋃ n : ℕ, (e : X → X)^[n + 1] ⁻¹' S) = 0 :=
    measure_mono_null hdiff_sub (measure_iUnion_null fun k ↦ by
      rw [((he.symm e).iterate k).measure_preimage hN_meas.nullMeasurableSet, hN_zero])
  exact measure_mono_null (fun x hx ↦
    (em (x ∈ orbitSaturation e S)).elim (fun h ↦ Or.inr ⟨h, hx.2⟩) (fun h ↦ Or.inl ⟨trivial, h⟩))
    (measure_union_null hSat hdiff_zero)

private lemma equiv_zpow_inj_of_isWanderingSet {X : Type*} (e : X ≃ X) {V : Set X}
    (hV : IsWanderingSet e V) {a b : ℤ} {w₁ w₂ : X} (hw₁ : w₁ ∈ V) (hw₂ : w₂ ∈ V)
    (heq : ((e ^ a : Equiv.Perm X) : X → X) w₁ = ((e ^ b : Equiv.Perm X) : X → X) w₂) :
    a = b := by
  suffices ∀ {m n : ℤ}, m ≤ n → ∀ {x y : X}, x ∈ V → y ∈ V →
      ((e ^ m : Equiv.Perm X) : X → X) x = ((e ^ n : Equiv.Perm X) : X → X) y → m = n from
    (le_total a b).elim (fun hle ↦ this hle hw₁ hw₂ heq)
      (fun hle ↦ (this hle hw₂ hw₁ heq.symm).symm)
  intro m n hmn x y hx hy hxy
  have hsub : x = ((e ^ (n - m) : Equiv.Perm X) : X → X) y := by
    have h1 : ((e ^ (-m) : Equiv.Perm X) : X → X) (((e ^ m : Equiv.Perm X) : X → X) x) = x := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    have h2 : ((e ^ (-m) : Equiv.Perm X) : X → X) (((e ^ n : Equiv.Perm X) : X → X) y) =
        ((e ^ (n - m) : Equiv.Perm X) : X → X) y := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_eq_sub]
    rw [← h1, hxy, h2]
  have hiter : (e : X → X)^[(n - m).toNat] y = x := by
    simpa only [← Equiv.Perm.coe_pow, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hmn)] using hsub.symm
  by_cases h0 : (n - m).toNat = 0
  · omega
  · exact ((isWanderingSet_iff_forall_iterate_notMem.mp hV) y hy (n - m).toNat
      (Nat.one_le_iff_ne_zero.mpr h0) (hiter ▸ hx)).elim

private noncomputable def eGTime {X : Type*} (T : X → X) (G₀ : Set X) (x : X) : ℕ → ℕ
  | 0 => 0
  | k + 1 => eGTime T G₀ x k + (firstReturnTime T G₀ ((inducedMap T G₀)^[k] x)).toNat

private lemma eGTime_succ {X : Type*} (T : X → X) (G₀ : Set X) (x : X) (k : ℕ) :
    eGTime T G₀ x (k + 1) =
      eGTime T G₀ x k + (firstReturnTime T G₀ ((inducedMap T G₀)^[k] x)).toNat := rfl

private lemma eGTime_spec {X : Type*} (T : X ≃ X) {G₀ : Set X}
    (hRet : ∀ x ∈ G₀, firstReturnTime T G₀ x ≠ ⊤)
    (eG : X → X) (heG : ∀ x ∈ G₀, eG x = inducedMap T G₀ x)
    {x : X} (hx : x ∈ G₀) :
    (∀ k : ℕ, eG^[k] x ∈ G₀) ∧
    (∀ k : ℕ, eGTime T G₀ x k < eGTime T G₀ x (k + 1)) ∧
    (∀ k : ℕ, eG^[k] x = (T : X → X)^[eGTime T G₀ x k] x) ∧
    (∀ k m : ℕ, eGTime T G₀ x k < m → m < eGTime T G₀ x (k + 1) → (T : X → X)^[m] x ∉ G₀) := by
  have hmem : ∀ k : ℕ, eG^[k] x ∈ G₀ := fun k ↦ by
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply', heG _ ih]; exact mapsTo_inducedMap T G₀ ih
  have hind_eq : ∀ k : ℕ, eG^[k] x = (inducedMap T G₀)^[k] x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih, heG _ (hmem k)]
  have hEq : ∀ k : ℕ, eG^[k] x = (T : X → X)^[eGTime T G₀ x k] x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hne := hRet _ (hmem k)
      cases hret : firstReturnTime T G₀ (eG^[k] x) using ENat.recTopCoe with
      | top => exact (hne hret).elim
      | coe r =>
        have hr_eq : (firstReturnTime T G₀ ((inducedMap T G₀)^[k] x)).toNat = r := by
          rw [← hind_eq k, hret]; rfl
        rw [iterate_succ_apply', eGTime_succ, hr_eq, add_comm, iterate_add_apply, ← ih,
          heG _ (hmem k), inducedMap_of_firstReturnTime_eq_nat hret]
  refine ⟨hmem, fun k ↦ ?_, hEq, fun k m hkm hmk1 hmG₀ ↦ ?_⟩
  · have hne := hRet _ (hmem k)
    cases hret : firstReturnTime T G₀ (eG^[k] x) using ENat.recTopCoe with
    | top => exact (hne hret).elim
    | coe r =>
      have hr1 := (firstReturnTime_eq_nat_iff.mp hret).1
      have hr_eq : (firstReturnTime T G₀ ((inducedMap T G₀)^[k] x)).toNat = r := by
        rw [← hind_eq k, hret]; rfl
      rw [eGTime_succ, hr_eq]; omega
  · have hne := hRet _ (hmem k)
    cases hret : firstReturnTime T G₀ (eG^[k] x) using ENat.recTopCoe with
    | top => exact (hne hret).elim
    | coe r =>
      have hr_eq : (firstReturnTime T G₀ ((inducedMap T G₀)^[k] x)).toNat = r := by
        rw [← hind_eq k, hret]; rfl
      rw [eGTime_succ, hr_eq] at hmk1
      rw [show m = (m - eGTime T G₀ x k) + eGTime T G₀ x k by omega, iterate_add_apply,
        ← hEq k] at hmG₀
      exact (firstReturnTime_eq_nat_iff.mp hret).2.2 _ (by omega) (by omega) hmG₀

private lemma eGTime_ge_self {X : Type*} (T : X ≃ X) {G₀ : Set X}
    (hRet : ∀ x ∈ G₀, firstReturnTime T G₀ x ≠ ⊤)
    (eG : X → X) (heG : ∀ x ∈ G₀, eG x = inducedMap T G₀ x)
    {x : X} (hx : x ∈ G₀) : ∀ k : ℕ, k ≤ eGTime T G₀ x k
  | 0 => le_rfl
  | k + 1 => Nat.succ_le_of_lt (lt_of_le_of_lt (eGTime_ge_self T hRet eG heG hx k)
      ((eGTime_spec T hRet eG heG hx).2.1 k))

private lemma firstReturnTime_induced_le {X : Type*} (T : X ≃ X) {G₀ B₀ : Set X}
    (hB₀ : B₀ ⊆ G₀) (hRet : ∀ x ∈ G₀, firstReturnTime T G₀ x ≠ ⊤)
    (eG : X → X) (heG : ∀ x ∈ G₀, eG x = inducedMap T G₀ x)
    {x : X} (hxB₀ : x ∈ B₀) :
    firstReturnTime eG B₀ x ≤ firstReturnTime T B₀ x := by
  cases hret : firstReturnTime T B₀ x using ENat.recTopCoe with
  | top => exact le_top
  | coe r =>
    have hxG₀ : x ∈ G₀ := hB₀ hxB₀
    obtain ⟨_, hTime_lt, hEq, hgap⟩ := eGTime_spec T hRet eG heG hxG₀
    obtain ⟨hr1, hrB₀, _⟩ := firstReturnTime_eq_nat_iff.mp hret
    have hex_k : ∃ k : ℕ, r ≤ eGTime T G₀ x k := ⟨r, eGTime_ge_self T hRet eG heG hxG₀ r⟩
    let k := Nat.find hex_k
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have h0 : r ≤ eGTime T G₀ x 0 := (show k = 0 by omega) ▸ Nat.find_spec hex_k
      change r ≤ 0 at h0; omega
    have hk_prev : eGTime T G₀ x (k - 1) < r := lt_of_not_ge (Nat.find_min hex_k (by omega))
    have hk_eq : eGTime T G₀ x k = r := by
      by_contra hne
      exact hgap (k - 1) r hk_prev
        (by rw [show (k - 1) + 1 = k by omega]
            exact lt_of_le_of_ne (Nat.find_spec hex_k) (Ne.symm hne)) (hB₀ hrB₀)
    have hmem_eG : eG^[k] x ∈ B₀ := by rw [hEq k, hk_eq]; exact hrB₀
    have hne_eG : firstReturnTime eG B₀ x ≠ ⊤ :=
      firstReturnTime_ne_top_iff.mpr ⟨k, hk_pos, hmem_eG⟩
    have hle1 : firstReturnTime eG B₀ x ≤ (k : ℕ∞) := by
      cases hret_eG : firstReturnTime eG B₀ x using ENat.recTopCoe with
      | top => exact (hne_eG hret_eG).elim
      | coe j =>
        rw [Nat.cast_le]; by_contra hjk
        exact (firstReturnTime_eq_nat_iff.mp hret_eG).2.2 k hk_pos (not_le.mp hjk) hmem_eG
    exact hle1.trans (Nat.cast_le.mpr ((eGTime_ge_self T hRet eG heG hxG₀ k).trans hk_eq.le))

private lemma measurePreserving_inducedEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {G₀ : Set X} (hG₀ : MeasurableSet G₀)
    (hRet : ∀ x ∈ G₀, firstReturnTime T G₀ x ≠ ⊤)
    (hSymmRet : ∀ x ∈ G₀, firstReturnTime T.symm G₀ x ≠ ⊤)
    (eG : X ≃ᵐ X) (heG : ∀ x ∈ G₀, eG x = inducedMap T G₀ x) :
    MeasurePreserving eG (μ.restrict G₀) (μ.restrict G₀) := by
  refine ⟨eG.measurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply eG.measurable hB, Measure.restrict_apply (eG.measurable hB),
    Measure.restrict_apply hB]
  let C : ℕ → Set X := returnTimeSlice T G₀
  have hCm : ∀ n, MeasurableSet (C n) := fun n ↦ measurableSet_returnTimeSlice T.measurable hG₀ n
  have hdisjC : Pairwise (Disjoint on C) := pairwise_disjoint_returnTimeSlice T G₀
  have hdisjImg : Pairwise (Disjoint on fun n : ℕ ↦ (T : X → X)^[n] '' C n) := by
    suffices ∀ {m n : ℕ}, m < n →
        Disjoint ((T : X → X)^[m] '' C m) ((T : X → X)^[n] '' C n) from
      fun m n hne ↦ (lt_or_gt_of_ne hne).elim this fun hgt ↦ (this hgt).symm
    intro m n hlt; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    rw [(Nat.add_sub_of_le hlt.le).symm, iterate_add_apply] at hEq
    have hx_eq : x₁ = (T : X → X)^[n - m] x₂ := (T.injective.iterate m) hEq.symm
    have hm1 : 1 ≤ m := (firstReturnTime_eq_nat_iff.mp hx₁.2).1
    exact (firstReturnTime_eq_nat_iff.mp hx₂.2).2.2 (n - m) (by omega) (by omega) (hx_eq ▸ hx₁.1)
  have hImg_eq : (⋃ n : ℕ, (T : X → X)^[n] '' C n) = G₀ := by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩
      cases n with | zero => exact hx.1 | succ k => exact (firstReturnTime_eq_nat_iff.mp hx.2).2.1
    · have hne := hSymmRet y hy
      cases hret : firstReturnTime T.symm G₀ y using ENat.recTopCoe with
      | top => exact (hne hret).elim
      | coe r =>
        have hx_mem : (T.symm : X → X)^[r] y ∈ G₀ := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (firstReturnTime_eq_nat_iff.mp hret).1
          exact (firstReturnTime_eq_nat_iff.mp hret).2.1
        exact mem_iUnion.mpr ⟨r, (T.symm : X → X)^[r] y,
          ⟨hx_mem, firstReturnTime_symm_of_firstReturnTime_eq T.symm.toEquiv hy hret⟩,
          equiv_iterate_symm_apply T.toEquiv r y⟩
  have hpre_eq : eG ⁻¹' B ∩ G₀ = ⋃ n : ℕ, ((T : X → X)^[n] ⁻¹' B ∩ C n) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    refine ⟨fun ⟨hxB, hxG₀⟩ ↦ ?_, fun ⟨n, hxB, hxC⟩ ↦ ⟨?_, hxC.1⟩⟩
    · have hne := hRet x hxG₀
      cases hret : firstReturnTime T G₀ x using ENat.recTopCoe with
      | top => exact (hne hret).elim
      | coe n =>
        refine ⟨n, ?_, ⟨hxG₀, hret⟩⟩
        rwa [heG x hxG₀, inducedMap_of_firstReturnTime_eq_nat hret] at hxB
    · have hret : firstReturnTime T G₀ x = (n : ℕ∞) := hxC.2
      rwa [heG x hxC.1, inducedMap_of_firstReturnTime_eq_nat hret]
  have hstep : ∀ n : ℕ, μ ((T : X → X)^[n] ⁻¹' B ∩ C n) =
      μ (B ∩ (T : X → X)^[n] '' C n) := fun n ↦ by
    have hpre : (T : X → X)^[n] ⁻¹' (B ∩ (T : X → X)^[n] '' C n) =
        (T : X → X)^[n] ⁻¹' B ∩ C n := by
      rw [preimage_inter, preimage_image_eq (C n) (T.injective.iterate n)]
    rw [← (hT.iterate n).measure_preimage
      (hB.inter ((measurableEmbedding_iterate T.measurableEmbedding n).measurableSet_image.mpr
        (hCm n))).nullMeasurableSet, hpre]
  rw [hpre_eq, measure_iUnion
      (fun _ _ hne ↦ (hdisjC hne).mono inter_subset_right inter_subset_right)
      (fun n ↦ (T.measurable.iterate n hB).inter (hCm n))]
  simp_rw [hstep]
  rw [← measure_iUnion (fun _ _ hne ↦ (hdisjImg hne).mono inter_subset_right inter_subset_right)
      (fun n ↦ hB.inter
        ((measurableEmbedding_iterate T.measurableEmbedding n).measurableSet_image.mpr (hCm n))),
    ← inter_iUnion, hImg_eq]

private lemma conservative_finite_subset_cover_step {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {ν : Measure X}
    (e : X ≃ᵐ X) (he : MeasurePreserving e ν ν) (hCons : Conservative e ν)
    (hAperi : IsAperiodic e ν) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ≥0∞} (hδ : 0 < δ)
    {A : Set X} (hAm : MeasurableSet A) (hA_fin : ν A < ⊤) :
    ∃ S : Set X, S ⊆ A ∧ MeasurableSet S ∧ ν S ≤ δ ∧
      (∀ x ∈ S, (K : ℕ∞) ≤ firstReturnTime e S x) ∧ ν (A \ orbitSaturation e S) = 0 := by
  classical
  by_cases hA0 : ν A = 0
  · exact ⟨∅, empty_subset A, MeasurableSet.empty, by simp, by simp, by simp [hA0]⟩
  let δ₀ : ℝ≥0∞ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_lt_top : δ₀ < ⊤ := (min_le_right δ 1).trans_lt ENNReal.one_lt_top
  have hδ₀_real_pos : 0 < δ₀.toReal := ENNReal.toReal_pos hδ₀_pos.ne' hδ₀_lt_top.ne
  let N : ℕ := Nat.ceil ((ν A).toReal / δ₀.toReal) + 1
  let M' : ℕ := max K N
  have hKM' : K ≤ M' := le_max_left K N
  have hM'1 : 1 ≤ M' := hK.trans hKM'
  have hA_le_mul : ν A ≤ (M' : ℝ≥0∞) * δ₀ := by
    have hdiv_lt : (ν A).toReal / δ₀.toReal < (M' : ℝ) := (Nat.le_ceil _).trans_lt (by
      exact_mod_cast (Nat.lt_succ_self (Nat.ceil ((ν A).toReal / δ₀.toReal))).trans_le
        (le_max_right K N))
    have hreal_lt : (ν A).toReal < (M' : ℝ) * δ₀.toReal := (div_lt_iff₀ hδ₀_real_pos).mp hdiv_lt
    rw [← ENNReal.ofReal_toReal hA_fin.ne, ← ENNReal.ofReal_toReal hδ₀_lt_top.ne,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M')]
    exact ENNReal.ofReal_le_ofReal hreal_lt.le
  let F_fwd : Set X := {x ∈ A | ∀ m : ℕ, 1 ≤ m → (e : X → X)^[m] x ∉ A}
  let F_bwd : Set X := {x ∈ A | ∀ m : ℕ, 1 ≤ m → (e.symm : X → X)^[m] x ∉ A}
  have hF_fwd_meas : MeasurableSet F_fwd := by
    rw [show F_fwd = A ∩ ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), (e : X → X)^[m] ⁻¹' Aᶜ by ext; simp [F_fwd]]
    exact hAm.inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      (e.measurable.iterate m) hAm.compl)
  have hF_bwd_meas : MeasurableSet F_bwd := by
    rw [show F_bwd = A ∩ ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), (e.symm : X → X)^[m] ⁻¹' Aᶜ by ext; simp [F_bwd]]
    exact hAm.inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      (e.symm.measurable.iterate m) hAm.compl)
  have hF_fwd_zero : ν F_fwd = 0 :=
    hCons.measure_mem_forall_ge_image_notMem_eq_zero hAm.nullMeasurableSet 1
  have hCons_symm : Conservative e.symm ν :=
    ((he.symm e).quasiMeasurePreserving.conservative_iff_forall_isWanderingSet_null).mpr
      fun W hWm hWw ↦ hCons.measure_eq_zero_of_isWanderingSet hWm
        (isWanderingSet_iff_forall_iterate_notMem.mpr fun x hx n hn hmem ↦
          (isWanderingSet_iff_forall_iterate_notMem.mp hWw) ((e : X → X)^[n] x) hmem n hn
            ((equiv_symm_iterate_apply e.toEquiv n x).symm ▸ hx))
  have hF_bwd_zero : ν F_bwd = 0 :=
    hCons_symm.measure_mem_forall_ge_image_notMem_eq_zero hAm.nullMeasurableSet 1
  let emb := embeddingReal X
  have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal X
  have hPer_meas : MeasurableSet (Function.periodicPts (e : X → X)) := by
    rw [show Function.periodicPts (e : X → X) =
        ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x : X | emb ((e : X → X)^[n] x) = emb x} from by
      ext x; simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
        mem_iUnion, mem_ofPred_eq, hemb.injective.eq_iff, gt_iff_lt, Nat.one_le_iff_ne_zero,
        Nat.pos_iff_ne_zero, exists_prop]]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_eq_fun (hemb.measurable.comp (e.measurable.iterate n)) hemb.measurable
  let N_A : Set X := orbitSaturation e (F_fwd ∪ F_bwd) ∪ Function.periodicPts (e : X → X)
  have hN_A_meas : MeasurableSet N_A :=
    (measurableSet_orbitSaturation e (hF_fwd_meas.union hF_bwd_meas)).union hPer_meas
  have hN_A_zero : ν N_A = 0 := by
    have hU0 : ν (F_fwd ∪ F_bwd) = 0 := measure_union_null hF_fwd_zero hF_bwd_zero
    dsimp only [N_A]; rw [orbitSaturation_def]
    exact measure_union_null (measure_union_null
      (measure_iUnion_null fun n ↦
        measurableEquiv_iterate_image_null e he n (hF_fwd_meas.union hF_bwd_meas) hU0)
      (measure_iUnion_null fun n ↦
        measurableEquiv_iterate_image_null e.symm (he.symm e) n
          (hF_fwd_meas.union hF_bwd_meas) hU0))
      (IsAperiodic.measure_periodicPts (T := (e : X → X)) (μ := ν))
  have hPer_inv : e ⁻¹' Function.periodicPts (e : X → X) = Function.periodicPts (e : X → X) := by
    ext x; simp only [mem_preimage, Function.mem_periodicPts, Function.IsPeriodicPt,
      Function.IsFixedPt]
    refine ⟨fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, e.injective ?_⟩, fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, ?_⟩⟩
    · rw [← iterate_succ_apply (e : X → X) n x, iterate_succ_apply' (e : X → X) n x] at hnx
      exact hnx
    · rw [← iterate_succ_apply (e : X → X) n x, iterate_succ_apply' (e : X → X) n x, hnx]
  have hN_A_inv : e ⁻¹' N_A = N_A := by rw [preimage_union, preimage_orbitSaturation, hPer_inv]
  have hN_A_symm_inv : e.symm ⁻¹' N_A = N_A := by
    ext x; have h1 : e.symm x ∈ e ⁻¹' N_A ↔ e.symm x ∈ N_A := by rw [hN_A_inv]
    simpa [mem_preimage] using h1.symm
  let A₀ : Set X := A \ N_A
  have hA₀_meas : MeasurableSet A₀ := hAm.diff hN_A_meas
  have hA₀_ret : ∀ x ∈ A₀, firstReturnTime e A₀ x ≠ ⊤ := fun x ⟨hxA, hxN⟩ ↦
    firstReturnTime_sdiff_ne_top e.toEquiv hN_A_inv hxN (by
      have hnot : ¬ ∀ m : ℕ, 1 ≤ m → (e : X → X)^[m] x ∉ A := fun h ↦
        hxN (Or.inl (subset_orbitSaturation e _ (Or.inl ⟨hxA, h⟩)))
      push Not at hnot; exact hnot)
  have hA₀_symm_ret : ∀ x ∈ A₀, firstReturnTime e.symm A₀ x ≠ ⊤ := fun x ⟨hxA, hxN⟩ ↦
    firstReturnTime_sdiff_ne_top e.symm.toEquiv hN_A_symm_inv hxN (by
      have hnot : ¬ ∀ m : ℕ, 1 ≤ m → (e.symm : X → X)^[m] x ∉ A := fun h ↦
        hxN (Or.inl (subset_orbitSaturation e _ (Or.inr ⟨hxA, h⟩)))
      push Not at hnot; exact hnot)
  let eA : X ≃ᵐ X :=
    { toEquiv := ⟨A₀.piecewise (inducedMap e A₀) id, A₀.piecewise (inducedMap e.symm A₀) id,
        induced_leftInverse e.toEquiv hA₀_ret, induced_leftInverse e.symm.toEquiv hA₀_symm_ret⟩
      measurable_toFun :=
        Measurable.piecewise hA₀_meas (measurable_inducedMap e.measurable hA₀_meas) measurable_id
      measurable_invFun := Measurable.piecewise hA₀_meas
        (measurable_inducedMap e.symm.measurable hA₀_meas) measurable_id }
  let ν_A : Measure X := ν.restrict A₀
  have hν_A_fin : IsFiniteMeasure ν_A :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono Set.sdiff_subset).trans_lt hA_fin⟩
  have heA_mp : MeasurePreserving eA ν_A ν_A :=
    measurePreserving_inducedEquiv e he hA₀_meas hA₀_ret hA₀_symm_ret eA
      (fun x hx ↦ piecewise_eq_of_mem _ _ _ hx)
  have heA_ap : IsAperiodic eA ν_A := by
    rw [isAperiodic_iff_measure_periodicPts_eq_zero]
    refine measure_mono_null (fun x ⟨k, hk1, hkx⟩ ↦ ?_)
      (by rw [Measure.restrict_apply hA₀_meas.compl, compl_inter_self, measure_empty] : ν_A A₀ᶜ = 0)
    intro hxA₀
    obtain ⟨_, hTime_lt, hEq_eA, _⟩ :=
      eGTime_spec e.toEquiv hA₀_ret eA (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) hxA₀
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    exact hxA₀.2 (Or.inr ⟨eGTime e A₀ x (j + 1),
      lt_of_le_of_lt (Nat.zero_le _) (hTime_lt j), (hEq_eA (j + 1)).symm.trans hkx⟩)
  obtain ⟨ℱ, _, hℱ_prop, hℱ_disj, hℱ_exh⟩ :=
    heA_mp.exists_countable_disjoint_orbitSaturation_exhaustive
      (Q := fun C ↦ ∀ x ∈ C, (M' : ℕ∞) ≤ firstReturnTime eA C x)
      (fun B hBm _ hBpos ↦
        exists_measurable_subset_pos_le_firstReturnTime eA.measurable M' hBm hBpos)
  let S : Set X := (⋃₀ ℱ) ∩ A₀
  have hS_sub_A₀ : S ⊆ A₀ := inter_subset_right
  have hS_sub_A : S ⊆ A := hS_sub_A₀.trans Set.sdiff_subset
  have hS_meas : MeasurableSet S := hℱ_exh.1.inter hA₀_meas
  have hS_ret_eA : ∀ x ∈ S, (M' : ℕ∞) ≤ firstReturnTime eA S x := fun x ⟨⟨C, hCℱ, hxC⟩, _⟩ ↦ by
    have hle : firstReturnTime eA (⋃₀ ℱ) x ≤ firstReturnTime eA S x := by
      cases hret : firstReturnTime eA S x using ENat.recTopCoe with
      | top => exact le_top
      | coe r =>
        obtain ⟨hr1, hrS, _⟩ := firstReturnTime_eq_nat_iff.mp hret
        have hne_u : firstReturnTime eA (⋃₀ ℱ) x ≠ ⊤ :=
          firstReturnTime_ne_top_iff.mpr ⟨r, hr1, hrS.1⟩
        cases hret_u : firstReturnTime eA (⋃₀ ℱ) x using ENat.recTopCoe with
        | top => exact (hne_u hret_u).elim
        | coe q =>
          rw [Nat.cast_le]; by_contra hgt
          exact (firstReturnTime_eq_nat_iff.mp hret_u).2.2 r hr1 (not_le.mp hgt) hrS.1
    rw [show ⋃₀ ℱ = ⋃ D : ℱ, D.1 by ext; simp,
      firstReturnTime_iUnion_eq (S := fun D : ℱ ↦ D.1)
        (fun D₁ D₂ hne ↦ hℱ_disj D₁.2 D₂.2 (Subtype.coe_ne_coe.mpr hne))
        (i := (⟨C, hCℱ⟩ : ℱ)) hxC] at hle
    exact ((hℱ_prop C hCℱ).2.2 x hxC).trans hle
  have hS_ret : ∀ x ∈ S, (K : ℕ∞) ≤ firstReturnTime e S x := fun x hxS ↦ by
    refine (Nat.cast_le.mpr hKM').trans (natCast_le_firstReturnTime_iff.mpr fun m hm1 hmM hmem ↦ ?_)
    have hxA₀ : x ∈ A₀ := hS_sub_A₀ hxS
    obtain ⟨_, hTime_lt, hEq_eA, hgap⟩ :=
      eGTime_spec e.toEquiv hA₀_ret eA (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) hxA₀
    have hex_j : ∃ j : ℕ, m ≤ eGTime e A₀ x j := ⟨m, eGTime_ge_self e.toEquiv hA₀_ret eA
      (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) hxA₀ m⟩
    let j := Nat.find hex_j
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have h0 : m ≤ eGTime e A₀ x 0 := (show j = 0 by omega) ▸ Nat.find_spec hex_j
      change m ≤ 0 at h0; omega
    have hj_prev : eGTime e A₀ x (j - 1) < m := lt_of_not_ge (Nat.find_min hex_j (by omega))
    have hj_eq : eGTime e A₀ x j = m := by
      by_contra hne
      exact hgap (j - 1) m hj_prev
        (by rw [show (j - 1) + 1 = j by omega]
            exact lt_of_le_of_ne (Nat.find_spec hex_j) (Ne.symm hne)) (hS_sub_A₀ hmem)
    have hmem_eA : (eA : X → X)^[j] x ∈ S := by
      rw [hEq_eA j]; change (e.toEquiv : X → X)^[eGTime e A₀ x j] x ∈ S; rw [hj_eq]; exact hmem
    have hj_lt : j < M' := lt_of_le_of_lt (hj_eq ▸ eGTime_ge_self e.toEquiv hA₀_ret eA
      (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) hxA₀ j) hmM
    exact natCast_le_firstReturnTime_iff.mp (hS_ret_eA x hxS) j hj_pos hj_lt hmem_eA
  have hS_meas_le : ν S ≤ δ := by
    have hdisj_img : Pairwise (Disjoint on fun j : Fin M' ↦ (eA : X → X)^[j.1] '' S) := by
      suffices ∀ {i j : Fin M'}, i.1 < j.1 →
          Disjoint ((eA : X → X)^[i.1] '' S) ((eA : X → X)^[j.1] '' S) from
        fun i j hij ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim this fun hgt ↦ (this hgt).symm
      intro i j hij; refine Set.disjoint_left.mpr ?_; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      rw [(Nat.add_sub_of_le hij.le).symm, iterate_add_apply] at hEq
      have hx : (eA : X → X)^[j.1 - i.1] x₂ = x₁ := (eA.injective.iterate i.1) hEq
      exact natCast_le_firstReturnTime_iff.mp (hS_ret_eA x₂ hx₂) (j.1 - i.1) (by omega)
        (by omega) (hx ▸ hx₁)
    have himg_sub : ∀ j : Fin M', (eA : X → X)^[j.1] '' S ⊆ A₀ := fun j _ ⟨x, hx, hx_eq⟩ ↦
      hx_eq ▸ (eGTime_spec e.toEquiv hA₀_ret eA (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy)
        (hS_sub_A₀ hx)).1 j.1
    have himg_meas : ∀ j : Fin M', MeasurableSet ((eA : X → X)^[j.1] '' S) := fun j ↦
      (measurableEmbedding_iterate eA.measurableEmbedding j.1).measurableSet_image.mpr hS_meas
    have hstep : ∀ j : Fin M', ν ((eA : X → X)^[j.1] '' S) = ν S := fun j ↦ by
      have himg : (eA : X → X)^[j.1] '' S = (eA.symm : X → X)^[j.1] ⁻¹' S := by
        ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_,
          fun hx ↦ ⟨(eA.symm : X → X)^[j.1] x, hx, equiv_iterate_symm_apply eA.toEquiv j.1 x⟩⟩
        rw [mem_preimage, ← hyx]; exact (equiv_symm_iterate_apply eA.toEquiv j.1 y).symm ▸ hy
      have h1 : ν_A ((eA : X → X)^[j.1] '' S) = ν_A S := by
        rw [himg]; exact ((heA_mp.symm eA).iterate j.1).measure_preimage hS_meas.nullMeasurableSet
      rwa [Measure.restrict_apply (himg_meas j), inter_eq_left.mpr (himg_sub j),
        Measure.restrict_apply hS_meas, inter_eq_left.mpr hS_sub_A₀] at h1
    have hmul_le : (M' : ℝ≥0∞) * ν S ≤ ν A := by
      calc (M' : ℝ≥0∞) * ν S
          = ∑ j : Fin M', ν ((eA : X → X)^[j.1] '' S) := by simp [hstep]
        _ = ∑' j : Fin M', ν ((eA : X → X)^[j.1] '' S) :=
            (tsum_eq_sum fun j hj ↦ (hj (Finset.mem_univ j)).elim).symm
        _ = ν (⋃ j : Fin M', (eA : X → X)^[j.1] '' S) :=
            (measure_iUnion hdisj_img himg_meas).symm
        _ ≤ ν A := measure_mono (iUnion_subset fun j ↦ (himg_sub j).trans Set.sdiff_subset)
    have hM'_ne0 : (M' : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul_iff := ENNReal.mul_le_mul_iff_right (a := (M' : ℝ≥0∞)) (b := ν S) (c := δ₀)
      hM'_ne0 (ENNReal.natCast_ne_top M')
    exact (hmul_iff.mp (hmul_le.trans hA_le_mul)).trans (min_le_left δ 1)
  have hcov_zero : ν (A \ orbitSaturation e S) = 0 := by
    have hexh_zero : ν (A₀ \ orbitSaturation eA (⋃₀ ℱ)) = 0 := by
      have h1 := ((isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero heA_mp).mp hℱ_exh).2
      rw [Measure.restrict_apply (MeasurableSet.univ.diff
        (measurableSet_orbitSaturation eA hℱ_exh.1))] at h1
      have hset : (Set.univ \ orbitSaturation eA (⋃₀ ℱ)) ∩ A₀ = A₀ \ orbitSaturation eA (⋃₀ ℱ) := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_univ, true_and]; exact and_comm
      rwa [hset] at h1
    have hsub : A \ orbitSaturation e S ⊆ N_A ∪ (A₀ \ orbitSaturation eA (⋃₀ ℱ)) := by
      intro z ⟨hzA, hz_not⟩
      by_cases hzN : z ∈ N_A
      · exact Or.inl hzN
      · refine Or.inr ⟨⟨hzA, hzN⟩, fun hz_sat_eA ↦ hz_not ?_⟩
        rcases mem_orbitSaturation_iff.mp hz_sat_eA with ⟨n, hn⟩ | ⟨n, hn⟩
        · have hyA₀ : (eA : X → X)^[n] z ∈ A₀ := (eGTime_spec e.toEquiv hA₀_ret eA
            (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) ⟨hzA, hzN⟩).1 n
          have hEq := (eGTime_spec e.toEquiv hA₀_ret eA
            (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) ⟨hzA, hzN⟩).2.2.1 n
          exact mem_orbitSaturation_iff.mpr (Or.inl ⟨eGTime e A₀ z n, hEq ▸ ⟨hn, hyA₀⟩⟩)
        · have hyA₀ : (eA.symm : X → X)^[n] z ∈ A₀ :=
            (eGTime_spec e.symm.toEquiv hA₀_symm_ret eA.symm
              (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) ⟨hzA, hzN⟩).1 n
          have hEq := (eGTime_spec e.symm.toEquiv hA₀_symm_ret eA.symm
            (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) ⟨hzA, hzN⟩).2.2.1 n
          exact mem_orbitSaturation_iff.mpr (Or.inr ⟨eGTime e.symm A₀ z n, hEq ▸ ⟨hn, hyA₀⟩⟩)
    exact measure_mono_null hsub (measure_union_null hN_A_zero hexh_zero)
  exact ⟨S, hS_sub_A, hS_meas, hS_meas_le, hS_ret, hcov_zero⟩

private lemma conservative_exists_finite_measure_kakutaniTower_cover {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {ν : Measure X} [SigmaFinite ν]
    (e : X ≃ᵐ X) (he : MeasurePreserving e ν ν) (hCons : Conservative e ν)
    (hAperi : IsAperiodic e ν) {G₁ : Set X} (hG₁ : MeasurableSet G₁) (hG₁c : ν G₁ᶜ = 0)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ S : Set X, S ⊆ G₁ ∧ MeasurableSet S ∧ ν S < ⊤ ∧
      (∀ x ∈ S, (K : ℕ∞) ≤ firstReturnTime e S x) ∧
      ν (Set.univ \ ⋃ p : Σ l : ℕ, Fin l, (e : X → X)^[p.2.1] '' returnTimeSlice e S p.1) = 0 := by
  classical
  let E : ℕ → Set X := spanningSets ν
  have hEm : ∀ n, MeasurableSet (E n) := measurableSet_spanningSets ν
  have hE_fin : ∀ n, ν (E n) < ⊤ := measure_spanningSets_lt_top ν
  have hpos : ∀ n : ℕ, (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
    fun n ↦ ENNReal.pow_pos (by simp) (n + 1)
  let step : ℕ → Set X → Set X := fun n U ↦
    if hUm : MeasurableSet U then
      (conservative_finite_subset_cover_step e he hCons hAperi hK (hpos n)
        (((hEm n).inter hG₁).diff (measurableSet_orbitSaturation e hUm))
        ((measure_mono (Set.sdiff_subset.trans inter_subset_left)).trans_lt (hE_fin n))).choose
    else ∅
  let seq : ℕ → Set X × Set X := Nat.rec (∅, ∅) fun n p ↦ (step n p.2, p.2 ∪ step n p.2)
  have hseq_prop : ∀ n : ℕ, MeasurableSet (seq n).2 ∧
      (∀ k < n, (seq (k + 1)).1 ⊆ (E k ∩ G₁) \ orbitSaturation e (seq k).2 ∧
        MeasurableSet (seq (k + 1)).1 ∧ ν (seq (k + 1)).1 ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ∧
        (∀ x ∈ (seq (k + 1)).1, (K : ℕ∞) ≤ firstReturnTime e (seq (k + 1)).1 x) ∧
        ν (((E k ∩ G₁) \ orbitSaturation e (seq k).2) \
          orbitSaturation e (seq (k + 1)).1) = 0) := by
    intro n; induction n with
    | zero => exact ⟨MeasurableSet.empty, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      obtain ⟨hUm, hprev⟩ := ih
      have hspec := (conservative_finite_subset_cover_step e he hCons hAperi hK (hpos n)
        (((hEm n).inter hG₁).diff (measurableSet_orbitSaturation e hUm))
        ((measure_mono (Set.sdiff_subset.trans inter_subset_left)).trans_lt (hE_fin n))).choose_spec
      have hstep_eq : step n (seq n).2 =
          (conservative_finite_subset_cover_step e he hCons hAperi hK (hpos n)
            (((hEm n).inter hG₁).diff (measurableSet_orbitSaturation e hUm))
            ((measure_mono (Set.sdiff_subset.trans inter_subset_left)).trans_lt
              (hE_fin n))).choose := by
        simp only [step, hUm, ↓reduceDIte]
      refine ⟨hUm.union (hstep_eq ▸ hspec.2.1), fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
      · exact hprev k hlt
      · rw [hkeq, show (seq (n + 1)).1 = step n (seq n).2 from rfl, hstep_eq]; exact hspec
  let S_piece : ℕ → Set X := fun n ↦ (seq (n + 1)).1
  have hpiece : ∀ n : ℕ, S_piece n ⊆ (E n ∩ G₁) \ orbitSaturation e (seq n).2 ∧
      MeasurableSet (S_piece n) ∧ ν (S_piece n) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ∧
      (∀ x ∈ S_piece n, (K : ℕ∞) ≤ firstReturnTime e (S_piece n) x) ∧
      ν (((E n ∩ G₁) \ orbitSaturation e (seq n).2) \ orbitSaturation e (S_piece n)) = 0 :=
    fun n ↦ (hseq_prop (n + 1)).2 n (Nat.lt_succ_self n)
  have hseq2_eq : ∀ n : ℕ, (seq n).2 = ⋃ k < n, S_piece k := fun n ↦ by
    induction n with
    | zero => ext x; simp [seq]
    | succ n ih =>
      ext x; simp only [seq, S_piece, mem_union]
      refine ⟨fun h ↦ h.elim (fun hx ↦ ?_)
        (fun hx ↦ mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Nat.lt_succ_self n, hx⟩⟩), fun hx ↦ ?_⟩
      · rw [ih] at hx; rcases mem_iUnion.mp hx with ⟨k, hxk⟩
        rcases mem_iUnion.mp hxk with ⟨hkn, hxk'⟩
        exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hkn, hxk'⟩⟩
      · rcases mem_iUnion.mp hx with ⟨k, hxk⟩; rcases mem_iUnion.mp hxk with ⟨hkn, hxk'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | hkeq
        · left; rw [ih]; exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hlt, hxk'⟩⟩
        · right; rwa [hkeq] at hxk'
  have hpiece_disj : Pairwise (Disjoint on fun n : ℕ ↦ orbitSaturation e (S_piece n)) := by
    suffices ∀ {m n : ℕ}, m < n →
        Disjoint (orbitSaturation e (S_piece m)) (orbitSaturation e (S_piece n)) from
      fun m n hne ↦ (lt_or_gt_of_ne hne).elim this fun hgt ↦ (this hgt).symm
    intro m n hmn; rw [disjoint_orbitSaturation_iff_right]
    refine Set.disjoint_left.mpr fun x hxm hxn ↦ (hpiece n).1 hxn |>.2 ?_
    rw [hseq2_eq n, orbitSaturation_iUnion]
    exact mem_iUnion.mpr
      ⟨m, orbitSaturation_mono e (subset_iUnion (fun _ : m < n ↦ S_piece m) hmn) hxm⟩
  let S : Set X := ⋃ n : ℕ, S_piece n
  have hS_sub : S ⊆ G₁ :=
    iUnion_subset fun n ↦ ((hpiece n).1.trans Set.sdiff_subset).trans inter_subset_right
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun n ↦ (hpiece n).2.1
  have hS_lt : ν S < ⊤ := by
    have hsum : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
      have h1 : (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) =
          fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := funext fun n ↦ pow_succ' _ n
      have hsub_half : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        calc (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹
            = (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ - (2 : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.mul_inv_cancel (by simp) (by simp)]
          _ = (2 : ℝ≥0∞)⁻¹ := by rw [two_mul]; exact ENNReal.add_sub_cancel_left (by simp)
      rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric ((2 : ℝ≥0∞)⁻¹), hsub_half]
      exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)⁻¹) (by simp) (by simp)
    exact ((measure_iUnion_le S_piece).trans
      (tsum_le_tsum fun n ↦ (hpiece n).2.2.1)).trans_lt (hsum ▸ ENNReal.one_lt_top)
  have hS_ret : ∀ x ∈ S, (K : ℕ∞) ≤ firstReturnTime e S x := fun x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨n, hxn⟩
    rw [firstReturnTime_iUnion_eq hpiece_disj hxn]
    exact (hpiece n).2.2.2.1 x hxn
  have hSat_zero : ν (Set.univ \ orbitSaturation e S) = 0 := by
    have hsub : Set.univ \ orbitSaturation e S ⊆ G₁ᶜ ∪
        ⋃ n : ℕ, ((E n ∩ G₁) \ orbitSaturation e (seq n).2) \ orbitSaturation e (S_piece n) := by
      intro x ⟨_, hx_not⟩
      by_cases hxG₁ : x ∈ G₁
      · right
        have hex_n : ∃ n : ℕ, x ∈ E n := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ x)
        obtain ⟨n, hn⟩ := hex_n
        refine mem_iUnion.mpr ⟨n, ⟨⟨hn, hxG₁⟩, fun hprev ↦ hx_not ?_⟩, fun hcur ↦ hx_not ?_⟩
        · rw [hseq2_eq n, orbitSaturation_iUnion] at hprev
          rcases mem_iUnion.mp hprev with ⟨k, hxk⟩
          exact orbitSaturation_mono e
            ((iUnion_subset fun _ ↦ Subset.rfl).trans (subset_iUnion S_piece k)) hxk
        · exact orbitSaturation_mono e (subset_iUnion S_piece n) hcur
      · exact Or.inl hxG₁
    exact measure_mono_null hsub
      (measure_union_null hG₁c (measure_iUnion_null fun n ↦ (hpiece n).2.2.2.2))
  have hFwd_zero :=
    conservative_measure_compl_orbitSweep_of_compl_orbitSaturation e he hCons hS_meas hSat_zero
  have hCons_symm : Conservative e.symm ν :=
    ((he.symm e).quasiMeasurePreserving.conservative_iff_forall_isWanderingSet_null).mpr
      fun W hWm hWw ↦ hCons.measure_eq_zero_of_isWanderingSet hWm
        (isWanderingSet_iff_forall_iterate_notMem.mpr fun x hx n hn hmem ↦
          (isWanderingSet_iff_forall_iterate_notMem.mp hWw) ((e : X → X)^[n] x) hmem n hn
            ((equiv_symm_iterate_apply e.toEquiv n x).symm ▸ hx))
  have hBwd_zero :=
    conservative_measure_compl_orbitSweep_of_compl_orbitSaturation e.symm (he.symm e) hCons_symm
      hS_meas (by simpa only [orbitSaturation_def, MeasurableEquiv.symm_symm, union_comm]
        using hSat_zero)
  refine ⟨S, hS_sub, hS_meas, hS_lt, hS_ret, measure_mono_null (fun z hz ↦ ?_)
    (measure_union_null hFwd_zero hBwd_zero)⟩
  by_contra hnot
  by_cases h1 : z ∈ ⋃ n : ℕ, (e : X → X)^[n + 1] ⁻¹' S
  · by_cases h2 : z ∈ ⋃ m : ℕ, (e.symm : X → X)^[m + 1] ⁻¹' S
    · exact hz.2 (kakutaniTower_subset_of_fwd_bwd_return e.toEquiv S ⟨h1, h2⟩)
    · exact hnot (Or.inr ⟨trivial, h2⟩)
  · exact hnot (Or.inl ⟨trivial, h1⟩)

private def intEncode : ℤ → ℕ | Int.ofNat n => 2 * n | Int.negSucc n => 2 * n + 1

private lemma intEncode_injective : Injective intEncode := fun a b hab ↦ by
  cases a <;> cases b <;> simp only [intEncode] at hab <;> first | omega | (congr 1; omega)

private def stepLen (K p : ℕ) (t : ℤ) : ℕ := K + Nat.pair p (intEncode t)

private lemma le_stepLen (K p : ℕ) (t : ℤ) : K ≤ stepLen K p t := Nat.le_add_right K _

private lemma stepLen_injective (K : ℕ) {p₁ p₂ : ℕ} {t₁ t₂ : ℤ}
    (h : stepLen K p₁ t₁ = stepLen K p₂ t₂) : p₁ = p₂ ∧ t₁ = t₂ := by
  have hpair : Nat.pair p₁ (intEncode t₁) = Nat.pair p₂ (intEncode t₂) := by
    dsimp only [stepLen] at h; omega
  exact ⟨by simpa using congrArg (fun n ↦ (Nat.unpair n).1) hpair,
    intEncode_injective (by simpa using congrArg (fun n ↦ (Nat.unpair n).2) hpair)⟩

private def posGridNat (K p : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => posGridNat K p n + (stepLen K p (Int.ofNat n) : ℤ)

private def negGridNat (K p : ℕ) : ℕ → ℤ
  | 0 => -(stepLen K p (Int.negSucc 0) : ℤ)
  | n + 1 => negGridNat K p n - (stepLen K p (Int.negSucc (n + 1)) : ℤ)

private def posGrid (K p : ℕ) : ℤ → ℤ
  | Int.ofNat n => posGridNat K p n | Int.negSucc n => negGridNat K p n

private lemma posGrid_add_one (K p : ℕ) (t : ℤ) :
    posGrid K p (t + 1) = posGrid K p t + (stepLen K p t : ℤ) := by
  cases t with
  | ofNat n => rfl
  | negSucc n => cases n with
    | zero => change posGridNat K p 0 = negGridNat K p 0 + _; simp [posGridNat, negGridNat]
    | succ m => change negGridNat K p m = negGridNat K p (m + 1) + _; simp [negGridNat]

private lemma posGrid_strictMono {K : ℕ} (hK : 1 ≤ K) (p : ℕ) : StrictMono (posGrid K p) := by
  suffices ∀ (d : ℕ) (t : ℤ), posGrid K p t < posGrid K p (t + (d + 1 : ℕ)) from fun a b hab ↦ by
    obtain ⟨d, hd⟩ := Int.exists_add_of_le (Int.add_one_le_iff.mpr hab)
    have h1 := this d a; rwa [show a + ((d + 1 : ℕ) : ℤ) = b by push_cast; omega] at h1
  intro d; induction d with
  | zero =>
    intro t; have := hK.trans (le_stepLen K p t)
    have h1 : t + ((0 + 1 : ℕ) : ℤ) = t + 1 := by simp
    rw [h1, posGrid_add_one]; omega
  | succ d ih =>
    intro t; have h1 := ih t; have := hK.trans (le_stepLen K p (t + ((d + 1 : ℕ) : ℤ)))
    rw [show t + ((d + 2 : ℕ) : ℤ) = (t + ((d + 1 : ℕ) : ℤ)) + 1 by push_cast; omega,
      posGrid_add_one]; omega

private lemma exists_posGrid_interval {K : ℕ} (hK : 1 ≤ K) (p : ℕ) (n : ℤ) :
    ∃ t : ℤ, posGrid K p t ≤ n ∧ n < posGrid K p (t + 1) := by
  have hup : ∀ m : ℕ, (m : ℤ) ≤ posGridNat K p m := fun m ↦ by
    induction m with
    | zero => simp [posGridNat]
    | succ m ih =>
      have := hK.trans (le_stepLen K p (Int.ofNat m)); dsimp only [posGridNat]; push_cast; omega
  have hdn : ∀ m : ℕ, negGridNat K p m ≤ -((m + 1 : ℕ) : ℤ) := fun m ↦ by
    induction m with
    | zero => have := hK.trans (le_stepLen K p (Int.negSucc 0)); dsimp only [negGridNat]; omega
    | succ m ih =>
      have := hK.trans (le_stepLen K p (Int.negSucc (m + 1)))
      dsimp only [negGridNat]; push_cast; omega
  let a : ℤ := Int.negSucc n.natAbs
  let b : ℤ := Int.ofNat (n.natAbs + 1)
  have hbounds : -((n.natAbs + 1 : ℕ) : ℤ) ≤ n ∧ n < ((n.natAbs + 1 : ℕ) : ℤ) := by
    cases n with
    | ofNat m => simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
    | negSucc m =>
      have hna : (Int.negSucc m).natAbs = m + 1 := rfl
      rw [hna, Int.negSucc_eq]; push_cast; omega
  have ha : posGrid K p a ≤ n := by
    have h1 := hdn n.natAbs; change negGridNat K p n.natAbs ≤ n; omega
  have hb : n < posGrid K p b := by
    have h1 := hup (n.natAbs + 1); change n < posGridNat K p (n.natAbs + 1); omega
  have hab : a < b := by
    have : a = -((n.natAbs + 1 : ℕ) : ℤ) := by dsimp only [a]; rw [Int.negSucc_eq]; push_cast; ring
    have : b = ((n.natAbs + 1 : ℕ) : ℤ) := rfl
    omega
  suffices ∀ (d : ℕ) (lo hi : ℤ), lo < hi → (hi - lo).toNat ≤ d →
      posGrid K p lo ≤ n → n < posGrid K p hi →
      ∃ t : ℤ, posGrid K p t ≤ n ∧ n < posGrid K p (t + 1) from
    this (b - a).toNat a b hab le_rfl ha hb
  intro d; induction d with
  | zero => intro lo hi hlt hd _ _; omega
  | succ d ih =>
    intro lo hi hlt hd hlo hhi
    by_cases h1 : hi = lo + 1
    · exact ⟨lo, hlo, h1 ▸ hhi⟩
    · by_cases hmid : posGrid K p (lo + 1) ≤ n
      · exact ih (lo + 1) hi (by omega) (by omega) hmid hhi
      · exact ⟨lo, hlo, not_le.mp hmid⟩

private lemma sigmaFinite_exists_finite_slice_kakutaniTower_cover {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {ν : Measure X} [SigmaFinite ν]
    (e : X ≃ᵐ X) (he : MeasurePreserving e ν ν) (hAperi : IsAperiodic e ν)
    {G₀ : Set X} (hG₀ : MeasurableSet G₀) (hG₀c : ν G₀ᶜ = 0)
    (hFix : ∀ x, x ∉ G₀ → e x = x) {K : ℕ} (hK : 2 ≤ K) :
    ∃ B₀ : Set X, B₀ ⊆ G₀ ∧ MeasurableSet B₀ ∧
      (∀ x ∈ B₀, (K : ℕ∞) ≤ firstReturnTime e B₀ x) ∧
      (∀ l : ℕ, ν (returnTimeSlice e B₀ l) < ⊤) ∧
      ν (Set.univ \ ⋃ p : Σ l : ℕ, Fin l, (e : X → X)^[p.2.1] '' returnTimeSlice e B₀ p.1) = 0 := by
  classical
  let C := hopfConservativePart e ν; let D := hopfDissipativePart e ν
  have hCm : MeasurableSet C := measurableSet_hopfConservativePart e ν
  have hDm : MeasurableSet D := measurableSet_hopfDissipativePart e ν
  let N_C : Set X := orbitSaturation e ((e ⁻¹' C) ∆ C)
  have hN_C_meas : MeasurableSet N_C :=
    measurableSet_orbitSaturation e ((e.measurable hCm).symmDiff hCm)
  have hN_C_zero : ν N_C = 0 := by
    have hsymm0 : ν ((e ⁻¹' C) ∆ C) = 0 := he.measure_symmDiff_preimage_hopfConservativePart
    dsimp only [N_C]; rw [orbitSaturation_def]
    exact measure_union_null
      (measure_iUnion_null fun n ↦ measurableEquiv_iterate_image_null e he n
        ((e.measurable hCm).symmDiff hCm) hsymm0)
      (measure_iUnion_null fun n ↦ measurableEquiv_iterate_image_null e.symm (he.symm e) n
        ((e.measurable hCm).symmDiff hCm) hsymm0)
  have hN_C_inv : e ⁻¹' N_C = N_C := preimage_orbitSaturation e _
  let C' : Set X := C \ N_C; let D' : Set X := D \ N_C
  have hC'm : MeasurableSet C' := hCm.diff hN_C_meas
  have hD'm : MeasurableSet D' := hDm.diff hN_C_meas
  have hC'_inv : e ⁻¹' C' = C' := by
    ext x; simp only [C', mem_preimage, Set.mem_sdiff]
    have hN_iff : e x ∈ N_C ↔ x ∈ N_C := by rw [← mem_preimage, hN_C_inv]
    refine ⟨fun ⟨heC, heN⟩ ↦ ⟨?_, mt hN_iff.mpr heN⟩, fun ⟨hxC, hxN⟩ ↦ ⟨?_, mt hN_iff.mp hxN⟩⟩
    · by_contra hxC; exact (mt hN_iff.mpr heN) (subset_orbitSaturation e _ (Or.inl ⟨heC, hxC⟩))
    · by_contra heC; exact hxN (subset_orbitSaturation e _ (Or.inr ⟨hxC, heC⟩))
  have hD'_inv : e ⁻¹' D' = D' := by
    ext x; have hCD : D = Cᶜ := (compl_hopfConservativePart e ν).symm
    simp only [D', hCD, mem_preimage, Set.mem_sdiff, mem_compl_iff]
    have hC_iff : e x ∈ C' ↔ x ∈ C' := by rw [← mem_preimage, hC'_inv]
    have hN_iff : e x ∈ N_C ↔ x ∈ N_C := by rw [← mem_preimage, hN_C_inv]
    simp only [C', Set.mem_sdiff] at hC_iff; tauto
  have hG₀_inv : e ⁻¹' G₀ = G₀ := by
    ext x; simp only [mem_preimage]
    refine ⟨fun hex ↦ by_contra fun hx ↦ ?_, fun hx ↦ by_contra fun hex ↦ ?_⟩
    · have h1 := hFix x hx; rw [h1] at hex; exact hx hex
    · exact hex ((e.injective (hFix (e x) hex)).symm ▸ hx)
  have hCD'_disj : Disjoint C' D' :=
    (disjoint_hopfConservativePart_hopfDissipativePart e ν).mono sdiff_subset sdiff_subset
  have hCD'_union : ν (Set.univ \ (C' ∪ D')) = 0 := by
    refine measure_mono_null (fun x hx ↦ show x ∈ N_C from by_contra fun hxN ↦ ?_) hN_C_zero
    by_cases hxC : x ∈ C
    · exact hx.2 (Or.inl ⟨hxC, hxN⟩)
    · have hCD : D = Cᶜ := (compl_hopfConservativePart e ν).symm
      exact hx.2 (Or.inr ⟨hCD ▸ hxC, hxN⟩)
  have hrest_eq : ν.restrict C' = ν.restrict C := Measure.restrict_congr_set
    (ae_eq_set.mpr ⟨by simp [C'], measure_mono_null
      (fun x hx ↦ show x ∈ N_C from by_contra fun hxN ↦ hx.2 ⟨hx.1, hxN⟩) hN_C_zero⟩)
  have hG₁c : (ν.restrict C') (G₀ ∩ C')ᶜ = 0 := by
    rw [Measure.restrict_apply (hG₀.inter hC'm).compl]
    exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ show x ∈ G₀ᶜ from fun hxG₀ ↦ hx1 ⟨hxG₀, hx2⟩)
      hG₀c
  have hK1 : 1 ≤ K := by omega
  obtain ⟨S_C, hS_C_sub, hS_C_meas, hS_C_lt_res, hS_C_ret, hS_C_cov⟩ :=
    conservative_exists_finite_measure_kakutaniTower_cover e
      (hrest_eq ▸ he.restrict_hopfConservativePart)
      (hrest_eq ▸ he.quasiMeasurePreserving.conservative_restrict_hopfConservativePart)
      (hAperi.restrict C') (hG₀.inter hC'm) hG₁c hK1
  have hS_C_lt : ν S_C < ⊤ := by
    have h1 := hS_C_lt_res
    rwa [Measure.restrict_apply hS_C_meas,
      inter_eq_left.mpr (hS_C_sub.trans inter_subset_right)] at h1
  obtain ⟨W, hWm, hWw, hDW⟩ := isExhaustedByWanderingSets_hopfDissipativePart e ν
  have hW_sub_G₀ : ∀ k : ℕ, W k ⊆ G₀ := fun k w hw ↦ by
    by_contra hwG₀
    exact (isWanderingSet_iff_forall_iterate_notMem.mp (hWw k)) w hw 1 le_rfl
      (by simpa [hFix w hwG₀] using hw)
  let V : ℕ → Set X := fun k ↦ (W k ∩ D') \ ⋃ j < k, orbitSaturation e (W j)
  have hVm : ∀ k, MeasurableSet (V k) := fun k ↦
    ((hWm k).inter hD'm).diff (MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_orbitSaturation e (hWm j))
  have hVw : ∀ k, IsWanderingSet e (V k) := fun k ↦
    (hWw k).mono (sdiff_subset.trans inter_subset_left)
  have hV_disj : Pairwise (Disjoint on fun k : ℕ ↦ orbitSaturation e (V k)) := by
    suffices ∀ {j k : ℕ}, j < k → Disjoint (orbitSaturation e (V j)) (orbitSaturation e (V k)) from
      fun j k hne ↦ (lt_or_gt_of_ne hne).elim this fun hgt ↦ (this hgt).symm
    intro j k hjk; rw [disjoint_orbitSaturation_iff_right]
    refine Set.disjoint_left.mpr fun x hxVj hxVk ↦ hxVk.2 ?_
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjk,
      orbitSaturation_mono e (sdiff_subset.trans inter_subset_left) hxVj⟩⟩
  let P : ℕ → Set X := fun p ↦
    V (Nat.unpair p).1 ∩
      (spanningSets ν (Nat.unpair p).2 \ ⋃ j < (Nat.unpair p).2, spanningSets ν j)
  have hPm : ∀ p, MeasurableSet (P p) := fun p ↦
    (hVm _).inter ((measurableSet_spanningSets ν _).diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_spanningSets ν j))
  have hP_lt : ∀ p, ν (P p) < ⊤ := fun p ↦
    (measure_mono (inter_subset_right.trans sdiff_subset)).trans_lt
      (measure_spanningSets_lt_top ν _)
  have hPw : ∀ p, IsWanderingSet e (P p) := fun p ↦ (hVw _).mono inter_subset_left
  have hP_disj : Pairwise (Disjoint on fun p : ℕ ↦ orbitSaturation e (P p)) := by
    intro p q hpq; refine Set.disjoint_left.mpr fun y hyp hyq ↦ hpq ?_
    dsimp only at hyp hyq
    have hk_eq : (Nat.unpair p).1 = (Nat.unpair q).1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hV_disj hne)
        (orbitSaturation_mono e inter_subset_left hyp)
        (orbitSaturation_mono e inter_subset_left hyq)
    rw [orbitSaturation_eq_iUnion_zpow] at hyp hyq
    rcases mem_iUnion.mp hyp with ⟨m₁, w₁, hw₁, rfl⟩
    rcases mem_iUnion.mp hyq with ⟨m₂, w₂, hw₂, heq⟩
    have hm_eq : m₁ = m₂ := equiv_zpow_inj_of_isWanderingSet e.toEquiv (hVw (Nat.unpair p).1)
      hw₁.1 (hk_eq ▸ hw₂.1) heq.symm
    subst hm_eq
    have hw_eq : w₁ = w₂ := (e.toEquiv ^ m₁).injective heq.symm
    subst hw_eq
    have hn_eq : (Nat.unpair p).2 = (Nat.unpair q).2 := by
      rcases lt_trichotomy (Nat.unpair p).2 (Nat.unpair q).2 with hlt | heq | hgt
      · exact (hw₂.2.2 (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hlt, hw₁.2.1⟩⟩)).elim
      · exact heq
      · exact (hw₁.2.2 (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hgt, hw₂.2.1⟩⟩)).elim
    rw [← Nat.pair_unpair p, ← Nat.pair_unpair q, hk_eq, hn_eq]
  have hD'_sub_P : D' ⊆ ⋃ p : ℕ, orbitSaturation e (P p) := by
    intro y hyD'
    have hyD : y ∈ hopfDissipativePart e ν := hyD'.1; rw [hDW] at hyD
    rcases mem_iUnion.mp hyD with ⟨k₀, hyW₀⟩
    have hex_k : ∃ k : ℕ, y ∈ orbitSaturation e (W k) := ⟨k₀, subset_orbitSaturation e (W k₀) hyW₀⟩
    let k := Nat.find hex_k
    have hySat := Nat.find_spec hex_k; rw [orbitSaturation_eq_iUnion_zpow] at hySat
    rcases mem_iUnion.mp hySat with ⟨m, w, hwW, rfl⟩
    have hwD' : w ∈ D' := by
      rw [← mem_preimage, zpow_preimage_eq_of_preimage_eq e.toEquiv hD'_inv m] at hyD'; exact hyD'
    have hw_nprev : w ∉ ⋃ j < k, orbitSaturation e (W j) := by
      rintro ⟨_, ⟨j, rfl⟩, _, ⟨hjk, rfl⟩, hwj⟩
      have hyj : ((e.toEquiv ^ m : Equiv.Perm X) : X → X) w ∈ orbitSaturation e (W j) := by
        rw [orbitSaturation_eq_iUnion_zpow] at hwj ⊢
        rcases mem_iUnion.mp hwj with ⟨r, u, hu, rfl⟩
        exact mem_iUnion.mpr ⟨m + r, u, hu, by rw [zpow_add, Equiv.Perm.mul_apply]⟩
      exact Nat.find_min hex_k hjk hyj
    have hex_n : ∃ n : ℕ, w ∈ spanningSets ν n := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ w)
    let n := Nat.find hex_n
    have hwP : w ∈ P (Nat.pair k n) := by
      simp only [P, Nat.unpair_pair]
      exact ⟨⟨⟨hwW, hwD'⟩, hw_nprev⟩, Nat.find_spec hex_n, fun hmem ↦ by
        rcases mem_iUnion₂.mp hmem with ⟨j, hjn, hwj⟩; exact Nat.find_min hex_n hjn hwj⟩
    exact mem_iUnion.mpr ⟨Nat.pair k n, (orbitSaturation_eq_iUnion_zpow e (P _)).symm ▸
      mem_iUnion.mpr ⟨m, w, hwP, rfl⟩⟩
  let natPow : ℕ → X ≃ᵐ X := Nat.rec (MeasurableEquiv.refl X) (fun _ ih ↦ e.trans ih)
  let natPowSymm : ℕ → X ≃ᵐ X := Nat.rec (MeasurableEquiv.refl X) (fun _ ih ↦ e.symm.trans ih)
  let zpowMap : ℤ → X ≃ᵐ X := fun | Int.ofNat n => natPow n | Int.negSucc n => natPowSymm (n + 1)
  have hnatPow_coe : ∀ n : ℕ, (natPow n : X → X) = (e.toEquiv : X → X)^[n] := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      ext x; change natPow n (e x) = _; rw [ih]
      exact (Function.iterate_succ_apply (e : X → X) n x).symm
  have hnatPowSymm_coe : ∀ n : ℕ,
      (natPowSymm n : X → X) = (e.toEquiv.symm : X → X)^[n] := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      ext x; change natPowSymm n (e.symm x) = _; rw [ih]
      exact (Function.iterate_succ_apply (e.symm : X → X) n x).symm
  have hzpowMap_coe : ∀ m : ℤ, (zpowMap m : X → X) = ((e.toEquiv ^ m : Equiv.Perm X) : X → X) :=
    fun m ↦ by
      cases m with
      | ofNat n =>
        dsimp only [zpowMap]; rw [hnatPow_coe, Int.ofNat_eq_natCast, zpow_natCast,
          Equiv.Perm.coe_pow]
      | negSucc n =>
        have h1 := hnatPowSymm_coe (n + 1)
        dsimp only [zpowMap]; rw [h1, Int.negSucc_eq, zpow_neg]; norm_cast
  let S_D : Set X := ⋃ p : ℕ, ⋃ t : ℤ, zpowMap (posGrid K p t) '' P p
  have hS_D_meas : MeasurableSet S_D := MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun t ↦
    (zpowMap (posGrid K p t)).measurableEmbedding.measurableSet_image.mpr (hPm p)
  have hS_D_sub_D' : S_D ⊆ D' := by
    intro z hz; rcases mem_iUnion.mp hz with ⟨p, hzp⟩
    rcases mem_iUnion.mp hzp with ⟨t, ⟨w, hw, rfl⟩⟩; rw [hzpowMap_coe]
    have hsat : ((e.toEquiv ^ posGrid K p t : Equiv.Perm X) : X → X) w ∈
        orbitSaturation e (V (Nat.unpair p).1) :=
      (orbitSaturation_eq_iUnion_zpow e _).symm ▸ mem_iUnion.mpr ⟨posGrid K p t, ⟨w, hw.1, rfl⟩⟩
    exact orbitSaturation_subset_of_preimage_eq e
      (sdiff_subset.trans inter_subset_right) hD'_inv hsat
  have hS_D_sub_G₀ : S_D ⊆ G₀ := iUnion_subset fun p ↦ iUnion_subset fun t ↦ by
    rintro _ ⟨w, hw, rfl⟩
    rw [hzpowMap_coe, ← mem_preimage, zpow_preimage_eq_of_preimage_eq e.toEquiv hG₀_inv]
    exact hW_sub_G₀ _ hw.1.1.1
  have hS_D_ret_eq : ∀ (p : ℕ) (t : ℤ) {w : X}, w ∈ P p →
      firstReturnTime e S_D (zpowMap (posGrid K p t) w) = (stepLen K p t : ℕ∞) := by
    intro p t w hw; rw [hzpowMap_coe]
    refine firstReturnTime_eq_nat_iff.mpr
      ⟨by have := le_stepLen K p t; omega, ?_, fun j hj1 hjL hmem ↦ ?_⟩
    · refine mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨t + 1, w, hw, ?_⟩⟩
      rw [hzpowMap_coe, posGrid_add_one, add_comm (posGrid K p t) (stepLen K p t : ℤ), zpow_add,
        Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow]; rfl
    · rcases mem_iUnion.mp hmem with ⟨p', hmem'⟩
      rcases mem_iUnion.mp hmem' with ⟨t', ⟨w', hw', heq'⟩⟩; rw [hzpowMap_coe] at heq'
      have hsat1 : (e.toEquiv : X → X)^[j]
          (((e.toEquiv ^ posGrid K p t : Equiv.Perm X) : X → X) w) ∈ orbitSaturation e (P p) := by
        rw [← Equiv.Perm.coe_pow, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
        exact (orbitSaturation_eq_iUnion_zpow e (P p)).symm ▸
          mem_iUnion.mpr ⟨(j : ℤ) + posGrid K p t, ⟨w, hw, rfl⟩⟩
      have hsat2 : ((e.toEquiv ^ posGrid K p' t' : Equiv.Perm X) : X → X) w' ∈
          orbitSaturation e (P p') :=
        (orbitSaturation_eq_iUnion_zpow e (P p')).symm ▸
          mem_iUnion.mpr ⟨posGrid K p' t', ⟨w', hw', rfl⟩⟩
      have hp_eq : p = p' := by
        by_contra hne; exact Set.disjoint_left.mp (hP_disj hne) hsat1 (heq' ▸ hsat2)
      subst hp_eq
      have heq'' : ((e.toEquiv ^ ((j : ℤ) + posGrid K p t) : Equiv.Perm X) : X → X) w =
          ((e.toEquiv ^ posGrid K p t' : Equiv.Perm X) : X → X) w' := by
        rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow]; exact heq'.symm
      have hexp := equiv_zpow_inj_of_isWanderingSet e.toEquiv (hPw p) hw hw' heq''
      have hmono := posGrid_strictMono (by omega : 1 ≤ K) p
      have ht_lt1 : t < t' := hmono.lt_iff_lt.mp (by omega)
      have ht_lt2 : t' < t + 1 := hmono.lt_iff_lt.mp (by rw [posGrid_add_one]; omega)
      omega
  have hS_D_ret : ∀ x ∈ S_D, (K : ℕ∞) ≤ firstReturnTime e S_D x := by
    intro x hx; rcases mem_iUnion.mp hx with ⟨p, hxp⟩
    rcases mem_iUnion.mp hxp with ⟨t, ⟨w, hw, rfl⟩⟩
    rw [hS_D_ret_eq p t hw]; exact Nat.cast_le.mpr (le_stepLen K p t)
  have hS_D_slice_lt : ∀ l : ℕ, ν (returnTimeSlice e S_D l) < ⊤ := by
    intro l; by_cases hex : ∃ pt : ℕ × ℤ, stepLen K pt.1 pt.2 = l
    · obtain ⟨⟨p₀, t₀⟩, hpt₀⟩ := hex
      have hsub : returnTimeSlice e S_D l ⊆ zpowMap (posGrid K p₀ t₀) '' P p₀ := by
        rintro x ⟨hxS, hret⟩; rcases mem_iUnion.mp hxS with ⟨p, hxp⟩
        rcases mem_iUnion.mp hxp with ⟨t, ⟨w, hw, rfl⟩⟩
        rw [hS_D_ret_eq p t hw, Nat.cast_inj] at hret
        obtain ⟨hp_eq, ht_eq⟩ := stepLen_injective K (hret.trans hpt₀.symm)
        subst hp_eq ht_eq; exact ⟨w, hw, rfl⟩
      have himg_eq : ν (zpowMap (posGrid K p₀ t₀) '' P p₀) = ν (P p₀) := by
        have hpre :
            (zpowMap (posGrid K p₀ t₀)).symm ⁻¹' P p₀ = zpowMap (posGrid K p₀ t₀) '' P p₀ := by
          ext y; refine ⟨fun hy ↦ ⟨_, hy, (zpowMap _).apply_symm_apply y⟩, ?_⟩
          rintro ⟨u, hu, rfl⟩; simpa using hu
        have hmp : MeasurePreserving (zpowMap (posGrid K p₀ t₀)) ν ν := by
          cases posGrid K p₀ t₀ with
          | ofNat n =>
            change MeasurePreserving (natPow n) ν ν
            induction n with | zero => exact MeasurePreserving.id ν | succ n ih => exact he.trans ih
          | negSucc n =>
            change MeasurePreserving (natPowSymm (n + 1)) ν ν
            suffices ∀ m : ℕ, MeasurePreserving (natPowSymm m) ν ν from this (n + 1)
            intro m; induction m with
            | zero => exact MeasurePreserving.id ν | succ m ih => exact (he.symm e).trans ih
        rw [← hpre, (hmp.symm _).measure_preimage (hPm p₀).nullMeasurableSet]
      exact (measure_mono hsub).trans_lt (himg_eq ▸ hP_lt p₀)
    · have hempty : returnTimeSlice e S_D l = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hret⟩ ↦ hex ?_
        rcases mem_iUnion.mp hxS with ⟨p, hxp⟩; rcases mem_iUnion.mp hxp with ⟨t, ⟨w, hw, rfl⟩⟩
        rw [hS_D_ret_eq p t hw, Nat.cast_inj] at hret; exact ⟨(p, t), hret⟩
      simp [hempty]
  have hD'_cov : D' ⊆ ⋃ p : Σ l : ℕ, Fin l, (e : X → X)^[p.2.1] '' returnTimeSlice e S_D p.1 := by
    intro z hzD'; rcases mem_iUnion.mp (hD'_sub_P hzD') with ⟨p, hzp⟩
    rw [orbitSaturation_eq_iUnion_zpow] at hzp; rcases mem_iUnion.mp hzp with ⟨n, w, hw, rfl⟩
    obtain ⟨t, ht_lo, ht_hi⟩ := exists_posGrid_interval (by omega : 1 ≤ K) p n
    let r : ℕ := (n - posGrid K p t).toNat
    have hr_lt : r < stepLen K p t := by rw [posGrid_add_one] at ht_hi; dsimp only [r]; omega
    have hnr : (r : ℤ) + posGrid K p t = n := by dsimp only [r]; omega
    let x : X := zpowMap (posGrid K p t) w
    have himg : x ∈ returnTimeSlice e S_D (stepLen K p t) ∧ (e : X → X)^[r] x =
        ((e.toEquiv ^ n : Equiv.Perm X) : X → X) w := by
      refine ⟨⟨mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨t, w, hw, rfl⟩⟩, hS_D_ret_eq p t hw⟩, ?_⟩
      change (e.toEquiv : X → X)^[r] (zpowMap (posGrid K p t) w) = _
      rw [hzpowMap_coe, ← Equiv.Perm.coe_pow, ← zpow_natCast, ← Equiv.Perm.mul_apply,
        ← zpow_add, hnr]
    exact mem_iUnion.mpr ⟨(⟨stepLen K p t, ⟨r, hr_lt⟩⟩ : Σ l : ℕ, Fin l), x, himg⟩
  let B₀ : Set X := S_C ∪ S_D
  have hSat_disj : Disjoint (orbitSaturation e S_C) (orbitSaturation e S_D) :=
    hCD'_disj.mono
      (orbitSaturation_subset_of_preimage_eq e (hS_C_sub.trans inter_subset_right) hC'_inv)
      (orbitSaturation_subset_of_preimage_eq e hS_D_sub_D' hD'_inv)
  refine ⟨B₀, union_subset (hS_C_sub.trans inter_subset_left) hS_D_sub_G₀,
    hS_C_meas.union hS_D_meas, ?_, ?_, ?_⟩
  · rintro x (hxC | hxD)
    · dsimp only [B₀]; rw [firstReturnTime_union_eq_left hSat_disj hxC]; exact hS_C_ret x hxC
    · dsimp only [B₀]; rw [union_comm, firstReturnTime_union_eq_left hSat_disj.symm hxD]
      exact hS_D_ret x hxD
  · intro l
    have hsub : returnTimeSlice e B₀ l ⊆ S_C ∪ returnTimeSlice e S_D l := by
      rintro x ⟨hxC | hxD, hret⟩
      · exact Or.inl hxC
      · right; refine ⟨hxD, ?_⟩; dsimp only [B₀] at hret
        rwa [union_comm, firstReturnTime_union_eq_left hSat_disj.symm hxD] at hret
    exact (measure_mono hsub).trans_lt
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hS_C_lt, hS_D_slice_lt l⟩))
  · let U_B₀ := ⋃ p : Σ l : ℕ, Fin l, (e : X → X)^[p.2.1] '' returnTimeSlice e B₀ p.1
    have hUC_sub : (⋃ p : Σ l : ℕ, Fin l, (e : X → X)^[p.2.1] '' returnTimeSlice e S_C p.1) ⊆
        U_B₀ := iUnion_mono fun p ↦ image_mono fun x hx ↦ ⟨Or.inl hx.1, by
      dsimp only [B₀]; rw [firstReturnTime_union_eq_left hSat_disj hx.1]; exact hx.2⟩
    have hUD_sub : (⋃ p : Σ l : ℕ, Fin l, (e : X → X)^[p.2.1] '' returnTimeSlice e S_D p.1) ⊆
        U_B₀ := iUnion_mono fun p ↦ image_mono fun x hx ↦ ⟨Or.inr hx.1, by
      dsimp only [B₀]; rw [union_comm, firstReturnTime_union_eq_left hSat_disj.symm hx.1]
      exact hx.2⟩
    have hC_zero : ν (C' \ U_B₀) = 0 := by
      have h1 : ν (C' \ ⋃ p : Σ l : ℕ, Fin l,
          (e : X → X)^[p.2.1] '' returnTimeSlice e S_C p.1) = 0 := by
        have h2 := hS_C_cov
        rw [Measure.restrict_apply (MeasurableSet.univ.diff (MeasurableSet.iUnion
          (measurableSet_kakutaniTower_cell e hS_C_meas)))] at h2
        have hset : (Set.univ \ ⋃ p : Σ l : ℕ, Fin l,
            (e : X → X)^[p.2.1] '' returnTimeSlice e S_C p.1) ∩ C' =
            C' \ ⋃ p : Σ l : ℕ, Fin l, (e : X → X)^[p.2.1] '' returnTimeSlice e S_C p.1 := by
          ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_univ, true_and]; exact and_comm
        rwa [hset] at h2
      exact measure_mono_null (sdiff_subset_sdiff_right hUC_sub) h1
    have hD_zero : ν (D' \ U_B₀) = 0 := by
      rw [sdiff_eq_empty.mpr (hD'_cov.trans hUD_sub), measure_empty]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null hCD'_union (measure_union_null hC_zero hD_zero))
    by_cases hxCD : x ∈ C' ∪ D'
    · rcases hxCD with hxC' | hxD'
      · exact Or.inr (Or.inl ⟨hxC', hx.2⟩)
      · exact Or.inr (Or.inr ⟨hxD', hx.2⟩)
    · exact Or.inl ⟨trivial, hxCD⟩

/-- **Infinite $\sigma$-Finite Kakutani Tower Avoiding `A` with Finite-Measure Levels**:
for an aperiodic $\sigma$-finite measure-preserving measurable equivalence `T : X ≃ᵐ X` on a
standard Borel space `(X, μ)` admitting no nontrivial finite-measure strictly invariant subset,
every finite-measure measurable set `A` and height `H : ℕ` admit a Kakutani tower `B : ℕ → Set X`
with every base `B h` (and hence every rung `(T : X → X)^[i] '' B h`) of finite `μ`-measure,
`B h = ∅` for `h ≤ H`, pairwise disjoint levels covering `X` up to a `μ`-null set, and top
rungs `(T : X → X)^[h] '' B h` disjoint from `A` for all `h : ℕ`. -/
theorem exists_kakutani_tower_disjoint_top_finite_base {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [SigmaFinite μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (hAperi : IsAperiodic T μ)
    (hNoFinInv : ∀ I : Set X, MeasurableSet I → μ I < ⊤ → T ⁻¹' I = I → μ I = 0)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A < ⊤) (H : ℕ) :
    ∃ B : ℕ → Set X,
      (∀ h : ℕ, MeasurableSet (B h)) ∧
      (∀ h : ℕ, μ (B h) < ⊤) ∧
      (∀ h : ℕ, h ≤ H → B h = ∅) ∧
      Pairwise (Disjoint on fun p : Σ h : ℕ, Fin (h + 1) ↦ (T : X → X)^[p.2.1] '' B p.1) ∧
      μ (Set.univ \ ⋃ p : Σ h : ℕ, Fin (h + 1), (T : X → X)^[p.2.1] '' B p.1) = 0 ∧
      (∀ h : ℕ, Disjoint ((T : X → X)^[h] '' B h) A) := by
  classical
  have := hAperi
  let emb := embeddingReal X
  have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal X
  let G : Set X := Set.univ \ ((T : X → X) '' A)
  have hG_meas : MeasurableSet G :=
    MeasurableSet.univ.diff (T.measurableEmbedding.measurableSet_image.mpr hA)
  have hGc_lt : μ Gᶜ < ⊤ := by
    have hpre : T.symm ⁻¹' A = Gᶜ := by
      ext x; simp only [G, mem_preimage, mem_compl_iff, Set.mem_sdiff, mem_univ, true_and, not_not,
        mem_image]
      exact ⟨fun hx ↦ ⟨T.symm x, hx, T.apply_symm_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, T.symm_apply_apply]; exact hy⟩
    rw [← hpre, (hT.symm T).measure_preimage hA.nullMeasurableSet]; exact hμA
  let F_fwd : Set X := {x : X | ∀ n : ℕ, 1 ≤ n → (T : X → X)^[n] x ∉ G}
  let F_bwd : Set X := {x : X | ∀ n : ℕ, 1 ≤ n → (T.symm : X → X)^[n] x ∉ G}
  have hF_fwd_meas : MeasurableSet F_fwd := by
    rw [show F_fwd = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), (T : X → X)^[n] ⁻¹' Gᶜ by ext; simp [F_fwd]]
    exact MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (T.measurable.iterate n) hG_meas.compl
  have hF_bwd_meas : MeasurableSet F_bwd := by
    rw [show F_bwd = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), (T.symm : X → X)^[n] ⁻¹' Gᶜ by ext; simp [F_bwd]]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (T.symm.measurable.iterate n) hG_meas.compl
  have hPer_meas : MeasurableSet (Function.periodicPts (T : X → X)) := by
    rw [show Function.periodicPts (T : X → X) =
        ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x : X | emb ((T : X → X)^[n] x) = emb x} by
      ext x; simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
        mem_iUnion, mem_ofPred_eq, hemb.injective.eq_iff, gt_iff_lt, Nat.one_le_iff_ne_zero,
        Nat.pos_iff_ne_zero, exists_prop]]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_eq_fun (hemb.measurable.comp (T.measurable.iterate n)) hemb.measurable
  let N_bad : Set X := orbitSaturation T (F_fwd ∪ F_bwd) ∪ Function.periodicPts (T : X → X)
  have hN_bad_meas : MeasurableSet N_bad :=
    (measurableSet_orbitSaturation T (hF_fwd_meas.union hF_bwd_meas)).union hPer_meas
  have hN_bad_zero : μ N_bad = 0 := by
    have hU0 : μ (F_fwd ∪ F_bwd) = 0 := measure_union_null
      (measure_eq_zero_of_forall_iterate_notMem T hT hNoFinInv hG_meas hGc_lt)
      (measure_eq_zero_of_forall_symm_iterate_notMem T hT hNoFinInv hG_meas hGc_lt)
    have hSat0 : μ (orbitSaturation T (F_fwd ∪ F_bwd)) = 0 := by
      rw [orbitSaturation_def]; exact measure_union_null
        (measure_iUnion_null fun n ↦
          measurableEquiv_iterate_image_null T hT n (hF_fwd_meas.union hF_bwd_meas) hU0)
        (measure_iUnion_null fun n ↦
          measurableEquiv_iterate_image_null T.symm (hT.symm T) n
            (hF_fwd_meas.union hF_bwd_meas) hU0)
    exact measure_union_null hSat0 (IsAperiodic.measure_periodicPts (T := (T : X → X)) (μ := μ))
  have hPer_inv : T ⁻¹' Function.periodicPts (T : X → X) = Function.periodicPts (T : X → X) := by
    ext x; simp only [mem_preimage, Function.mem_periodicPts, Function.IsPeriodicPt,
      Function.IsFixedPt]
    refine ⟨fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, T.injective ?_⟩, fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, ?_⟩⟩
    · rw [← iterate_succ_apply (T : X → X) n x, iterate_succ_apply' (T : X → X) n x] at hnx
      exact hnx
    · rw [← iterate_succ_apply (T : X → X) n x, iterate_succ_apply' (T : X → X) n x, hnx]
  have hN_bad_inv : T ⁻¹' N_bad = N_bad := by
    rw [preimage_union, preimage_orbitSaturation, hPer_inv]
  have hN_bad_symm_inv : T.symm ⁻¹' N_bad = N_bad := by
    ext x; have h1 : T.symm x ∈ T ⁻¹' N_bad ↔ T.symm x ∈ N_bad := by rw [hN_bad_inv]
    simpa [mem_preimage] using h1.symm
  let G₀ : Set X := G \ N_bad
  have hG₀_meas : MeasurableSet G₀ := hG_meas.diff hN_bad_meas
  have hG₀_ret : ∀ x ∈ G₀, firstReturnTime T G₀ x ≠ ⊤ := fun x ⟨_, hxN⟩ ↦
    firstReturnTime_sdiff_ne_top T.toEquiv hN_bad_inv hxN (by
      have hnot : ¬ ∀ n : ℕ, 1 ≤ n → (T : X → X)^[n] x ∉ G := fun h ↦
        hxN (Or.inl (subset_orbitSaturation T _ (Or.inl h)))
      push Not at hnot; exact hnot)
  have hG₀_symm_ret : ∀ x ∈ G₀, firstReturnTime T.symm G₀ x ≠ ⊤ := fun x ⟨_, hxN⟩ ↦
    firstReturnTime_sdiff_ne_top T.symm.toEquiv hN_bad_symm_inv hxN (by
      have hnot : ¬ ∀ n : ℕ, 1 ≤ n → (T.symm : X → X)^[n] x ∉ G := fun h ↦
        hxN (Or.inl (subset_orbitSaturation T _ (Or.inr h)))
      push Not at hnot; exact hnot)
  let eG : X ≃ᵐ X :=
    { toEquiv := ⟨G₀.piecewise (inducedMap T G₀) id, G₀.piecewise (inducedMap T.symm G₀) id,
        induced_leftInverse T.toEquiv hG₀_ret, induced_leftInverse T.symm.toEquiv hG₀_symm_ret⟩
      measurable_toFun :=
        Measurable.piecewise hG₀_meas (measurable_inducedMap T.measurable hG₀_meas) measurable_id
      measurable_invFun := Measurable.piecewise hG₀_meas
        (measurable_inducedMap T.symm.measurable hG₀_meas) measurable_id }
  let ν : Measure X := μ.restrict G₀
  have hG₀c_ν : ν G₀ᶜ = 0 := by
    rw [Measure.restrict_apply hG₀_meas.compl, compl_inter_self, measure_empty]
  have heG_mp : MeasurePreserving eG ν ν :=
    measurePreserving_inducedEquiv T hT hG₀_meas hG₀_ret hG₀_symm_ret eG
      (fun x hx ↦ piecewise_eq_of_mem _ _ _ hx)
  have heG_ap : IsAperiodic eG ν := by
    rw [isAperiodic_iff_measure_periodicPts_eq_zero]
    refine measure_mono_null (fun x ⟨k, hk1, hkx⟩ ↦ ?_) hG₀c_ν
    intro hxG₀
    obtain ⟨_, hTime_lt, hEq_eG, _⟩ :=
      eGTime_spec T.toEquiv hG₀_ret eG (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) hxG₀
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    exact hxG₀.2 (Or.inr ⟨eGTime T G₀ x (j + 1),
      lt_of_le_of_lt (Nat.zero_le _) (hTime_lt j), (hEq_eG (j + 1)).symm.trans hkx⟩)
  obtain ⟨B₀, hB₀_sub, hB₀_meas, hB₀_ret, hB₀_slice_lt, hB₀_cov⟩ :=
    sigmaFinite_exists_finite_slice_kakutaniTower_cover eG heG_mp heG_ap hG₀_meas hG₀c_ν
      (fun x hx ↦ piecewise_eq_of_notMem _ _ _ hx) (K := H + 2) (by omega)
  let B : ℕ → Set X := fun h ↦ returnTimeSlice T B₀ (h + 1)
  refine ⟨B, fun h ↦ measurableSet_returnTimeSlice T.measurable hB₀_meas (h + 1), fun h ↦ ?_,
    fun h hh ↦ eq_empty_iff_forall_notMem.mpr fun x ⟨hxB₀, hret⟩ ↦ ?_,
    fun p₁ p₂ hne ↦ ?_, ?_, fun h ↦ Set.disjoint_left.mpr fun z ⟨x, hx, hzx⟩ hzA ↦ ?_⟩
  · have hsub : B h ⊆ ⋃ l ∈ Finset.range (h + 2), returnTimeSlice eG B₀ l := by
      rintro x ⟨hxB₀, hret⟩
      have hle := firstReturnTime_induced_le T.toEquiv hB₀_sub hG₀_ret eG
        (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) hxB₀
      change firstReturnTime (⇑T.toEquiv) B₀ x = _ at hret; rw [hret] at hle
      have hne : firstReturnTime eG B₀ x ≠ ⊤ := fun htop ↦ by simp [htop] at hle
      cases hret_eG : firstReturnTime eG B₀ x using ENat.recTopCoe with
      | top => exact (hne hret_eG).elim
      | coe l =>
        rw [hret_eG, Nat.cast_le] at hle
        exact mem_iUnion₂.mpr ⟨l, Finset.mem_range.mpr (by omega), hxB₀, hret_eG⟩
    have hμ_eq_ν : μ (B h) = ν (B h) := by
      rw [Measure.restrict_apply (measurableSet_returnTimeSlice T.measurable hB₀_meas (h + 1)),
        inter_eq_left.mpr (fun _ hx ↦ hB₀_sub hx.1 : B h ⊆ G₀)]
    rw [hμ_eq_ν]; exact (measure_mono hsub).trans_lt
      ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun l _ ↦ hB₀_slice_lt l))
  · change firstReturnTime (⇑T.toEquiv) B₀ x = _ at hret
    have hH2 : ((H + 2 : ℕ) : ℕ∞) ≤ ((h + 1 : ℕ) : ℕ∞) :=
      (hB₀_ret x hxB₀).trans ((firstReturnTime_induced_le T.toEquiv hB₀_sub hG₀_ret eG
        (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) hxB₀).trans hret.le)
    rw [Nat.cast_le] at hH2; omega
  · let f : (Σ h : ℕ, Fin (h + 1)) → (Σ l : ℕ, Fin l) := fun p ↦ ⟨p.1 + 1, p.2⟩
    have hf_inj : Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by cases heq; rfl
    exact pairwise_disjoint_kakutaniTower T.injective B₀ (hf_inj.ne hne)
  · let U_eG := ⋃ p : Σ l : ℕ, Fin l, (eG : X → X)^[p.2.1] '' returnTimeSlice eG B₀ p.1
    have hU_eG_meas : MeasurableSet U_eG :=
      MeasurableSet.iUnion (measurableSet_kakutaniTower_cell eG hB₀_meas)
    have hG₀_diff0 : μ (G₀ \ U_eG) = 0 := by
      have h1 : ν (Set.univ \ U_eG) = 0 := hB₀_cov
      rw [Measure.restrict_apply (MeasurableSet.univ.diff hU_eG_meas)] at h1
      have hset : (Set.univ \ U_eG) ∩ G₀ = G₀ \ U_eG := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_univ, true_and]; exact and_comm
      rwa [hset] at h1
    refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null hN_bad_zero
      (measure_iUnion_null fun m ↦
        measurableEquiv_iterate_image_null T hT m (hG₀_meas.diff hU_eG_meas) hG₀_diff0))
    by_contra hnot; have hz_nN : z ∉ N_bad := fun h ↦ hnot (Or.inl h)
    have hex_m : ∃ m : ℕ, (T.symm : X → X)^[m] z ∈ G₀ := by
      by_cases hzG₀ : z ∈ G₀
      · exact ⟨0, hzG₀⟩
      · have hnot_bwd : ¬ ∀ m : ℕ, 1 ≤ m → (T.symm : X → X)^[m] z ∉ G := fun h ↦
          hz_nN (Or.inl (subset_orbitSaturation T _ (Or.inr h)))
        push Not at hnot_bwd; obtain ⟨m, _, hmG⟩ := hnot_bwd
        refine ⟨m, hmG, fun hmN ↦ hz_nN ?_⟩
        have hpre := zpow_preimage_eq_of_preimage_eq T.symm.toEquiv hN_bad_symm_inv m
        rw [zpow_natCast, Equiv.Perm.coe_pow] at hpre; exact hpre ▸ hmN
    let m₀ := Nat.find hex_m; let y := (T.symm : X → X)^[m₀] z
    have hyG₀ : y ∈ G₀ := Nat.find_spec hex_m
    have hyUeG : y ∈ U_eG := by_contra fun hy_nU ↦
      hnot (Or.inr (mem_iUnion.mpr ⟨m₀, y, ⟨hyG₀, hy_nU⟩, equiv_iterate_symm_apply T.toEquiv m₀ z⟩))
    rcases mem_iUnion.mp hyUeG with ⟨⟨l, k⟩, x, ⟨hxB₀, hret_eG⟩, hy_eq⟩
    obtain ⟨hmem_eG, hTime_lt, hEq_eG, hgap⟩ :=
      eGTime_spec T.toEquiv hG₀_ret eG (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) (hB₀_sub hxB₀)
    let t := eGTime T G₀ x
    have hTime_lt' : ∀ j : ℕ, t j < t (j + 1) := hTime_lt
    have hEq_eG' : ∀ j : ℕ, (eG : X → X)^[j] x = (T : X → X)^[t j] x := hEq_eG
    have hl1 : 1 ≤ l := (firstReturnTime_eq_nat_iff.mp hret_eG).1
    have htl1 : 1 ≤ t l := hl1.trans (eGTime_ge_self T.toEquiv hG₀_ret eG
      (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy) (hB₀_sub hxB₀) l)
    have hret_T : firstReturnTime T B₀ x = (t l : ℕ∞) := by
      refine firstReturnTime_eq_nat_iff.mpr ⟨htl1, ?_, fun s hs1 hsl hsB₀ ↦ ?_⟩
      · rw [← hEq_eG' l]; exact (firstReturnTime_eq_nat_iff.mp hret_eG).2.1
      · have hex_j : ∃ j : ℕ, s ≤ t j := ⟨l, hsl.le⟩
        let j := Nat.find hex_j
        have hj_pos : 1 ≤ j := by
          by_contra hj0; have h0 : s ≤ t 0 := (show j = 0 by omega) ▸ Nat.find_spec hex_j
          change s ≤ 0 at h0; omega
        have hj_le : j ≤ l := Nat.find_min' hex_j hsl.le
        have hj_prev : t (j - 1) < s := lt_of_not_ge (Nat.find_min hex_j (by omega))
        by_cases hs_eq : s = t j
        · have hj_lt : j < l := by
            by_contra hge; rw [hs_eq, show j = l by omega] at hsl; exact lt_irrefl _ hsl
          rw [hs_eq, ← hEq_eG' j] at hsB₀
          exact (firstReturnTime_eq_nat_iff.mp hret_eG).2.2 j hj_pos hj_lt hsB₀
        · exact hgap (j - 1) s hj_prev (by
            rw [show (j - 1) + 1 = j by omega]
            exact lt_of_le_of_ne (Nat.find_spec hex_j) hs_eq) (hB₀_sub hsB₀)
    have hm₀_lt : t k.1 + m₀ < t (k.1 + 1) := by
      by_contra hge; have hle : t (k.1 + 1) ≤ t k.1 + m₀ := not_lt.mp hge
      let d : ℕ := (t k.1 + m₀) - t (k.1 + 1)
      have hd_lt : d < m₀ := by have hlt := hTime_lt' k.1; dsimp only [d]; omega
      have hd_eq : (T.symm : X → X)^[d] z = (eG : X → X)^[k.1 + 1] x := by
        have hz_eq : z = (T : X → X)^[t k.1 + m₀] x := by
          rw [add_comm (t k.1) m₀, iterate_add_apply, ← hEq_eG' k.1]
          dsimp only at hy_eq; rw [hy_eq]; exact (equiv_iterate_symm_apply T.toEquiv m₀ z).symm
        rw [hz_eq, show t k.1 + m₀ = d + t (k.1 + 1) by omega, iterate_add_apply]
        exact (equiv_symm_iterate_apply T.toEquiv d ((T : X → X)^[t (k.1 + 1)] x)).trans
          (hEq_eG' (k.1 + 1)).symm
      exact Nat.find_min hex_m hd_lt (hd_eq ▸ hmem_eG (k.1 + 1))
    have htk_le : t (k.1 + 1) ≤ t l :=
      (strictMono_nat_of_lt_succ hTime_lt').monotone (Nat.succ_le_of_lt k.2)
    obtain ⟨h, hh_eq⟩ := Nat.exists_eq_add_of_le' htl1
    refine hz.2 (mem_iUnion.mpr ⟨⟨h, ⟨t k.1 + m₀, by omega⟩⟩, x, ⟨hxB₀, hh_eq ▸ hret_T⟩, ?_⟩)
    dsimp only at hy_eq ⊢; rw [add_comm (t k.1) m₀, iterate_add_apply, ← hEq_eG' k.1, hy_eq]
    exact equiv_iterate_symm_apply T.toEquiv m₀ z
  · subst hzx
    have hTz_mem : (T : X → X)^[h + 1] x ∈ B₀ := (firstReturnTime_eq_nat_iff.mp hx.2).2.1
    rw [iterate_succ_apply' (T : X → X) h x] at hTz_mem
    exact (hB₀_sub hTz_mem).1.2 ⟨(T : X → X)^[h] x, hzA, rfl⟩

section Witnesses

private noncomputable def addOneRealMeasurableEquiv : ℝ ≃ᵐ ℝ :=
  (Homeomorph.addRight (1 : ℝ)).toMeasurableEquiv

private lemma isAperiodic_addOneReal : IsAperiodic addOneRealMeasurableEquiv (volume : Measure ℝ)
    := by
  rw [isAperiodic_iff_measure_periodicPts_eq_zero]
  suffices Function.periodicPts (addOneRealMeasurableEquiv : ℝ → ℝ) = ∅ by rw [this, measure_empty]
  ext x; simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    mem_empty_iff_false, iff_false, not_exists, not_and]
  intro n hn hnx
  have hiter : ∀ k : ℕ, (addOneRealMeasurableEquiv : ℝ → ℝ)^[k] x = x + k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [iterate_succ_apply', ih]; change (x + k) + 1 = x + (k + 1 : ℕ); push_cast; ring
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith [hiter n]

private lemma noFinInv_addOneReal : ∀ I : Set ℝ, MeasurableSet I → (volume : Measure ℝ) I < ⊤ →
    addOneRealMeasurableEquiv ⁻¹' I = I → (volume : Measure ℝ) I = 0 := by
  intro I hIm hIlt hIinv
  have hnat : ∀ k : ℕ, (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' I = I := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      ext x; have h1 := Set.ext_iff.mp hIinv (x + k); have h2 := Set.ext_iff.mp ih x
      simp only [mem_preimage] at h1 h2 ⊢; change (x + (k : ℝ)) + 1 ∈ I ↔ x + (k : ℝ) ∈ I at h1
      rw [Nat.cast_succ, show x + ((k : ℝ) + 1) = (x + (k : ℝ)) + 1 by ring]; exact h1.trans h2
  have hinv_int : ∀ n : ℤ, (fun x : ℝ ↦ x + (n : ℝ)) ⁻¹' I = I := fun n ↦ by
    ext x; let m : ℕ := n.natAbs; let p : ℕ := (n + (m : ℤ)).toNat
    have hp : (p : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have h1 := Set.ext_iff.mp (hnat m) (x + n); have h2 := Set.ext_iff.mp (hnat p) x
    simp only [mem_preimage] at h1 h2 ⊢
    rw [← h1, show (x + (n : ℝ)) + (m : ℝ) = x + (p : ℝ) by linarith [hp], h2]
  have hI_sum : (volume : Measure ℝ) I = ∑' _n : ℤ, (volume : Measure ℝ) (I ∩ Ico (0 : ℝ) 1) := by
    have hJ_disj : Pairwise (Disjoint on fun n : ℤ ↦ I ∩ Ico (n : ℝ) ((n : ℝ) + 1)) :=
      fun m n hmn ↦ Set.disjoint_left.mpr fun x ⟨_, hxm⟩ ⟨_, hxn⟩ ↦ hmn (le_antisymm
        (Int.lt_add_one_iff.mp (by exact_mod_cast lt_of_le_of_lt hxm.1 hxn.2))
        (Int.lt_add_one_iff.mp (by exact_mod_cast lt_of_le_of_lt hxn.1 hxm.2)))
    have hJ_union : (⋃ n : ℤ, I ∩ Ico (n : ℝ) ((n : ℝ) + 1)) = I := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_Ico]
      exact ⟨fun ⟨_, hxI, _⟩ ↦ hxI, fun hxI ↦ ⟨⌊x⌋, hxI, Int.floor_le x, Int.lt_floor_add_one x⟩⟩
    conv_lhs => rw [← hJ_union, measure_iUnion hJ_disj fun n ↦ hIm.inter measurableSet_Ico]
    refine tsum_congr fun n ↦ ?_
    have hpre : (fun x : ℝ ↦ x + (n : ℝ)) ⁻¹' (I ∩ Ico (n : ℝ) ((n : ℝ) + 1)) =
      I ∩ Ico (0 : ℝ) 1 := by
      rw [preimage_inter, hinv_int n]; congr 1; ext x; simp only [mem_preimage, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hpre, measure_preimage_add_right]
  have h0 : (volume : Measure ℝ) (I ∩ Ico (0 : ℝ) 1) = 0 := by
    by_contra hne; exact hIlt.ne (hI_sum.trans (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℤ) hne))
  rw [hI_sum, h0, tsum_zero]

/-- Positive witness on `(ℝ, volume)`: unit translation `x ↦ x + 1` admits Kakutani towers of
every minimum height `H` with finite-measure bases `B h` and top rungs avoiding `A`. -/
theorem exists_kakutani_tower_disjoint_top_finite_base_add_one_real
    {A : Set ℝ} (hA : MeasurableSet A) (hμA : (volume : Measure ℝ) A < ⊤) (H : ℕ) :
    ∃ B : ℕ → Set ℝ,
      (∀ h : ℕ, MeasurableSet (B h)) ∧ (∀ h : ℕ, (volume : Measure ℝ) (B h) < ⊤) ∧
      (∀ h : ℕ, h ≤ H → B h = ∅) ∧
      Pairwise (Disjoint on fun p : Σ h : ℕ, Fin (h + 1) ↦ (fun x : ℝ ↦ x + 1)^[p.2.1] '' B p.1) ∧
      (volume : Measure ℝ)
        (Set.univ \ ⋃ p : Σ h : ℕ, Fin (h + 1), (fun x : ℝ ↦ x + 1)^[p.2.1] '' B p.1) = 0 ∧
      (∀ h : ℕ, Disjoint ((fun x : ℝ ↦ x + 1)^[h] '' B h) A) :=
  exists_kakutani_tower_disjoint_top_finite_base addOneRealMeasurableEquiv
    (measurePreserving_add_right volume (1 : ℝ)) isAperiodic_addOneReal noFinInv_addOneReal hA hμA H

/-- Negative witness on `(ℝ, volume)`: the identity map `id` admits no Kakutani tower of height
`> 1` covering `ℝ` up to a `volume`-null set, even without the finite-base requirement. -/
theorem not_exists_kakutani_tower_finite_base_id_real :
    ¬ ∃ B : ℕ → Set ℝ,
      (∀ h : ℕ, (volume : Measure ℝ) (B h) < ⊤) ∧ (∀ h : ℕ, h ≤ 1 → B h = ∅) ∧
      Pairwise (Disjoint on fun p : Σ h : ℕ, Fin (h + 1) ↦ (id : ℝ → ℝ)^[p.2.1] '' B p.1) ∧
      (volume : Measure ℝ)
        (Set.univ \ ⋃ p : Σ h : ℕ, Fin (h + 1), (id : ℝ → ℝ)^[p.2.1] '' B p.1) = 0 :=
  fun ⟨B, _, hB0, hdisj, hcov⟩ ↦
    not_exists_kakutani_tower_height_gt_one_id_real ⟨B, hB0, hdisj, hcov⟩

end Witnesses
end FiniteBaseKakutaniTower
end MeasureTheory
