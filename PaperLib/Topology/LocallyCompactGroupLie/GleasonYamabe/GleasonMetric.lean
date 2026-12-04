/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
public import Mathlib.MeasureTheory.Group.ModularCharacter

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Gleason Weight Functions and Left-Convolution Operator Estimates

This module develops two-sided weighted Gleason smoothing functions and left-convolution operator
estimates on arbitrary locally compact Hausdorff topological groups, together with the
`GleasonLength` structure and the NSS non-rapid escape lemma.

## Main Results

- `TopologicalGroup.GleasonLength`: continuous right-invariant subadditive length inducing the
  identity topology with linear escape and quadratic commutator bounds.
- `TopologicalGroup.nss_no_rapid_escape`: compactness escape-rate control in any NSS group.
- `TopologicalGroup.gleasonWeightFun`: two-sided weighted Gleason smoothing function associated to
  any symmetric weight function on an arbitrary locally compact Hausdorff group.
- `TopologicalGroup.abs_convLeft_leftTrans_sub_le`: exact telescoping difference-quotient bound for
  left Haar convolution composed with `L_w - I`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Pointwise Topology NNReal ENNReal

namespace TopologicalGroup

/-- A right-invariant Gleason length function `len : G → ℝ` on a topological group `G`, inducing
the identity neighborhood filter and satisfying both Gleason's linear escape estimate and his
quadratic commutator estimate. -/
structure GleasonLength (G : Type*) [Group G] [TopologicalSpace G] where
  /-- Length function `g ↦ d(g, 1)`. -/
  len : G → ℝ
  len_nonneg : ∀ g, 0 ≤ len g
  len_one : len 1 = 0
  len_inv : ∀ g, len g⁻¹ = len g
  len_mul_le : ∀ g h, len (g * h) ≤ len g + len h
  continuous_len : Continuous len
  tendsto_len_nhds_one : ∀ U ∈ 𝓝 (1 : G), ∃ δ > 0, ∀ g, len g < δ → g ∈ U
  /-- Escape radius `r₀ > 0`. -/
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  /-- Escape lower-bound constant `c₀ > 0`. -/
  c₀ : ℝ
  hc₀_pos : 0 < c₀
  escape : ∀ (g : G) (n : ℕ), 0 < n → (∀ j ≤ n, len (g ^ j) ≤ r₀) →
    c₀ * (n : ℝ) * len g ≤ r₀
  /-- Quadratic commutator constant `C₀ ≥ 0`. -/
  C₀ : ℝ
  hC₀_nonneg : 0 ≤ C₀
  commutator_le : ∀ g h : G, len g ≤ r₀ → len h ≤ r₀ →
    len (g * h * g⁻¹ * h⁻¹) ≤ C₀ * len g * len h

namespace GleasonLength

variable {G : Type*} [Group G] [TopologicalSpace G] (L : GleasonLength G)

/-- Multi-scale escape bound derived from the fixed-radius escape property: if `g ^ j` has length
at most `M ≤ r₀ / 2` for all `j ≤ k`, then `len g ≤ (4 / c₀) * M / k`. -/
theorem escape_le_of_forall_pow_le {g : G} {k : ℕ} {M : ℝ} (hk : 0 < k) (hM_nn : 0 ≤ M)
    (hM_le : M ≤ L.r₀ / 2) (hpow : ∀ j ≤ k, L.len (g ^ j) ≤ M) :
    L.c₀ / 4 * (k : ℝ) * L.len g ≤ M := by
  by_cases hM0 : M = 0
  · subst hM0
    have h1 : L.len g ≤ 0 := by
      simpa using hpow 1 hk
    have h0 : L.len g = 0 := le_antisymm h1 (L.len_nonneg g)
    simp [h0]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    set m : ℕ := Nat.floor (L.r₀ / (2 * M))
    have hratio : 1 ≤ L.r₀ / (2 * M) := by
      rw [one_le_div (by positivity)]
      linarith
    have hm_pos : 0 < m := Nat.floor_pos.mpr hratio
    have hm_le : (m : ℝ) ≤ L.r₀ / (2 * M) := Nat.floor_le (by positivity)
    have hlt_m1 : L.r₀ / (2 * M) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_ge : L.r₀ / (4 * M) ≤ (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have h1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      have h2 : L.r₀ / (2 * M) ≤ 2 * (m : ℝ) := le_trans hlt_m1.le h1
      have h3 : L.r₀ / (4 * M) = (L.r₀ / (2 * M)) / 2 := by ring
      linarith
    have hpow_mk : ∀ i ≤ m * k, L.len (g ^ i) ≤ L.r₀ := by
      intro i hi
      let q := i / k
      let r := i % k
      have hqr : q * k + r = i := by
        simpa [mul_comm] using Nat.div_add_mod i k
      have hq_le : q ≤ m := by
        exact Nat.div_le_of_le_mul (by simpa [mul_comm] using hi)
      have hr_lt : r < k := Nat.mod_lt i hk
      have hdecomp : g ^ i = (g ^ k) ^ q * g ^ r := by
        rw [← pow_mul, ← pow_add, mul_comm k q, hqr]
      have hpow_sub : ∀ (a : G) (n : ℕ), L.len (a ^ n) ≤ (n : ℝ) * L.len a := by
        intro a n
        induction n with
        | zero => simp [L.len_one]
        | succ n ih =>
            rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
            exact (L.len_mul_le _ _).trans (add_le_add ih le_rfl)
      calc L.len (g ^ i)
          = L.len ((g ^ k) ^ q * g ^ r) := by rw [hdecomp]
        _ ≤ L.len ((g ^ k) ^ q) + L.len (g ^ r) := L.len_mul_le _ _
        _ ≤ (q : ℝ) * L.len (g ^ k) + M := add_le_add (hpow_sub _ _) (hpow r hr_lt.le)
        _ ≤ (m : ℝ) * M + M := by
            have hqR : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hq_le
            have hgk : L.len (g ^ k) ≤ M := hpow k le_rfl
            nlinarith [L.len_nonneg (g ^ k)]
        _ ≤ (L.r₀ / (2 * M)) * M + L.r₀ / 2 := by
            gcongr
        _ = L.r₀ := by
            have hMne : M ≠ 0 := hM_pos.ne'
            field_simp [hMne]
            ring
    have hesc := L.escape g (m * k) (Nat.mul_pos hm_pos hk) hpow_mk
    rw [Nat.cast_mul] at hesc
    have hmul : L.c₀ * (L.r₀ / (4 * M)) * (k : ℝ) * L.len g ≤ L.r₀ := by
      have h1 : L.c₀ * (L.r₀ / (4 * M)) ≤ L.c₀ * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_ge L.hc₀_pos.le
      have h2 : L.c₀ * (L.r₀ / (4 * M)) * (k : ℝ) * L.len g ≤
          L.c₀ * ((m : ℝ) * (k : ℝ)) * L.len g := by
        have hkn : 0 ≤ (k : ℝ) * L.len g := mul_nonneg (Nat.cast_nonneg k) (L.len_nonneg g)
        calc L.c₀ * (L.r₀ / (4 * M)) * (k : ℝ) * L.len g
            = (L.c₀ * (L.r₀ / (4 * M))) * ((k : ℝ) * L.len g) := by ring
          _ ≤ (L.c₀ * (m : ℝ)) * ((k : ℝ) * L.len g) := mul_le_mul_of_nonneg_right h1 hkn
          _ = L.c₀ * ((m : ℝ) * (k : ℝ)) * L.len g := by ring
      exact h2.trans hesc
    have hr₀_pos := L.hr₀_pos
    have hfinal : L.r₀ * (L.c₀ / 4 * (k : ℝ) * L.len g) ≤ L.r₀ * M := by
      have hMne : M ≠ 0 := hM_pos.ne'
      have hstep : (L.c₀ * (L.r₀ / (4 * M)) * (k : ℝ) * L.len g) * M ≤ L.r₀ * M :=
        mul_le_mul_of_nonneg_right hmul hM_pos.le
      calc L.r₀ * (L.c₀ / 4 * (k : ℝ) * L.len g)
          = (L.c₀ * (L.r₀ / (4 * M)) * (k : ℝ) * L.len g) * M := by
              field_simp [hMne]
        _ ≤ L.r₀ * M := hstep
    exact le_of_mul_le_mul_left hfinal hr₀_pos

end GleasonLength

section SetPowAndEscape

variable {G : Type*} [Group G]

/-- Recursive `n`-fold pointwise product of a subset `S ⊆ G`: `setPow S 0 = {1}` and
`setPow S (n + 1) = setPow S n * S`. -/
def setPow (S : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => setPow S n * S

@[simp]
theorem setPow_zero (S : Set G) : setPow S 0 = {1} := rfl

@[simp]
theorem setPow_succ (S : Set G) (n : ℕ) : setPow S (n + 1) = setPow S n * S := rfl

theorem setPow_one (S : Set G) : setPow S 1 = S := by
  simp [setPow]

theorem setPow_add (S : Set G) (m n : ℕ) : setPow S (m + n) = setPow S m * setPow S n := by
  induction n with
  | zero => simp [setPow]
  | succ n ih =>
      rw [← Nat.add_assoc, setPow_succ, setPow_succ, ih, mul_assoc]

theorem one_mem_setPow {S : Set G} (h1 : (1 : G) ∈ S) : ∀ n, (1 : G) ∈ setPow S n
  | 0 => rfl
  | n + 1 => by
      simpa [setPow] using Set.mul_mem_mul (one_mem_setPow h1 n) h1

theorem setPow_mono {S T : Set G} (h : S ⊆ T) : ∀ n, setPow S n ⊆ setPow T n
  | 0 => subset_rfl
  | n + 1 => Set.mul_subset_mul (setPow_mono h n) h

theorem setPow_mono_le {S : Set G} (h1 : (1 : G) ∈ S) {m n : ℕ} (hmn : m ≤ n) :
    setPow S m ⊆ setPow S n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [setPow_add]
  intro x hx
  simpa using Set.mul_mem_mul hx (one_mem_setPow h1 k)

theorem pow_mem_setPow {S : Set G} {g : G} (hg : g ∈ S) : ∀ n, g ^ n ∈ setPow S n
  | 0 => by simp [setPow]
  | n + 1 => by
      rw [pow_succ, setPow_succ]
      exact Set.mul_mem_mul (pow_mem_setPow hg n) hg

theorem setPow_mul_mem {S : Set G} {m n : ℕ} {x y : G} (hx : x ∈ setPow S m)
    (hy : y ∈ setPow S n) : x * y ∈ setPow S (m + n) := by
  rw [setPow_add]
  exact Set.mul_mem_mul hx hy

theorem inv_mem_setPow {S : Set G} (hsym : S⁻¹ = S) :
    ∀ {n : ℕ} {x : G}, x ∈ setPow S n → x⁻¹ ∈ setPow S n
  | 0, x, hx => by
      simp only [setPow_zero, mem_singleton_iff] at hx ⊢
      simp [hx]
  | n + 1, x, hx => by
      rw [setPow_succ] at hx
      rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
      have hb' : b⁻¹ ∈ S := by
        rw [← hsym]
        exact Set.inv_mem_inv.mpr hb
      have ha' : a⁻¹ ∈ setPow S n := inv_mem_setPow hsym ha
      rw [mul_inv_rev, show n + 1 = 1 + n by omega, setPow_add, setPow_one]
      exact Set.mul_mem_mul hb' ha'

theorem zpow_mem_setPow {S : Set G} (hsym : S⁻¹ = S) {k : ℕ} {x : G}
    (hx : x ∈ setPow S k) (j : ℤ) : x ^ j ∈ setPow S (j.natAbs * k) := by
  cases j with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, Nat.succ_mul, setPow_add]
          exact Set.mul_mem_mul ih hx
  | negSucc n =>
      simp only [zpow_negSucc, Int.natAbs_negSucc]
      have hx' : x ^ (n + 1) ∈ setPow S ((n + 1) * k) := by
        induction (n + 1) with
        | zero => simp
        | succ m ih =>
            rw [pow_succ, Nat.succ_mul, setPow_add]
            exact Set.mul_mem_mul ih hx
      exact inv_mem_setPow hsym hx'

theorem isCompact_setPow [TopologicalSpace G] [IsTopologicalGroup G] {S : Set G}
    (hS : IsCompact S) : ∀ n, IsCompact (setPow S n)
  | 0 => isCompact_singleton
  | n + 1 => (isCompact_setPow hS n).mul hS

/-- Any identity neighborhood `U` in a locally compact Hausdorff topological group contains
`setPow K n` for some compact symmetric identity neighborhood `K`. -/
theorem exists_compact_symm_nhds_one_pow_subset [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (n : ℕ) :
    ∃ K : Set G, IsCompact K ∧ K ∈ 𝓝 (1 : G) ∧ K⁻¹ = K ∧ setPow K n ⊆ U := by
  induction n generalizing U with
  | zero =>
      obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
      let K' := K ∩ K⁻¹
      have hK'_comp : IsCompact K' := hK_comp.inter_right hK_comp.inv.isClosed
      have hK'_nhds : K' ∈ 𝓝 (1 : G) :=
        Filter.inter_mem hK_nhds (by simpa using inv_mem_nhds_one G hK_nhds)
      have hK'_sym : K'⁻¹ = K' := by
        ext x
        simp [K', and_comm]
      exact ⟨K', hK'_comp, hK'_nhds, hK'_sym, by
        simp [setPow, mem_of_mem_nhds hU]⟩
  | succ n ih =>
      have hmul : Tendsto (fun p : G × G ↦ p.1 * p.2) (𝓝 (1, 1)) (𝓝 1) := by
        simpa using (continuous_mul (M := G)).tendsto (1, 1)
      rw [nhds_prod_eq] at hmul
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (hmul hU)
      let V := A ∩ B
      have hV_nhds : V ∈ 𝓝 (1 : G) := Filter.inter_mem hA hB
      have hV_mul : V * V ⊆ U := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact hAB (Set.mk_mem_prod ha.1 hb.2)
      obtain ⟨K₁, _, hK₁_nhds, _, hK₁_pow⟩ := ih hV_nhds
      let W := K₁ ∩ (V ∩ V⁻¹)
      have hW_nhds : W ∈ 𝓝 (1 : G) :=
        Filter.inter_mem hK₁_nhds
          (Filter.inter_mem hV_nhds (by simpa using inv_mem_nhds_one G hV_nhds))
      obtain ⟨K₂, hK₂_nhds, hK₂_sub, hK₂_comp⟩ :=
        LocallyCompactSpace.local_compact_nhds (1 : G) W hW_nhds
      let K' := K₂ ∩ K₂⁻¹
      have hK'_comp : IsCompact K' := hK₂_comp.inter_right hK₂_comp.inv.isClosed
      have hK'_nhds : K' ∈ 𝓝 (1 : G) :=
        Filter.inter_mem hK₂_nhds (by simpa using inv_mem_nhds_one G hK₂_nhds)
      have hK'_sym : K'⁻¹ = K' := by
        ext x
        simp [K', and_comm]
      have hK'_sub_K₁ : K' ⊆ K₁ := fun x hx ↦ (hK₂_sub hx.1).1
      have hK'_sub_V : K' ⊆ V := fun x hx ↦ (hK₂_sub hx.1).2.1
      refine ⟨K', hK'_comp, hK'_nhds, hK'_sym, ?_⟩
      rw [setPow_succ]
      calc setPow K' n * K'
          ⊆ setPow K₁ n * V := Set.mul_subset_mul (setPow_mono hK'_sub_K₁ n) hK'_sub_V
        _ ⊆ V * V := Set.mul_subset_mul_right hK₁_pow
        _ ⊆ U := hV_mul

/-- **NSS non-rapid escape lemma**: if a compact identity neighborhood `K` contains no nontrivial
subgroup of `G`, then for every open identity neighborhood `V` there exists `N ≥ 1` such that
for every symmetric `W ∋ 1` and `m ≥ 1` with `setPow W m ⊆ K`, we have `setPow W k ⊆ V` whenever
`N * k ≤ m`. -/
theorem nss_no_rapid_escape [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {K : Set G} (hK_comp : IsCompact K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    {V : Set G} (hV_open : IsOpen V) (h1V : (1 : G) ∈ V) :
    ∃ N : ℕ, 0 < N ∧ ∀ (W : Set G) (m k : ℕ), (1 : G) ∈ W → W⁻¹ = W →
      setPow W m ⊆ K → N * k ≤ m → setPow W k ⊆ V := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ N : ℕ, ∃ h ∈ K \ V, ∀ j : ℤ, j.natAbs ≤ N + 1 → h ^ j ∈ K := by
    intro N
    obtain ⟨W, m, k, h1W, hWsym, hWmK, hNk, hnot⟩ := hcon (N + 1) (Nat.succ_pos N)
    obtain ⟨h, hh_mem, hh_notV⟩ := Set.not_subset.mp hnot
    have hk_le_m : k ≤ m := le_trans (Nat.le_mul_of_pos_left k (Nat.succ_pos N)) hNk
    have hhK : h ∈ K := hWmK (setPow_mono_le h1W hk_le_m hh_mem)
    refine ⟨h, ⟨hhK, hh_notV⟩, fun j hj ↦ ?_⟩
    have hj_mem : h ^ j ∈ setPow W (j.natAbs * k) := zpow_mem_setPow hWsym hh_mem j
    have hmul_le : j.natAbs * k ≤ m := le_trans (Nat.mul_le_mul_right k hj) hNk
    exact hWmK (setPow_mono_le h1W hmul_le hj_mem)
  choose seq hseq_mem hseq_pow using hex
  have hKV_comp : IsCompact (K \ V) := hK_comp.diff hV_open
  obtain ⟨h, hh_KV, hcl⟩ :=
    hKV_comp.exists_clusterPt (f := Filter.map seq atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hseq_mem)))
  have hpow_all : ∀ j : ℤ, h ^ j ∈ K := by
    intro j
    have hcont : Continuous (fun x : G ↦ x ^ j) := continuous_zpow j
    have hcl_pow : ClusterPt (h ^ j) (Filter.map (fun n ↦ (seq n) ^ j) atTop) := by
      have hmap := hcl.map (hcont.continuousAt) Filter.tendsto_map
      simpa [Filter.map_map, Function.comp_def] using hmap
    have hev : ∀ᶠ n in atTop, (seq n) ^ j ∈ K := by
      refine Filter.eventually_atTop.mpr ⟨j.natAbs, fun n hn ↦ ?_⟩
      exact hseq_pow n j (le_trans hn (Nat.le_succ n))
    rw [← hK_comp.isClosed.closure_eq]
    exact mem_closure_iff_clusterPt.mpr
      (hcl_pow.mono (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev)))
  have hsub_le : (Subgroup.zpowers h : Set G) ⊆ K := by
    rintro _ ⟨j, rfl⟩
    exact hpow_all j
  have hbot : Subgroup.zpowers h = ⊥ := hNSS (Subgroup.zpowers h) hsub_le
  have hh1 : h = 1 := by
    have : h ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_zpowers h
    exact Subgroup.mem_bot.mp this
  exact hh_KV.2 (hh1 ▸ h1V)

end SetPowAndEscape

section BumpAndModular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Existence of a symmetric continuous compactly supported bump function `ψ : C(G, ℝ)` with
`ψ 1 = 1`, `0 ≤ ψ ≤ 1`, `tsupport ψ ⊆ V`, and strictly positive Haar integral. -/
theorem exists_symm_bump_nhds_one [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ ψ : C(G, ℝ), ψ 1 = 1 ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, ψ x⁻¹ = ψ x) ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ V ∧ 0 < ∫ x, ψ x ∂μ := by
  obtain ⟨K, hK_comp, hK_nhds, _, hK_sub⟩ :=
    exists_compact_symm_nhds_one_pow_subset hV 1
  rw [setPow_one] at hK_sub
  obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp hK_nhds
  obtain ⟨f, hf1, hf0, _, hfIcc⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hU_open.isClosed_compl
      (Set.disjoint_singleton_left.mpr (not_not.mpr h1U))
  let ψ : C(G, ℝ) :=
    ⟨fun x ↦ f x * f x⁻¹, f.continuous.mul (f.continuous.comp continuous_inv)⟩
  have hψ1 : ψ 1 = 1 := by
    change f 1 * f 1⁻¹ = 1
    simp [hf1 (mem_singleton (1 : G))]
  have hψIcc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    have hx := hfIcc x
    have hx' := hfIcc x⁻¹
    refine ⟨mul_nonneg hx.1 hx'.1, ?_⟩
    calc f x * f x⁻¹ ≤ 1 * 1 := mul_le_mul hx.2 hx'.2 hx'.1 zero_le_one
      _ = 1 := one_mul 1
  have hψsym : ∀ x, ψ x⁻¹ = ψ x := fun x ↦ by
    change f x⁻¹ * f x⁻¹⁻¹ = f x * f x⁻¹
    rw [inv_inv, mul_comm]
  have hψ_supp_sub : Function.support ψ ⊆ K := by
    intro x hx
    by_contra hxK
    have hxU : x ∉ U := fun h ↦ hxK (hU_sub h)
    have hfx : f x = 0 := hf0 hxU
    exact hx (by change f x * f x⁻¹ = 0; simp [hfx])
  have hψ_tsupp : tsupport ψ ⊆ K :=
    closure_minimal hψ_supp_sub hK_comp.isClosed
  have hψ_comp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hψ_supp_sub
  have hpos : 0 < ∫ x, ψ x ∂μ :=
    ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψ_comp
      (fun x ↦ (hψIcc x).1) (x := (1 : G)) (by simp [hψ1])
  exact ⟨ψ, hψ1, hψIcc, hψsym, hψ_comp, hψ_tsupp.trans hK_sub, hpos⟩

omit [T2Space G] in
/-- Uniform Lipschitz bound on the modular character for elements whose powers up to `m ≥ 1` stay
in a compact set `K₀`: `|Δ(g) - 1| ≤ C / (m + 1)`. -/
theorem exists_modularCharacter_sub_one_le {K₀ : Set G} (hK₀_comp : IsCompact K₀)
    (h1K₀ : (1 : G) ∈ K₀) :
    ∃ CΔ : ℝ, 0 ≤ CΔ ∧ ∀ (g : G) (m : ℕ), 1 ≤ m →
      (∀ j : ℤ, j.natAbs ≤ m → g ^ j ∈ K₀) →
      |(Measure.modularCharacter g : ℝ) - 1| ≤ CΔ / ((m : ℝ) + 1) := by
  have hcont : Continuous (fun x : G ↦ max (Measure.modularCharacter x : ℝ)
      (Measure.modularCharacter x⁻¹ : ℝ)) :=
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).max
      (NNReal.continuous_coe.comp (TauCeti.continuous_modularCharacter.comp continuous_inv))
  obtain ⟨M, hM⟩ := hK₀_comp.exists_bound_of_continuousOn hcont.continuousOn
  have hM_ge1 : 1 ≤ M := by
    have h1 := hM 1 h1K₀
    rw [Real.norm_eq_abs] at h1
    have hval : max (Measure.modularCharacter (1 : G) : ℝ)
        (Measure.modularCharacter (1 : G)⁻¹ : ℝ) = 1 := by simp
    rw [hval, abs_one] at h1
    exact h1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  let CΔ : ℝ := 2 * M * Real.log M
  refine ⟨CΔ, by positivity, fun g m hm hpow ↦ ?_⟩
  set d : ℝ := (Measure.modularCharacter g : ℝ)
  have hd_inv : d * (Measure.modularCharacter g⁻¹ : ℝ) = 1 :=
    TauCeti.modularCharacter_mul_inv g
  have hd_pos : 0 < d := by
    have hd_nn : 0 ≤ d := NNReal.coe_nonneg _
    have hd_ne : d ≠ 0 := fun h0 ↦ by simp [d, h0] at hd_inv
    exact lt_of_le_of_ne hd_nn (Ne.symm hd_ne)
  have hbound : ∀ x ∈ K₀, (Measure.modularCharacter x : ℝ) ≤ M := fun x hx ↦ by
    have h := hM x hx
    rw [Real.norm_eq_abs] at h
    exact (le_max_left _ _).trans ((le_abs_self _).trans h)
  have hbound_inv : ∀ x ∈ K₀, (Measure.modularCharacter x⁻¹ : ℝ) ≤ M := fun x hx ↦ by
    have h := hM x hx
    rw [Real.norm_eq_abs] at h
    exact (le_max_right _ _).trans ((le_abs_self _).trans h)
  have hd_le_M : d ≤ M := hbound g (by simpa using hpow 1 (by simpa using hm))
  have hdm_le : d ^ m ≤ M := by
    have h := hbound (g ^ m) (by simpa using hpow m (by simp))
    simpa [d, map_pow, NNReal.coe_pow] using h
  have hdinv_m_le : (d⁻¹) ^ m ≤ M := by
    have h := hbound_inv (g ^ m) (by simpa using hpow m (by simp))
    have heq : (Measure.modularCharacter (g ^ m)⁻¹ : ℝ) = (d⁻¹) ^ m := by
      have h1 : (Measure.modularCharacter g⁻¹ : ℝ) = d⁻¹ :=
        eq_inv_of_mul_eq_one_right hd_inv
      rw [← inv_pow, map_pow, NNReal.coe_pow, h1]
    rwa [heq] at h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hlog_abs : |Real.log d| ≤ Real.log M / (m : ℝ) := by
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_log (pow_pos (inv_pos.mpr hd_pos) m) hdinv_m_le
      rw [Real.log_pow, Real.log_inv] at h1
      rw [neg_le]
      exact (le_div_iff₀' hm_pos).mpr (by linarith)
    · have h1 := Real.log_le_log (pow_pos hd_pos m) hdm_le
      rw [Real.log_pow] at h1
      exact (le_div_iff₀' hm_pos).mpr h1
  have hd_sub_one : |d - 1| ≤ M * |Real.log d| := by
    by_cases hd1 : 1 ≤ d
    · have hlog_nn' : 0 ≤ Real.log d := Real.log_nonneg hd1
      rw [abs_of_nonneg (sub_nonneg.mpr hd1), abs_of_nonneg hlog_nn']
      have hexp : 1 - Real.log d ≤ Real.exp (-Real.log d) := by
        linarith [Real.add_one_le_exp (-Real.log d)]
      rw [Real.exp_neg, Real.exp_log hd_pos] at hexp
      have h1 : d - 1 ≤ d * Real.log d := by
        have := mul_le_mul_of_nonneg_left hexp hd_pos.le
        rw [mul_inv_cancel₀ hd_pos.ne'] at this
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hd_le_M hlog_nn')
    · push Not at hd1
      have hlog_np : Real.log d ≤ 0 := Real.log_nonpos hd_pos.le hd1.le
      rw [abs_of_nonpos (sub_nonpos.mpr hd1.le), abs_of_nonpos hlog_np]
      have hexp : 1 + Real.log d ≤ Real.exp (Real.log d) := by
        linarith [Real.add_one_le_exp (Real.log d)]
      rw [Real.exp_log hd_pos] at hexp
      have h1 : -(d - 1) ≤ -Real.log d := by linarith
      have h2 : -Real.log d ≤ M * (-Real.log d) :=
        le_mul_of_one_le_left (by linarith) hM_ge1
      exact h1.trans h2
  have hm_frac : (1 : ℝ) / (m : ℝ) ≤ 2 / ((m : ℝ) + 1) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_div_iff₀ hm_pos (by positivity)]
    linarith
  calc |d - 1|
      ≤ M * |Real.log d| := hd_sub_one
    _ ≤ M * (Real.log M / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_abs hM_pos.le
    _ = M * Real.log M * (1 / (m : ℝ)) := by ring
    _ ≤ M * Real.log M * (2 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hm_frac (mul_nonneg hM_pos.le hlog_nn)
    _ = CΔ / ((m : ℝ) + 1) := by simp only [CΔ]; ring

end BumpAndModular

section GleasonFunctionAndConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Compact conjugation control: for any compact set `K ⊆ G` and any identity neighborhood `W`,
there is an identity neighborhood `W'` such that `k⁻¹ * w * k ∈ W` for all `k ∈ K, w ∈ W'`. -/
theorem exists_nhds_one_conj_subset_of_isCompact {K W : Set G} (hK : IsCompact K)
    (hW : W ∈ 𝓝 (1 : G)) :
    ∃ W' ∈ 𝓝 (1 : G), ∀ k ∈ K, ∀ w ∈ W', k⁻¹ * w * k ∈ W := by
  have hcont : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2 * p.1) :=
    ((continuous_inv.comp continuous_fst).mul continuous_snd).mul continuous_fst
  have hmem : K ×ˢ {(1 : G)} ⊆ (fun p : G × G ↦ p.1⁻¹ * p.2 * p.1) ⁻¹' interior W := by
    rintro ⟨k, w⟩ ⟨_, hw⟩
    simp only [mem_singleton_iff] at hw
    subst hw
    simpa [mem_preimage] using mem_interior_iff_mem_nhds.mpr hW
  obtain ⟨U, V, _, hV_open, hKU, h1V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton (isOpen_interior.preimage hcont) hmem
  refine ⟨V, hV_open.mem_nhds (h1V rfl), fun k hk w hw ↦ ?_⟩
  exact interior_subset (hUV (Set.mk_mem_prod (hKU hk) hw))

/-- Uniform left and right equicontinuity of any continuous compactly supported real function on
a locally compact Hausdorff topological group. -/
theorem exists_nhds_one_abs_sub_le_of_hasCompactSupport [LocallyCompactSpace G] [T2Space G]
    {ψ : G → ℝ} (hψ_cont : Continuous ψ) (hψ_comp : HasCompactSupport ψ) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ 𝓝 (1 : G), (∀ x : G, ∀ w ∈ W, |ψ (w * x) - ψ x| < η) ∧
      (∀ x : G, ∀ w ∈ W, |ψ (x * w) - ψ x| < η) := by
  have hleft : ∀ {φ : G → ℝ}, Continuous φ → HasCompactSupport φ →
      ∃ W ∈ 𝓝 (1 : G), ∀ x : G, ∀ w ∈ W, |φ (w * x) - φ x| < η := by
    intro φ hφ_cont hφ_comp
    obtain ⟨M, hM_comp, hM_nhds, hM_sym, _⟩ :=
      exists_compact_symm_nhds_one_pow_subset (G := G) (U := Set.univ) Filter.univ_mem 1
    let C := tsupport φ
    let K := M * C
    have hK_comp : IsCompact K := hM_comp.mul hφ_comp
    have hloc : ∀ x : G, ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧
        ∀ a ∈ V * V, |φ (a * x) - φ x| < η / 2 := by
      intro x
      have hcont_ax : Continuous (fun a : G ↦ φ (a * x)) :=
        hφ_cont.comp (continuous_mul_const x)
      have htend : Tendsto (fun a : G ↦ φ (a * x)) (𝓝 1) (𝓝 (φ x)) := by
        simpa using hcont_ax.tendsto (1 : G)
      have hU : {a : G | |φ (a * x) - φ x| < η / 2} ∈ 𝓝 (1 : G) := by
        have hball : Metric.ball (φ x) (η / 2) ∈ 𝓝 (φ x) := Metric.ball_mem_nhds _ (by positivity)
        filter_upwards [htend hball] with a ha
        simpa [Real.dist_eq] using ha
      obtain ⟨V₀, _, hV₀_nhds, hV₀_sym, hV₀_pow⟩ :=
        exists_compact_symm_nhds_one_pow_subset hU 2
      obtain ⟨O, hO_sub, hO_open, h1O⟩ := mem_nhds_iff.mp hV₀_nhds
      let V := O ∩ O⁻¹
      refine ⟨V, hO_open.inter hO_open.inv, ⟨h1O, by simpa using h1O⟩, ?_, fun a ha ↦ ?_⟩
      · ext g
        simp [V, and_comm]
      · have hV_sub : V ⊆ V₀ := fun y hy ↦ hO_sub hy.1
        have ha' : a ∈ setPow V₀ 2 := by
          rw [setPow_succ, setPow_one]
          exact Set.mul_subset_mul hV_sub hV_sub ha
        exact hV₀_pow ha'
    choose V hV_open h1V hV_sym hV_est using hloc
    have hcov : K ⊆ ⋃ x ∈ K, (fun a ↦ a * x) '' V x := by
      intro x hx
      exact Set.mem_biUnion hx ⟨1, h1V x, one_mul x⟩
    have hopen_cov : ∀ x ∈ K, IsOpen ((fun a ↦ a * x) '' V x) := fun x _ ↦ by
      simpa using (Homeomorph.mulRight x).isOpenMap _ (hV_open x)
    obtain ⟨s, _, hs_fin, hs_cov⟩ := hK_comp.elim_finite_subcover_image hopen_cov hcov
    let W := M ∩ ⋂ x ∈ s, V x
    have hW_nhds : W ∈ 𝓝 (1 : G) :=
      Filter.inter_mem hM_nhds
        ((Filter.biInter_mem hs_fin).mpr fun x _ ↦ (hV_open x).mem_nhds (h1V x))
    refine ⟨W, hW_nhds, fun x w hw ↦ ?_⟩
    by_cases hxK : x ∈ K
    · obtain ⟨y, hys, hy_mem⟩ := Set.mem_iUnion₂.mp (hs_cov hxK)
      rcases hy_mem with ⟨v, hv, rfl⟩
      have hwV : w ∈ V y := (Set.mem_iInter₂.mp hw.2) y hys
      have h1 : |φ ((w * v) * y) - φ y| < η / 2 :=
        hV_est y (w * v) (Set.mul_mem_mul hwV hv)
      have h2 : |φ (v * y) - φ y| < η / 2 :=
        hV_est y v (by simpa using Set.mul_mem_mul (h1V y) hv)
      rw [← mul_assoc]
      calc |φ (w * v * y) - φ (v * y)|
          = |(φ (w * v * y) - φ y) - (φ (v * y) - φ y)| := by ring_nf
        _ ≤ |φ (w * v * y) - φ y| + |φ (v * y) - φ y| := abs_sub _ _
        _ < η / 2 + η / 2 := add_lt_add h1 h2
        _ = η := add_halves η
    · have hxC : x ∉ C := fun hx ↦
        hxK (by simpa using Set.mul_mem_mul (mem_of_mem_nhds hM_nhds) hx)
      have hwxC : w * x ∉ C := fun hwx ↦ by
        have hwinv : w⁻¹ ∈ M := by rw [← hM_sym]; exact Set.inv_mem_inv.mpr hw.1
        have : x ∈ M * C := by
          simpa [inv_mul_cancel_left] using Set.mul_mem_mul hwinv hwx
        exact hxK this
      have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxC
      have h2 : φ (w * x) = 0 := image_eq_zero_of_notMem_tsupport hwxC
      simpa [h1, h2] using hη
  obtain ⟨W₁, hW₁_nhds, hW₁⟩ := hleft hψ_cont hψ_comp
  obtain ⟨W₂, hW₂_nhds, hW₂⟩ :=
    hleft (hψ_cont.comp continuous_inv) (hψ_comp.comp_homeomorph (Homeomorph.inv G))
  refine ⟨W₁ ∩ W₂⁻¹, Filter.inter_mem hW₁_nhds (by simpa using inv_mem_nhds_one G hW₂_nhds),
    fun x w hw ↦ hW₁ x w hw.1, fun x w hw ↦ ?_⟩
  have h := hW₂ x⁻¹ w⁻¹ hw.2
  simpa [mul_inv_rev] using h

end GleasonFunctionAndConvolution

section WordWeight

variable {G : Type*} [Group G]

/-- Predicate asserting that `y ∈ G` can be written as a product of a list of elements whose
`α`-weights sum to at most `w`. -/
def HasWordWeight (α : G → ℝ) (w : ℝ) (y : G) : Prop :=
  ∃ l : List G, l.prod = y ∧ (l.map α).sum ≤ w

theorem hasWordWeight_zero_one (α : G → ℝ) : HasWordWeight α 0 (1 : G) :=
  ⟨[], rfl, by simp⟩

theorem hasWordWeight_single {α : G → ℝ} (g : G) : HasWordWeight α (α g) g :=
  ⟨[g], by simp, by simp⟩

theorem hasWordWeight_mul {α : G → ℝ} {w₁ w₂ : ℝ} {y₁ y₂ : G}
    (h₁ : HasWordWeight α w₁ y₁) (h₂ : HasWordWeight α w₂ y₂) :
    HasWordWeight α (w₁ + w₂) (y₁ * y₂) := by
  rcases h₁ with ⟨l₁, rfl, hl₁⟩
  rcases h₂ with ⟨l₂, rfl, hl₂⟩
  refine ⟨l₁ ++ l₂, by simp, ?_⟩
  simp only [List.map_append, List.sum_append]
  linarith

theorem hasWordWeight_inv {α : G → ℝ} (hα_sym : ∀ g, α g⁻¹ = α g) {w : ℝ} {y : G}
    (hy : HasWordWeight α w y) : HasWordWeight α w y⁻¹ := by
  rcases hy with ⟨l, rfl, hl⟩
  refine ⟨(l.map Inv.inv).reverse, ?_, ?_⟩
  · clear hl
    induction l with
    | nil => simp
    | cons a t ih => simp [ih, mul_inv_rev]
  · simp only [List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def, hα_sym]
    exact hl

/-- Two-sided weighted Gleason smoothing function associated to weight `α : G → ℝ`, radius `ε > 0`,
and bump `ψ : G → ℝ`. -/
noncomputable def gleasonWeightFun (α : G → ℝ) (ε : ℝ) (ψ : G → ℝ) (x : G) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ ∃ w₁ w₂ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ ≤ ε ∧
    ∃ y z : G, HasWordWeight α w₁ y ∧ HasWordWeight α w₂ z ∧
      r = (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * x * z)}

private theorem gleasonWeightFun_bddAbove {α : G → ℝ} {ε : ℝ} (hε : 0 < ε) {ψ : G → ℝ}
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (x : G) :
    BddAbove {r : ℝ | r = 0 ∨ ∃ w₁ w₂ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ ≤ ε ∧
      ∃ y z : G, HasWordWeight α w₁ y ∧ HasWordWeight α w₂ z ∧
        r = (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * x * z)} := by
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨w₁, w₂, hw₁, hw₂, _, y, z, _, _, rfl⟩)
  · exact zero_le_one
  · have h1 : 1 - (w₁ + w₂) / ε ≤ 1 := by
      have : 0 ≤ (w₁ + w₂) / ε := div_nonneg (add_nonneg hw₁ hw₂) hε.le
      linarith
    have h2 := hψ_Icc (y⁻¹ * x * z)
    calc (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * x * z)
        ≤ 1 * 1 := mul_le_mul h1 h2.2 h2.1 zero_le_one
      _ = 1 := one_mul 1

theorem gleasonWeightFun_mem_Icc {α : G → ℝ} {ε : ℝ} (hε : 0 < ε) {ψ : G → ℝ}
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (x : G) :
    gleasonWeightFun α ε ψ x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_csSup (gleasonWeightFun_bddAbove hε hψ_Icc x) (Or.inl rfl),
    csSup_le ⟨0, Or.inl rfl⟩ ?_⟩
  rintro r (rfl | ⟨w₁, w₂, hw₁, hw₂, _, y, z, _, _, rfl⟩)
  · exact zero_le_one
  · have h1 : 1 - (w₁ + w₂) / ε ≤ 1 := by
      have : 0 ≤ (w₁ + w₂) / ε := div_nonneg (add_nonneg hw₁ hw₂) hε.le
      linarith
    have h2 := hψ_Icc (y⁻¹ * x * z)
    calc (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * x * z)
        ≤ 1 * 1 := mul_le_mul h1 h2.2 h2.1 zero_le_one
      _ = 1 := one_mul 1

theorem le_gleasonWeightFun {α : G → ℝ} {ε : ℝ} (hε : 0 < ε) {ψ : G → ℝ}
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (x : G) :
    ψ x ≤ gleasonWeightFun α ε ψ x := by
  refine le_csSup (gleasonWeightFun_bddAbove hε hψ_Icc x) ?_
  refine Or.inr ⟨0, 0, le_rfl, le_rfl, by linarith, 1, 1, hasWordWeight_zero_one α,
    hasWordWeight_zero_one α, by simp⟩

theorem gleasonWeightFun_abs_sub_mul_left_le {α : G → ℝ} (hα_nn : ∀ g, 0 ≤ α g)
    (hα_sym : ∀ g, α g⁻¹ = α g) {ε : ℝ} (hε : 0 < ε) {ψ : G → ℝ}
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (g x : G) :
    |gleasonWeightFun α ε ψ (g * x) - gleasonWeightFun α ε ψ x| ≤ α g / ε := by
  have hstep : ∀ a b : G,
      gleasonWeightFun α ε ψ (a * b) ≤ gleasonWeightFun α ε ψ b + α a / ε := by
    intro a b
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨w₁, w₂, hw₁, hw₂, hsum, y, z, hy, hz, rfl⟩)
    · exact add_nonneg (gleasonWeightFun_mem_Icc (α := α) hε hψ_Icc b).1
        (div_nonneg (hα_nn a) hε.le)
    · by_cases hbig : w₁ + α a + w₂ ≤ ε
      · have hy' : HasWordWeight α (w₁ + α a) (a⁻¹ * y) := by
          rw [add_comm]
          exact hasWordWeight_mul (by rw [← hα_sym a]; exact hasWordWeight_single a⁻¹) hy
        have hmem : (1 - (w₁ + α a + w₂) / ε) * ψ ((a⁻¹ * y)⁻¹ * b * z) ≤
            gleasonWeightFun α ε ψ b :=
          le_csSup (gleasonWeightFun_bddAbove hε hψ_Icc b)
            (Or.inr ⟨w₁ + α a, w₂, add_nonneg hw₁ (hα_nn a), hw₂, hbig, a⁻¹ * y, z, hy', hz, rfl⟩)
        have harg : (a⁻¹ * y)⁻¹ * b * z = y⁻¹ * (a * b) * z := by group
        rw [harg] at hmem
        have hψ1 : ψ (y⁻¹ * (a * b) * z) ≤ 1 := (hψ_Icc _).2
        have hdiff : (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * (a * b) * z) =
            (1 - (w₁ + α a + w₂) / ε) * ψ (y⁻¹ * (a * b) * z) +
              (α a / ε) * ψ (y⁻¹ * (a * b) * z) := by ring
        have hterm : (α a / ε) * ψ (y⁻¹ * (a * b) * z) ≤ α a / ε :=
          mul_le_of_le_one_right (div_nonneg (hα_nn a) hε.le) hψ1
        linarith
      · push Not at hbig
        have hcoeff : 1 - (w₁ + w₂) / ε ≤ α a / ε := by
          have : ε - (w₁ + w₂) ≤ α a := by linarith
          calc 1 - (w₁ + w₂) / ε = (ε - (w₁ + w₂)) / ε := by field_simp [hε.ne']
            _ ≤ α a / ε := div_le_div_of_nonneg_right this hε.le
        have hψ := hψ_Icc (y⁻¹ * (a * b) * z)
        have hmul : (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * (a * b) * z) ≤ α a / ε := by
          calc (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * (a * b) * z)
              ≤ (α a / ε) * ψ (y⁻¹ * (a * b) * z) := mul_le_mul_of_nonneg_right hcoeff hψ.1
            _ ≤ α a / ε := mul_le_of_le_one_right (div_nonneg (hα_nn a) hε.le) hψ.2
        linarith [(gleasonWeightFun_mem_Icc (α := α) hε hψ_Icc b).1]
  rw [abs_le]
  constructor
  · have h := hstep g⁻¹ (g * x)
    rw [inv_mul_cancel_left, hα_sym g] at h
    linarith
  · linarith [hstep g x]

theorem gleasonWeightFun_abs_sub_mul_right_le {α : G → ℝ} (hα_nn : ∀ g, 0 ≤ α g)
    (hα_sym : ∀ g, α g⁻¹ = α g) {ε : ℝ} (hε : 0 < ε) {ψ : G → ℝ}
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (g x : G) :
    |gleasonWeightFun α ε ψ (x * g) - gleasonWeightFun α ε ψ x| ≤ α g / ε := by
  have hstep : ∀ a b : G,
      gleasonWeightFun α ε ψ (b * a) ≤ gleasonWeightFun α ε ψ b + α a / ε := by
    intro a b
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨w₁, w₂, hw₁, hw₂, hsum, y, z, hy, hz, rfl⟩)
    · exact add_nonneg (gleasonWeightFun_mem_Icc (α := α) hε hψ_Icc b).1
        (div_nonneg (hα_nn a) hε.le)
    · by_cases hbig : w₁ + (w₂ + α a) ≤ ε
      · have hz' : HasWordWeight α (w₂ + α a) (a * z) := by
          rw [add_comm]
          exact hasWordWeight_mul (hasWordWeight_single a) hz
        have hmem : (1 - (w₁ + (w₂ + α a)) / ε) * ψ (y⁻¹ * b * (a * z)) ≤
            gleasonWeightFun α ε ψ b :=
          le_csSup (gleasonWeightFun_bddAbove hε hψ_Icc b)
            (Or.inr ⟨w₁, w₂ + α a, hw₁, add_nonneg hw₂ (hα_nn a), hbig, y, a * z, hy, hz', rfl⟩)
        have harg : y⁻¹ * b * (a * z) = y⁻¹ * (b * a) * z := by group
        rw [harg] at hmem
        have hψ1 : ψ (y⁻¹ * (b * a) * z) ≤ 1 := (hψ_Icc _).2
        have hdiff : (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * (b * a) * z) =
            (1 - (w₁ + (w₂ + α a)) / ε) * ψ (y⁻¹ * (b * a) * z) +
              (α a / ε) * ψ (y⁻¹ * (b * a) * z) := by ring
        have hterm : (α a / ε) * ψ (y⁻¹ * (b * a) * z) ≤ α a / ε :=
          mul_le_of_le_one_right (div_nonneg (hα_nn a) hε.le) hψ1
        linarith
      · push Not at hbig
        have hcoeff : 1 - (w₁ + w₂) / ε ≤ α a / ε := by
          have : ε - (w₁ + w₂) ≤ α a := by linarith
          calc 1 - (w₁ + w₂) / ε = (ε - (w₁ + w₂)) / ε := by field_simp [hε.ne']
            _ ≤ α a / ε := div_le_div_of_nonneg_right this hε.le
        have hψ := hψ_Icc (y⁻¹ * (b * a) * z)
        have hmul : (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * (b * a) * z) ≤ α a / ε := by
          calc (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * (b * a) * z)
              ≤ (α a / ε) * ψ (y⁻¹ * (b * a) * z) := mul_le_mul_of_nonneg_right hcoeff hψ.1
            _ ≤ α a / ε := mul_le_of_le_one_right (div_nonneg (hα_nn a) hε.le) hψ.2
        linarith [(gleasonWeightFun_mem_Icc (α := α) hε hψ_Icc b).1]
  rw [abs_le]
  constructor
  · have h := hstep g⁻¹ (x * g)
    rw [mul_inv_cancel_right, hα_sym g] at h
    linarith
  · linarith [hstep g x]

/-- Left Haar convolution `(u * φ)(x) = ∫ y, u y * φ (y⁻¹ * x) ∂μ`. -/
noncomputable def convLeft [MeasurableSpace G] (μ : Measure G) (u φ : G → ℝ) (x : G) : ℝ :=
  ∫ y, u y * φ (y⁻¹ * x) ∂μ

@[simp]
theorem convLeft_apply [MeasurableSpace G] (μ : Measure G) (u φ : G → ℝ) (x : G) :
    convLeft μ u φ x = ∫ y, u y * φ (y⁻¹ * x) ∂μ := rfl

/-- Left translation `(L_g φ)(x) = φ (g⁻¹ * x)`. -/
def leftTrans (g : G) (φ : G → ℝ) (x : G) : ℝ :=
  φ (g⁻¹ * x)

@[simp]
theorem leftTrans_apply (g : G) (φ : G → ℝ) (x : G) : leftTrans g φ x = φ (g⁻¹ * x) := rfl

theorem convLeft_sub [MeasurableSpace G] (μ : Measure G) {u φ₁ φ₂ : G → ℝ} {x : G}
    (h1 : Integrable (fun y ↦ u y * φ₁ (y⁻¹ * x)) μ)
    (h2 : Integrable (fun y ↦ u y * φ₂ (y⁻¹ * x)) μ) :
    convLeft μ u (fun z ↦ φ₁ z - φ₂ z) x = convLeft μ u φ₁ x - convLeft μ u φ₂ x := by
  unfold convLeft
  simp_rw [mul_sub]
  exact integral_sub h1 h2

theorem abs_convLeft_le [MeasurableSpace G] (μ : Measure G) {u φ : G → ℝ} {M : ℝ}
    (hu_int : Integrable (fun y ↦ |u y|) μ) (hM : ∀ z, |φ z| ≤ M) (x : G) :
    |convLeft μ u φ x| ≤ (∫ y, |u y| ∂μ) * M := by
  unfold convLeft
  calc |∫ y, u y * φ (y⁻¹ * x) ∂μ|
      ≤ ∫ y, |u y * φ (y⁻¹ * x)| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ u y * φ (y⁻¹ * x))
    _ ≤ ∫ y, |u y| * M ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all μ fun y ↦ abs_nonneg _)
            (hu_int.mul_const M) (ae_of_all μ fun y ↦ ?_)
          dsimp only
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    _ = (∫ y, |u y| ∂μ) * M := integral_mul_const M _

end WordWeight

section Convolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem tsupport_gleasonWeightFun_subset [T2Space G] {α : G → ℝ} {ε : ℝ} (hε : 0 < ε)
    {V₀ : Set G} (hV₀_comp : IsCompact V₀) (hV₀_sym : V₀⁻¹ = V₀)
    (hword : ∀ w ≤ ε, ∀ y, HasWordWeight α w y → y ∈ V₀)
    {ψ : G → ℝ} (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (hψ_tsupp : tsupport ψ ⊆ V₀) :
    tsupport (gleasonWeightFun α ε ψ) ⊆ setPow V₀ 3 := by
  have hcomp3 : IsCompact (setPow V₀ 3) := isCompact_setPow hV₀_comp 3
  refine closure_minimal ?_ hcomp3.isClosed
  intro x hx
  by_contra hx3
  have hzero : gleasonWeightFun α ε ψ x ≤ 0 := by
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨w₁, w₂, hw₁, hw₂, hsum, y, z, hy, hz, rfl⟩)
    · exact le_rfl
    · have hyV : y ∈ V₀ := hword w₁ (by linarith) y hy
      have hzV : z ∈ V₀ := hword w₂ (by linarith) z hz
      have harg_not : y⁻¹ * x * z ∉ tsupport ψ := fun hmem ↦ by
        have hV : y⁻¹ * x * z ∈ V₀ := hψ_tsupp hmem
        have hzinv : z⁻¹ ∈ V₀ := by rw [← hV₀_sym]; exact Set.inv_mem_inv.mpr hzV
        have hdecomp : x = y * (y⁻¹ * x * z) * z⁻¹ := by group
        rw [hdecomp] at hx3
        have hmem3 : y * (y⁻¹ * x * z) * z⁻¹ ∈ setPow V₀ 3 := by
          rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, setPow_add, setPow_add, setPow_one]
          exact Set.mul_mem_mul (Set.mul_mem_mul hyV hV) hzinv
        exact hx3 hmem3
      rw [image_eq_zero_of_notMem_tsupport harg_not, mul_zero]
  have hge0 := (gleasonWeightFun_mem_Icc (α := α) hε hψ_Icc x).1
  exact hx (le_antisymm hzero hge0)

theorem continuous_gleasonWeightFun [LocallyCompactSpace G] [T2Space G] {α : G → ℝ} {ε : ℝ}
    (hε : 0 < ε) {V₀ : Set G} (hV₀_comp : IsCompact V₀)
    (hword : ∀ w ≤ ε, ∀ y, HasWordWeight α w y → y ∈ V₀)
    {ψ : G → ℝ} (hψ_cont : Continuous ψ) (hψ_comp : HasCompactSupport ψ)
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) :
    Continuous (gleasonWeightFun α ε ψ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  obtain ⟨W, hW_nhds, _, hW_right⟩ :=
    exists_nhds_one_abs_sub_le_of_hasCompactSupport hψ_cont hψ_comp (η := η / 2) (by positivity)
  obtain ⟨W', hW'_nhds, hW'_conj⟩ := exists_nhds_one_conj_subset_of_isCompact hV₀_comp hW_nhds
  have hmem_nhds : (fun v ↦ x₀ * v) '' (W' ∩ W'⁻¹) ∈ 𝓝 x₀ := by
    have hsym_nhds : W' ∩ W'⁻¹ ∈ 𝓝 (1 : G) :=
      Filter.inter_mem hW'_nhds (by simpa using inv_mem_nhds_one G hW'_nhds)
    have hmap := (Homeomorph.mulLeft x₀).map_nhds_eq (1 : G)
    simp only [Homeomorph.coe_mulLeft, mul_one] at hmap
    rw [← hmap]
    exact Filter.image_mem_map hsym_nhds
  filter_upwards [hmem_nhds] with x hx
  rcases hx with ⟨v, ⟨hv, hvinv⟩, rfl⟩
  have hbound : ∀ a b : G, (∃ u ∈ W', a = b * u) →
      gleasonWeightFun α ε ψ a ≤ gleasonWeightFun α ε ψ b + η / 2 := by
    rintro a b ⟨u, hu, rfl⟩
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨w₁, w₂, hw₁, hw₂, hsum, y, z, hy, hz, rfl⟩)
    · linarith [(gleasonWeightFun_mem_Icc (α := α) hε hψ_Icc b).1]
    · have hzV : z ∈ V₀ := hword w₂ (by linarith) z hz
      have hconj : z⁻¹ * u * z ∈ W := hW'_conj z hzV u hu
      have hψ_diff : |ψ (y⁻¹ * (b * u) * z) - ψ (y⁻¹ * b * z)| < η / 2 := by
        have hrew : y⁻¹ * (b * u) * z = (y⁻¹ * b * z) * (z⁻¹ * u * z) := by group
        rw [hrew]
        exact hW_right (y⁻¹ * b * z) (z⁻¹ * u * z) hconj
      have hcoeff_nn : 0 ≤ 1 - (w₁ + w₂) / ε := by
        have : (w₁ + w₂) / ε ≤ 1 := (div_le_one hε).mpr hsum
        linarith
      have hcoeff_le1 : 1 - (w₁ + w₂) / ε ≤ 1 := by
        have : 0 ≤ (w₁ + w₂) / ε := div_nonneg (add_nonneg hw₁ hw₂) hε.le
        linarith
      have hle_b : (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * b * z) ≤ gleasonWeightFun α ε ψ b :=
        le_csSup (gleasonWeightFun_bddAbove hε hψ_Icc b)
          (Or.inr ⟨w₁, w₂, hw₁, hw₂, hsum, y, z, hy, hz, rfl⟩)
      have hsub : ψ (y⁻¹ * (b * u) * z) ≤ ψ (y⁻¹ * b * z) + η / 2 := by
        linarith [(abs_le.mp hψ_diff.le).2]
      calc (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * (b * u) * z)
          ≤ (1 - (w₁ + w₂) / ε) * (ψ (y⁻¹ * b * z) + η / 2) :=
              mul_le_mul_of_nonneg_left hsub hcoeff_nn
        _ = (1 - (w₁ + w₂) / ε) * ψ (y⁻¹ * b * z) + (1 - (w₁ + w₂) / ε) * (η / 2) := by ring
        _ ≤ gleasonWeightFun α ε ψ b + 1 * (η / 2) :=
              add_le_add hle_b (mul_le_mul_of_nonneg_right hcoeff_le1 (by positivity))
        _ = gleasonWeightFun α ε ψ b + η / 2 := by ring
  rw [Real.dist_eq]
  have h1 : gleasonWeightFun α ε ψ (x₀ * v) ≤ gleasonWeightFun α ε ψ x₀ + η / 2 :=
    hbound (x₀ * v) x₀ ⟨v, hv, rfl⟩
  have h2 : gleasonWeightFun α ε ψ x₀ ≤ gleasonWeightFun α ε ψ (x₀ * v) + η / 2 :=
    hbound x₀ (x₀ * v) ⟨v⁻¹, hvinv, by group⟩
  rw [abs_lt]
  constructor <;> linarith

/-- Modular-weighted right translation `(R̃_g u)(y) = Δ(g) * u (y * g⁻¹)`. -/
noncomputable def modRightTrans [LocallyCompactSpace G] (g : G) (u : G → ℝ) (y : G) : ℝ :=
  (Measure.modularCharacter g : ℝ) * u (y * g⁻¹)

@[simp]
theorem modRightTrans_apply [LocallyCompactSpace G] (g : G) (u : G → ℝ) (y : G) :
    modRightTrans g u y = (Measure.modularCharacter g : ℝ) * u (y * g⁻¹) := rfl

theorem convLeft_leftTrans [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {u φ : G → ℝ} (hu_cont : Continuous u)
    (hu_comp : HasCompactSupport u) (hφ_cont : Continuous φ) (g x : G) :
    convLeft μ u (leftTrans g φ) x = convLeft μ (modRightTrans g u) φ x := by
  unfold convLeft leftTrans modRightTrans
  have hF_cont : Continuous (fun z : G ↦ u (z * g⁻¹) * φ (z⁻¹ * x)) :=
    (hu_cont.comp (continuous_id.mul continuous_const)).mul
      (hφ_cont.comp (continuous_inv.mul continuous_const))
  have hF_comp : HasCompactSupport (fun z : G ↦ u (z * g⁻¹) * φ (z⁻¹ * x)) :=
    (hu_comp.comp_homeomorph (Homeomorph.mulRight g⁻¹)).mul_right
  have hshift :=
    TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μ) hF_cont hF_comp g
  simp only [mul_inv_cancel_right, smul_eq_mul] at hshift
  rw [← integral_const_mul] at hshift
  have hL : (∫ y, u y * φ (g⁻¹ * (y⁻¹ * x)) ∂μ) = ∫ y, u y * φ ((y * g)⁻¹ * x) ∂μ := by
    congr 1
    ext y
    rw [mul_inv_rev, mul_assoc]
  rw [hL, hshift]
  congr 1
  ext y
  ring

/-- **Exact telescoping operator estimate** for `convLeft μ u` composed with `(L_w - I)`:
for any `k ≥ 1`, any `w ∈ G`, and any continuous bounded `χ`:
`|convLeft μ u (L_w χ - χ) x| ≤ (1/k) * ‖u‖_{L¹} * M_k + ‖R̃_w u - u‖_{L¹} * M_max`,
where `M_k` bounds `|χ (w⁻ᵏ * z) - χ z|` and `M_max` bounds `|χ (w⁻ʲ * z) - χ z|` for `j < k`. -/
theorem abs_convLeft_leftTrans_sub_le [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {u χ : G → ℝ}
    (hu_cont : Continuous u) (hu_comp : HasCompactSupport u) (hχ_cont : Continuous χ)
    (w : G) {k : ℕ} (hk : 0 < k) {M_k M_max : ℝ}
    (hMk : ∀ z, |χ ((w ^ k)⁻¹ * z) - χ z| ≤ M_k)
    (hMmax : ∀ j < k, ∀ z, |χ ((w ^ j)⁻¹ * z) - χ z| ≤ M_max) (x : G) :
    |convLeft μ u (fun z ↦ leftTrans w χ z - χ z) x| ≤
      (1 / (k : ℝ)) * (∫ y, |u y| ∂μ) * M_k +
      (∫ y, |modRightTrans w u y - u y| ∂μ) * M_max := by
  have hint_shift : ∀ (g : G) (v : G → ℝ), Continuous v → HasCompactSupport v →
      Integrable (fun y ↦ v y * χ (g⁻¹ * (y⁻¹ * x))) μ := fun g v hv_c hv_cs ↦
    (hv_c.mul (hχ_cont.comp (continuous_const.mul (continuous_inv.mul continuous_const))))
      |>.integrable_of_hasCompactSupport hv_cs.mul_right
  have hu_int_abs : Integrable (fun y ↦ |u y|) μ :=
    hu_cont.abs.integrable_of_hasCompactSupport hu_comp.abs
  have hmod_comp : HasCompactSupport (modRightTrans w u) :=
    HasCompactSupport.mul_left (f := fun _ ↦ (Measure.modularCharacter w : ℝ))
      (hu_comp.comp_homeomorph (Homeomorph.mulRight w⁻¹))
  have hdu_cont : Continuous (fun y ↦ modRightTrans w u y - u y) :=
    (continuous_const.mul (hu_cont.comp (continuous_id.mul continuous_const))).sub hu_cont
  have hdu_comp : HasCompactSupport (fun y ↦ modRightTrans w u y - u y) :=
    hmod_comp.sub hu_comp
  have hdu_int_abs : Integrable (fun y ↦ |modRightTrans w u y - u y|) μ :=
    hdu_cont.abs.integrable_of_hasCompactSupport hdu_comp.abs
  -- Step 1: telescoping identity `k * convLeft u (L_w χ - χ) x = convLeft u (L_{w^k} χ - χ) x -
  --   ∑_{j < k} convLeft (R̃_w u - u) (L_{w^j} χ - χ) x`.
  have hdiff_eq : ∀ (η : G → ℝ), Continuous η →
      convLeft μ u (fun z ↦ leftTrans w η z - η z) x =
      convLeft μ (fun y ↦ modRightTrans w u y - u y) η x := fun η hη_cont ↦ by
    have h1 : Integrable (fun y ↦ u y * leftTrans w η (y⁻¹ * x)) μ :=
      (hu_cont.mul (hη_cont.comp (continuous_const.mul
        (continuous_inv.mul continuous_const)))).integrable_of_hasCompactSupport hu_comp.mul_right
    have h2 : Integrable (fun y ↦ u y * η (y⁻¹ * x)) μ :=
      (hu_cont.mul (hη_cont.comp
        (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport hu_comp.mul_right
    rw [convLeft_sub μ h1 h2, convLeft_leftTrans μ hu_cont hu_comp hη_cont w x]
    unfold convLeft
    have h1' : Integrable (fun y ↦ modRightTrans w u y * η (y⁻¹ * x)) μ :=
      ((continuous_const.mul (hu_cont.comp (continuous_id.mul continuous_const))).mul
        (hη_cont.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
          hmod_comp.mul_right
    rw [← integral_sub h1' h2]
    congr 1
    ext y
    ring
  have htel_step : ∀ j : ℕ,
      convLeft μ u (fun z ↦ leftTrans (w ^ (j + 1)) χ z - leftTrans (w ^ j) χ z) x -
      convLeft μ u (fun z ↦ leftTrans w χ z - χ z) x =
      convLeft μ (fun y ↦ modRightTrans w u y - u y)
        (fun z ↦ leftTrans (w ^ j) χ z - χ z) x := fun j ↦ by
    have hη_cont : Continuous (fun z ↦ leftTrans (w ^ j) χ z - χ z) :=
      (hχ_cont.comp (continuous_const.mul continuous_id)).sub hχ_cont
    rw [← hdiff_eq _ hη_cont]
    have hA : Integrable (fun y ↦ u y * (leftTrans (w ^ (j + 1)) χ (y⁻¹ * x))) μ :=
      hint_shift (w ^ (j + 1)) u hu_cont hu_comp
    have hB : Integrable (fun y ↦ u y * (leftTrans (w ^ j) χ (y⁻¹ * x))) μ :=
      hint_shift (w ^ j) u hu_cont hu_comp
    have hC : Integrable (fun y ↦ u y * (leftTrans w χ (y⁻¹ * x))) μ :=
      hint_shift w u hu_cont hu_comp
    have hD : Integrable (fun y ↦ u y * χ (y⁻¹ * x)) μ := by
      simpa using hint_shift 1 u hu_cont hu_comp
    rw [convLeft_sub μ hA hB, convLeft_sub μ hC hD]
    have hL : Integrable (fun y ↦ u y * (leftTrans w (fun z ↦ leftTrans (w ^ j) χ z - χ z)
        (y⁻¹ * x))) μ := by
      have hrew : (fun y ↦ u y * (leftTrans w (fun z ↦ leftTrans (w ^ j) χ z - χ z) (y⁻¹ * x))) =
          (fun y ↦ u y * leftTrans (w ^ (j + 1)) χ (y⁻¹ * x) -
            u y * leftTrans w χ (y⁻¹ * x)) := by
        ext y
        simp only [leftTrans, pow_succ', mul_inv_rev, mul_assoc]
        ring
      rw [hrew]
      exact hA.sub hC
    have hR : Integrable (fun y ↦ u y * (leftTrans (w ^ j) χ (y⁻¹ * x) - χ (y⁻¹ * x))) μ := by
      have hrew : (fun y ↦ u y * (leftTrans (w ^ j) χ (y⁻¹ * x) - χ (y⁻¹ * x))) =
          (fun y ↦ u y * leftTrans (w ^ j) χ (y⁻¹ * x) - u y * χ (y⁻¹ * x)) := by
        ext y; ring
      rw [hrew]
      exact hB.sub hD
    rw [convLeft_sub μ hL hR]
    unfold convLeft
    have hL_eq : (∫ y, u y * leftTrans w (fun z ↦ leftTrans (w ^ j) χ z - χ z) (y⁻¹ * x) ∂μ) =
        (∫ y, u y * leftTrans (w ^ (j + 1)) χ (y⁻¹ * x) ∂μ) -
        (∫ y, u y * leftTrans w χ (y⁻¹ * x) ∂μ) := by
      rw [← integral_sub hA hC]
      congr 1; ext y; simp only [leftTrans, pow_succ', mul_inv_rev, mul_assoc]; ring
    have hR_eq : (∫ y, u y * (leftTrans (w ^ j) χ (y⁻¹ * x) - χ (y⁻¹ * x)) ∂μ) =
        (∫ y, u y * leftTrans (w ^ j) χ (y⁻¹ * x) ∂μ) - (∫ y, u y * χ (y⁻¹ * x) ∂μ) := by
      rw [← integral_sub hB hD]
      congr 1; ext y; ring
    rw [hL_eq, hR_eq]
    ring
  have hsum_tel :
      (∑ j ∈ Finset.range k,
        convLeft μ u (fun z ↦ leftTrans (w ^ (j + 1)) χ z - leftTrans (w ^ j) χ z) x) =
      convLeft μ u (fun z ↦ leftTrans (w ^ k) χ z - χ z) x := by
    have hsplit : ∀ j : ℕ,
        convLeft μ u (fun z ↦ leftTrans (w ^ (j + 1)) χ z - leftTrans (w ^ j) χ z) x =
        convLeft μ u (leftTrans (w ^ (j + 1)) χ) x - convLeft μ u (leftTrans (w ^ j) χ) x :=
      fun j ↦ convLeft_sub μ (hint_shift (w ^ (j + 1)) u hu_cont hu_comp)
        (hint_shift (w ^ j) u hu_cont hu_comp)
    simp_rw [hsplit]
    rw [Finset.sum_range_sub (fun j ↦ convLeft μ u (leftTrans (w ^ j) χ) x) k]
    have h0 : leftTrans (w ^ 0) χ = χ := by ext z; simp [leftTrans]
    rw [h0, ← convLeft_sub μ (hint_shift (w ^ k) u hu_cont hu_comp)
      (by simpa using hint_shift 1 u hu_cont hu_comp)]
  have hident :
      (k : ℝ) * convLeft μ u (fun z ↦ leftTrans w χ z - χ z) x =
      convLeft μ u (fun z ↦ leftTrans (w ^ k) χ z - χ z) x -
      ∑ j ∈ Finset.range k,
        convLeft μ (fun y ↦ modRightTrans w u y - u y)
          (fun z ↦ leftTrans (w ^ j) χ z - χ z) x := by
    have h1 := Finset.sum_congr (s₁ := Finset.range k) rfl (fun j _ ↦ htel_step j)
    rw [Finset.sum_sub_distrib, hsum_tel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbound_k :
      |(k : ℝ) * convLeft μ u (fun z ↦ leftTrans w χ z - χ z) x| ≤
      (∫ y, |u y| ∂μ) * M_k +
      (k : ℝ) * ((∫ y, |modRightTrans w u y - u y| ∂μ) * M_max) := by
    rw [hident]
    calc |convLeft μ u (fun z ↦ leftTrans (w ^ k) χ z - χ z) x -
            ∑ j ∈ Finset.range k,
              convLeft μ (fun y ↦ modRightTrans w u y - u y)
                (fun z ↦ leftTrans (w ^ j) χ z - χ z) x|
        ≤ |convLeft μ u (fun z ↦ leftTrans (w ^ k) χ z - χ z) x| +
          |∑ j ∈ Finset.range k,
              convLeft μ (fun y ↦ modRightTrans w u y - u y)
                (fun z ↦ leftTrans (w ^ j) χ z - χ z) x| := abs_sub _ _
      _ ≤ (∫ y, |u y| ∂μ) * M_k +
          ∑ j ∈ Finset.range k,
            |convLeft μ (fun y ↦ modRightTrans w u y - u y)
              (fun z ↦ leftTrans (w ^ j) χ z - χ z) x| :=
          add_le_add (abs_convLeft_le μ hu_int_abs hMk x) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∫ y, |u y| ∂μ) * M_k +
          ∑ _j ∈ Finset.range k,
            (∫ y, |modRightTrans w u y - u y| ∂μ) * M_max := by
          gcongr with j hj
          exact abs_convLeft_le μ hdu_int_abs (hMmax j (Finset.mem_range.mp hj)) x
      _ = (∫ y, |u y| ∂μ) * M_k +
          (k : ℝ) * ((∫ y, |modRightTrans w u y - u y| ∂μ) * M_max) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [abs_mul, abs_of_pos hk_pos] at hbound_k
  calc |convLeft μ u (fun z ↦ leftTrans w χ z - χ z) x|
      = (1 / (k : ℝ)) * ((k : ℝ) * |convLeft μ u (fun z ↦ leftTrans w χ z - χ z) x|) := by
          field_simp [hk_pos.ne']
    _ ≤ (1 / (k : ℝ)) * ((∫ y, |u y| ∂μ) * M_k +
          (k : ℝ) * ((∫ y, |modRightTrans w u y - u y| ∂μ) * M_max)) :=
          mul_le_mul_of_nonneg_left hbound_k (by positivity)
    _ = (1 / (k : ℝ)) * (∫ y, |u y| ∂μ) * M_k +
          (∫ y, |modRightTrans w u y - u y| ∂μ) * M_max := by
          field_simp [hk_pos.ne']

end Convolution

end TopologicalGroup
