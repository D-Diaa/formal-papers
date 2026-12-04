/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SubmodularHypergraph.NodalTheorem
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Discrete Choquet Coarea and Thresholding Inequalities for Submodular Hypergraphs

This module establishes elementary and Amghibech two-point scalar power-difference inequalities,
hyperedge subtype restriction of `edgeLovasz`, and discrete Choquet coarea expansion and
conductance thresholding bounds for general and homogeneous submodular hypergraph `p`-Laplacians
(`1 ≤ p`).

## Main declarations

* `SubmodularHypergraph.rpow_sub_rpow_le_mul_rpow`: elementary power-difference bound
  `a ^ p - b ^ p ≤ p * (a - b) * a ^ (p - 1)` for `0 ≤ b ≤ a` and `1 ≤ p`.
* `SubmodularHypergraph.rpow_sub_rpow_le_of_le` and `SubmodularHypergraph.abs_rpow_sub_rpow_le`:
  Amghibech's two-point power-difference inequality
  `a ^ p - b ^ p ≤ (p / 2 ^ (1 - 1 / p)) * (a - b) * (a ^ p + b ^ p) ^ (1 - 1 / p)`.
* `SubmodularHypergraph.exists_threshold_expansion_one_le`: discrete Choquet coarea thresholding
  at `p = 1`.
* `SubmodularHypergraph.exists_threshold_expansion_le` and
  `SubmodularHypergraph.exists_threshold_expansion_le_of_isHomogeneous`: discrete Choquet
  expansion thresholding for `1 ≤ p` in general and homogeneous submodular hypergraphs.
* `SubmodularHypergraph.exists_threshold_conductance_le_of_vol_support_le`: conductance
  thresholding under the half-volume support bound `G.vol (posSupport x) ≤ G.vol Finset.univ / 2`.
-/

@[expose] public section

open TauCeti
open scoped BigOperators Finset InnerProductSpace

namespace SubmodularHypergraph

section ScalarPowerInequalities

/-- Elementary power-difference inequality `a ^ p - b ^ p ≤ p * (a - b) * a ^ (p - 1)` for
`0 ≤ b ≤ a` and `1 ≤ p`. -/
theorem rpow_sub_rpow_le_mul_rpow {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ p - b ^ p ≤ p * (a - b) * a ^ (p - 1) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  have ha_pos : 0 < a := hb.trans_lt hlt
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc b a) :=
    (Real.continuous_rpow_const (zero_lt_one.trans hp_gt).le).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo b a, HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
    fun _ ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hb.trans_lt ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ p)
    (fun t ↦ p * t ^ (p - 1)) hlt hcont hderiv
  have heq : a ^ p - b ^ p = p * (a - b) * c ^ (p - 1) := by
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have h1 := (eq_div_iff hne).mp hslope
    linarith
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hb.trans_lt hc.1).le hc.2.le (sub_nonneg.mpr hp))
    (mul_nonneg (zero_lt_one.trans_le hp).le (sub_nonneg.mpr hba))

/-- **Amghibech two-point power-difference inequality** (`0 ≤ b ≤ a`, `1 ≤ p`):
`a ^ p - b ^ p ≤ (p / 2 ^ (1 - 1 / p)) * (a - b) * (a ^ p + b ^ p) ^ (1 - 1 / p)`. -/
theorem rpow_sub_rpow_le_of_le {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ p - b ^ p ≤
      (p / (2 : ℝ) ^ (1 - 1 / p)) * (a - b) * (a ^ p + b ^ p) ^ (1 - 1 / p) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  have hp0 : 0 < p := zero_lt_one.trans hp_gt
  have ha_pos : 0 < a := hb.trans_lt hlt
  let u : ℝ → ℝ := fun s ↦ (1 - s) * a + s * b
  let v : ℝ → ℝ := fun s ↦ (1 - s) * b + s * a
  let F : ℝ → ℝ := fun s ↦ u s ^ p - v s ^ p
  let F' : ℝ → ℝ := fun s ↦ -p * (a - b) * (u s ^ (p - 1) + v s ^ (p - 1))
  have hu_pos : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < u s := fun s hs ↦ by
    dsimp [u]; nlinarith [hs.1, hs.2]
  have hv_pos : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < v s := fun s hs ↦ by
    dsimp [v]; nlinarith [hs.1, hs.2]
  have hcont_u : Continuous u := by fun_prop
  have hcont_v : Continuous v := by fun_prop
  have hcontF : ContinuousOn F (Set.Icc 0 (1 / 2)) :=
    (((Real.continuous_rpow_const hp0.le).comp hcont_u).sub
      ((Real.continuous_rpow_const hp0.le).comp hcont_v)).continuousOn
  have hderivF : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F (F' s) s := fun s hs ↦ by
    have hdu : HasDerivAt u (b - a) s := by
      have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const a).add
        ((hasDerivAt_id s).mul_const b)
      convert h using 1
      · ext t; simp [u]
      · ring
    have hdv : HasDerivAt v (a - b) s := by
      have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const b).add
        ((hasDerivAt_id s).mul_const a)
      convert h using 1
      · ext t; simp [v]
      · ring
    have h1 := (Real.hasDerivAt_rpow_const (p := p)
      (Or.inl (hu_pos s ⟨hs.1.le, hs.2.le⟩).ne')).comp s hdu
    have h2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hv_pos s hs).ne')).comp s hdv
    convert h1.sub h2 using 1
    · ext t; simp [F]
    · dsimp [F']; ring
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope F F' (by norm_num : (0 : ℝ) < 1 / 2)
    hcontF hderivF
  have hF0 : F 0 = a ^ p - b ^ p := by simp [F, u, v]
  have hFhalf : F (1 / 2) = 0 := by
    dsimp [F, u, v]
    have heq : (1 - (1 / 2 : ℝ)) * a + 1 / 2 * b = (1 - (1 / 2 : ℝ)) * b + 1 / 2 * a := by ring
    rw [heq, sub_self]
  have hdiff_eq : a ^ p - b ^ p = p * (a - b) * ((u s ^ (p - 1) + v s ^ (p - 1)) / 2) := by
    rw [hF0, hFhalf] at hslope
    norm_num at hslope
    linarith
  have hus_pos : 0 < u s := hu_pos s ⟨hs.1.le, hs.2.le⟩
  have hvs_pos : 0 < v s := hv_pos s hs
  have hconv := convexOn_rpow hp
  have hu_conv : u s ^ p ≤ (1 - s) * a ^ p + s * b ^ p :=
    hconv.2 ha_pos.le hb (by linarith [hs.2]) hs.1.le (by ring)
  have hv_conv : v s ^ p ≤ (1 - s) * b ^ p + s * a ^ p :=
    hconv.2 hb ha_pos.le (by linarith [hs.2]) hs.1.le (by ring)
  have hsum_uv : u s ^ p + v s ^ p ≤ a ^ p + b ^ p := by linarith
  let q : ℝ := p / (p - 1)
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
  have hq_gt1 : 1 ≤ q := by
    dsimp [q]; rw [le_div_iff₀ hp1_pos]; linarith
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    (fun _ ↦ (1 / 2 : ℝ)) (fun j ↦ if j = 0 then u s ^ (p - 1) else v s ^ (p - 1))
    (fun _ _ ↦ by norm_num) (by simp)
    (fun j _ ↦ by fin_cases j <;> simp [Real.rpow_nonneg hus_pos.le, Real.rpow_nonneg hvs_pos.le])
    hq_gt1
  have hmean2 : ((1 / 2 : ℝ) * u s ^ (p - 1) + 1 / 2 * v s ^ (p - 1)) ^ q ≤
      (1 / 2 : ℝ) * (u s ^ (p - 1)) ^ q + 1 / 2 * (v s ^ (p - 1)) ^ q := by
    simpa [Fin.sum_univ_two] using hmean
  have hpow_simp : ∀ t : ℝ, 0 < t → (t ^ (p - 1)) ^ q = t ^ p := fun t ht ↦ by
    rw [← Real.rpow_mul ht.le]
    congr 1; dsimp [q]; exact mul_div_cancel₀ p hp1_pos.ne'
  rw [hpow_simp (u s) hus_pos, hpow_simp (v s) hvs_pos] at hmean2
  have hexp_eq : 1 - 1 / p = 1 / q := by
    dsimp [q]; field_simp
  have hexp_pos : 0 < 1 - 1 / p := by
    rw [hexp_eq]; exact div_pos one_pos (div_pos hp0 hp1_pos)
  have havg_nn : 0 ≤ (u s ^ (p - 1) + v s ^ (p - 1)) / 2 := by positivity
  have hlhs_eq : (1 / 2 : ℝ) * u s ^ (p - 1) + 1 / 2 * v s ^ (p - 1) =
      (u s ^ (p - 1) + v s ^ (p - 1)) / 2 := by ring
  have hrhs_le : (1 / 2 : ℝ) * u s ^ p + 1 / 2 * v s ^ p ≤ (a ^ p + b ^ p) / 2 := by linarith
  have hq_le : ((u s ^ (p - 1) + v s ^ (p - 1)) / 2) ^ q ≤ (a ^ p + b ^ p) / 2 :=
    (hlhs_eq ▸ hmean2).trans hrhs_le
  have hinv_le := Real.rpow_le_rpow (Real.rpow_nonneg havg_nn q) hq_le hexp_pos.le
  rw [← Real.rpow_mul havg_nn, hexp_eq, mul_one_div_cancel (div_pos hp0 hp1_pos).ne',
    Real.rpow_one, ← hexp_eq,
    Real.div_rpow (add_nonneg (Real.rpow_nonneg ha_pos.le p) (Real.rpow_nonneg hb p))
      (by norm_num)] at hinv_le
  rw [hdiff_eq]
  calc
    p * (a - b) * ((u s ^ (p - 1) + v s ^ (p - 1)) / 2)
      ≤ p * (a - b) * ((a ^ p + b ^ p) ^ (1 - 1 / p) / (2 : ℝ) ^ (1 - 1 / p)) :=
      mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hp0.le (sub_nonneg.mpr hba))
    _ = (p / (2 : ℝ) ^ (1 - 1 / p)) * (a - b) * (a ^ p + b ^ p) ^ (1 - 1 / p) := by ring

/-- Symmetric absolute-value form of Amghibech's two-point power-difference inequality for all
`0 ≤ a`, `0 ≤ b`, and `1 ≤ p`. -/
theorem abs_rpow_sub_rpow_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ p - b ^ p| ≤
      (p / (2 : ℝ) ^ (1 - 1 / p)) * |a - b| * (a ^ p + b ^ p) ^ (1 - 1 / p) := by
  rcases le_total b a with hba | hab
  · have h1 : 0 ≤ a ^ p - b ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow hb hba (zero_lt_one.trans_le hp).le)
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact rpow_sub_rpow_le_of_le hp hb hba
  · have h1 : 0 ≤ b ^ p - a ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow ha hab (zero_lt_one.trans_le hp).le)
    rw [← abs_neg (a ^ p - b ^ p), neg_sub, abs_of_nonneg h1,
      ← abs_neg (a - b), neg_sub, abs_of_nonneg (sub_nonneg.mpr hab), add_comm (a ^ p)]
    exact rpow_sub_rpow_le_of_le hp ha hab

end ScalarPowerInequalities

section ChoquetThresholding

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

private theorem edgeLovasz_eq_subtype (e : Finset V) (z : V → ℝ) :
    G.edgeLovasz e z =
      lovaszExtension (fun T : Finset e ↦ G.edgeCut e (T.map ⟨Subtype.val, Subtype.val_injective⟩))
        (fun u : e ↦ z u.1) := by
  classical
  let emb : e ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let F_e : Finset e → ℝ := fun T ↦ G.edgeCut e (T.map emb)
  have hF0 : F_e ∅ = 0 := by simp [F_e, G.edgeCut_empty]
  have hFsub : TauCeti.IsSubmodular F_e := (TauCeti.isSubmodular_def _).mpr fun A B ↦ by
    dsimp [F_e]
    rw [Finset.map_union, Finset.map_inter]
    exact (TauCeti.isSubmodular_def _).mp (G.isSubmodular_edgeCut e) (A.map emb) (B.map emb)
  have hmap_univ : (Finset.univ : Finset e).map emb = e := by ext v; simp [emb]
  apply le_antisymm
  · obtain ⟨g, hg⟩ := nonempty_lovaszSubdiff (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) z
    have hg_sub : g ∈ G.edgeSubdiff e z := by rwa [edgeSubdiff_def]
    have hg_bp := (mem_lovaszSubdiff_iff_mem_basePolyhedron (G.edgeCut_empty e)
      (G.isSubmodular_edgeCut e)).mp hg |>.1
    let g_e : e → ℝ := fun u ↦ g u.1
    have hge_bp : g_e ∈ basePolyhedron F_e := by
      refine ⟨fun T ↦ ?_, ?_⟩
      · change ∑ u ∈ T, g (emb u) ≤ G.edgeCut e (T.map emb)
        rw [← Finset.sum_map T emb g]
        exact hg_bp.1 (T.map emb)
      · change ∑ u ∈ (Finset.univ : Finset e), g (emb u) = F_e Finset.univ
        rw [← Finset.sum_map Finset.univ emb g, hmap_univ]
        change ∑ v ∈ e, g v = G.edgeCut e ((Finset.univ : Finset e).map emb)
        rw [hmap_univ, G.edgeCut_self, Finset.sum_subset (Finset.subset_univ e)]
        · exact hg_bp.2.trans (G.edgeCut_univ e)
        · intro v _ hve; exact G.apply_eq_zero_of_mem_edgeSubdiff hg_sub hve
    rw [edgeLovasz_def, ← sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff hg,
      lovaszExtension_eq_sSup_basePolyhedron hF0 hFsub]
    have hsum_eq : (∑ v : V, z v * g v) = ∑ u : e, z u.1 * g_e u := by
      rw [← Finset.sum_subset (Finset.subset_univ e)]
      · rw [← Finset.sum_attach e]; rfl
      · intro v _ hve; rw [G.apply_eq_zero_of_mem_edgeSubdiff hg_sub hve, mul_zero]
    rw [hsum_eq]
    have hbdd : BddAbove ((fun y : e → ℝ ↦ ∑ u : e, z u.1 * y u) '' basePolyhedron F_e) :=
      ((isCompact_basePolyhedron F_e).image
        (by fun_prop)).bddAbove
    exact le_csSup hbdd ⟨g_e, hge_bp, rfl⟩
  · obtain ⟨y_e, hye⟩ := nonempty_lovaszSubdiff hF0 hFsub (fun u : e ↦ z u.1)
    have hye_bp := (mem_lovaszSubdiff_iff_mem_basePolyhedron hF0 hFsub).mp hye |>.1
    let t : V → ℝ := fun v ↦ if hv : v ∈ e then y_e ⟨v, hv⟩ else 0
    have ht_bp : t ∈ basePolyhedron (G.edgeCut e) := by
      refine ⟨fun S ↦ ?_, ?_⟩
      · let T : Finset e := Finset.univ.filter (fun u : e ↦ u.1 ∈ S)
        have hT_map : T.map emb = S ∩ e := by ext v; simp [T, emb, and_comm]
        have hsum_S : ∑ v ∈ S, t v = ∑ u ∈ T, y_e u := by
          trans ∑ v ∈ S ∩ e, t v
          · rw [← Finset.sum_subset Finset.inter_subset_left]
            intro v hvS hv_int
            have hve : v ∉ e := fun hve ↦ hv_int (Finset.mem_inter.mpr ⟨hvS, hve⟩)
            simp [t, hve]
          · rw [← hT_map, Finset.sum_map]
            exact Finset.sum_congr rfl fun u _ ↦ by simp [t, emb, u.2]
        rw [hsum_S, ← G.edgeCut_inter e S, ← hT_map]
        exact hye_bp.1 T
      · have hsum_u : (∑ v : V, t v) = ∑ u : e, y_e u := by
          rw [← Finset.sum_subset (Finset.subset_univ e)]
          · rw [← Finset.sum_attach e]
            exact Finset.sum_congr rfl fun u _ ↦ by simp [t, u.2]
          · intro v _ hve; simp [t, hve]
        rw [hsum_u, hye_bp.2, G.edgeCut_univ]
        change G.edgeCut e ((Finset.univ : Finset e).map emb) = 0
        rw [hmap_univ, G.edgeCut_self]
    rw [← sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff hye, edgeLovasz_def,
      lovaszExtension_eq_sSup_basePolyhedron (G.edgeCut_empty e) (G.isSubmodular_edgeCut e)]
    have hsum_eq : (∑ u : e, z u.1 * y_e u) = ∑ v : V, z v * t v := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ e)]
      · rw [← Finset.sum_attach e]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [t, u.2]
      · intro v _ hve; simp [t, hve]
    rw [hsum_eq]
    have hbdd : BddAbove ((fun y : V → ℝ ↦ ∑ v : V, z v * y v) '' basePolyhedron (G.edgeCut e)) :=
      ((isCompact_basePolyhedron (G.edgeCut e)).image
        (by fun_prop)).bddAbove
    exact le_csSup hbdd ⟨t, ht_bp, rfl⟩

private theorem sum_rpow_superadditive {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  | @insert j t hjt ih =>
    have hj : 0 ≤ a j := ha j (Finset.mem_insert_self j t)
    have ht_nn : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum_t : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg ht_nn
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
    refine (add_le_add le_rfl (ih ht_nn)).trans ?_
    by_cases h0 : a j + ∑ i ∈ t, a i = 0
    · have hj0 : a j = 0 := by linarith
      have ht0 : ∑ i ∈ t, a i = 0 := by linarith
      simp [hj0, ht0, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
    · have hpos : 0 < a j + ∑ i ∈ t, a i := lt_of_le_of_ne (add_nonneg hj hsum_t) (Ne.symm h0)
      let u := a j / (a j + ∑ i ∈ t, a i)
      let v := (∑ i ∈ t, a i) / (a j + ∑ i ∈ t, a i)
      have hu0 : 0 ≤ u := div_nonneg hj hpos.le
      have hu1 : u ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hv0 : 0 ≤ v := div_nonneg hsum_t hpos.le
      have hv1 : v ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have huv_le : u ^ p + v ^ p ≤ 1 :=
        (add_le_add (Real.rpow_le_self_of_le_one hu0 hu1 hp)
          (Real.rpow_le_self_of_le_one hv0 hv1 hp)).trans_eq (by dsimp [u, v]; field_simp)
      have hmul := mul_le_mul_of_nonneg_right huv_le (Real.rpow_nonneg hpos.le p)
      rw [one_mul, add_mul, ← Real.mul_rpow hu0 hpos.le, ← Real.mul_rpow hv0 hpos.le] at hmul
      dsimp [u, v] at hmul
      rwa [div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hmul

private theorem edgeLovasz_rpow_vec_le {p : ℝ} (hp : 1 < p) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    {e : Finset V} (he : e ∈ G.edges) :
    G.edgeLovasz e (fun v ↦ (x v) ^ p) ≤
      p * G.edgeLovasz e x * (∑ v ∈ e, (x v) ^ p) ^ (1 - 1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [q]; field_simp; ring
  have hexp_eq : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp
  let emb : e ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let F_e : Finset e → ℝ := fun T ↦ G.edgeCut e (T.map emb)
  have hF0 : F_e ∅ = 0 := by simp [F_e, G.edgeCut_empty]
  have hFuniv : F_e Finset.univ = 0 := by
    change G.edgeCut e ((Finset.univ : Finset e).map emb) = 0
    have hm : (Finset.univ : Finset e).map emb = e := by ext v; simp [emb]
    rw [hm, G.edgeCut_self]
  have hcard_e := G.two_le_card_of_mem_edges he
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card e = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rw [Fintype.card_coe]; omega)
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone (fun u : e ↦ x u.1)
  let σ : Fin (m + 1) ≃ e := (finCongr hm.symm).trans σ₀
  have hσ_x : Antitone ((fun u : e ↦ x u.1) ∘ σ) := fun i j hij ↦ hσ₀ (by simpa [σ] using hij)
  have hσ_xp : Antitone ((fun u : e ↦ (x u.1) ^ p) ∘ σ) := fun i j hij ↦
    Real.rpow_le_rpow (hx (σ j).1) (hσ_x hij) hp0.le
  rw [G.edgeLovasz_eq_subtype e (fun v ↦ (x v) ^ p), G.edgeLovasz_eq_subtype e x,
    lovaszExtension_eq_sum_chainPrefix (F := F_e) (x := fun u : e ↦ (x u.1) ^ p) hF0 σ hσ_xp,
    lovaszExtension_eq_sum_chainPrefix (F := F_e) (x := fun u : e ↦ x u.1) hF0 σ hσ_x,
    hFuniv, mul_zero, add_zero, mul_zero, add_zero]
  let f : Fin m → ℝ := fun k ↦
    (x (σ k.castSucc).1 - x (σ k.succ).1) * F_e (chainPrefix σ k.castSucc.succ)
  let g : Fin m → ℝ := fun k ↦ (x (σ k.castSucc).1) ^ (p - 1)
  have hf_nn : ∀ k : Fin m, 0 ≤ f k := fun k ↦
    mul_nonneg (sub_nonneg.mpr (hσ_x (Fin.castSucc_le_succ k))) (G.edgeCut_nonneg e _)
  have hg_nn : ∀ k : Fin m, 0 ≤ g k := fun k ↦ Real.rpow_nonneg (hx _) _
  have hstep1 : ∑ k : Fin m,
      ((x (σ k.castSucc).1) ^ p - (x (σ k.succ).1) ^ p) * F_e (chainPrefix σ k.castSucc.succ) ≤
      p * ∑ k : Fin m, f k * g k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hd := rpow_sub_rpow_le_mul_rpow hp.le (hx (σ k.succ).1) (hσ_x (Fin.castSucc_le_succ k))
    have hmul := mul_le_mul_of_nonneg_right hd
      (show 0 ≤ F_e (chainPrefix σ k.castSucc.succ) from G.edgeCut_nonneg e _)
    dsimp only [Function.comp_apply] at hmul
    dsimp [f, g]; linarith
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun k _ ↦ hf_nn k) (fun k _ ↦ hg_nn k)
  have hf_sum_le : (∑ k : Fin m, f k ^ p) ^ (1 / p) ≤ ∑ k : Fin m, f k := by
    have hsup := sum_rpow_superadditive Finset.univ f (fun k _ ↦ hf_nn k) hp.le
    have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf_nn k) p)
      hsup (div_nonneg zero_le_one hp0.le)
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ hf_nn k),
      mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
  have hg_sum_le : (∑ k : Fin m, g k ^ q) ^ (1 / q) ≤ (∑ v ∈ e, (x v) ^ p) ^ (1 - 1 / p) := by
    have hgq : ∀ k : Fin m, g k ^ q = (x (σ k.castSucc).1) ^ p := fun k ↦ by
      dsimp [g, q]
      rw [← Real.rpow_mul (hx _)]
      congr 1; exact mul_div_cancel₀ p hp1_pos.ne'
    have hsub_sum : ∑ k : Fin m, g k ^ q ≤ ∑ v ∈ e, (x v) ^ p := by
      simp_rw [hgq]
      let inj : Fin m ↪ e := ⟨fun k ↦ σ k.castSucc,
        fun a b hab ↦ Fin.castSucc_injective m (σ.injective hab)⟩
      calc
        ∑ k : Fin m, (x (σ k.castSucc).1) ^ p
          = ∑ u ∈ (Finset.univ : Finset (Fin m)).map inj, (x u.1) ^ p :=
          (Finset.sum_map Finset.univ inj (fun u : e ↦ (x u.1) ^ p)).symm
        _ ≤ ∑ u : e, (x u.1) ^ p :=
          Finset.sum_le_univ_sum_of_nonneg fun u ↦ Real.rpow_nonneg (hx u.1) p
        _ = ∑ v ∈ e, (x v) ^ p := Finset.sum_attach e (fun v ↦ (x v) ^ p)
    rw [hexp_eq]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hg_nn k) q)
      hsub_sum (div_nonneg zero_le_one hpq.symm.pos.le)
  rw [mul_assoc]
  refine hstep1.trans (mul_le_mul_of_nonneg_left (hholder.trans ?_) hp0.le)
  exact mul_le_mul hf_sum_le hg_sum_le
    (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hg_nn k) q) _)
    (Finset.sum_nonneg fun k _ ↦ hf_nn k)

private theorem edgeLovasz_rpow_vec_le_of_isHomogeneous (hhom : G.IsHomogeneous)
    {p : ℝ} (hp : 1 < p) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {e : Finset V} (he : e ∈ G.edges) :
    G.edgeLovasz e (fun v ↦ (x v) ^ p) ≤
      (p / (2 : ℝ) ^ (1 - 1 / p)) * G.edgeLovasz e x * (∑ v ∈ e, (x v) ^ p) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hne := G.nonempty_of_mem_edges he
  obtain ⟨u, hue, hu_sup⟩ := Finset.exists_mem_eq_sup' hne x
  obtain ⟨w, hwe, hw_inf⟩ := Finset.exists_mem_eq_inf' hne x
  have hsup_p : e.sup' hne (fun v ↦ (x v) ^ p) = (x u) ^ p := by
    apply le_antisymm
    · refine Finset.sup'_le hne _ fun v hve ↦ Real.rpow_le_rpow (hx v) ?_ hp0.le
      rw [← hu_sup]; exact Finset.le_sup' x hve
    · exact Finset.le_sup' (fun v ↦ (x v) ^ p) hue
  have hinf_p : e.inf' hne (fun v ↦ (x v) ^ p) = (x w) ^ p := by
    apply le_antisymm
    · exact Finset.inf'_le (fun v ↦ (x v) ^ p) hwe
    · refine Finset.le_inf' hne _ fun v hve ↦ Real.rpow_le_rpow (hx w) ?_ hp0.le
      rw [← hw_inf]; exact Finset.inf'_le x hve
  have hw_le_u : x w ≤ x u := by
    rw [← hw_inf]; exact Finset.inf'_le x hue
  rw [G.edgeLovasz_of_isHomogeneous hhom he (fun v ↦ (x v) ^ p),
    G.edgeLovasz_of_isHomogeneous hhom he x, hsup_p, hinf_p, hu_sup, hw_inf]
  rcases eq_or_lt_of_le hw_le_u with heq | hlt
  · simp [heq]
  · have huw_ne : u ≠ w := fun h ↦ hlt.ne' (congrArg x h)
    have hpair_le : (x u) ^ p + (x w) ^ p ≤ ∑ v ∈ e, (x v) ^ p := by
      have hpair : (x u) ^ p + (x w) ^ p = ∑ v ∈ ({u, w} : Finset V), (x v) ^ p :=
        (Finset.sum_pair (f := fun v ↦ (x v) ^ p) huw_ne).symm
      rw [hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset_iff.mpr ⟨hue, Finset.singleton_subset_iff.mpr hwe⟩)
        fun v _ _ ↦ Real.rpow_nonneg (hx v) p
    have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
    refine (rpow_sub_rpow_le_of_le hp.le (hx w) hw_le_u).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (hx u) p) (Real.rpow_nonneg (hx w) p))
        hpair_le hexp_nn)
      (mul_nonneg (div_nonneg hp0.le (by positivity)) (sub_nonneg.mpr hw_le_u))

private theorem pDirichlet_one_rpow_le_of_edgeBound {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hedge : ∀ {e : Finset V}, e ∈ G.edges →
      G.edgeLovasz e (fun v ↦ (x v) ^ p) ≤
        C * G.edgeLovasz e x * (∑ v ∈ e, (x v) ^ p) ^ (1 - 1 / p)) :
    G.pDirichlet 1 (fun v ↦ (x v) ^ p) ≤
      C * G.maxDegRatio ^ (1 - 1 / p) *
        (G.pDirichlet p x) ^ (1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩; dsimp [q]; field_simp; ring
  have hexp_eq : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp
  have h1p_nn : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have h1q_nn : 0 ≤ 1 - 1 / p := by rw [hexp_eq]; exact div_nonneg zero_le_one hpq.symm.pos.le
  let f : Finset V → ℝ := fun e ↦ G.edgeScale e ^ (1 / p) * G.edgeLovasz e x
  let g : Finset V → ℝ := fun e ↦
    G.edgeScale e ^ (1 / q) * (∑ v ∈ e, (x v) ^ p) ^ (1 / q)
  have hf_nn : ∀ e ∈ G.edges, 0 ≤ f e := fun e _ ↦
    mul_nonneg (Real.rpow_nonneg (G.edgeScale_nonneg e) _) (G.edgeLovasz_nonneg e x)
  have hg_nn : ∀ e ∈ G.edges, 0 ≤ g e := fun e _ ↦
    mul_nonneg (Real.rpow_nonneg (G.edgeScale_nonneg e) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hx v) p) _)
  have hstep1 : G.pDirichlet 1 (fun v ↦ (x v) ^ p) ≤ C * ∑ e ∈ G.edges, f e * g e := by
    rw [pDirichlet_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [Real.rpow_one]
    have hscale_split : G.edgeScale e = G.edgeScale e ^ (1 / p) * G.edgeScale e ^ (1 / q) := by
      rw [← Real.rpow_add (G.edgeScale_pos e he)]
      have h1 : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
      rw [h1, Real.rpow_one]
    have hm := mul_le_mul_of_nonneg_left (hedge he) (G.edgeScale_nonneg e)
    refine hm.trans_eq ?_
    dsimp [f, g]
    rw [hexp_eq]
    conv_lhs => rw [hscale_split]
    ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg G.edges hpq hf_nn hg_nn
  have hf_eq : ∑ e ∈ G.edges, f e ^ p = G.pDirichlet p x := by
    rw [pDirichlet_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (G.edgeScale_nonneg e) _) (G.edgeLovasz_nonneg e x),
      ← Real.rpow_mul (G.edgeScale_nonneg e), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hg_le : ∑ e ∈ G.edges, g e ^ q ≤ G.maxDegRatio * G.lpMuNormPow p x := by
    have hgq : ∀ e ∈ G.edges, g e ^ q = G.edgeScale e * ∑ v ∈ e, (x v) ^ p := fun e _ ↦ by
      dsimp [g]
      have hsum_nn : 0 ≤ ∑ v ∈ e, (x v) ^ p :=
        Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hx v) p
      rw [Real.mul_rpow (Real.rpow_nonneg (G.edgeScale_nonneg e) _) (Real.rpow_nonneg hsum_nn _),
        ← Real.rpow_mul (G.edgeScale_nonneg e), ← Real.rpow_mul hsum_nn,
        one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one, Real.rpow_one]
    have hdeg_eq : ∑ e ∈ G.edges, G.edgeScale e * (∑ v ∈ e, (x v) ^ p) =
        ∑ v : V, G.degree v * (x v) ^ p := by
      trans ∑ e ∈ G.edges, ∑ v : V, (if v ∈ e then G.edgeScale e * (x v) ^ p else 0)
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf_e : Finset.univ.filter (· ∈ e) = e := by ext v; simp
        rw [hf_e]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [degree_def, Finset.sum_mul, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl hgq, hdeg_eq, lpMuNormPow_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [abs_of_nonneg (hx v), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G.degree_le_maxDegRatio_mul_mu v)
      (Real.rpow_nonneg (hx v) p)
  have hg_rpow_le : (∑ e ∈ G.edges, g e ^ q) ^ (1 / q) ≤
      G.maxDegRatio ^ (1 - 1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p) := by
    have hr := Real.rpow_le_rpow
      (Finset.sum_nonneg fun e he ↦ Real.rpow_nonneg (hg_nn e he) q) hg_le
      (div_nonneg zero_le_one hpq.symm.pos.le)
    rw [Real.mul_rpow G.maxDegRatio_nonneg (G.lpMuNormPow_nonneg p x)] at hr
    rwa [hexp_eq]
  refine hstep1.trans ?_
  calc
    C * ∑ e ∈ G.edges, f e * g e
      ≤ C * ((G.pDirichlet p x) ^ (1 / p) *
          (G.maxDegRatio ^ (1 - 1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p))) := by
        refine mul_le_mul_of_nonneg_left (hholder.trans ?_) hC
        rw [hf_eq]
        exact mul_le_mul_of_nonneg_left hg_rpow_le
          (Real.rpow_nonneg (G.pDirichlet_nonneg p x) _)
    _ = C * G.maxDegRatio ^ (1 - 1 / p) *
          (G.pDirichlet p x) ^ (1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p) := by ring

/-- Discrete Choquet coarea thresholding at `p = 1`: for any nonnegative nonzero `y : V → ℝ` whose
positive support is a proper subset of `V`, there exists a threshold `0 ≤ θ` such that
`S = posSupport (fun v ↦ y v - θ)` is nonempty, `S ⊆ posSupport y`, and
`G.expansion S ≤ G.pRayleigh 1 y`. -/
theorem exists_threshold_expansion_one_le {y : V → ℝ} (hy_nn : ∀ v, 0 ≤ y v) (hy_ne : y ≠ 0)
    (hsupp_ne : posSupport y ≠ Finset.univ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ (posSupport (fun v ↦ y v - θ)).Nonempty ∧
      posSupport (fun v ↦ y v - θ) ⊆ posSupport y ∧
      G.expansion (posSupport (fun v ↦ y v - θ)) ≤ G.pRayleigh 1 y := by
  have hex_pos : ∃ u : V, 0 < y u := by
    by_contra! hle
    exact hy_ne (funext fun v ↦ le_antisymm (hle v) (hy_nn v))
  obtain ⟨u₀, hu₀⟩ := hex_pos
  have hex_zero : ∃ w : V, y w = 0 := by
    by_contra! hne0
    apply hsupp_ne
    ext v
    simp only [mem_posSupport_iff, Finset.mem_univ, iff_true]
    exact lt_of_le_of_ne (hy_nn v) (hne0 v).symm
  obtain ⟨w₀, hw₀⟩ := hex_zero
  have hneV : Nonempty V := ⟨u₀⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone y
  let σ : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ₀
  have hσ : Antitone (y ∘ σ) := fun i j hij ↦ hσ₀ (by simpa [σ] using hij)
  have hlast0 : y (σ (Fin.last m)) = 0 := by
    apply le_antisymm _ (hy_nn _)
    have hle : y (σ (Fin.last m)) ≤ y (σ (σ.symm w₀)) := hσ (Fin.le_last _)
    rwa [σ.apply_symm_apply, hw₀] at hle
  have hQ1_eq : G.pDirichlet 1 y =
      ∑ j : Fin m, (y (σ j.castSucc) - y (σ j.succ)) *
        G.cutVol (chainPrefix σ j.castSucc.succ) := by
    rw [pDirichlet_def]
    trans ∑ e ∈ G.edges, G.edgeScale e *
        ∑ j : Fin m, (y (σ j.castSucc) - y (σ j.succ)) *
          G.edgeCut e (chainPrefix σ j.castSucc.succ)
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Real.rpow_one, edgeLovasz_def,
        lovaszExtension_eq_sum_chainPrefix (G.edgeCut_empty e) σ hσ, G.edgeCut_univ, mul_zero,
        add_zero]
    · trans ∑ e ∈ G.edges, ∑ j : Fin m,
          (y (σ j.castSucc) - y (σ j.succ)) *
            (G.edgeScale e * G.edgeCut e (chainPrefix σ j.castSucc.succ))
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [cutVol_def, Finset.mul_sum]
  have hvol_eq : G.lpMuNormPow 1 y =
      ∑ j : Fin m, (y (σ j.castSucc) - y (σ j.succ)) *
        G.vol (chainPrefix σ j.castSucc.succ) := by
    have hlov_vol : lovaszExtension G.vol y = G.lpMuNormPow 1 y := by
      have hvol_sub : TauCeti.IsSubmodular G.vol := (TauCeti.isSubmodular_def _).mpr fun A B ↦ by
        simp only [vol_def]
        rw [Finset.sum_union_inter]
      obtain ⟨g, hg⟩ := nonempty_lovaszSubdiff G.vol_empty hvol_sub y
      have hg_bp := (mem_lovaszSubdiff_iff_mem_basePolyhedron G.vol_empty hvol_sub).mp hg |>.1
      have hg_eq : ∀ v : V, g v = G.mu v := fun v ↦ by
        apply le_antisymm
        · simpa [vol_def] using hg_bp.1 {v}
        · have hcompl := hg_bp.1 ({v}ᶜ)
          have hall : g v + ∑ u ∈ ({v}ᶜ : Finset V), g u =
              G.mu v + G.vol ({v}ᶜ) := by
            have h1 : g v + ∑ u ∈ ({v}ᶜ : Finset V), g u = ∑ u : V, g u := by
              rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ v)]
              congr 2; ext u; simp [and_comm]
            have h2 : G.mu v + G.vol ({v}ᶜ) = G.vol Finset.univ := by
              have := G.vol_add_vol_compl {v}
              simpa [vol_def] using this
            rw [h1, hg_bp.2, h2]
          linarith
      rw [← sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff hg, lpMuNormPow_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hg_eq v, abs_of_nonneg (hy_nn v), Real.rpow_one, mul_comm]
    rw [← hlov_vol, lovaszExtension_eq_sum_chainPrefix G.vol_empty σ hσ, hlast0, zero_mul, add_zero]
  have hnorm_pos : 0 < G.lpMuNormPow 1 y := G.lpMuNormPow_pos_of_ne_zero zero_lt_one hy_ne
  obtain ⟨j₀, hj₀_diff, hj₀_ratio⟩ : ∃ j : Fin m, y (σ j.succ) < y (σ j.castSucc) ∧
      G.cutVol (chainPrefix σ j.castSucc.succ) ≤
        G.pRayleigh 1 y * G.vol (chainPrefix σ j.castSucc.succ) := by
    by_contra! hall
    have hex_j : ∃ j : Fin m, y (σ j.succ) < y (σ j.castSucc) := by
      by_contra! hconst
      have hpos_sum : ∑ j : Fin m, (y (σ j.castSucc) - y (σ j.succ)) *
          G.vol (chainPrefix σ j.castSucc.succ) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have heq := le_antisymm (hconst j) (hσ (Fin.castSucc_le_succ j))
          rw [heq, sub_self, zero_mul]
      linarith
    obtain ⟨j₁, hj₁⟩ := hex_j
    have hlt_sum := Finset.sum_lt_sum
      (f := fun j : Fin m ↦ (y (σ j.castSucc) - y (σ j.succ)) *
        (G.pRayleigh 1 y * G.vol (chainPrefix σ j.castSucc.succ)))
      (g := fun j : Fin m ↦ (y (σ j.castSucc) - y (σ j.succ)) *
        G.cutVol (chainPrefix σ j.castSucc.succ))
      (fun j _ ↦ by
        rcases eq_or_lt_of_le (hσ (Fin.castSucc_le_succ j)) with heq | hlt
        · have heq' : y (σ j.succ) = y (σ j.castSucc) := heq
          simp [heq']
        · exact mul_le_mul_of_nonneg_left (hall j hlt).le (sub_nonneg.mpr hlt.le))
      ⟨j₁, Finset.mem_univ j₁, mul_lt_mul_of_pos_left (hall j₁ hj₁) (sub_pos.mpr hj₁)⟩
    have hlhs_eq : (∑ j : Fin m, (y (σ j.castSucc) - y (σ j.succ)) *
        (G.pRayleigh 1 y * G.vol (chainPrefix σ j.castSucc.succ))) = G.pDirichlet 1 y := by
      trans G.pRayleigh 1 y * G.lpMuNormPow 1 y
      · rw [hvol_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [pRayleigh_def, div_mul_cancel₀ _ hnorm_pos.ne']
    linarith
  let θ := y (σ j₀.succ)
  have hS_eq : posSupport (fun v ↦ y v - θ) = chainPrefix σ j₀.castSucc.succ := by
    ext v
    rw [mem_posSupport_iff, sub_pos, mem_chainPrefix_iff, Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro hgt
      by_contra hge
      have hle : y (σ (σ.symm v)) ≤ y (σ j₀.succ) := hσ (Fin.le_def.mpr (by simp; omega))
      rw [σ.apply_symm_apply] at hle
      dsimp [θ] at hgt; linarith
    · intro hlt
      have hle : y (σ j₀.castSucc) ≤ y (σ (σ.symm v)) := hσ (Fin.le_def.mpr (by simp; omega))
      rw [σ.apply_symm_apply] at hle
      dsimp [θ]; exact lt_of_lt_of_le hj₀_diff hle
  have hS_ne : (chainPrefix σ j₀.castSucc.succ).Nonempty :=
    ⟨σ j₀.castSucc, by
      rw [mem_chainPrefix_iff, σ.symm_apply_apply, Fin.val_succ, Fin.val_castSucc]; omega⟩
  have hθ_nn : 0 ≤ θ := hy_nn _
  refine ⟨θ, hθ_nn, hS_eq ▸ hS_ne, ?_, ?_⟩
  · intro v hv
    rw [mem_posSupport_iff] at hv ⊢
    linarith
  · rw [hS_eq, expansion_def, div_le_iff₀ (G.vol_pos_of_nonempty hS_ne)]
    exact hj₀_ratio

/-- **Discrete Choquet expansion thresholding (`p ≥ 1`)**: for any nonnegative nonzero `x : V → ℝ`
with `posSupport x ≠ Finset.univ` and `1 ≤ p`, there exists `0 ≤ θ` such that
`S = posSupport (fun v ↦ x v - θ)` is nonempty, `S ⊆ posSupport x`, and
`G.expansion S ≤ p * G.maxDegRatio ^ (1 - 1 / p) * (G.pRayleigh p x) ^ (1 / p)`. -/
theorem exists_threshold_expansion_le {p : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) (hx_ne : x ≠ 0) (hsupp_ne : posSupport x ≠ Finset.univ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ (posSupport (fun v ↦ x v - θ)).Nonempty ∧
      posSupport (fun v ↦ x v - θ) ⊆ posSupport x ∧
      G.expansion (posSupport (fun v ↦ x v - θ)) ≤
        p * G.maxDegRatio ^ (1 - 1 / p) * (G.pRayleigh p x) ^ (1 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · obtain ⟨θ, hθ, hne, hsub, hexp⟩ := G.exists_threshold_expansion_one_le hx_nn hx_ne hsupp_ne
    refine ⟨θ, hθ, hne, hsub, ?_⟩
    simpa using hexp
  · have hp0 : 0 < p := zero_lt_one.trans hp_gt
    let y : V → ℝ := fun v ↦ (x v) ^ p
    have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ Real.rpow_nonneg (hx_nn v) p
    have hsupp_y : posSupport y = posSupport x := by
      ext v; simp only [mem_posSupport_iff, y]
      exact ⟨fun h ↦ by by_contra hle; simp [le_antisymm (not_lt.mp hle) (hx_nn v),
        Real.zero_rpow hp0.ne'] at h, fun h ↦ Real.rpow_pos_of_pos h p⟩
    have hy_ne : y ≠ 0 := by
      obtain ⟨u, hu⟩ : ∃ u, 0 < x u := by
        by_contra! hle; exact hx_ne (funext fun v ↦ le_antisymm (hle v) (hx_nn v))
      intro hy0
      have : y u = 0 := congrFun hy0 u
      linarith [Real.rpow_pos_of_pos hu p]
    obtain ⟨θ_y, hθ_y, hne_y, hsub_y, hexp_y⟩ :=
      G.exists_threshold_expansion_one_le hy_nn hy_ne (hsupp_y ▸ hsupp_ne)
    let θ := θ_y ^ (1 / p)
    have hθ_nn : 0 ≤ θ := Real.rpow_nonneg hθ_y _
    have hset_eq : posSupport (fun v ↦ x v - θ) = posSupport (fun v ↦ y v - θ_y) := by
      ext v
      simp only [mem_posSupport_iff, sub_pos, θ, y]
      rw [← Real.rpow_lt_rpow_iff hθ_nn (hx_nn v) hp0,
        ← Real.rpow_mul hθ_y, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hnorm_eq : G.lpMuNormPow 1 y = G.lpMuNormPow p x := by
      rw [lpMuNormPow_def, lpMuNormPow_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [y, abs_of_nonneg (hy_nn v), abs_of_nonneg (hx_nn v)]
    have hnorm_pos : 0 < G.lpMuNormPow p x := G.lpMuNormPow_pos_of_ne_zero hp0 hx_ne
    have hQ1_le := G.pDirichlet_one_rpow_le_of_edgeBound hp_gt hp0.le hx_nn
      (fun he ↦ G.edgeLovasz_rpow_vec_le hp_gt hx_nn he)
    refine ⟨θ, hθ_nn, hset_eq.symm ▸ hne_y, hset_eq.symm ▸ (hsupp_y ▸ hsub_y), ?_⟩
    rw [hset_eq]
    refine hexp_y.trans ?_
    rw [pRayleigh_def, hnorm_eq, div_le_iff₀ hnorm_pos]
    refine hQ1_le.trans_eq ?_
    rw [pRayleigh_def, Real.div_rpow (G.pDirichlet_nonneg p x) hnorm_pos.le]
    have hpow_comb : (G.lpMuNormPow p x) ^ (1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p) =
        G.lpMuNormPow p x := by
      rw [← Real.rpow_add hnorm_pos, add_sub_cancel, Real.rpow_one]
    calc
      p * G.maxDegRatio ^ (1 - 1 / p) *
          (G.pDirichlet p x) ^ (1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p)
        = p * G.maxDegRatio ^ (1 - 1 / p) *
            ((G.pDirichlet p x) ^ (1 / p) / (G.lpMuNormPow p x) ^ (1 / p)) *
            ((G.lpMuNormPow p x) ^ (1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p)) := by
          field_simp [(Real.rpow_pos_of_pos hnorm_pos (1 / p)).ne']
      _ = p * G.maxDegRatio ^ (1 - 1 / p) *
            ((G.pDirichlet p x) ^ (1 / p) / (G.lpMuNormPow p x) ^ (1 / p)) *
            G.lpMuNormPow p x := by rw [hpow_comb]

/-- Homogeneous discrete Choquet expansion thresholding (`p ≥ 1`): when `G.IsHomogeneous`, the
factor `p` improves to `p / 2 ^ (1 - 1 / p)`. -/
theorem exists_threshold_expansion_le_of_isHomogeneous (hhom : G.IsHomogeneous)
    {p : ℝ} (hp : 1 ≤ p) {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_ne : x ≠ 0)
    (hsupp_ne : posSupport x ≠ Finset.univ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ (posSupport (fun v ↦ x v - θ)).Nonempty ∧
      posSupport (fun v ↦ x v - θ) ⊆ posSupport x ∧
      G.expansion (posSupport (fun v ↦ x v - θ)) ≤
        (p / (2 : ℝ) ^ (1 - 1 / p)) * G.maxDegRatio ^ (1 - 1 / p) *
          (G.pRayleigh p x) ^ (1 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · obtain ⟨θ, hθ, hne, hsub, hexp⟩ := G.exists_threshold_expansion_one_le hx_nn hx_ne hsupp_ne
    refine ⟨θ, hθ, hne, hsub, ?_⟩
    simpa using hexp
  · have hp0 : 0 < p := zero_lt_one.trans hp_gt
    let y : V → ℝ := fun v ↦ (x v) ^ p
    have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ Real.rpow_nonneg (hx_nn v) p
    have hsupp_y : posSupport y = posSupport x := by
      ext v; simp only [mem_posSupport_iff, y]
      exact ⟨fun h ↦ by by_contra hle; simp [le_antisymm (not_lt.mp hle) (hx_nn v),
        Real.zero_rpow hp0.ne'] at h, fun h ↦ Real.rpow_pos_of_pos h p⟩
    have hy_ne : y ≠ 0 := by
      obtain ⟨u, hu⟩ : ∃ u, 0 < x u := by
        by_contra! hle; exact hx_ne (funext fun v ↦ le_antisymm (hle v) (hx_nn v))
      intro hy0
      have : y u = 0 := congrFun hy0 u
      linarith [Real.rpow_pos_of_pos hu p]
    obtain ⟨θ_y, hθ_y, hne_y, hsub_y, hexp_y⟩ :=
      G.exists_threshold_expansion_one_le hy_nn hy_ne (hsupp_y ▸ hsupp_ne)
    let θ := θ_y ^ (1 / p)
    have hθ_nn : 0 ≤ θ := Real.rpow_nonneg hθ_y _
    have hset_eq : posSupport (fun v ↦ x v - θ) = posSupport (fun v ↦ y v - θ_y) := by
      ext v
      simp only [mem_posSupport_iff, sub_pos, θ, y]
      rw [← Real.rpow_lt_rpow_iff hθ_nn (hx_nn v) hp0,
        ← Real.rpow_mul hθ_y, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hnorm_eq : G.lpMuNormPow 1 y = G.lpMuNormPow p x := by
      rw [lpMuNormPow_def, lpMuNormPow_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [y, abs_of_nonneg (hy_nn v), abs_of_nonneg (hx_nn v)]
    have hnorm_pos : 0 < G.lpMuNormPow p x := G.lpMuNormPow_pos_of_ne_zero hp0 hx_ne
    have hQ1_le := G.pDirichlet_one_rpow_le_of_edgeBound hp_gt (by positivity) hx_nn
      (fun he ↦ G.edgeLovasz_rpow_vec_le_of_isHomogeneous hhom hp_gt hx_nn he)
    refine ⟨θ, hθ_nn, hset_eq.symm ▸ hne_y, hset_eq.symm ▸ (hsupp_y ▸ hsub_y), ?_⟩
    rw [hset_eq]
    refine hexp_y.trans ?_
    rw [pRayleigh_def, hnorm_eq, div_le_iff₀ hnorm_pos]
    refine hQ1_le.trans_eq ?_
    rw [pRayleigh_def, Real.div_rpow (G.pDirichlet_nonneg p x) hnorm_pos.le]
    have hpow_comb : (G.lpMuNormPow p x) ^ (1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p) =
        G.lpMuNormPow p x := by
      rw [← Real.rpow_add hnorm_pos, add_sub_cancel, Real.rpow_one]
    calc
      p / (2 : ℝ) ^ (1 - 1 / p) * G.maxDegRatio ^ (1 - 1 / p) *
          (G.pDirichlet p x) ^ (1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p)
        = p / (2 : ℝ) ^ (1 - 1 / p) * G.maxDegRatio ^ (1 - 1 / p) *
            ((G.pDirichlet p x) ^ (1 / p) / (G.lpMuNormPow p x) ^ (1 / p)) *
            ((G.lpMuNormPow p x) ^ (1 / p) * (G.lpMuNormPow p x) ^ (1 - 1 / p)) := by
          field_simp [(Real.rpow_pos_of_pos hnorm_pos (1 / p)).ne']
      _ = p / (2 : ℝ) ^ (1 - 1 / p) * G.maxDegRatio ^ (1 - 1 / p) *
            ((G.pDirichlet p x) ^ (1 / p) / (G.lpMuNormPow p x) ^ (1 / p)) *
            G.lpMuNormPow p x := by rw [hpow_comb]

/-- **Conductance thresholding under half-volume support**
(`G.vol (posSupport x) ≤ G.vol Finset.univ / 2`):
for any nonnegative nonzero `x : V → ℝ` whose positive support has volume at most half of
`G.vol Finset.univ`, there exists `0 ≤ θ` such that `S = posSupport (fun v ↦ x v - θ)` is a
nonempty proper subset of `V`, `S ⊆ posSupport x`, and
`(1 / G.maxDegRatio) ^ (p - 1) * (G.conductance S / p) ^ p ≤ G.pRayleigh p x` (as well as
`G.conductance S ≤ p * G.maxDegRatio ^ (1 - 1 / p) * (G.pRayleigh p x) ^ (1 / p)`). -/
theorem exists_threshold_conductance_le_of_vol_support_le {p : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) (hx_ne : x ≠ 0)
    (hvol : G.vol (posSupport x) ≤ G.vol Finset.univ / 2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ (posSupport (fun v ↦ x v - θ)).Nonempty ∧
      posSupport (fun v ↦ x v - θ) ⊆ posSupport x ∧
      posSupport (fun v ↦ x v - θ) ≠ Finset.univ ∧
      G.conductance (posSupport (fun v ↦ x v - θ)) ≤
        p * G.maxDegRatio ^ (1 - 1 / p) * (G.pRayleigh p x) ^ (1 / p) ∧
      (1 / G.maxDegRatio) ^ (p - 1) *
        (G.conductance (posSupport (fun v ↦ x v - θ)) / p) ^ p ≤ G.pRayleigh p x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hex_pos : ∃ u : V, 0 < x u := by
    by_contra! hle; exact hx_ne (funext fun v ↦ le_antisymm (hle v) (hx_nn v))
  obtain ⟨u₀, _⟩ := hex_pos
  have huniv_pos : 0 < G.vol Finset.univ := G.vol_pos_of_nonempty ⟨u₀, Finset.mem_univ u₀⟩
  have hsupp_ne : posSupport x ≠ Finset.univ := fun heq ↦ by
    rw [heq] at hvol; linarith
  obtain ⟨θ, hθ, hne, hsub, hexp⟩ := G.exists_threshold_expansion_le hp hx_nn hx_ne hsupp_ne
  let S := posSupport (fun v ↦ x v - θ)
  have hS_ne_univ : S ≠ Finset.univ := fun heq ↦
    hsupp_ne (Finset.eq_univ_of_forall fun v ↦ by
      have hvS : v ∈ S := heq.symm ▸ Finset.mem_univ v
      exact hsub hvS)
  have hvolS : G.vol S ≤ G.vol Sᶜ := by
    have h1 : G.vol S ≤ G.vol Finset.univ / 2 := (G.vol_mono hsub).trans hvol
    linarith [G.vol_add_vol_compl S]
  have hcond_le : G.conductance S ≤
      p * G.maxDegRatio ^ (1 - 1 / p) * (G.pRayleigh p x) ^ (1 / p) := by
    rwa [G.conductance_eq_expansion_of_vol_le hvolS]
  refine ⟨θ, hθ, hne, hsub, hS_ne_univ, hcond_le, ?_⟩
  rcases eq_or_lt_of_le G.maxDegRatio_nonneg with htau0 | htau_pos
  · have hcond0 : G.conductance S = 0 :=
      le_antisymm ((G.conductance_le_maxDegRatio S).trans htau0.symm.le) (G.conductance_nonneg S)
    rw [hcond0, zero_div, Real.zero_rpow hp0.ne', mul_zero]
    exact G.pRayleigh_nonneg p x
  · have hdiv_le : G.conductance S / p ≤
        G.maxDegRatio ^ (1 - 1 / p) * (G.pRayleigh p x) ^ (1 / p) := by
      rw [div_le_iff₀ hp0]; linarith
    have hrpow := Real.rpow_le_rpow (div_nonneg (G.conductance_nonneg S) hp0.le) hdiv_le hp0.le
    rw [Real.mul_rpow (Real.rpow_nonneg htau_pos.le _)
      (Real.rpow_nonneg (G.pRayleigh_nonneg p x) _),
      ← Real.rpow_mul htau_pos.le, ← Real.rpow_mul (G.pRayleigh_nonneg p x),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow
    have hexp_tau : (1 - 1 / p) * p = p - 1 := by field_simp
    rw [hexp_tau] at hrpow
    have htau_p_pos : 0 < G.maxDegRatio ^ (p - 1) := Real.rpow_pos_of_pos htau_pos _
    rw [one_div, Real.inv_rpow htau_pos.le]
    rwa [inv_mul_le_iff₀ htau_p_pos]

end ChoquetThresholding

end SubmodularHypergraph
