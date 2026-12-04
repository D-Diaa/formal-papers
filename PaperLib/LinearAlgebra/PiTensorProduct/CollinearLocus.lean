module

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalUniqueness
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.LinearAlgebra.PiTensorProduct.SegreSubmanifold
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Hausdorff Dimension Bounds for Two-Slot Collinear Rank-Two Tensor Loci

This module establishes the Hausdorff dimension upper bounds for two-slot collinear rank-at-most-two
coordinate tensor loci and for the full collinear decomposition locus $\Sigma_2^{\le 2}(\kappa)$ in
tensor order $|\iota| > 2$:
1. For any distinct slots $i_0 \neq i_1$ in a finite index set $\iota$ and nonempty finite factor
   index sets $(\kappa_i)_{i \in \iota}$, normalizing nondegenerate two-slot collinear sums at an
   anchor tuple $c \in \prod_{i \notin \{i_0, i_1\}} \kappa_i$ and a pivot pair $(w_0, z_0)$ in
   $\kappa_{i_0}$ covers `{T | IsTwoSlotCollinearRankTwo ℝ κ i₀ i₁ T}` by `coordSegreCone ℝ κ` and
   finitely many smooth polynomial images of real parameter spaces of dimension at most
   $\sum_{i \in \iota} (|\kappa_i| - 1) + |\kappa_{i_0}| + |\kappa_{i_1}| - 1$, yielding the
   Hausdorff dimension bound `PiTensorProduct.dimH_isTwoSlotCollinearRankTwo_le`.
2. When $|\iota| > 2$ and $|\kappa_i| \ge 2$ for every $i \in \iota$, a third slot
   $i_2 \notin \{i_0, i_1\}$ contributes $|\kappa_{i_2}| - 1 \ge 1$, so the collinear decomposition
   locus `PiTensorProduct.coordCollinearDecompLocus ℝ κ` and its Euclidean counterpart have
   Hausdorff dimension strictly smaller than `PiTensorProduct.rankTwoDim κ`
   (`PiTensorProduct.dimH_coordCollinearDecompLocus_lt_rankTwoDim`,
   `PiTensorProduct.dimH_euclideanCollinearDecompLocus_lt_rankTwoDim`).

## Main declarations

* `PiTensorProduct.dimH_isTwoSlotCollinearRankTwo_le`: Hausdorff dimension bound
  $\dim_{\mathrm{H}} \{T \mid \mathrm{IsTwoSlotCollinearRankTwo}\ \mathbb{R}\ \kappa\ i_0\ i_1\ T\}
  \le \sum_{i \in \iota} (|\kappa_i| - 1) + |\kappa_{i_0}| + |\kappa_{i_1}| - 1$ for $i_0 \neq i_1$.
* `PiTensorProduct.dimH_coordCollinearDecompLocus_lt_rankTwoDim`,
  `PiTensorProduct.dimH_euclideanCollinearDecompLocus_lt_rankTwoDim`: strict Hausdorff dimension
  inequality $\dim_{\mathrm{H}} \Sigma_2^{\le 2}(\kappa) < d_2(\kappa)$ when $|\iota| > 2$ and
  $|\kappa_i| \ge 2$.
-/

@[expose] public section

open Set
open scoped ContDiff ENNReal Topology

namespace PiTensorProduct

section TwoSlotCollinearParametrization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev CollinearParamDom {κ : ι → Type*} {i₀ i₁ : ι}
    (c : ∀ i : ((Finset.univ.erase i₀).erase i₁), κ i.1)
    (wz : {p : κ i₀ × κ i₀ // p.2 ≠ p.1}) : Type _ :=
  ((Σ i : ((Finset.univ.erase i₀).erase i₁), {z : κ i.1 // z ≠ c i}) → ℝ) ×
    ({z : κ i₀ // z ≠ wz.1.1} → ℝ) × (κ i₁ → ℝ) ×
    ({z : κ i₀ // z ≠ wz.1.1 ∧ z ≠ wz.1.2} → ℝ) × (κ i₁ → ℝ)

private def collinearMkFx {κ : ι → Type*} [∀ i, DecidableEq (κ i)] {i₀ i₁ : ι}
    (c : ∀ i : ((Finset.univ.erase i₀).erase i₁), κ i.1)
    (wz : {p : κ i₀ × κ i₀ // p.2 ≠ p.1})
    (q : CollinearParamDom c wz) (i : ι) (z : κ i) : ℝ :=
  if h_0 : i = i₀ then
    if hz : (h_0 ▸ z) = wz.1.1 then 1 else q.2.1 ⟨h_0 ▸ z, hz⟩
  else if h_1 : i = i₁ then q.2.2.1 (h_1 ▸ z)
  else
    let iR : ((Finset.univ.erase i₀).erase i₁) :=
      ⟨i, Finset.mem_erase.mpr ⟨h_1, Finset.mem_erase.mpr ⟨h_0, Finset.mem_univ i⟩⟩⟩
    if hz : z = c iR then 1 else q.1 ⟨iR, ⟨z, hz⟩⟩

private def collinearMkFy {κ : ι → Type*} [∀ i, DecidableEq (κ i)] {i₀ i₁ : ι}
    (c : ∀ i : ((Finset.univ.erase i₀).erase i₁), κ i.1)
    (wz : {p : κ i₀ × κ i₀ // p.2 ≠ p.1})
    (q : CollinearParamDom c wz) (i : ι) (z : κ i) : ℝ :=
  if h_0 : i = i₀ then
    if hzw : (h_0 ▸ z) = wz.1.1 then 0
    else if hzz : (h_0 ▸ z) = wz.1.2 then 1
    else q.2.2.2.1 ⟨h_0 ▸ z, ⟨hzw, hzz⟩⟩
  else if h_1 : i = i₁ then q.2.2.2.2 (h_1 ▸ z)
  else
    let iR : ((Finset.univ.erase i₀).erase i₁) :=
      ⟨i, Finset.mem_erase.mpr ⟨h_1, Finset.mem_erase.mpr ⟨h_0, Finset.mem_univ i⟩⟩⟩
    if hz : z = c iR then 1 else q.1 ⟨iR, ⟨z, hz⟩⟩

private def collinearParam {κ : ι → Type*} [∀ i, DecidableEq (κ i)] {i₀ i₁ : ι}
    (c : ∀ i : ((Finset.univ.erase i₀).erase i₁), κ i.1)
    (wz : {p : κ i₀ × κ i₀ // p.2 ≠ p.1})
    (q : CollinearParamDom c wz) : (∀ i, κ i) → ℝ :=
  coordSegreMap ℝ κ (collinearMkFx c wz q) + coordSegreMap ℝ κ (collinearMkFy c wz q)

private lemma contDiff_collinearParam {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {i₀ i₁ : ι} (c : ∀ i : ((Finset.univ.erase i₀).erase i₁), κ i.1)
    (wz : {p : κ i₀ × κ i₀ // p.2 ≠ p.1}) :
    ContDiff ℝ ∞ (collinearParam c wz) := by
  let Rset : Finset ι := (Finset.univ.erase i₀).erase i₁
  have hfx_s : ∀ i z, ContDiff ℝ ∞ (fun q : CollinearParamDom c wz ↦ collinearMkFx c wz q i z) :=
    fun i z ↦ by
      dsimp only [collinearMkFx]
      split_ifs with h_0 hzw h_1 hz
      · exact contDiff_const
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {w : κ i₀ // w ≠ wz.1.1} ↦ ℝ)
          ⟨h_0 ▸ z, hzw⟩).contDiff.comp (contDiff_fst.comp contDiff_snd)
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ i₁ ↦ ℝ)
          (h_1 ▸ z)).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
      · exact contDiff_const
      · exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Σ j : Rset, {w : κ j.1 // w ≠ c j} ↦ ℝ) _).contDiff.comp contDiff_fst
  have hfy_s : ∀ i z, ContDiff ℝ ∞ (fun q : CollinearParamDom c wz ↦ collinearMkFy c wz q i z) :=
    fun i z ↦ by
      dsimp only [collinearMkFy]
      split_ifs with h_0 hzw hzz h_1 hz2
      · exact contDiff_const
      · exact contDiff_const
      · exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : {w : κ i₀ // w ≠ wz.1.1 ∧ w ≠ wz.1.2} ↦ ℝ)
          ⟨h_0 ▸ z, ⟨hzw, hzz⟩⟩).contDiff.comp
          (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ i₁ ↦ ℝ)
          (h_1 ▸ z)).contDiff.comp
          (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
      · exact contDiff_const
      · exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Σ j : Rset, {w : κ j.1 // w ≠ c j} ↦ ℝ) _).contDiff.comp contDiff_fst
  refine contDiff_pi.mpr fun p ↦ ?_
  simp_rw [collinearParam, Pi.add_apply, coordSegreMap_apply]
  exact (contDiff_prod fun i _ ↦ hfx_s i (p i)).add
    (contDiff_prod fun i _ ↦ hfy_s i (p i))

private lemma finrank_collinearParamDom_le {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, Nonempty (κ i)] {i₀ i₁ : ι} (h01 : i₀ ≠ i₁)
    (c : ∀ i : ((Finset.univ.erase i₀).erase i₁), κ i.1)
    (wz : {p : κ i₀ × κ i₀ // p.2 ≠ p.1}) :
    Module.finrank ℝ (CollinearParamDom c wz) ≤
      (∑ i : ι, (Fintype.card (κ i) - 1)) + Fintype.card (κ i₀) + Fintype.card (κ i₁) - 1 := by
  classical
  let Rset : Finset ι := (Finset.univ.erase i₀).erase i₁
  have hc_sub : ∀ i : Rset, Fintype.card {z : κ i.1 // z ≠ c i} = Fintype.card (κ i.1) - 1 :=
    fun i ↦ by
      have h1 := Fintype.card_subtype_compl (fun z : κ i.1 ↦ z = c i)
      have h2 : Fintype.card {z : κ i.1 // z = c i} = 1 := Fintype.card_unique
      rw [h2] at h1
      exact h1
  have hw_sub : Fintype.card {z : κ i₀ // z ≠ wz.1.1} = Fintype.card (κ i₀) - 1 := by
    have h1 := Fintype.card_subtype_compl (fun z : κ i₀ ↦ z = wz.1.1)
    have h2 : Fintype.card {z : κ i₀ // z = wz.1.1} = 1 := Fintype.card_unique
    rw [h2] at h1
    exact h1
  have hwz_sub :
      Fintype.card {z : κ i₀ // z ≠ wz.1.1 ∧ z ≠ wz.1.2} = Fintype.card (κ i₀) - 2 := by
    let S2 : Finset (κ i₀) := (Finset.univ.erase wz.1.1).erase wz.1.2
    have hcard_f : Fintype.card {z : κ i₀ // z ≠ wz.1.1 ∧ z ≠ wz.1.2} = S2.card := by
      rw [← Fintype.card_coe S2]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp [S2, and_comm])
    rw [hcard_f, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨wz.2, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hc0_ge2 : 2 ≤ Fintype.card (κ i₀) :=
    Finset.one_lt_card.mpr ⟨wz.1.2, Finset.mem_univ _, wz.1.1, Finset.mem_univ _, wz.2⟩
  have hc1_pos : 1 ≤ Fintype.card (κ i₁) := Fintype.card_pos
  have hsum_R : (∑ i : Rset, Fintype.card {z : κ i.1 // z ≠ c i}) =
      ∑ i ∈ Rset, (Fintype.card (κ i) - 1) := by
    rw [← Finset.sum_attach (s := Rset) (f := fun i ↦ Fintype.card (κ i) - 1)]
    exact Finset.sum_congr rfl fun i _ ↦ hc_sub i
  have hsplit_sum : (∑ i : ι, (Fintype.card (κ i) - 1)) =
      (Fintype.card (κ i₀) - 1) + ((Fintype.card (κ i₁) - 1) +
        ∑ i ∈ Rset, (Fintype.card (κ i) - 1)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hdom_eq : Module.finrank ℝ (CollinearParamDom c wz) =
      (∑ i ∈ Rset, (Fintype.card (κ i) - 1)) +
        ((Fintype.card (κ i₀) - 1) + (Fintype.card (κ i₁) +
          ((Fintype.card (κ i₀) - 2) + Fintype.card (κ i₁)))) := by
    dsimp only [CollinearParamDom]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
    simp only [Module.finrank_pi, Fintype.card_sigma]
    rw [hw_sub, hwz_sub, ← hsum_R]
  rw [hdom_eq, hsplit_sum]
  omega

private lemma isTwoSlotCollinearRankTwo_subset_union_range {κ : ι → Type*}
    [∀ i, DecidableEq (κ i)] {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) :
    {T : (∀ i, κ i) → ℝ | IsTwoSlotCollinearRankTwo ℝ κ i₀ i₁ T} ⊆
      coordSegreCone ℝ κ ∪
        ⋃ (c : ∀ i : ((Finset.univ.erase i₀).erase i₁), κ i.1)
          (wz : {p : κ i₀ × κ i₀ // p.2 ≠ p.1}), Set.range (collinearParam c wz) := by
  let Rset : Finset ι := (Finset.univ.erase i₀).erase i₁
  have hsplit : ∀ f : ι → ℝ, (∏ i : ι, f i) = f i₀ * (f i₁ * ∏ i ∈ Rset, f i) := fun f ↦ by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) f
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  intro T hT
  rcases isTwoSlotCollinearRankTwo_iff.mp hT with ⟨v, x₀, y₀, x₁, y₁, rfl⟩
  let gx : ∀ i, κ i → ℝ :=
    fun i ↦ if h0 : i = i₀ then h0 ▸ x₀ else if h1 : i = i₁ then h1 ▸ x₁ else v i
  let gy : ∀ i, κ i → ℝ :=
    fun i ↦ if h0 : i = i₀ then h0 ▸ y₀ else if h1 : i = i₁ then h1 ▸ y₁ else v i
  have hR_gx : ∀ p : ∀ i, κ i, (∏ i ∈ Rset, gx i (p i)) = ∏ i ∈ Rset, v i (p i) := fun p ↦
    Finset.prod_congr rfl fun i hi ↦ by
      simp [gx, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
  have hR_gy : ∀ p : ∀ i, κ i, (∏ i ∈ Rset, gy i (p i)) = ∏ i ∈ Rset, v i (p i) := fun p ↦
    Finset.prod_congr rfl fun i hi ↦ by
      simp [gy, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
  by_cases hR0 : ∃ i ∈ Rset, v i = 0
  · rcases hR0 with ⟨j, hj, hvj⟩
    have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have h0x : coordSegreMap ℝ κ gx = 0 := funext fun p ↦ by
      rw [coordSegreMap_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [gx, hj0, hj1, hvj])
    have h0y : coordSegreMap ℝ κ gy = 0 := funext fun p ↦ by
      rw [coordSegreMap_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [gy, hj0, hj1, hvj])
    left
    have : Nonempty ι := ⟨i₀⟩
    change coordSegreMap ℝ κ gx + coordSegreMap ℝ κ gy ∈ coordSegreCone ℝ κ
    rw [h0x, h0y, add_zero]
    exact zero_mem_coordSegreCone
  · push Not at hR0
    by_cases hx₀ : x₀ = 0
    · left
      rw [mem_coordSegreCone_iff]
      have h0x : coordSegreMap ℝ κ gx = 0 := funext fun p ↦ by
        rw [coordSegreMap_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [gx, hx₀])
      refine ⟨gy, ?_⟩
      change coordSegreMap ℝ κ gy = coordSegreMap ℝ κ gx + coordSegreMap ℝ κ gy
      rw [h0x, zero_add]
    · obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hx₀
      let lam : ℝ := y₀ w₀ / x₀ w₀
      let y₀' : κ i₀ → ℝ := fun z ↦ y₀ z - lam * x₀ z
      let x₁' : κ i₁ → ℝ := fun z ↦ x₁ z + lam * y₁ z
      have hy₀'_w₀ : y₀' w₀ = 0 := by simp [y₀', lam, div_mul_cancel₀ _ hw₀]
      have hcomb : ∀ (r : κ i₀) (s : κ i₁),
          x₀ r * x₁' s + y₀' r * y₁ s = x₀ r * x₁ s + y₀ r * y₁ s := fun _ _ ↦ by
        dsimp only [y₀', x₁']
        ring
      by_cases hy₀' : y₀' = 0
      · left
        rw [mem_coordSegreCone_iff]
        let g1 : ∀ i, κ i → ℝ :=
          fun i ↦ if h0 : i = i₀ then h0 ▸ x₀ else if h1 : i = i₁ then h1 ▸ x₁' else v i
        refine ⟨g1, funext fun p ↦ ?_⟩
        simp only [Pi.add_apply, coordSegreMap_apply]
        change (∏ i, g1 i (p i)) = (∏ i, gx i (p i)) + ∏ i, gy i (p i)
        rw [hsplit (fun i ↦ g1 i (p i)), hsplit (fun i ↦ gx i (p i)), hsplit (fun i ↦ gy i (p i)),
          hR_gx p, hR_gy p]
        have hR_g1 : (∏ i ∈ Rset, g1 i (p i)) = ∏ i ∈ Rset, v i (p i) :=
          Finset.prod_congr rfl fun i hi ↦ by
            simp [g1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
              (Finset.mem_erase.mp hi).1]
        have hg1_0 : g1 i₀ (p i₀) = x₀ (p i₀) := by simp [g1]
        have hg1_1 : g1 i₁ (p i₁) = x₁' (p i₁) := by simp [g1, h01.symm]
        have hgx0 : gx i₀ (p i₀) = x₀ (p i₀) := by simp [gx]
        have hgx1 : gx i₁ (p i₁) = x₁ (p i₁) := by simp [gx, h01.symm]
        have hgy0 : gy i₀ (p i₀) = y₀ (p i₀) := by simp [gy]
        have hgy1 : gy i₁ (p i₁) = y₁ (p i₁) := by simp [gy, h01.symm]
        have hy0_zero : y₀' (p i₀) = 0 := congrFun hy₀' (p i₀)
        rw [hR_g1, hg1_0, hg1_1, hgx0, hgx1, hgy0, hgy1]
        linear_combination (∏ i ∈ Rset, v i (p i)) * hcomb (p i₀) (p i₁) -
          y₁ (p i₁) * (∏ i ∈ Rset, v i (p i)) * hy0_zero
      · right
        choose c hc using fun i : Rset ↦ Function.ne_iff.mp (hR0 i.1 i.2)
        obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hy₀'
        have hwz_ne : z₀ ≠ w₀ := fun h ↦ hz₀ (h ▸ hy₀'_w₀)
        let wz : {p : κ i₀ × κ i₀ // p.2 ≠ p.1} := ⟨(w₀, z₀), hwz_ne⟩
        rw [mem_iUnion]
        refine ⟨c, ?_⟩
        rw [mem_iUnion]
        refine ⟨wz, ?_⟩
        let PR : ℝ := ∏ i : Rset, v i.1 (c i)
        let q : CollinearParamDom c wz :=
          ⟨fun ⟨i, z⟩ ↦ v i.1 z.1 / v i.1 (c i),
           fun z ↦ x₀ z.1 / x₀ w₀,
           (PR * x₀ w₀) • x₁',
           fun z ↦ y₀' z.1 / y₀' z₀,
           (PR * y₀' z₀) • y₁⟩
        refine ⟨q, funext fun p ↦ ?_⟩
        simp only [collinearParam, Pi.add_apply, coordSegreMap_apply]
        change (∏ i, collinearMkFx c wz q i (p i)) + (∏ i, collinearMkFy c wz q i (p i)) =
          (∏ i, gx i (p i)) + ∏ i, gy i (p i)
        rw [hsplit (fun i ↦ collinearMkFx c wz q i (p i)),
          hsplit (fun i ↦ collinearMkFy c wz q i (p i)),
          hsplit (fun i ↦ gx i (p i)), hsplit (fun i ↦ gy i (p i)), hR_gx p, hR_gy p]
        have hPR_eq : PR = ∏ i ∈ Rset.attach, v i.1 (c i) := rfl
        have hR_fx : (∏ i ∈ Rset, collinearMkFx c wz q i (p i)) * PR = ∏ i ∈ Rset, v i (p i) := by
          rw [hPR_eq, ← Finset.prod_attach (s := Rset) (f := fun i ↦ v i (p i)),
            ← Finset.prod_attach (s := Rset) (f := fun i ↦ collinearMkFx c wz q i (p i)),
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi1 : i.1 ≠ i₁ := (Finset.mem_erase.mp i.2).1
          have hi0 : i.1 ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
          dsimp only [collinearMkFx]
          simp only [hi0, hi1, ↓reduceDIte]
          split_ifs with hz
          · rw [hz, one_mul]
          · dsimp only [q]
            exact div_mul_cancel₀ _ (hc i)
        have hR_fy : (∏ i ∈ Rset, collinearMkFy c wz q i (p i)) * PR = ∏ i ∈ Rset, v i (p i) := by
          rw [hPR_eq, ← Finset.prod_attach (s := Rset) (f := fun i ↦ v i (p i)),
            ← Finset.prod_attach (s := Rset) (f := fun i ↦ collinearMkFy c wz q i (p i)),
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi1 : i.1 ≠ i₁ := (Finset.mem_erase.mp i.2).1
          have hi0 : i.1 ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
          dsimp only [collinearMkFy]
          simp only [hi0, hi1, ↓reduceDIte]
          split_ifs with hz
          · rw [hz, one_mul]
          · dsimp only [q]
            exact div_mul_cancel₀ _ (hc i)
        have hfx0 : collinearMkFx c wz q i₀ (p i₀) * x₀ w₀ = x₀ (p i₀) := by
          dsimp only [collinearMkFx]
          simp only [↓reduceDIte]
          split_ifs with hz
          · rw [hz, one_mul]
          · dsimp only [q]
            exact div_mul_cancel₀ _ hw₀
        have hfx1 : collinearMkFx c wz q i₁ (p i₁) = PR * x₀ w₀ * x₁' (p i₁) := by
          simp [collinearMkFx, h01.symm, q]
        have hfy0 : collinearMkFy c wz q i₀ (p i₀) * y₀' z₀ = y₀' (p i₀) := by
          dsimp only [collinearMkFy]
          simp only [↓reduceDIte]
          split_ifs with hzw hzz
          · rw [hzw, zero_mul, hy₀'_w₀]
          · rw [hzz, one_mul]
          · dsimp only [q]
            exact div_mul_cancel₀ _ hz₀
        have hfy1 : collinearMkFy c wz q i₁ (p i₁) = PR * y₀' z₀ * y₁ (p i₁) := by
          simp [collinearMkFy, h01.symm, q]
        have hgx0 : gx i₀ (p i₀) = x₀ (p i₀) := by simp [gx]
        have hgx1 : gx i₁ (p i₁) = x₁ (p i₁) := by simp [gx, h01.symm]
        have hgy0 : gy i₀ (p i₀) = y₀ (p i₀) := by simp [gy]
        have hgy1 : gy i₁ (p i₁) = y₁ (p i₁) := by simp [gy, h01.symm]
        rw [hfx1, hfy1, hgx0, hgx1, hgy0, hgy1]
        have ht1 : collinearMkFx c wz q i₀ (p i₀) *
              (PR * x₀ w₀ * x₁' (p i₁) * ∏ i ∈ Rset, collinearMkFx c wz q i (p i)) =
            (collinearMkFx c wz q i₀ (p i₀) * x₀ w₀) *
              (x₁' (p i₁) * ((∏ i ∈ Rset, collinearMkFx c wz q i (p i)) * PR)) := by ring
        have ht2 : collinearMkFy c wz q i₀ (p i₀) *
              (PR * y₀' z₀ * y₁ (p i₁) * ∏ i ∈ Rset, collinearMkFy c wz q i (p i)) =
            (collinearMkFy c wz q i₀ (p i₀) * y₀' z₀) *
              (y₁ (p i₁) * ((∏ i ∈ Rset, collinearMkFy c wz q i (p i)) * PR)) := by ring
        rw [ht1, ht2, hR_fx, hR_fy, hfx0, hfy0]
        linear_combination (∏ i ∈ Rset, v i (p i)) * hcomb (p i₀) (p i₁)

end TwoSlotCollinearParametrization

section CollinearHausdorffDimensionBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hausdorff dimension bound for the two-slot collinear locus
`{T | IsTwoSlotCollinearRankTwo ℝ κ i₀ i₁ T}` when $i_0 \neq i_1$ and each factor index set is
nonempty: its Hausdorff dimension is at most
$(\sum_{i \in \iota} (|\kappa_i| - 1)) + |\kappa_{i_0}| + |\kappa_{i_1}| - 1$. -/
theorem dimH_isTwoSlotCollinearRankTwo_le
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) :
    dimH {T : (∀ i, κ i) → ℝ | IsTwoSlotCollinearRankTwo ℝ κ i₀ i₁ T} ≤
      ((∑ i : ι, (Fintype.card (κ i) - 1)) +
        Fintype.card (κ i₀) + Fintype.card (κ i₁) - 1 : ℕ) := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  let bound : ℕ :=
    (∑ i : ι, (Fintype.card (κ i) - 1)) + Fintype.card (κ i₀) + Fintype.card (κ i₁) - 1
  have hseg_le : segreDim κ ≤ bound := by
    dsimp only [bound]
    rw [segreDim_def]
    have hc0_pos : 1 ≤ Fintype.card (κ i₀) := Fintype.card_pos
    have hc1_pos : 1 ≤ Fintype.card (κ i₁) := Fintype.card_pos
    omega
  refine (dimH_mono (isTwoSlotCollinearRankTwo_subset_union_range h01)).trans ?_
  rw [dimH_union, dimH_coordSegreCone_eq κ, max_le_iff]
  refine ⟨by exact_mod_cast hseg_le, ?_⟩
  rw [dimH_iUnion]
  refine iSup_le fun c ↦ ?_
  rw [dimH_iUnion]
  refine iSup_le fun wz ↦ ?_
  exact ((contDiff_collinearParam c wz).differentiable (by simp)).dimH_range_le.trans
    (by exact_mod_cast finrank_collinearParamDom_le h01 c wz)

/-- For $|\iota| > 2$ and $|\kappa_i| \ge 2$ for every $i \in \iota$, the Hausdorff dimension of
`PiTensorProduct.coordCollinearDecompLocus ℝ κ` is strictly less than `rankTwoDim κ`. -/
theorem dimH_coordCollinearDecompLocus_lt_rankTwoDim
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 < Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (coordCollinearDecompLocus ℝ κ) < rankTwoDim κ := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : ∀ i, Nonempty (κ i) := fun i ↦ Fintype.card_pos_iff.mp (by have := hκ i; omega)
  let PairIdx := {p : ι × ι // p.1 ≠ p.2}
  have heq : coordCollinearDecompLocus ℝ κ =
      coordSegreCone ℝ κ ∪
        ⋃ p : PairIdx, {T | IsTwoSlotCollinearRankTwo ℝ κ p.1.1 p.1.2 T} := by
    ext T
    simp only [mem_coordCollinearDecompLocus_iff, mem_union, mem_iUnion, mem_ofPred_eq, PairIdx]
    exact or_congr_right ⟨fun ⟨i₀, i₁, h01, hT⟩ ↦ ⟨⟨(i₀, i₁), h01⟩, hT⟩,
      fun ⟨⟨⟨i₀, i₁⟩, h01⟩, hT⟩ ↦ ⟨i₀, i₁, h01, hT⟩⟩
  have hd_eq : rankTwoDim κ = 2 * (∑ i : ι, (Fintype.card (κ i) - 1)) + 2 := by
    rw [rankTwoDim_of_card_ne_two (Nat.ne_of_gt hι), segreDim_def]
    ring
  have hseg_lt : segreDim κ < rankTwoDim κ := by
    rw [hd_eq, segreDim_def]
    omega
  have hpair_le : ∀ p : PairIdx,
      (∑ i : ι, (Fintype.card (κ i) - 1)) + Fintype.card (κ p.1.1) + Fintype.card (κ p.1.2) - 1 ≤
        rankTwoDim κ - 1 := fun ⟨⟨i₀, i₁⟩, h01⟩ ↦ by
    obtain ⟨i₂, hi₂⟩ : ∃ i₂ : ι, i₂ ≠ i₀ ∧ i₂ ≠ i₁ := by
      have hcard_er : 1 ≤ ((Finset.univ.erase i₀).erase i₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp hcard_er
      exact ⟨i₂, (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1,
        (Finset.mem_erase.mp hi₂).1⟩
    let Rset : Finset ι := (Finset.univ.erase i₀).erase i₁
    have hi₂_mem : i₂ ∈ Rset :=
      Finset.mem_erase.mpr ⟨hi₂.2, Finset.mem_erase.mpr ⟨hi₂.1, Finset.mem_univ _⟩⟩
    have hR_pos : 1 ≤ ∑ i ∈ Rset, (Fintype.card (κ i) - 1) := by
      have h2_pos : 1 ≤ Fintype.card (κ i₂) - 1 := by have := hκ i₂; omega
      exact h2_pos.trans (Finset.single_le_sum (f := fun i ↦ Fintype.card (κ i) - 1)
        (fun _ _ ↦ Nat.zero_le _) hi₂_mem)
    have hsplit_sum : (∑ i : ι, (Fintype.card (κ i) - 1)) =
        (Fintype.card (κ i₀) - 1) + ((Fintype.card (κ i₁) - 1) +
          ∑ i ∈ Rset, (Fintype.card (κ i) - 1)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
    have hc0 : 2 ≤ Fintype.card (κ i₀) := hκ i₀
    have hc1 : 2 ≤ Fintype.card (κ i₁) := hκ i₁
    dsimp only
    rw [hd_eq, hsplit_sum]
    omega
  have hr2_pos : 1 ≤ rankTwoDim κ := by rw [hd_eq]; omega
  rw [heq, dimH_union, dimH_coordSegreCone_eq κ, max_lt_iff]
  refine ⟨by exact_mod_cast hseg_lt, ?_⟩
  have hiU_le : dimH (⋃ p : PairIdx, {T | IsTwoSlotCollinearRankTwo ℝ κ p.1.1 p.1.2 T}) ≤
      ((rankTwoDim κ - 1 : ℕ) : ℝ≥0∞) := by
    rw [dimH_iUnion]
    exact iSup_le fun p ↦
      (dimH_isTwoSlotCollinearRankTwo_le p.2).trans (by exact_mod_cast hpair_le p)
  exact hiU_le.trans_lt (by exact_mod_cast Nat.sub_lt hr2_pos Nat.one_pos)

/-- For $|\iota| > 2$ and $|\kappa_i| \ge 2$ for every $i \in \iota$, the Euclidean image
`euclideanCoordEquiv κ '' coordCollinearDecompLocus ℝ κ` of the collinear decomposition locus has
Hausdorff dimension strictly less than `rankTwoDim κ`. -/
theorem dimH_euclideanCollinearDecompLocus_lt_rankTwoDim
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 < Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (euclideanCoordEquiv κ '' coordCollinearDecompLocus ℝ κ) < rankTwoDim κ := by
  rw [(euclideanCoordEquiv κ).dimH_image]
  exact dimH_coordCollinearDecompLocus_lt_rankTwoDim hι hκ

end CollinearHausdorffDimensionBounds

end PiTensorProduct
