module

public import PaperLib.Combinatorics.Discrepancy.PolarVolume
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convex-Body Fractional Partial Coloring (Gluskin--Giannopoulos--Rothvoss)

This module proves the Gluskin--Giannopoulos--Rothvoss convex-body fractional partial coloring
theorem under standard Lean axioms, using the coordinate-section volume lower bound and the
Ball--Pajor symmetric polar volume-product upper bound from
`PaperLib.Combinatorics.Discrepancy.PolarVolume`, together with a Hahn--Banach normal-cone
decomposition of metric projections onto dilated symmetric convex bodies intersected with
$[-1, 1]^m$.

## Main declarations

* `Discrepancy.exists_fractional_coloring_pi_fintype`, `Discrepancy.exists_fractional_coloring_pi`,
  `Discrepancy.exists_fractional_coloring_fintype`, `Discrepancy.exists_fractional_coloring`:
  Gluskin--Giannopoulos--Rothvoss convex-body fractional partial coloring theorem on $\iota \to
  \mathbb{R}$ and `EuclideanSpace ℝ ι`.
* `Discrepancy.exists_fractional_coloring_neg_one_pi_fintype`,
  `Discrepancy.exists_fractional_coloring_neg_one_fintype`,
  `Discrepancy.exists_fractional_coloring_base_cube`,
  `Discrepancy.not_exists_fractional_coloring_without_volume_bound`: sign-flipped $-1$ corollaries,
  base-case witness at $c = 2$, and sharpness counterexample.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped Pointwise ENNReal

namespace Discrepancy

section FractionalColoring

private lemma zero_mem_of_convex_isZeroSymmetric {ι : Type*}
    {K : Set (ι → ℝ)} (hK_conv : Convex ℝ K) (hK_symm : IsZeroSymmetric K)
    (hK_ne : K.Nonempty) : (0 : ι → ℝ) ∈ K := by
  obtain ⟨z, hz⟩ := hK_ne
  simpa using hK_conv hz (hK_symm z hz) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private lemma normal_cone_decomposition {m : ℕ} {s : ℝ}
    {K : Set (Fin m → ℝ)} (hK_conv : Convex ℝ K) (hK_symm : IsZeroSymmetric K)
    (hK_ne : K.Nonempty) (y x : Fin m → ℝ) (hxK : x ∈ s • K)
    (hxQ : x ∈ Set.Icc (-1 : Fin m → ℝ) 1)
    (hproj : ∀ w ∈ s • K ∩ Set.Icc (-1 : Fin m → ℝ) 1, ∑ i, (y i - x i) * (w i - x i) ≤ 0) :
    ∃ u v : Fin m → ℝ,
      (∀ i, y i - x i = v i + u i) ∧
      (∀ z ∈ s • K, ∑ i, v i * (z i - x i) ≤ 0) ∧
      (∀ w ∈ Set.Icc (-1 : Fin m → ℝ) 1, ∑ i, u i * (w i - x i) ≤ 0) := by
  have h0sK : (0 : Fin m → ℝ) ∈ s • K :=
    ⟨0, zero_mem_of_convex_isZeroSymmetric hK_conv hK_symm hK_ne, smul_zero s⟩
  have h0Q : (0 : Fin m → ℝ) ∈ Set.Icc (-1 : Fin m → ℝ) 1 :=
    Set.mem_Icc.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  let Qopen : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (-1 : ℝ) 1
  have hQopen_conv : Convex ℝ Qopen := convex_pi fun _ _ ↦ convex_Ioo (-1) 1
  have hQopen_open : IsOpen Qopen := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  let S : Set ((Fin m → ℝ) × ℝ) :=
    {q | q.1 ∈ Qopen ∧ q.2 < ∑ i, (y i - x i) * (q.1 i - x i)}
  let T : Set ((Fin m → ℝ) × ℝ) := {q | q.1 ∈ s • K ∧ (0 : ℝ) ≤ q.2}
  have hS_conv : Convex ℝ S := by
    rintro ⟨q₁, r₁⟩ ⟨hq₁, hr₁⟩ ⟨q₂, r₂⟩ ⟨hq₂, hr₂⟩ a b ha hb hab
    refine ⟨hQopen_conv hq₁ hq₂ ha hb hab, ?_⟩
    have hlin : ∑ i, (y i - x i) * ((a • q₁ + b • q₂) i - x i) =
        a * (∑ i, (y i - x i) * (q₁ i - x i)) +
        b * (∑ i, (y i - x i) * (q₂ i - x i)) := by
      have hsub : ∀ i, (a • q₁ + b • q₂) i - x i = a * (q₁ i - x i) + b * (q₂ i - x i) := fun i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * q₁ i + b * q₂ i - x i = a * q₁ i + b * q₂ i - (a + b) * x i := by rw [hab]; ring
          _ = a * (q₁ i - x i) + b * (q₂ i - x i) := by ring
      simp_rw [hsub, mul_add]; rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    change a * r₁ + b * r₂ < ∑ i, (y i - x i) * ((a • q₁ + b • q₂) i - x i)
    rw [hlin]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      simp only [zero_mul, zero_add]; exact mul_lt_mul_of_pos_left hr₂ hb_pos
    · have := mul_lt_mul_of_pos_left hr₁ ha_pos
      have := mul_le_mul_of_nonneg_left hr₂.le hb; linarith
  have hS_open : IsOpen S := by
    have hcont : Continuous (fun q : (Fin m → ℝ) × ℝ ↦
        (∑ i, (y i - x i) * (q.1 i - x i)) - q.2) := by fun_prop
    have heq : S = (Qopen ×ˢ Set.univ) ∩
        {q : (Fin m → ℝ) × ℝ | 0 < (∑ i, (y i - x i) * (q.1 i - x i)) - q.2} := by
      ext q; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, sub_pos]
    rw [heq]; exact (hQopen_open.prod isOpen_univ).inter (isOpen_lt continuous_const hcont)
  have hT_conv : Convex ℝ T := by
    rintro ⟨q₁, r₁⟩ ⟨hq₁, hr₁⟩ ⟨q₂, r₂⟩ ⟨hq₂, hr₂⟩ a b ha hb hab
    exact ⟨(hK_conv.smul s) hq₁ hq₂ ha hb hab, by change 0 ≤ a * r₁ + b * r₂; positivity⟩
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]; rintro ⟨w, r⟩ ⟨hwQ, hwr⟩ ⟨hwK, hr0⟩
    have hw_Icc : w ∈ Set.Icc (-1 : Fin m → ℝ) 1 :=
      Set.mem_Icc.mpr ⟨fun i ↦ (hwQ i (mem_univ i)).1.le, fun i ↦ (hwQ i (mem_univ i)).2.le⟩
    linarith [hproj w ⟨hwK, hw_Icc⟩]
  obtain ⟨f, γ, hS_lt, hT_ge⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hdisj
  let L₁ : (Fin m → ℝ) →ₗ[ℝ] ℝ := (f : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.inl ℝ _ _)
  let α : ℝ := f (0, 1)
  have hf_split : ∀ (w : Fin m → ℝ) (r : ℝ), f (w, r) = L₁ w + α * r := fun w r ↦ by
    have hq : (w, r) = (w, (0 : ℝ)) + r • ((0 : Fin m → ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hq]
    rw [f.map_add, f.map_smul, smul_eq_mul, mul_comm α r]; rfl
  have hL₁_coord : ∀ w : Fin m → ℝ, L₁ w = ∑ i, (L₁ (Pi.single i 1)) * w i := fun w ↦ by
    have hw_sum : w = ∑ i : Fin m, w i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [L₁.map_smul, smul_eq_mul, mul_comm]
  have hα_pos : 0 < α := by
    have h0_proj : ∑ i, (y i - x i) * (0 - x i) ≤ 0 := hproj 0 ⟨h0sK, h0Q⟩
    have h0S : ((0 : Fin m → ℝ), -(∑ i, (y i - x i) * x i) - 1) ∈ S := by
      refine ⟨fun i _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [Pi.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib]; linarith
    have h0_lt := hS_lt _ h0S; rw [hf_split] at h0_lt
    have h0_ge := hT_ge (0, (0 : ℝ)) ⟨h0sK, le_rfl⟩
    have hf0 : f (0, 0) = 0 := f.map_zero
    rw [hf0] at h0_ge
    have hL0 : L₁ 0 = 0 := L₁.map_zero
    rw [hL0, zero_add] at h0_lt
    have h_neg_r : 0 < ∑ i, (y i - x i) * x i + 1 := by
      simp only [zero_sub, mul_neg, Finset.sum_neg_distrib] at h0_proj; linarith
    have hprod_lt : α * (-(∑ i, (y i - x i) * x i) - 1) < 0 := lt_of_lt_of_le h0_lt h0_ge
    nlinarith
  have hS_bound : ∀ w ∈ Qopen, L₁ w + α * (∑ i, (y i - x i) * (w i - x i)) ≤ γ := fun w hwQ ↦ by
    have hseq : ∀ n : ℕ, L₁ w + α * (∑ i, (y i - x i) * (w i - x i) - 1 / ((n : ℝ) + 1)) < γ := by
      intro n
      have hmem : (w, ∑ i, (y i - x i) * (w i - x i) - 1 / ((n : ℝ) + 1)) ∈ S := by
        refine ⟨hwQ, ?_⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        change ∑ i, (y i - x i) * (w i - x i) - 1 / ((n : ℝ) + 1) <
          ∑ i, (y i - x i) * (w i - x i)
        linarith
      simpa only [hf_split] using hS_lt _ hmem
    by_contra hgt; push Not at hgt
    set δ := L₁ w + α * (∑ i, (y i - x i) * (w i - x i)) - γ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hgt) hα_pos)
    have hcontr := hseq n
    have h1 : α / ((n : ℝ) + 1) < δ := by
      have := mul_lt_mul_of_pos_left hn hα_pos; rw [mul_div_cancel₀ _ hα_pos.ne'] at this
      rwa [mul_one_div] at this
    linarith [show L₁ w + α * (∑ i, (y i - x i) * (w i - x i) - 1 / ((n : ℝ) + 1)) =
      γ + δ - α / ((n : ℝ) + 1) by dsimp [δ]; ring]
  have hS_Icc_bound : ∀ w ∈ Set.Icc (-1 : Fin m → ℝ) 1,
      L₁ w + α * (∑ i, (y i - x i) * (w i - x i)) ≤ γ := fun w hw ↦ by
    have hw_seq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • w ∈ Qopen := fun n i _ ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hw_i := Set.mem_Icc.mp hw
      have hlo : (-1 : ℝ) ≤ w i := hw_i.1 i; have hhi : w i ≤ 1 := hw_i.2 i
      simp only [Pi.smul_apply, smul_eq_mul, mem_Ioo]; constructor <;> nlinarith
    have hcont : Continuous (fun t : ℝ ↦
        L₁ (t • w) + α * (∑ i, (y i - x i) * (t * w i - x i))) := by
      have hL_cont : Continuous L₁ := f.continuous.comp (continuous_id.prodMk continuous_const)
      refine (hL_cont.comp (continuous_id.smul continuous_const)).add (continuous_const.mul ?_)
      fun_prop
    have htend : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2) : ℝ))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      simpa using tendsto_const_nhds.sub h0
    simpa using le_of_tendsto (hcont.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall fun n ↦ hS_bound _ (hw_seq n))
  have hx_eq : L₁ x = γ := by
    have h1 : γ ≤ L₁ x := by
      have h := hT_ge (x, 0) ⟨hxK, le_rfl⟩; rwa [hf_split, mul_zero, add_zero] at h
    have h2 : L₁ x ≤ γ := by simpa using hS_Icc_bound x hxQ
    linarith
  let l : Fin m → ℝ := fun i ↦ L₁ (Pi.single i 1) / α
  let v : Fin m → ℝ := fun i ↦ -l i
  let u : Fin m → ℝ := fun i ↦ (y i - x i) + l i
  have hl_diff : ∀ w : Fin m → ℝ, ∑ i, l i * (w i - x i) = (L₁ w - L₁ x) / α := fun w ↦ by
    have hlw := hL₁_coord w; have hlx := hL₁_coord x
    have hlin : ∑ i, l i * (w i - x i) =
        (∑ i, L₁ (Pi.single i 1) * w i - ∑ i, L₁ (Pi.single i 1) * x i) / α := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [l]; ring
    rw [hlin, ← hlw, ← hlx]
  refine ⟨u, v, fun i ↦ by dsimp [u, v]; ring, ?_, ?_⟩
  · intro z hz
    have hz_ge : γ ≤ L₁ z := by
      have h := hT_ge (z, 0) ⟨hz, le_rfl⟩; rwa [hf_split, mul_zero, add_zero] at h
    have hv_sum : ∑ i, v i * (z i - x i) = -∑ i, l i * (z i - x i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [v]; ring
    rw [hv_sum, hl_diff z, hx_eq, ← neg_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hα_pos.le
  · intro w hw
    have hw_le := hS_Icc_bound w hw
    have hsub : L₁ w - L₁ x + α * ∑ i, (y i - x i) * (w i - x i) ≤ 0 := by linarith
    have hsum_eq : ∑ i, u i * (w i - x i) =
        ∑ i, (y i - x i) * (w i - x i) + ∑ i, l i * (w i - x i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; ring
    rw [hsum_eq, hl_diff w]
    have hmul : α * ((L₁ w - L₁ x) / α + ∑ i, (y i - x i) * (w i - x i)) ≤ 0 := by
      rw [mul_add, mul_div_cancel₀ _ hα_pos.ne']; exact hsub
    have hdiv0 := div_nonpos_of_nonpos_of_nonneg hmul hα_pos.le
    rw [mul_div_cancel_left₀ _ hα_pos.ne'] at hdiv0; linarith

private lemma polar_section_covering {m : ℕ} {R : ℝ} (hR_pos : 0 < R)
    {K : Set (Fin m → ℝ)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_symm : IsZeroSymmetric K) (hK_sub : K ⊆ Set.Icc (-1 : Fin m → ℝ) 1)
    (hK_ne : K.Nonempty) (hm_pos : 0 < m)
    (hno : ∀ x ∈ R • K ∩ Set.Icc (-1 : Fin m → ℝ) 1,
      2 * (Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card < m)
    (y : Fin m → ℝ) (hy : y ∈ Set.Icc (-fun _ : Fin m ↦ R) (fun _ ↦ R)) :
    ∃ J ∈ (Finset.univ.filter fun J : Finset (Fin m) ↦ m < 2 * J.card),
      (fun k : J ↦ y k.1) ∈ (3 * (J.card : ℝ)) • polarBody (coordSection J K) := by
  classical
  have h0K : (0 : Fin m → ℝ) ∈ K := zero_mem_of_convex_isZeroSymmetric hK_conv hK_symm hK_ne
  let P : Set (Fin m → ℝ) := R • K ∩ Set.Icc (-1 : Fin m → ℝ) 1
  have hP_comp : IsCompact P := (hK_comp.smul R).inter_right isCompact_Icc.isClosed
  have hP_conv : Convex ℝ P := (hK_conv.smul R).inter (convex_Icc _ _)
  have h0P : (0 : Fin m → ℝ) ∈ P :=
    ⟨⟨0, h0K, smul_zero R⟩, Set.mem_Icc.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩⟩
  have hdist_cont : Continuous (fun w : Fin m → ℝ ↦ ∑ i, (y i - w i) ^ 2) := by fun_prop
  obtain ⟨x, hxP, hxmin⟩ := hP_comp.exists_isMinOn ⟨0, h0P⟩ hdist_cont.continuousOn
  have hproj : ∀ w ∈ P, ∑ i, (y i - x i) * (w i - x i) ≤ 0 := fun w hwP ↦ by
    by_contra hpos; push Not at hpos
    let A : ℝ := ∑ i, (y i - x i) * (w i - x i); let B : ℝ := ∑ i, (w i - x i) ^ 2
    have hB_pos : 0 < B := by
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i - x i)) with h0 | hB
      · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (w i - x i)).mp h0.symm
        have hA0 : A = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have hwxi : w i - x i = 0 := sq_eq_zero_iff.mp (hterm i hi); simp [hwxi]
        linarith
      · exact hB
    let t : ℝ := min 1 (A / B)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hB_pos)
    let w_t : Fin m → ℝ := (1 - t) • x + t • w
    have hmin_le : ∑ i, (y i - x i) ^ 2 ≤ ∑ i, (y i - w_t i) ^ 2 :=
      hxmin (hP_conv hxP hwP (by linarith [min_le_left 1 (A / B)]) ht_pos.le (by ring))
    have hwt : ∀ i, w_t i = (1 - t) * x i + t * w i := fun _ ↦ rfl
    have hdiff : ∑ i, (y i - w_t i) ^ 2 - ∑ i, (y i - x i) ^ 2 = -2 * t * A + t ^ 2 * B := by
      rw [← Finset.sum_sub_distrib]
      have hstep : ∀ i, (y i - w_t i) ^ 2 - (y i - x i) ^ 2 =
          -2 * t * ((y i - x i) * (w i - x i)) + t ^ 2 * (w i - x i) ^ 2 := fun i ↦ by
        rw [hwt i]; ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have htB : t * B ≤ A := (le_div_iff₀ hB_pos).mp (min_le_right 1 (A / B))
    have hneg : -2 * t * A + t ^ 2 * B < 0 := by nlinarith [mul_le_mul_of_nonneg_left htB ht_pos.le]
    linarith
  obtain ⟨u, v, huv, hvN, huN⟩ :=
    normal_cone_decomposition hK_conv hK_symm hK_ne y x hxP.1 hxP.2 hproj
  let I : Finset (Fin m) := Finset.univ.filter fun j ↦ |x j| = 1
  let J : Finset (Fin m) := Iᶜ
  have hI_card : 2 * I.card < m := hno x hxP
  have hIJ_card : I.card + J.card = m := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl I
  have hJ_card : m < 2 * J.card := by omega
  have hJ_pos : 0 < J.card := by omega
  have hJ_pos_r : (0 : ℝ) < J.card := Nat.cast_pos.mpr hJ_pos
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have huJ : ∀ j ∈ J, u j = 0 := fun j hj ↦ by
    have habs_lt : |x j| < 1 := lt_of_le_of_ne (abs_le.mpr ⟨hxP.2.1 j, hxP.2.2 j⟩)
      fun heq ↦ (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    let δ : ℝ := (1 - |x j|) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have htest : ∀ σ : ℝ, |σ| = 1 →
        Function.update x j (x j + σ * δ) ∈ Set.Icc (-1 : Fin m → ℝ) 1 := fun σ hσ ↦
      Set.mem_Icc.mpr ⟨fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self]
          have h1 : |x i + σ * δ| ≤ |x i| + δ := by
            calc |x i + σ * δ| ≤ |x i| + |σ * δ| := abs_add_le _ _
              _ = |x i| + |σ| * |δ| := by rw [abs_mul]
              _ = |x i| + δ := by rw [hσ, one_mul, abs_of_pos hδ_pos]
          exact (abs_le.mp (h1.trans (by dsimp [δ]; linarith))).1
        · simp only [Function.update_of_ne hij]; exact hxP.2.1 i, fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self]
          have h1 : |x i + σ * δ| ≤ |x i| + δ := by
            calc |x i + σ * δ| ≤ |x i| + |σ * δ| := abs_add_le _ _
              _ = |x i| + |σ| * |δ| := by rw [abs_mul]
              _ = |x i| + δ := by rw [hσ, one_mul, abs_of_pos hδ_pos]
          exact (abs_le.mp (h1.trans (by dsimp [δ]; linarith))).2
        · simp only [Function.update_of_ne hij]; exact hxP.2.2 i⟩
    have hsum_val : ∀ σ : ℝ,
        ∑ i, u i * (Function.update x j (x j + σ * δ) i - x i) = u j * (σ * δ) := fun σ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hzero : ∑ i ∈ Finset.univ.erase j,
          u i * (Function.update x j (x j + σ * δ) i - x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [hzero, add_zero, Function.update_self]; ring
    have hplus := huN _ (htest 1 (by norm_num)); rw [hsum_val] at hplus
    have hminus := huN _ (htest (-1) (by norm_num)); rw [hsum_val] at hminus
    have hmul0 : u j * δ = 0 := le_antisymm (by simpa using hplus) (by linarith [hminus])
    exact (mul_eq_zero.mp hmul0).resolve_right hδ_pos.ne'
  have hv_bound : ∀ z ∈ R • K, ∑ i, v i * z i ≤ (m : ℝ) * R := fun z hz ↦ by
    have hu_x_nonneg : 0 ≤ ∑ i, u i * x i := by
      have h0 := huN 0 h0P.2
      simp only [Pi.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib] at h0; linarith
    have hyx_x_le : ∑ i, (y i - x i) * x i ≤ (m : ℝ) * R := by
      calc ∑ i, (y i - x i) * x i ≤ ∑ _i : Fin m, R := Finset.sum_le_sum fun i _ ↦ by
            have hy_abs : |y i| ≤ R :=
              abs_le.mpr ⟨(Set.mem_Icc.mp hy).1 i, (Set.mem_Icc.mp hy).2 i⟩
            have hx_abs : |x i| ≤ 1 := abs_le.mpr ⟨hxP.2.1 i, hxP.2.2 i⟩
            have h2 : y i * x i ≤ R := (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
              (mul_le_mul hy_abs hx_abs (abs_nonneg _) hR_pos.le).trans (by rw [mul_one])
            linarith [sq_nonneg (x i)]
        _ = (m : ℝ) * R := by simp
    have hv_x_le : ∑ i, v i * x i ≤ (m : ℝ) * R := by
      have hsum : ∑ i, (y i - x i) * x i = ∑ i, v i * x i + ∑ i, u i * x i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [huv i, add_mul]
      linarith
    have hdiff : ∑ i, v i * z i - ∑ i, v i * x i = ∑ i, v i * (z i - x i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hvN z hz]
  have hyx_pol : (fun k : J ↦ y k.1 - x k.1) ∈ (m : ℝ) • polarBody (coordSection J K) := by
    refine ⟨(1 / (m : ℝ)) • (fun k : J ↦ y k.1 - x k.1), fun w hw ↦ ?_,
      by ext k; simp [hm_pos_r.ne']⟩
    have hbv := hv_bound (R • coordZeroExtend J w) (smul_mem_smul_set hw)
    have hsplit_v : ∑ i, v i * (R • coordZeroExtend J w) i = R * ∑ k : J, v k.1 * w k := by
      rw [Finset.mul_sum]
      have hsub : (∑ i : Fin m, v i * (R • coordZeroExtend J w) i) =
          ∑ i ∈ J, v i * (R • coordZeroExtend J w) i := by
        rw [← Finset.sum_subset (Finset.subset_univ J)]; intro i _ hiJ; simp [hiJ]
      rw [hsub]
      have hsum_sub : ∑ i ∈ J, v i * (R • coordZeroExtend J w) i =
          ∑ k : J, v k.1 * (R • coordZeroExtend J w) k.1 :=
        Finset.sum_subtype J (fun _ ↦ by simp) (fun i ↦ v i * (R • coordZeroExtend J w) i)
      rw [hsum_sub]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, coordZeroExtend_apply_of_mem _ k.2]; ring
    have huvJ : ∀ k : J, y k.1 - x k.1 = v k.1 := fun k ↦ by rw [huv k.1, huJ k.1 k.2, add_zero]
    rw [hsplit_v] at hbv
    have hsum_le : ∑ k : J, v k.1 * w k ≤ (m : ℝ) :=
      le_of_mul_le_mul_left (by linarith : R * ∑ k : J, v k.1 * w k ≤ R * (m : ℝ)) hR_pos
    calc ∑ k : J, ((1 / (m : ℝ)) • (fun k : J ↦ y k.1 - x k.1)) k * w k
        = (1 / (m : ℝ)) * ∑ k : J, v k.1 * w k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, huvJ k]; ring
      _ ≤ (1 / (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := one_div_mul_cancel hm_pos_r.ne'
  have hx_pol : (fun k : J ↦ x k.1) ∈ (J.card : ℝ) • polarBody (coordSection J K) := by
    refine ⟨(1 / (J.card : ℝ)) • (fun k : J ↦ x k.1), fun w hw ↦ ?_, by
      ext k; simp only [Pi.smul_apply, smul_eq_mul, one_div]
      exact mul_inv_cancel_left₀ hJ_pos_r.ne' (x k.1)⟩
    have hw_Icc := Set.mem_Icc.mp (coordSection_subset_Icc J hK_sub hw)
    have hterm : ∀ k : J, x k.1 * w k ≤ 1 := fun k ↦ by
      have hx_abs : |x k.1| ≤ 1 := abs_le.mpr ⟨hxP.2.1 k.1, hxP.2.2 k.1⟩
      have hw_abs : |w k| ≤ 1 := abs_le.mpr ⟨hw_Icc.1 k, hw_Icc.2 k⟩
      exact (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
        (mul_le_mul hx_abs hw_abs (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    calc ∑ k : J, ((1 / (J.card : ℝ)) • (fun k : J ↦ x k.1)) k * w k
        = (1 / (J.card : ℝ)) * ∑ k : J, x k.1 * w k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ (1 / (J.card : ℝ)) * (J.card : ℝ) := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun k _ ↦ hterm k).trans (by simp)) (by positivity)
      _ = 1 := one_div_mul_cancel hJ_pos_r.ne'
  rcases hyx_pol with ⟨p₁, hp₁, hpeq₁⟩; rcases hx_pol with ⟨p₂, hp₂, hpeq₂⟩
  have hm_le_2d : (m : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast hJ_card.le
  let a : ℝ := (m : ℝ) / (3 * (J.card : ℝ))
  let b : ℝ := (J.card : ℝ) / (3 * (J.card : ℝ))
  let c : ℝ := 1 - (a + b)
  have h1a : 0 < 1 - a := by dsimp [a]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hc : 0 ≤ c := by
    dsimp [c, a, b]; rw [sub_nonneg, ← add_div, div_le_one (by positivity)]; linarith
  have hconv_pol := convex_polarBody (coordSection J K)
  have hp_rest : (b / (1 - a)) • p₂ + (c / (1 - a)) • (0 : J → ℝ) ∈
      polarBody (coordSection J K) :=
    hconv_pol hp₂ (zero_mem_polarBody _) (by positivity) (by positivity)
      (by dsimp [c]; field_simp; ring)
  have hcomb : a • p₁ + (1 - a) • ((b / (1 - a)) • p₂ + (c / (1 - a)) • (0 : J → ℝ)) ∈
      polarBody (coordSection J K) := hconv_pol hp₁ hp_rest (by positivity) h1a.le (by ring)
  rw [smul_zero, add_zero, smul_smul, mul_div_cancel₀ _ h1a.ne'] at hcomb
  refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_card⟩,
    (1 / (3 * (J.card : ℝ))) • (fun k : J ↦ y k.1), ?_, by
      ext k; simp only [Pi.smul_apply, smul_eq_mul, one_div]
      exact mul_inv_cancel_left₀ (by positivity) (y k.1)⟩
  convert hcomb using 1
  ext k
  have h1k : (m : ℝ) * p₁ k = y k.1 - x k.1 := by simpa [nsmul_eq_mul] using congrFun hpeq₁ k
  have h2k : (J.card : ℝ) * p₂ k = x k.1 := by simpa [nsmul_eq_mul] using congrFun hpeq₂ k
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; dsimp [a, b]
  rw [show y k.1 = (y k.1 - x k.1) + x k.1 by ring, ← h1k, ← h2k]
  have hJR : (J.card : ℝ) ≠ 0 := hJ_pos_r.ne'
  field_simp

private lemma exists_fractional_coloring_fin {m : ℕ} {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 2)
    {K : Set (Fin m → ℝ)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_symm : IsZeroSymmetric K) (hK_sub : K ⊆ Set.Icc (-1 : Fin m → ℝ) 1)
    (hvol : c₀ ^ m ≤ volume.real K) :
    ∃ x ∈ (960 * Real.exp 1 / c₀ ^ 2 + 2) • K ∩ Set.Icc (-1 : Fin m → ℝ) 1,
      (m : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card : ℝ) := by
  classical
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : volume.real K = 0 := by simp [hemp]
    linarith [pow_pos hc₀_pos m]
  have h0K : (0 : Fin m → ℝ) ∈ K := zero_mem_of_convex_isZeroSymmetric hK_conv hK_symm hK_ne
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨0, ⟨⟨0, h0K, smul_zero _⟩, Set.mem_Icc.mpr ⟨fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩⟩, by norm_num⟩
  let M : ℝ := 192 * Real.exp 1 / c₀ ^ 2
  let R : ℝ := 5 * M + 2
  have hM_pos : 0 < M := by positivity
  have hR_pos : 0 < R := by positivity
  have hR_eq : R = 960 * Real.exp 1 / c₀ ^ 2 + 2 := by dsimp [R, M]; ring
  have hM_div : M / (2 * R) < 1 / 10 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; dsimp [R]; linarith
  by_contra hno; push Not at hno
  have hno' : ∀ x ∈ R • K ∩ Set.Icc (-1 : Fin m → ℝ) 1,
      2 * (Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card < m := fun x hx ↦ by
    have hlt := hno x (hR_eq ▸ hx)
    exact_mod_cast (show (2 * (Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card : ℝ) < m by
      linarith)
  let Q_R : Set (Fin m → ℝ) := Set.Icc (-fun _ : Fin m ↦ R) (fun _ ↦ R)
  let GoodJ : Finset (Finset (Fin m)) := Finset.univ.filter fun J ↦ m < 2 * J.card
  let BoxJ (J : Finset (Fin m)) : Set (Fin m → ℝ) :=
    {y : Fin m → ℝ | (∀ i ∉ J, y i ∈ Set.Icc (-R) R) ∧
      (fun k : J ↦ y k.1) ∈ (3 * (J.card : ℝ)) • polarBody (coordSection J K)}
  have hQ_sub : Q_R ⊆ ⋃ J ∈ GoodJ, BoxJ J := fun y hy ↦ by
    obtain ⟨J, hJ_good, hy_pol⟩ :=
      polar_section_covering hR_pos hK_conv hK_comp hK_symm hK_sub hK_ne hm_pos hno' y hy
    exact Set.mem_biUnion hJ_good
      ⟨fun i _ ↦ ⟨(Set.mem_Icc.mp hy).1 i, (Set.mem_Icc.mp hy).2 i⟩, hy_pol⟩
  have hBox_fact : ∀ J ∈ GoodJ,
      volume (BoxJ J) = volume ((3 * (J.card : ℝ)) • polarBody (coordSection J K)) *
        volume (Set.Icc (-fun _ : {i : Fin m // i ∉ J} ↦ R) (fun _ ↦ R)) ∧
      volume (BoxJ J) < ⊤ := fun J hJ ↦ by
    have hJ_card : m < 2 * J.card := (Finset.mem_filter.mp hJ).2
    have hKJ_symm : IsZeroSymmetric (coordSection J K) := isZeroSymmetric_coordSection J hK_symm
    have hKJ_vol_pos : 0 < volume.real (coordSection J K) :=
      lt_of_lt_of_le (by positivity) (pow_le_volume_real_coordSection hc₀_pos hc₀_le hK_conv
        hK_comp hK_symm hK_sub hvol hJ_card.le)
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) (· ∈ J)
    have he_mp : MeasurePreserving e volume (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) (· ∈ J)
    let S₁ : Set (J → ℝ) := (3 * (J.card : ℝ)) • polarBody (coordSection J K)
    let S₂ : Set ({i : Fin m // i ∉ J} → ℝ) := Set.Icc (-fun _ ↦ R) (fun _ ↦ R)
    have hBox_eq : BoxJ J = e ⁻¹' (S₁ ×ˢ S₂) := by
      ext y; simp only [BoxJ, S₁, S₂, mem_ofPred_eq, mem_preimage, mem_prod, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, ⟨fun k ↦ (h1 k.1 k.2).1, fun k ↦ (h1 k.1 k.2).2⟩⟩,
        fun ⟨h2, h1a, h1b⟩ ↦ ⟨fun i hi ↦ ⟨h1a ⟨i, hi⟩, h1b ⟨i, hi⟩⟩, h2⟩⟩
    have hS₁_comp : IsCompact S₁ :=
      (isCompact_polarBody hKJ_symm hKJ_vol_pos).smul (3 * (J.card : ℝ))
    have hS₂_comp : IsCompact S₂ := isCompact_Icc
    have hvol_eq : volume (BoxJ J) = volume S₁ * volume S₂ := by
      rw [hBox_eq, he_mp.measure_preimage
        (hS₁_comp.measurableSet.prod hS₂_comp.measurableSet).nullMeasurableSet, Measure.prod_prod]
    exact ⟨hvol_eq, hvol_eq ▸ ENNReal.mul_lt_top hS₁_comp.measure_lt_top hS₂_comp.measure_lt_top⟩
  have hBox_vol : ∀ J ∈ GoodJ,
      volume.real (BoxJ J) ≤ (2 * R) ^ (m - J.card) * M ^ J.card := fun J hJ ↦ by
    have hJ_card : m < 2 * J.card := (Finset.mem_filter.mp hJ).2
    have hJ_pos : 1 ≤ J.card := by omega
    have hKJ_conv : Convex ℝ (coordSection J K) := convex_coordSection J hK_conv
    have hKJ_comp : IsCompact (coordSection J K) := isCompact_coordSection J hK_comp hK_sub
    have hKJ_symm : IsZeroSymmetric (coordSection J K) := isZeroSymmetric_coordSection J hK_symm
    have hKJ_vol : ((c₀ / 2) ^ 2) ^ J.card ≤ volume.real (coordSection J K) :=
      pow_le_volume_real_coordSection hc₀_pos hc₀_le hK_conv hK_comp hK_symm hK_sub hvol hJ_card.le
    have hKJ_vol_pos : 0 < volume.real (coordSection J K) := lt_of_lt_of_le (by positivity) hKJ_vol
    have : Nonempty J := Finset.Nonempty.coe_sort (Finset.card_pos.mp hJ_pos)
    have hpol_prod := volume_real_mul_volume_real_polarBody_fintype_le hKJ_conv hKJ_comp
      hKJ_symm hKJ_vol_pos
    rw [Fintype.card_coe J] at hpol_prod
    have hpol_le : volume.real (polarBody (coordSection J K)) ≤
        (64 * Real.exp 1 / (c₀ ^ 2 * (J.card : ℝ))) ^ J.card := by
      have hdiv : volume.real (polarBody (coordSection J K)) ≤
          (16 * Real.exp 1 / (J.card : ℝ)) ^ J.card / ((c₀ / 2) ^ 2) ^ J.card := by
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left hKJ_vol measureReal_nonneg).trans
          (by simpa [mul_comm] using hpol_prod)
      refine hdiv.trans_eq ?_; rw [← div_pow]; congr 1; field_simp; ring
    have hscaled_pol : volume.real ((3 * (J.card : ℝ)) • polarBody (coordSection J K)) ≤
        M ^ J.card := by
      have hsm : volume ((3 * (J.card : ℝ)) • polarBody (coordSection J K)) =
          ENNReal.ofReal ((3 * (J.card : ℝ)) ^ J.card) * volume (polarBody (coordSection J K)) := by
        rw [Measure.addHaar_smul_of_nonneg volume (by positivity)]; simp
      have hreal_sm : volume.real ((3 * (J.card : ℝ)) • polarBody (coordSection J K)) =
          (3 * (J.card : ℝ)) ^ J.card * volume.real (polarBody (coordSection J K)) := by
        simp [measureReal_def, hsm, ENNReal.toReal_mul]
      rw [hreal_sm]
      calc (3 * (J.card : ℝ)) ^ J.card * volume.real (polarBody (coordSection J K))
          ≤ (3 * (J.card : ℝ)) ^ J.card *
              (64 * Real.exp 1 / (c₀ ^ 2 * (J.card : ℝ))) ^ J.card :=
            mul_le_mul_of_nonneg_left hpol_le (by positivity)
        _ = M ^ J.card := by
            rw [← mul_pow]; congr 1
            have hJd : (J.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ_pos).ne'
            dsimp [M]; field_simp; ring
    have hS₂_vol : volume.real (Set.Icc (-fun _ : {i : Fin m // i ∉ J} ↦ R) (fun _ ↦ R)) =
        (2 * R) ^ (m - J.card) := by
      rw [measureReal_def, volume_Icc_pi]
      have hcard : Fintype.card {i : Fin m // i ∉ J} = m - J.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
      have hc : (∏ i : {i : Fin m // i ∉ J},
          ENNReal.ofReal ((fun _ ↦ R) i - (-fun _ ↦ R) i)) =
          ∏ _i : {i : Fin m // i ∉ J}, ENNReal.ofReal (2 * R) :=
        Finset.prod_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply]; ring_nf
      rw [hc, Finset.prod_const, Finset.card_univ, hcard,
        ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hreal_Box : volume.real (BoxJ J) =
        volume.real ((3 * (J.card : ℝ)) • polarBody (coordSection J K)) *
          volume.real (Set.Icc (-fun _ : {i : Fin m // i ∉ J} ↦ R) (fun _ ↦ R)) := by
      simp [measureReal_def, (hBox_fact J hJ).1, ENNReal.toReal_mul]
    rw [hreal_Box, hS₂_vol, mul_comm]; exact mul_le_mul_of_nonneg_left hscaled_pol (by positivity)
  have hQR_vol : volume.real Q_R = (2 * R) ^ m := by
    rw [measureReal_def, volume_Icc_pi]
    have hc : (∏ i : Fin m, ENNReal.ofReal ((fun _ ↦ R) i - (-fun _ ↦ R) i)) =
        ∏ _i : Fin m, ENNReal.ofReal (2 * R) :=
      Finset.prod_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply]; ring_nf
    rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hsum_vol : volume.real Q_R ≤ ∑ J ∈ GoodJ, volume.real (BoxJ J) := by
    have hfin_sum : (∑ J ∈ GoodJ, volume (BoxJ J)) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun J hJ ↦ (hBox_fact J hJ).2).ne
    have hle := measure_biUnion_finset_le (μ := (volume : Measure (Fin m → ℝ))) GoodJ BoxJ
    have hfin_union : volume (⋃ J ∈ GoodJ, BoxJ J) ≠ ⊤ := ne_top_of_le_ne_top hfin_sum hle
    have htoReal := ENNReal.toReal_mono hfin_sum hle
    rw [ENNReal.toReal_sum fun J hJ ↦ (hBox_fact J hJ).2.ne] at htoReal
    exact (measureReal_mono hQ_sub hfin_union).trans (by simpa [measureReal_def] using htoReal)
  have h1_le_sum : (1 : ℝ) ≤ ∑ J ∈ GoodJ, (M / (2 * R)) ^ J.card := by
    have h2Rm : (0 : ℝ) < (2 * R) ^ m := by positivity
    have hbound : (2 * R) ^ m ≤ ∑ J ∈ GoodJ, (2 * R) ^ (m - J.card) * M ^ J.card :=
      hQR_vol ▸ hsum_vol.trans (Finset.sum_le_sum fun J hJ ↦ hBox_vol J hJ)
    calc (1 : ℝ) = (2 * R) ^ m / (2 * R) ^ m := (div_self h2Rm.ne').symm
      _ ≤ (∑ J ∈ GoodJ, (2 * R) ^ (m - J.card) * M ^ J.card) / (2 * R) ^ m :=
          div_le_div_of_nonneg_right hbound h2Rm.le
      _ = ∑ J ∈ GoodJ, (M / (2 * R)) ^ J.card := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun J _ ↦ ?_
          have hcard_le : J.card ≤ m := by simpa using Finset.card_le_univ J
          have hsplit : (2 * R) ^ m = (2 * R) ^ (m - J.card) * (2 * R) ^ J.card := by
            rw [← pow_add, Nat.sub_add_cancel hcard_le]
          rw [hsplit]
          calc ((2 * R) ^ (m - J.card) * M ^ J.card) / ((2 * R) ^ (m - J.card) * (2 * R) ^ J.card)
              = M ^ J.card / (2 * R) ^ J.card :=
                mul_div_mul_left _ _ (pow_ne_zero _ (by positivity))
            _ = (M / (2 * R)) ^ J.card := (div_pow _ _ _).symm
  have hsum_lt_one : ∑ J ∈ GoodJ, (M / (2 * R)) ^ J.card < 1 := by
    have hterm : ∀ J ∈ GoodJ, (M / (2 * R)) ^ J.card ≤ (1 / 3 : ℝ) ^ m := fun J hJ ↦ by
      have hJ_card : m < 2 * J.card := (Finset.mem_filter.mp hJ).2
      calc (M / (2 * R)) ^ J.card ≤ (1 / 10 : ℝ) ^ J.card :=
            pow_le_pow_left₀ (by positivity) hM_div.le _
        _ ≤ ((1 / 3 : ℝ) ^ 2) ^ J.card := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = (1 / 3 : ℝ) ^ (2 * J.card) := by rw [← pow_mul]
        _ ≤ (1 / 3 : ℝ) ^ m := pow_le_pow_of_le_one (by positivity) (by norm_num) hJ_card.le
    have hcard_le : (GoodJ.card : ℝ) ≤ 2 ^ m := by
      have hsub : GoodJ.card ≤ (Finset.univ : Finset (Finset (Fin m))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hsub; exact_mod_cast hsub
    calc ∑ J ∈ GoodJ, (M / (2 * R)) ^ J.card ≤ ∑ _J ∈ GoodJ, (1 / 3 : ℝ) ^ m :=
          Finset.sum_le_sum hterm
      _ = (GoodJ.card : ℝ) * (1 / 3 : ℝ) ^ m := by simp
      _ ≤ 2 ^ m * (1 / 3 : ℝ) ^ m := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 / 3 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      _ < 1 ^ m := pow_lt_pow_left₀ (by norm_num) (by positivity) hm_pos.ne'
      _ = 1 := one_pow m
  linarith

private lemma exists_fractional_coloring_pi_fin {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ (m : ℕ) {K : Set (Fin m → ℝ)},
      Convex ℝ K → IsCompact K → IsZeroSymmetric K →
      K ⊆ Set.Icc (-1 : Fin m → ℝ) 1 → c ^ m ≤ volume.real K →
      ∃ x ∈ s • K ∩ Set.Icc (-1 : Fin m → ℝ) 1,
        (m : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card : ℝ) := by
  let c₀ : ℝ := min c 2
  have hc₀_pos : 0 < c₀ := lt_min hc (by norm_num)
  refine ⟨960 * Real.exp 1 / c₀ ^ 2 + 2, by positivity,
    fun m K hK_conv hK_comp hK_symm hK_sub hvol ↦ ?_⟩
  exact exists_fractional_coloring_fin hc₀_pos (min_le_right _ _) hK_conv hK_comp hK_symm hK_sub
    ((pow_le_pow_left₀ hc₀_pos.le (min_le_left c 2) m).trans hvol)

/-- **Gluskin--Giannopoulos--Rothvoss Convex-Body Fractional Partial Coloring Theorem** on
$\iota \to \mathbb{R}$ for any finite index type $\iota$. -/
theorem exists_fractional_coloring_pi_fintype {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ (ι : Type*) [Fintype ι] {K : Set (ι → ℝ)},
      Convex ℝ K → IsCompact K → IsZeroSymmetric K →
      K ⊆ {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} →
      c ^ Fintype.card ι ≤ volume.real K →
      ∃ x ∈ s • K ∩ {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
        (Fintype.card ι : ℝ) / 2 ≤
          ((Finset.univ.filter fun j : ι ↦ |x j| = 1).card : ℝ) := by
  classical
  obtain ⟨s, hs, hfin⟩ := exists_fractional_coloring_pi_fin hc
  refine ⟨s, hs, fun ι _ K hK_conv hK_comp hK_symm hK_sub hvol ↦ ?_⟩
  let m := Fintype.card ι; let e : ι ≃ Fin m := Fintype.equivFin ι
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) e
  have hφ_mp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) e
  have hφ_symm : ∀ (w : Fin m → ℝ) (i : ι), φ.symm w i = w (e i) := fun w i ↦ by
    change (Equiv.piCongrLeft (fun _ : Fin m ↦ ℝ) e).symm w i = w (e i); simp
  let K' : Set (Fin m → ℝ) := φ.symm ⁻¹' K
  have hK'_conv : Convex ℝ K' := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    have hlin : φ.symm (a • x₁ + b • x₂) = a • φ.symm x₁ + b • φ.symm x₂ := by
      ext i; simp [hφ_symm]
    change φ.symm (a • x₁ + b • x₂) ∈ K; rw [hlin]; exact hK_conv hx₁ hx₂ ha hb hab
  have hK'_comp : IsCompact K' := by
    have himg : K' = (fun x : ι → ℝ ↦ fun k ↦ x (e.symm k)) '' K := by
      ext y; constructor
      · intro hy; exact ⟨φ.symm y, hy, by ext k; simp [hφ_symm]⟩
      · rintro ⟨x, hx, rfl⟩
        change φ.symm (fun k ↦ x (e.symm k)) ∈ K
        have heq : φ.symm (fun k ↦ x (e.symm k)) = x := by ext i; simp [hφ_symm]
        rwa [heq]
    rw [himg]; exact hK_comp.image (by fun_prop)
  have hK'_symm : IsZeroSymmetric K' := hK_symm.preimage fun y ↦ by
    ext i; change φ.symm (-y) i = -(φ.symm y i); rw [hφ_symm, hφ_symm, Pi.neg_apply]
  have hK'_sub : K' ⊆ Set.Icc (-1 : Fin m → ℝ) 1 := fun y hy ↦ Set.mem_Icc.mpr
    ⟨fun k ↦ by simpa [hφ_symm] using (hK_sub hy (e.symm k)).1,
     fun k ↦ by simpa [hφ_symm] using (hK_sub hy (e.symm k)).2⟩
  have hK'_vol : c ^ m ≤ volume.real K' := by
    rw [measureReal_def, hφ_mp.symm.measure_preimage hK_comp.measurableSet.nullMeasurableSet,
      ← measureReal_def]; exact hvol
  obtain ⟨y, ⟨hy_sK', hy_Icc⟩, hy_card⟩ :=
    hfin m hK'_conv hK'_comp hK'_symm hK'_sub hK'_vol
  refine ⟨φ.symm y, ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · rcases hy_sK' with ⟨z, hz, rfl⟩; exact ⟨φ.symm z, hz, by ext i; simp [hφ_symm]⟩
  · have hmem := Set.mem_Icc.mp hy_Icc
    exact ⟨by simpa [hφ_symm] using hmem.1 (e i), by simpa [hφ_symm] using hmem.2 (e i)⟩
  · have heq : (Finset.univ.filter fun j : ι ↦ |φ.symm y j| = 1).card =
        (Finset.univ.filter fun k : Fin m ↦ |y k| = 1).card := by
      refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun k hk ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩)
      · rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by simpa [hφ_symm] using hj.2⟩
      · rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, by simpa [hφ_symm] using hk.2⟩
    rw [heq]; exact hy_card

/-- Specialization of `Discrepancy.exists_fractional_coloring_pi_fintype` to $\mathrm{Fin}\, m \to
\mathbb{R}$. -/
theorem exists_fractional_coloring_pi {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ (m : ℕ) {K : Set (Fin m → ℝ)},
      Convex ℝ K → IsCompact K → IsZeroSymmetric K →
      K ⊆ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} → c ^ m ≤ volume.real K →
      ∃ x ∈ s • K ∩ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
        (m : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card : ℝ) := by
  obtain ⟨s, hs, h⟩ := exists_fractional_coloring_pi_fintype hc
  exact ⟨s, hs, fun m K h1 h2 h3 h4 h5 ↦ by
    simpa only [Fintype.card_fin] using h (Fin m) h1 h2 h3 h4 (by simpa using h5)⟩

/-- **Gluskin--Giannopoulos--Rothvoss Convex-Body Fractional Partial Coloring Theorem** on
`EuclideanSpace ℝ ι` for any finite index type $\iota$. -/
theorem exists_fractional_coloring_fintype {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ (ι : Type*) [Fintype ι] {K : Set (EuclideanSpace ℝ ι)},
      Convex ℝ K → IsCompact K → IsZeroSymmetric K →
      K ⊆ {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} →
      c ^ Fintype.card ι ≤ volume.real K →
      ∃ x ∈ s • K ∩ {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
        (Fintype.card ι : ℝ) / 2 ≤
          ((Finset.univ.filter fun j : ι ↦ |x j| = 1).card : ℝ) := by
  obtain ⟨s, hs, hpi⟩ := exists_fractional_coloring_pi_fintype hc
  refine ⟨s, hs, fun ι _ K hK_conv hK_comp hK_symm hK_sub hvol ↦ ?_⟩
  let eL : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  let K' : Set (ι → ℝ) := eL '' K
  have hK'_vol : volume.real K' = volume.real K := by
    have hpre : K' = (WithLp.toLp 2) ⁻¹' K := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; change WithLp.toLp 2 (WithLp.ofLp x) ∈ K; simpa using hx
      · intro hy; exact ⟨WithLp.toLp 2 y, hy, rfl⟩
    rw [hpre, measureReal_def,
      (PiLp.volume_preserving_toLp ι).measure_preimage hK_comp.measurableSet.nullMeasurableSet,
      ← measureReal_def]
  obtain ⟨y, ⟨hy_sK', hy_Icc⟩, hy_card⟩ := hpi ι (hK_conv.linear_image eL.toLinearMap)
    (hK_comp.image eL.continuous) (hK_symm.image fun x ↦ map_neg eL x)
    (by rintro _ ⟨x, hx, rfl⟩ i; exact hK_sub hx i) (hK'_vol.symm ▸ hvol)
  refine ⟨eL.symm y, ⟨?_, fun i ↦ hy_Icc i⟩, by simpa [eL] using hy_card⟩
  rcases hy_sK' with ⟨z, ⟨w, hw, rfl⟩, hyz⟩
  refine ⟨w, hw, ?_⟩
  rw [← hyz]; change (s • w) = eL.symm (s • eL w); rw [map_smul, eL.symm_apply_apply]

/-- Specialization of `Discrepancy.exists_fractional_coloring_fintype` to
`EuclideanSpace ℝ (Fin m)`. -/
theorem exists_fractional_coloring {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ (m : ℕ) {K : Set (EuclideanSpace ℝ (Fin m))},
      Convex ℝ K → IsCompact K → IsZeroSymmetric K →
      K ⊆ {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} →
      c ^ m ≤ volume.real K →
      ∃ x ∈ s • K ∩ {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
        (m : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card : ℝ) := by
  obtain ⟨s, hs, h⟩ := exists_fractional_coloring_fintype hc
  exact ⟨s, hs, fun m K h1 h2 h3 h4 h5 ↦ by
    simpa only [Fintype.card_fin] using h (Fin m) h1 h2 h3 h4 (by simpa using h5)⟩

private lemma exists_neg_one_filter_ge_quarter {ι : Type*} [Fintype ι]
    {x : ι → ℝ} (hx : (Fintype.card ι : ℝ) / 2 ≤
      ((Finset.univ.filter fun j : ι ↦ |x j| = 1).card : ℝ)) :
    (Fintype.card ι : ℝ) / 4 ≤ ((Finset.univ.filter fun j : ι ↦ x j = -1).card : ℝ) ∨
      (Fintype.card ι : ℝ) / 4 ≤ ((Finset.univ.filter fun j : ι ↦ (-x) j = -1).card : ℝ) := by
  classical
  have hpart : (Finset.univ.filter fun j : ι ↦ |x j| = 1).card =
      (Finset.univ.filter fun j : ι ↦ x j = 1).card +
      (Finset.univ.filter fun j : ι ↦ x j = -1).card := by
    have hunion : (Finset.univ.filter fun j : ι ↦ |x j| = 1) =
        (Finset.univ.filter fun j : ι ↦ x j = 1) ∪
        (Finset.univ.filter fun j : ι ↦ x j = -1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        abs_eq zero_le_one]
    have hdisj : Disjoint (Finset.univ.filter fun j : ι ↦ x j = 1)
        (Finset.univ.filter fun j : ι ↦ x j = -1) := by
      rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_filter] at h1 h2; linarith
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hneg : (Finset.univ.filter fun j : ι ↦ (-x) j = -1).card =
      (Finset.univ.filter fun j : ι ↦ x j = 1).card :=
    congrArg Finset.card (Finset.filter_congr fun j _ ↦ by
      simp only [Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg])
  rw [hpart, ← hneg, Nat.cast_add] at hx
  rcases le_or_gt ((Fintype.card ι : ℝ) / 4)
      ((Finset.univ.filter fun j : ι ↦ x j = -1).card : ℝ) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- Sign-flipped $-1$-coordinate corollary of `Discrepancy.exists_fractional_coloring_pi_fintype`.
-/
theorem exists_fractional_coloring_neg_one_pi_fintype {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ (ι : Type*) [Fintype ι] {K : Set (ι → ℝ)},
      Convex ℝ K → IsCompact K → IsZeroSymmetric K →
      K ⊆ {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} →
      c ^ Fintype.card ι ≤ volume.real K →
      ∃ x ∈ s • K ∩ {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
        (Fintype.card ι : ℝ) / 4 ≤
          ((Finset.univ.filter fun j : ι ↦ x j = -1).card : ℝ) := by
  obtain ⟨s, hs, h⟩ := exists_fractional_coloring_pi_fintype hc
  refine ⟨s, hs, fun ι _ K hK_conv hK_comp hK_symm hK_sub hvol ↦ ?_⟩
  obtain ⟨x, ⟨hx_sK, hx_Q⟩, hx_card⟩ := h ι hK_conv hK_comp hK_symm hK_sub hvol
  rcases exists_neg_one_filter_ge_quarter hx_card with hpos | hneg
  · exact ⟨x, ⟨hx_sK, hx_Q⟩, hpos⟩
  · refine ⟨-x, ⟨(hK_symm.smul s) x hx_sK, fun i ↦ ?_⟩, hneg⟩
    have hmem := hx_Q i; change -x i ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Sign-flipped $-1$-coordinate corollary of `Discrepancy.exists_fractional_coloring_fintype` on
`EuclideanSpace ℝ ι`. -/
theorem exists_fractional_coloring_neg_one_fintype {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ (ι : Type*) [Fintype ι] {K : Set (EuclideanSpace ℝ ι)},
      Convex ℝ K → IsCompact K → IsZeroSymmetric K →
      K ⊆ {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} →
      c ^ Fintype.card ι ≤ volume.real K →
      ∃ x ∈ s • K ∩ {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
        (Fintype.card ι : ℝ) / 4 ≤
          ((Finset.univ.filter fun j : ι ↦ x j = -1).card : ℝ) := by
  obtain ⟨s, hs, h⟩ := exists_fractional_coloring_fintype hc
  refine ⟨s, hs, fun ι _ K hK_conv hK_comp hK_symm hK_sub hvol ↦ ?_⟩
  obtain ⟨x, ⟨hx_sK, hx_Q⟩, hx_card⟩ := h ι hK_conv hK_comp hK_symm hK_sub hvol
  rcases exists_neg_one_filter_ge_quarter (x := fun i ↦ x i) hx_card with hpos | hneg
  · exact ⟨x, ⟨hx_sK, hx_Q⟩, hpos⟩
  · refine ⟨-x, ⟨(hK_symm.smul s) x hx_sK, fun i ↦ ?_⟩, hneg⟩
    have hmem := hx_Q i; change -(x i) ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Base-case witness at $c = 2$: the unit cube $[-1, 1]^m$ has volume $2^m$ and satisfies the
conclusion with $s = 1$. -/
theorem exists_fractional_coloring_base_cube (m : ℕ) :
    let K : Set (Fin m → ℝ) := Set.Icc (-1 : Fin m → ℝ) 1
    Convex ℝ K ∧ IsCompact K ∧ IsZeroSymmetric K ∧
      K ⊆ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} ∧
      (2 : ℝ) ^ m ≤ volume.real K ∧
      ∃ x ∈ (1 : ℝ) • K ∩ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
        (m : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card : ℝ) := by
  intro K
  refine ⟨convex_Icc _ _, isCompact_Icc, isZeroSymmetric_Icc_neg 1,
    fun x hx i ↦ ⟨hx.1 i, hx.2 i⟩, ?_, (1 : Fin m → ℝ), ⟨⟨1, ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩,
    one_smul _ _⟩, fun _ ↦ ⟨by norm_num, le_rfl⟩⟩, ?_⟩
  · rw [measureReal_def, volume_Icc_pi]
    have hc : (∏ i : Fin m, ENNReal.ofReal ((1 : Fin m → ℝ) i - (-1 : Fin m → ℝ) i)) =
        ∏ _i : Fin m, ENNReal.ofReal (2 : ℝ) := Finset.prod_congr rfl fun _ _ ↦ by norm_num
    rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  · have hfilt : (Finset.univ.filter fun j : Fin m ↦ |(1 : Fin m → ℝ) j| = 1) = Finset.univ := by
      ext j; simp
    rw [hfilt, Finset.card_univ, Fintype.card_fin]; linarith

/-- Sharpness counterexample: the exponential volume lower bound $c^{|\iota|} \le \mathrm{vol}(K)$
cannot be weakened to $0 < \mathrm{vol}(K)$. -/
theorem not_exists_fractional_coloring_without_volume_bound :
    ¬ ∃ s : ℝ, 0 < s ∧ ∀ (m : ℕ) {K : Set (Fin m → ℝ)},
      Convex ℝ K → IsCompact K → IsZeroSymmetric K →
      K ⊆ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} → 0 < volume.real K →
      ∃ x ∈ s • K ∩ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
        (m : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin m ↦ |x j| = 1).card : ℝ) := by
  rintro ⟨s, hs, h⟩
  let r : ℝ := 1 / (2 * (s + 1))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le : r ≤ 1 := by dsimp [r]; rw [div_le_one (by positivity)]; linarith
  have hsr_lt : s * r < 1 := by dsimp [r]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  let K : Set (Fin 1 → ℝ) := Set.Icc (-fun _ ↦ r) (fun _ ↦ r)
  have hK_sub : K ⊆ {x : Fin 1 → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := fun x hx i ↦ by
    have hmem := Set.mem_Icc.mp hx
    have hlo : -r ≤ x i := by simpa using hmem.1 i
    have hhi : x i ≤ r := hmem.2 i
    exact ⟨by linarith, by linarith⟩
  have hK_vol : 0 < volume.real K := by
    rw [measureReal_def, volume_Icc_pi]
    have hprod : (∏ i : Fin 1, ENNReal.ofReal ((fun _ ↦ r) i - (-fun _ ↦ r) i)) =
        ENNReal.ofReal (2 * r) := by simp [two_mul]
    rw [hprod, ENNReal.toReal_ofReal (by positivity)]; linarith
  obtain ⟨x, ⟨⟨z, hz, rfl⟩, _⟩, hx_card⟩ :=
    h 1 (convex_Icc _ _) isCompact_Icc (isZeroSymmetric_Icc_neg (fun _ : Fin 1 ↦ r)) hK_sub hK_vol
  have hz_abs : |z 0| ≤ r := abs_le.mpr ⟨(Set.mem_Icc.mp hz).1 0, (Set.mem_Icc.mp hz).2 0⟩
  have hsx_lt : |(s • z) 0| < 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left hz_abs hs.le).trans_lt hsr_lt
  have hemp : (Finset.univ.filter fun j : Fin 1 ↦ |(s • z) j| = 1) = ∅ := by
    ext j; fin_cases j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact hsx_lt.ne
  rw [hemp, Finset.card_empty] at hx_card; norm_num at hx_card

end FractionalColoring

end Discrepancy
