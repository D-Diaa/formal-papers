module

public import PaperLib.Topology.MetricSpace.AssouadDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.MeasureDimension
import PaperLib.Topology.MetricSpace.LowerBoxDimension
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Tricot Product Bounds, Homotheties, and Weak Tangents for Assouad Dimension

This module proves Tricot's Hausdorff--upper-box product dimension inequality on metric spaces,
develops homotheties (`Metric.IsHomothetyWith`, `Metric.IsHomothety`) and weak tangents
(`Metric.IsWeakTangent`) on real normed spaces, and establishes the
Furstenberg--K\"aenm\"aki--Ojala--Rossi--Mackay--Tyson variational characterization of Assouad
dimension for nonempty compact subsets of finite-dimensional real normed spaces, all in Lean under
standard Lean axioms.

## Main declarations

- `Metric.dimH_prod_le_add_upperBoxDim`, `Metric.dimH_prod_Icc_le`.
- `Metric.IsHomothetyWith`, `Metric.IsHomothety`, `Metric.isHomothetyWith_def`,
  `Metric.isHomothetyWith_iff`, `Metric.isHomothety_def`, `Metric.isHomothety_iff`,
  `Metric.IsHomothety.id`, `Metric.IsHomothety.comp`, `Metric.IsHomothetyWith.exists_inv`,
  `Metric.IsHomothety.exists_inv`, `Metric.IsHomothetyWith.dist_eq`,
  `Metric.IsHomothety.dimH_image`, `Metric.IsHomothety.assouadDim_image`,
  `Metric.IsHomothety.isAssouadHomogeneous_image`.
- `Metric.IsWeakTangent`, `Metric.isWeakTangent_def`, `Metric.isWeakTangent_iff`,
  `Metric.IsWeakTangent.isCompact`, `Metric.IsWeakTangent.assouadDim_le`,
  `Metric.IsWeakTangent.dimH_le_assouadDim`.
- `Metric.isDoubling_of_finiteDimensional`, `Metric.exists_isWeakTangent_dimH_eq`,
  `Metric.assouadDim_eq_iSup_dimH_nonempty_weakTangent`,
  `Metric.assouadDim_eq_iSup_dimH_weakTangent`.
- `Metric.upperBoxDim_Icc`, `Metric.dimH_Icc_prod_Icc`, `Metric.not_isHomothety_neg_real`,
  `Metric.isWeakTangent_Icc_zero_one_closedBall`,
  `Metric.not_isWeakTangent_singleton_closedBall_real`.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace Metric

/-! ### Tricot's Hausdorff--Upper-Box Product Inequality -/

section TricotProduct
private lemma ediam_closedBall_le_two_mul {Z : Type*} [MetricSpace Z] (z : Z) (ε : ℝ≥0) :
    ediam (closedBall z (ε : ℝ)) ≤ 2 * (ε : ℝ≥0∞) := by
  refine ediam_le fun a ha b hb ↦ (edist_triangle a z b).trans ?_
  rw [edist_dist, edist_dist, dist_comm z b]
  exact (add_le_add (ENNReal.ofReal_le_ofReal (mem_closedBall.mp ha))
    (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hb))).trans_eq
    (by rw [ENNReal.ofReal_coe_nnreal, two_mul])

private lemma exists_countable_cover_of_dimH_lt {X : Type*} [MetricSpace X] {A : Set X} {s' : ℝ≥0}
    (hs' : dimH A < (s' : ℝ≥0∞)) {δ η : ℝ≥0} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ U : ℕ → Set X, A ⊆ ⋃ n, U n ∧ (∀ n, ediam (U n) ≤ (δ : ℝ≥0∞)) ∧
      (∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ (s' : ℝ)) < (η : ℝ≥0∞) := by
  borelize X
  have hlt : (⨅ (U : ℕ → Set X) (_ : A ⊆ ⋃ n, U n) (_ : ∀ n, ediam (U n) ≤ (δ : ℝ≥0∞)),
      ∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ (s' : ℝ)) < (η : ℝ≥0∞) :=
    lt_of_le_of_lt ((le_iSup₂ (f := fun r (_ : 0 < r) ↦
      ⨅ (U : ℕ → Set X) (_ : A ⊆ ⋃ n, U n) (_ : ∀ n, ediam (U n) ≤ r),
        ∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ (s' : ℝ))
      (δ : ℝ≥0∞) (ENNReal.coe_pos.mpr hδ)).trans_eq
      ((Measure.hausdorffMeasure_apply (s' : ℝ) A).symm.trans (hausdorffMeasure_of_dimH_lt hs')))
      (ENNReal.coe_pos.mpr hη)
  simp only [iInf_lt_iff, exists_prop] at hlt; rcases hlt with ⟨U, hAU, hdU, hsum⟩
  exact ⟨U, hAU, hdU, hsum⟩

private lemma exists_pos_radius_of_nonempty_ediam_le {X : Type*} [MetricSpace X] {U : Set X}
    (hne : U.Nonempty) {s' s δ η : ℝ≥0} (hs's : s' ≤ s) (hs : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 < η) (hd : ediam U ≤ ((δ / 2 : ℝ≥0) : ℝ≥0∞)) (n : ℕ) :
    ∃ (a : X) (r : ℝ≥0), 0 < r ∧ r ≤ 1 ∧ 2 * r ≤ δ ∧ U ⊆ closedBall a (r : ℝ) ∧
      (r : ℝ≥0∞) ^ (s : ℝ) ≤
        (⨆ _ : U.Nonempty, ediam U ^ (s' : ℝ)) + (η : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) := by
  rcases hne with ⟨a, ha⟩; let d : ℝ≥0 := (ediam U).toNNReal
  have hd_coe : (d : ℝ≥0∞) = ediam U :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hd)
  have hd_half : d ≤ δ / 2 := ENNReal.coe_le_coe.mp (hd_coe.trans_le hd)
  have h2_half : 2 * (δ / 2) = δ := by ext; push_cast; ring
  have hhalf_one : δ / 2 ≤ 1 := (NNReal.half_le_self δ).trans hδ1
  rcases eq_or_lt_of_le (zero_le : 0 ≤ d) with hd0 | hd_pos
  · let u : ℝ≥0 := (η / (2 : ℝ≥0) ^ (n + 1)) ^ ((s : ℝ)⁻¹); let r : ℝ≥0 := min (δ / 2) u
    have hr_pos : 0 < r := lt_min (half_pos hδ0) (NNReal.rpow_pos (div_pos hη (pow_pos two_pos _)))
    refine ⟨a, r, hr_pos, (min_le_left _ _).trans hhalf_one,
      (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le).trans_eq h2_half, fun x hx ↦ ?_, ?_⟩
    · have hed0 : edist x a ≤ 0 :=
        (edist_le_ediam_of_mem hx ha).trans_eq (hd_coe.symm.trans (by simp [hd0.symm]))
      rw [mem_closedBall, dist_edist, nonpos_iff_eq_zero.mp hed0, ENNReal.toReal_zero]
      exact r.coe_nonneg
    · have hrs : r ^ (s : ℝ) ≤ η / (2 : ℝ≥0) ^ (n + 1) :=
        (NNReal.rpow_le_rpow (min_le_right _ _) s.coe_nonneg).trans_eq <| by
          dsimp [u]; rw [← NNReal.rpow_mul, inv_mul_cancel₀ (NNReal.coe_pos.mpr hs).ne',
            NNReal.rpow_one]
      rw [← ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg]
      exact ((ENNReal.coe_le_coe.mpr hrs).trans_eq (by
        rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
          ENNReal.coe_ofNat])).trans le_add_self
  · refine ⟨a, d, hd_pos, hd_half.trans hhalf_one,
      (mul_le_mul_of_nonneg_left hd_half zero_le).trans_eq h2_half, fun x hx ↦ ?_, ?_⟩
    · rw [mem_closedBall, dist_edist]
      exact ENNReal.toReal_le_coe_of_le_coe ((edist_le_ediam_of_mem hx ha).trans_eq hd_coe.symm)
    · exact ((ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.coe_le_coe.mpr (hd_half.trans hhalf_one))
        (NNReal.coe_le_coe.mpr hs's)).trans (by rw [ciSup_pos ⟨a, ha⟩, hd_coe])).trans le_self_add

private lemma dimH_prod_le_of_dimH_lt_of_hasBoxScaling {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {A : Set X} {B : Set Y} {s' s C t : ℝ≥0} (hs'A : dimH A < (s' : ℝ≥0∞)) (hs's : s' ≤ s)
    (hs : 0 < s) (hB : HasBoxScaling C t B) : dimH (A ×ˢ B) ≤ ((s + t : ℝ≥0) : ℝ≥0∞) := by
  borelize (X × Y); refine dimH_le_of_hausdorffMeasure_ne_top ?_
  let d : ℝ≥0 := s + t; have hd_nn : (0 : ℝ) ≤ (d : ℝ) := d.coe_nonneg
  let δ : ℕ → ℝ≥0 := fun k ↦ ((k + 1 : ℕ) : ℝ≥0)⁻¹
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
  have hδ_one : ∀ k, δ k ≤ 1 := fun k ↦ inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
  choose U hAU hdU hsumU using fun k : ℕ ↦
    exists_countable_cover_of_dimH_lt hs'A (half_pos (hδ_pos k)) (hδ_pos k)
  let I : ℕ → Type _ := fun k ↦ {n : ℕ // (U k n).Nonempty}
  choose a r hr_pos hr_one h2r_le hU_sub hr_pow using fun (k : ℕ) (m : I k) ↦
    exists_pos_radius_of_nonempty_ediam_le m.2 hs's hs (hδ_pos k) (hδ_one k) (hδ_pos k)
      (hdU k m.1) m.1
  have hcovB_fin : ∀ (k : ℕ) (m : I k), coveringNumber (r k m) B ≠ ⊤ := fun k m htop ↦
    (lt_of_le_of_lt (htop ▸ (hasBoxScaling_iff.mp hB).2 (hr_pos k m) (hr_one k m))
      ENNReal.coe_lt_top).false
  let F : ∀ k : ℕ, I k → Finset Y := fun k m ↦ (finite_minimalCover (ε := r k m) (A := B)).toFinset
  let ι : ℕ → Type _ := fun k ↦ Σ m : I k, {y : Y // y ∈ F k m}
  let V : ∀ k : ℕ, ι k → Set (X × Y) := fun k p ↦ closedBall (a k p.1, p.2.1) (r k p.1 : ℝ)
  have hrad_lim : Tendsto (fun k : ℕ ↦ (δ k : ℝ≥0∞)) atTop (𝓝 0) :=
    (show (fun k : ℕ ↦ (δ k : ℝ≥0∞)) = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ by ext k; simp [δ]) ▸
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hediam_V : ∀ k (p : ι k), ediam (V k p) ≤ (δ k : ℝ≥0∞) := fun k p ↦
    (ediam_closedBall_le_two_mul _ (r k p.1)).trans (by exact_mod_cast h2r_le k p.1)
  have hcov_AB : ∀ k, A ×ˢ B ⊆ ⋃ p : ι k, V k p := fun k ⟨x, y⟩ ⟨hxA, hyB⟩ ↦ by
    rcases mem_iUnion.mp (hAU k hxA) with ⟨n, hxn⟩; let m : I k := ⟨n, ⟨x, hxn⟩⟩
    rcases mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp
      (isCover_minimalCover (hcovB_fin k m)) hyB) with ⟨z, hz, hyz⟩
    refine mem_iUnion.mpr ⟨⟨m, ⟨z, (Set.Finite.mem_toFinset _).mpr hz⟩⟩, ?_⟩
    dsimp [V]; rw [← closedBall_prod_same]; exact ⟨hU_sub k m hxn, hyz⟩
  let K₀ : ℝ≥0∞ := ↑(C * (2 : ℝ≥0) ^ (d : ℝ))
  have hsum_le : ∀ k : ℕ, (∑' p : ι k, ediam (V k p) ^ (d : ℝ)) ≤ K₀ * (2 * (δ k : ℝ≥0∞)) := by
    intro k; rw [tsum_sigma']; simp_rw [tsum_fintype]
    let fterm : ℕ → ℝ≥0∞ := fun n ↦ K₀ *
      ((⨆ _ : (U k n).Nonempty, ediam (U k n) ^ (s' : ℝ)) + (δ k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1))
    have hinner : ∀ m : I k,
        (∑ y : {y : Y // y ∈ F k m}, ediam (V k ⟨m, y⟩) ^ (d : ℝ)) ≤ fterm m.1 := by
      intro m
      have hcard : ((F k m).card : ℝ≥0∞) ≤ ↑(C * (r k m)⁻¹ ^ (t : ℝ)) := by
        have henc : ((F k m).card : ℕ∞) = (minimalCover (r k m) B).encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        have hceq : ((F k m).card : ℝ≥0∞) = (coveringNumber (r k m) B : ℝ≥0∞) := by
          rw [← encard_minimalCover (hcovB_fin k m), ← henc]; simp
        exact hceq ▸ (hasBoxScaling_iff.mp hB).2 (hr_pos k m) (hr_one k m)
      have hV_le : ∀ y : {y : Y // y ∈ F k m},
          ediam (V k ⟨m, y⟩) ^ (d : ℝ) ≤ ((2 * r k m : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) := fun _ ↦
        ENNReal.rpow_le_rpow
          ((ediam_closedBall_le_two_mul _ (r k m)).trans_eq (by push_cast; rfl)) hd_nn
      have hcancel : (C * (r k m)⁻¹ ^ (t : ℝ)) * (2 * r k m) ^ (d : ℝ) =
          (C * (2 : ℝ≥0) ^ (d : ℝ)) * (r k m) ^ (s : ℝ) := by
        dsimp only [d]; rw [NNReal.mul_rpow, NNReal.coe_add, NNReal.rpow_add (hr_pos k m).ne',
          NNReal.inv_rpow]
        calc _ = (C * (2 : ℝ≥0) ^ ((s : ℝ) + (t : ℝ)) * (r k m) ^ (s : ℝ)) *
            (((r k m) ^ (t : ℝ))⁻¹ * (r k m) ^ (t : ℝ)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (NNReal.rpow_pos (hr_pos k m)).ne', mul_one]
      calc ∑ y : {y : Y // y ∈ F k m}, ediam (V k ⟨m, y⟩) ^ (d : ℝ)
          ≤ ((F k m).card : ℝ≥0∞) * ((2 * r k m : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) :=
            (Finset.sum_le_sum fun y _ ↦ hV_le y).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul])
        _ ≤ ↑(C * (r k m)⁻¹ ^ (t : ℝ)) * ↑((2 * r k m) ^ (d : ℝ)) := by
            rw [ENNReal.coe_rpow_of_nonneg _ hd_nn]; exact mul_le_mul_of_nonneg_right hcard zero_le
        _ = K₀ * ((r k m : ℝ≥0∞) ^ (s : ℝ)) := by
            rw [← ENNReal.coe_mul, hcancel, ENNReal.coe_mul,
              ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg]
        _ ≤ fterm m.1 := mul_le_mul_of_nonneg_left (hr_pow k m) zero_le
    have hgeom : (∑' n : ℕ, (δ k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) = (δ k : ℝ≥0∞) := by
      have h1 : ∀ n : ℕ, (δ k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) =
          ((δ k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦ by
        rw [div_eq_mul_inv, pow_succ', ENNReal.mul_inv (Or.inl two_ne_zero)
          (Or.inl ENNReal.ofNat_ne_top), ENNReal.inv_pow, mul_assoc]
      have hsub2 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        have h := ENNReal.sub_half ENNReal.one_ne_top; rw [one_div] at h; exact h
      simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_assoc, hsub2]
      rw [ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
        (ENNReal.inv_ne_top.mpr two_ne_zero), mul_one]
    calc (∑' m : I k, ∑ y : {y : Y // y ∈ F k m}, ediam (V k ⟨m, y⟩) ^ (d : ℝ))
        ≤ ∑' n : ℕ, fterm n := (_root_.tsum_le_tsum hinner).trans
            (_root_.tsum_comp_le_tsum_of_injective Subtype.val_injective fterm)
      _ = K₀ * ((∑' n : ℕ, ⨆ _ : (U k n).Nonempty, ediam (U k n) ^ (s' : ℝ)) +
            ∑' n : ℕ, (δ k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) := by
          simp_rw [fterm, ENNReal.tsum_mul_left, _root_.tsum_add]
      _ ≤ K₀ * (2 * (δ k : ℝ≥0∞)) := by
          rw [hgeom, two_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add (hsumU k).le le_rfl) zero_le
  have hlim_rhs : Tendsto (fun k : ℕ ↦ K₀ * (2 * (δ k : ℝ≥0∞))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ ↦ 2 * (δ k : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hrad_lim (Or.inr ENNReal.ofNat_ne_top)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top)
  exact ne_top_of_le_ne_top ENNReal.zero_ne_top <|
    (Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) (A ×ˢ B) _ hrad_lim V
      (Eventually.of_forall hediam_V) (Eventually.of_forall hcov_AB)).trans <|
      (liminf_le_liminf (Eventually.of_forall hsum_le)).trans_eq hlim_rhs.liminf_eq

/-- **Tricot's product inequality**: for any subsets $A \subseteq X$ and $B \subseteq Y$ of metric
spaces, $\dim_{\mathrm{H}}(A \times B) \le \dim_{\mathrm{H}}(A) + \overline{\dim}_{\mathrm{B}}(B)$.
-/
theorem dimH_prod_le_add_upperBoxDim {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (A : Set X) (B : Set Y) : dimH (A ×ˢ B) ≤ dimH A + upperBoxDim B := by
  by_cases htop : dimH A = ⊤ ∨ upperBoxDim B = ⊤
  · rcases htop with hA | hB; · simp [hA]
    · simp [hB]
  push Not at htop; let a₀ : ℝ≥0 := (dimH A).toNNReal; let b₀ : ℝ≥0 := (upperBoxDim B).toNNReal
  have ha₀ : (a₀ : ℝ≥0∞) = dimH A := ENNReal.coe_toNNReal htop.1
  have hb₀ : (b₀ : ℝ≥0∞) = upperBoxDim B := ENNReal.coe_toNNReal htop.2
  rw [← ha₀, ← hb₀, ← ENNReal.coe_add]; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s' : ℝ≥0 := a₀ + ε / 4; let s : ℝ≥0 := a₀ + ε / 2; let t : ℝ≥0 := b₀ + ε / 2
  have hs'A : dimH A < (s' : ℝ≥0∞) :=
    ha₀ ▸ ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right a₀ (div_pos hε (by norm_num)))
  have hs's : s' ≤ s := add_le_add le_rfl (div_le_div_of_nonneg_left zero_le two_pos (by norm_num))
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hε two_pos) le_add_self
  obtain ⟨t', ht't, _, hCB⟩ := exists_hasBoxScaling_of_upperBoxDim_lt
    (hb₀ ▸ ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right b₀ (half_pos hε)) : upperBoxDim B < t)
  have hst_eq : ((s + t : ℝ≥0) : ℝ≥0∞) = ((a₀ + b₀ : ℝ≥0) : ℝ≥0∞) + (ε : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; ext; dsimp [s, t]; ring
  exact (dimH_prod_le_of_dimH_lt_of_hasBoxScaling hs'A hs's hs_pos hCB).trans
    ((ENNReal.coe_le_coe.mpr (add_le_add le_rfl (ENNReal.coe_lt_coe.mp ht't).le)).trans_eq hst_eq)

/-- For any subset $A \subseteq X$ of a metric space and any $a, b \in \mathbb{R}$,
$\dim_{\mathrm{H}}(A \times [a, b]) \le \dim_{\mathrm{H}}(A) + 1$. -/
theorem dimH_prod_Icc_le {X : Type*} [MetricSpace X] (A : Set X) (a b : ℝ) :
    dimH (A ×ˢ Set.Icc a b) ≤ dimH A + 1 :=
  (dimH_prod_le_add_upperBoxDim A (Set.Icc a b)).trans <| add_le_add le_rfl <|
    (Metric.isBounded_Icc a b).upperBoxDim_le_assouadDim.trans
      ((assouadDim_mono (subset_univ _)).trans_eq assouadDim_univ_real)
end TricotProduct

/-! ### Homotheties and Constant-Preserving Assouad Homogeneity -/

section Homotheties
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map $T : E \to E$ on a real normed space is a homothety with scaling factor $c \in \mathbb{R}$
if $c > 0$ and there exists $v \in E$ such that $T(x) = c \cdot x + v$ for all $x \in E$. -/
def IsHomothetyWith (c : ℝ) (T : E → E) : Prop := 0 < c ∧ ∃ v : E, ∀ x : E, T x = c • x + v

/-- A map $T : E \to E$ on a real normed space is a homothety if it has scaling factor $c > 0$. -/
def IsHomothety (T : E → E) : Prop := ∃ c : ℝ, IsHomothetyWith c T

/-- Definitional unfolding of `Metric.IsHomothetyWith`. -/
theorem isHomothetyWith_def (c : ℝ) (T : E → E) :
    IsHomothetyWith c T = (0 < c ∧ ∃ v : E, ∀ x : E, T x = c • x + v) := rfl

@[simp, grind =] theorem isHomothetyWith_iff {c : ℝ} {T : E → E} :
    IsHomothetyWith c T ↔ 0 < c ∧ ∃ v : E, ∀ x : E, T x = c • x + v := Iff.rfl

/-- Definitional unfolding of `Metric.IsHomothety`. -/
theorem isHomothety_def (T : E → E) : IsHomothety T = ∃ c : ℝ, IsHomothetyWith c T := rfl

@[simp, grind =] theorem isHomothety_iff {T : E → E} :
    IsHomothety T ↔ ∃ c : ℝ, IsHomothetyWith c T := Iff.rfl

/-- The identity map on $E$ is a homothety with scaling factor $1$. -/
theorem IsHomothetyWith.id : IsHomothetyWith 1 (_root_.id : E → E) := ⟨zero_lt_one, 0, by simp⟩

/-- The identity map on $E$ is a homothety. -/
protected theorem IsHomothety.id : IsHomothety (_root_.id : E → E) := ⟨1, IsHomothetyWith.id⟩

/-- Composition of homotheties multiplies their scaling factors. -/
theorem IsHomothetyWith.comp {c₁ c₂ : ℝ} {T₁ T₂ : E → E} (h₁ : IsHomothetyWith c₁ T₁)
    (h₂ : IsHomothetyWith c₂ T₂) : IsHomothetyWith (c₁ * c₂) (T₁ ∘ T₂) := by
  rcases h₁ with ⟨hc₁, v₁, hv₁⟩; rcases h₂ with ⟨hc₂, v₂, hv₂⟩
  exact ⟨mul_pos hc₁ hc₂, c₁ • v₂ + v₁, fun x ↦ by
    simp only [Function.comp_apply, hv₁, hv₂, smul_add, mul_smul, add_assoc]⟩

/-- The composition of two homotheties is a homothety. -/
theorem IsHomothety.comp {T₁ T₂ : E → E} (h₁ : IsHomothety T₁) (h₂ : IsHomothety T₂) :
    IsHomothety (T₁ ∘ T₂) := let ⟨c₁, hc₁⟩ := h₁; let ⟨c₂, hc₂⟩ := h₂; ⟨c₁ * c₂, hc₁.comp hc₂⟩

/-- Every homothety with scaling factor $c$ admits a two-sided inverse homothety with factor
$c^{-1}$. -/
theorem IsHomothetyWith.exists_inv {c : ℝ} {T : E → E} (hT : IsHomothetyWith c T) :
    ∃ S : E → E, IsHomothetyWith c⁻¹ S ∧ Function.LeftInverse S T ∧ Function.RightInverse S T := by
  rcases hT with ⟨hc, v, hv⟩
  exact ⟨fun y ↦ c⁻¹ • y + -(c⁻¹ • v), ⟨inv_pos.mpr hc, -(c⁻¹ • v), fun _ ↦ rfl⟩,
    fun x ↦ by simp [hv x, smul_add, smul_smul, inv_mul_cancel₀ hc.ne'],
    fun y ↦ by simp [hv, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hc.ne']⟩

/-- Every homothety admits a two-sided inverse that is also a homothety. -/
theorem IsHomothety.exists_inv {T : E → E} (hT : IsHomothety T) :
    ∃ S : E → E, IsHomothety S ∧ Function.LeftInverse S T ∧ Function.RightInverse S T := by
  rcases hT with ⟨c, hTc⟩; obtain ⟨S, hSc, hL, hR⟩ := hTc.exists_inv; exact ⟨S, ⟨c⁻¹, hSc⟩, hL, hR⟩

/-- Every homothety with scaling factor $c$ scales all pairwise distances by $c$. -/
theorem IsHomothetyWith.dist_eq {c : ℝ} {T : E → E} (hT : IsHomothetyWith c T) (x y : E) :
    dist (T x) (T y) = c * dist x y := by
  rcases hT with ⟨hc, v, hv⟩; rw [hv x, hv y, dist_eq_norm, dist_eq_norm,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]

/-- A homothety with scaling factor $c$ is $(c^{-1}, c)$-bi-Lipschitz. -/
theorem IsHomothetyWith.biLipschitzWith {c : ℝ} {T : E → E} (hT : IsHomothetyWith c T) :
    BiLipschitzWith (Real.toNNReal c⁻¹) (Real.toNNReal c) T := by
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hT.1.le), Real.coe_toNNReal _ hT.1.le, hT.dist_eq x y,
    ← mul_assoc, inv_mul_cancel₀ hT.1.ne', one_mul]; exact ⟨le_rfl, le_rfl⟩

/-- Every homothety is continuous. -/
theorem IsHomothety.continuous {T : E → E} (hT : IsHomothety T) : Continuous T :=
  let ⟨_, hT⟩ := hT; (biLipschitzWith_iff.mp hT.biLipschitzWith).2.continuous

/-- Homotheties preserve Hausdorff dimension on all subsets $A \subseteq E$. -/
theorem IsHomothety.dimH_image {T : E → E} (hT : IsHomothety T) (A : Set E) :
    dimH (T '' A) = dimH A := by
  rcases hT with ⟨_, hT⟩; rcases biLipschitzWith_iff.mp hT.biLipschitzWith with ⟨hanti, hlip⟩
  exact le_antisymm (hlip.dimH_image_le A) (hanti.le_dimH_image A)

/-- Homotheties preserve Assouad dimension on all subsets $A \subseteq E$. -/
theorem IsHomothety.assouadDim_image {T : E → E} (hT : IsHomothety T) (A : Set E) :
    assouadDim (T '' A) = assouadDim A := let ⟨_, hT⟩ := hT
  ((biLipschitzOnWith_univ.mpr hT.biLipschitzWith).mono (subset_univ A)).assouadDim_image

/-- A homothety $T$ with scaling factor $c > 0$ preserves $(C, s)$-Assouad homogeneity with the
exact same prefactor $C$. -/
theorem IsHomothetyWith.isAssouadHomogeneous_image {c : ℝ} {C s : ℝ≥0} {A : Set E} {T : E → E}
    (hT : IsHomothetyWith c T) (hA : IsAssouadHomogeneous C s A) :
    IsAssouadHomogeneous C s (T '' A) := by
  let c₀ : ℝ≥0 := Real.toNNReal c; have hc₀_pos : 0 < c₀ := Real.toNNReal_pos.mpr hT.1
  have hc₀_coe : (c₀ : ℝ) = c := Real.coe_toNNReal c hT.1.le
  rw [isAssouadHomogeneous_iff] at hA ⊢; rintro _ ⟨x, hxA, rfl⟩ r R hr hrR
  let r' : ℝ≥0 := r / c₀; let R' : ℝ≥0 := R / c₀
  have hsub : T '' A ∩ closedBall (T x) R ⊆ T '' (A ∩ closedBall x R') := by
    rintro _ ⟨⟨a, haA, rfl⟩, hTa⟩; refine ⟨a, ⟨haA, ?_⟩, rfl⟩
    rw [mem_closedBall, NNReal.coe_div, hc₀_coe, le_div_iff₀' hT.1]
    rwa [mem_closedBall, hT.dist_eq] at hTa
  have hcov : externalCoveringNumber r (T '' A ∩ closedBall (T x) R) ≤
      externalCoveringNumber r' (A ∩ closedBall x R') := by
    refine (externalCoveringNumber_mono_set hsub).trans (le_iInf₂ fun D hD ↦ ?_)
    have hTD : IsCover r (T '' (A ∩ closedBall x R')) (T '' D) := by
      rw [isCover_iff_subset_iUnion_closedBall] at hD ⊢; rintro _ ⟨a, ha, rfl⟩
      rcases mem_iUnion₂.mp (hD ha) with ⟨d, hdD, had⟩
      refine mem_iUnion₂.mpr ⟨T d, mem_image_of_mem T hdD, ?_⟩
      rw [mem_closedBall, hT.dist_eq]; rw [mem_closedBall, NNReal.coe_div, hc₀_coe] at had
      exact (mul_le_mul_of_nonneg_left had hT.1.le).trans_eq (mul_div_cancel₀ _ hT.1.ne')
    exact hTD.externalCoveringNumber_le_encard.trans (encard_image_le T D)
  have hratio : R' / r' = R / r := by
    dsimp [R', r']; ext; push_cast; field_simp [(NNReal.coe_pos.mpr hc₀_pos).ne']
  exact (ENat.toENNReal_mono hcov).trans ((hA hxA (div_pos hr hc₀_pos)
    (div_le_div_of_nonneg_right hrR zero_le)).trans_eq (by rw [hratio]))

/-- Constant-preserving transfer of Assouad homogeneity along arbitrary homotheties: if $T$ is a
homothety and $A$ is $(C, s)$-Assouad homogeneous, then $T(A)$ is $(C, s)$-Assouad homogeneous. -/
theorem IsHomothety.isAssouadHomogeneous_image {C s : ℝ≥0} {A : Set E} {T : E → E}
    (hT : IsHomothety T) (hA : IsAssouadHomogeneous C s A) : IsAssouadHomogeneous C s (T '' A) :=
  let ⟨_, hT⟩ := hT; hT.isAssouadHomogeneous_image hA
end Homotheties

/-! ### Weak Tangents and Assouad Dimension Upper Bounds -/

section WeakTangents
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed subset $F \subseteq \overline{B}(0, 1)$ of a real normed space $E$ is a weak tangent of
a closed set $A \subseteq E$ if there exists a sequence of homotheties $(T_k)_{k \in \mathbb{N}}$ on
$E$ such that $T_k(A) \cap \overline{B}(0, 1)$ converges to $F$ in extended Hausdorff distance. -/
def IsWeakTangent (A F : Set E) : Prop :=
  IsClosed A ∧ IsClosed F ∧ F ⊆ closedBall (0 : E) 1 ∧ ∃ T : ℕ → E → E,
    (∀ k : ℕ, IsHomothety (T k)) ∧
      Tendsto (fun k : ℕ ↦ hausdorffEDist F (T k '' A ∩ closedBall (0 : E) 1)) atTop (𝓝 0)

/-- Definitional unfolding of `Metric.IsWeakTangent`. -/
theorem isWeakTangent_def (A F : Set E) :
    IsWeakTangent A F = (IsClosed A ∧ IsClosed F ∧ F ⊆ closedBall (0 : E) 1 ∧ ∃ T : ℕ → E → E,
      (∀ k : ℕ, IsHomothety (T k)) ∧
        Tendsto (fun k : ℕ ↦ hausdorffEDist F (T k '' A ∩ closedBall (0 : E) 1)) atTop (𝓝 0)) := rfl

@[simp, grind =] theorem isWeakTangent_iff {A F : Set E} :
    IsWeakTangent A F ↔ IsClosed A ∧ IsClosed F ∧ F ⊆ closedBall (0 : E) 1 ∧ ∃ T : ℕ → E → E,
      (∀ k : ℕ, IsHomothety (T k)) ∧
        Tendsto (fun k : ℕ ↦ hausdorffEDist F (T k '' A ∩ closedBall (0 : E) 1)) atTop (𝓝 0) :=
  Iff.rfl

/-- Every weak tangent $F$ is bounded because $F \subseteq \overline{B}(0, 1)$. -/
theorem IsWeakTangent.isBounded {A F : Set E} (h : IsWeakTangent A F) : Bornology.IsBounded F :=
  isBounded_closedBall.subset h.2.2.1

/-- In a proper normed space, every weak tangent $F$ is compact. -/
theorem IsWeakTangent.isCompact [ProperSpace E] {A F : Set E} (h : IsWeakTangent A F) :
    IsCompact F := (isCompact_closedBall (0 : E) 1).of_isClosed_subset h.2.1 h.2.2.1

private lemma dist_lt_of_edist_lt_coe {X : Type*} [PseudoMetricSpace X] {x y : X} {c : ℝ≥0}
    (hc : 0 < c) (h : edist x y < (c : ℝ≥0∞)) : dist x y < (c : ℝ) := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
  exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hc)).mp h

/-- Quantitative Assouad homogeneity of weak tangents: if $F$ is a weak tangent of $A$ and $A$ is
$(C, s)$-Assouad homogeneous, then $F$ is $(4^s C, s)$-Assouad homogeneous. -/
theorem IsWeakTangent.isAssouadHomogeneous {C s : ℝ≥0} {A F : Set E} (h : IsWeakTangent A F)
    (hA : IsAssouadHomogeneous C s A) : IsAssouadHomogeneous (4 ^ (s : ℝ) * C) s F := by
  rcases h with ⟨-, -, -, T, hT, hlim⟩; rw [isAssouadHomogeneous_iff]; intro x hxF r R hr hrR
  have hr_pos : (0 : ℝ) < r := hr; have hr4 : 0 < r / 4 := div_pos hr (by norm_num : (0 : ℝ≥0) < 4)
  let E_seq : ℕ → Set E := fun k ↦ T k '' A ∩ closedBall (0 : E) 1
  have hEk : ∀ k : ℕ, IsAssouadHomogeneous C s (E_seq k) := fun k ↦
    ((hT k).isAssouadHomogeneous_image hA).mono_set inter_subset_left
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hr4))).exists
  obtain ⟨xk, hxk, hdist_xk⟩ := exists_edist_lt_of_hausdorffEDist_lt hxF hk
  have hxxk : dist x xk < (r : ℝ) / 4 := by
    simpa [NNReal.coe_div] using dist_lt_of_edist_lt_coe hr4 hdist_xk
  have hcov : externalCoveringNumber r (F ∩ closedBall x R) ≤
      externalCoveringNumber (r / 2) (E_seq k ∩ closedBall xk (2 * R : ℝ≥0)) := by
    refine le_iInf₂ fun D hD ↦ ?_
    have hF_cov : IsCover r (F ∩ closedBall x R) D := by
      rw [isCover_iff_subset_iUnion_closedBall] at hD ⊢; rintro z ⟨hzF, hzR⟩
      obtain ⟨zk, hzk, hdist_zk⟩ := exists_edist_lt_of_hausdorffEDist_lt hzF hk
      have hzzk : dist z zk < (r : ℝ) / 4 := by
        simpa [NNReal.coe_div] using dist_lt_of_edist_lt_coe hr4 hdist_zk
      have hzk_ball : zk ∈ closedBall xk (2 * R : ℝ≥0) := by
        rw [mem_closedBall, NNReal.coe_mul, NNReal.coe_ofNat]; rw [mem_closedBall] at hzR
        have htri := dist_triangle4 zk z x xk; rw [dist_comm zk z] at htri
        linarith [NNReal.coe_le_coe.mpr hrR]
      rcases mem_iUnion₂.mp (hD ⟨hzk, hzk_ball⟩) with ⟨d, hdD, hzk_d⟩
      refine mem_iUnion₂.mpr ⟨d, hdD, ?_⟩; rw [mem_closedBall] at hzk_d ⊢
      rw [NNReal.coe_div, NNReal.coe_ofNat] at hzk_d; linarith [dist_triangle z zk d]
    exact hF_cov.externalCoveringNumber_le_encard
  have hr2_le : r / 2 ≤ 2 * R := (NNReal.half_le_self r).trans
    (hrR.trans ((one_mul R).symm.trans_le (mul_le_mul_of_nonneg_right one_le_two zero_le)))
  have hscale : C * ((2 * R) / (r / 2)) ^ (s : ℝ) = (4 ^ (s : ℝ) * C) * (R / r) ^ (s : ℝ) := by
    have hdiv : (2 * R) / (r / 2) = 4 * (R / r) := by ext; push_cast; ring
    rw [hdiv, NNReal.mul_rpow]; ring
  exact (ENat.toENNReal_mono hcov).trans ((isAssouadHomogeneous_iff.mp (hEk k) hxk (half_pos hr)
    hr2_le).trans_eq (congrArg ENNReal.ofNNReal hscale))

/-- The Assouad dimension of any weak tangent $F$ of $A$ satisfies $\dim_{\mathrm{A}}(F) \le
\dim_{\mathrm{A}}(A)$. -/
theorem IsWeakTangent.assouadDim_le {A F : Set E} (h : IsWeakTangent A F) :
    assouadDim F ≤ assouadDim A :=
  le_iInf₂ fun _ ⟨_, hC⟩ ↦ assouadDim_le_of_isAssouadHomogeneous (h.isAssouadHomogeneous hC)

/-- The Hausdorff dimension of any weak tangent $F$ of $A$ satisfies $\dim_{\mathrm{H}}(F) \le
\dim_{\mathrm{A}}(A)$. -/
theorem IsWeakTangent.dimH_le_assouadDim {A F : Set E} (h : IsWeakTangent A F) :
    dimH F ≤ assouadDim A :=
  (dimH_le_lowerBoxDim F).trans <| (lowerBoxDim_le_upperBoxDim F).trans <|
    h.isBounded.upperBoxDim_le_assouadDim.trans h.assouadDim_le
end WeakTangents

/-! ### Weak Tangent Variational Principle on Finite-Dimensional Spaces -/

section VariationalPrinciple

/-- Every finite-dimensional real normed space is a metric doubling space. -/
theorem isDoubling_of_finiteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsDoubling E :=
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  (biLipschitzWith_iff.mpr ⟨e.antilipschitzWith, e.lipschitzWith⟩).isDoubling

/-- Every nonempty compact subset $K$ of a real normed space admits a nonempty weak tangent
homothetic to $K$, hence having the same Hausdorff dimension as $K$. -/
theorem exists_isWeakTangent_dimH_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ F : Set E, F.Nonempty ∧ IsWeakTangent K F ∧ dimH F = dimH K := by
  rcases hne with ⟨x₀, hx₀⟩; let c : ℝ := (diam K + 1)⁻¹
  have hd_pos : 0 < diam K + 1 := by linarith [diam_nonneg (s := K)]
  let T : E → E := fun x ↦ c • x + -(c • x₀)
  have hT_with : IsHomothetyWith c T := ⟨inv_pos.mpr hd_pos, -(c • x₀), fun _ ↦ rfl⟩
  have hT : IsHomothety T := ⟨c, hT_with⟩
  have hF_sub : T '' K ⊆ closedBall (0 : E) 1 := by
    rintro _ ⟨x, hxK, rfl⟩; have hTx₀ : T x₀ = 0 := by simp [T]
    rw [mem_closedBall, ← hTx₀, hT_with.dist_eq]; dsimp [c]; rw [inv_mul_le_iff₀ hd_pos, mul_one]
    linarith [dist_le_diam_of_mem hK.isBounded hxK hx₀]
  refine ⟨T '' K, ⟨T x₀, mem_image_of_mem T hx₀⟩,
    ⟨hK.isClosed, (hK.image hT.continuous).isClosed, hF_sub, fun _ ↦ T, fun _ ↦ hT, ?_⟩,
    hT.dimH_image K⟩
  simp only [inter_eq_left.mpr hF_sub, hausdorffEDist_self, tendsto_const_nhds]

section PseudoMetricHelpers
variable {X : Type*} [PseudoMetricSpace X]
private lemma externalCoveringNumber_ne_top_and_toNat_le {C s : ℝ≥0} {K : Set X}
    (hK_hom : IsAssouadHomogeneous C s K) {x : X} (hx : x ∈ K) {r R : ℝ≥0} (hr : 0 < r)
    (hrR : r ≤ R) : externalCoveringNumber r (K ∩ closedBall x R) ≠ ⊤ ∧
      ((externalCoveringNumber r (K ∩ closedBall x R)).toNat : ℝ) ≤
        (C : ℝ) * (((R / r : ℝ≥0) : ℝ) ^ (s : ℝ)) := by
  have hcov := isAssouadHomogeneous_iff.mp hK_hom hx hr hrR
  have hfin : externalCoveringNumber r (K ∩ closedBall x R) ≠ ⊤ := fun htop ↦
    (lt_of_le_of_lt (htop ▸ hcov) ENNReal.coe_lt_top).false
  rw [← ENat.natCast_toNat hfin, ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at hcov
  exact ⟨hfin, by exact_mod_cast hcov⟩

private lemma externalCoveringNumber_le_mul_two_mul {M : ℕ} (hM : IsDoublingWith M X)
    (hM_pos : 0 < M) (S : Set X) {r : ℝ≥0} (hr : 0 < r) :
    externalCoveringNumber r S ≤ (M : ℕ∞) * externalCoveringNumber (2 * r) S := by
  by_cases htop : externalCoveringNumber (2 * r) S = ⊤
  · rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr hM_pos.ne')]; exact le_top
  classical
  have hlt : (⨅ (D : Set X) (_ : IsCover (2 * r) S D), D.encard) <
      externalCoveringNumber (2 * r) S + 1 := (ENat.lt_add_one_iff htop).mpr le_rfl
  simp only [iInf_lt_iff, exists_prop] at hlt; obtain ⟨D, hD_cov, hD_lt⟩ := hlt
  have hD_le : D.encard ≤ externalCoveringNumber (2 * r) S := Order.le_of_lt_add_one hD_lt
  have hD_fin : D.Finite := Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top htop hD_le)
  choose t ht_card ht_cov using
    fun y : X ↦ isDoublingWith_iff.mp hM y (by positivity : (0 : ℝ) < 2 * (r : ℝ))
  let U : Finset X := hD_fin.toFinset.biUnion t
  have hU_cov : IsCover r S (U : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
    intro z hz; rcases mem_iUnion₂.mp (hD_cov hz) with ⟨y, hyD, hzy⟩
    rw [NNReal.coe_mul, NNReal.coe_ofNat] at hzy
    rcases mem_iUnion₂.mp (ht_cov y hzy) with ⟨w, hw_t, hzw⟩
    rw [show 2 * (r : ℝ) / 2 = (r : ℝ) by ring] at hzw
    exact mem_iUnion₂.mpr
      ⟨w, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hD_fin.mem_toFinset.mpr hyD, hw_t⟩), hzw⟩
  have hcard : U.card ≤ M * hD_fin.toFinset.card :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun y _ ↦ ht_card y).trans_eq <| by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc externalCoveringNumber r S ≤ (U.card : ℕ∞) :=
        hU_cov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard U)
    _ ≤ (M : ℕ∞) * D.encard := (Nat.cast_le.mpr hcard).trans_eq
        (by rw [Nat.cast_mul, hD_fin.encard_eq_coe_toFinset_card])
    _ ≤ (M : ℕ∞) * externalCoveringNumber (2 * r) S := mul_le_mul_of_nonneg_left hD_le zero_le

private noncomputable abbrev rpowRatio (R r β : ℝ≥0) : ℝ := ((R / r : ℝ≥0) : ℝ) ^ (β : ℝ)

private def scaleRatios (K : Set X) (β : ℝ≥0) (m : ℕ) : Set ℝ :=
  {q : ℝ | ∃ x ∈ K, ∃ r R : ℝ≥0, 0 < r ∧ r ≤ R ∧ R / r ≤ (2 : ℝ≥0) ^ m ∧
    q = ((externalCoveringNumber r (K ∩ closedBall x R)).toNat : ℝ) / rpowRatio R r β}

private noncomputable def maxScaleRatio (K : Set X) (β : ℝ≥0) (m : ℕ) : ℝ :=
  sSup (scaleRatios K β m)

private lemma maxScaleRatio_props {M₀ : ℕ} {s₀ β : ℝ≥0} {K : Set X} (hne : K.Nonempty)
    (hK_hom : IsAssouadHomogeneous M₀ s₀ K) (hβ_lt : (β : ℝ≥0∞) < assouadDim K) :
    (∀ m : ℕ, 1 ≤ maxScaleRatio K β m) ∧
    (∀ m : ℕ, ∀ x ∈ K, ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R → R / r ≤ (2 : ℝ≥0) ^ m →
      ((externalCoveringNumber r (K ∩ closedBall x R)).toNat : ℝ) ≤
        maxScaleRatio K β m * rpowRatio R r β) ∧
    (∀ B : ℝ, ∃ m : ℕ, B < maxScaleRatio K β m ∧ ∃ x ∈ K, ∃ r R : ℝ≥0, 0 < r ∧ r ≤ R ∧
      R / r ≤ (2 : ℝ≥0) ^ m ∧ (maxScaleRatio K β m / 2) * rpowRatio R r β ≤
        ((externalCoveringNumber r (K ∩ closedBall x R)).toNat : ℝ)) := by
  have hbdd : ∀ m : ℕ, BddAbove (scaleRatios K β m) := fun m ↦ by
    refine ⟨(M₀ : ℝ) * (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (s₀ : ℝ), ?_⟩
    rintro q ⟨x, hxK, r, R, hr, hrR, hRr_m, rfl⟩
    have hnum : ((externalCoveringNumber r (K ∩ closedBall x R)).toNat : ℝ) ≤
        (M₀ : ℝ) * (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (s₀ : ℝ) := by
      have h1 := (externalCoveringNumber_ne_top_and_toNat_le hK_hom hxK hr hrR).2
      rw [NNReal.coe_natCast] at h1; exact h1.trans (by gcongr)
    have hden : (1 : ℝ) ≤ rpowRatio R r β :=
      Real.one_le_rpow ((one_le_div (NNReal.coe_pos.mpr hr)).mpr (NNReal.coe_le_coe.mpr hrR))
        β.coe_nonneg
    exact (div_le_self (Nat.cast_nonneg _) hden).trans hnum
  have h1_pow : ∀ m : ℕ, (1 : ℝ≥0) / 1 ≤ (2 : ℝ≥0) ^ m := fun m ↦ by
    simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0) ≤ 2) (n := m)
  have h1_le : ∀ m : ℕ, 1 ≤ maxScaleRatio K β m := fun m ↦ by
    rcases hne with ⟨x₀, hx₀⟩
    have hpos : 1 ≤ externalCoveringNumber 1 (K ∩ closedBall x₀ ((1 : ℝ≥0) : ℝ)) :=
      Order.one_le_iff_pos.mpr (externalCoveringNumber_pos_iff.mpr
        ⟨x₀, hx₀, mem_closedBall_self zero_le_one⟩)
    rw [← ENat.natCast_toNat
      (externalCoveringNumber_ne_top_and_toNat_le hK_hom hx₀ zero_lt_one le_rfl).1] at hpos
    let q₀ : ℝ := ((externalCoveringNumber 1 (K ∩ closedBall x₀ ((1 : ℝ≥0) : ℝ))).toNat : ℝ) /
      rpowRatio 1 1 β
    have hq₀_ge : (1 : ℝ) ≤ q₀ := by
      dsimp [q₀, rpowRatio]; simp only [div_self one_ne_zero, Real.one_rpow, div_one]
      exact_mod_cast Nat.cast_le.mp hpos
    exact hq₀_ge.trans (le_csSup (hbdd m) ⟨x₀, hx₀, 1, 1, zero_lt_one, le_rfl, h1_pow m, rfl⟩)
  have hpt : ∀ m : ℕ, ∀ x ∈ K, ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R → R / r ≤ (2 : ℝ≥0) ^ m →
      ((externalCoveringNumber r (K ∩ closedBall x R)).toNat : ℝ) ≤
        maxScaleRatio K β m * rpowRatio R r β := fun m x hxK r R hr hrR hRr_m ↦
    (div_le_iff₀ (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (div_pos (hr.trans_le hrR) hr)) _)).mp
      (le_csSup (hbdd m) ⟨x, hxK, r, R, hr, hrR, hRr_m, rfl⟩)
  have hunbdd : ∀ B : ℝ, ∃ m : ℕ, B < maxScaleRatio K β m := fun B ↦ by
    by_contra! hle
    have hhom : IsAssouadHomogeneous (Real.toNNReal (max B 1)) β K := by
      rw [isAssouadHomogeneous_iff]; intro x hxK r R hr hrR
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((R / r : ℝ≥0) : ℝ) one_lt_two
      have hRr_m : R / r ≤ (2 : ℝ≥0) ^ m := by exact_mod_cast hm.le
      rw [← ENat.natCast_toNat (externalCoveringNumber_ne_top_and_toNat_le hK_hom hxK hr hrR).1,
        ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast; rw [Real.coe_toNNReal _ (zero_le_one.trans (le_max_right B 1))]
      exact (hpt m x hxK hr hrR hRr_m).trans
        (mul_le_mul_of_nonneg_right ((hle m).trans (le_max_left B 1)) (by positivity))
    exact hβ_lt.not_ge (assouadDim_le_of_isAssouadHomogeneous hhom)
  refine ⟨h1_le, hpt, fun B ↦ ?_⟩; obtain ⟨m, hm⟩ := hunbdd B; rcases hne with ⟨x₀, hx₀⟩
  have hne_sr : (scaleRatios K β m).Nonempty :=
    ⟨_, ⟨x₀, hx₀, 1, 1, zero_lt_one, le_rfl, h1_pow m, rfl⟩⟩
  obtain ⟨q, ⟨x, hxK, r, R, hr, hrR, hRr_m, rfl⟩, hq_gt⟩ :=
    exists_lt_of_lt_csSup hne_sr (half_lt_self (zero_lt_one.trans_le (h1_le m)))
  exact ⟨m, hm, x, hxK, r, R, hr, hrR, hRr_m, ((lt_div_iff₀
    (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (div_pos (hr.trans_le hrR) hr)) _)).mp hq_gt).le⟩

private lemma card_filter_maximalSeparatedSet_le {M₀ m : ℕ} {s₀ β r R ρ : ℝ≥0} {Q : ℝ} {K : Set X}
    (hQ_pos : 0 < Q) (hK_hom : IsAssouadHomogeneous M₀ s₀ K)
    (hQ_pt : ∀ z ∈ K, ∀ ⦃r' R' : ℝ≥0⦄, 0 < r' → r' ≤ R' → R' / r' ≤ (2 : ℝ≥0) ^ m →
      ((externalCoveringNumber r' (K ∩ closedBall z R')).toNat : ℝ) ≤ Q * rpowRatio R' r' β)
    (hr : 0 < r) (hRr_m : R / r ≤ (2 : ℝ≥0) ^ m) (hr_ρ : r ≤ ρ) (h2ρ_R : 2 * ρ ≤ R)
    {S : Set X} (hS_sub : S ⊆ K) (hS_sep : IsSeparated (2 * r) S) (hS_fin : S.Finite) (z : X)
    [DecidablePred (· ∈ closedBall z (ρ : ℝ))] :
    ((hS_fin.toFinset.filter (· ∈ closedBall z (ρ : ℝ))).card : ℝ) ≤
      Q * rpowRatio (2 * ρ) r β := by
  rcases (hS_fin.toFinset.filter (· ∈ closedBall z (ρ : ℝ))).eq_empty_or_nonempty with
    hemp | ⟨z₀, hz₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨hz₀_FS, hz₀_b⟩ := Finset.mem_filter.mp hz₀
    have hz₀_K : z₀ ∈ K := hS_sub (hS_fin.mem_toFinset.mp hz₀_FS)
    let A_sub : Set X := ((hS_fin.toFinset.filter (· ∈ closedBall z (ρ : ℝ)) : Finset X) : Set X)
    have hA_S : A_sub ⊆ S := fun u hu ↦
      hS_fin.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hA_KR : A_sub ⊆ K ∩ closedBall z₀ ((2 * ρ : ℝ≥0) : ℝ) := fun u hu ↦ by
      refine ⟨hS_sub (hA_S hu), ?_⟩; rw [mem_closedBall, NNReal.coe_mul, NNReal.coe_ofNat]
      have hu_z := mem_closedBall.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hz₀_z := mem_closedBall.mp hz₀_b
      rw [dist_comm z₀ z] at hz₀_z; linarith [dist_triangle u z z₀]
    have hA_enc : A_sub.encard ≤ externalCoveringNumber r (K ∩ closedBall z₀ ((2 * ρ : ℝ≥0) : ℝ)) :=
      ((hS_sep.subset hA_S).encard_le_packingNumber hA_KR).trans
        (packingNumber_two_mul_le_externalCoveringNumber r _)
    have hr_2ρ : r ≤ 2 * ρ :=
      hr_ρ.trans (by simpa using mul_le_mul_of_nonneg_right one_le_two (zero_le : 0 ≤ ρ))
    have h2ρ_m : (2 * ρ) / r ≤ (2 : ℝ≥0) ^ m :=
      (div_le_div_of_nonneg_right h2ρ_R zero_le).trans hRr_m
    rw [Set.encard_coe_eq_coe_finsetCard, ← ENat.natCast_toNat
      (externalCoveringNumber_ne_top_and_toNat_le hK_hom hz₀_K hr hr_2ρ).1, Nat.cast_le] at hA_enc
    exact (Nat.cast_le.mpr hA_enc).trans (hQ_pt z₀ hz₀_K hr hr_2ρ h2ρ_m)
end PseudoMetricHelpers
section NormedHelpers
private lemma finset_sum_measure_apply {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (f : ι → Measure Ω) (A : Set Ω) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma exists_rescaled_net_probabilityMeasure [CompactSpace ↥(closedBall (0 : E) 1)]
    [MeasurableSpace ↥(closedBall (0 : E) 1)] [BorelSpace ↥(closedBall (0 : E) 1)]
    {M₀ : ℕ} (hDoub : IsDoublingWith M₀ E) (hM₀ : 2 ≤ M₀)
    {s₀ β : ℝ≥0} {K : Set E} (hK : IsCompact K) (hK_hom : IsAssouadHomogeneous M₀ s₀ K)
    (m : ℕ) {Q : ℝ} (hQ_pos : 0 < Q)
    (hQ_pt : ∀ z ∈ K, ∀ ⦃r' R' : ℝ≥0⦄, 0 < r' → r' ≤ R' → R' / r' ≤ (2 : ℝ≥0) ^ m →
      ((externalCoveringNumber r' (K ∩ closedBall z R')).toNat : ℝ) ≤ Q * rpowRatio R' r' β)
    {x : E} (hxK : x ∈ K) {r R : ℝ≥0} (hr : 0 < r) (hrR : r ≤ R) (hRr_m : R / r ≤ (2 : ℝ≥0) ^ m)
    (hlow : (Q / 2) * rpowRatio R r β ≤
      ((externalCoveringNumber r (K ∩ closedBall x R)).toNat : ℝ)) :
    let B₁ : Set E := closedBall (0 : E) 1
    ∃ (T : E → E) (L : NonemptyCompacts ↥B₁) (μ : ProbabilityMeasure ↥B₁),
      IsHomothety T ∧ Subtype.val '' (L : Set ↥B₁) = T '' K ∩ B₁ ∧
      (μ : Measure ↥B₁) (L : Set ↥B₁) = 1 ∧
      ∀ (w : ↥B₁) {τ : ℝ}, (r : ℝ) / (2 * (R : ℝ)) ≤ τ → τ ≤ 1 / 4 →
        (μ : Measure ↥B₁) (closedBall w τ) ≤
          ENNReal.ofReal ((2 * (M₀ : ℝ) * (4 : ℝ) ^ (β : ℝ)) * τ ^ (β : ℝ)) := by
  classical
  intro B₁; have hR_pos : 0 < R := hr.trans_le hrR
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  let c : ℝ := (2 * (R : ℝ))⁻¹; let T : E → E := fun y ↦ c • y + -(c • x)
  have hT_with : IsHomothetyWith c T := ⟨inv_pos.mpr h2R_pos, -(c • x), fun _ ↦ rfl⟩
  have hT : IsHomothety T := ⟨c, hT_with⟩; have hTx : T x = 0 := by simp [T]
  have hL_cpt : IsCompact (Subtype.val ⁻¹' (T '' K) : Set ↥B₁) :=
    ((hK.image hT.continuous).isClosed.preimage continuous_subtype_val).isCompact
  have hL_ne : (Subtype.val ⁻¹' (T '' K) : Set ↥B₁).Nonempty :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩,
      by rw [mem_preimage, Subtype.coe_mk, ← hTx]; exact mem_image_of_mem T hxK⟩
  let L : NonemptyCompacts ↥B₁ := ⟨⟨Subtype.val ⁻¹' (T '' K), hL_cpt⟩, hL_ne⟩
  have hL_img : Subtype.val '' (L : Set ↥B₁) = T '' K ∩ B₁ := by
    change Subtype.val '' (Subtype.val ⁻¹' (T '' K)) = T '' K ∩ B₁
    rw [Subtype.image_preimage_coe, inter_comm]
  have hfin_x := (externalCoveringNumber_ne_top_and_toNat_le hK_hom hxK hr hrR).1
  have hpack_fin : packingNumber (2 * r) (K ∩ closedBall x R) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_x (packingNumber_two_mul_le_externalCoveringNumber r _)
  let S : Set E := maximalSeparatedSet (2 * r) (K ∩ closedBall x R)
  have hS_sub : S ⊆ K ∩ closedBall x R := maximalSeparatedSet_subset
  have hS_enc : S.encard = packingNumber (2 * r) (K ∩ closedBall x R) :=
    encard_maximalSeparatedSet hpack_fin
  have hS_fin : S.Finite := Set.encard_ne_top_iff.mp (hS_enc ▸ hpack_fin)
  let FS : Finset E := hS_fin.toFinset
  have hFS_enc : (FS.card : ℕ∞) = S.encard := hS_fin.encard_eq_coe_toFinset_card.symm
  have hFS_pos : 0 < FS.card := by
    have hp : 0 < packingNumber (2 * r) (K ∩ closedBall x R) :=
      packingNumber_pos_iff.mpr ⟨x, hxK, mem_closedBall_self R.coe_nonneg⟩
    rwa [← hS_enc, ← hFS_enc, Nat.cast_pos] at hp
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_two hM₀
  have hFS_lower : (Q / (2 * (M₀ : ℝ))) * rpowRatio R r β ≤ (FS.card : ℝ) := by
    have hext_le : externalCoveringNumber r (K ∩ closedBall x R) ≤ (M₀ : ℕ∞) * (FS.card : ℕ∞) :=
      (externalCoveringNumber_le_mul_two_mul hDoub hM₀_pos _ hr).trans <|
        mul_le_mul_of_nonneg_left ((externalCoveringNumber_le_coveringNumber _ _).trans
          ((coveringNumber_le_packingNumber _ _).trans_eq (hS_enc.symm.trans hFS_enc.symm))) zero_le
    rw [← ENat.natCast_toNat hfin_x, ← Nat.cast_mul, Nat.cast_le] at hext_le
    have h1 := hlow.trans (by exact_mod_cast hext_le : _ ≤ (M₀ : ℝ) * (FS.card : ℝ))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M₀)]
    linarith [(div_le_iff₀ (two_pos : (0 : ℝ) < 2)).mp (by simpa [div_mul_eq_mul_div] using h1)]
  have hTy_B₁ : ∀ y ∈ FS, T y ∈ B₁ := fun y hy ↦ by
    have hyR : dist y x ≤ R := mem_closedBall.mp (hS_sub (hS_fin.mem_toFinset.mp hy)).2
    rw [mem_closedBall, ← hTx, hT_with.dist_eq]; dsimp [c]; rw [inv_mul_le_iff₀ h2R_pos, mul_one]
    linarith [R.coe_nonneg]
  let g : {y : E // y ∈ FS} → ↥B₁ := fun y ↦ ⟨T y.1, hTy_B₁ y.1 y.2⟩
  let ν : Measure ↥B₁ := ((FS.card : ℝ≥0∞)⁻¹) • ∑ y : {y : E // y ∈ FS}, Measure.dirac (g y)
  have hc_ne0 : (FS.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hFS_pos.ne'
  have hc_top : (FS.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top FS.card
  have hν_apply : ∀ {A : Set ↥B₁}, MeasurableSet A →
      ν A = (FS.card : ℝ≥0∞)⁻¹ * ∑ y : {y : E // y ∈ FS}, A.indicator 1 (g y) := fun {A} hA ↦ by
    dsimp [ν]; rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
    simp_rw [Measure.dirac_apply' _ hA]
  let μ : ProbabilityMeasure ↥B₁ := ⟨ν, ⟨by
    rw [hν_apply MeasurableSet.univ]; simp [ENNReal.inv_mul_cancel hc_ne0 hc_top]⟩⟩
  have hμ_L : (μ : Measure ↥B₁) (L : Set ↥B₁) = 1 := by
    change ν (L : Set ↥B₁) = 1; rw [hν_apply L.isCompact.isClosed.measurableSet]
    have hsum : (∑ y : {y : E // y ∈ FS}, (L : Set ↥B₁).indicator 1 (g y)) = (FS.card : ℝ≥0∞) :=
      (Finset.sum_congr rfl fun y _ ↦ indicator_of_mem
        (mem_image_of_mem T (hS_sub (hS_fin.mem_toFinset.mp y.2)).1) 1).trans (by simp)
    rw [hsum, ENNReal.inv_mul_cancel hc_ne0 hc_top]
  refine ⟨T, L, μ, hT, hL_img, hμ_L, fun w {τ} hτ_lo hτ_hi ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le (div_pos (NNReal.coe_pos.mpr hr) h2R_pos) hτ_lo
  let ρ : ℝ≥0 := Real.toNNReal (2 * (R : ℝ) * τ)
  have hρ_coe : (ρ : ℝ) = 2 * (R : ℝ) * τ := Real.coe_toNNReal _ (by positivity)
  have hr_le_ρ : r ≤ ρ := NNReal.coe_le_coe.mp (hρ_coe ▸ (div_le_iff₀' h2R_pos).mp hτ_lo)
  have h2ρ_le_R : 2 * ρ ≤ R := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat, hρ_coe]
    nlinarith [NNReal.coe_pos.mpr hR_pos]
  let z : E := x + (2 * (R : ℝ)) • (w : E)
  have hg_iff : ∀ y : {y : E // y ∈ FS}, g y ∈ closedBall w τ ↔ y.1 ∈ closedBall z (ρ : ℝ) :=
    fun y ↦ by
      change dist (T y.1) (w : E) ≤ τ ↔ dist y.1 z ≤ (ρ : ℝ)
      have hTw : T z = (w : E) := by
        dsimp [T, z, c]; rw [smul_add, smul_smul, inv_mul_cancel₀ h2R_pos.ne', one_smul,
          add_comm (c • x), add_assoc, add_neg_cancel, add_zero]
      rw [← hTw, hT_with.dist_eq, hρ_coe]; dsimp [c]; rw [inv_mul_le_iff₀ h2R_pos]
  have hsum_f : (∑ y : {y : E // y ∈ FS}, (closedBall w τ).indicator (1 : ↥B₁ → ℝ≥0∞) (g y)) =
      (((FS.filter (· ∈ closedBall z (ρ : ℝ))).card : ℕ) : ℝ≥0∞) := by
    have h1 : ∀ y : {y : E // y ∈ FS}, (closedBall w τ).indicator (1 : ↥B₁ → ℝ≥0∞) (g y) =
        if y.1 ∈ closedBall z (ρ : ℝ) then 1 else 0 := fun y ↦ by
      split_ifs with hy
      · exact indicator_of_mem ((hg_iff y).mpr hy) 1
      · exact indicator_of_notMem (mt (hg_iff y).mp hy) 1
    simp_rw [h1]; exact (Finset.sum_coe_sort FS (fun u ↦
      if u ∈ closedBall z (ρ : ℝ) then (1 : ℝ≥0∞) else 0)).trans (by simp [Finset.sum_boole])
  have hsc : rpowRatio (2 * ρ) r β = (4 : ℝ) ^ (β : ℝ) * rpowRatio R r β * τ ^ (β : ℝ) := by
    dsimp only [rpowRatio]
    have h1 : (((2 * ρ) / r : ℝ≥0) : ℝ) = 4 * ((R / r : ℝ≥0) : ℝ) * τ := by
      push_cast; rw [hρ_coe]; ring
    rw [h1, Real.mul_rpow (by positivity) hτ_pos.le,
      Real.mul_rpow (by norm_num) (NNReal.coe_nonneg _)]
  have hflt : ((FS.filter (· ∈ closedBall z (ρ : ℝ))).card : ℝ) ≤
      Q * (4 : ℝ) ^ (β : ℝ) * rpowRatio R r β * τ ^ (β : ℝ) :=
    (card_filter_maximalSeparatedSet_le hQ_pos hK_hom hQ_pt hr hRr_m hr_le_ρ h2ρ_le_R
      (hS_sub.trans inter_subset_left) isSeparated_maximalSeparatedSet hS_fin z).trans_eq
      (by rw [hsc]; ring)
  have hdiv : ((FS.filter (· ∈ closedBall z (ρ : ℝ))).card : ℝ) / (FS.card : ℝ) ≤
      (2 * (M₀ : ℝ) * (4 : ℝ) ^ (β : ℝ)) * τ ^ (β : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hFS_pos)]
    exact (hflt.trans_eq (by field_simp [(Nat.cast_pos.mpr hM₀_pos : (0 : ℝ) < M₀).ne'])).trans
      (mul_le_mul_of_nonneg_left hFS_lower (by positivity))
  change ν (closedBall w τ) ≤ _; rw [hν_apply isClosed_closedBall.measurableSet, hsum_f]
  have hν_eq : (FS.card : ℝ≥0∞)⁻¹ * (((FS.filter (· ∈ closedBall z (ρ : ℝ))).card : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (((FS.filter (· ∈ closedBall z (ρ : ℝ))).card : ℝ) / (FS.card : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hFS_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  exact hν_eq ▸ ENNReal.ofReal_le_ofReal hdiv

private lemma exists_nonempty_isWeakTangent_le_dimH_of_lt_assouadDim [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {β : ℝ≥0}
    (hβ_lt : (β : ℝ≥0∞) < assouadDim K) :
    ∃ F : Set E, F.Nonempty ∧ IsWeakTangent K F ∧ (β : ℝ≥0∞) ≤ dimH F := by
  obtain ⟨N₀, hN₀⟩ := isDoubling_iff.mp (isDoubling_of_finiteDimensional E)
  let M₀ : ℕ := max N₀ 2; let s₀ : ℝ≥0 := Real.toNNReal (Real.log M₀ / Real.log 2)
  have hK_hom : IsAssouadHomogeneous M₀ s₀ K :=
    hN₀.isAssouadHomogeneous_univ.mono_set (subset_univ K)
  obtain ⟨h1_le_Q, hQ_pt, hQ_unbdd⟩ := maxScaleRatio_props hne hK_hom hβ_lt
  choose m hm_gt x hxK r R hr hrR hRr_m hlow using fun j : ℕ ↦ hQ_unbdd (j : ℝ)
  let B₁ : Set E := closedBall (0 : E) 1
  have : CompactSpace ↥B₁ := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 1)
  borelize ↥B₁; choose T L μ hT hL_img hμ_L hμ_cb using fun j : ℕ ↦
    exists_rescaled_net_probabilityMeasure (hN₀.mono (le_max_left N₀ 2)) (le_max_right N₀ 2) hK
      hK_hom (m j) (zero_lt_one.trans_le (h1_le_Q (m j))) (hQ_pt (m j)) (hxK j) (hr j) (hrR j)
      (hRr_m j) (hlow j)
  have hratio_lim : Tendsto (fun j : ℕ ↦ (r j : ℝ) / (2 * (R j : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let B_thr : ℝ := ε⁻¹; let J₀ : ℕ := ⌈2 * (M₀ : ℝ) * B_thr ^ (s₀ : ℝ)⌉₊ + 1
    refine eventually_atTop.mpr ⟨J₀, fun j hj ↦ ?_⟩
    have hR_pos : (0 : ℝ) < R j := (hr j).trans_le (hrR j); have hr_pos : (0 : ℝ) < r j := hr j
    have hRr_gt : B_thr < (R j : ℝ) / (r j : ℝ) := by
      by_contra! hle
      have hup : ((externalCoveringNumber (r j) (K ∩ closedBall (x j) (R j))).toNat : ℝ) ≤
          (M₀ : ℝ) * B_thr ^ (s₀ : ℝ) := by
        have h1 := (externalCoveringNumber_ne_top_and_toNat_le hK_hom (hxK j) (hr j) (hrR j)).2
        rw [NNReal.coe_natCast] at h1; exact h1.trans (by gcongr; rw [NNReal.coe_div]; exact hle)
      have hden : (1 : ℝ) ≤ rpowRatio (R j) (r j) β :=
        Real.one_le_rpow ((one_le_div hr_pos).mpr (NNReal.coe_le_coe.mpr (hrR j))) β.coe_nonneg
      have hQ_nn : 0 ≤ maxScaleRatio K β (m j) / 2 :=
        div_nonneg (zero_le_one.trans (h1_le_Q (m j))) zero_le_two
      have hj_lt : (j : ℝ) / 2 < (M₀ : ℝ) * B_thr ^ (s₀ : ℝ) :=
        (div_lt_div_of_pos_right (hm_gt j) two_pos).trans_le
          ((le_mul_of_one_le_right hQ_nn hden).trans ((hlow j).trans hup))
      have hj' : (J₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj; dsimp [J₀] at hj'; push_cast at hj'
      linarith [Nat.le_ceil (2 * (M₀ : ℝ) * B_thr ^ (s₀ : ℝ))]
    have hrR_lt : (r j : ℝ) / (R j : ℝ) < ε := by
      rw [div_lt_iff₀ hR_pos]; have h2 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hr_pos).mp hRr_gt) hε
      rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at h2
    have hhalf : (r j : ℝ) / (2 * (R j : ℝ)) = ((r j : ℝ) / (R j : ℝ)) / 2 := by ring
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  obtain ⟨⟨F_sub, μ_lim⟩, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun j ↦ mem_univ (L j, μ j))
  have hL_lim : Tendsto (L ∘ φ) atTop (𝓝 F_sub) := (continuous_fst.tendsto _).comp hφ_lim
  have hμ_lim : Tendsto (μ ∘ φ) atTop (𝓝 μ_lim) := (continuous_snd.tendsto _).comp hφ_lim
  let F : Set E := Subtype.val '' (F_sub : Set ↥B₁)
  have hF_wt : IsWeakTangent K F := by
    refine ⟨hK.isClosed, (F_sub.isCompact.image continuous_subtype_val).isClosed,
      Subtype.coe_image_subset _ _, fun n ↦ T (φ n), fun n ↦ hT (φ n), ?_⟩
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
      ((EMetric.tendsto_nhds.mp hL_lim) ε hε).mono fun n hn ↦ ?_
    have hed : hausdorffEDist F (T (φ n) '' K ∩ B₁) = edist (L (φ n)) F_sub := by
      rw [← hL_img (φ n), hausdorffEDist_image isometry_subtype_coe, hausdorffEDist_comm]; rfl
    exact hed.le.trans hn.le
  have hμ_F_compl : (μ_lim : Measure ↥B₁) (F_sub : Set ↥B₁)ᶜ = 0 := by
    have hthick : ∀ k : ℕ,
        (μ_lim : Measure ↥B₁) {y : ↥B₁ | infDist y (F_sub : Set ↥B₁) ≤ 1 / ((k : ℝ) + 1)}ᶜ = 0 := by
      intro k; let Gk : Set ↥B₁ := {y : ↥B₁ | infDist y (F_sub : Set ↥B₁) ≤ 1 / ((k : ℝ) + 1)}
      have hGk_cl : IsClosed Gk := isClosed_le (continuous_infDist_pt _) continuous_const
      have hev_one : ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0∞) = ((μ ∘ φ) n : Measure ↥B₁) Gk := by
        filter_upwards [(Metric.tendsto_nhds.mp hL_lim) (1 / ((k : ℝ) + 1)) (by positivity)]
          with n hn
        have hsub_Gk : (L (φ n) : Set ↥B₁) ⊆ Gk := fun y hy ↦
          (infDist_le_hausdorffDist_of_mem hy (edist_ne_top (L (φ n)) F_sub)).trans hn.le
        exact (le_antisymm prob_le_one ((hμ_L (φ n)).symm.trans_le (measure_mono hsub_Gk))).symm
      have hGk_ge : (1 : ℝ≥0∞) ≤ (μ_lim : Measure ↥B₁) Gk :=
        (limsup_const (1 : ℝ≥0∞)).symm.trans_le <| (Filter.limsup_congr hev_one).trans_le <|
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ_lim hGk_cl
      exact (prob_compl_eq_zero_iff hGk_cl.measurableSet).mpr (le_antisymm prob_le_one hGk_ge)
    have hcompl : (F_sub : Set ↥B₁)ᶜ =
        ⋃ k : ℕ, {y : ↥B₁ | infDist y (F_sub : Set ↥B₁) ≤ 1 / ((k : ℝ) + 1)}ᶜ := by
      ext y; simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_le,
        F_sub.isCompact.isClosed.notMem_iff_infDist_pos F_sub.nonempty]
      exact ⟨exists_nat_one_div_lt, fun ⟨k, hk⟩ ↦ lt_trans (by positivity) hk⟩
    exact hcompl ▸ measure_iUnion_null hthick
  have hμ_F_pos : 0 < (μ_lim : Measure ↥B₁) (F_sub : Set ↥B₁) := by
    rw [(prob_compl_eq_zero_iff F_sub.isCompact.isClosed.measurableSet).mp hμ_F_compl]
    exact zero_lt_one
  let C_β : ℝ := 2 * (M₀ : ℝ) * (4 : ℝ) ^ (β : ℝ)
  have hpt_dim : ∀ w ∈ (F_sub : Set ↥B₁),
      ENNReal.ofReal (β : ℝ) ≤ MeasureTheory.lowerPointwiseDim (μ_lim : Measure ↥B₁) w := by
    intro w _; refine MeasureTheory.ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow
      (C := C_β) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with τ hτ
    have hev_le : ∀ᶠ n : ℕ in atTop,
        ((μ ∘ φ) n : Measure ↥B₁) (ball w τ) ≤ ENNReal.ofReal (C_β * τ ^ (β : ℝ)) := by
      filter_upwards [(hratio_lim.comp hφ_mono.tendsto_atTop).eventually (ge_mem_nhds hτ.1)]
        with n hn
      exact (measure_mono ball_subset_closedBall).trans (hμ_cb (φ n) w hn hτ.2.le)
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ_lim isOpen_ball).trans
      ((liminf_le_liminf hev_le).trans_eq (liminf_const _))
  have hdim_sub : (β : ℝ≥0∞) ≤ dimH (F_sub : Set ↥B₁) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      MeasureTheory.ofReal_le_dimH_of_forall_le_lowerPointwiseDim hμ_F_pos hpt_dim
  exact ⟨F, F_sub.nonempty.image _, hF_wt,
    (isometry_subtype_coe.dimH_image (F_sub : Set ↥B₁)) ▸ hdim_sub⟩

end NormedHelpers

/-- **Furstenberg--K\"aenm\"aki--Ojala--Rossi--Mackay--Tyson weak tangent theorem** (nonempty
variant): for every nonempty compact subset $K$ of a finite-dimensional real normed space $E$,
$\dim_{\mathrm{A}}(K) = \sup\{\dim_{\mathrm{H}}(F) : F \neq \emptyset,\; F \text{ weak tangent of }
K\}$. -/
theorem assouadDim_eq_iSup_dimH_nonempty_weakTangent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    assouadDim K = ⨆ (F : Set E) (_ : F.Nonempty ∧ IsWeakTangent K F), dimH F := by
  refine le_antisymm ?_ (iSup₂_le fun F hF ↦ hF.2.dimH_le_assouadDim)
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ b) with rfl | hb_pos
  · exact zero_le
  · let β : ℝ≥0 := b.toNNReal
    have hβ_coe : (β : ℝ≥0∞) = b := ENNReal.coe_toNNReal (ne_top_of_lt hb)
    obtain ⟨F, hF_ne, hF_wt, hβ_le⟩ :=
      exists_nonempty_isWeakTangent_le_dimH_of_lt_assouadDim hK hne (hβ_coe.symm ▸ hb)
    exact (hβ_coe ▸ hβ_le).trans (le_iSup₂
      (f := fun (G : Set E) (_ : G.Nonempty ∧ IsWeakTangent K G) ↦ dimH G) F ⟨hF_ne, hF_wt⟩)

/-- **Furstenberg--K\"aenm\"aki--Ojala--Rossi--Mackay--Tyson weak tangent theorem**: for every
nonempty compact subset $K$ of a finite-dimensional real normed space $E$,
$\dim_{\mathrm{A}}(K) = \sup\{\dim_{\mathrm{H}}(F) : F \text{ is a weak tangent of } K\}$. -/
theorem assouadDim_eq_iSup_dimH_weakTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    assouadDim K = ⨆ (F : Set E) (_ : IsWeakTangent K F), dimH F := by
  refine le_antisymm ?_ (iSup₂_le fun F hF ↦ hF.dimH_le_assouadDim)
  rw [assouadDim_eq_iSup_dimH_nonempty_weakTangent hK hne]
  exact iSup₂_mono' fun F hF ↦ ⟨F, hF.2, le_rfl⟩
end VariationalPrinciple

/-! ### Concrete Evaluations and Sharpness Witnesses -/

section Witnesses

/-- Every nondegenerate closed interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) has upper
box-counting dimension $1$. -/
theorem upperBoxDim_Icc {a b : ℝ} (hab : a < b) : upperBoxDim (Set.Icc a b) = 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab; let T : ℝ → ℝ := fun t ↦ (b - a) • t + a
  have hT : IsHomothetyWith (b - a) T := ⟨hba, a, fun _ ↦ rfl⟩
  have himg : T '' Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
    ext y; simp only [T, smul_eq_mul, mem_image, mem_Icc]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, hty⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun hy ↦ ⟨(y - a) / (b - a), ⟨div_nonneg (by linarith) hba.le,
        (div_le_one hba).mpr (by linarith)⟩, by field_simp [hba.ne']; ring⟩⟩
  rw [← himg, ((biLipschitzOnWith_univ.mpr hT.biLipschitzWith).mono
    (subset_univ _)).upperBoxDim_image, upperBoxDim_Icc_zero_one]

/-- Sharpness witness for Tricot's product inequality on $\mathbb{R} \times \mathbb{R}$: for
$a < b$ and $c < d$, $\dim_{\mathrm{H}}([a, b] \times [c, d]) = 2 = \dim_{\mathrm{H}}([a, b]) + 1$.
-/
theorem dimH_Icc_prod_Icc {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    dimH (Set.Icc a b ×ˢ Set.Icc c d) = 2 := by
  have hne : (interior (Set.Icc a b ×ˢ Set.Icc c d)).Nonempty := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨((a + b) / 2, (c + d) / 2), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [Real.dimH_of_nonempty_interior hne, Module.finrank_prod, Module.finrank_self]; norm_num

/-- Reflection $x \mapsto -x$ on $\mathbb{R}$ is an isometry that is not a homothety. -/
theorem not_isHomothety_neg_real : ¬ IsHomothety (fun x : ℝ ↦ -x) := by
  rintro ⟨c, hc, v, hv⟩; have hv0 : v = 0 := by simpa using (hv 0).symm
  linarith [show -1 = c by simpa [hv0] using hv 1]

/-- Zooming in at the midpoint $1 / 2 \in [0, 1]$ exhibits $\overline{B}(0, 1) = [-1, 1]$ as a weak
tangent of $[0, 1]$. -/
theorem isWeakTangent_Icc_zero_one_closedBall :
    IsWeakTangent (Set.Icc (0 : ℝ) 1) (closedBall (0 : ℝ) 1) := by
  let T : ℕ → ℝ → ℝ := fun k x ↦ (2 * ((k : ℝ) + 1)) • x + -((k : ℝ) + 1)
  have hT : ∀ k : ℕ, IsHomothety (T k) := fun k ↦
    ⟨2 * ((k : ℝ) + 1), by positivity, -((k : ℝ) + 1), fun _ ↦ rfl⟩
  have hinter : ∀ k : ℕ, T k '' Set.Icc (0 : ℝ) 1 ∩ closedBall (0 : ℝ) 1 =
      closedBall (0 : ℝ) 1 := fun k ↦ by
    refine inter_eq_right.mpr fun y hy ↦ ?_; rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hy
    have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    refine ⟨(y + ((k : ℝ) + 1)) / (2 * ((k : ℝ) + 1)),
      ⟨div_nonneg (by linarith [hy.1, k.cast_nonneg (α := ℝ)]) hk_pos.le,
        (div_le_one hk_pos).mpr (by linarith [hy.2, k.cast_nonneg (α := ℝ)])⟩, ?_⟩
    change 2 * ((k : ℝ) + 1) * ((y + ((k : ℝ) + 1)) / (2 * ((k : ℝ) + 1))) + -((k : ℝ) + 1) = y
    rw [mul_div_cancel₀ _ hk_pos.ne']; ring
  refine ⟨isClosed_Icc, isClosed_closedBall, Subset.rfl, T, hT, ?_⟩
  simp only [hinter, hausdorffEDist_self, tendsto_const_nhds]

/-- Non-tautology witness: $\overline{B}(0, 1) \subseteq \mathbb{R}$ is not a weak tangent of
$\{0\}$. -/
theorem not_isWeakTangent_singleton_closedBall_real :
    ¬ IsWeakTangent ({0} : Set ℝ) (closedBall (0 : ℝ) 1) := by
  intro h; have hle := h.dimH_le_assouadDim
  have hne : (interior (closedBall (0 : ℝ) 1)).Nonempty := ⟨0, mem_interior.mpr
    ⟨ball (0 : ℝ) 1, ball_subset_closedBall, isOpen_ball, mem_ball_self zero_lt_one⟩⟩
  rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one,
    assouadDim_singleton] at hle
  exact absurd hle (by norm_num)

end Witnesses
end Metric
end
