module

public import PaperLib.Geometry.Convex.OrientedBoundingBox
public import PaperLib.Geometry.Euclidean.PeriodicTorus
public import PaperLib.Probability.RandomWalk.IntermittentSearch

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Oriented Box Packings and Search Tiling Lower Bounds on Periodic Tori

This module develops geometric packing and tiling lower bounds for oriented boxes on
`n`-dimensional periodic tori (`n ≥ 1`) and translation-invariant random search trajectories.

## Main declarations

- `PaperLib.Convex.exists_orientedBox_torus_packing`: oriented-box grid packing in
  `PeriodicTorus (Fin n) L` for `0 < n`.
- `PaperLib.Convex.sum_detectionTime_ge_of_separated`: deterministic sorting bound on separated
  regions.
- `PaperLib.Convex.meanDetectionTime_torus_ge_of_packing`: universal packing lower bound on torus
  search in `PeriodicTorus (Fin n) L` for `0 < n`.
-/

public section

noncomputable section

open Convex EuclideanGeometry Function InnerProductSpace MeasureTheory Metric Module
  ProbabilityTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Convex

/-! ### 1. Oriented Box Grid Packing on `PeriodicTorus (Fin n) L` -/

section TorusPacking

private lemma norm_coe_addCircle_gt_of_bounds {L g t : ℝ} (hg : 0 < g)
    (hgt : L / 2 < |t|) (hlt : |t| < L - g) : g < ‖(t : AddCircle L)‖ := by
  have hL : 0 < L := by linarith
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hgt hlt
    have h1 : |t - L| ≤ |L| / 2 := by rw [abs_of_pos hL, abs_of_neg (by linarith)]; linarith
    have hcoe : (t : AddCircle L) = ((t - L : ℝ) : AddCircle L) := by
      rw [QuotientAddGroup.eq]; exact ⟨-1, by simp; ring⟩
    rw [hcoe, (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr h1, abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_neg ht] at hgt hlt
    have h1 : |t + L| ≤ |L| / 2 := by rw [abs_of_pos hL, abs_of_pos (by linarith)]; linarith
    have hcoe : (t : AddCircle L) = ((t + L : ℝ) : AddCircle L) := by
      rw [QuotientAddGroup.eq]; exact ⟨1, by simp⟩
    rw [hcoe, (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr h1, abs_of_pos (by linarith)]
    linarith

private lemma dist_periodicTorusMk_ge_of_small {ι : Type*} [Fintype ι] {L g : ℝ} [Fact (0 < L)]
    (hg : 0 < g) {u v : EuclideanSpace ℝ ι} (hu : ∀ a : ι, |u a| < (L - g) / 2)
    (hv : ∀ a : ι, |v a| < (L - g) / 2) (hdist : g ≤ dist u v) :
    g ≤ dist (periodicTorusMk L u) (periodicTorusMk L v) := by
  by_cases hall : ∀ a : ι, |u a - v a| ≤ L / 2
  · rw [dist_periodicTorusMk_eq_of_abs_le hall]; exact hdist
  · push Not at hall; rcases hall with ⟨a, ha⟩
    have habs : |u a - v a| < L - g :=
      (abs_sub (u a) (v a)).trans_lt (by linarith [hu a, hv a])
    have hle : ‖((u a - v a : ℝ) : AddCircle L)‖ ≤
        dist (periodicTorusMk L u) (periodicTorusMk L v) := by
      rw [dist_eq_norm, ← periodicTorusMk_sub]
      simpa [periodicTorusMk_apply] using PiLp.norm_apply_le (periodicTorusMk L (u - v)) a
    exact ((norm_coe_addCircle_gt_of_bounds hg ha habs).trans_le hle).le

/-- Oriented box grid packing in `PeriodicTorus (Fin n) L` (`0 < n`): constructs `M ≥ 2 ^ n`
enlarged boxes `B' j` (side lengths `3 * s i`) and inner shift boxes `C j` (side lengths `s i`)
sharing `B.frame`, inside `(-L/2 + g/2, L/2 - g/2)ⁿ`, pairwise `g`-separated on the torus,
containing shifted copies of `B`, with exact torus volume `∏ i, s i` and explicit cardinality
lower bound. -/
theorem exists_orientedBox_torus_packing
    {n : ℕ} (hn : 0 < n)
    (B : OrientedBox (EuclideanSpace ℝ (Fin n)))
    (s : Fin n → ℝ)
    (hs : ∀ i, B.sideLength ((finCongr finrank_euclideanSpace_fin).symm i) ≤ s i)
    {g L : ℝ} [Fact (0 < L)] (hg : 0 < g)
    (hL : ∀ i, 2 * Real.sqrt n * (3 * s i + g) + g ≤ L) :
    ∃ (M : ℕ) (c : Fin M → EuclideanSpace ℝ (Fin n))
      (C B' : Fin M → OrientedBox (EuclideanSpace ℝ (Fin n))),
      (∀ j, (C j).center = c j ∧ (C j).frame = B.frame ∧
        (∀ i, (C j).sideLength ((finCongr finrank_euclideanSpace_fin).symm i) = s i)) ∧
      (∀ j, (B' j).center = c j ∧ (B' j).frame = B.frame ∧
        (∀ i, (B' j).sideLength ((finCongr finrank_euclideanSpace_fin).symm i) = 3 * s i)) ∧
      (∀ j, ∀ x ∈ (B' j).toSet, ∀ a : Fin n,
        x a ∈ Set.Ioo (-L / 2 + g / 2) (L / 2 - g / 2)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ u ∈ (B' j₁).toSet, ∀ v ∈ (B' j₂).toSet,
        g ≤ dist (periodicTorusMk L u) (periodicTorusMk L v)) ∧
      (∀ j, ∀ u ∈ (C j).toSet, (u - B.center) +ᵥ B.toSet ⊆ (B' j).toSet) ∧
      (∀ j, ∀ u ∈ (C j).toSet,
        periodicTorusMk L (u - B.center) +ᵥ (periodicTorusMk L '' B.toSet) ⊆
          periodicTorusMk L '' (B' j).toSet) ∧
      Pairwise (Disjoint on fun j ↦ periodicTorusMk L '' (B' j).toSet) ∧
      (∀ j, (C j).toSet ⊆ (B' j).toSet) ∧
      (∀ j, periodicTorusVolume (Fin n) L (periodicTorusMk L '' (C j).toSet) =
        ENNReal.ofReal (∏ i : Fin n, s i)) ∧
      2 ^ n ≤ M ∧
      L ^ n / ((4 * Real.sqrt n) ^ n * ∏ i : Fin n, (3 * s i + g)) ≤ (M : ℝ) := by
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n :=
    finCongr finrank_euclideanSpace_fin
  have hs0 : ∀ i : Fin n, 0 ≤ s i := fun i ↦ (B.sideLength_nonneg (e.symm i)).trans (hs i)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_real
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge1
  have hLpos : 0 < L := Fact.out
  let d : Fin n → ℝ := fun i ↦ 3 * s i + g
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp [d]; linarith [hs0 i]
  have hLg_ge : L / 2 ≤ L - g := by
    nlinarith [hL ⟨0, hn⟩, hs0 ⟨0, hn⟩, hsqn_ge1]
  have hLg_pos : 0 < L - g := by linarith
  let R : ℝ := (L - g) / (2 * Real.sqrt n)
  let k : Fin n → ℕ := fun i ↦ Nat.floor ((L - g) / (Real.sqrt n * d i))
  have hk_ge2 : ∀ i : Fin n, 2 ≤ k i := fun i ↦ Nat.le_floor <| by
    rw [Nat.cast_ofNat, le_div_iff₀ (mul_pos hsqn (hd_pos i))]
    have hi : 2 * Real.sqrt n * d i + g ≤ L := hL i
    linarith
  have hk_mul_le : ∀ i : Fin n, (k i : ℝ) * d i ≤ 2 * R := fun i ↦ by
    have hfl := Nat.floor_le (div_nonneg hLg_pos.le (mul_pos hsqn (hd_pos i)).le)
    calc (k i : ℝ) * d i ≤ (L - g) / (Real.sqrt n * d i) * d i :=
          mul_le_mul_of_nonneg_right hfl (hd_pos i).le
      _ = 2 * R := by dsimp [R]; field_simp [hsqn.ne', (hd_pos i).ne']
  have hk_lb : ∀ i : Fin n, L / (4 * Real.sqrt n * d i) ≤ (k i : ℝ) := fun i ↦ by
    have hdi := hd_pos i
    have hi : 2 * Real.sqrt n * d i + g ≤ L := hL i
    have hx : (2 : ℝ) ≤ (L - g) / (Real.sqrt n * d i) := by
      rw [le_div_iff₀ (mul_pos hsqn hdi)]; linarith
    have hfl := Nat.sub_one_lt_floor ((L - g) / (Real.sqrt n * d i))
    have hL2 : L / (4 * Real.sqrt n * d i) ≤ (L - g) / (2 * Real.sqrt n * d i) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < Real.sqrt n * d i := mul_pos hsqn hdi
      nlinarith [hLg_ge, hpos]
    have hdiv : (L - g) / (2 * Real.sqrt n * d i) = (L - g) / (Real.sqrt n * d i) / 2 := by
      rw [div_div, mul_comm (Real.sqrt n * d i) 2, mul_assoc]
    linarith
  let M : ℕ := ∏ i : Fin n, k i
  have hcard : Fintype.card ((i : Fin n) → Fin (k i)) = M := by simp [M]
  let idxEquiv : ((i : Fin n) → Fin (k i)) ≃ Fin M := Fintype.equivFinOfCardEq hcard
  let tuple : Fin M → (i : Fin n) → Fin (k i) := idxEquiv.symm
  have htuple_inj : Injective tuple := idxEquiv.symm.injective
  let coord : (i : Fin n) → Fin (k i) → ℝ := fun i m ↦ -R + (m : ℝ) * d i + d i / 2
  let c : Fin M → EuclideanSpace ℝ (Fin n) := fun j ↦
    ∑ i : Fin n, coord i (tuple j i) • B.frame (e.symm i)
  have hinner_c : ∀ j (i : Fin n), ⟪c j, B.frame (e.symm i)⟫_ℝ = coord i (tuple j i) := by
    intro j i; dsimp [c]; rw [sum_inner, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, B.frame.orthonormal.1,
        one_pow, mul_one]
    · intro i' _ hi'
      rw [real_inner_smul_left, B.frame.orthonormal.2 (e.symm.injective.ne hi'), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let C : Fin M → OrientedBox (EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⟨c j, B.frame, fun a ↦ s (e a), fun a ↦ hs0 (e a)⟩
  let B' : Fin M → OrientedBox (EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⟨c j, B.frame, fun a ↦ 3 * s (e a), fun a ↦ by linarith [hs0 (e a)]⟩
  have hB'_mem : ∀ j, ∀ x ∈ (B' j).toSet, ∀ i : Fin n,
      |⟪x, B.frame (e.symm i)⟫_ℝ - coord i (tuple j i)| ≤ 3 * s i / 2 := fun j x hx i ↦ by
    have h0 := ((B' j).mem_toSet_iff x).mp hx (e.symm i)
    simp only [B', Equiv.apply_symm_apply] at h0
    rwa [inner_sub_left, hinner_c j i] at h0
  have hB'_coord : ∀ j, ∀ x ∈ (B' j).toSet, ∀ i : Fin n,
      |⟪x, B.frame (e.symm i)⟫_ℝ| < R := by
    intro j x hx i
    have hm0 : (0 : ℝ) ≤ (tuple j i : ℝ) := Nat.cast_nonneg _
    have hm1 : ((tuple j i : ℕ) + 1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (tuple j i).isLt
    rcases abs_le.mp (hB'_mem j x hx i) with ⟨h1, h2⟩
    have hkm := hk_mul_le i; dsimp [coord, d] at h1 h2 hkm
    rw [abs_lt]; constructor <;> nlinarith [hd_pos i]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hB'_norm : ∀ j, ∀ x ∈ (B' j).toSet, ‖x‖ < (L - g) / 2 := by
    intro j x hx
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, ⟪x, B.frame (e.symm i)⟫_ℝ ^ 2 := by
      rw [← B.frame.repr.norm_map x, EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, B.frame.repr_apply_apply, real_inner_comm]
    have hsum : ‖x‖ ^ 2 < ((L - g) / 2) ^ 2 := by
      rw [hnorm]
      have hlt : ∑ i : Fin n, ⟪x, B.frame (e.symm i)⟫_ℝ ^ 2 < ∑ _ : Fin n, R ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
          have hc := abs_lt.mp (hB'_coord j x hx i); nlinarith
      calc ∑ i : Fin n, ⟪x, B.frame (e.symm i)⟫_ℝ ^ 2 < ∑ _ : Fin n, R ^ 2 := hlt
        _ = (n : ℝ) * R ^ 2 := by simp
        _ = ((L - g) / 2) ^ 2 := by
            dsimp [R]; rw [div_pow, mul_pow, Real.sq_sqrt hn_real.le]
            field_simp [hn_real.ne']
    nlinarith [norm_nonneg x, hLg_pos]
  have hB'_box : ∀ j, ∀ x ∈ (B' j).toSet, ∀ a : Fin n,
      x a ∈ Set.Ioo (-L / 2 + g / 2) (L / 2 - g / 2) := fun j x hx a ↦ by
    have ha := abs_lt.mp ((PiLp.norm_apply_le x a).trans_lt (hB'_norm j x hx))
    exact ⟨by linarith, by linarith⟩
  have hsep : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ u ∈ (B' j₁).toSet, ∀ v ∈ (B' j₂).toSet,
      g ≤ dist (periodicTorusMk L u) (periodicTorusMk L v) := by
    intro j₁ j₂ hne u hu v hv
    obtain ⟨i, hi⟩ : ∃ i : Fin n, tuple j₁ i ≠ tuple j₂ i := by
      by_contra hall; push Not at hall; exact hne (htuple_inj (funext hall))
    have hu' := hB'_mem j₁ u hu i; have hv' := hB'_mem j₂ v hv i
    have hcoord_sep : g ≤ |⟪u - v, B.frame (e.symm i)⟫_ℝ| := by
      rw [inner_sub_left]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · have hstep : ((tuple j₁ i : ℕ) : ℝ) + 1 ≤ (tuple j₂ i : ℕ) := by exact_mod_cast hlt
        rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _)
        dsimp [coord, d] at hu' hv'; nlinarith [(abs_le.mp hu').2, (abs_le.mp hv').1, hd_pos i]
      · have hstep : ((tuple j₂ i : ℕ) : ℝ) + 1 ≤ (tuple j₁ i : ℕ) := by exact_mod_cast hgt
        refine le_trans ?_ (le_abs_self _)
        dsimp [coord, d] at hu' hv'; nlinarith [(abs_le.mp hu').1, (abs_le.mp hv').2, hd_pos i]
    have hduv : g ≤ dist u v :=
      hcoord_sep.trans ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [B.frame.orthonormal.1, mul_one, dist_eq_norm]))
    exact dist_periodicTorusMk_ge_of_small hg
      (fun a ↦ (PiLp.norm_apply_le u a).trans_lt (hB'_norm j₁ u hu))
      (fun a ↦ (PiLp.norm_apply_le v a).trans_lt (hB'_norm j₂ v hv)) hduv
  have hshift_euc : ∀ j, ∀ u ∈ (C j).toSet, (u - B.center) +ᵥ B.toSet ⊆ (B' j).toSet := by
    rintro j u hu _ ⟨x, hx, rfl⟩
    rw [OrientedBox.mem_toSet_iff]; intro a
    have hxa : |⟪x - B.center, B.frame a⟫_ℝ| ≤ s (e a) / 2 := by
      have h2 : B.sideLength a ≤ s (e a) := by simpa [e] using hs (e a)
      linarith [(B.mem_toSet_iff x).mp hx a]
    have htri := abs_add_le ⟪u - c j, B.frame a⟫_ℝ ⟪x - B.center, B.frame a⟫_ℝ
    have hua : |⟪u - c j, B.frame a⟫_ℝ| ≤ s (e a) / 2 := ((C j).mem_toSet_iff u).mp hu a
    dsimp only [B']
    rw [vadd_eq_add, show (u - B.center + x) - c j = (u - c j) + (x - B.center) by abel,
      inner_add_left]
    linarith [hs0 (e a)]
  have hshift_torus : ∀ j, ∀ u ∈ (C j).toSet,
      periodicTorusMk L (u - B.center) +ᵥ (periodicTorusMk L '' B.toSet) ⊆
        periodicTorusMk L '' (B' j).toSet := by
    rintro j u hu _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(u - B.center) +ᵥ x, hshift_euc j u hu (Set.vadd_mem_vadd_set hx), by
      simp [vadd_eq_add, periodicTorusMk_add]⟩
  have hdisj : Pairwise (Disjoint on fun j ↦ periodicTorusMk L '' (B' j).toSet) := by
    intro j₁ j₂ hne; change Disjoint _ _; rw [Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hzv⟩
    have h1 := hsep j₁ j₂ hne u hu v hv; rw [hzv, dist_self] at h1; linarith
  have hCB' : ∀ j, (C j).toSet ⊆ (B' j).toSet := fun j x hx ↦ by
    rw [OrientedBox.mem_toSet_iff] at hx ⊢
    intro a; have hua : |⟪x - c j, B.frame a⟫_ℝ| ≤ s (e a) / 2 := hx a
    change |⟪x - c j, B.frame a⟫_ℝ| ≤ 3 * s (e a) / 2; linarith [hs0 (e a)]
  have hvolC : ∀ j, periodicTorusVolume (Fin n) L (periodicTorusMk L '' (C j).toSet) =
      ENNReal.ofReal (∏ i : Fin n, s i) := fun j ↦ by
    have hsub : (C j).toSet ⊆ {x | ∀ a : Fin n, x a ∈ Set.Ioc (-L / 2) (L / 2)} := fun x hx a ↦ by
      have h1 := hB'_box j x (hCB' j hx) a; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    rw [periodicTorusVolume_image_periodicTorusMk_eq (L := L) hsub,
      ← ENNReal.ofReal_toReal ((C j).isCompact_toSet.measure_lt_top).ne, ← measureReal_def,
      (C j).volume_real_toSet]
    congr 1
    rw [(e.symm.prod_comp _).symm]; simp [C]
  have hM_lb :
      L ^ n / ((4 * Real.sqrt n) ^ n * ∏ i : Fin n, (3 * s i + g)) ≤ (M : ℝ) := by
    have hprod : (∏ i : Fin n, L / (4 * Real.sqrt n * d i)) ≤ ∏ i : Fin n, (k i : ℝ) :=
      Finset.prod_le_prod₀
        (fun i _ ↦ div_nonneg hLpos.le (mul_pos (mul_pos (by norm_num) hsqn) (hd_pos i)).le)
        (fun i _ ↦ hk_lb i)
    rw [show (M : ℝ) = ∏ i : Fin n, (k i : ℝ) by dsimp [M]; push_cast; rfl]
    refine le_trans (le_of_eq ?_) hprod
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hM_pow : 2 ^ n ≤ M := by
    calc 2 ^ n = ∏ _ : Fin n, 2 := by simp
      _ ≤ ∏ i : Fin n, k i := Finset.prod_le_prod fun i _ ↦ hk_ge2 i
  exact ⟨M, c, C, B',
    fun j ↦ ⟨rfl, rfl, fun i ↦ by dsimp [C, e]; simp⟩,
    fun j ↦ ⟨rfl, rfl, fun i ↦ by dsimp [B', e]; simp⟩,
    hB'_box, hsep, hshift_euc, hshift_torus, hdisj, hCB', hvolC, hM_pow, hM_lb⟩

end TorusPacking

/-! ### 2. Shared Independence Helper, Deterministic Sorting, and Torus Search Lower Bound -/

section SearchLowerBound

private lemma lintegral_finset_sum_aemeas {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_indicator_mul_of_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {X : Ω → α} {Z : Ω → β} (hX : HasLaw X μ P) (hZ : Measurable Z) (hXZ : IndepFun X Z P)
    {D : Set α} (hD : MeasurableSet D) {φ : β → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, D.indicator 1 (X ω) * φ (Z ω) ∂P = μ D * ∫⁻ ω, φ (Z ω) ∂P := by
  have hmap : P.map (fun ω ↦ (X ω, Z ω)) = μ.prod (P.map Z) := by
    rw [← hX.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mp hXZ
  have hfn : Measurable (fun p : α × β ↦ D.indicator (1 : α → ℝ≥0∞) p.1 * φ p.2) :=
    ((measurable_const.indicator hD).comp measurable_fst).mul (hφ.comp measurable_snd)
  calc ∫⁻ ω, D.indicator 1 (X ω) * φ (Z ω) ∂P
      = ∫⁻ p, D.indicator 1 p.1 * φ p.2 ∂(P.map (fun ω ↦ (X ω, Z ω))) :=
        (lintegral_map' hfn.aemeasurable (hX.aemeasurable.prodMk hZ.aemeasurable)).symm
    _ = ∫⁻ p, D.indicator 1 p.1 * φ p.2 ∂(μ.prod (P.map Z)) := by rw [hmap]
    _ = ∫⁻ u, (∫⁻ z, D.indicator 1 u * φ z ∂(P.map Z)) ∂μ := lintegral_prod _ hfn.aemeasurable
    _ = (∫⁻ u, D.indicator 1 u ∂μ) * ∫⁻ z, φ z ∂(P.map Z) := by
        simp_rw [lintegral_const_mul _ hφ, lintegral_mul_const _ (measurable_one.indicator hD)]
    _ = μ D * ∫⁻ ω, φ (Z ω) ∂P := by rw [lintegral_indicator_one hD, lintegral_map hφ hZ]

private lemma sum_mul_lintegral_le_of_disjoint_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {X : Ω → α} {Z : Ω → β} (hX : HasLaw X μ P) (hZ : Measurable Z) (hXZ : IndepFun X Z P)
    {M : ℕ} {D : Fin M → Set α} (hD_meas : ∀ j, MeasurableSet (D j))
    (hD_disj : Pairwise (Disjoint on D)) {φ : Fin M → β → ℝ≥0∞} (hφ : ∀ j, Measurable (φ j))
    {g : Ω → ℝ≥0∞} (hpt : ∀ j ω, X ω ∈ D j → φ j (Z ω) ≤ g ω) :
    ∑ j : Fin M, μ (D j) * ∫⁻ ω, φ j (Z ω) ∂P ≤ ∫⁻ ω, g ω ∂P := by
  calc ∑ j : Fin M, μ (D j) * ∫⁻ ω, φ j (Z ω) ∂P
      = ∑ j : Fin M, ∫⁻ ω, (D j).indicator 1 (X ω) * φ j (Z ω) ∂P :=
        Finset.sum_congr rfl fun j _ ↦
          (lintegral_indicator_mul_of_indepFun hX hZ hXZ (hD_meas j) (hφ j)).symm
    _ = ∫⁻ ω, (∑ j : Fin M, (D j).indicator 1 (X ω) * φ j (Z ω)) ∂P :=
        (lintegral_finset_sum_aemeas _ fun j _ ↦
          ((measurable_one.indicator (hD_meas j)).comp_aemeasurable hX.aemeasurable).mul
            ((hφ j).comp hZ).aemeasurable).symm
    _ ≤ ∫⁻ ω, g ω ∂P := lintegral_mono fun ω ↦ by
        by_cases hex : ∃ j : Fin M, X ω ∈ D j
        · rcases hex with ⟨j₀, hj₀⟩
          rw [Finset.sum_eq_single j₀]
          · simpa [Set.indicator_of_mem hj₀] using hpt j₀ ω hj₀
          · intro j _ hjne
            simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hD_disj hjne.symm) hj₀)]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · push Not at hex; simp [Set.indicator_of_notMem (hex _)]

private lemma dist_le_sum_Ico {S : Type*} [PseudoMetricSpace S] (y : ℕ → S) {a b : ℕ}
    (hab : a ≤ b) : dist (y a) (y b) ≤ ∑ s ∈ Finset.Ico a b, dist (y s) (y (s + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak]
    exact (dist_triangle (y a) (y k) (y (k + 1))).trans (add_le_add ih le_rfl)

private lemma sum_fin_cast_real (M : ℕ) :
    ∑ j : Fin M, (j : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]; ring

/-- Deterministic sorting lower bound: for any `M` subsets `U : Fin M → Set S` of a pseudo-metric
space with pairwise distance at least `g > 0`, and any trajectory `y : ℕ → S` with step costs
`cost s ≥ dist (y s) (y (s + 1))`, the sum of detection times over the `M` regions is at least
`M (M - 1) / 2 * g`. -/
theorem sum_detectionTime_ge_of_separated {S : Type*} [PseudoMetricSpace S] {M : ℕ}
    (U : Fin M → Set S) {g : ℝ} (hg : 0 < g)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, g ≤ dist x y)
    (y : ℕ → S) (cost : ℕ → ℝ≥0∞)
    (hcost : ∀ s, ENNReal.ofReal (dist (y s) (y (s + 1))) ≤ cost s) :
    ENNReal.ofReal (((M : ℝ) * ((M : ℝ) - 1) / 2) * g) ≤
      ∑ i : Fin M,
        detectionTime (fun s _ ↦ cost s) (detectionStep (fun m _ ↦ y m) (U i)) () := by
  let τ : Fin M → WithTop ℕ := fun i ↦ detectionStep (fun m _ ↦ y m) (U i) ()
  let σ : Equiv.Perm (Fin M) := Tuple.sort τ
  have hmono : Monotone (τ ∘ σ) := Tuple.monotone_sort τ
  have hstep : ∀ k : ℕ, (hk : k < M) → ENNReal.ofReal ((k : ℝ) * g) ≤
      detectionTime (fun s _ ↦ cost s) (detectionStep (fun m _ ↦ y m) (U (σ ⟨k, hk⟩))) () := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk0 : k < M := Nat.lt_of_succ_lt hk
      let j₀ : Fin M := ⟨k, hk0⟩; let j₁ : Fin M := ⟨k + 1, hk⟩
      have hle : τ (σ j₀) ≤ τ (σ j₁) := hmono (show j₀ ≤ j₁ from Nat.le_succ k)
      cases h1 : detectionStep (fun m _ ↦ y m) (U (σ j₁)) () with
      | top => rw [detectionTime_top (fun s _ ↦ cost s) h1]; exact le_top
      | coe n₁ =>
        cases h0 : detectionStep (fun m _ ↦ y m) (U (σ j₀)) () with
        | top =>
          dsimp only [τ] at hle; rw [h0, h1] at hle
          exact absurd (WithTop.top_le_iff.mp hle) WithTop.coe_ne_top
        | coe n₀ =>
          have hn : n₀ ≤ n₁ := by
            dsimp only [τ] at hle; rw [h0, h1] at hle; exact WithTop.coe_le_coe.mp hle
          have hy₀ : y n₀ ∈ U (σ j₀) := by
            have hm := detectionStep_mem_set_of_ne_top (X := fun m _ ↦ y m) (A := U (σ j₀))
              (ω := ()) (by rw [h0]; exact WithTop.coe_ne_top)
            rw [h0] at hm; exact hm
          have hy₁ : y n₁ ∈ U (σ j₁) := by
            have hm := detectionStep_mem_set_of_ne_top (X := fun m _ ↦ y m) (A := U (σ j₁))
              (ω := ()) (by rw [h1]; exact WithTop.coe_ne_top)
            rw [h1] at hm; exact hm
          have hdist : g ≤ dist (y n₀) (y n₁) :=
            hsep (σ j₀) (σ j₁) (σ.injective.ne (by simp [j₀, j₁, Fin.ext_iff])) _ hy₀ _ hy₁
          have hIco : ENNReal.ofReal g ≤ ∑ s ∈ Finset.Ico n₀ n₁, cost s :=
            (ENNReal.ofReal_le_ofReal (hdist.trans (dist_le_sum_Ico y hn))).trans <| by
              rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
              exact Finset.sum_le_sum (fun s _ ↦ hcost s)
          have hih := ih hk0
          rw [detectionTime_coe (fun s _ ↦ cost s) h0, elapsedStepSum_def] at hih
          rw [detectionTime_coe (fun s _ ↦ cost s) h1, elapsedStepSum_def,
            ← Finset.sum_range_add_sum_Ico _ hn]
          rw [show ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * g) =
            ENNReal.ofReal ((k : ℝ) * g) + ENNReal.ofReal g by
            rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) hg.le) hg.le]
            congr 1; push_cast; ring]
          exact add_le_add hih hIco
  calc ENNReal.ofReal (((M : ℝ) * ((M : ℝ) - 1) / 2) * g)
      = ENNReal.ofReal (∑ j : Fin M, (j : ℝ) * g) := by
        rw [← Finset.sum_mul, sum_fin_cast_real]
    _ = ∑ j : Fin M, ENNReal.ofReal ((j : ℝ) * g) :=
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) hg.le)
    _ ≤ ∑ j : Fin M,
          detectionTime (fun s _ ↦ cost s) (detectionStep (fun m _ ↦ y m) (U (σ j))) () :=
        Finset.sum_le_sum (fun j _ ↦ hstep j.1 j.2)
    _ = ∑ i : Fin M,
          detectionTime (fun s _ ↦ cost s) (detectionStep (fun m _ ↦ y m) (U i)) () :=
        Equiv.sum_comp σ (fun i ↦
          detectionTime (fun s _ ↦ cost s) (detectionStep (fun m _ ↦ y m) (U i)) ())

private lemma boxVolume_eq_largestFacetArea_mul_minSideLength
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (B : OrientedBox E) :
    B.boxVolume = B.largestFacetArea * B.minSideLength := by
  obtain ⟨i₀, hi₀⟩ := B.exists_sideLength_eq_minSideLength
  have hmul : B.facetArea i₀ * B.minSideLength = B.boxVolume := by
    rw [← hi₀, B.facetArea_mul_sideLength_eq_boxVolume]
  have hmax : B.largestFacetArea = B.facetArea i₀ := by
    refine le_antisymm ?_ (B.facetArea_le_largestFacetArea i₀)
    rw [B.largestFacetArea_eq_sup']
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    by_cases h0 : B.minSideLength = 0
    · rcases eq_or_ne i i₀ with rfl | hne
      · exact le_rfl
      · rw [B.facetArea_def, Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) (hi₀.trans h0)]
        exact B.facetArea_nonneg i₀
    · have hpos := lt_of_le_of_ne B.minSideLength_nonneg (Ne.symm h0)
      have h1 : B.facetArea i * B.minSideLength ≤ B.facetArea i * B.sideLength i :=
        mul_le_mul_of_nonneg_left (B.minSideLength_le_sideLength i) (B.facetArea_nonneg i)
      rw [B.facetArea_mul_sideLength_eq_boxVolume, ← hmul] at h1
      exact le_of_mul_le_mul_right h1 hpos
  rw [hmax, hmul]

/-- Universal tiling search lower bound on `PeriodicTorus (Fin n) L` (`0 < n`): if
`X m = x₀ + Y m` with `x₀` uniform on the torus and independent of `Y`, `S ⊆ B.toSet`,
`0 < B.minSideLength`, `∀ i, 2 * Real.sqrt n * (3 * B.sideLength i + B.minSideLength) +
B.minSideLength ≤ L`, and each step cost bounds the torus step distance, then the mean
detection time is at least `L ^ n / (4 * (256 * n) ^ n * B.largestFacetArea)`. -/
theorem meanDetectionTime_torus_ge_of_packing
    {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ} [Fact (0 < L)]
    {x₀ : Ω → PeriodicTorus (Fin n) L} {Y : ℕ → Ω → PeriodicTorus (Fin n) L}
    (hx₀ : HasLaw x₀ (periodicTorusUniform (Fin n) L) P)
    (hY : ∀ m, Measurable (Y m)) (hindep : IndepFun x₀ (fun ω m ↦ Y m ω) P)
    {B : OrientedBox (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSB : S ⊆ B.toSet) (hmin : 0 < B.minSideLength)
    (hL : ∀ i, 2 * Real.sqrt n * (3 * B.sideLength i + B.minSideLength) + B.minSideLength ≤ L)
    {cost : ℕ → Ω → ℝ≥0∞}
    (hcost : ∀ s ω, ENNReal.ofReal (dist (x₀ ω + Y s ω) (x₀ ω + Y (s + 1) ω)) ≤ cost s ω) :
    ENNReal.ofReal (L ^ n / (4 * (256 * (n : ℝ)) ^ n * B.largestFacetArea)) ≤
      meanDetectionTime P cost
        (detectionStep (fun m ω ↦ x₀ ω + Y m ω) (periodicTorusMk L '' S)) := by
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n :=
    finCongr finrank_euclideanSpace_fin
  let s : Fin n → ℝ := fun i ↦ B.sideLength (e.symm i)
  let g : ℝ := B.minSideLength
  have hL_pack : ∀ i : Fin n, 2 * Real.sqrt n * (3 * s i + g) + g ≤ L := fun i ↦ hL (e.symm i)
  obtain ⟨M, _, C, B', _, _, _, hsep, _, hshift_torus, hdisj, hCB', hvolC, hM_pow, hM_lb⟩ :=
    exists_orientedBox_torus_packing hn B s (fun _ ↦ le_rfl) hmin hL_pack
  have hM2 : 2 ≤ M := (Nat.le_self_pow hn.ne' 2).trans hM_pow
  let cost₀ : ℕ → Ω → ℝ≥0∞ := fun s ω ↦ ENNReal.ofReal (dist (Y s ω) (Y (s + 1) ω))
  let D : Fin M → Set (PeriodicTorus (Fin n) L) := fun j ↦
    periodicTorusMk L B.center +ᵥ (-(periodicTorusMk L '' (C j).toSet))
  have hD_meas : ∀ j, MeasurableSet (D j) := fun j ↦ by
    have hcomp := (((C j).isCompact_toSet.image (continuous_periodicTorusMk L)).image
      continuous_neg).image (continuous_const_add (periodicTorusMk L B.center))
    have heq : (fun x ↦ periodicTorusMk L B.center + x) ''
        (Neg.neg '' (periodicTorusMk L '' (C j).toSet)) = D j := by
      ext p
      simp only [D, Set.mem_image, Set.mem_vadd_set, Set.mem_neg, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨-q, by simpa using hq, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, ⟨-w, hw, neg_neg w⟩, rfl⟩
    exact (heq ▸ hcomp).isClosed.measurableSet
  have hU_meas : ∀ j, MeasurableSet (periodicTorusMk L '' (B' j).toSet) := fun j ↦
    ((B' j).isCompact_toSet.image (continuous_periodicTorusMk L)).isClosed.measurableSet
  have hD_disj : Pairwise (Disjoint on D) := fun j₁ j₂ hne ↦ by
    change Disjoint (D j₁) (D j₂); rw [Set.disjoint_left]
    rintro p ⟨w₁, ⟨r₁, hr₁, hw₁⟩, hp₁⟩ ⟨w₂, ⟨r₂, hr₂, hw₂⟩, hp₂⟩
    have hEq : periodicTorusMk L B.center + w₁ = periodicTorusMk L B.center + w₂ := by
      simpa [vadd_eq_add] using hp₁.trans hp₂.symm
    have hq : periodicTorusMk L r₁ = periodicTorusMk L r₂ := by
      rw [hw₁, hw₂, add_left_cancel hEq]
    exact Set.disjoint_left.mp (hdisj hne) ⟨r₁, hCB' j₁ hr₁, rfl⟩ ⟨r₂, hCB' j₂ hr₂, hq.symm⟩
  have hLpos : 0 < L := Fact.out
  have hvolB : ∏ i : Fin n, s i = B.boxVolume := by
    rw [B.boxVolume_def, ← e.symm.prod_comp]
  have hD_prob : ∀ j, periodicTorusUniform (Fin n) L (D j) =
      ENNReal.ofReal (B.boxVolume / L ^ n) := fun j ↦ by
    have hvol_eq : periodicTorusVolume (Fin n) L (periodicTorusMk L '' (C j).toSet) =
        ENNReal.ofReal (L ^ n) *
          periodicTorusUniform (Fin n) L (periodicTorusMk L '' (C j).toSet) := by
      rw [periodicTorusVolume_eq_smul_periodicTorusUniform]; simp
    rw [show periodicTorusUniform (Fin n) L (D j) =
      periodicTorusUniform (Fin n) L (periodicTorusMk L '' (C j).toSet) by
      rw [periodicTorusUniform_vadd_eq, periodicTorusUniform_neg_eq]]
    rw [← ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (pow_pos hLpos n)).ne'
      ENNReal.ofReal_ne_top, ← hvol_eq, hvolC j, hvolB,
      ← ENNReal.ofReal_mul (pow_pos hLpos n).le, mul_div_cancel₀ _ (pow_pos hLpos n).ne']
  let φ : Fin M → (ℕ → PeriodicTorus (Fin n) L) → ℝ≥0∞ := fun j y ↦
    detectionTime (fun k (y' : ℕ → PeriodicTorus (Fin n) L) ↦
      ENNReal.ofReal (dist (y' k) (y' (k + 1))))
      (detectionStep (fun m (y' : ℕ → PeriodicTorus (Fin n) L) ↦ y' m)
        (periodicTorusMk L '' (B' j).toSet)) y
  have hφ_meas : ∀ j, Measurable (φ j) := fun j ↦
    measurable_detectionTime
      (fun k ↦ ENNReal.measurable_ofReal.comp ((measurable_pi_apply k).dist
        (measurable_pi_apply (k + 1))))
      (measurable_detectionStep (fun m ↦ measurable_pi_apply m) (hU_meas j))
  have hpt : ∀ j ω, x₀ ω ∈ D j → φ j (fun m ↦ Y m ω) ≤
      detectionTime cost₀
        (detectionStep (fun m ω ↦ x₀ ω + Y m ω) (periodicTorusMk L '' B.toSet)) ω := by
    intro j ω hj
    have heq : φ j (fun m ↦ Y m ω) =
        detectionTime cost₀ (detectionStep Y (periodicTorusMk L '' (B' j).toSet)) ω := by
      simp only [φ, detectionTime_def, detectionStep_apply, elapsedStepSum_def, cost₀]; rfl
    rw [heq]; refine detectionTime_mono_right cost₀ ?_
    rcases hj with ⟨w, ⟨u, hu, hneg⟩, hEq⟩
    have hEq' : periodicTorusMk L B.center + w = x₀ ω := by
      simpa [vadd_eq_add] using hEq
    have hx₀_eq : x₀ ω = periodicTorusMk L B.center + (-periodicTorusMk L u) := by
      rw [← hEq', hneg, neg_neg]
    cases hτ : detectionStep (fun m ω ↦ x₀ ω + Y m ω) (periodicTorusMk L '' B.toSet) ω with
    | top => exact le_top
    | coe m =>
      change detectionStep Y (periodicTorusMk L '' (B' j).toSet) ω ≤ (m : WithTop ℕ)
      rw [detectionStep_le_iff]; refine ⟨m, le_rfl, ?_⟩
      have hm := detectionStep_mem_set_of_ne_top (X := fun m ω ↦ x₀ ω + Y m ω)
        (A := periodicTorusMk L '' B.toSet) (ω := ω) (by rw [hτ]; exact WithTop.coe_ne_top)
      rw [hτ] at hm
      exact hshift_torus j u hu ⟨x₀ ω + Y m ω, hm, by
        rw [hx₀_eq, periodicTorusMk_sub]; simp only [vadd_eq_add]; abel⟩
  have hsum_pt : ∀ ω : Ω, ENNReal.ofReal (((M : ℝ) * ((M : ℝ) - 1) / 2) * g) ≤
      ∑ j : Fin M, φ j (fun m ↦ Y m ω) := fun ω ↦ by
    have hsep_t : ∀ j₁ j₂, j₁ ≠ j₂ →
        ∀ p ∈ periodicTorusMk L '' (B' j₁).toSet, ∀ q ∈ periodicTorusMk L '' (B' j₂).toSet,
          g ≤ dist p q := by
      rintro j₁ j₂ hne _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact hsep j₁ j₂ hne u hu v hv
    refine (sum_detectionTime_ge_of_separated (fun j ↦ periodicTorusMk L '' (B' j).toSet) hmin
      hsep_t (fun m ↦ Y m ω) (fun k ↦ cost₀ k ω) (fun _ ↦ le_rfl)).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [φ, detectionTime_def, detectionStep_apply, elapsedStepSum_def, cost₀]; rfl
  have halg : L ^ n / (4 * (256 * (n : ℝ)) ^ n * B.largestFacetArea) ≤
      (B.boxVolume / L ^ n) * (((M : ℝ) * ((M : ℝ) - 1) / 2) * g) := by
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_real
    have hs_pos : ∀ i : Fin n, 0 < s i := fun i ↦
      hmin.trans_le (B.minSideLength_le_sideLength (e.symm i))
    have hvol_pos : 0 < B.boxVolume := by
      rw [← hvolB]; exact Finset.prod_pos fun i _ ↦ hs_pos i
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
    have hfac_eq := boxVolume_eq_largestFacetArea_mul_minSideLength B
    have hfac_pos : 0 < B.largestFacetArea :=
      pos_of_mul_pos_left (hfac_eq ▸ hvol_pos) hmin.le
    have hprod_le : (∏ i : Fin n, (3 * s i + g)) ≤ (4 : ℝ) ^ n * B.boxVolume := by
      calc ∏ i : Fin n, (3 * s i + g)
          ≤ ∏ i : Fin n, (4 * s i) :=
            Finset.prod_le_prod₀
              (fun i _ ↦ by linarith [hs_pos i, hmin])
              (fun i _ ↦ by linarith [B.minSideLength_le_sideLength (e.symm i)])
        _ = (4 : ℝ) ^ n * ∏ i : Fin n, s i := by simp [Finset.prod_mul_distrib]
        _ = (4 : ℝ) ^ n * B.boxVolume := by rw [hvolB]
    have hM_lb2 : L ^ n / ((16 * Real.sqrt n) ^ n * B.boxVolume) ≤ (M : ℝ) := by
      have hden_pos : 0 < (4 * Real.sqrt n) ^ n * ∏ i : Fin n, (3 * s i + g) :=
        mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ by linarith [hs_pos i, hmin])
      have hden : (4 * Real.sqrt n) ^ n * (∏ i : Fin n, (3 * s i + g)) ≤
          (16 * Real.sqrt n) ^ n * B.boxVolume := by
        calc (4 * Real.sqrt n) ^ n * (∏ i : Fin n, (3 * s i + g))
            ≤ (4 * Real.sqrt n) ^ n * ((4 : ℝ) ^ n * B.boxVolume) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = (16 * Real.sqrt n) ^ n * B.boxVolume := by
              rw [← mul_assoc, ← mul_pow]; ring_nf
      exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden).trans hM_lb
    have hM_sq : (L ^ n / ((16 * Real.sqrt n) ^ n * B.boxVolume)) ^ 2 / 4 ≤
        (M : ℝ) * ((M : ℝ) - 1) / 2 := by
      have hM2' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have hsq := pow_le_pow_left₀ (by positivity) hM_lb2 2
      nlinarith
    have hsq_pow : ((16 * Real.sqrt n) ^ n) ^ 2 = (256 * (n : ℝ)) ^ n := by
      calc ((16 * Real.sqrt n) ^ n) ^ 2
          = ((16 * Real.sqrt n) ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
        _ = (256 * (n : ℝ)) ^ n := by
            rw [mul_pow, Real.sq_sqrt hn_real.le]; norm_num
    have hident :
        (B.boxVolume / L ^ n) * ((L ^ n / ((16 * Real.sqrt n) ^ n * B.boxVolume)) ^ 2 / 4 * g) =
          L ^ n / (4 * (256 * (n : ℝ)) ^ n * B.largestFacetArea) := by
      dsimp only [g]
      rw [div_pow, mul_pow, hsq_pow, ← pow_mul, mul_comm n 2, two_mul, pow_add, hfac_eq]
      have hpow_ne : (256 * (n : ℝ)) ^ n ≠ 0 := by positivity
      field_simp [hLpos.ne', hfac_pos.ne', hmin.ne', hpow_ne]
    rw [← hident]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_sq hmin.le)
      (div_nonneg hvol_pos.le (pow_pos hLpos n).le)
  have hY_meas : Measurable (fun ω m ↦ Y m ω) := Measurable.of_eval hY
  calc ENNReal.ofReal (L ^ n / (4 * (256 * (n : ℝ)) ^ n * B.largestFacetArea))
      ≤ ENNReal.ofReal (B.boxVolume / L ^ n) *
          ENNReal.ofReal (((M : ℝ) * ((M : ℝ) - 1) / 2) * g) := by
        rw [← ENNReal.ofReal_mul (div_nonneg B.boxVolume_nonneg (pow_pos hLpos n).le)]
        exact ENNReal.ofReal_le_ofReal halg
    _ ≤ ENNReal.ofReal (B.boxVolume / L ^ n) *
          ∫⁻ ω, (∑ j : Fin M, φ j (fun m ↦ Y m ω)) ∂P := by
        gcongr
        calc ENNReal.ofReal (((M : ℝ) * ((M : ℝ) - 1) / 2) * g)
            = ∫⁻ _, ENNReal.ofReal (((M : ℝ) * ((M : ℝ) - 1) / 2) * g) ∂P := by
              rw [lintegral_const, measure_univ, mul_one]
          _ ≤ _ := lintegral_mono hsum_pt
    _ = ∑ j : Fin M, periodicTorusUniform (Fin n) L (D j) * ∫⁻ ω, φ j (fun m ↦ Y m ω) ∂P := by
        rw [lintegral_finset_sum_aemeas _ (f := fun j ω ↦ φ j (fun m ↦ Y m ω))
          fun j _ ↦ ((hφ_meas j).comp hY_meas).aemeasurable, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hD_prob j]
    _ ≤ ∫⁻ ω, detectionTime cost₀
          (detectionStep (fun m ω ↦ x₀ ω + Y m ω) (periodicTorusMk L '' B.toSet)) ω ∂P :=
        sum_mul_lintegral_le_of_disjoint_indepFun hx₀ hY_meas hindep
          hD_meas hD_disj hφ_meas hpt
    _ ≤ meanDetectionTime P cost
          (detectionStep (fun m ω ↦ x₀ ω + Y m ω) (periodicTorusMk L '' S)) := by
        rw [← meanDetectionTime_def]
        exact (meanDetectionTime_mono_cost P _ fun k ω ↦ by
          simpa [cost₀, dist_add_left] using hcost k ω).trans
          (meanDetectionTime_mono_right P _ fun ω ↦ detectionStep_anti _ (Set.image_mono hSB) ω)

end SearchLowerBound

end PaperLib.Convex
