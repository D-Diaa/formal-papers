/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# Low-Incidence Lines in Three-Dimensional Homogeneous Point Sets

This module formalizes the Solymosi–Vu incidence theorem for `c₀`-homogeneous finite point sets
in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`), carried out under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Three-dimensional homogeneous point sets** (`PaperLib.Finset.IsHomogeneous3D`): a finite set
   `B ⊆ EuclideanSpace ℝ (Fin 3)` is `c₀`-homogeneous (`0 < c₀`) if `Metric.diam (B : Set _) ≤ 1`
   and every open ball `Metric.ball x δ` of radius `δ > 0` satisfying `#B * δ ^ 3 ≥ 1` contains at
   most `c₀ * #B * δ ^ 3` points of `B`. Any nonempty `c₀`-homogeneous set satisfies `1 ≤ c₀`,
   and the `2 × 2 × 2` cube `{0, 1 / 2} ^ 3` separates `c₀ = 8` from `c₀ = 7`.
2. **Single-line incidence bound** (`PaperLib.Finset.IsHomogeneous3D.ncard_inter_line_le`): every
   affine line `L` (with `Module.finrank ℝ L.direction ≤ 1`) meets a `c₀`-homogeneous set `B` in at
   most `4 * c₀ * (#B) ^ (1 / 3)` points.
3. **Rich-line cardinality bound** (`PaperLib.Finset.IsHomogeneous3D.ncard_richLines_le`): for
   every `k ≥ 2`, the family `PaperLib.Finset.richLines B k` of distinct affine lines spanned by
   pairs of points of `B` containing at least `k` points of `B` has cardinality at most
   `2 ^ 16 * c₀ ^ 4 * (#B) ^ 2 / k ^ 4`.
4. **Low-incidence pairs** (`PaperLib.Finset.IsHomogeneous3D.ncard_low_incidence_pairs_ge`): for
   every set `F` of ordered pairs of distinct points of `B`, at least `#F / 2` pairs `(a, b) ∈ F`
   span affine lines `affineSpan ℝ {a, b}` containing at most `1024 * c₀ ^ 2 * #B / √(#F)` points
   of `B`.

## Main definitions

* `PaperLib.Finset.IsHomogeneous3D`: `c₀`-homogeneity for finite subsets of
  `EuclideanSpace ℝ (Fin 3)`.
* `PaperLib.Finset.richLines`: family of affine lines spanned by `B` containing at least `k`
  points of `B`.

## Main results

* `PaperLib.Finset.IsHomogeneous3D.one_le_const`: lower bound `1 ≤ c₀` for nonempty
  `c₀`-homogeneous sets.
* `PaperLib.Finset.IsHomogeneous3D.ncard_ball_le_const`: uniform `c₀` bound on balls of radius
  `δ` with `#B * δ ^ 3 ≤ 1`.
* `PaperLib.Finset.IsHomogeneous3D.ncard_inter_line_le`: single-line `4 * c₀ * (#B) ^ (1 / 3)`
  bound.
* `PaperLib.Finset.richLines_finite`, `PaperLib.Finset.IsHomogeneous3D.ncard_richLines_le`:
  finiteness and `2 ^ 16 * c₀ ^ 4 * (#B) ^ 2 / k ^ 4` bound on `k`-rich lines.
* `PaperLib.Finset.IsHomogeneous3D.ncard_low_incidence_pairs_ge`: Solymosi–Vu low-incidence pair
  theorem.
* `PaperLib.Finset.exists_isHomogeneous3D_and_not_cube`: positive (`c₀ = 8`) and negative
  (`c₀ = 7`) witnesses on the `2 × 2 × 2` cube `{0, 1 / 2} ^ 3`.

## References

* J. Solymosi and V. H. Vu, *Near optimal bounds for the Erdős distinct distances problem in high
  dimensions*, Combinatorica 28 (2008), no. 1, 113–125, `doi:10.1007/s00493-008-2099-1`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006, Chapter 8, `doi:10.1017/cbo9780511755149`.
* S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed., Springer,
  2011, `doi:10.1007/978-3-642-17364-6`.
* G. Elekes, *On the number of sums and products*, Acta Arithmetica 81 (1997), no. 4, 365–367,
  `doi:10.4064/aa-81-4-365-367`.
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.Finset

section Homogeneous3D

/-- A finite subset `B ⊆ EuclideanSpace ℝ (Fin 3)` is *`c₀`-homogeneous* if `0 < c₀`,
`Metric.diam (B : Set _) ≤ 1`, and every open ball `Metric.ball x δ` of radius `δ > 0` with
`1 ≤ #B * δ ^ 3` contains at most `c₀ * #B * δ ^ 3` points of `B`. -/
@[expose]
def IsHomogeneous3D (c₀ : ℝ) (B : Finset (EuclideanSpace ℝ (Fin 3))) : Prop :=
  0 < c₀ ∧ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 3))) ≤ 1 ∧
  ∀ (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ), 0 < δ → 1 ≤ (#B : ℝ) * δ ^ 3 →
    (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ).ncard : ℝ) ≤
      c₀ * (#B : ℝ) * δ ^ 3

/-- Definitional unfolding of `PaperLib.Finset.IsHomogeneous3D`. -/
theorem isHomogeneous3D_def (c₀ : ℝ) (B : Finset (EuclideanSpace ℝ (Fin 3))) :
    IsHomogeneous3D c₀ B =
      (0 < c₀ ∧ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 3))) ≤ 1 ∧
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ), 0 < δ → 1 ≤ (#B : ℝ) * δ ^ 3 →
        (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ).ncard : ℝ) ≤
          c₀ * (#B : ℝ) * δ ^ 3) :=
  rfl

/-- Characterization of `PaperLib.Finset.IsHomogeneous3D`. -/
theorem isHomogeneous3D_iff {c₀ : ℝ} {B : Finset (EuclideanSpace ℝ (Fin 3))} :
    IsHomogeneous3D c₀ B ↔
      0 < c₀ ∧ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 3))) ≤ 1 ∧
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ), 0 < δ → 1 ≤ (#B : ℝ) * δ ^ 3 →
        (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ).ncard : ℝ) ≤
          c₀ * (#B : ℝ) * δ ^ 3 :=
  Iff.rfl

/-- Positivity of the homogeneity constant `c₀`. -/
theorem IsHomogeneous3D.pos {c₀ : ℝ} {B : Finset (EuclideanSpace ℝ (Fin 3))}
    (hB : IsHomogeneous3D c₀ B) : 0 < c₀ :=
  hB.1

/-- Diameter bound for a `c₀`-homogeneous point set. -/
theorem IsHomogeneous3D.diam_le_one {c₀ : ℝ} {B : Finset (EuclideanSpace ℝ (Fin 3))}
    (hB : IsHomogeneous3D c₀ B) : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 3))) ≤ 1 :=
  hB.2.1

/-- Ball-occupancy bound for a `c₀`-homogeneous point set when `1 ≤ #B * δ ^ 3`. -/
theorem IsHomogeneous3D.ncard_inter_ball_le {c₀ : ℝ} {B : Finset (EuclideanSpace ℝ (Fin 3))}
    (hB : IsHomogeneous3D c₀ B) (x : EuclideanSpace ℝ (Fin 3)) {δ : ℝ} (hδ : 0 < δ)
    (hscale : 1 ≤ (#B : ℝ) * δ ^ 3) :
    (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ).ncard : ℝ) ≤
      c₀ * (#B : ℝ) * δ ^ 3 :=
  hB.2.2 x δ hδ hscale

/-- The empty set is `c₀`-homogeneous if and only if `0 < c₀`. -/
@[simp]
theorem isHomogeneous3D_empty_iff {c₀ : ℝ} :
    IsHomogeneous3D c₀ ∅ ↔ 0 < c₀ := by
  refine ⟨fun h ↦ h.pos, fun hc₀ ↦ ⟨hc₀, ?_, ?_⟩⟩
  · simp
  · intro _ _ _ hscale
    simp only [card_empty, Nat.cast_zero, zero_mul] at hscale
    linarith

/-- Monotonicity of `c₀`-homogeneity in the constant `c₀`. -/
@[gcongr]
theorem IsHomogeneous3D.mono {c₀ c₁ : ℝ} {B : Finset (EuclideanSpace ℝ (Fin 3))}
    (hc : c₀ ≤ c₁) (hB : IsHomogeneous3D c₀ B) : IsHomogeneous3D c₁ B := by
  refine ⟨lt_of_lt_of_le hB.pos hc, hB.diam_le_one, fun x δ hδ hscale ↦ ?_⟩
  have hle : c₀ * (#B : ℝ) * δ ^ 3 ≤ c₁ * (#B : ℝ) * δ ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
      (pow_nonneg hδ.le 3)
  exact le_trans (hB.ncard_inter_ball_le x hδ hscale) hle

/-- The family of distinct affine lines in `ℝ³` spanned by pairs of distinct points of `B` that
contain at least `k` points of `B`. -/
@[expose]
def richLines (B : Finset (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :=
  {L | (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    k ≤ ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ (L : Set (EuclideanSpace ℝ (Fin 3)))).ncard}

/-- Definitional unfolding of `PaperLib.Finset.richLines`. -/
theorem richLines_def (B : Finset (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    richLines B k =
      {L | (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        k ≤ ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ (L : Set (EuclideanSpace ℝ (Fin 3)))).ncard} :=
  rfl

/-- Membership characterization for `PaperLib.Finset.richLines`. -/
theorem mem_richLines_iff {B : Finset (EuclideanSpace ℝ (Fin 3))} {k : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} :
    L ∈ richLines B k ↔
      (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      k ≤ ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ (L : Set (EuclideanSpace ℝ (Fin 3)))).ncard :=
  Iff.rfl

/-- No rich lines are spanned by the empty set. -/
@[simp]
theorem richLines_empty (k : ℕ) : richLines ∅ k = ∅ := by
  ext L
  simp [mem_richLines_iff]

/-- Antitonicity of `richLines B k` in the threshold `k`. -/
@[gcongr]
theorem richLines_antitone (B : Finset (EuclideanSpace ℝ (Fin 3))) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    richLines B k₂ ⊆ richLines B k₁ := fun _ hL ↦ ⟨hL.1, le_trans hk hL.2⟩

/-- Finiteness of the family of `k`-rich lines spanned by a finite set `B`. -/
theorem richLines_finite (B : Finset (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    (richLines B k).Finite := by
  have hsub :
      richLines B k ⊆
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3)))) ''
          ((B ×ˢ B : Finset _) : Set _) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact ⟨(a, b), mem_coe.mpr (mem_product.mpr ⟨ha, hb⟩), rfl⟩
  exact ((B ×ˢ B).finite_toSet.image _).subset hsub

/-- Helper: `(s ^ (-(1 / 3 : ℝ))) ^ 3 = s⁻¹` for `0 < s`. -/
private theorem rpow_neg_one_third_cube {s : ℝ} (hs : 0 < s) :
    (s ^ (-(1 : ℝ) / 3)) ^ 3 = s⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  norm_num
  exact Real.rpow_neg_one s

/-- Helper: `(s ^ (1 / 3 : ℝ)) ^ 3 = s` for `0 ≤ s`. -/
private theorem rpow_one_third_cube {s : ℝ} (hs : 0 ≤ s) :
    (s ^ ((1 : ℝ) / 3)) ^ 3 = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
  norm_num

/-- Helper: two reals with equal floor lie at distance strictly less than `1`. -/
private theorem abs_sub_lt_one_of_floor_eq {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x - y| < 1 := by
  have hx_lo : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hx_hi : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hy_lo : (⌊x⌋ : ℝ) ≤ y := h ▸ Int.floor_le y
  have hy_hi : y < (⌊x⌋ : ℝ) + 1 := h ▸ Int.lt_floor_add_one y
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Helper: cardinality of the intersection of a `Finset` and a `Set`. -/
private theorem ncard_coe_inter_set {α : Type*} (B : Finset α) (S : Set α)
    [DecidablePred (· ∈ S)] :
    ((B : Set α) ∩ S).ncard = #(B.filter (· ∈ S)) := by
  have hcoe : ((B.filter (· ∈ S) : Finset α) : Set α) = (B : Set α) ∩ S := by
    ext x
    simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- For a nonempty `c₀`-homogeneous set `B`, we have `1 ≤ c₀`. -/
theorem IsHomogeneous3D.one_le_const {c₀ : ℝ} {B : Finset (EuclideanSpace ℝ (Fin 3))}
    (hB : IsHomogeneous3D c₀ B) (hne : B.Nonempty) :
    1 ≤ c₀ := by
  have hs_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hne.card_pos
  obtain ⟨x, hx⟩ := hne
  set δ₀ : ℝ := (#B : ℝ) ^ (-(1 : ℝ) / 3)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hs_pos _
  have hprod : (#B : ℝ) * δ₀ ^ 3 = 1 := by
    rw [rpow_neg_one_third_cube hs_pos, mul_inv_cancel₀ hs_pos.ne']
  have hball := hB.ncard_inter_ball_le x hδ₀_pos (le_of_eq hprod.symm)
  rw [mul_assoc, hprod, mul_one] at hball
  have hx_mem : x ∈ (B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ₀ :=
    ⟨mem_coe.mpr hx, Metric.mem_ball_self hδ₀_pos⟩
  have h1 : 1 ≤ ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ₀).ncard :=
    Set.ncard_pos (B.finite_toSet.inter_of_left _) |>.mpr ⟨x, hx_mem⟩
  have h1R : (1 : ℝ) ≤ (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ₀).ncard : ℝ) := by
    exact_mod_cast h1
  exact le_trans h1R hball

/-- For any nonempty `c₀`-homogeneous set `B`, any `x`, and any `δ` with `#B * δ ^ 3 ≤ 1`,
`Metric.ball x δ` contains at most `c₀` points of `B`. -/
theorem IsHomogeneous3D.ncard_ball_le_const {c₀ : ℝ}
    {B : Finset (EuclideanSpace ℝ (Fin 3))} (hB : IsHomogeneous3D c₀ B) (hne : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin 3)) {δ : ℝ} (hsmall : (#B : ℝ) * δ ^ 3 ≤ 1) :
    (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ).ncard : ℝ) ≤ c₀ := by
  have hs_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hne.card_pos
  set δ₀ : ℝ := (#B : ℝ) ^ (-(1 : ℝ) / 3)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hs_pos _
  have hprod : (#B : ℝ) * δ₀ ^ 3 = 1 := by
    rw [rpow_neg_one_third_cube hs_pos, mul_inv_cancel₀ hs_pos.ne']
  have hle : δ ≤ δ₀ := by
    by_contra hgt
    push Not at hgt
    have hpow : δ₀ ^ 3 < δ ^ 3 := pow_lt_pow_left₀ hgt hδ₀_pos.le (by decide)
    have : (#B : ℝ) * δ₀ ^ 3 < (#B : ℝ) * δ ^ 3 := mul_lt_mul_of_pos_left hpow hs_pos
    linarith
  have hsub :
      (B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ ⊆
        (B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ₀ :=
    Set.inter_subset_inter_right _ (Metric.ball_subset_ball hle)
  have hcard_le :
      ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ).ncard ≤
        ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ₀).ncard :=
    Set.ncard_le_ncard hsub (B.finite_toSet.inter_of_left _)
  have hball := hB.ncard_inter_ball_le x hδ₀_pos (le_of_eq hprod.symm)
  rw [mul_assoc, hprod, mul_one] at hball
  exact le_trans (Nat.cast_le.mpr hcard_le) hball

/-- Helper: every point `p` on an affine subspace `L` of direction dimension `≤ 1` containing two
distinct points `a ≠ b` satisfies `p = a + inner ℝ (p - a) u • u` for
`u = ‖b - a‖⁻¹ • (b - a)`. -/
private theorem eq_add_inner_smul_of_mem_line
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hdim : Module.finrank ℝ L.direction ≤ 1)
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    let u : EuclideanSpace ℝ (Fin 3) := (‖b - a‖)⁻¹ • (b - a)
    ‖u‖ = 1 ∧ ∀ p ∈ L, p = a + (inner ℝ (p - a) u) • u := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnorm_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hba_ne
  let u : EuclideanSpace ℝ (Fin 3) := (‖b - a‖)⁻¹ • (b - a)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hu_mem : u ∈ L.direction := by
    have hba_mem : b - a ∈ L.direction := AffineSubspace.vsub_mem_direction hb ha
    exact L.direction.smul_mem _ hba_mem
  have hspan_le : Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 3))) ≤ L.direction :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hspan_rank :
      Module.finrank ℝ (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 3)))) = 1 :=
    finrank_span_singleton hu_ne
  have hdir_rank : Module.finrank ℝ L.direction = 1 := by
    have hle : Module.finrank ℝ (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 3)))) ≤
        Module.finrank ℝ L.direction := Submodule.finrank_mono hspan_le
    omega
  have hspan_eq : Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 3))) = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_rank.trans hdir_rank.symm)
  refine ⟨hu_norm, fun p hp ↦ ?_⟩
  have hpa : p - a ∈ Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hspan_eq]
    exact AffineSubspace.vsub_mem_direction hp ha
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hpa
  have hinner : inner ℝ (p - a) u = c := by
    rw [← hc, inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
    simp
  rw [hinner, hc]
  abel

/-- Helper: `Module.finrank ℝ (affineSpan ℝ {a, b}).direction ≤ 1`. -/
private theorem finrank_direction_affineSpan_pair_le_one (a b : EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))).direction ≤ 1 := by
  rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
  by_cases hab : a - b = 0
  · rw [hab, Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton hab]

/-- Helper: two distinct points on a line `affineSpan ℝ {a, b}` determine the same line. -/
private theorem affineSpan_pair_eq_of_mem_of_ne {a b p q : EuclideanSpace ℝ (Fin 3)}
    (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))))
    (hq : q ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))) :
    affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3))) =
      affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hle : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3))) ≤
      affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [affineSpan_le]
    rintro x (rfl | rfl) <;> assumption
  have hdir_le :
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3)))).direction ≤
        (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))).direction :=
    AffineSubspace.direction_le hle
  have hrank1 :
      Module.finrank ℝ (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3)))).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (sub_ne_zero.mpr hpq)
  have hrank2 :
      Module.finrank ℝ (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (sub_ne_zero.mpr hab)
  have hdir_eq := Submodule.eq_of_le_of_finrank_eq hdir_le (hrank1.trans hrank2.symm)
  ext x
  have hp_mem : p ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3))) :=
    subset_affineSpan ℝ _ (by simp)
  constructor
  · exact fun hx ↦ hle hx
  · intro hx
    have hv : x -ᵥ p ∈ (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3)))).direction := by
      rw [hdir_eq]
      exact AffineSubspace.vsub_mem_direction hx hp
    have := AffineSubspace.vadd_mem_of_mem_direction hv hp_mem
    simpa [vsub_vadd] using this

/-- **Single-line incidence bound**: every affine line `L` (with `Module.finrank ℝ L.direction ≤ 1`)
meets a `c₀`-homogeneous finite point set `B ⊆ ℝ³` in at most `4 * c₀ * (#B) ^ (1 / 3)` points. -/
theorem IsHomogeneous3D.ncard_inter_line_le {c₀ : ℝ}
    {B : Finset (EuclideanSpace ℝ (Fin 3))} (hB : IsHomogeneous3D c₀ B)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (hdim : Module.finrank ℝ L.direction ≤ 1) :
    (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ (L : Set (EuclideanSpace ℝ (Fin 3)))).ncard : ℝ) ≤
      4 * c₀ * (#B : ℝ) ^ ((1 : ℝ) / 3) := by
  classical
  -- Step 1: Handle the empty set and lines with at most one point of `B`.
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  have hc₀_ge : 1 ≤ c₀ := hB.one_le_const hne
  have hs_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hs_ge_one : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hne.card_pos
  have hs13_ge : (1 : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hs_ge_one (by norm_num)
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := B.filter fun p ↦ p ∈ L
  rw [ncard_coe_inter_set B (L : Set (EuclideanSpace ℝ (Fin 3)))]
  change (#P : ℝ) ≤ _
  by_cases hP_le : #P ≤ 1
  · have hP_R : (#P : ℝ) ≤ 1 := by exact_mod_cast hP_le
    nlinarith
  · -- Step 2: Parametrize `B ∩ L` by arclength along a unit direction vector `u`.
    push Not at hP_le
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hP_le
    have haB : a ∈ B := (mem_filter.mp ha).1
    have haL : a ∈ L := (mem_filter.mp ha).2
    have hbL : b ∈ L := (mem_filter.mp hb).2
    obtain ⟨hu_norm, hparam⟩ := eq_add_inner_smul_of_mem_line hdim haL hbL hab
    let u : EuclideanSpace ℝ (Fin 3) := (‖b - a‖)⁻¹ • (b - a)
    let t : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ inner ℝ (p - a) u
    have hdist_eq : ∀ p ∈ P, ∀ q ∈ P, dist p q = |t p - t q| := by
      intro p hp q hq
      have hp_eq := hparam p (mem_filter.mp hp).2
      have hq_eq := hparam q (mem_filter.mp hq).2
      conv_lhs => rw [dist_eq_norm, hp_eq, hq_eq]
      have hsub : (a + t p • u) - (a + t q • u) = (t p - t q) • u := by
        rw [sub_smul]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    have ht_bound : ∀ p ∈ P, |t p| ≤ 1 := by
      intro p hp
      have hp_eq := hparam p (mem_filter.mp hp).2
      have hpa : dist p a = |t p| := by
        conv_lhs => rw [dist_eq_norm, hp_eq]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
      rw [← hpa]
      exact le_trans (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
        (mem_coe.mpr (mem_filter.mp hp).1) (mem_coe.mpr haB)) hB.diam_le_one
    -- Step 3: Partition `t(P)` into `δ₀`-intervals of scale `δ₀ = (#B)^(-1/3)` and apply
    -- homogeneity on each nonempty fiber.
    set δ₀ : ℝ := (#B : ℝ) ^ (-(1 : ℝ) / 3)
    have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hs_pos _
    have hinv_δ₀ : 1 / δ₀ = (#B : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [one_div]
      dsimp only [δ₀]
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hs_pos.le, inv_inv]
    set N : ℕ := ⌊1 / δ₀⌋₊
    have hN_le : (N : ℝ) ≤ 1 / δ₀ := Nat.floor_le (div_nonneg zero_le_one hδ₀_pos.le)
    have hlt_N1 : 1 / δ₀ < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ₀)
    let I : Finset ℤ := Finset.Icc (-(N : ℤ) - 1) (N : ℤ)
    have hmaps : ∀ p ∈ P, ⌊t p / δ₀⌋ ∈ I := by
      intro p hp
      rw [Finset.mem_Icc]
      have habs : |t p / δ₀| ≤ 1 / δ₀ := by
        rw [abs_div, abs_of_pos hδ₀_pos]
        exact div_le_div_of_nonneg_right (ht_bound p hp) hδ₀_pos.le
      rw [abs_le] at habs
      refine ⟨Int.le_floor.mpr ?_, ?_⟩
      · push_cast
        linarith
      · have hlt : t p / δ₀ < ((N : ℤ) + 1 : ℤ) := by
          push_cast
          linarith
        have hfl := Int.floor_lt.mpr hlt
        omega
    have hfiber_le : ∀ m ∈ I, (#(P.filter fun p ↦ ⌊t p / δ₀⌋ = m) : ℝ) ≤ c₀ := by
      intro m _
      rcases (P.filter fun p ↦ ⌊t p / δ₀⌋ = m).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
      · rw [hemp, card_empty, Nat.cast_zero]
        exact hB.pos.le
      · have hp₀P : p₀ ∈ P := (mem_filter.mp hp₀).1
        have hp₀m : ⌊t p₀ / δ₀⌋ = m := (mem_filter.mp hp₀).2
        have hsub :
            ((P.filter fun p ↦ ⌊t p / δ₀⌋ = m) : Set (EuclideanSpace ℝ (Fin 3))) ⊆
              (B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball p₀ δ₀ := by
          intro p hp
          rw [mem_coe, mem_filter] at hp
          refine ⟨mem_coe.mpr (mem_filter.mp hp.1).1, ?_⟩
          rw [Metric.mem_ball, hdist_eq p hp.1 p₀ hp₀P]
          have hdiff : |t p / δ₀ - t p₀ / δ₀| < 1 :=
            abs_sub_lt_one_of_floor_eq (hp.2.trans hp₀m.symm)
          rw [← sub_div, abs_div, abs_of_pos hδ₀_pos, div_lt_one hδ₀_pos] at hdiff
          exact hdiff
        have hnc :
            #(P.filter fun p ↦ ⌊t p / δ₀⌋ = m) ≤
              ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball p₀ δ₀).ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (B.finite_toSet.inter_of_left _)
        have hprod : (#B : ℝ) * δ₀ ^ 3 ≤ 1 := by
          rw [rpow_neg_one_third_cube hs_pos, mul_inv_cancel₀ hs_pos.ne']
        exact le_trans (Nat.cast_le.mpr hnc) (hB.ncard_ball_le_const hne p₀ hprod)
    have hsum_card : #P = ∑ m ∈ I, #(P.filter fun p ↦ ⌊t p / δ₀⌋ = m) :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hI_card : (#I : ℝ) = 2 * (N : ℝ) + 2 := by
      have hcard : #I = 2 * N + 2 := by
        dsimp only [I]
        rw [Int.card_Icc]
        omega
      exact_mod_cast hcard
    calc
      (#P : ℝ) = ∑ m ∈ I, (#(P.filter fun p ↦ ⌊t p / δ₀⌋ = m) : ℝ) := by exact_mod_cast hsum_card
      _ ≤ ∑ _m ∈ I, c₀ := sum_le_sum hfiber_le
      _ = (#I : ℝ) * c₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (N : ℝ) + 2) * c₀ := by rw [hI_card]
      _ ≤ (4 * (1 / δ₀)) * c₀ := by
          have hI_le : 2 * (N : ℝ) + 2 ≤ 4 * (1 / δ₀) := by linarith [hinv_δ₀]
          exact mul_le_mul_of_nonneg_right hI_le hB.pos.le
      _ = 4 * c₀ * (#B : ℝ) ^ ((1 : ℝ) / 3) := by rw [hinv_δ₀]; ring

/-- Helper: a monotone integer sequence `f : Fin (m + 1) → ℤ` changes value at most
`f (Fin.last m) - f 0` times. -/
private theorem card_filter_change_le_of_monotone {m : ℕ} {f : Fin (m + 1) → ℤ}
    (hf : Monotone f) :
    (#(Finset.univ.filter fun j : Fin m ↦ f j.castSucc ≠ f j.succ) : ℤ) ≤
      f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
      have hstep :
          ∑ j : Fin (n + 1), (if f j.castSucc ≠ f j.succ then (1 : ℤ) else 0) =
            (∑ j : Fin n, if f j.castSucc.castSucc ≠ f j.succ.castSucc then (1 : ℤ) else 0) +
              (if f (Fin.last n).castSucc ≠ f (Fin.last (n + 1)) then (1 : ℤ) else 0) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      have hg' : Monotone (fun i : Fin (n + 1) ↦ f i.castSucc) :=
        fun a b hab ↦ hf (Fin.castSucc_le_castSucc_iff.mpr hab)
      have hih := ih hg'
      rw [Finset.sum_boole] at hstep
      have hlast_le :
          (if f (Fin.last n).castSucc ≠ f (Fin.last (n + 1)) then (1 : ℤ) else 0) ≤
            f (Fin.last (n + 1)) - f (Fin.last n).castSucc := by
        have hle : f (Fin.last n).castSucc ≤ f (Fin.last (n + 1)) := hf (Fin.le_last _)
        split_ifs with hne <;> omega
      have hih_eq :
          ∑ j : Fin n, (if f j.castSucc.castSucc ≠ f j.succ.castSucc then (1 : ℤ) else 0) =
            (#(Finset.univ.filter fun j : Fin n ↦ f j.castSucc.castSucc ≠ f j.succ.castSucc) :
              ℤ) := by
        rw [Finset.sum_boole]
      rw [hstep, hih_eq]
      have h0 : f (0 : Fin (n + 1)).castSucc = f 0 := rfl
      linarith [hih, hlast_le, h0]

/-- Helper: a monotone or antitone integer sequence `f : Fin (m + 1) → ℤ` changes value at most
`|f (Fin.last m) - f 0|` times. -/
private theorem card_filter_change_le_abs {m : ℕ} {f : Fin (m + 1) → ℤ}
    (hf : Monotone f ∨ Antitone f) :
    (#(Finset.univ.filter fun j : Fin m ↦ f j.castSucc ≠ f j.succ) : ℤ) ≤
      |f (Fin.last m) - f 0| := by
  rcases hf with hmono | hanti
  · exact le_trans (card_filter_change_le_of_monotone hmono) (le_abs_self _)
  · have hmono : Monotone (fun i ↦ -f i) := fun a b hab ↦ neg_le_neg (hanti hab)
    have hfilt :
        (Finset.univ.filter fun j : Fin m ↦ f j.castSucc ≠ f j.succ) =
          (Finset.univ.filter fun j : Fin m ↦ -f j.castSucc ≠ -f j.succ) := by
      ext j
      simp [neg_inj]
    rw [hfilt]
    calc
      (#(Finset.univ.filter fun j : Fin m ↦ -f j.castSucc ≠ -f j.succ) : ℤ)
        ≤ -f (Fin.last m) - (-f 0) := card_filter_change_le_of_monotone hmono
      _ = -(f (Fin.last m) - f 0) := by ring
      _ ≤ |f (Fin.last m) - f 0| := neg_le_abs _

/-- Two points in the same `r`-grid cell of `ℝ³` have Euclidean distance strictly less than
`2 * r` (since `√3 < 2`). -/
private theorem dist_lt_two_mul_of_floor_eq {r : ℝ} (hr : 0 < r)
    {p q : EuclideanSpace ℝ (Fin 3)} (hfloor : ∀ i : Fin 3, ⌊p i / r⌋ = ⌊q i / r⌋) :
    dist q p < 2 * r := by
  rw [PiLp.dist_eq_of_L2]
  have hsq_lt : ∑ i : Fin 3, dist (q i) (p i) ^ 2 < (2 * r) ^ 2 := by
    have heach : ∀ i : Fin 3, dist (q i) (p i) ^ 2 < r ^ 2 := by
      intro i
      have hdiv : |q i / r - p i / r| < 1 := abs_sub_lt_one_of_floor_eq (hfloor i).symm
      rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at hdiv
      rw [Real.dist_eq]
      nlinarith [abs_nonneg (q i - p i), sq_abs (q i - p i)]
    calc
      ∑ i : Fin 3, dist (q i) (p i) ^ 2 < ∑ _i : Fin 3, r ^ 2 :=
        Finset.sum_lt_sum_of_nonempty ⟨0, mem_univ 0⟩ fun i _ ↦ heach i
      _ = 3 * r ^ 2 := by simp
      _ < (2 * r) ^ 2 := by nlinarith
  calc
    Real.sqrt (∑ i : Fin 3, dist (q i) (p i) ^ 2)
      < Real.sqrt ((2 * r) ^ 2) :=
        Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq_lt
    _ = 2 * r := Real.sqrt_sq (by positivity)

/-- Trivial rich-line cardinality bound for `2 ≤ k < 16`, using `#(richLines B k) ≤ (#B) ^ 2`. -/
private theorem IsHomogeneous3D.ncard_richLines_le_of_lt_sixteen {c₀ : ℝ}
    {B : Finset (EuclideanSpace ℝ (Fin 3))} (hB : IsHomogeneous3D c₀ B) (hne : B.Nonempty)
    {k : ℕ} (hk : 2 ≤ k) (hk16 : k < 16) :
    ((richLines B k).ncard : ℝ) ≤ (2 : ℝ) ^ 16 * c₀ ^ 4 * (#B : ℝ) ^ 2 / (k : ℝ) ^ 4 := by
  have hc₀_ge : 1 ≤ c₀ := hB.one_le_const hne
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let S : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := B ×ˢ B
  have hsub :
      richLines B k ⊆
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3)))) '' (S : Set _) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact ⟨(a, b), mem_coe.mpr (mem_product.mpr ⟨ha, hb⟩), rfl⟩
  have hle_s2 : (richLines B k).ncard ≤ (#B) ^ 2 := by
    calc
      (richLines B k).ncard
        ≤ ((fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3)))) '' (S : Set _)).ncard :=
          Set.ncard_le_ncard hsub (S.finite_toSet.image _)
      _ ≤ (S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).ncard :=
          Set.ncard_image_le S.finite_toSet
      _ = #S := Set.ncard_coe_finset S
      _ = (#B) ^ 2 := by rw [card_product, sq]
  have hk4_le : (k : ℝ) ^ 4 ≤ (2 : ℝ) ^ 16 * c₀ ^ 4 := by
    have hk15 : (k : ℝ) ≤ 15 := by exact_mod_cast (show k ≤ 15 by omega)
    have hc4 : (1 : ℝ) ≤ c₀ ^ 4 := one_le_pow₀ hc₀_ge
    have hk4_15 : (k : ℝ) ^ 4 ≤ 15 ^ 4 := pow_le_pow_left₀ hk_pos.le hk15 4
    nlinarith
  have hle_s2R : ((richLines B k).ncard : ℝ) ≤ (#B : ℝ) ^ 2 := by exact_mod_cast hle_s2
  rw [le_div_iff₀ (pow_pos hk_pos 4)]
  calc
    ((richLines B k).ncard : ℝ) * (k : ℝ) ^ 4
      ≤ (#B : ℝ) ^ 2 * ((2 : ℝ) ^ 16 * c₀ ^ 4) :=
        mul_le_mul hle_s2R hk4_le (pow_nonneg hk_pos.le 4) (sq_nonneg _)
    _ = (2 : ℝ) ^ 16 * c₀ ^ 4 * (#B : ℝ) ^ 2 := by ring

/-- Along an ordered monotone parametrization `pt j = a + emb j • u` of points inside a diameter-`1`
set, each coordinate's `r`-grid floor changes at most `1 / r + 1` times. -/
private theorem card_grid_coord_changes_le {m : ℕ} {r : ℝ} (hr : 0 < r)
    {a u : EuclideanSpace ℝ (Fin 3)} {emb : Fin (m + 1) ↪o ℝ}
    (hdiam : dist (a + emb (Fin.last m) • u) (a + emb 0 • u) ≤ 1) (i : Fin 3) :
    (#(Finset.univ.filter fun j : Fin m ↦
      ⌊(a + emb j.castSucc • u) i / r⌋ ≠ ⌊(a + emb j.succ • u) i / r⌋) : ℝ) ≤ 1 / r + 1 := by
  let f : Fin (m + 1) → ℤ := fun j ↦ ⌊(a + emb j • u) i / r⌋
  have hmono_or : Monotone f ∨ Antitone f := by
    rcases le_total 0 (u i) with hui | hui
    · left
      intro j₁ j₂ hj
      apply Int.floor_mono
      apply div_le_div_of_nonneg_right _ hr.le
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right (emb.monotone hj) hui]
    · right
      intro j₁ j₂ hj
      apply Int.floor_mono
      apply div_le_div_of_nonneg_right _ hr.le
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonpos_right (emb.monotone hj) hui]
  have hchR : (#(Finset.univ.filter fun j : Fin m ↦ f j.castSucc ≠ f j.succ) : ℝ) ≤
      |(f (Fin.last m) : ℝ) - (f 0 : ℝ)| := by
    exact_mod_cast card_filter_change_le_abs hmono_or
  have hdiff_coord : |(a + emb (Fin.last m) • u) i - (a + emb 0 • u) i| ≤ 1 := by
    have hle_norm :
        |(a + emb (Fin.last m) • u) i - (a + emb 0 • u) i| ≤
          dist (a + emb (Fin.last m) • u) (a + emb 0 • u) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le ((a + emb (Fin.last m) • u) - (a + emb 0 • u)) i
    exact le_trans hle_norm hdiam
  have hdiff_div :
      |(a + emb (Fin.last m) • u) i / r - (a + emb 0 • u) i / r| ≤ 1 / r := by
    rw [← sub_div, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right hdiff_coord hr.le
  have hfloor_diff : |(f (Fin.last m) : ℝ) - (f 0 : ℝ)| ≤ 1 / r + 1 := by
    dsimp only [f]
    have hlast_lo := Int.floor_le ((a + emb (Fin.last m) • u) i / r)
    have hlast_hi := Int.lt_floor_add_one ((a + emb (Fin.last m) • u) i / r)
    have hzero_lo := Int.floor_le ((a + emb 0 • u) i / r)
    have hzero_hi := Int.lt_floor_add_one ((a + emb 0 • u) i / r)
    rw [abs_le] at hdiff_div ⊢
    constructor <;> linarith
  exact le_trans hchR hfloor_diff

/-- Every `k`-rich line (`k ≥ 16`) in a `c₀`-homogeneous set `B ⊆ ℝ³` contributes at least `k / 2`
distinct ordered pairs `(p, q)` of distinct points on `B ∩ L` at distance `< 24 / k`. -/
private theorem IsHomogeneous3D.exists_closePairs_on_richLine {c₀ : ℝ}
    {B : Finset (EuclideanSpace ℝ (Fin 3))} (hB : IsHomogeneous3D c₀ B) {k : ℕ} (hk16 : 16 ≤ k)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hL : L ∈ richLines B k) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      E ⊆ (B ×ˢ B).filter (fun p ↦ p.1 ≠ p.2 ∧ dist p.2 p.1 < 2 * (12 / (k : ℝ))) ∧
      (∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ L) ∧
      ((k : ℝ) / 2) ≤ (#E : ℝ) := by
  classical
  set r : ℝ := 12 / (k : ℝ)
  have hr_pos : 0 < r := by positivity
  let g : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℤ) := fun p i ↦ ⌊p i / r⌋
  obtain ⟨⟨a, _, b, _, hab, hL_eq⟩, hkL⟩ := hL
  have hdimL : Module.finrank ℝ L.direction ≤ 1 := by
    rw [hL_eq]; exact finrank_direction_affineSpan_pair_le_one a b
  have haL : a ∈ L := by rw [hL_eq]; exact subset_affineSpan ℝ _ (by simp)
  have hbL : b ∈ L := by rw [hL_eq]; exact subset_affineSpan ℝ _ (by simp)
  obtain ⟨hu_norm, hparam⟩ := eq_add_inner_smul_of_mem_line hdimL haL hbL hab
  let u : EuclideanSpace ℝ (Fin 3) := (‖b - a‖)⁻¹ • (b - a)
  let t : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ inner ℝ (p - a) u
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := B.filter fun p ↦ p ∈ L
  have hP_card : k ≤ #P := by
    rwa [ncard_coe_inter_set B (L : Set (EuclideanSpace ℝ (Fin 3)))] at hkL
  have ht_inj : Set.InjOn t (P : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [hparam p₁ (mem_filter.mp hp₁).2, hparam p₂ (mem_filter.mp hp₂).2]
    dsimp only [t] at heq
    rw [heq]
  let T : Finset ℝ := P.image t
  have hT_card : #T = #P := Finset.card_image_of_injOn ht_inj
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #P ≠ 0)
  have hT_m : #T = m + 1 := hT_card.trans hm_eq
  let emb : Fin (m + 1) ↪o ℝ := T.orderEmbOfFin hT_m
  let pt : Fin (m + 1) → EuclideanSpace ℝ (Fin 3) := fun j ↦ a + emb j • u
  have hpt_mem : ∀ j : Fin (m + 1), pt j ∈ P := by
    intro j
    obtain ⟨p, hpP, htp⟩ := mem_image.mp (Finset.orderEmbOfFin_mem T hT_m j)
    have hpt_eq : pt j = p := by
      dsimp only [pt]
      rw [← htp]
      exact (hparam p (mem_filter.mp hpP).2).symm
    rwa [hpt_eq]
  have hpt_inj : Function.Injective pt := by
    intro j₁ j₂ heq
    have ht_pt : ∀ j : Fin (m + 1), t (pt j) = emb j := fun j ↦ by
      dsimp only [t, pt]
      rw [add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
      simp
    exact emb.injective (by rw [← ht_pt j₁, ← ht_pt j₂, heq])
  let goodIdx : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ g (pt j.castSucc) = g (pt j.succ)
  let badIdx : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ g (pt j.castSucc) ≠ g (pt j.succ)
  have hbad_sub :
      badIdx ⊆ Finset.univ.biUnion fun i : Fin 3 ↦
        Finset.univ.filter fun j : Fin m ↦ g (pt j.castSucc) i ≠ g (pt j.succ) i := by
    intro j hj
    have hne_g : g (pt j.castSucc) ≠ g (pt j.succ) := (mem_filter.mp hj).2
    have hex : ∃ i : Fin 3, g (pt j.castSucc) i ≠ g (pt j.succ) i := by
      by_contra hall; push Not at hall; exact hne_g (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ j, hi⟩⟩
  have hdiam_end : dist (pt (Fin.last m)) (pt 0) ≤ 1 :=
    le_trans (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
      (mem_coe.mpr (mem_filter.mp (hpt_mem (Fin.last m))).1)
      (mem_coe.mpr (mem_filter.mp (hpt_mem 0)).1)) hB.diam_le_one
  have hbad_le : (#badIdx : ℝ) ≤ 3 * (1 / r + 1) := by
    have hle_nat : #badIdx ≤ ∑ i : Fin 3,
        #(Finset.univ.filter fun j : Fin m ↦ g (pt j.castSucc) i ≠ g (pt j.succ) i) :=
      le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
    calc
      (#badIdx : ℝ)
        ≤ ∑ i : Fin 3,
            (#(Finset.univ.filter fun j : Fin m ↦ g (pt j.castSucc) i ≠ g (pt j.succ) i) : ℝ) := by
          exact_mod_cast hle_nat
      _ ≤ ∑ _i : Fin 3, (1 / r + 1) :=
          sum_le_sum fun i _ ↦ card_grid_coord_changes_le hr_pos hdiam_end i
      _ = 3 * (1 / r + 1) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hpart : #goodIdx + #badIdx = m := by
    simpa [goodIdx, badIdx] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun j : Fin m ↦ g (pt j.castSucc) = g (pt j.succ))
  have hgood_ge : (k : ℝ) / 2 ≤ (#goodIdx : ℝ) := by
    have hm_ge : (k : ℝ) - 1 ≤ (m : ℝ) := by
      have : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show k ≤ m + 1 by omega)
      linarith
    have hpartR : (#goodIdx : ℝ) + (#badIdx : ℝ) = (m : ℝ) := by exact_mod_cast hpart
    have h3r : 3 * (1 / r + 1) = (k : ℝ) / 4 + 3 := by dsimp only [r]; field_simp; ring
    have hk16R : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
    linarith
  let E : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    goodIdx.image fun j : Fin m ↦ (pt j.castSucc, pt j.succ)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    have hne_pt : pt j.castSucc ≠ pt j.succ := fun h ↦ by
      have hval : j.val = j.val + 1 := congrArg Fin.val (hpt_inj h)
      omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (hpt_mem j.castSucc)).1,
      (mem_filter.mp (hpt_mem j.succ)).1⟩, hne_pt,
      dist_lt_two_mul_of_floor_eq hr_pos (congrFun (mem_filter.mp hj).2)⟩
  · intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact ⟨(mem_filter.mp (hpt_mem j.castSucc)).2, (mem_filter.mp (hpt_mem j.succ)).2⟩
  · have hE_card : #E = #goodIdx := Finset.card_image_of_injOn fun j₁ _ j₂ _ h ↦
      Fin.castSucc_injective m (hpt_inj (congrArg Prod.fst h))
    rw [hE_card]
    exact hgood_ge

/-- Counting close ordered pairs in `B ×ˢ B` by fiber over the first coordinate. -/
private theorem card_closePairs_le_sum_ball (B : Finset (EuclideanSpace ℝ (Fin 3))) (R : ℝ) :
    (#((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2 ∧ dist p.2 p.1 < R) : ℝ) ≤
      ∑ x ∈ B, (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x R).ncard : ℝ) := by
  classical
  have hcard_close :
      #((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2 ∧ dist p.2 p.1 < R) ≤
        ∑ x ∈ B, #(B.filter fun y ↦ y ∈ Metric.ball x R) := by
    have hsub :
        ((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2 ∧ dist p.2 p.1 < R) ⊆
          B.biUnion fun x ↦ (B.filter fun y ↦ y ∈ Metric.ball x R).image (x, ·) := by
      intro p hp
      obtain ⟨hpBB, _, hdist⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpBB
      exact mem_biUnion.mpr ⟨p.1, hp1, mem_image.mpr
        ⟨p.2, mem_filter.mpr ⟨hp2, Metric.mem_ball.mpr hdist⟩, rfl⟩⟩
    calc
      #((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2 ∧ dist p.2 p.1 < R)
        ≤ #(B.biUnion fun x ↦ (B.filter fun y ↦ y ∈ Metric.ball x R).image (x, ·)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ B, #((B.filter fun y ↦ y ∈ Metric.ball x R).image (x, ·)) :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ B, #(B.filter fun y ↦ y ∈ Metric.ball x R) :=
          sum_le_sum fun _ _ ↦ Finset.card_image_le
  calc
    (#((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2 ∧ dist p.2 p.1 < R) : ℝ)
      ≤ ∑ x ∈ B, (#(B.filter fun y ↦ y ∈ Metric.ball x R) : ℝ) := by exact_mod_cast hcard_close
    _ = ∑ x ∈ B, (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x R).ncard : ℝ) :=
        sum_congr rfl fun x _ ↦ by rw [ncard_coe_inter_set B (Metric.ball x R)]

/-- Uniform ball-occupancy bound at radius `24 / k` for a `c₀`-homogeneous set when
`k ^ 3 ≤ 64 * c₀ ^ 3 * #B`. -/
private theorem IsHomogeneous3D.ncard_ball_two_r_le {c₀ : ℝ}
    {B : Finset (EuclideanSpace ℝ (Fin 3))} (hB : IsHomogeneous3D c₀ B) (hne : B.Nonempty)
    {k : ℕ} (hk : 2 ≤ k) (hk3_le : (k : ℝ) ^ 3 ≤ 64 * c₀ ^ 3 * (#B : ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x (2 * (12 / (k : ℝ)))).ncard : ℝ) ≤
      (24 : ℝ) ^ 3 * c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3 := by
  have hc₀_ge : 1 ≤ c₀ := hB.one_le_const hne
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hbig : 1 ≤ (#B : ℝ) * (2 * (12 / (k : ℝ))) ^ 3
  · have hb := hB.ncard_inter_ball_le x (by positivity) hbig
    have hr_eq : (2 * (12 / (k : ℝ))) ^ 3 = (24 : ℝ) ^ 3 / (k : ℝ) ^ 3 := by ring
    have hc3 : c₀ ≤ c₀ ^ 4 := by
      have : (1 : ℝ) ≤ c₀ ^ 3 := one_le_pow₀ hc₀_ge
      nlinarith
    rw [hr_eq] at hb
    calc
      (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x (2 * (12 / (k : ℝ)))).ncard : ℝ)
        ≤ c₀ * (#B : ℝ) * ((24 : ℝ) ^ 3 / (k : ℝ) ^ 3) := hb
      _ = (24 : ℝ) ^ 3 * c₀ * (#B : ℝ) / (k : ℝ) ^ 3 := by ring
      _ ≤ (24 : ℝ) ^ 3 * c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3 := by gcongr
  · push Not at hbig
    have hb := hB.ncard_ball_le_const hne x hbig.le
    have hc_bound : c₀ ≤ 64 * c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hk_pos 3)]
      have := mul_le_mul_of_nonneg_left hk3_le hB.pos.le
      linarith
    have h64_le :
        64 * c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3 ≤ (24 : ℝ) ^ 3 * c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3 := by
      have hpos : 0 ≤ c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3 := by positivity
      have : (64 : ℝ) ≤ (24 : ℝ) ^ 3 := by norm_num
      calc
        64 * c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3
          = 64 * (c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3) := by ring
        _ ≤ (24 : ℝ) ^ 3 * (c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right this hpos
        _ = (24 : ℝ) ^ 3 * c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3 := by ring
    exact le_trans hb (le_trans hc_bound h64_le)

/-- **Rich-line cardinality bound**: for a `c₀`-homogeneous finite set `B ⊆ ℝ³` and any `k ≥ 2`,
the family `PaperLib.Finset.richLines B k` has cardinality at most
`2 ^ 16 * c₀ ^ 4 * (#B) ^ 2 / k ^ 4`. -/
theorem IsHomogeneous3D.ncard_richLines_le {c₀ : ℝ}
    {B : Finset (EuclideanSpace ℝ (Fin 3))} (hB : IsHomogeneous3D c₀ B) {k : ℕ} (hk : 2 ≤ k) :
    ((richLines B k).ncard : ℝ) ≤ (2 : ℝ) ^ 16 * c₀ ^ 4 * (#B : ℝ) ^ 2 / (k : ℝ) ^ 4 := by
  classical
  -- Step 1: Handle the empty rich-line family and small thresholds `2 ≤ k < 16`.
  have hfin_rich : (richLines B k).Finite := richLines_finite B k
  rcases (richLines B k).eq_empty_or_nonempty with hemp | ⟨L₀, hL₀⟩
  · rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity
  have hne : B.Nonempty := by
    obtain ⟨⟨a, ha, _, _, _, _⟩, _⟩ := hL₀
    exact ⟨a, ha⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hk16 : k < 16
  · exact hB.ncard_richLines_le_of_lt_sixteen hne hk hk16
  · -- Step 2: Bound `k ^ 3 ≤ 64 * c₀ ^ 3 * #B` from the single-line incidence bound.
    push Not at hk16
    have hs_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hk_le_single : (k : ℝ) ≤ 4 * c₀ * (#B : ℝ) ^ ((1 : ℝ) / 3) := by
      obtain ⟨⟨a₀, _, b₀, _, _, hL₀_eq⟩, hkL₀⟩ := hL₀
      have hdim₀ : Module.finrank ℝ L₀.direction ≤ 1 := by
        rw [hL₀_eq]; exact finrank_direction_affineSpan_pair_le_one a₀ b₀
      exact le_trans (Nat.cast_le.mpr hkL₀) (hB.ncard_inter_line_le L₀ hdim₀)
    have hk3_le : (k : ℝ) ^ 3 ≤ 64 * c₀ ^ 3 * (#B : ℝ) := by
      calc
        (k : ℝ) ^ 3 ≤ (4 * c₀ * (#B : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
          pow_le_pow_left₀ hk_pos.le hk_le_single 3
        _ = 64 * c₀ ^ 3 * ((#B : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
        _ = 64 * c₀ ^ 3 * (#B : ℝ) := by rw [rpow_one_third_cube hs_pos.le]
    -- Step 3: Choose `k / 2` pairwise disjoint close ordered pairs per `k`-rich line.
    let 𝓛 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := hfin_rich.toFinset
    have h𝓛_card : (richLines B k).ncard = #𝓛 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    let closePairs : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
      (B ×ˢ B).filter fun p ↦ p.1 ≠ p.2 ∧ dist p.2 p.1 < 2 * (12 / (k : ℝ))
    have hline_pairs :
        ∀ L ∈ 𝓛, ∃ E : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
          E ⊆ closePairs ∧ (∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ L) ∧ ((k : ℝ) / 2) ≤ (#E : ℝ) :=
      fun L hL ↦ hB.exists_closePairs_on_richLine hk16 (hfin_rich.mem_toFinset.mp hL)
    choose E hE_sub hE_on hE_card using hline_pairs
    have hdisj :
        Set.PairwiseDisjoint (𝓛 : Set _) fun L ↦ if hL : L ∈ 𝓛 then E L hL else ∅ := by
      intro L₁ hL₁ L₂ hL₂ hne_L
      have hL₁' : L₁ ∈ 𝓛 := mem_coe.mp hL₁
      have hL₂' : L₂ ∈ 𝓛 := mem_coe.mp hL₂
      dsimp only [Function.onFun]
      simp only [hL₁', hL₂', ↓reduceDIte]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      apply hne_L
      have hp_ne : p.1 ≠ p.2 := (mem_filter.mp (hE_sub L₁ hL₁' hp₁)).2.1
      have hp_L₁ := hE_on L₁ hL₁' p hp₁
      have hp_L₂ := hE_on L₂ hL₂' p hp₂
      obtain ⟨⟨a₁, _, b₁, _, hab₁, hL₁_eq⟩, _⟩ := hfin_rich.mem_toFinset.mp hL₁'
      obtain ⟨⟨a₂, _, b₂, _, hab₂, hL₂_eq⟩, _⟩ := hfin_rich.mem_toFinset.mp hL₂'
      rw [hL₁_eq] at hp_L₁ ⊢
      rw [hL₂_eq] at hp_L₂ ⊢
      exact (affineSpan_pair_eq_of_mem_of_ne hab₁ hp_ne hp_L₁.1 hp_L₁.2).symm.trans
        (affineSpan_pair_eq_of_mem_of_ne hab₂ hp_ne hp_L₂.1 hp_L₂.2)
    have hbiUnion_sub :
        (𝓛.biUnion fun L ↦ if hL : L ∈ 𝓛 then E L hL else ∅) ⊆ closePairs := by
      intro p hp
      obtain ⟨L, hL, hpL⟩ := mem_biUnion.mp hp
      simp only [hL, ↓reduceDIte] at hpL
      exact hE_sub L hL hpL
    -- Step 4: Sum over first-coordinate balls of radius `24 / k` and conclude.
    have hsum_le_close : (#𝓛 : ℝ) * ((k : ℝ) / 2) ≤ (#closePairs : ℝ) := by
      have hnat_le : ∑ L ∈ 𝓛, #(if hL : L ∈ 𝓛 then E L hL else ∅) ≤ #closePairs := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_card hbiUnion_sub
      calc
        (#𝓛 : ℝ) * ((k : ℝ) / 2) = ∑ _L ∈ 𝓛, ((k : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ L ∈ 𝓛, (#(if hL : L ∈ 𝓛 then E L hL else ∅) : ℝ) :=
            sum_le_sum fun L hL ↦ by simp only [hL, ↓reduceDIte]; exact hE_card L hL
        _ ≤ (#closePairs : ℝ) := by exact_mod_cast hnat_le
    have htotal :
        (#𝓛 : ℝ) * ((k : ℝ) / 2) ≤ (24 : ℝ) ^ 3 * c₀ ^ 4 * (#B : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
      calc
        (#𝓛 : ℝ) * ((k : ℝ) / 2)
          ≤ ∑ x ∈ B, (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
              Metric.ball x (2 * (12 / (k : ℝ)))).ncard : ℝ) :=
            le_trans hsum_le_close (card_closePairs_le_sum_ball B (2 * (12 / (k : ℝ))))
        _ ≤ ∑ _x ∈ B, ((24 : ℝ) ^ 3 * c₀ ^ 4 * (#B : ℝ) / (k : ℝ) ^ 3) :=
            sum_le_sum fun x _ ↦ hB.ncard_ball_two_r_le hne hk hk3_le x
        _ = (24 : ℝ) ^ 3 * c₀ ^ 4 * (#B : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h𝓛_card, le_div_iff₀ (pow_pos hk_pos 4)]
    have hmul : (#𝓛 : ℝ) * (k : ℝ) ^ 4 ≤ 2 * (24 : ℝ) ^ 3 * c₀ ^ 4 * (#B : ℝ) ^ 2 := by
      have hmul_half := (le_div_iff₀ (pow_pos hk_pos 3)).mp htotal
      have hmul_eq : (#𝓛 : ℝ) * ((k : ℝ) / 2) * (k : ℝ) ^ 3 = (#𝓛 : ℝ) * (k : ℝ) ^ 4 / 2 := by
        ring
      rw [hmul_eq] at hmul_half
      linarith
    have hconst : 2 * (24 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 16 := by norm_num
    have hpos : 0 ≤ c₀ ^ 4 * (#B : ℝ) ^ 2 := by positivity
    calc
      (#𝓛 : ℝ) * (k : ℝ) ^ 4
        ≤ (2 * (24 : ℝ) ^ 3) * (c₀ ^ 4 * (#B : ℝ) ^ 2) := by linarith
      _ ≤ (2 : ℝ) ^ 16 * (c₀ ^ 4 * (#B : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hconst hpos
      _ = (2 : ℝ) ^ 16 * c₀ ^ 4 * (#B : ℝ) ^ 2 := by ring

/-- Helper: `∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j ≤ 2`. -/
private theorem sum_inv_four_pow_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j ≤ 2 := by
  have hclosed :
      ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [hclosed n]
  have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith

/-- Dyadic shell covering of high-incidence pairs: every pair `(a, b) ∈ F` whose spanned line
contains strictly more than `T ≥ 2` points of `B` falls into `(2 ^ j * T, 2 ^ (j + 1) * T]` for
some `j < #B + 1`. -/
private theorem dyadic_shell_cover
    {B : Finset (EuclideanSpace ℝ (Fin 3))}
    {F : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {T : ℝ} (hT : 2 ≤ T) :
    (F.filter fun p ↦ T < (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ)) ⊆
      (Finset.range (#B + 1)).biUnion fun j ↦
        (F.filter fun p ↦ T < (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
          (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ)).filter
          fun p ↦
            (2 : ℝ) ^ j * T < (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
              (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ∧
            (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
              (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ≤
              (2 : ℝ) ^ (j + 1) * T := by
  classical
  intro p hp
  set M : ℝ :=
    (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
      (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ)
  have hM_gt : T < M := (mem_filter.mp hp).2
  have hM_le_s : M ≤ (#B : ℝ) := by
    have : ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard ≤ #B := by
      rw [← Set.ncard_coe_finset B]
      exact Set.ncard_le_ncard Set.inter_subset_left B.finite_toSet
    dsimp only [M]
    exact_mod_cast this
  have hM_lt_pow : M < (2 : ℝ) ^ (#B + 1) * T := by
    have hpow_gt : (#B : ℝ) < (2 : ℝ) ^ (#B + 1) := by
      have : #B < 2 ^ (#B + 1) := lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self #B))
      exact_mod_cast this
    nlinarith
  have hex_j : ∃ j : ℕ, M ≤ (2 : ℝ) ^ (j + 1) * T := ⟨#B, hM_lt_pow.le⟩
  let j₀ : ℕ := Nat.find hex_j
  have hj₀_le : M ≤ (2 : ℝ) ^ (j₀ + 1) * T := Nat.find_spec hex_j
  have hj₀_lt : j₀ < #B + 1 := by
    have : j₀ ≤ #B := Nat.find_min' hex_j hM_lt_pow.le
    omega
  have hj₀_gt : (2 : ℝ) ^ j₀ * T < M := by
    rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
    · simpa [h0] using hM_gt
    · have hmin := Nat.find_min hex_j (Nat.sub_lt hpos Nat.zero_lt_one)
      rw [Nat.sub_add_cancel hpos] at hmin
      exact lt_of_not_ge hmin
  exact mem_biUnion.mpr ⟨j₀, mem_range.mpr hj₀_lt, mem_filter.mpr ⟨hp, hj₀_gt, hj₀_le⟩⟩

/-- Cardinality bound for the `j`-th dyadic incidence shell of ordered pairs in a `c₀`-homogeneous
set `B ⊆ ℝ³`. -/
private theorem IsHomogeneous3D.card_dyadic_shell_le {c₀ : ℝ}
    {B : Finset (EuclideanSpace ℝ (Fin 3))} (hB : IsHomogeneous3D c₀ B)
    {F : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (hF : ∀ p ∈ F, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2) {T : ℝ} (hT : 2 ≤ T) (j : ℕ) :
    (#((F.filter fun p ↦ T < (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ)).filter
      fun p ↦
        (2 : ℝ) ^ j * T < (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
          (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ∧
        (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
          (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ≤
          (2 : ℝ) ^ (j + 1) * T) : ℝ) ≤
      (2 : ℝ) ^ 18 * c₀ ^ 4 * (#B : ℝ) ^ 2 / T ^ 2 * (1 / 4 : ℝ) ^ j := by
  classical
  have hT_pos : 0 < T := by linarith
  let shell_j :=
    (F.filter fun p ↦ T < (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
      (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ)).filter
    fun p ↦
      (2 : ℝ) ^ j * T < (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ∧
      (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ≤
        (2 : ℝ) ^ (j + 1) * T
  set k_j : ℕ := ⌈(2 : ℝ) ^ j * T⌉₊
  have h2jT_ge : 2 ≤ (2 : ℝ) ^ j * T := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hkj_ge : 2 ≤ k_j := by
    have : (2 : ℝ) ≤ (k_j : ℝ) := le_trans h2jT_ge (Nat.le_ceil _)
    exact_mod_cast this
  have h2jT_le_kj : (2 : ℝ) ^ j * T ≤ (k_j : ℝ) := Nat.le_ceil _
  let Lmap : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun p ↦ affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3)))
  let 𝓛_j : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := shell_j.image Lmap
  have h𝓛_j_sub : (𝓛_j : Set _) ⊆ richLines B k_j := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hL)
    have hpF := (mem_filter.mp (mem_filter.mp hp).1).1
    refine ⟨⟨p.1, (hF p hpF).1, p.2, (hF p hpF).2.1, (hF p hpF).2.2, rfl⟩,
      Nat.ceil_le.mpr (mem_filter.mp hp).2.1.le⟩
  have h𝓛_j_card :
      (#𝓛_j : ℝ) ≤ (2 : ℝ) ^ 16 * c₀ ^ 4 * (#B : ℝ) ^ 2 / ((2 : ℝ) ^ j * T) ^ 4 := by
    have hnc : #𝓛_j ≤ (richLines B k_j).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard h𝓛_j_sub (richLines_finite B k_j)
    calc
      (#𝓛_j : ℝ) ≤ ((richLines B k_j).ncard : ℝ) := by exact_mod_cast hnc
      _ ≤ (2 : ℝ) ^ 16 * c₀ ^ 4 * (#B : ℝ) ^ 2 / (k_j : ℝ) ^ 4 := hB.ncard_richLines_le hkj_ge
      _ ≤ (2 : ℝ) ^ 16 * c₀ ^ 4 * (#B : ℝ) ^ 2 / ((2 : ℝ) ^ j * T) ^ 4 := by gcongr
  have hfiber :
      ∀ L ∈ 𝓛_j, (#(shell_j.filter fun p ↦ Lmap p = L) : ℝ) ≤ ((2 : ℝ) ^ (j + 1) * T) ^ 2 := by
    intro L hL
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hL
    have hp₀_le := (mem_filter.mp hp₀).2.2
    let P_L : Finset (EuclideanSpace ℝ (Fin 3)) := B.filter fun x ↦ x ∈ Lmap p₀
    have hP_L_ncard :
        #P_L = ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ (Lmap p₀ : Set _)).ncard :=
      (ncard_coe_inter_set B (Lmap p₀ : Set _)).symm
    have hsub : (shell_j.filter fun p ↦ Lmap p = Lmap p₀) ⊆ P_L ×ˢ P_L := by
      intro p hp
      have hp_eq := (mem_filter.mp hp).2
      have hpF := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      refine mem_product.mpr ⟨mem_filter.mpr ⟨(hF p hpF).1, ?_⟩,
        mem_filter.mpr ⟨(hF p hpF).2.1, ?_⟩⟩
      · rw [← hp_eq]; exact subset_affineSpan ℝ _ (by simp)
      · rw [← hp_eq]; exact subset_affineSpan ℝ _ (by simp)
    have hcard_nat : #(shell_j.filter fun p ↦ Lmap p = Lmap p₀) ≤ (#P_L) ^ 2 := by
      simpa [card_product, sq] using Finset.card_le_card hsub
    calc
      (#(shell_j.filter fun p ↦ Lmap p = Lmap p₀) : ℝ)
        ≤ (#P_L : ℝ) ^ 2 := by exact_mod_cast hcard_nat
      _ ≤ ((2 : ℝ) ^ (j + 1) * T) ^ 2 := by
          rw [hP_L_ncard]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp₀_le 2
  have hsum_shell : #shell_j = ∑ L ∈ 𝓛_j, #(shell_j.filter fun p ↦ Lmap p = L) :=
    Finset.card_eq_sum_card_fiberwise fun p hp ↦ mem_image_of_mem Lmap hp
  calc
    (#shell_j : ℝ)
      = ∑ L ∈ 𝓛_j, (#(shell_j.filter fun p ↦ Lmap p = L) : ℝ) := by exact_mod_cast hsum_shell
    _ ≤ ∑ _L ∈ 𝓛_j, ((2 : ℝ) ^ (j + 1) * T) ^ 2 := sum_le_sum hfiber
    _ = (#𝓛_j : ℝ) * ((2 : ℝ) ^ (j + 1) * T) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ 16 * c₀ ^ 4 * (#B : ℝ) ^ 2 / ((2 : ℝ) ^ j * T) ^ 4) *
          ((2 : ℝ) ^ (j + 1) * T) ^ 2 := mul_le_mul_of_nonneg_right h𝓛_j_card (sq_nonneg _)
    _ = (2 : ℝ) ^ 18 * c₀ ^ 4 * (#B : ℝ) ^ 2 / T ^ 2 * (1 / 4 : ℝ) ^ j := by
        have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
        have h4j : (1 / 4 : ℝ) ^ j = 1 / ((2 : ℝ) ^ j) ^ 2 := by
          rw [one_div, inv_pow, one_div, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
        rw [h4j, pow_succ]
        field_simp [h2j, hT_pos.ne']
        ring

/-- **Solymosi–Vu low-incidence pairs theorem**: for a `c₀`-homogeneous finite point set `B ⊆ ℝ³`
and any finite set `F` of ordered pairs of distinct points of `B`, at least `#F / 2` pairs
`(a, b) ∈ F` span affine lines `affineSpan ℝ {a, b}` containing at most
`1024 * c₀ ^ 2 * #B / √(#F)` points of `B`. -/
theorem IsHomogeneous3D.ncard_low_incidence_pairs_ge {c₀ : ℝ}
    {B : Finset (EuclideanSpace ℝ (Fin 3))} (hB : IsHomogeneous3D c₀ B)
    {F : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (hF : ∀ p ∈ F, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2) :
    (#F : ℝ) / 2 ≤
      (({p ∈ (F : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) |
        (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
          (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ≤
            1024 * c₀ ^ 2 * (#B : ℝ) / Real.sqrt (#F : ℝ)}).ncard : ℝ) := by
  classical
  -- Step 1: Handle `F = ∅` and set the incidence threshold `T = 1024 * c₀ ^ 2 * #B / √(#F) ≥ 2`.
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  have hne : B.Nonempty := by
    obtain ⟨p, hp⟩ := hFne
    exact ⟨p.1, (hF p hp).1⟩
  have hc₀_ge : 1 ≤ c₀ := hB.one_le_const hne
  have hf_pos : (0 : ℝ) < (#F : ℝ) := Nat.cast_pos.mpr hFne.card_pos
  have hs_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hF_sub : F ⊆ B ×ˢ B := fun p hp ↦ mem_product.mpr ⟨(hF p hp).1, (hF p hp).2.1⟩
  have hf_le_s2 : (#F : ℝ) ≤ (#B : ℝ) ^ 2 := by
    have : #F ≤ (#B) ^ 2 := by simpa [card_product, sq] using Finset.card_le_card hF_sub
    exact_mod_cast this
  have hsqrt_le_s : Real.sqrt (#F : ℝ) ≤ (#B : ℝ) := by
    calc
      Real.sqrt (#F : ℝ) ≤ Real.sqrt ((#B : ℝ) ^ 2) := Real.sqrt_le_sqrt hf_le_s2
      _ = (#B : ℝ) := Real.sqrt_sq hs_pos.le
  set T : ℝ := 1024 * c₀ ^ 2 * (#B : ℝ) / Real.sqrt (#F : ℝ)
  have hT_ge : 2 ≤ T := by
    dsimp only [T]
    have hsqrt_pos : 0 < Real.sqrt (#F : ℝ) := Real.sqrt_pos.mpr hf_pos
    rw [le_div_iff₀ hsqrt_pos]
    have hc2 : (1 : ℝ) ≤ c₀ ^ 2 := one_le_pow₀ hc₀_ge
    nlinarith
  -- Step 2: Split `F` into low-incidence (`good`) and high-incidence (`bad`) pairs.
  let good : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    F.filter fun p ↦
      (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ≤ T
  let bad : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    F.filter fun p ↦
      T < (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ)
  have hgood_coe :
      (good : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) =
        {p ∈ (F : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) |
          (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
            (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ≤
              T} := by ext p; simp [good]
  rw [← hgood_coe, Set.ncard_coe_finset]
  have hpart : #good + #bad = #F := by
    have hbad_eq :
        bad = F.filter fun p ↦
          ¬ ((((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
            (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ≤
              T) := by ext p; simp [bad, not_le]
    rw [hbad_eq]
    exact Finset.card_filter_add_card_filter_not _
  -- Step 3: Cover `bad` by dyadic incidence shells and sum the geometric series.
  let shell : ℕ → Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := fun j ↦
    bad.filter fun p ↦
      (2 : ℝ) ^ j * T <
        (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
          (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ∧
      (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3))) : Set _)).ncard : ℝ) ≤
        (2 : ℝ) ^ (j + 1) * T
  have hbad_le : (#bad : ℝ) ≤ (#F : ℝ) / 2 := by
    have hcov_nat : #bad ≤ ∑ j ∈ Finset.range (#B + 1), #(shell j) :=
      le_trans (Finset.card_le_card (dyadic_shell_cover hT_ge)) Finset.card_biUnion_le
    have hT_sq : T ^ 2 = (2 : ℝ) ^ 20 * c₀ ^ 4 * (#B : ℝ) ^ 2 / (#F : ℝ) := by
      dsimp only [T]; rw [div_pow, Real.sq_sqrt hf_pos.le]; ring
    calc
      (#bad : ℝ) ≤ ∑ j ∈ Finset.range (#B + 1), (#(shell j) : ℝ) := by exact_mod_cast hcov_nat
      _ ≤ ∑ j ∈ Finset.range (#B + 1),
            ((2 : ℝ) ^ 18 * c₀ ^ 4 * (#B : ℝ) ^ 2 / T ^ 2 * (1 / 4 : ℝ) ^ j) :=
          sum_le_sum fun j _ ↦ hB.card_dyadic_shell_le hF hT_ge j
      _ = ((2 : ℝ) ^ 18 * c₀ ^ 4 * (#B : ℝ) ^ 2 / T ^ 2) *
            ∑ j ∈ Finset.range (#B + 1), (1 / 4 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 18 * c₀ ^ 4 * (#B : ℝ) ^ 2 / T ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_four_pow_le_two _) (by positivity)
      _ = (#F : ℝ) / 2 := by
          rw [hT_sq]
          have hc4_ne : c₀ ^ 4 ≠ 0 := by positivity
          have hs2_ne : (#B : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp [hc4_ne, hs2_ne, hf_pos.ne']
  have hpartR : (#good : ℝ) + (#bad : ℝ) = (#F : ℝ) := by exact_mod_cast hpart
  linarith

/-- Positive and negative witnesses for `PaperLib.Finset.IsHomogeneous3D`: the `2 × 2 × 2` cube
`{0, 1 / 2} ^ 3 ⊆ EuclideanSpace ℝ (Fin 3)` is `8`-homogeneous but fails `7`-homogeneity. -/
theorem exists_isHomogeneous3D_and_not_cube :
    ∃ B : Finset (EuclideanSpace ℝ (Fin 3)),
      #B = 8 ∧ IsHomogeneous3D 8 B ∧ ¬ IsHomogeneous3D 7 B := by
  let pt : (Fin 3 → Bool) → EuclideanSpace ℝ (Fin 3) :=
    fun b ↦ WithLp.toLp 2 fun i : Fin 3 ↦ if b i then (1 / 2 : ℝ) else 0
  have hpt_inj : Function.Injective pt := by
    intro b₁ b₂ h
    funext i
    have hi : (pt b₁) i = (pt b₂) i := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
    dsimp only [pt] at hi
    cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp_all
  let B : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image pt
  have hB_card : #B = 8 := by
    rw [Finset.card_image_of_injective _ hpt_inj, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    norm_num
  have hdiam : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 3))) ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
    intro x hx y hy
    obtain ⟨b₁, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b₂, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    rw [PiLp.dist_eq_of_L2]
    have hsum_le : ∑ i : Fin 3, dist ((pt b₁) i) ((pt b₂) i) ^ 2 ≤ 1 := by
      have heach : ∀ i : Fin 3, dist ((pt b₁) i) ((pt b₂) i) ^ 2 ≤ (1 / 4 : ℝ) := fun i ↦ by
        dsimp only [pt]
        rw [Real.dist_eq]
        cases b₁ i <;> cases b₂ i <;> norm_num
      calc
        ∑ i : Fin 3, dist ((pt b₁) i) ((pt b₂) i) ^ 2
          ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) := sum_le_sum fun i _ ↦ heach i
        _ ≤ 1 := by norm_num
    calc
      Real.sqrt (∑ i : Fin 3, dist ((pt b₁) i) ((pt b₂) i) ^ 2)
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum_le
      _ = 1 := Real.sqrt_one
  refine ⟨B, hB_card, ?_, ?_⟩
  · refine ⟨by norm_num, hdiam, fun x δ _ hscale ↦ ?_⟩
    have hnc : ((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ).ncard ≤ #B := by
      rw [← Set.ncard_coe_finset B]
      exact Set.ncard_le_ncard Set.inter_subset_left B.finite_toSet
    have hncR : (((B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball x δ).ncard : ℝ) ≤ 8 := by
      rw [hB_card] at hnc
      exact_mod_cast hnc
    rw [hB_card] at hscale ⊢
    norm_num at hscale ⊢
    linarith
  · intro h7
    let center : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 4 : ℝ)
    have hscale : (1 : ℝ) ≤ (#B : ℝ) * (1 / 2 : ℝ) ^ 3 := by
      rw [hB_card]
      norm_num
    have hball := h7.ncard_inter_ball_le center (by norm_num) hscale
    have hsub : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball center (1 / 2) := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      rw [Metric.mem_ball, PiLp.dist_eq_of_L2]
      have hsum : ∑ i : Fin 3, dist ((pt b) i) (center i) ^ 2 = (3 / 16 : ℝ) := by
        have heach : ∀ i : Fin 3, dist ((pt b) i) (center i) ^ 2 = (1 / 16 : ℝ) := fun i ↦ by
          dsimp only [pt, center]
          rw [Real.dist_eq]
          cases b i <;> norm_num
        simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [hsum]
      calc
        Real.sqrt (3 / 16 : ℝ) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    have hinter :
        (B : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball center (1 / 2) =
          (B : Set (EuclideanSpace ℝ (Fin 3))) :=
      Set.inter_eq_left.mpr hsub
    rw [hinter, Set.ncard_coe_finset, hB_card] at hball
    norm_num at hball

end Homogeneous3D

end PaperLib.Finset
