module

public import PaperLib.Combinatorics.Additive.RegularBohr.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multi-Width Bohr Sets, Regularity, Doubling, and Relative Covering

This module develops per-frequency (multi-width) chordal Bohr sets on a finite additive abelian
group `G`, their Bourgain regularity theory, the chordal `36 ^ d` doubling bound, Bourgain's
regularity existence theorem for multi-width Bohr sets, and a scale-invariant relative covering
bound between nested multi-width Bohr sets, all proved in Lean with standard axioms:

1. **Per-frequency Bohr sets (`AddChar.bohrVecFinset`, `AddChar.MultiBohr`)**: finset
   realizations `bohrVecFinset Γ w = {x ∈ univ | ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ w ψ}`, bundled
   `MultiBohr G` structures (`freq`, `width`), embedding `MultiBohr.ofBohr` from uniform-radius
   `Bohr G`, rank, dilation, positive/nonnegative width predicates, negation symmetry, dilated
   sumset and difference-set inclusions, and monotonicity.
2. **Regular multi-width Bohr sets (`AddChar.MultiBohr.IsRegular`)**: two-sided cardinality
   stability under `1 + κ` width dilations for `|κ| ≤ 1 / (100 * max B.rank 1)`, sumset growth
   bounds, symmetric translation stability, rank-zero regularity, and bridge from `Bohr.IsRegular`.
3. **Doubling and Bourgain regularity for multi-width Bohr sets**: the `6 × 6` grid pigeonhole
   doubling bound `#(bohrVecFinset Γ w) ≤ 36 ^ #Γ * #(bohrVecFinset Γ (fun ψ ↦ w ψ / 2))` for
   `∀ ψ ∈ Γ, 0 ≤ w ψ`, and the existence of a regular scaling factor `t ∈ [1 / 2, 1]` (in fact
   `[5 / 8, 7 / 8)`) via a finite-step Rising Sun argument.
4. **Scale-invariant relative covering bound**: for `Γ₁ ⊆ Γ₂` with strictly positive widths
   `w₁, w₂`, `#(bohrVecFinset Γ₁ w₁)` is controlled by `#(bohrVecFinset Γ₂ w₂)` times the product
   of `(max 1 ⌈2 * √2 * w₁ ψ / w₂ ψ⌉₊) ^ 2` over `ψ ∈ Γ₁` and `(max 1 ⌈4 * √2 / w₂ ψ⌉₊) ^ 2`
   over `ψ ∈ Γ₂ \ Γ₁`, with uniform-bound corollaries independent of the absolute scale of `w₁`.
5. **Non-vacuity witness on `ZMod 4 × ZMod 4`**: an explicit rank-two regular multi-width Bohr set
   with distinct widths whose cardinality is `3`.

## Main declarations

- `AddChar.bohrVecFinset`, `AddChar.bohrVecFinset_def`, `AddChar.mem_bohrVecFinset_iff`,
  `AddChar.zero_mem_bohrVecFinset`, `AddChar.neg_bohrVecFinset`,
  `AddChar.add_bohrVecFinset_subset`, `AddChar.bohrVecFinset_mono`
- `AddChar.MultiBohr`, `AddChar.MultiBohr.ofBohr`, `AddChar.MultiBohr.rank`,
  `AddChar.MultiBohr.dilate`, `AddChar.MultiBohr.toFinset`, `AddChar.MultiBohr.PosWidth`,
  `AddChar.MultiBohr.NonnegWidth`, `AddChar.MultiBohr.toFinset_ofBohr`
- `AddChar.MultiBohr.IsRegular`, `AddChar.MultiBohr.isRegular_def`,
  `AddChar.MultiBohr.IsRegular.posWidth`, `AddChar.MultiBohr.IsRegular.card_dilate_le`,
  `AddChar.MultiBohr.IsRegular.le_card_dilate`,
  `AddChar.MultiBohr.IsRegular.card_dilate_le_two_mul`,
  `AddChar.MultiBohr.IsRegular.card_add_dilate_le`,
  `AddChar.MultiBohr.IsRegular.card_add_dilate_le_two_mul`,
  `AddChar.MultiBohr.IsRegular.card_sdiff_vadd_le`,
  `AddChar.MultiBohr.IsRegular.card_vadd_sdiff_le`,
  `AddChar.MultiBohr.IsRegular.rank_zero`, `AddChar.MultiBohr.IsRegular.ofBohr`
- `AddChar.card_bohrVecFinset_le_thirtySix_pow_mul_half`,
  `AddChar.exists_regular_multiBohr_between_Ico`, `AddChar.exists_regular_multiBohr_between`
- `AddChar.card_bohrVecFinset_le_prod_mul_card_bohrVecFinset`,
  `AddChar.card_bohrVecFinset_le_pow_mul_card_bohrVecFinset`
- `AddChar.exists_regular_multiBohr_rank_two_zmod_four_prod`
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace AddChar

/-! ### Per-Frequency Bohr Sets and `MultiBohr` -/

section MultiBohrType

section VecFinset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The per-frequency chordal Bohr set `{x : G | ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ w ψ}` packaged as a
`Finset G`. -/
noncomputable def bohrVecFinset (Γ : Finset (AddChar G ℂ)) (w : AddChar G ℂ → ℝ) : Finset G :=
  Finset.univ.filter fun x ↦ ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ w ψ

/-- Definitional unfolding of `AddChar.bohrVecFinset`. -/
theorem bohrVecFinset_def (Γ : Finset (AddChar G ℂ)) (w : AddChar G ℂ → ℝ) :
    bohrVecFinset Γ w = Finset.univ.filter fun x ↦ ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ w ψ := rfl

/-- Membership characterization of `AddChar.bohrVecFinset`. -/
@[simp, grind =]
theorem mem_bohrVecFinset_iff {Γ : Finset (AddChar G ℂ)} {w : AddChar G ℂ → ℝ} {x : G} :
    x ∈ bohrVecFinset Γ w ↔ ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ w ψ := by
  simp [bohrVecFinset]

/-- Zero belongs to `bohrVecFinset Γ w` whenever `∀ ψ ∈ Γ, 0 ≤ w ψ`. -/
theorem zero_mem_bohrVecFinset {Γ : Finset (AddChar G ℂ)} {w : AddChar G ℂ → ℝ}
    (hw : ∀ ψ ∈ Γ, 0 ≤ w ψ) : 0 ∈ bohrVecFinset Γ w := by
  rw [mem_bohrVecFinset_iff]
  intro ψ hψ
  simpa using hw ψ hψ

/-- Negation symmetry `-bohrVecFinset Γ w = bohrVecFinset Γ w` on a finite abelian group. -/
@[simp]
theorem neg_bohrVecFinset [DecidableEq G] (Γ : Finset (AddChar G ℂ)) (w : AddChar G ℂ → ℝ) :
    -bohrVecFinset Γ w = bohrVecFinset Γ w := by
  rw [← Finset.coe_inj, Finset.coe_neg]
  ext x
  simp only [Set.mem_neg, Finset.mem_coe, mem_bohrVecFinset_iff]
  refine forall₂_congr fun ψ _ ↦ ?_
  have hnorm : ‖ψ (-x) - 1‖ = ‖ψ x - 1‖ := by
    calc
      ‖ψ (-x) - 1‖ = ‖(starRingEnd ℂ) (ψ x - 1)‖ := by rw [ψ.map_neg_eq_conj, map_sub, map_one]
      _ = ‖ψ x - 1‖ := RCLike.norm_conj _
  rw [hnorm]

/-- Dilated subadditivity
`bohrVecFinset Γ w₁ + bohrVecFinset Γ w₂ ⊆ bohrVecFinset Γ (fun ψ ↦ w₁ ψ + w₂ ψ)`. -/
theorem add_bohrVecFinset_subset [DecidableEq G] (Γ : Finset (AddChar G ℂ))
    (w₁ w₂ : AddChar G ℂ → ℝ) :
    bohrVecFinset Γ w₁ + bohrVecFinset Γ w₂ ⊆ bohrVecFinset Γ (fun ψ ↦ w₁ ψ + w₂ ψ) := by
  intro z hz
  rw [Finset.mem_add] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  rw [mem_bohrVecFinset_iff] at hx hy ⊢
  intro ψ hψ
  calc
    ‖ψ (x + y) - 1‖ = ‖ψ x * (ψ y - 1) + (ψ x - 1)‖ := by
      rw [ψ.map_add_eq_mul]; ring_nf
    _ ≤ ‖ψ x * (ψ y - 1)‖ + ‖ψ x - 1‖ := norm_add_le _ _
    _ = ‖ψ y - 1‖ + ‖ψ x - 1‖ := by rw [norm_mul, ψ.norm_apply, one_mul]
    _ ≤ w₁ ψ + w₂ ψ := by linarith [hx ψ hψ, hy ψ hψ]

/-- Monotonicity of `bohrVecFinset`: shrinking `Γ` and enlarging `w` on `Γ₁` enlarges the
Bohr set. -/
theorem bohrVecFinset_mono {Γ₁ Γ₂ : Finset (AddChar G ℂ)} {w₁ w₂ : AddChar G ℂ → ℝ}
    (hΓ : Γ₁ ⊆ Γ₂) (hw : ∀ ψ ∈ Γ₁, w₁ ψ ≤ w₂ ψ) :
    bohrVecFinset Γ₂ w₁ ⊆ bohrVecFinset Γ₁ w₂ := by
  intro x hx
  rw [mem_bohrVecFinset_iff] at hx ⊢
  exact fun ψ hψ ↦ (hx ψ (hΓ hψ)).trans (hw ψ hψ)

/-- Constant-width `bohrVecFinset` reduces to `bohrFinset`. -/
@[simp]
theorem bohrVecFinset_const (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    bohrVecFinset Γ (fun _ ↦ ρ) = bohrFinset Γ ρ := by
  ext x
  simp

end VecFinset

/-- A formal multi-width chordal Bohr set on an abelian group `G`, bundling a finite set of
complex additive characters `freq` and a per-frequency chordal width function `width`. -/
@[ext]
structure MultiBohr (G : Type*) [AddCommGroup G] where
  /-- The finite frequency set of characters defining the multi-width Bohr set. -/
  freq : Finset (AddChar G ℂ)
  /-- The per-frequency chordal width function. -/
  width : AddChar G ℂ → ℝ

variable {G : Type*} [AddCommGroup G]

/-- Embedding a uniform-radius formal Bohr set `Bohr G` into `MultiBohr G`. -/
def MultiBohr.ofBohr (B : Bohr G) : MultiBohr G :=
  ⟨B.freq, fun _ ↦ B.radius⟩

/-- Definitional unfolding of `AddChar.MultiBohr.ofBohr`. -/
theorem MultiBohr.ofBohr_def (B : Bohr G) :
    MultiBohr.ofBohr B = ⟨B.freq, fun _ ↦ B.radius⟩ := rfl

/-- The frequency set of `MultiBohr.ofBohr B` is `B.freq`. -/
@[simp, grind =]
theorem MultiBohr.ofBohr_freq (B : Bohr G) : (MultiBohr.ofBohr B).freq = B.freq := rfl

/-- The width function of `MultiBohr.ofBohr B` is constantly `B.radius`. -/
@[simp, grind =]
theorem MultiBohr.ofBohr_width (B : Bohr G) :
    (MultiBohr.ofBohr B).width = fun _ ↦ B.radius := rfl

/-- The rank (number of frequencies) of a formal multi-width Bohr set `B`. -/
def MultiBohr.rank (B : MultiBohr G) : ℕ :=
  B.freq.card

/-- Definitional unfolding of `AddChar.MultiBohr.rank`. -/
theorem MultiBohr.rank_def (B : MultiBohr G) : B.rank = B.freq.card := rfl

/-- `MultiBohr.ofBohr` preserves rank. -/
@[simp, grind =]
theorem MultiBohr.ofBohr_rank (B : Bohr G) : (MultiBohr.ofBohr B).rank = B.rank := rfl

/-- Dilating every width of a formal multi-width Bohr set `B` by a real scalar `c`. -/
def MultiBohr.dilate (c : ℝ) (B : MultiBohr G) : MultiBohr G :=
  ⟨B.freq, fun ψ ↦ c * B.width ψ⟩

/-- Definitional unfolding of `AddChar.MultiBohr.dilate`. -/
theorem MultiBohr.dilate_def (c : ℝ) (B : MultiBohr G) :
    B.dilate c = ⟨B.freq, fun ψ ↦ c * B.width ψ⟩ := rfl

/-- The frequency set of a dilated multi-width Bohr set is unchanged. -/
@[simp, grind =]
theorem MultiBohr.dilate_freq (c : ℝ) (B : MultiBohr G) : (B.dilate c).freq = B.freq := rfl

/-- The width function of `B.dilate c` equals `fun ψ ↦ c * B.width ψ`. -/
@[simp, grind =]
theorem MultiBohr.dilate_width (c : ℝ) (B : MultiBohr G) :
    (B.dilate c).width = fun ψ ↦ c * B.width ψ := rfl

/-- Dilation preserves the rank of a multi-width Bohr set. -/
@[simp, grind =]
theorem MultiBohr.dilate_rank (c : ℝ) (B : MultiBohr G) : (B.dilate c).rank = B.rank := rfl

/-- Dilating a multi-width Bohr set by `1` returns the same multi-width Bohr set. -/
@[simp, grind =]
theorem MultiBohr.dilate_one (B : MultiBohr G) : B.dilate 1 = B := by
  ext <;> simp

/-- Repeated dilation multiplies the dilation scalars. -/
@[simp, grind =]
theorem MultiBohr.dilate_dilate (c₁ c₂ : ℝ) (B : MultiBohr G) :
    (B.dilate c₁).dilate c₂ = B.dilate (c₂ * c₁) := by
  ext
  · rfl
  · simp [mul_assoc]

/-- Strict positivity of `B.width` on all active frequencies `ψ ∈ B.freq`. -/
def MultiBohr.PosWidth (B : MultiBohr G) : Prop :=
  ∀ ψ ∈ B.freq, 0 < B.width ψ

/-- Definitional unfolding of `AddChar.MultiBohr.PosWidth`. -/
theorem MultiBohr.posWidth_def (B : MultiBohr G) :
    B.PosWidth ↔ ∀ ψ ∈ B.freq, 0 < B.width ψ := Iff.rfl

/-- Nonnegativity of `B.width` on all active frequencies `ψ ∈ B.freq`. -/
def MultiBohr.NonnegWidth (B : MultiBohr G) : Prop :=
  ∀ ψ ∈ B.freq, 0 ≤ B.width ψ

/-- Definitional unfolding of `AddChar.MultiBohr.NonnegWidth`. -/
theorem MultiBohr.nonnegWidth_def (B : MultiBohr G) :
    B.NonnegWidth ↔ ∀ ψ ∈ B.freq, 0 ≤ B.width ψ := Iff.rfl

/-- Strict width positivity implies width nonnegativity. -/
theorem MultiBohr.PosWidth.nonnegWidth {B : MultiBohr G} (hB : B.PosWidth) : B.NonnegWidth :=
  fun ψ hψ ↦ (hB ψ hψ).le

/-- Positive dilation preserves `MultiBohr.PosWidth`. -/
theorem MultiBohr.PosWidth.dilate {B : MultiBohr G} (hB : B.PosWidth) {c : ℝ} (hc : 0 < c) :
    (B.dilate c).PosWidth :=
  fun ψ hψ ↦ mul_pos hc (hB ψ hψ)

/-- Nonnegative dilation preserves `MultiBohr.NonnegWidth`. -/
theorem MultiBohr.NonnegWidth.dilate {B : MultiBohr G} (hB : B.NonnegWidth) {c : ℝ} (hc : 0 ≤ c) :
    (B.dilate c).NonnegWidth :=
  fun ψ hψ ↦ mul_nonneg hc (hB ψ hψ)

section FinsetAPI

variable [Fintype G]

/-- The finite subset of `G` cut out by a formal multi-width Bohr set `B`. -/
noncomputable def MultiBohr.toFinset (B : MultiBohr G) : Finset G :=
  bohrVecFinset B.freq B.width

/-- Definitional unfolding of `AddChar.MultiBohr.toFinset`. -/
theorem MultiBohr.toFinset_def (B : MultiBohr G) :
    B.toFinset = bohrVecFinset B.freq B.width := rfl

/-- Membership characterization of `AddChar.MultiBohr.toFinset`. -/
@[simp, grind =]
theorem MultiBohr.mem_toFinset_iff {B : MultiBohr G} {x : G} :
    x ∈ B.toFinset ↔ ∀ ψ ∈ B.freq, ‖ψ x - 1‖ ≤ B.width ψ := by
  simp [MultiBohr.toFinset]

/-- Zero belongs to `B.toFinset` whenever `B.NonnegWidth`. -/
theorem MultiBohr.zero_mem_toFinset {B : MultiBohr G} (hB : B.NonnegWidth) : 0 ∈ B.toFinset :=
  zero_mem_bohrVecFinset hB

/-- `B.toFinset` is nonempty whenever `B.NonnegWidth`. -/
theorem MultiBohr.toFinset_nonempty {B : MultiBohr G} (hB : B.NonnegWidth) : B.toFinset.Nonempty :=
  ⟨0, B.zero_mem_toFinset hB⟩

/-- `#B.toFinset` is positive whenever `B.NonnegWidth`. -/
theorem MultiBohr.card_toFinset_pos {B : MultiBohr G} (hB : B.NonnegWidth) : 0 < #B.toFinset :=
  (B.toFinset_nonempty hB).card_pos

/-- Negation symmetry `-B.toFinset = B.toFinset` on a finite abelian group. -/
@[simp]
theorem MultiBohr.neg_toFinset [DecidableEq G] (B : MultiBohr G) : -B.toFinset = B.toFinset :=
  neg_bohrVecFinset B.freq B.width

/-- Dilated sumset inclusion `(B.dilate c₁).toFinset + (B.dilate c₂).toFinset ⊆
(B.dilate (c₁ + c₂)).toFinset`. -/
theorem MultiBohr.add_dilate_toFinset_subset [DecidableEq G] (B : MultiBohr G) (c₁ c₂ : ℝ) :
    (B.dilate c₁).toFinset + (B.dilate c₂).toFinset ⊆ (B.dilate (c₁ + c₂)).toFinset := by
  simpa [MultiBohr.toFinset, MultiBohr.dilate, add_mul] using
    add_bohrVecFinset_subset B.freq (fun ψ ↦ c₁ * B.width ψ) (fun ψ ↦ c₂ * B.width ψ)

/-- Dilated difference-set inclusion `(B.dilate c₁).toFinset - (B.dilate c₂).toFinset ⊆
(B.dilate (c₁ + c₂)).toFinset`. -/
theorem MultiBohr.sub_toFinset_dilate_subset [DecidableEq G] (B : MultiBohr G) (c₁ c₂ : ℝ) :
    (B.dilate c₁).toFinset - (B.dilate c₂).toFinset ⊆ (B.dilate (c₁ + c₂)).toFinset := by
  rw [sub_eq_add_neg, MultiBohr.neg_toFinset]
  exact B.add_dilate_toFinset_subset c₁ c₂

/-- Monotonicity of `(B.dilate c).toFinset` in `c` when `B.NonnegWidth`. -/
theorem MultiBohr.dilate_toFinset_mono {B : MultiBohr G} (hB : B.NonnegWidth) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) :
    (B.dilate c₁).toFinset ⊆ (B.dilate c₂).toFinset :=
  bohrVecFinset_mono Subset.rfl fun ψ hψ ↦ mul_le_mul_of_nonneg_right hc (hB ψ hψ)

/-- The finite realization of `MultiBohr.ofBohr B` coincides with `B.toFinset`. -/
@[simp]
theorem MultiBohr.toFinset_ofBohr (B : Bohr G) : (MultiBohr.ofBohr B).toFinset = B.toFinset := by
  rw [MultiBohr.toFinset_def, MultiBohr.ofBohr_freq, MultiBohr.ofBohr_width, bohrVecFinset_const,
    Bohr.toFinset_def]

end FinsetAPI

end MultiBohrType

/-! ### Regular Multi-Width Bohr Sets -/

section Regularity

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A formal multi-width Bohr set `B` is regular if `B.PosWidth` holds and for every
`|κ| ≤ 1 / (100 * max d 1)` (where `d = B.rank`), the cardinality of `(B.dilate (1 + κ)).toFinset`
lies within a factor `1 ± 100 * max d 1 * |κ|` of `#B.toFinset`. -/
def MultiBohr.IsRegular (B : MultiBohr G) : Prop :=
  B.PosWidth ∧
    ∀ κ : ℝ, |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) →
      (1 - 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) ≤
          (#(B.dilate (1 + κ)).toFinset : ℝ) ∧
        (#(B.dilate (1 + κ)).toFinset : ℝ) ≤
          (1 + 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ)

/-- Definitional unfolding of `AddChar.MultiBohr.IsRegular`. -/
theorem MultiBohr.isRegular_def (B : MultiBohr G) :
    B.IsRegular ↔
      B.PosWidth ∧
        ∀ κ : ℝ, |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) →
          (1 - 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) ≤
              (#(B.dilate (1 + κ)).toFinset : ℝ) ∧
            (#(B.dilate (1 + κ)).toFinset : ℝ) ≤
              (1 + 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) := Iff.rfl

/-- A regular multi-width Bohr set has strictly positive width on every frequency. -/
theorem MultiBohr.IsRegular.posWidth {B : MultiBohr G} (hB : B.IsRegular) : B.PosWidth :=
  hB.1

/-- A regular multi-width Bohr set has nonnegative width on every frequency. -/
theorem MultiBohr.IsRegular.nonnegWidth {B : MultiBohr G} (hB : B.IsRegular) : B.NonnegWidth :=
  hB.posWidth.nonnegWidth

/-- Upper cardinality bound on small dilations of a regular multi-width Bohr set. -/
theorem MultiBohr.IsRegular.card_dilate_le {B : MultiBohr G} (hB : B.IsRegular) {κ : ℝ}
    (hκ : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (#(B.dilate (1 + κ)).toFinset : ℝ) ≤
      (1 + 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) :=
  (hB.2 κ hκ).2

/-- Lower cardinality bound on small dilations of a regular multi-width Bohr set. -/
theorem MultiBohr.IsRegular.le_card_dilate {B : MultiBohr G} (hB : B.IsRegular) {κ : ℝ}
    (hκ : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (1 - 100 * (max B.rank 1 : ℝ) * |κ|) * (#B.toFinset : ℝ) ≤
      (#(B.dilate (1 + κ)).toFinset : ℝ) :=
  (hB.2 κ hκ).1

/-- Doubling bound `#(B.dilate (1 + κ)).toFinset ≤ 2 * #B.toFinset` for small perturbations of a
regular multi-width Bohr set. -/
theorem MultiBohr.IsRegular.card_dilate_le_two_mul {B : MultiBohr G} (hB : B.IsRegular) {κ : ℝ}
    (hκ : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (#(B.dilate (1 + κ)).toFinset : ℝ) ≤ 2 * (#B.toFinset : ℝ) := by
  have hD : (0 : ℝ) < max B.rank 1 := by positivity
  have hmul : 100 * (max B.rank 1 : ℝ) * |κ| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 100 * (max B.rank 1 : ℝ))
    rwa [mul_one_div_cancel (by positivity)] at this
  nlinarith [hB.card_dilate_le hκ, Nat.cast_nonneg (α := ℝ) #B.toFinset]

/-- Sumset stability upper bound for `B.toFinset + (B.dilate κ).toFinset` when `B` is regular
and `0 ≤ κ ≤ 1 / (100 * max B.rank 1)`. -/
theorem MultiBohr.IsRegular.card_add_dilate_le [DecidableEq G] {B : MultiBohr G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (#(B.toFinset + (B.dilate κ).toFinset) : ℝ) ≤
      (1 + 100 * (max B.rank 1 : ℝ) * κ) * (#B.toFinset : ℝ) := by
  have hsub : B.toFinset + (B.dilate κ).toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
    simpa [MultiBohr.dilate_one] using B.add_dilate_toFinset_subset 1 κ
  have hcard : (#(B.toFinset + (B.dilate κ).toFinset) : ℝ) ≤
      (#(B.dilate (1 + κ)).toFinset : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have habs : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) := by rwa [abs_of_nonneg hκ0]
  have hreg := hB.card_dilate_le habs
  rw [abs_of_nonneg hκ0] at hreg
  exact hcard.trans hreg

/-- Doubling bound `#(B.toFinset + (B.dilate κ).toFinset) ≤ 2 * #B.toFinset` for a regular
multi-width Bohr set and `0 ≤ κ ≤ 1 / (100 * max B.rank 1)`. -/
theorem MultiBohr.IsRegular.card_add_dilate_le_two_mul [DecidableEq G] {B : MultiBohr G}
    (hB : B.IsRegular) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ))) :
    (#(B.toFinset + (B.dilate κ).toFinset) : ℝ) ≤ 2 * (#B.toFinset : ℝ) := by
  have hsub : B.toFinset + (B.dilate κ).toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
    simpa [MultiBohr.dilate_one] using B.add_dilate_toFinset_subset 1 κ
  have hcard : (#(B.toFinset + (B.dilate κ).toFinset) : ℝ) ≤
      (#(B.dilate (1 + κ)).toFinset : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hB.card_dilate_le_two_mul (by rwa [abs_of_nonneg hκ0]))

/-- Translation stability `B.toFinset \ (x +ᵥ B.toFinset)` for a regular multi-width Bohr set
`B` and `x ∈ (B.dilate κ).toFinset`. -/
theorem MultiBohr.IsRegular.card_sdiff_vadd_le [DecidableEq G] {B : MultiBohr G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ)))
    {x : G} (hx : x ∈ (B.dilate κ).toFinset) :
    (#(B.toFinset \ (x +ᵥ B.toFinset)) : ℝ) ≤
      100 * (max B.rank 1 : ℝ) * κ * (#B.toFinset : ℝ) := by
  have hinner_sub : (B.dilate (1 - κ)).toFinset ⊆ B.toFinset := by
    simpa [MultiBohr.dilate_one] using
      B.dilate_toFinset_mono hB.nonnegWidth (by linarith : 1 - κ ≤ 1)
  have hvadd_sub : x +ᵥ (B.dilate (1 - κ)).toFinset ⊆ B.toFinset := by
    rintro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hz
    simpa [show κ + (1 - κ) = 1 by ring, MultiBohr.dilate_one] using
      B.add_dilate_toFinset_subset κ (1 - κ) (Finset.add_mem_add hx hy)
  have hsdiff_sub : B.toFinset \ (x +ᵥ B.toFinset) ⊆
      B.toFinset \ (x +ᵥ (B.dilate (1 - κ)).toFinset) :=
    Finset.sdiff_subset_sdiff Subset.rfl (Finset.vadd_finset_subset_vadd_finset hinner_sub)
  have hcard_vadd : #(x +ᵥ (B.dilate (1 - κ)).toFinset) = #(B.dilate (1 - κ)).toFinset := by
    rw [Finset.vadd_finset_def,
      Finset.card_image_of_injective _ fun _ _ (h : x +ᵥ _ = x +ᵥ _) ↦ add_left_cancel h]
  have hcard_le : #(B.toFinset \ (x +ᵥ B.toFinset)) ≤
      #B.toFinset - #(B.dilate (1 - κ)).toFinset :=
    (Finset.card_le_card hsdiff_sub).trans_eq
      ((Finset.card_sdiff_of_subset hvadd_sub).trans (by rw [hcard_vadd]))
  have hcard_real : (#(B.toFinset \ (x +ᵥ B.toFinset)) : ℝ) ≤
      (#B.toFinset : ℝ) - (#(B.dilate (1 - κ)).toFinset : ℝ) := by
    have h1 : (#(B.toFinset \ (x +ᵥ B.toFinset)) : ℝ) ≤
        ((#B.toFinset - #(B.dilate (1 - κ)).toFinset : ℕ) : ℝ) := by exact_mod_cast hcard_le
    rwa [Nat.cast_sub (Finset.card_le_card hinner_sub)] at h1
  have hlow := hB.le_card_dilate (by rwa [abs_neg, abs_of_nonneg hκ0] :
    |-κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)))
  rw [abs_neg, abs_of_nonneg hκ0, show 1 + (-κ) = 1 - κ by ring] at hlow
  linarith

/-- Symmetric translation stability `(x +ᵥ B.toFinset) \ B.toFinset` for a regular multi-width
Bohr set `B` and `x ∈ (B.dilate κ).toFinset`. -/
theorem MultiBohr.IsRegular.card_vadd_sdiff_le [DecidableEq G] {B : MultiBohr G} (hB : B.IsRegular)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ)))
    {x : G} (hx : x ∈ (B.dilate κ).toFinset) :
    (#((x +ᵥ B.toFinset) \ B.toFinset) : ℝ) ≤
      100 * (max B.rank 1 : ℝ) * κ * (#B.toFinset : ℝ) := by
  have houter_sub : B.toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
    simpa [MultiBohr.dilate_one] using
      B.dilate_toFinset_mono hB.nonnegWidth (by linarith : 1 ≤ 1 + κ)
  have hvadd_sub : x +ᵥ B.toFinset ⊆ (B.dilate (1 + κ)).toFinset := by
    rintro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hz
    have hmem : y + x ∈ (B.dilate 1).toFinset + (B.dilate κ).toFinset := by
      simpa [MultiBohr.dilate_one] using Finset.add_mem_add hy hx
    simpa [add_comm y x] using B.add_dilate_toFinset_subset 1 κ hmem
  have hcard_le : #((x +ᵥ B.toFinset) \ B.toFinset) ≤
      #(B.dilate (1 + κ)).toFinset - #B.toFinset :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff hvadd_sub Subset.rfl)).trans_eq
      (Finset.card_sdiff_of_subset houter_sub)
  have hcard_real : (#((x +ᵥ B.toFinset) \ B.toFinset) : ℝ) ≤
      (#(B.dilate (1 + κ)).toFinset : ℝ) - (#B.toFinset : ℝ) := by
    have h1 : (#((x +ᵥ B.toFinset) \ B.toFinset) : ℝ) ≤
        ((#(B.dilate (1 + κ)).toFinset - #B.toFinset : ℕ) : ℝ) := by exact_mod_cast hcard_le
    rwa [Nat.cast_sub (Finset.card_le_card houter_sub)] at h1
  have hhi := hB.card_dilate_le (by rwa [abs_of_nonneg hκ0] :
    |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)))
  rw [abs_of_nonneg hκ0] at hhi
  linarith

/-- Any formal multi-width Bohr set with empty frequency set is regular. -/
theorem MultiBohr.IsRegular.rank_zero {B : MultiBohr G} (hfreq : B.freq = ∅) :
    B.IsRegular := by
  refine ⟨fun ψ hψ ↦ by simp [hfreq] at hψ, fun κ _ ↦ ?_⟩
  have hcard₁ : B.toFinset = univ := by ext x; simp [MultiBohr.toFinset, hfreq]
  have hcard₂ : (B.dilate (1 + κ)).toFinset = univ := by
    ext x; simp [MultiBohr.toFinset, MultiBohr.dilate, hfreq]
  rw [hcard₁, hcard₂]
  have hnn : (0 : ℝ) ≤ 100 * (max B.rank 1 : ℝ) * |κ| := by positivity
  have hcard_nn : (0 : ℝ) ≤ #(univ : Finset G) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- Regularity of a uniform-radius `Bohr G` implies regularity of `MultiBohr.ofBohr B`. -/
theorem MultiBohr.IsRegular.ofBohr {B : Bohr G} (hB : B.IsRegular) :
    (MultiBohr.ofBohr B).IsRegular := by
  refine ⟨fun _ _ ↦ hB.radius_pos, fun κ hκ ↦ ?_⟩
  have hκ' : |κ| ≤ 1 / (100 * (max B.rank 1 : ℝ)) := by simpa using hκ
  have hdil_eq : (MultiBohr.ofBohr B).dilate (1 + κ) = MultiBohr.ofBohr (B.dilate (1 + κ)) := by
    ext <;> simp [Bohr.dilate_freq, Bohr.dilate_radius]
  have hdil : ((MultiBohr.ofBohr B).dilate (1 + κ)).toFinset = (B.dilate (1 + κ)).toFinset := by
    rw [hdil_eq, MultiBohr.toFinset_ofBohr]
  simpa [hdil] using hB.2 κ hκ'

end Regularity

/-! ### Grid Helper, Doubling, and Bourgain Regularity for Multi-Width Bohr Sets -/

section GridAndPigeonhole

private noncomputable def gridBin (K : ℕ) (hK : 0 < K) (t : ℝ) : Fin K :=
  ⟨min (K - 1) ⌊(t + 1) * (K : ℝ) / 2⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hK Nat.zero_lt_one)⟩

private lemma abs_sub_le_of_gridBin_eq {K : ℕ} (hK : 0 < K) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1)
    (heq : gridBin K hK t₁ = gridBin K hK t₂) :
    |t₁ - t₂| ≤ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set i := (gridBin K hK t₁).1
  have hbin : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (gridBin K hK t).1 = i →
      (i : ℝ) ≤ (t + 1) * K / 2 ∧ (t + 1) * K / 2 ≤ (i : ℝ) + 1 := by
    intro t ht hti
    have hnn : 0 ≤ (t + 1) * K / 2 := by
      have : 0 ≤ t + 1 := by linarith [ht.1]
      positivity
    have htop : (t + 1) * K / 2 ≤ K := by
      have : t + 1 ≤ 2 := by linarith [ht.2]
      calc (t + 1) * K / 2 ≤ 2 * K / 2 := by gcongr
        _ = K := by ring
    dsimp [gridBin] at hti
    set n := ⌊(t + 1) * (K : ℝ) / 2⌋₊
    rcases le_total (K - 1) n with hkn | hnk
    · have hi_eq : K - 1 = i := by simpa [min_eq_left hkn] using hti
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
      refine ⟨?_, by rw [← hi_eq, hcast]; linarith⟩
      have hle : ((K - 1 : ℕ) : ℝ) ≤ (t + 1) * K / 2 :=
        (Nat.cast_le.mpr hkn).trans (Nat.floor_le hnn)
      rwa [hi_eq] at hle
    · have hi_eq : n = i := by simpa [min_eq_right hnk] using hti
      rw [← hi_eq]
      exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hl₁, hu₁⟩ := hbin t₁ ht₁ rfl
  obtain ⟨hl₂, hu₂⟩ := hbin t₂ ht₂ (congr_arg Fin.val heq.symm)
  have hdiff : |(t₁ - t₂) * K| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hKpos] at hdiff
  rwa [le_div_iff₀ hKpos]

private lemma card_le_card_mul_of_sig {G α : Type*} [AddCommGroup G] [Fintype α]
    (S T : Finset G) (f : G → α) (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x - y ∈ T) :
    #S ≤ Fintype.card α * #T := by
  classical
  have hpart : #S = ∑ a : α, #{x ∈ S | f x = a} := by
    simp [card_eq_sum_card_fiberwise (f := f) (s := S) (t := univ)]
  rw [hpart]
  calc
    ∑ a : α, #{x ∈ S | f x = a}
      ≤ ∑ _a : α, #T := by
        refine sum_le_sum fun a _ ↦ ?_
        rcases ({x ∈ S | f x = a} : Finset G).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
        · simp [hemp]
        · obtain ⟨hx₀S, hx₀f⟩ := mem_filter.mp hx₀
          refine card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
            (fun x₁ _ x₂ _ hsub ↦ sub_left_injective hsub)
          obtain ⟨hxS, hxf⟩ := mem_filter.mp hx
          exact hf x hxS x₀ hx₀S (hxf.trans hx₀f.symm)
    _ = Fintype.card α * #T := by simp

private lemma norm_sub_one_eq_norm_sub {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (x y : G) :
    ‖ψ (x - y) - 1‖ = ‖ψ x - ψ y‖ := by
  calc
    ‖ψ (x - y) - 1‖ = ‖ψ y‖ * ‖ψ (x - y) - 1‖ := by rw [ψ.norm_apply, one_mul]
    _ = ‖ψ y * (ψ (x - y) - 1)‖ := (norm_mul _ _).symm
    _ = ‖ψ x - ψ y‖ := by
        congr 1; rw [mul_sub, mul_one, ← ψ.map_add_eq_mul, add_sub_cancel]

private lemma norm_sub_le_sqrt_two_mul_of_coord_le {z₁ z₂ : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hre : |z₁.re - z₂.re| ≤ δ) (him : |z₁.im - z₂.im| ≤ δ) :
    ‖z₁ - z₂‖ ≤ Real.sqrt 2 * δ := by
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ (Real.sqrt 2 * δ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre_sq : (z₁ - z₂).re ^ 2 ≤ δ ^ 2 := by
      rw [Complex.sub_re, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (z₁.re - z₂.re)]) hre
    have him_sq : (z₁ - z₂).im ^ 2 ≤ δ ^ 2 := by
      rw [Complex.sub_im, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (z₁.im - z₂.im)]) him
    have hrhs : (Real.sqrt 2 * δ) ^ 2 = δ ^ 2 + δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hrhs, ← sq (z₁ - z₂).re, ← sq (z₁ - z₂).im]
    linarith
  have hpos : 0 ≤ Real.sqrt 2 * δ := by positivity
  nlinarith [norm_nonneg (z₁ - z₂)]

private lemma norm_sub_le_of_bin_sub_one_eq {K : ℕ} (hK : 0 < K) {r : ℝ} (hr : 0 < r)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁ - 1‖ ≤ r) (hz₂ : ‖z₂ - 1‖ ≤ r)
    (hre : gridBin K hK ((z₁ - 1).re / r) = gridBin K hK ((z₂ - 1).re / r))
    (him : gridBin K hK ((z₁ - 1).im / r) = gridBin K hK ((z₂ - 1).im / r)) :
    ‖z₁ - z₂‖ ≤ Real.sqrt 2 * (2 * r / K) := by
  have hmem : ∀ z : ℂ, ‖z‖ ≤ r →
      z.re / r ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im / r ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    have h1 : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans hz
    have h2 : |z.im| ≤ r := (Complex.abs_im_le_norm z).trans hz
    rw [abs_le] at h1 h2
    exact ⟨⟨by rw [le_div_iff₀ hr]; linarith, by rw [div_le_iff₀ hr]; linarith⟩,
      ⟨by rw [le_div_iff₀ hr]; linarith, by rw [div_le_iff₀ hr]; linarith⟩⟩
  obtain ⟨h1_re, h1_im⟩ := hmem (z₁ - 1) hz₁
  obtain ⟨h2_re, h2_im⟩ := hmem (z₂ - 1) hz₂
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hre_div := abs_sub_le_of_gridBin_eq hK h1_re h2_re hre
  have him_div := abs_sub_le_of_gridBin_eq hK h1_im h2_im him
  have hre_diff : |z₁.re - z₂.re| ≤ 2 * r / K := by
    have h1 : |(z₁.re - z₂.re) / r| ≤ 2 / (K : ℝ) := by
      simpa [Complex.sub_re, Complex.one_re, sub_div] using hre_div
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr] at h1
    linarith [show 2 / (K : ℝ) * r = 2 * r / K by ring]
  have him_diff : |z₁.im - z₂.im| ≤ 2 * r / K := by
    have h1 : |(z₁.im - z₂.im) / r| ≤ 2 / (K : ℝ) := by
      simpa [Complex.sub_im, Complex.one_im, sub_div] using him_div
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr] at h1
    linarith [show 2 / (K : ℝ) * r = 2 * r / K by ring]
  exact norm_sub_le_sqrt_two_mul_of_coord_le (by positivity) hre_diff him_diff

end GridAndPigeonhole

section DoublingAndBourgain

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Chordal multi-width Bohr doubling bound**: for every finite frequency set `Γ` on a finite
abelian group `G` and every width function `w` with `∀ ψ ∈ Γ, 0 ≤ w ψ`,
`#(bohrVecFinset Γ w) ≤ 36 ^ #Γ * #(bohrVecFinset Γ (fun ψ ↦ w ψ / 2))`. -/
theorem card_bohrVecFinset_le_thirtySix_pow_mul_half (Γ : Finset (AddChar G ℂ))
    {w : AddChar G ℂ → ℝ} (hw : ∀ ψ ∈ Γ, 0 ≤ w ψ) :
    #(bohrVecFinset Γ w) ≤ 36 ^ #Γ * #(bohrVecFinset Γ (fun ψ ↦ w ψ / 2)) := by
  classical
  let bin6 := gridBin 6 (by decide)
  let cell : ℂ → ℝ → Fin 6 × Fin 6 := fun z r ↦
    if 0 < r then (bin6 (z.re / r), bin6 (z.im / r)) else (0, 0)
  let C : G → (Γ → Fin 6 × Fin 6) := fun x ψ ↦ cell (ψ.1 x - 1) (w ψ.1)
  have hcard : Fintype.card (Γ → Fin 6 × Fin 6) = 36 ^ #Γ := by
    simp [show (6 : ℕ) * 6 = 36 by decide]
  rw [← hcard]
  refine card_le_card_mul_of_sig (bohrVecFinset Γ w)
    (bohrVecFinset Γ (fun ψ ↦ w ψ / 2)) C ?_
  intro x hx y hy hxy
  rw [mem_bohrVecFinset_iff]
  intro ψ hψ
  have hxψ : ‖ψ x - 1‖ ≤ w ψ := (mem_bohrVecFinset_iff.mp hx) ψ hψ
  have hyψ : ‖ψ y - 1‖ ≤ w ψ := (mem_bohrVecFinset_iff.mp hy) ψ hψ
  rcases eq_or_lt_of_le (hw ψ hψ) with hw0 | hw_pos
  · have hxe : ψ x = 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hw0 ▸ hxψ) (norm_nonneg _)))
    have hye : ψ y = 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hw0 ▸ hyψ) (norm_nonneg _)))
    rw [norm_sub_one_eq_norm_sub, hxe, hye, sub_self, norm_zero, ← hw0]
    norm_num
  · have hc : (bin6 ((ψ x - 1).re / w ψ), bin6 ((ψ x - 1).im / w ψ)) =
        (bin6 ((ψ y - 1).re / w ψ), bin6 ((ψ y - 1).im / w ψ)) := by
      have h0 : C x ⟨ψ, hψ⟩ = C y ⟨ψ, hψ⟩ := congr_fun hxy ⟨ψ, hψ⟩
      dsimp only [C, cell] at h0
      split_ifs at h0 with hpos
      · exact h0
      · exact False.elim (hpos hw_pos)
    rw [norm_sub_one_eq_norm_sub]
    have hnorm := norm_sub_le_of_bin_sub_one_eq (by decide) hw_pos hxψ hyψ
      (Prod.ext_iff.mp hc).1 (Prod.ext_iff.mp hc).2
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hstep : Real.sqrt 2 * (2 * w ψ / ((6 : ℕ) : ℝ)) ≤ w ψ / 2 := by
      norm_num
      nlinarith [hw_pos]
    exact hnorm.trans hstep

/-- Doubling bound for `MultiBohr`: `#B.toFinset ≤ 36 ^ B.rank * #(B.dilate (1 / 2)).toFinset`
whenever `B.NonnegWidth`. -/
theorem MultiBohr.card_toFinset_le_thirtySix_pow_mul_half {B : MultiBohr G} (hB : B.NonnegWidth) :
    #B.toFinset ≤ 36 ^ B.rank * #(B.dilate (1 / 2)).toFinset := by
  simpa [MultiBohr.toFinset, MultiBohr.dilate, MultiBohr.rank, div_eq_inv_mul] using
    card_bohrVecFinset_le_thirtySix_pow_mul_half B.freq hB

private lemma log_thirtySix_lt_four : Real.log 36 < 4 := by
  have h36 : (36 : ℝ) = 2 ^ 2 * 3 ^ 2 := by norm_num
  rw [h36, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact (inv_anti₀ hpos hneg).trans_eq (by simp)
  have hrat : (1 - u)⁻¹ ≤ 1 + 2 * u := by rw [inv_le_iff_one_le_mul₀' hpos]; nlinarith
  exact hinv.trans hrat

private lemma sum_fin_list_map {α : Type*} (L : List α) (f : α → ℝ) :
    ∑ i : Fin L.length, f L[i] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs => simp [Fin.sum_univ_succ]

private lemma rising_sun_right (g : ℝ → ℝ) {K : ℝ} (hK : 0 < K) {a b : ℝ} (hab : a ≤ b)
    (hmono : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → g s ≤ g t)
    (P : Finset ℝ) (hP : ∀ p ∈ P, a < p ∧ p ≤ b)
    (hconst : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b →
      (∀ p ∈ P, ¬(s < p ∧ p ≤ t)) → g s = g t) :
    ∃ L : List (ℝ × ℝ),
      (∀ t ∈ Set.Ico a b, (∃ y ∈ Set.Ioc t b, K * (y - t) < g y - g t) →
        ∃ lr ∈ L, t ∈ Set.Ico lr.1 lr.2) ∧
      (L.map fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤ (g b - g a) / K := by
  classical
  induction hn : P.card using Nat.strong_induction_on generalizing a P with
  | ind n ih =>
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · refine ⟨[], fun t ht ⟨y, hy, hbad⟩ ↦ ?_,
        by simp [div_nonneg (sub_nonneg.mpr (hmono le_rfl hab le_rfl)) hK.le]⟩
      have hgy : g t = g y := hconst ht.1 hy.1.le hy.2 (by simp)
      have hpos : 0 < K * (y - t) := mul_pos hK (sub_pos.mpr hy.1)
      linarith
    · let F : ℝ → ℝ := fun x ↦ g x - K * x
      obtain ⟨pstar, hpstar_mem, hpstar_max⟩ := P.exists_max_image F hPne
      obtain ⟨hpstar_a, hpstar_b⟩ := hP pstar hpstar_mem
      have hnot_bad_of_le : ∀ t ∈ Set.Ico a pstar, F pstar ≤ F t →
          ¬∃ y ∈ Set.Ioc t b, K * (y - t) < g y - g t := by
        intro t ht hFt ⟨y, hy, hbad⟩
        have hFy : F t < F y := by dsimp [F]; linarith
        have hg_lt : g t < g y := by
          dsimp [F] at hFy; linarith [mul_lt_mul_of_pos_left hy.1 hK]
        have hex_jump : ∃ u ∈ P, t < u ∧ u ≤ y := by
          by_contra hno; push Not at hno
          linarith [hconst ht.1 hy.1.le hy.2 fun u hu ⟨htu, huy⟩ ↦ (hno u hu htu).not_ge huy]
        let U : Finset ℝ := P.filter fun u ↦ u ≤ y
        have hUne : U.Nonempty := by
          obtain ⟨w, hwP, _, hwy⟩ := hex_jump; exact ⟨w, mem_filter.mpr ⟨hwP, hwy⟩⟩
        let u := U.max' hUne
        have huP : u ∈ P := (mem_filter.mp (U.max'_mem hUne)).1
        have huy : u ≤ y := (mem_filter.mp (U.max'_mem hUne)).2
        have htu : t < u := by
          obtain ⟨w, hwP, htw, hwy⟩ := hex_jump
          exact htw.trans_le (U.le_max' w (mem_filter.mpr ⟨hwP, hwy⟩))
        have hguy : g u = g y :=
          hconst (ht.1.trans htu.le) huy hy.2 fun z hz ⟨_, hzy⟩ ↦ by
            linarith [U.le_max' z (mem_filter.mpr ⟨hz, hzy⟩)]
        have hFyFu : F y ≤ F u := by
          dsimp [F]; rw [hguy]; linarith [mul_le_mul_of_nonneg_left huy hK.le]
        linarith [hpstar_max u huP]
      let P' : Finset ℝ := P.filter fun q ↦ pstar < q
      have hP'card : P'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl pstar (mem_filter.mp (hsub hpstar_mem)).2⟩
      have hP' : ∀ q ∈ P', pstar < q ∧ q ≤ b := fun q hq ↦
        ⟨(mem_filter.mp hq).2, (hP q (mem_filter.mp hq).1).2⟩
      have hmono' : ∀ ⦃s t : ℝ⦄, pstar ≤ s → s ≤ t → t ≤ b → g s ≤ g t :=
        fun s t hs hst htb ↦ hmono (hpstar_a.le.trans hs) hst htb
      have hconst' : ∀ ⦃s t : ℝ⦄, pstar ≤ s → s ≤ t → t ≤ b →
          (∀ q ∈ P', ¬(s < q ∧ q ≤ t)) → g s = g t := fun s t hs hst htb hno ↦
        hconst (hpstar_a.le.trans hs) hst htb fun q hq ⟨hsq, hqt⟩ ↦
          hno q (mem_filter.mpr ⟨hq, hs.trans_lt hsq⟩) ⟨hsq, hqt⟩
      obtain ⟨L', hL'cov, hL'sum⟩ := ih P'.card hP'card hpstar_b hmono' P' hP' hconst' rfl
      let P_before : Finset ℝ := insert a (P.filter fun q ↦ q < pstar)
      have hP_before_bounds : ∀ q ∈ P_before, a ≤ q ∧ q < pstar := by
        intro q hq; rcases mem_insert.mp hq with rfl | hq'
        · exact ⟨le_rfl, hpstar_a⟩
        · exact ⟨(hP q (mem_filter.mp hq').1).1.le, (mem_filter.mp hq').2⟩
      let T : Finset ℝ := P_before.filter fun q ↦
        ∃ t ∈ Set.Ico a pstar, q ≤ t ∧ (∀ u ∈ P, ¬(q < u ∧ u ≤ t)) ∧ F t < F pstar
      have hstep_q : ∀ t ∈ Set.Ico a pstar, ∃ q ∈ P_before, q ≤ t ∧
          (∀ u ∈ P, ¬(q < u ∧ u ≤ t)) := by
        intro t ht
        let S_t : Finset ℝ := P_before.filter fun q ↦ q ≤ t
        have hSt_ne : S_t.Nonempty := ⟨a, mem_filter.mpr ⟨mem_insert_self a _, ht.1⟩⟩
        refine ⟨S_t.max' hSt_ne, (mem_filter.mp (S_t.max'_mem hSt_ne)).1,
          (mem_filter.mp (S_t.max'_mem hSt_ne)).2, fun u hu ⟨_, hut⟩ ↦ ?_⟩
        linarith [S_t.le_max' u (mem_filter.mpr
          ⟨mem_insert_of_mem (mem_filter.mpr ⟨hu, hut.trans_lt ht.2⟩), hut⟩)]
      rcases T.eq_empty_or_nonempty with hTempty | hTne
      · refine ⟨L', fun t ht hbad ↦ ?_, ?_⟩
        · rcases lt_or_ge t pstar with htp | hpt
          · obtain ⟨q, hq_Pb, hqt, hq_no⟩ := hstep_q t ⟨ht.1, htp⟩
            have hFt_ge : F pstar ≤ F t := by
              by_contra hFt_lt; push Not at hFt_lt
              have hqT : q ∈ T := mem_filter.mpr ⟨hq_Pb, t, ⟨ht.1, htp⟩, hqt, hq_no, hFt_lt⟩
              simp [hTempty] at hqT
            exact False.elim (hnot_bad_of_le t ⟨ht.1, htp⟩ hFt_ge hbad)
          · exact hL'cov t ⟨hpt, ht.2⟩ hbad
        · exact hL'sum.trans (div_le_div_of_nonneg_right
            (by linarith [hmono le_rfl hpstar_a.le hpstar_b]) hK.le)
      · let qstar := T.min' hTne
        have hqstar_T : qstar ∈ T := T.min'_mem hTne
        obtain ⟨hqstar_a, hqstar_p⟩ := hP_before_bounds qstar (mem_filter.mp hqstar_T).1
        obtain ⟨t₀, ht₀, hqstar_t₀, ht₀_no, hFt₀⟩ := (mem_filter.mp hqstar_T).2
        have hg_qt₀ : g qstar = g t₀ := hconst hqstar_a hqstar_t₀ (ht₀.2.le.trans hpstar_b) ht₀_no
        have hrat_lt : (g qstar - F pstar) / K < t₀ := by
          rw [div_lt_iff₀ hK]; dsimp [F] at hFt₀; rw [← hg_qt₀] at hFt₀; linarith
        let l : ℝ := max qstar ((g qstar - F pstar) / K)
        have hlp : l < pstar := max_lt hqstar_p (hrat_lt.trans ht₀.2)
        refine ⟨(l, pstar) :: L', fun t ht hbad ↦ ?_, ?_⟩
        · rcases lt_or_ge t pstar with htp | hpt
          · rcases le_or_gt l t with hlt | htl
            · exact ⟨(l, pstar), by simp, hlt, htp⟩
            · obtain ⟨q, hq_Pb, hqt, hq_no⟩ := hstep_q t ⟨ht.1, htp⟩
              have hFt_ge : F pstar ≤ F t := by
                by_contra hFt_lt; push Not at hFt_lt
                have hqT : q ∈ T := mem_filter.mpr ⟨hq_Pb, t, ⟨ht.1, htp⟩, hqt, hq_no, hFt_lt⟩
                have ht_lt_rat : t < (g qstar - F pstar) / K := by
                  rcases lt_max_iff.mp htl with h1 | h2
                  · linarith [(T.min'_le q hqT).trans hqt]
                  · exact h2
                have hKt_lt : K * t < g qstar - F pstar := by
                  rw [mul_comm]; exact (lt_div_iff₀ hK).mp ht_lt_rat
                have hg_qt := hmono hqstar_a ((T.min'_le q hqT).trans hqt) (htp.le.trans hpstar_b)
                dsimp [F] at hFt_lt; linarith
              exact False.elim (hnot_bad_of_le t ⟨ht.1, htp⟩ hFt_ge hbad)
          · obtain ⟨lr, hlr_mem, hlr_t⟩ := hL'cov t ⟨hpt, ht.2⟩ hbad
            exact ⟨lr, by simp [hlr_mem], hlr_t⟩
        · simp only [List.map_cons, List.sum_cons, max_eq_right (sub_nonneg.mpr hlp.le)]
          have hpl_le : pstar - l ≤ (g pstar - g a) / K := by
            have hl_ge : (g qstar - F pstar) / K ≤ l := le_max_right _ _
            have hga_gq := hmono le_rfl hqstar_a (hqstar_p.le.trans hpstar_b)
            have hdiff : pstar - (g qstar - F pstar) / K = (g pstar - g qstar) / K := by
              dsimp [F]; field_simp [hK.ne']; ring
            calc pstar - l ≤ pstar - (g qstar - F pstar) / K := by linarith
              _ = (g pstar - g qstar) / K := hdiff
              _ ≤ (g pstar - g a) / K := div_le_div_of_nonneg_right (by linarith) hK.le
          calc (pstar - l) + (L'.map fun lr ↦ max 0 (lr.2 - lr.1)).sum
              ≤ (g pstar - g a) / K + (g b - g pstar) / K := add_le_add hpl_le hL'sum
            _ = (g b - g a) / K := by ring

private noncomputable def leftLimitStep (g : ℝ → ℝ) (P : Finset ℝ) (t : ℝ) : ℝ :=
  if t ∈ P then g ((insert (1 / 2) (P.filter fun q ↦ q < t)).max' ⟨1 / 2, mem_insert_self _ _⟩)
  else g t

private lemma leftLimitStep_eq (g : ℝ → ℝ) (P : Finset ℝ)
    (hP_bounds : ∀ p ∈ P, 1 / 2 < p ∧ p ≤ 1) {t : ℝ} (ht : t ∈ P) :
    ∃ p' ∈ insert (1 / 2) (P.filter fun q ↦ q < t),
      1 / 2 ≤ p' ∧ p' < t ∧ (∀ q ∈ P, ¬(p' < q ∧ q < t)) ∧ leftLimitStep g P t = g p' := by
  classical
  let S := insert (1 / 2) (P.filter fun q ↦ q < t)
  have hne : S.Nonempty := ⟨1 / 2, mem_insert_self _ _⟩
  let p' := S.max' hne
  have hp'mem : p' ∈ S := Finset.max'_mem _ hne
  have hp'ge : 1 / 2 ≤ p' := by
    rcases mem_insert.mp hp'mem with hp'eq | hq'
    · rw [hp'eq]
    · exact (hP_bounds p' (mem_filter.mp hq').1).1.le
  have hp'lt : p' < t := by
    rcases mem_insert.mp hp'mem with hp'eq | hq'
    · rw [hp'eq]; exact (hP_bounds t ht).1
    · exact (mem_filter.mp hq').2
  have hp'no : ∀ q ∈ P, ¬(p' < q ∧ q < t) := fun q hq ⟨_, hqt⟩ ↦ by
    have hle := Finset.le_max' S q (mem_insert_of_mem (mem_filter.mpr ⟨hq, hqt⟩))
    linarith
  exact ⟨p', hp'mem, hp'ge, hp'lt, hp'no, by simp [leftLimitStep, ht, S, p']⟩

private lemma leftLimitStep_mono (g : ℝ → ℝ) (P : Finset ℝ)
    (hg_mono : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 → g s ≤ g t)
    (hP_bounds : ∀ p ∈ P, 1 / 2 < p ∧ p ≤ 1)
    (hg_const : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 →
      (∀ p ∈ P, ¬(s < p ∧ p ≤ t)) → g s = g t) :
    ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 → leftLimitStep g P s ≤ leftLimitStep g P t := by
  classical
  intro s t hs hst ht
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · rfl
  have hgs_le : leftLimitStep g P s ≤ g s := by
    by_cases hsP : s ∈ P
    · obtain ⟨p', _, hp'ge, hp'lt, _, heq⟩ := leftLimitStep_eq g P hP_bounds hsP
      rw [heq]; exact hg_mono hp'ge hp'lt.le (hst.trans ht)
    · simp [leftLimitStep, hsP]
  by_cases htP : t ∈ P
  · obtain ⟨p', _, hp'ge, hp'lt, hp'no, heq⟩ := leftLimitStep_eq g P hP_bounds htP
    rw [heq]
    rcases le_or_gt s p' with hsp' | hp's
    · exact hgs_le.trans (hg_mono hs hsp' (hp'lt.le.trans ht))
    · have hgs_eq : g p' = g s :=
        hg_const hp'ge hp's.le (hst.trans ht) fun q hq ⟨hp'q, hqs⟩ ↦
          hp'no q hq ⟨hp'q, hqs.trans_lt hst_lt⟩
      rw [hgs_eq]; exact hgs_le
  · rw [show leftLimitStep g P t = g t by simp [leftLimitStep, htP]]
    exact hgs_le.trans (hg_mono hs hst ht)

private lemma reflectedStep_const (g : ℝ → ℝ) (P : Finset ℝ)
    (hP_bounds : ∀ p ∈ P, 1 / 2 < p ∧ p ≤ 1)
    (hg_const : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 →
      (∀ p ∈ P, ¬(s < p ∧ p ≤ t)) → g s = g t) :
    let g_hat := fun u ↦ -leftLimitStep g P (3 / 2 - u)
    let Q := (P.filter fun p ↦ p < 1).image fun p ↦ 3 / 2 - p
    ∀ ⦃u v : ℝ⦄, 1 / 2 ≤ u → u ≤ v → v ≤ 1 →
      (∀ q ∈ Q, ¬(u < q ∧ q ≤ v)) → g_hat u = g_hat v := by
  classical
  intro g_hat Q u v hu huv hv hno
  dsimp [g_hat]; congr 1
  let s := 3 / 2 - v
  let t := 3 / 2 - u
  have hs : 1 / 2 ≤ s := by dsimp [s]; linarith
  have ht : t ≤ 1 := by dsimp [t]; linarith
  have hst : s ≤ t := by dsimp [s, t]; linarith
  have hnoP : ∀ p ∈ P, p < 1 → ¬(s ≤ p ∧ p < t) := fun p hp hp1 ⟨hsp, hpt⟩ ↦
    hno (3 / 2 - p) (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hp1⟩, rfl⟩)
      ⟨by dsimp [t] at hpt; linarith, by dsimp [s] at hsp; linarith⟩
  rcases eq_or_lt_of_le hst with heq | hst_lt
  · exact congrArg (leftLimitStep g P) heq.symm
  · have hs_notP : s ∉ P := fun hsP ↦ hnoP s hsP (hst_lt.trans_le ht) ⟨le_rfl, hst_lt⟩
    rw [show leftLimitStep g P s = g s by simp [leftLimitStep, hs_notP]]
    by_cases htP : t ∈ P
    · obtain ⟨p', hp'mem, hp'ge, hp'lt, hp'no, heq⟩ := leftLimitStep_eq g P hP_bounds htP
      rw [heq]
      have hp'le_s : p' ≤ s := by
        by_contra hsp'; push Not at hsp'
        rcases eq_or_lt_of_le hp'ge with hp'half | hp'gt
        · linarith
        · have hp'P : p' ∈ P := by
            rcases mem_insert.mp hp'mem with h12 | hp'f
            · linarith
            · exact (mem_filter.mp hp'f).1
          exact hnoP p' hp'P (hp'lt.trans_le ht) ⟨hsp'.le, hp'lt⟩
      exact hg_const hp'ge hp'le_s (hst.trans ht) fun q hq ⟨hp'q, hqs⟩ ↦
        hp'no q hq ⟨hp'q, hqs.trans_lt hst_lt⟩
    · rw [show leftLimitStep g P t = g t by simp [leftLimitStep, htP]]
      symm
      refine hg_const hs hst ht fun q hq ⟨hsq, hqt⟩ ↦ ?_
      rcases eq_or_lt_of_le hqt with hq_eq | hqt_lt
      · exact htP (hq_eq ▸ hq)
      · exact hnoP q hq (hqt_lt.trans_le ht) ⟨hsq.le, hqt_lt⟩

private lemma exists_good_scale_of_jump_set (g : ℝ → ℝ) (P : Finset ℝ) {D : ℝ} (hD_pos : 0 < D)
    (hg_mono : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 → g s ≤ g t)
    (hg_total : g 1 - g (1 / 2) ≤ 4 * D)
    (hP_bounds : ∀ p ∈ P, 1 / 2 < p ∧ p ≤ 1)
    (hg_const : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 →
      (∀ p ∈ P, ¬(s < p ∧ p ≤ t)) → g s = g t) :
    ∃ t₀ ∈ Set.Ico (5 / 8 : ℝ) (7 / 8),
      (¬∃ y ∈ Set.Ioc t₀ 1, (50 * D) * (y - t₀) < g y - g t₀) ∧
      (¬∃ x ∈ Set.Ico (1 / 2) t₀, (50 * D) * (t₀ - x) < g t₀ - g x) := by
  classical
  let K : ℝ := 50 * D
  have hK_pos : 0 < K := by positivity
  obtain ⟨L₁, hL₁cov, hL₁sum⟩ := rising_sun_right g hK_pos (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hg_mono P hP_bounds hg_const
  have hdiv_eq : (4 * D) / K = 2 / 25 := by dsimp [K]; field_simp [hD_pos.ne']; norm_num
  have hL₁_bound : (L₁.map fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤ 2 / 25 := by
    linarith [div_le_div_of_nonneg_right hg_total hK_pos.le, hdiv_eq]
  let g_hat : ℝ → ℝ := fun u ↦ -leftLimitStep g P (3 / 2 - u)
  let Q : Finset ℝ := (P.filter fun p ↦ p < 1).image fun p ↦ 3 / 2 - p
  have hQ_bounds : ∀ q ∈ Q, 1 / 2 < q ∧ q ≤ 1 := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hp_mem, hp_lt1⟩ := mem_filter.mp hp
    exact ⟨by linarith, by linarith [(hP_bounds p hp_mem).1]⟩
  have hgh_mono : ∀ ⦃u v : ℝ⦄, 1 / 2 ≤ u → u ≤ v → v ≤ 1 → g_hat u ≤ g_hat v :=
    fun u v hu huv hv ↦ neg_le_neg
      (leftLimitStep_mono g P hg_mono hP_bounds hg_const (by linarith) (by linarith) (by linarith))
  obtain ⟨L₂, hL₂cov, hL₂sum⟩ := rising_sun_right g_hat hK_pos (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hgh_mono Q hQ_bounds (reflectedStep_const g P hP_bounds hg_const)
  have hgh_total : g_hat 1 - g_hat (1 / 2) ≤ 4 * D := by
    have h12notP : (1 / 2 : ℝ) ∉ P := fun h ↦ lt_irrefl _ (hP_bounds (1 / 2) h).1
    have hhat1 : g_hat 1 = -g (1 / 2) := by
      dsimp [g_hat]
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, leftLimitStep,
        ite_eq_right_iff.mpr fun h ↦ False.elim (h12notP h)]
    have hhat12 : -g 1 ≤ g_hat (1 / 2) := by
      dsimp [g_hat]; rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by ring]
      by_cases h1P : (1 : ℝ) ∈ P
      · obtain ⟨p', _, hp'ge, hp'lt, _, heq⟩ := leftLimitStep_eq g P hP_bounds h1P
        rw [heq]; linarith [hg_mono hp'ge hp'lt.le le_rfl]
      · simp [leftLimitStep, h1P]
    linarith
  have hL₂_bound : (L₂.map fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤ 2 / 25 := by
    linarith [div_le_div_of_nonneg_right hgh_total hK_pos.le, hdiv_eq]
  have hden_pos : (0 : ℝ) < (L₂.length : ℝ) + P.card + 1 := by
    have h1 : (0 : ℝ) ≤ L₂.length := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    linarith
  let ε : ℝ := 1 / (200 * ((L₂.length : ℝ) + P.card + 1))
  have hε_pos : 0 < ε := one_div_pos.mpr (mul_pos (by norm_num) hden_pos)
  let L₂_shift : List (ℝ × ℝ) := L₂.map fun lr ↦ (3 / 2 - lr.2, 3 / 2 - lr.1 + ε)
  let L_jump : List (ℝ × ℝ) := P.toList.map fun p ↦ (p, p + ε)
  let L : List (ℝ × ℝ) := L₁ ++ (L₂_shift ++ L_jump)
  have hL_sum_lt : (L.map fun lr ↦ max 0 (lr.2 - lr.1)).sum < 1 / 4 := by
    have hshift_sum : ∀ M : List (ℝ × ℝ),
        ((M.map fun lr ↦ (3 / 2 - lr.2, 3 / 2 - lr.1 + ε)).map
          fun lr ↦ max 0 (lr.2 - lr.1)).sum ≤
          (M.map fun lr ↦ max 0 (lr.2 - lr.1)).sum + (M.length : ℝ) * ε := by
      intro M
      induction M with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.length_cons, Nat.cast_add, Nat.cast_one]
        have hterm : max 0 ((3 / 2 - x.1 + ε) - (3 / 2 - x.2)) ≤ max 0 (x.2 - x.1) + ε := by
          rw [show (3 / 2 - x.1 + ε) - (3 / 2 - x.2) = (x.2 - x.1) + ε by ring]
          exact max_le (by linarith [le_max_left 0 (x.2 - x.1), hε_pos])
            (by linarith [le_max_right 0 (x.2 - x.1)])
        linarith
    have hL_jump_sum : (L_jump.map fun lr ↦ max 0 (lr.2 - lr.1)).sum = (P.card : ℝ) * ε := by
      have hsum_map : (L_jump.map fun lr ↦ max 0 (lr.2 - lr.1)).sum =
          (P.toList.map fun _ ↦ ε).sum := by
        dsimp [L_jump]; rw [List.map_map]; congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        dsimp only [Function.comp_def]; rw [show p + ε - p = ε by ring, max_eq_right hε_pos.le]
      rw [hsum_map, List.map_const', List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
    have hε_total : ((L₂.length : ℝ) + P.card) * ε < 1 / 100 := by
      have hlt1 : ((L₂.length : ℝ) + P.card) / ((L₂.length : ℝ) + P.card + 1) < 1 := by
        rw [div_lt_one hden_pos]; linarith
      have hmul : ((L₂.length : ℝ) + P.card) * ε =
          (((L₂.length : ℝ) + P.card) / ((L₂.length : ℝ) + P.card + 1)) / 200 := by
        dsimp [ε]; rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [hmul]; linarith
    dsimp [L]; rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    linarith [hshift_sum L₂]
  by_contra hnone; push Not at hnone
  have hcov : Set.Ico (5 / 8 : ℝ) (7 / 8) ⊆ ⋃ i : Fin L.length, Set.Ico L[i].1 L[i].2 := by
    intro t ht
    have ht_in : ∃ lr ∈ L, t ∈ Set.Ico lr.1 lr.2 := by
      by_cases hright : ∃ y ∈ Set.Ioc t 1, K * (y - t) < g y - g t
      · obtain ⟨lr, hlr, htlr⟩ := hL₁cov t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hright
        exact ⟨lr, by simp [L, hlr], htlr⟩
      · obtain ⟨x, hx, hleft⟩ := hnone t ht (fun y hy ↦ not_lt.mp fun hlt ↦ hright ⟨y, hy, hlt⟩)
        by_cases htP : t ∈ P
        · refine ⟨(t, t + ε), ?_, ⟨le_rfl, by linarith⟩⟩
          simp only [L, List.mem_append, L_jump, List.mem_map, Finset.mem_toList]
          exact Or.inr (Or.inr ⟨t, htP, rfl⟩)
        · have hgx_lt : g x < g t := by
            linarith [mul_pos hK_pos (sub_pos.mpr hx.2)]
          have hex_p : ∃ p ∈ P, x < p ∧ p < t := by
            by_contra hno; push Not at hno
            have heq : g x = g t := by
              refine hg_const hx.1 hx.2.le (by linarith [ht.2]) fun p hp ⟨hxp, hpt⟩ ↦ ?_
              rcases eq_or_lt_of_le hpt with rfl | hpt_lt
              · exact htP hp
              · exact (hno p hp hxp).not_gt hpt_lt
            linarith
          let S_p : Finset ℝ := P.filter fun p ↦ x < p
          have hSp_ne : S_p.Nonempty := by
            obtain ⟨w, hwP, hxw, _⟩ := hex_p; exact ⟨w, mem_filter.mpr ⟨hwP, hxw⟩⟩
          let p_next := S_p.min' hSp_ne
          have hpP : p_next ∈ P := (mem_filter.mp (S_p.min'_mem hSp_ne)).1
          have hxp : x < p_next := (mem_filter.mp (S_p.min'_mem hSp_ne)).2
          have hpt : p_next < t := by
            obtain ⟨w, hwP, hxw, hwt⟩ := hex_p
            exact (S_p.min'_le w (mem_filter.mpr ⟨hwP, hxw⟩)).trans_lt hwt
          obtain ⟨p', hp'mem, hp'ge, hp'lt, hp'no, hgm_pnext⟩ :=
            leftLimitStep_eq g P hP_bounds hpP
          have hp'le_x : p' ≤ x := by
            by_contra hxp'; push Not at hxp'
            have hp'P : p' ∈ P := by
              rcases mem_insert.mp hp'mem with rfl | hp'f
              · linarith [hx.1]
              · exact (mem_filter.mp hp'f).1
            linarith [S_p.min'_le p' (mem_filter.mpr ⟨hp'P, hxp'⟩)]
          have hgp'_x : g p' = g x :=
            hg_const hp'ge hp'le_x (hx.2.le.trans (by linarith [ht.2])) fun q hq ⟨hp'q, hqx⟩ ↦
              hp'no q hq ⟨hp'q, hqx.trans_lt hxp⟩
          have hbad_hat : K * ((3 / 2 - p_next) - (3 / 2 - t)) <
              g_hat (3 / 2 - p_next) - g_hat (3 / 2 - t) := by
            have hgt_hat : g_hat (3 / 2 - t) = -g t := by
              dsimp [g_hat]; rw [show 3 / 2 - (3 / 2 - t) = t by ring]; simp [leftLimitStep, htP]
            have hgp_hat : g_hat (3 / 2 - p_next) = -g x := by
              dsimp [g_hat]
              rw [show 3 / 2 - (3 / 2 - p_next) = p_next by ring, hgm_pnext, hgp'_x]
            rw [hgt_hat, hgp_hat]
            linarith [mul_lt_mul_of_pos_left (by linarith : t - p_next < t - x) hK_pos]
          obtain ⟨lr, hlr_mem, hlr_u⟩ :=
            hL₂cov (3 / 2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
              ⟨3 / 2 - p_next, ⟨by linarith, by linarith [(hP_bounds p_next hpP).1]⟩, hbad_hat⟩
          refine ⟨(3 / 2 - lr.2, 3 / 2 - lr.1 + ε), ?_,
            ⟨by linarith [hlr_u.2], by linarith [hlr_u.1]⟩⟩
          simp only [L, List.mem_append, L₂_shift, List.mem_map]
          exact Or.inr (Or.inl ⟨lr, hlr_mem, rfl⟩)
    obtain ⟨lr, hlr_mem, htlr⟩ := ht_in
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlr_mem
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, htlr⟩
  have hlen := le_sum_length_of_Ico_subset_biUnion univ (fun i : Fin L.length ↦ L[i].1)
    (fun i : Fin L.length ↦ L[i].2) (by simpa using hcov)
  rw [sum_fin_list_map L (fun lr ↦ max 0 (lr.2 - lr.1))] at hlen
  linarith

/-- **Bourgain's regularity existence theorem for multi-width Bohr sets (tighter `[5/8, 7/8)`
form)**: for every finite frequency set `Γ` on a finite abelian group `G` and every width
function `w` with `∀ ψ ∈ Γ, 0 < w ψ`, there exists `t ∈ Set.Ico (5 / 8 : ℝ) (7 / 8)` such that
`(MultiBohr.mk Γ (fun ψ ↦ t * w ψ)).IsRegular`. -/
theorem exists_regular_multiBohr_between_Ico (Γ : Finset (AddChar G ℂ)) {w : AddChar G ℂ → ℝ}
    (hw : ∀ ψ ∈ Γ, 0 < w ψ) :
    ∃ t ∈ Set.Ico (5 / 8 : ℝ) (7 / 8), (MultiBohr.mk Γ (fun ψ ↦ t * w ψ)).IsRegular := by
  classical
  rcases Γ.eq_empty_or_nonempty with rfl | hΓ
  · exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, MultiBohr.IsRegular.rank_zero rfl⟩
  · have hD_eq : (max Γ.card 1 : ℝ) = Γ.card := max_eq_left (by exact_mod_cast hΓ.card_pos)
    let D : ℝ := (max Γ.card 1 : ℝ)
    have hD_pos : 0 < D := by positivity
    let g : ℝ → ℝ := fun t ↦ Real.log (#(bohrVecFinset Γ (fun ψ ↦ t * w ψ)) : ℝ)
    have hg_card_pos : ∀ {t : ℝ}, 0 ≤ t → (1 : ℝ) ≤ #(bohrVecFinset Γ (fun ψ ↦ t * w ψ)) :=
      fun ht ↦ by
        exact_mod_cast Finset.card_pos.mpr
          ⟨0, zero_mem_bohrVecFinset fun ψ hψ ↦ mul_nonneg ht (hw ψ hψ).le⟩
    have hg_mono : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 → g s ≤ g t := by
      intro s t hs hst _
      have hspos : (0 : ℝ) < #(bohrVecFinset Γ (fun ψ ↦ s * w ψ)) := by
        linarith [hg_card_pos (by linarith : 0 ≤ s)]
      have hsub := bohrVecFinset_mono (G := G) Subset.rfl fun ψ hψ ↦
        mul_le_mul_of_nonneg_right hst (hw ψ hψ).le
      exact Real.log_le_log hspos (by exact_mod_cast Finset.card_le_card hsub)
    have hg_total : g 1 - g (1 / 2) ≤ 4 * D := by
      have hdoub := card_bohrVecFinset_le_thirtySix_pow_mul_half Γ fun ψ hψ ↦ (hw ψ hψ).le
      have h1 : (#(bohrVecFinset Γ (fun ψ ↦ 1 * w ψ)) : ℝ) ≤
          (36 : ℝ) ^ Γ.card * #(bohrVecFinset Γ (fun ψ ↦ 1 / 2 * w ψ)) := by
        rw [show (fun ψ ↦ (1 : ℝ) * w ψ) = w by ext ψ; simp,
          show (fun ψ ↦ (1 / 2 : ℝ) * w ψ) = fun ψ ↦ w ψ / 2 by ext ψ; ring]
        exact_mod_cast hdoub
      have hhalf_pos : (0 : ℝ) < #(bohrVecFinset Γ (fun ψ ↦ 1 / 2 * w ψ)) := by
        linarith [hg_card_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1_pos : (0 : ℝ) < #(bohrVecFinset Γ (fun ψ ↦ 1 * w ψ)) := by
        linarith [hg_card_pos (by norm_num : (0 : ℝ) ≤ 1)]
      have hlog := Real.log_le_log h1_pos h1
      rw [Real.log_mul (by positivity) hhalf_pos.ne', Real.log_pow] at hlog
      have h36 : (Γ.card : ℝ) * Real.log 36 ≤ 4 * D := by
        rw [← hD_eq]; linarith [mul_le_mul_of_nonneg_left log_thirtySix_lt_four.le hD_pos.le]
      dsimp [g]; linarith
    let J₀ : Finset ℝ := (Γ ×ˢ Finset.univ).image fun p ↦ ‖p.1 p.2 - 1‖ / w p.1
    let P : Finset ℝ := J₀.filter fun p ↦ 1 / 2 < p ∧ p ≤ 1
    have hP_bounds : ∀ p ∈ P, 1 / 2 < p ∧ p ≤ 1 := fun p hp ↦ (mem_filter.mp hp).2
    have hg_const : ∀ ⦃s t : ℝ⦄, 1 / 2 ≤ s → s ≤ t → t ≤ 1 →
        (∀ p ∈ P, ¬(s < p ∧ p ≤ t)) → g s = g t := by
      intro s t hs hst ht hno
      have heq : bohrVecFinset Γ (fun ψ ↦ s * w ψ) = bohrVecFinset Γ (fun ψ ↦ t * w ψ) := by
        refine Subset.antisymm
          (bohrVecFinset_mono Subset.rfl fun ψ hψ ↦ mul_le_mul_of_nonneg_right hst (hw ψ hψ).le) ?_
        intro x hx; rw [mem_bohrVecFinset_iff] at hx ⊢
        intro ψ hψ
        have hwψ : 0 < w ψ := hw ψ hψ
        have hψr : ‖ψ x - 1‖ / w ψ ≤ t := (div_le_iff₀ hwψ).mpr (hx ψ hψ)
        have hle_s : ‖ψ x - 1‖ / w ψ ≤ s := by
          by_contra hgt; push Not at hgt
          exact hno _ (mem_filter.mpr ⟨mem_image.mpr
            ⟨(ψ, x), mem_product.mpr ⟨hψ, mem_univ x⟩, rfl⟩, hs.trans_lt hgt, hψr.trans ht⟩)
            ⟨hgt, hψr⟩
        exact (div_le_iff₀ hwψ).mp hle_s
      dsimp [g]; rw [heq]
    obtain ⟨t₀, ht₀, ht₀_right, ht₀_left⟩ :=
      exists_good_scale_of_jump_set g P hD_pos hg_mono hg_total hP_bounds hg_const
    refine ⟨t₀, ht₀, fun ψ hψ ↦ mul_pos (by linarith [ht₀.1]) (hw ψ hψ), fun κ hκ ↦ ?_⟩
    have hrank_eq : (max (MultiBohr.mk Γ (fun ψ ↦ t₀ * w ψ)).rank 1 : ℝ) = D := rfl
    rw [hrank_eq]
    have hκ_le : |κ| ≤ 1 / (100 * D) := by rwa [← hrank_eq]
    have h1D : (1 : ℝ) ≤ D := le_max_right _ _
    have hκ_eighth : |κ| ≤ 1 / 8 := by
      have h100 : 1 / (100 * D) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hD_pos) (by norm_num)]; linarith
      linarith
    have hκ_bounds := abs_le.mp hκ_eighth
    have hs_mem : (1 + κ) * t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by nlinarith [ht₀.1, hκ_bounds.1], by nlinarith [ht₀.2.le, hκ_bounds.2]⟩
    have hmul_eq : (fun ψ ↦ (1 + κ) * (t₀ * w ψ)) = fun ψ ↦ ((1 + κ) * t₀) * w ψ := by
      ext ψ; ring
    have hcard_base_pos : (0 : ℝ) < #((MultiBohr.mk Γ (fun ψ ↦ t₀ * w ψ)).toFinset) := by
      simpa [MultiBohr.toFinset] using hg_card_pos (by linarith [ht₀.1] : 0 ≤ t₀)
    have hcard_dil_pos :
        (0 : ℝ) < #(((MultiBohr.mk Γ (fun ψ ↦ t₀ * w ψ)).dilate (1 + κ)).toFinset) := by
      simpa [MultiBohr.toFinset, MultiBohr.dilate, hmul_eq] using
        hg_card_pos (by linarith [hs_mem.1] : 0 ≤ (1 + κ) * t₀)
    have hexp_ratio :
        (#(((MultiBohr.mk Γ (fun ψ ↦ t₀ * w ψ)).dilate (1 + κ)).toFinset) : ℝ) =
          Real.exp (g ((1 + κ) * t₀) - g t₀) *
            #((MultiBohr.mk Γ (fun ψ ↦ t₀ * w ψ)).toFinset) := by
      dsimp [g]
      have hdil_eq : ((MultiBohr.mk Γ (fun ψ ↦ t₀ * w ψ)).dilate (1 + κ)).toFinset =
          bohrVecFinset Γ (fun ψ ↦ (1 + κ) * t₀ * w ψ) := by
        simp [MultiBohr.toFinset, MultiBohr.dilate, hmul_eq]
      have hbase_eq :
          (MultiBohr.mk Γ (fun ψ ↦ t₀ * w ψ)).toFinset = bohrVecFinset Γ (fun ψ ↦ t₀ * w ψ) := rfl
      rw [hdil_eq, hbase_eq, Real.exp_sub, Real.exp_log (by simpa [hdil_eq] using hcard_dil_pos),
        Real.exp_log (by simpa [hbase_eq] using hcard_base_pos)]
      exact (div_mul_cancel₀ _ hcard_base_pos.ne').symm
    have hD_nn : 0 ≤ 100 * D * |κ| := by positivity
    rcases lt_trichotomy κ 0 with hκ_neg | rfl | hκ_pos
    · have hs_lt : (1 + κ) * t₀ < t₀ := by nlinarith [ht₀.1]
      have hbound : g t₀ - g ((1 + κ) * t₀) ≤ (50 * D) * (t₀ - (1 + κ) * t₀) := by
        by_contra hgt; push Not at hgt; exact ht₀_left ⟨(1 + κ) * t₀, ⟨hs_mem.1, hs_lt⟩, hgt⟩
      have hu_nn : 0 ≤ g t₀ - g ((1 + κ) * t₀) := by
        linarith [hg_mono hs_mem.1 hs_lt.le (ht₀.2.le.trans (by norm_num))]
      have hu_le : g t₀ - g ((1 + κ) * t₀) ≤ 50 * D * |κ| := by
        rw [show (50 * D) * (t₀ - (1 + κ) * t₀) = 50 * D * |κ| * t₀ by
          rw [abs_of_neg hκ_neg]; ring] at hbound
        nlinarith [ht₀.2, show 0 ≤ 50 * D * |κ| by positivity]
      set u : ℝ := g t₀ - g ((1 + κ) * t₀)
      have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_ge : 1 - 100 * D * |κ| ≤ Real.exp (-u) := by
        linarith [Real.add_one_le_exp (-u), show 0 ≤ D * |κ| by positivity]
      rw [hexp_ratio, show g ((1 + κ) * t₀) - g t₀ = -u by dsimp [u]; ring]
      constructor <;> nlinarith
    · simp [MultiBohr.dilate_one]
    · have hs_gt : t₀ < (1 + κ) * t₀ := by nlinarith [ht₀.1]
      have hbound : g ((1 + κ) * t₀) - g t₀ ≤ (50 * D) * ((1 + κ) * t₀ - t₀) := by
        by_contra hgt; push Not at hgt; exact ht₀_right ⟨(1 + κ) * t₀, ⟨hs_gt, hs_mem.2⟩, hgt⟩
      have hu_nn : 0 ≤ g ((1 + κ) * t₀) - g t₀ := by
        linarith [hg_mono (by linarith [ht₀.1]) hs_gt.le hs_mem.2]
      have hu_le : g ((1 + κ) * t₀) - g t₀ ≤ 50 * D * |κ| := by
        rw [show (50 * D) * ((1 + κ) * t₀ - t₀) = 50 * D * |κ| * t₀ by
          rw [abs_of_pos hκ_pos]; ring] at hbound
        nlinarith [ht₀.2, show 0 ≤ 50 * D * |κ| by positivity]
      have hu_half : g ((1 + κ) * t₀) - g t₀ ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hκ_le (by positivity : (0 : ℝ) ≤ 50 * D)
        have h2 : 50 * D * (1 / (100 * D)) = 1 / 2 := by field_simp [hD_pos.ne']; norm_num
        linarith
      set u : ℝ := g ((1 + κ) * t₀) - g t₀
      have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu_nn
      have hexp_le : Real.exp u ≤ 1 + 100 * D * |κ| := by
        linarith [exp_le_one_add_two_mul hu_nn hu_half]
      rw [hexp_ratio]
      constructor <;> nlinarith

/-- **Bourgain's regularity existence theorem for multi-width Bohr sets**: for every finite
frequency set `Γ` on a finite abelian group `G` and every `w` with `∀ ψ ∈ Γ, 0 < w ψ`, there
exists `t ∈ Set.Icc (1 / 2 : ℝ) 1` such that `(MultiBohr.mk Γ (fun ψ ↦ t * w ψ)).IsRegular`. -/
theorem exists_regular_multiBohr_between (Γ : Finset (AddChar G ℂ)) {w : AddChar G ℂ → ℝ}
    (hw : ∀ ψ ∈ Γ, 0 < w ψ) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 1, (MultiBohr.mk Γ (fun ψ ↦ t * w ψ)).IsRegular := by
  obtain ⟨t, ht, hreg⟩ := exists_regular_multiBohr_between_Ico Γ hw
  exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hreg⟩

/-- Every positive-width `MultiBohr` admits a regular dilation `B.dilate t` with
`t ∈ Set.Icc (1 / 2 : ℝ) 1`. -/
theorem MultiBohr.exists_regular_dilate_between {B : MultiBohr G} (hB : B.PosWidth) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 1, (B.dilate t).IsRegular :=
  exists_regular_multiBohr_between B.freq hB

end DoublingAndBourgain

/-! ### Scale-Invariant Relative Covering for Nested Multi-Width Bohr Sets -/

section RelativeCovering

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Scale-invariant relative covering bound**: for `Γ₁ ⊆ Γ₂` and strictly positive width
functions `w₁` on `Γ₁` and `w₂` on `Γ₂`,
`#(bohrVecFinset Γ₁ w₁) ≤ (∏ ψ ∈ Γ₁, (max 1 ⌈2 * √2 * w₁ ψ / w₂ ψ⌉₊) ^ 2) *
(∏ ψ ∈ Γ₂ \ Γ₁, (max 1 ⌈4 * √2 / w₂ ψ⌉₊) ^ 2) * #(bohrVecFinset Γ₂ w₂)`. -/
theorem card_bohrVecFinset_le_prod_mul_card_bohrVecFinset
    {Γ₁ Γ₂ : Finset (AddChar G ℂ)} (hΓ : Γ₁ ⊆ Γ₂) {w₁ w₂ : AddChar G ℂ → ℝ}
    (hw₁ : ∀ ψ ∈ Γ₁, 0 < w₁ ψ) (hw₂ : ∀ ψ ∈ Γ₂, 0 < w₂ ψ) :
    #(bohrVecFinset Γ₁ w₁) ≤
      (∏ ψ ∈ Γ₁, (max 1 ⌈2 * Real.sqrt 2 * w₁ ψ / w₂ ψ⌉₊) ^ 2) *
        (∏ ψ ∈ Γ₂ \ Γ₁, (max 1 ⌈4 * Real.sqrt 2 / w₂ ψ⌉₊) ^ 2) *
        #(bohrVecFinset Γ₂ w₂) := by
  classical
  let K : AddChar G ℂ → ℕ := fun ψ ↦
    if ψ ∈ Γ₁ then max 1 ⌈2 * Real.sqrt 2 * w₁ ψ / w₂ ψ⌉₊
    else max 1 ⌈4 * Real.sqrt 2 / w₂ ψ⌉₊
  have hK : ∀ ψ, 0 < K ψ := fun ψ ↦ by
    dsimp [K]; split_ifs <;> exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let coord : (ψ : AddChar G ℂ) → G → Fin (K ψ) × Fin (K ψ) := fun ψ x ↦
    if ψ ∈ Γ₁ then
      (gridBin (K ψ) (hK ψ) ((ψ x - 1).re / w₁ ψ),
        gridBin (K ψ) (hK ψ) ((ψ x - 1).im / w₁ ψ))
    else
      (gridBin (K ψ) (hK ψ) (ψ x).re, gridBin (K ψ) (hK ψ) (ψ x).im)
  let C : G → (∀ ψ : Γ₂, Fin (K ψ.1) × Fin (K ψ.1)) := fun x ψ ↦ coord ψ.1 x
  have hcard : Fintype.card (∀ ψ : Γ₂, Fin (K ψ.1) × Fin (K ψ.1)) =
      (∏ ψ ∈ Γ₁, (max 1 ⌈2 * Real.sqrt 2 * w₁ ψ / w₂ ψ⌉₊) ^ 2) *
        (∏ ψ ∈ Γ₂ \ Γ₁, (max 1 ⌈4 * Real.sqrt 2 / w₂ ψ⌉₊) ^ 2) := by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_prod, Fintype.card_fin, ← sq]
    rw [Finset.prod_coe_sort Γ₂ (fun ψ ↦ (K ψ) ^ 2), ← Finset.prod_sdiff hΓ, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun ψ hψ ↦ ?_; simp [K, hψ]
    · refine Finset.prod_congr rfl fun ψ hψ ↦ ?_; simp [K, (Finset.mem_sdiff.mp hψ).2]
  rw [← hcard]
  refine card_le_card_mul_of_sig (bohrVecFinset Γ₁ w₁) (bohrVecFinset Γ₂ w₂) C ?_
  intro x hx y hy hxy
  rw [mem_bohrVecFinset_iff]
  intro ψ hψ
  have hw₂ψ : 0 < w₂ ψ := hw₂ ψ hψ
  have hKpos : (0 : ℝ) < K ψ := Nat.cast_pos.mpr (hK ψ)
  have hc : coord ψ x = coord ψ y := congr_fun hxy ⟨ψ, hψ⟩
  rw [norm_sub_one_eq_norm_sub]
  by_cases hψ₁ : ψ ∈ Γ₁
  · have hw₁ψ : 0 < w₁ ψ := hw₁ ψ hψ₁
    have hK_ge : 2 * Real.sqrt 2 * w₁ ψ / w₂ ψ ≤ K ψ := by
      dsimp [K]; split_ifs; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    dsimp only [coord] at hc; split_ifs at hc
    have hnorm := norm_sub_le_of_bin_sub_one_eq (hK ψ) hw₁ψ
      ((mem_bohrVecFinset_iff.mp hx) ψ hψ₁) ((mem_bohrVecFinset_iff.mp hy) ψ hψ₁)
      (Prod.ext_iff.mp hc).1 (Prod.ext_iff.mp hc).2
    have hrad : Real.sqrt 2 * (2 * w₁ ψ / K ψ) ≤ w₂ ψ := by
      rw [show Real.sqrt 2 * (2 * w₁ ψ / K ψ) = 2 * Real.sqrt 2 * w₁ ψ / K ψ by ring,
        div_le_iff₀ hKpos]
      linarith [(div_le_iff₀ hw₂ψ).mp hK_ge]
    exact hnorm.trans hrad
  · have hK_ge : 4 * Real.sqrt 2 / w₂ ψ ≤ K ψ := by
      dsimp [K]; split_ifs; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    dsimp only [coord] at hc; split_ifs at hc
    have hre_mem : ∀ g : G, (ψ g).re ∈ Set.Icc (-1 : ℝ) 1 := fun g ↦
      abs_le.mp (ψ.norm_apply g ▸ Complex.abs_re_le_norm (ψ g))
    have him_mem : ∀ g : G, (ψ g).im ∈ Set.Icc (-1 : ℝ) 1 := fun g ↦
      abs_le.mp (ψ.norm_apply g ▸ Complex.abs_im_le_norm (ψ g))
    have hnorm := norm_sub_le_sqrt_two_mul_of_coord_le (by positivity)
      (abs_sub_le_of_gridBin_eq (hK ψ) (hre_mem x) (hre_mem y) (Prod.ext_iff.mp hc).1)
      (abs_sub_le_of_gridBin_eq (hK ψ) (him_mem x) (him_mem y) (Prod.ext_iff.mp hc).2)
    have hrad : Real.sqrt 2 * (2 / (K ψ : ℝ)) ≤ w₂ ψ := by
      have hle4 : Real.sqrt 2 * (2 / (K ψ : ℝ)) ≤ 4 * Real.sqrt 2 / K ψ := by
        have hpos : 0 ≤ Real.sqrt 2 / (K ψ : ℝ) := by positivity
        linarith [show Real.sqrt 2 * (2 / (K ψ : ℝ)) = 2 * (Real.sqrt 2 / K ψ) by ring,
          show 4 * Real.sqrt 2 / (K ψ : ℝ) = 4 * (Real.sqrt 2 / K ψ) by ring]
      refine hle4.trans ?_
      rw [div_le_iff₀ hKpos]
      linarith [(div_le_iff₀ hw₂ψ).mp hK_ge]
    exact hnorm.trans hrad

/-- Uniform scale-invariant relative covering bound when `w₁ ψ / w₂ ψ ≤ M` on `Γ₁` and
`1 / w₂ ψ ≤ M'` on `Γ₂ \ Γ₁`. -/
theorem card_bohrVecFinset_le_pow_mul_card_bohrVecFinset
    {Γ₁ Γ₂ : Finset (AddChar G ℂ)} (hΓ : Γ₁ ⊆ Γ₂) {w₁ w₂ : AddChar G ℂ → ℝ}
    (hw₁ : ∀ ψ ∈ Γ₁, 0 < w₁ ψ) (hw₂ : ∀ ψ ∈ Γ₂, 0 < w₂ ψ)
    {M M' : ℝ} (hM : ∀ ψ ∈ Γ₁, w₁ ψ / w₂ ψ ≤ M) (hM' : ∀ ψ ∈ Γ₂ \ Γ₁, 1 / w₂ ψ ≤ M') :
    #(bohrVecFinset Γ₁ w₁) ≤
      (max 1 ⌈2 * Real.sqrt 2 * M⌉₊) ^ (2 * #Γ₁) *
        (max 1 ⌈4 * Real.sqrt 2 * M'⌉₊) ^ (2 * #(Γ₂ \ Γ₁)) *
        #(bohrVecFinset Γ₂ w₂) := by
  have h1 : ∏ ψ ∈ Γ₁, (max 1 ⌈2 * Real.sqrt 2 * w₁ ψ / w₂ ψ⌉₊) ^ 2 ≤
      (max 1 ⌈2 * Real.sqrt 2 * M⌉₊) ^ (2 * #Γ₁) := by
    refine le_trans (b := ∏ _ψ ∈ Γ₁, (max 1 ⌈2 * Real.sqrt 2 * M⌉₊) ^ 2)
      (Finset.prod_le_prod fun ψ hψ ↦ Nat.pow_le_pow_left (max_le_max_left 1
        (Nat.ceil_mono ?_)) 2) (by rw [Finset.prod_const, ← pow_mul])
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hM ψ hψ) (by positivity)
  have h2 : ∏ ψ ∈ Γ₂ \ Γ₁, (max 1 ⌈4 * Real.sqrt 2 / w₂ ψ⌉₊) ^ 2 ≤
      (max 1 ⌈4 * Real.sqrt 2 * M'⌉₊) ^ (2 * #(Γ₂ \ Γ₁)) := by
    refine le_trans (b := ∏ _ψ ∈ Γ₂ \ Γ₁, (max 1 ⌈4 * Real.sqrt 2 * M'⌉₊) ^ 2)
      (Finset.prod_le_prod fun ψ hψ ↦ Nat.pow_le_pow_left (max_le_max_left 1
        (Nat.ceil_mono ?_)) 2) (by rw [Finset.prod_const, ← pow_mul])
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hM' ψ hψ) (by positivity)
  exact (card_bohrVecFinset_le_prod_mul_card_bohrVecFinset hΓ hw₁ hw₂).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2))

/-- Relative covering bound for bundled `MultiBohr` sets with `B₁.freq ⊆ B₂.freq`. -/
theorem MultiBohr.card_toFinset_le_prod_mul_card_toFinset {B₁ B₂ : MultiBohr G}
    (hΓ : B₁.freq ⊆ B₂.freq) (hB₁ : B₁.PosWidth) (hB₂ : B₂.PosWidth) :
    #B₁.toFinset ≤
      (∏ ψ ∈ B₁.freq, (max 1 ⌈2 * Real.sqrt 2 * B₁.width ψ / B₂.width ψ⌉₊) ^ 2) *
        (∏ ψ ∈ B₂.freq \ B₁.freq, (max 1 ⌈4 * Real.sqrt 2 / B₂.width ψ⌉₊) ^ 2) *
        #B₂.toFinset :=
  card_bohrVecFinset_le_prod_mul_card_bohrVecFinset hΓ hB₁ hB₂

end RelativeCovering

/-! ### Non-Vacuity Witness on `ZMod 4 × ZMod 4` -/

section ZModFourSqWitness

private def zmod4BaseChar : AddChar (ZMod 4) ℂ where
  toFun x := Complex.I ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [ZMod.val_add]
    have hdiv : (a.val + b.val) % 4 + 4 * ((a.val + b.val) / 4) = a.val + b.val := by omega
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by simp [Complex.I_sq]
    calc (Complex.I : ℂ) ^ ((a.val + b.val) % 4)
        = Complex.I ^ ((a.val + b.val) % 4) * ((Complex.I ^ 4) ^ ((a.val + b.val) / 4)) := by
            rw [hI4, one_pow, mul_one]
      _ = Complex.I ^ ((a.val + b.val) % 4 + 4 * ((a.val + b.val) / 4)) := by
            rw [← pow_mul, ← pow_add]
      _ = Complex.I ^ (a.val + b.val) := by rw [hdiv]
      _ = Complex.I ^ a.val * Complex.I ^ b.val := pow_add _ _ _

private def zmod4FstChar : AddChar (ZMod 4 × ZMod 4) ℂ :=
  zmod4BaseChar.compAddMonoidHom (AddMonoidHom.fst (ZMod 4) (ZMod 4))

private def zmod4SndChar : AddChar (ZMod 4 × ZMod 4) ℂ :=
  zmod4BaseChar.compAddMonoidHom (AddMonoidHom.snd (ZMod 4) (ZMod 4))

private lemma zmod4FstChar_ne_sndChar : zmod4FstChar ≠ zmod4SndChar := by
  intro h
  have h1 : zmod4FstChar (1, 0) = zmod4SndChar (1, 0) := congrArg (fun f ↦ f (1, 0)) h
  change Complex.I ^ (1 : ZMod 4).val = Complex.I ^ (0 : ZMod 4).val at h1
  rw [show (1 : ZMod 4).val = 1 by decide, show (0 : ZMod 4).val = 0 by decide, pow_one,
    pow_zero] at h1
  have hre := congrArg Complex.re h1
  norm_num at hre

private lemma norm_zmod4BaseChar_sub_one (x : ZMod 4) :
    (x = 0 → ‖zmod4BaseChar x - 1‖ = 0) ∧
    (x = 1 → ‖zmod4BaseChar x - 1‖ = Real.sqrt 2) ∧
    (x = 2 → ‖zmod4BaseChar x - 1‖ = 2) ∧
    (x = 3 → ‖zmod4BaseChar x - 1‖ = Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [zmod4BaseChar]
  · rintro rfl
    change ‖Complex.I ^ (1 : ZMod 4).val - 1‖ = Real.sqrt 2
    rw [show (1 : ZMod 4).val = 1 by decide, pow_one, Complex.norm_def, Complex.normSq_apply]
    norm_num
  · rintro rfl
    change ‖Complex.I ^ (2 : ZMod 4).val - 1‖ = 2
    rw [show (2 : ZMod 4).val = 2 by decide, Complex.I_sq]; norm_num
  · rintro rfl
    change ‖Complex.I ^ (3 : ZMod 4).val - 1‖ = Real.sqrt 2
    rw [show (3 : ZMod 4).val = 3 by decide, show (3 : ℕ) = 2 + 1 by rfl, pow_add,
      Complex.I_sq, Complex.norm_def, Complex.normSq_apply]
    norm_num

/-- Non-vacuity witness on `ZMod 4 × ZMod 4`: there exists an explicit rank-two regular
multi-width Bohr set with distinct widths on its two frequencies whose finite realization has
cardinality `3`. -/
theorem exists_regular_multiBohr_rank_two_zmod_four_prod :
    ∃ B : MultiBohr (ZMod 4 × ZMod 4),
      B.rank = 2 ∧
      (∃ ψ₁ ∈ B.freq, ∃ ψ₂ ∈ B.freq, B.width ψ₁ ≠ B.width ψ₂) ∧
      B.IsRegular ∧ #B.toFinset = 3 := by
  classical
  let w : AddChar (ZMod 4 × ZMod 4) ℂ → ℝ := fun ψ ↦
    if ψ = zmod4FstChar then 3 / 2 else 1 / 2
  let B : MultiBohr (ZMod 4 × ZMod 4) := ⟨{zmod4FstChar, zmod4SndChar}, w⟩
  have hsqrt2_le : Real.sqrt 2 ≤ 297 / 200 := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hzmod4 : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  have hset_eq : ∀ {r₁ r₂ : ℝ}, Real.sqrt 2 ≤ r₁ → r₁ < 2 → 0 ≤ r₂ → r₂ < Real.sqrt 2 →
      bohrVecFinset ({zmod4FstChar, zmod4SndChar} : Finset (AddChar (ZMod 4 × ZMod 4) ℂ))
        (fun ψ ↦ if ψ = zmod4FstChar then r₁ else r₂) = {(0, 0), (1, 0), (3, 0)} := by
    intro r₁ r₂ hr₁_lo hr₁_hi hr₂_lo hr₂_hi
    ext ⟨a, b⟩
    have hlhs : (∀ ψ ∈ ({zmod4FstChar, zmod4SndChar} : Finset _),
        ‖ψ (a, b) - 1‖ ≤ if ψ = zmod4FstChar then r₁ else r₂) ↔
        ‖zmod4BaseChar a - 1‖ ≤ r₁ ∧ ‖zmod4BaseChar b - 1‖ ≤ r₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, ite_true,
        ite_eq_right_iff.mpr fun h ↦ False.elim (zmod4FstChar_ne_sndChar.symm h)]
      rfl
    rw [mem_bohrVecFinset_iff, hlhs]
    have hna := norm_zmod4BaseChar_sub_one a
    have hnb := norm_zmod4BaseChar_sub_one b
    by_cases hb0 : b = 0
    · subst hb0
      rw [hnb.1 rfl]
      rcases hzmod4 a with rfl | rfl | rfl | rfl
      · rw [hna.1 rfl]
        simp only [show ((0, 0) : ZMod 4 × ZMod 4) ∈ ({(0, 0), (1, 0), (3, 0)} : Finset _) by
          decide, iff_true]
        exact ⟨by linarith [Real.sqrt_nonneg 2], hr₂_lo⟩
      · rw [hna.2.1 rfl]
        simp only [show ((1, 0) : ZMod 4 × ZMod 4) ∈ ({(0, 0), (1, 0), (3, 0)} : Finset _) by
          decide, iff_true]
        exact ⟨hr₁_lo, hr₂_lo⟩
      · rw [hna.2.2.1 rfl]
        simp only [show ((2, 0) : ZMod 4 × ZMod 4) ∉ ({(0, 0), (1, 0), (3, 0)} : Finset _) by
          decide, iff_false]
        exact fun h ↦ hr₁_hi.not_ge h.1
      · rw [hna.2.2.2 rfl]
        simp only [show ((3, 0) : ZMod 4 × ZMod 4) ∈ ({(0, 0), (1, 0), (3, 0)} : Finset _) by
          decide, iff_true]
        exact ⟨hr₁_lo, hr₂_lo⟩
    · have hb_ge : Real.sqrt 2 ≤ ‖zmod4BaseChar b - 1‖ := by
        rcases hzmod4 b with rfl | rfl | rfl | rfl
        · exact False.elim (hb0 rfl)
        · rw [hnb.2.1 rfl]
        · rw [hnb.2.2.1 rfl]; linarith [hsqrt2_le]
        · rw [hnb.2.2.2 rfl]
      have hnot : (a, b) ∉ ({(0, 0), (1, 0), (3, 0)} : Finset (ZMod 4 × ZMod 4)) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hb0 rfl
      simp only [hnot, iff_false]
      exact fun h ↦ hr₂_hi.not_ge (hb_ge.trans h.2)
  have hB_set : B.toFinset = {(0, 0), (1, 0), (3, 0)} :=
    hset_eq (hsqrt2_le.trans (by norm_num)) (by norm_num) (by norm_num)
      (hsqrt2_gt.trans' (by norm_num))
  have hrank : B.rank = 2 := Finset.card_pair zmod4FstChar_ne_sndChar
  refine ⟨B, hrank, ⟨zmod4FstChar, by simp [B], zmod4SndChar, by simp [B], ?_⟩, ?_, ?_⟩
  · simp [B, w, zmod4FstChar_ne_sndChar.symm]; norm_num
  · refine ⟨fun ψ _ ↦ by dsimp [B, w]; split_ifs <;> norm_num, fun κ hκ ↦ ?_⟩
    have hmax : (max B.rank 1 : ℝ) = 2 := by rw [hrank]; norm_num
    rw [hmax] at hκ ⊢
    have hκ_bounds : -(1 / 200 : ℝ) ≤ κ ∧ κ ≤ 1 / 200 := by
      have := abs_le.mp hκ; norm_num at this; exact this
    have hdil_set : (B.dilate (1 + κ)).toFinset = {(0, 0), (1, 0), (3, 0)} := by
      dsimp [MultiBohr.toFinset, MultiBohr.dilate, B, w]
      have hfun : (fun ψ ↦ (1 + κ) * if ψ = zmod4FstChar then (3 / 2 : ℝ) else 1 / 2) =
          fun ψ ↦ if ψ = zmod4FstChar then (1 + κ) * (3 / 2) else (1 + κ) * (1 / 2) := by
        ext ψ; split_ifs <;> rfl
      rw [hfun]
      exact hset_eq (hsqrt2_le.trans (by linarith [hκ_bounds.1])) (by linarith [hκ_bounds.2])
        (by linarith [hκ_bounds.1]) (hsqrt2_gt.trans' (by linarith [hκ_bounds.2]))
    rw [hB_set, hdil_set]
    have hcard_nn : (0 : ℝ) ≤ #({(0, 0), (1, 0), (3, 0)} : Finset (ZMod 4 × ZMod 4)) :=
      Nat.cast_nonneg _
    have habs_nn : 0 ≤ |κ| := abs_nonneg κ
    constructor <;> nlinarith
  · rw [hB_set]; decide

end ZModFourSqWitness

end AddChar
