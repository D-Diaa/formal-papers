module

public import PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cap-Set Maxima, Affine Invariance, Hyperplane Slices, and Double Counting

This module builds the foundational infrastructure for exact cap-set computations in
`Fin r → ZMod 3`:

1. **Extremal cap-set sizes**: `Finset.capSetMaxCard r` (`a_3(r)`), with membership, upper-bound,
   monotonicity, positivity, and `3^r` bound lemmas.
2. **Affine invariance**: `Finset.isCapSet_image_addHom_add_iff`,
   `Finset.isCapSet_image_affine_iff`, and `Finset.card_image_affine` for
   `Matrix.GeneralLinearGroup` maps and injective additive homomorphisms.
3. **Hyperplane slices & double counting**: `Finset.capSlice`, `Finset.sum_card_capSlice`,
   `Finset.hyperplaneEmbed`, `Finset.exists_capSlice_pullback`, `Finset.IsCapSet.card_capSlice_le`,
   and the exact second-moment identity `Finset.sum_sq_card_capSlice`.

## Main declarations

* `Finset.capSetMaxCard`, `Finset.capSetMaxCard_def`, `Finset.IsCapSet.card_le_capSetMaxCard`,
  `Finset.exists_isCapSet_card_eq_capSetMaxCard`, `Finset.capSetMaxCard_le_iff`,
  `Finset.capSetMaxCard_eq_iff`, `Finset.one_le_capSetMaxCard`, `Finset.capSetMaxCard_pos`,
  `Finset.capSetMaxCard_le_three_pow`.
* `Finset.isCapSet_image_addHom_add_iff`, `Finset.isCapSet_image_affine_iff`,
  `Finset.card_image_affine`.
* `Finset.capSlice`, `Finset.capSlice_def`, `Finset.mem_capSlice`, `Finset.sum_card_capSlice`,
  `Finset.hyperplaneEmbed`, `Finset.hyperplaneEmbed_def`,
  `Finset.hyperplaneEmbed_apply_succAbove`, `Finset.hyperplaneEmbed_injective`,
  `Finset.exists_capSlice_pullback`, `Finset.IsCapSet.card_capSlice_le`,
  `Finset.sum_sq_card_capSlice`.
-/

@[expose] public section

open scoped BigOperators

namespace Finset

private lemma three_smul_zmod3_aux {G : Type*} [AddCommGroup G] [Module (ZMod 3) G] (x : G) :
    x + x + x = 0 := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  calc x + x + x = (1 + 1 + 1 : ZMod 3) • x := by simp [add_smul]
    _ = (3 : ZMod 3) • x := by norm_num
    _ = 0 := by rw [h3, zero_smul]

section CapSetMaxCard

/-- The maximum cardinality `a_3(r)` of a cap set in `Fin r → ZMod 3`. -/
noncomputable def capSetMaxCard (r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (Fin r → ZMod 3), A.IsCapSet ∧ A.card = k}

theorem capSetMaxCard_def (r : ℕ) :
    capSetMaxCard r =
      sSup {k : ℕ | ∃ A : Finset (Fin r → ZMod 3), A.IsCapSet ∧ A.card = k} :=
  rfl

private lemma capSetMaxCard_set_nonempty (r : ℕ) :
    {k : ℕ | ∃ A : Finset (Fin r → ZMod 3), A.IsCapSet ∧ A.card = k}.Nonempty :=
  ⟨1, {(0 : Fin r → ZMod 3)}, isCapSet_singleton 0, card_singleton 0⟩

private lemma capSetMaxCard_set_bddAbove (r : ℕ) :
    BddAbove {k : ℕ | ∃ A : Finset (Fin r → ZMod 3), A.IsCapSet ∧ A.card = k} := by
  refine ⟨3 ^ r, ?_⟩
  rintro k ⟨A, _, rfl⟩
  exact (card_le_univ A).trans_eq (by simp [Fintype.card_pi, ZMod.card])

/-- Every cap set `A ⊆ Fin r → ZMod 3` satisfies `A.card ≤ Finset.capSetMaxCard r`. -/
theorem IsCapSet.card_le_capSetMaxCard {r : ℕ} {A : Finset (Fin r → ZMod 3)} (hA : A.IsCapSet) :
    A.card ≤ capSetMaxCard r :=
  le_csSup (capSetMaxCard_set_bddAbove r) ⟨A, hA, rfl⟩

/-- There exists a cap set in `Fin r → ZMod 3` achieving `Finset.capSetMaxCard r`. -/
theorem exists_isCapSet_card_eq_capSetMaxCard (r : ℕ) :
    ∃ A : Finset (Fin r → ZMod 3), A.IsCapSet ∧ A.card = capSetMaxCard r :=
  Nat.sSup_mem (capSetMaxCard_set_nonempty r) (capSetMaxCard_set_bddAbove r)

/-- `Finset.capSetMaxCard r ≤ m` if and only if every cap set in `Fin r → ZMod 3` has
cardinality at most `m`. -/
theorem capSetMaxCard_le_iff {r m : ℕ} :
    capSetMaxCard r ≤ m ↔ ∀ A : Finset (Fin r → ZMod 3), A.IsCapSet → A.card ≤ m := by
  constructor
  · intro hm A hA
    exact hA.card_le_capSetMaxCard.trans hm
  · intro hall
    obtain ⟨A, hA, hcard⟩ := exists_isCapSet_card_eq_capSetMaxCard r
    exact hcard ▸ hall A hA

/-- `Finset.capSetMaxCard r = m` if and only if there is a cap set of size `m` and every cap set
has size at most `m`. -/
theorem capSetMaxCard_eq_iff {r m : ℕ} :
    capSetMaxCard r = m ↔
      (∃ A : Finset (Fin r → ZMod 3), A.IsCapSet ∧ A.card = m) ∧
        (∀ A : Finset (Fin r → ZMod 3), A.IsCapSet → A.card ≤ m) := by
  constructor
  · rintro rfl
    exact ⟨exists_isCapSet_card_eq_capSetMaxCard r, fun _ hA ↦ hA.card_le_capSetMaxCard⟩
  · rintro ⟨⟨A, hA, hcard⟩, hle⟩
    exact le_antisymm (capSetMaxCard_le_iff.mpr hle) (hcard ▸ hA.card_le_capSetMaxCard)

/-- `1 ≤ Finset.capSetMaxCard r` for every `r`. -/
theorem one_le_capSetMaxCard (r : ℕ) : 1 ≤ capSetMaxCard r := by
  simpa using (isCapSet_singleton (0 : Fin r → ZMod 3)).card_le_capSetMaxCard

/-- `0 < Finset.capSetMaxCard r` for every `r`. -/
theorem capSetMaxCard_pos (r : ℕ) : 0 < capSetMaxCard r :=
  one_le_capSetMaxCard r

/-- `Finset.capSetMaxCard r ≤ 3 ^ r` for every `r`. -/
theorem capSetMaxCard_le_three_pow (r : ℕ) : capSetMaxCard r ≤ 3 ^ r :=
  capSetMaxCard_le_iff.mpr fun A _ ↦
    (card_le_univ A).trans_eq (by simp [Fintype.card_pi, ZMod.card])

end CapSetMaxCard

section AffineAndSlices

/-- Applying an injective additive map plus a translation preserves `Finset.IsCapSet`. -/
theorem isCapSet_image_addHom_add_iff {s r : ℕ}
    (f : (Fin s → ZMod 3) →+ (Fin r → ZMod 3)) (hf : Function.Injective f)
    (b : Fin r → ZMod 3) (A : Finset (Fin s → ZMod 3)) :
    (A.image fun x ↦ f x + b).IsCapSet ↔ A.IsCapSet := by
  have hinj : Function.Injective fun x ↦ f x + b := fun _ _ h ↦ hf (add_right_cancel h)
  have hsum : ∀ x y z : Fin s → ZMod 3,
      (f x + b) + (f y + b) + (f z + b) = 0 ↔ x + y + z = 0 := fun x y z ↦ by
    have h1 : (f x + b) + (f y + b) + (f z + b) = f (x + y + z) + (b + b + b) := by
      simp only [map_add]; abel
    rw [h1, three_smul_zmod3_aux b, add_zero]
    exact ⟨fun h ↦ hf (h.trans (map_zero f).symm), fun h ↦ by rw [h, map_zero]⟩
  simp only [isCapSet_iff, mem_image]
  constructor
  · intro hA x hx y hy z hz hxyz
    have h := hA (f x + b) ⟨x, hx, rfl⟩ (f y + b) ⟨y, hy, rfl⟩ (f z + b) ⟨z, hz, rfl⟩
      ((hsum x y z).mpr hxyz)
    exact ⟨hinj h.1, hinj h.2⟩
  · rintro hA _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxyz
    rcases hA x hx y hy z hz ((hsum x y z).mp hxyz) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Applying an invertible affine transformation `(M, b)` in `Fin r → ZMod 3` preserves
`Finset.IsCapSet`. -/
theorem isCapSet_image_affine_iff {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) (ZMod 3)) (b : Fin r → ZMod 3)
    (A : Finset (Fin r → ZMod 3)) :
    (A.image fun x ↦ M.1.mulVec x + b).IsCapSet ↔ A.IsCapSet := by
  let f : (Fin r → ZMod 3) →+ (Fin r → ZMod 3) :=
    AddMonoidHom.mk' M.1.mulVec M.1.mulVec_add
  have hf : Function.Injective f := fun x y h ↦ by
    have h' := congrArg (M⁻¹.1.mulVec) h
    simpa [f, Matrix.mulVec_mulVec, M.inv_mul, Matrix.one_mulVec] using h'
  exact isCapSet_image_addHom_add_iff f hf b A

/-- Applying an invertible affine transformation `(M, b)` preserves cardinality. -/
theorem card_image_affine {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) (ZMod 3)) (b : Fin r → ZMod 3)
    (A : Finset (Fin r → ZMod 3)) :
    (A.image fun x ↦ M.1.mulVec x + b).card = A.card := by
  refine card_image_of_injective A fun x y h ↦ ?_
  have h' := congrArg (M⁻¹.1.mulVec) (add_right_cancel h)
  simpa [Matrix.mulVec_mulVec, M.inv_mul, Matrix.one_mulVec] using h'

/-- The hyperplane slice `{v ∈ A | α ⬝ᵥ v = c}` of `A : Finset (Fin r → ZMod 3)`. -/
def capSlice {r : ℕ} (A : Finset (Fin r → ZMod 3)) (α : Fin r → ZMod 3) (c : ZMod 3) :
    Finset (Fin r → ZMod 3) :=
  A.filter fun v ↦ α ⬝ᵥ v = c

theorem capSlice_def {r : ℕ} (A : Finset (Fin r → ZMod 3)) (α : Fin r → ZMod 3) (c : ZMod 3) :
    A.capSlice α c = A.filter fun v ↦ α ⬝ᵥ v = c :=
  rfl

@[simp, grind =]
theorem mem_capSlice {r : ℕ} {A : Finset (Fin r → ZMod 3)} {α : Fin r → ZMod 3} {c : ZMod 3}
    {v : Fin r → ZMod 3} :
    v ∈ A.capSlice α c ↔ v ∈ A ∧ α ⬝ᵥ v = c :=
  mem_filter

/-- The cardinalities of the three parallel hyperplane slices sum to `A.card`. -/
theorem sum_card_capSlice {r : ℕ} (A : Finset (Fin r → ZMod 3)) (α : Fin r → ZMod 3) :
    ∑ c : ZMod 3, (A.capSlice α c).card = A.card := by
  classical
  simp_rw [capSlice_def]
  exact (card_eq_sum_card_fiberwise (f := fun v ↦ α ⬝ᵥ v) (t := Finset.univ)
    (fun _ _ ↦ mem_univ _)).symm

/-- Linear embedding of `Fin r → ZMod 3` onto the hyperplane `{v | α ⬝ᵥ v = 0}` obtained by
eliminating coordinate `i₀`. -/
def hyperplaneEmbed {r : ℕ} (α : Fin (r + 1) → ZMod 3) (i₀ : Fin (r + 1)) :
    (Fin r → ZMod 3) →+ (Fin (r + 1) → ZMod 3) where
  toFun w := i₀.insertNth (-(α i₀)⁻¹ * ∑ j : Fin r, α (i₀.succAbove j) * w j) w
  map_zero' := by
    ext k
    induction k using Fin.succAboveCases i₀ <;> simp
  map_add' w₁ w₂ := by
    ext k
    induction k using Fin.succAboveCases i₀ with
    | x => simp only [Fin.insertNth_apply_same, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    | p j => simp [Fin.insertNth_apply_succAbove]

theorem hyperplaneEmbed_def {r : ℕ} (α : Fin (r + 1) → ZMod 3) (i₀ : Fin (r + 1))
    (w : Fin r → ZMod 3) :
    hyperplaneEmbed α i₀ w =
      i₀.insertNth (-(α i₀)⁻¹ * ∑ j : Fin r, α (i₀.succAbove j) * w j) w :=
  rfl

@[simp]
theorem hyperplaneEmbed_apply_succAbove {r : ℕ} (α : Fin (r + 1) → ZMod 3)
    (i₀ : Fin (r + 1)) (w : Fin r → ZMod 3) (j : Fin r) :
    hyperplaneEmbed α i₀ w (i₀.succAbove j) = w j := by
  rw [hyperplaneEmbed_def]
  exact Fin.insertNth_apply_succAbove _ _ _ _

/-- `Finset.hyperplaneEmbed α i₀` is injective. -/
theorem hyperplaneEmbed_injective {r : ℕ} (α : Fin (r + 1) → ZMod 3) (i₀ : Fin (r + 1)) :
    Function.Injective (hyperplaneEmbed α i₀) := by
  intro w₁ w₂ h
  ext j
  simpa using congrFun h (i₀.succAbove j)

private lemma dotProduct_hyperplaneEmbed {r : ℕ} {α : Fin (r + 1) → ZMod 3} {i₀ : Fin (r + 1)}
    (hi₀ : α i₀ ≠ 0) (w : Fin r → ZMod 3) :
    α ⬝ᵥ hyperplaneEmbed α i₀ w = 0 := by
  simp only [dotProduct, hyperplaneEmbed_def, Fin.sum_univ_succAbove _ i₀,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have h1 : α i₀ * (-(α i₀)⁻¹ * ∑ j : Fin r, α (i₀.succAbove j) * w j) =
      -(∑ j : Fin r, α (i₀.succAbove j) * w j) := by
    calc α i₀ * (-(α i₀)⁻¹ * ∑ j : Fin r, α (i₀.succAbove j) * w j)
        = -(α i₀ * (α i₀)⁻¹) * ∑ j : Fin r, α (i₀.succAbove j) * w j := by ring
      _ = -(∑ j : Fin r, α (i₀.succAbove j) * w j) := by rw [mul_inv_cancel₀ hi₀, neg_one_mul]
  rw [h1, neg_add_cancel]

private lemma hyperplaneEmbed_surj {r : ℕ} {α : Fin (r + 1) → ZMod 3} {i₀ : Fin (r + 1)}
    (hi₀ : α i₀ ≠ 0) {v : Fin (r + 1) → ZMod 3} (hv : α ⬝ᵥ v = 0) :
    ∃ w : Fin r → ZMod 3, hyperplaneEmbed α i₀ w = v := by
  refine ⟨fun j ↦ v (i₀.succAbove j), ?_⟩
  ext k
  induction k using Fin.succAboveCases i₀ with
  | x =>
    simp only [hyperplaneEmbed_def, Fin.insertNth_apply_same]
    have hv' := hv
    rw [dotProduct, Fin.sum_univ_succAbove _ i₀] at hv'
    have hsum : ∑ j : Fin r, α (i₀.succAbove j) * v (i₀.succAbove j) = -(α i₀ * v i₀) :=
      eq_neg_of_add_eq_zero_right hv'
    rw [hsum]
    calc -(α i₀)⁻¹ * -(α i₀ * v i₀) = ((α i₀)⁻¹ * α i₀) * v i₀ := by ring
      _ = v i₀ := by rw [inv_mul_cancel₀ hi₀, one_mul]
  | p j => simp

/-- Pulling a hyperplane slice `A.capSlice α c` back along `Finset.hyperplaneEmbed α i₀`
yields a cap set in `Fin r → ZMod 3` of the same cardinality. -/
theorem exists_capSlice_pullback {r : ℕ} {A : Finset (Fin (r + 1) → ZMod 3)}
    {α : Fin (r + 1) → ZMod 3} (i₀ : Fin (r + 1)) (hi₀ : α i₀ ≠ 0) (c : ZMod 3)
    (hA : A.IsCapSet) :
    ∃ B : Finset (Fin r → ZMod 3), B.IsCapSet ∧ B.card = (A.capSlice α c).card ∧
      B.image (fun w ↦ hyperplaneEmbed α i₀ w + Pi.single i₀ (c * (α i₀)⁻¹)) =
        A.capSlice α c := by
  classical
  let p₀ : Fin (r + 1) → ZMod 3 := Pi.single i₀ (c * (α i₀)⁻¹)
  let f := hyperplaneEmbed α i₀
  have hp₀ : α ⬝ᵥ p₀ = c := by
    simp only [p₀, dotProduct]
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [hji])
      (fun h ↦ absurd (mem_univ i₀) h)]
    simp only [Pi.single_eq_same]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
  let B : Finset (Fin r → ZMod 3) := univ.filter fun w ↦ f w + p₀ ∈ A.capSlice α c
  have himg : B.image (fun w ↦ f w + p₀) = A.capSlice α c := by
    ext v
    simp only [mem_image, mem_filter, mem_univ, true_and, B]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv
      have hv' := (mem_capSlice.mp hv).2
      have h0 : α ⬝ᵥ (v - p₀) = 0 := by rw [dotProduct_sub, hv', hp₀, sub_self]
      obtain ⟨w, hw⟩ := hyperplaneEmbed_surj hi₀ h0
      have hvw : f w + p₀ = v := by rw [hw, sub_add_cancel]
      exact ⟨w, by simpa [hvw] using hv, hvw⟩
  have hBcap : B.IsCapSet := by
    rw [← isCapSet_image_addHom_add_iff f (hyperplaneEmbed_injective α i₀) p₀, himg]
    exact hA.subset (filter_subset _ _)
  have hcard : B.card = (A.capSlice α c).card := by
    rw [← himg]
    exact (card_image_of_injective B fun _ _ h ↦
      hyperplaneEmbed_injective α i₀ (add_right_cancel h)).symm
  exact ⟨B, hBcap, hcard, himg⟩

/-- Every hyperplane slice of a cap set in `Fin (r + 1) → ZMod 3` along a nonzero direction `α`
has cardinality at most `Finset.capSetMaxCard r`. -/
theorem IsCapSet.card_capSlice_le {r : ℕ} {A : Finset (Fin (r + 1) → ZMod 3)}
    (hA : A.IsCapSet) {α : Fin (r + 1) → ZMod 3} (hα : α ≠ 0) (c : ZMod 3) :
    (A.capSlice α c).card ≤ capSetMaxCard r := by
  have hex : ∃ i₀ : Fin (r + 1), α i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  obtain ⟨B, hB, hcard, _⟩ := exists_capSlice_pullback i₀ hi₀ c hA
  exact hcard ▸ hB.card_le_capSetMaxCard

private lemma card_kernel_dotProduct {r : ℕ} {d : Fin (r + 1) → ZMod 3} (hd : d ≠ 0) :
    (univ.filter fun α : Fin (r + 1) → ZMod 3 ↦ α ⬝ᵥ d = 0).card = 3 ^ r := by
  classical
  have hex : ∃ i₀ : Fin (r + 1), d i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hd (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  let f := hyperplaneEmbed d i₀
  have hbij : (univ : Finset (Fin r → ZMod 3)).card =
      (univ.filter fun α : Fin (r + 1) → ZMod 3 ↦ α ⬝ᵥ d = 0).card := by
    refine card_bij (fun w _ ↦ f w)
      (fun w _ ↦ mem_filter.mpr ⟨mem_univ _, by
        rw [dotProduct_comm]; exact dotProduct_hyperplaneEmbed hi₀ w⟩)
      (fun _ _ _ _ h ↦ hyperplaneEmbed_injective d i₀ h)
      (fun α hα ↦ ?_)
    have hα' : d ⬝ᵥ α = 0 := by rw [dotProduct_comm]; exact (mem_filter.mp hα).2
    obtain ⟨w, hw⟩ := hyperplaneEmbed_surj hi₀ hα'
    exact ⟨w, mem_univ _, hw⟩
  rw [← hbij, card_univ, Fintype.card_pi]
  simp [ZMod.card]

/-- Second-moment double-counting identity over all nonzero hyperplane directions in
`Fin (r + 1) → ZMod 3`. -/
theorem sum_sq_card_capSlice {r : ℕ} (A : Finset (Fin (r + 1) → ZMod 3)) :
    ∑ α ∈ univ.erase (0 : Fin (r + 1) → ZMod 3), ∑ c : ZMod 3, (A.capSlice α c).card ^ 2 =
      3 ^ (r + 1) * A.card + 3 ^ r * (A.card * (A.card - 1)) - A.card ^ 2 := by
  classical
  have hall : ∑ α : Fin (r + 1) → ZMod 3, ∑ c : ZMod 3, (A.capSlice α c).card ^ 2 =
      3 ^ (r + 1) * A.card + 3 ^ r * (A.card * (A.card - 1)) := by
    have hinner : ∀ α : Fin (r + 1) → ZMod 3,
        ∑ c : ZMod 3, (A.capSlice α c).card ^ 2 =
          ((A ×ˢ A).filter fun p ↦ α ⬝ᵥ (p.1 - p.2) = 0).card := fun α ↦ by
      have hfib : (((A ×ˢ A).filter fun p ↦ α ⬝ᵥ (p.1 - p.2) = 0).card) =
          ∑ c : ZMod 3,
            (((A ×ˢ A).filter fun p ↦ α ⬝ᵥ (p.1 - p.2) = 0).filter
              fun p ↦ α ⬝ᵥ p.1 = c).card :=
        card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _
      rw [hfib]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [sq, ← card_product]
      exact congrArg Finset.card (by
        ext p
        simp only [mem_product, mem_capSlice, mem_filter, dotProduct_sub, sub_eq_zero]
        exact ⟨fun ⟨⟨h1, h1'⟩, h2, h2'⟩ ↦ ⟨⟨⟨h1, h2⟩, h1'.trans h2'.symm⟩, h1'⟩,
          fun ⟨⟨⟨h1, h2⟩, heq⟩, h1'⟩ ↦ ⟨⟨h1, h1'⟩, h2, heq.symm.trans h1'⟩⟩)
    simp_rw [hinner, card_filter]
    rw [sum_comm]
    have hsplit : ∑ p ∈ A ×ˢ A, ∑ α : Fin (r + 1) → ZMod 3,
          (if α ⬝ᵥ (p.1 - p.2) = 0 then 1 else 0) =
        ∑ p ∈ (A ×ˢ A).filter (fun p ↦ p.1 = p.2), (3 ^ (r + 1) : ℕ) +
          ∑ p ∈ (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2), (3 ^ r : ℕ) := by
      rw [← sum_filter_add_sum_filter_not (A ×ˢ A) (fun p ↦ p.1 = p.2)]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine sum_congr rfl fun p hp ↦ ?_
        have heq : p.1 = p.2 := (mem_filter.mp hp).2
        simp [heq, card_univ, Fintype.card_pi, ZMod.card]
      · refine sum_congr rfl fun p hp ↦ ?_
        have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hp).2
        simpa [← card_filter] using card_kernel_dotProduct hne
    rw [hsplit, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have hdiag : ((A ×ˢ A).filter fun p ↦ p.1 = p.2).card = A.card := by
      refine card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
          ((mem_filter.mp hp₁).2.symm.trans (h.trans (mem_filter.mp hp₂).2)))
        (fun a ha ↦ ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩)
    have hoff : ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2).card = A.card * (A.card - 1) := by
      have htot := (A ×ˢ A).card_filter_add_card_filter_not (fun p ↦ p.1 = p.2)
      rw [hdiag, card_product] at htot
      have hsub : ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2).card = A.card * A.card - A.card := by
        exact Nat.eq_sub_of_add_eq' (by simpa [ne_eq] using htot)
      rw [hsub, Nat.mul_sub_one]
    rw [hdiag, hoff, mul_comm A.card (3 ^ (r + 1)), mul_comm (A.card * (A.card - 1)) (3 ^ r)]
  have hzero : ∑ c : ZMod 3, (A.capSlice 0 c).card ^ 2 = A.card ^ 2 := by
    rw [Finset.sum_eq_single 0
      (fun c _ hc ↦ by simp [capSlice_def, hc.symm]) (fun h ↦ absurd (mem_univ 0) h)]
    simp [capSlice_def]
  have hsplit0 := Finset.add_sum_erase (univ : Finset (Fin (r + 1) → ZMod 3))
    (fun α ↦ ∑ c : ZMod 3, (A.capSlice α c).card ^ 2) (mem_univ 0)
  rw [hzero, hall] at hsplit0
  symm
  exact Nat.sub_eq_of_eq_add (hsplit0.symm.trans (add_comm _ _))

end AffineAndSlices

end Finset
