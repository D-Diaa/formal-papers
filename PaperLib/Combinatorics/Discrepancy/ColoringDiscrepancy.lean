module

public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.Computability.Primrec.KalmarElementary
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Multi-Color Discrepancy, Relative Discrepancy, and Structural Bounds

This module develops multi-color coloring discrepancy and relative coloring discrepancy for finite
sets under maps $f : \alpha \to \kappa$ into a finite color type $\kappa$, bridges two-colorings
to hypercube sign vectors (`Discrepancy.IsSignVector`, `Discrepancy.signVecOfBool`), establishes
three structural invariance and perturbation properties for relative discrepancy, and states the
open low-discrepancy tower problem in Ramsey and discrepancy theory.

1. **Coloring discrepancy and relative discrepancy (`Discrepancy.colorDiscrepancy`,
   `Discrepancy.relColorDiscrepancy`)**: totalized definitions guarding empty color types and
   empty sets, nonnegativity, supremum characterizations (`Discrepancy.colorDiscrepancy_le_iff`,
   `Discrepancy.relColorDiscrepancy_le_iff`), restriction congruence, color-bijection invariance,
   and injective-image invariance.
2. **Two-colorings and sign-vector bridge (`Discrepancy.colorDiscrepancy_bool_eq_half_abs_sum`,
   `Discrepancy.relColorDiscrepancy_bool_le_iff`,
   `Discrepancy.colorDiscrepancy_eq_half_abs_sum_of_sign`)**: exact identification of Boolean
   coloring discrepancy with $\frac{1}{2}\bigl|\sum_{x \in A} \sigma(f)_x\bigr|$, together with
   the matching characterization for $\{-1, 1\}$-valued functions and `Discrepancy.IsSignVector`.
3. **Structural bounds on relative discrepancy
   (`Discrepancy.relColorDiscrepancy_le_of_forall_subset_card`,
   `Discrepancy.relColorDiscrepancy_le_of_powersetCard`,
   `Discrepancy.relColorDiscrepancy_biUnion_le`,
   `Discrepancy.relColorDiscrepancy_union_le`,
   `Discrepancy.relColorDiscrepancy_le_of_subset`,
   `Discrepancy.relColorDiscrepancy_lt_of_subset`)**: averaging over $m$-element subsets via
   double counting, preservation under finite pairwise-disjoint unions, and additive subset
   perturbation with error $|A \setminus B| / |A|$.
4. **Open problem (`Discrepancy.LowDiscrepancyTowerProblem`)**: canonical statement of the
   low-discrepancy tower problem for $2$-colorings of $k$-element subsets of $\mathrm{Fin}\,N$
   up to $N \le \mathrm{tw}_{\lfloor \varepsilon k \rfloor}(2)$, together with a subtype-domain
   equivalence (`Discrepancy.lowDiscrepancyTowerProblem_iff_subtype`).
5. **Non-vacuity witnesses**: explicit balanced, monochromatic, and fractional-discrepancy
   witnesses on $\mathrm{Fin}\,4$ and $\mathrm{Fin}\,6$ illustrating all three structural bounds.

## Main declarations

- `Discrepancy.colorDiscrepancy`, `Discrepancy.relColorDiscrepancy`: absolute and relative
  coloring discrepancy of $f : \alpha \to \kappa$ on a finite set $A \subseteq \alpha$.
- `Discrepancy.colorDiscrepancy_bool_eq_half_abs_sum`,
  `Discrepancy.relColorDiscrepancy_bool_le_iff`,
  `Discrepancy.colorDiscrepancy_eq_half_abs_sum_of_sign`,
  `Discrepancy.IsSignVector.colorDiscrepancy_eq_half_abs_sum`: two-coloring sign-sum formulas.
- `Discrepancy.relColorDiscrepancy_le_of_forall_subset_card`,
  `Discrepancy.relColorDiscrepancy_le_of_powersetCard`: averaging bound over $m$-subsets.
- `Discrepancy.relColorDiscrepancy_biUnion_le`, `Discrepancy.relColorDiscrepancy_union_le`:
  invariance under pairwise-disjoint unions.
- `Discrepancy.colorDiscrepancy_le_add_card_sdiff`,
  `Discrepancy.relColorDiscrepancy_le_of_subset`, `Discrepancy.relColorDiscrepancy_lt_of_subset`:
  subset perturbation bounds.
- `Discrepancy.LowDiscrepancyTowerProblem`, `Discrepancy.lowDiscrepancyTowerProblem_iff`,
  `Discrepancy.lowDiscrepancyTowerProblem_iff_subtype`: open low-discrepancy tower problem.
-/

public section

namespace Discrepancy

/-! ### Section 1: Coloring Discrepancy and Relative Coloring Discrepancy -/

section BasicDefs

variable {α β κ κ' : Type*}

/-- The coloring discrepancy of $f : \alpha \to \kappa$ on a finite set $A \subseteq \alpha$:
$\max_{c \in \kappa} \bigl||\{x \in A : f(x) = c\}| - |A| / |\kappa|\bigr|$ when $\kappa$ is
nonempty, and $0$ when $\kappa$ is empty. -/
noncomputable def colorDiscrepancy [Fintype κ] [DecidableEq κ]
    (f : α → κ) (A : Finset α) : ℝ :=
  if hκ : (Finset.univ : Finset κ).Nonempty then
    Finset.univ.sup' hκ fun c : κ ↦
      |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)|
  else 0

/-- Explicit definitional formula for `Discrepancy.colorDiscrepancy`. -/
theorem colorDiscrepancy_def [Fintype κ] [DecidableEq κ] (f : α → κ) (A : Finset α) :
    colorDiscrepancy f A =
      if hκ : (Finset.univ : Finset κ).Nonempty then
        Finset.univ.sup' hκ fun c : κ ↦
          |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)|
      else 0 := (rfl)

/-- Over a nonempty finite color type, `Discrepancy.colorDiscrepancy` equals the finite supremum
of color-class deviations from $|A| / |\kappa|$. -/
theorem colorDiscrepancy_eq_sup' [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (f : α → κ) (A : Finset α) :
    colorDiscrepancy f A =
      Finset.univ.sup' Finset.univ_nonempty fun c : κ ↦
        |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)| := by
  rw [colorDiscrepancy_def]
  split_ifs with hκ
  · rfl
  · exact absurd Finset.univ_nonempty hκ

/-- Coloring discrepancy vanishes when the color type is empty. -/
@[simp, grind =] theorem colorDiscrepancy_of_isEmpty [Fintype κ] [DecidableEq κ] [IsEmpty κ]
    (f : α → κ) (A : Finset α) : colorDiscrepancy f A = 0 := by
  rw [colorDiscrepancy_def]
  exact dite_eq_right_iff.mpr fun h ↦
    absurd (Finset.univ_nonempty_iff.mp h) (not_nonempty_iff.mpr ‹_›)

/-- Coloring discrepancy vanishes on the empty set. -/
@[simp, grind =] theorem colorDiscrepancy_empty [Fintype κ] [DecidableEq κ] (f : α → κ) :
    colorDiscrepancy f ∅ = 0 := by
  rw [colorDiscrepancy_def]
  split_ifs with hκ
  · simp
  · rfl

/-- Coloring discrepancy is always nonnegative. -/
@[simp] theorem colorDiscrepancy_nonneg [Fintype κ] [DecidableEq κ]
    (f : α → κ) (A : Finset α) : 0 ≤ colorDiscrepancy f A := by
  rw [colorDiscrepancy_def]
  split_ifs with hκ
  · obtain ⟨c, hc⟩ := hκ
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun c : κ ↦
      |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)|) hc)
  · exact le_rfl

/-- Every color class deviates from $|A| / |\kappa|$ by at most `colorDiscrepancy f A`. -/
theorem abs_card_filter_sub_div_le_colorDiscrepancy [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (f : α → κ) (A : Finset α) (c : κ) :
    |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)| ≤
      colorDiscrepancy f A := by
  rw [colorDiscrepancy_eq_sup']
  exact Finset.le_sup' (f := fun c : κ ↦
    |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)|)
    (Finset.mem_univ c)

/-- Characterization of an upper bound on `Discrepancy.colorDiscrepancy`. -/
theorem colorDiscrepancy_le_iff [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : α → κ} {A : Finset α} {t : ℝ} :
    colorDiscrepancy f A ≤ t ↔
      ∀ c : κ, |((A.filter (fun x ↦ f x = c)).card : ℝ) -
        (A.card : ℝ) / (Fintype.card κ : ℝ)| ≤ t := by
  rw [colorDiscrepancy_eq_sup', Finset.sup'_le_iff]
  simp

/-- Coloring discrepancy depends only on the values of $f$ on $A$. -/
theorem colorDiscrepancy_congr [Fintype κ] [DecidableEq κ] {f g : α → κ} {A : Finset α}
    (h : ∀ x ∈ A, f x = g x) : colorDiscrepancy f A = colorDiscrepancy g A := by
  by_cases hκ : Nonempty κ
  · simp only [colorDiscrepancy_eq_sup']
    congr 1 with c
    rw [Finset.filter_congr fun x hx ↦ by rw [h x hx]]
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    simp

/-- Coloring discrepancy is bounded above by the cardinality of $A$. -/
theorem colorDiscrepancy_le_card [Fintype κ] [DecidableEq κ] (f : α → κ) (A : Finset α) :
    colorDiscrepancy f A ≤ A.card := by
  by_cases hκ : Nonempty κ
  · rw [colorDiscrepancy_le_iff]
    intro c
    have hk : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr hκ
    have hfilt : ((A.filter (fun x ↦ f x = c)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le A (fun x ↦ f x = c)
    have hdiv_nonneg : 0 ≤ (A.card : ℝ) / (Fintype.card κ : ℝ) := by positivity
    have hdiv_le : (A.card : ℝ) / (Fintype.card κ : ℝ) ≤ (A.card : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hk
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A.filter (fun x ↦ f x = c)).card]
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    simp

/-- Postcomposing a coloring with a bijection of color types preserves coloring discrepancy. -/
theorem colorDiscrepancy_comp_equiv [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ ≃ κ') (f : α → κ) (A : Finset α) :
    colorDiscrepancy (e ∘ f) A = colorDiscrepancy f A := by
  by_cases hκ : Nonempty κ
  · have : Nonempty κ' := ⟨e hκ.some⟩
    have hcard : Fintype.card κ' = Fintype.card κ := Fintype.card_congr e.symm
    refine le_antisymm ?_ ?_
    · rw [colorDiscrepancy_le_iff]
      intro c'
      have hfilt : A.filter (fun x ↦ (e ∘ f) x = c') = A.filter (fun x ↦ f x = e.symm c') := by
        ext x; simp [Function.comp_apply, Equiv.eq_symm_apply]
      rw [hfilt, hcard]
      exact abs_card_filter_sub_div_le_colorDiscrepancy f A (e.symm c')
    · rw [colorDiscrepancy_le_iff]
      intro c
      have hfilt : A.filter (fun x ↦ f x = c) = A.filter (fun x ↦ (e ∘ f) x = e c) := by
        ext x; simp [Function.comp_apply]
      rw [hfilt, ← hcard]
      exact abs_card_filter_sub_div_le_colorDiscrepancy (e ∘ f) A (e c)
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    have : IsEmpty κ' := e.symm.isEmpty
    simp

/-- Coloring discrepancy is invariant under pushing a set forward along a map injective on it. -/
theorem colorDiscrepancy_image_of_injOn [DecidableEq β] [Fintype κ] [DecidableEq κ]
    (f : β → κ) {g : α → β} {A : Finset α} (hg : Set.InjOn g A) :
    colorDiscrepancy f (A.image g) = colorDiscrepancy (f ∘ g) A := by
  by_cases hκ : Nonempty κ
  · simp only [colorDiscrepancy_eq_sup']
    congr 1 with c
    rw [Finset.card_image_of_injOn hg, Finset.filter_image]
    rw [Finset.card_image_of_injOn (hg.mono (Finset.filter_subset _ A))]
    rfl
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    simp

/-- The relative coloring discrepancy of $f : \alpha \to \kappa$ on a finite set $A \subseteq
\alpha$, defined as $\mathrm{colorDiscrepancy}(f, A) / |A|$ (and hence $0$ when $A = \emptyset$
or $\kappa$ is empty). -/
noncomputable def relColorDiscrepancy [Fintype κ] [DecidableEq κ]
    (f : α → κ) (A : Finset α) : ℝ :=
  colorDiscrepancy f A / (A.card : ℝ)

/-- Explicit definitional formula for `Discrepancy.relColorDiscrepancy`. -/
theorem relColorDiscrepancy_def [Fintype κ] [DecidableEq κ] (f : α → κ) (A : Finset α) :
    relColorDiscrepancy f A = colorDiscrepancy f A / (A.card : ℝ) := (rfl)

/-- Relative coloring discrepancy vanishes when the color type is empty. -/
@[simp, grind =] theorem relColorDiscrepancy_of_isEmpty [Fintype κ] [DecidableEq κ] [IsEmpty κ]
    (f : α → κ) (A : Finset α) : relColorDiscrepancy f A = 0 := by
  rw [relColorDiscrepancy_def, colorDiscrepancy_of_isEmpty, zero_div]

/-- Relative coloring discrepancy vanishes on the empty set. -/
@[simp, grind =] theorem relColorDiscrepancy_empty [Fintype κ] [DecidableEq κ] (f : α → κ) :
    relColorDiscrepancy f ∅ = 0 := by
  rw [relColorDiscrepancy_def, colorDiscrepancy_empty, zero_div]

/-- Relative coloring discrepancy is always nonnegative. -/
@[simp] theorem relColorDiscrepancy_nonneg [Fintype κ] [DecidableEq κ]
    (f : α → κ) (A : Finset α) : 0 ≤ relColorDiscrepancy f A :=
  div_nonneg (colorDiscrepancy_nonneg f A) (Nat.cast_nonneg _)

/-- On a nonempty finite set with a nonempty color type, relative coloring discrepancy equals the
maximum deviation of empirical color frequencies from $1 / |\kappa|$. -/
theorem relColorDiscrepancy_eq_sup' [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : α → κ} {A : Finset α} (hA : A.Nonempty) :
    relColorDiscrepancy f A =
      Finset.univ.sup' Finset.univ_nonempty fun c : κ ↦
        |((A.filter (fun x ↦ f x = c)).card : ℝ) / (A.card : ℝ) -
          1 / (Fintype.card κ : ℝ)| := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hAne : (A.card : ℝ) ≠ 0 := hApos.ne'
  have hmul_eq : ∀ c : κ,
      |((A.filter (fun x ↦ f x = c)).card : ℝ) / (A.card : ℝ) - 1 / (Fintype.card κ : ℝ)| *
        (A.card : ℝ) =
      |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)| := by
    intro c
    calc |((A.filter (fun x ↦ f x = c)).card : ℝ) / (A.card : ℝ) - 1 / (Fintype.card κ : ℝ)| *
            (A.card : ℝ)
        = |((A.filter (fun x ↦ f x = c)).card : ℝ) / (A.card : ℝ) - 1 / (Fintype.card κ : ℝ)| *
            |(A.card : ℝ)| := by rw [abs_of_pos hApos]
      _ = |(((A.filter (fun x ↦ f x = c)).card : ℝ) / (A.card : ℝ) -
            1 / (Fintype.card κ : ℝ)) * (A.card : ℝ)| := (abs_mul _ _).symm
      _ = |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)| := by
            congr 1; field_simp [hAne]
  refine le_antisymm ?_ ?_
  · rw [relColorDiscrepancy_def, div_le_iff₀ hApos, colorDiscrepancy_le_iff]
    intro c
    rw [← hmul_eq c]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun c' : κ ↦
        |((A.filter (fun x ↦ f x = c')).card : ℝ) / (A.card : ℝ) -
          1 / (Fintype.card κ : ℝ)|) (Finset.mem_univ c)) hApos.le
  · rw [Finset.sup'_le_iff]
    intro c _
    rw [relColorDiscrepancy_def, le_div_iff₀ hApos, hmul_eq c]
    exact abs_card_filter_sub_div_le_colorDiscrepancy f A c

/-- Characterization of `relColorDiscrepancy f A ≤ ε` via empirical color frequencies. -/
theorem relColorDiscrepancy_le_iff [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : α → κ} {A : Finset α} (hA : A.Nonempty) {ε : ℝ} :
    relColorDiscrepancy f A ≤ ε ↔
      ∀ c : κ, |((A.filter (fun x ↦ f x = c)).card : ℝ) / (A.card : ℝ) -
        1 / (Fintype.card κ : ℝ)| ≤ ε := by
  rw [relColorDiscrepancy_eq_sup' hA, Finset.sup'_le_iff]
  simp

/-- Characterization of `relColorDiscrepancy f A ≤ ε` in unnormalized count form. -/
theorem relColorDiscrepancy_le_iff_mul [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : α → κ} {A : Finset α} (hA : A.Nonempty) {ε : ℝ} :
    relColorDiscrepancy f A ≤ ε ↔
      ∀ c : κ, |((A.filter (fun x ↦ f x = c)).card : ℝ) -
        (A.card : ℝ) / (Fintype.card κ : ℝ)| ≤ ε * (A.card : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  rw [relColorDiscrepancy_def, div_le_iff₀ hApos, colorDiscrepancy_le_iff]

/-- Relative coloring discrepancy depends only on the values of $f$ on $A$. -/
theorem relColorDiscrepancy_congr [Fintype κ] [DecidableEq κ] {f g : α → κ} {A : Finset α}
    (h : ∀ x ∈ A, f x = g x) : relColorDiscrepancy f A = relColorDiscrepancy g A := by
  rw [relColorDiscrepancy_def, relColorDiscrepancy_def, colorDiscrepancy_congr h]

/-- Postcomposing a coloring with a bijection of color types preserves relative discrepancy. -/
theorem relColorDiscrepancy_comp_equiv [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ ≃ κ') (f : α → κ) (A : Finset α) :
    relColorDiscrepancy (e ∘ f) A = relColorDiscrepancy f A := by
  rw [relColorDiscrepancy_def, relColorDiscrepancy_def, colorDiscrepancy_comp_equiv]

/-- Relative coloring discrepancy is always at most $1$. -/
theorem relColorDiscrepancy_le_one [Fintype κ] [DecidableEq κ] (f : α → κ) (A : Finset α) :
    relColorDiscrepancy f A ≤ 1 := by
  by_cases hA : A.Nonempty
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    rw [relColorDiscrepancy_def, div_le_one hApos]
    exact colorDiscrepancy_le_card f A
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, relColorDiscrepancy_empty]
    norm_num

/-- Relative coloring discrepancy is invariant under pushing a set forward along a map injective
on it. -/
theorem relColorDiscrepancy_image_of_injOn [DecidableEq β] [Fintype κ] [DecidableEq κ]
    (f : β → κ) {g : α → β} {A : Finset α} (hg : Set.InjOn g A) :
    relColorDiscrepancy f (A.image g) = relColorDiscrepancy (f ∘ g) A := by
  rw [relColorDiscrepancy_def, relColorDiscrepancy_def, colorDiscrepancy_image_of_injOn f hg,
    Finset.card_image_of_injOn hg]

end BasicDefs

/-! ### Section 2: Two-Colorings and Hypercube Sign Vectors -/

section TwoColorings

variable {α : Type*}

private lemma sum_signVecOfBool_eq_card_sub (f : α → Bool) (A : Finset α) :
    ∑ x ∈ A, signVecOfBool f x =
      ((A.filter (fun x ↦ f x = true)).card : ℝ) -
        ((A.filter (fun x ↦ f x = false)).card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun x ↦ f x = true) (signVecOfBool f)]
  have hnot : A.filter (fun x ↦ ¬(f x = true)) = A.filter (fun x ↦ f x = false) := by
    ext x; simp
  have h1 : ∑ x ∈ A.filter (fun x ↦ f x = true), signVecOfBool f x =
      ((A.filter (fun x ↦ f x = true)).card : ℝ) := by
    calc ∑ x ∈ A.filter (fun x ↦ f x = true), signVecOfBool f x
        = ∑ _x ∈ A.filter (fun x ↦ f x = true), (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
      _ = ((A.filter (fun x ↦ f x = true)).card : ℝ) := by simp
  have h2 : ∑ x ∈ A.filter (fun x ↦ f x = false), signVecOfBool f x =
      -((A.filter (fun x ↦ f x = false)).card : ℝ) := by
    calc ∑ x ∈ A.filter (fun x ↦ f x = false), signVecOfBool f x
        = ∑ _x ∈ A.filter (fun x ↦ f x = false), (-1 : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
      _ = -((A.filter (fun x ↦ f x = false)).card : ℝ) := by simp
  rw [hnot, h1, h2]
  ring

private lemma card_filter_true_add_false (f : α → Bool) (A : Finset α) :
    ((A.filter (fun x ↦ f x = true)).card : ℝ) +
      ((A.filter (fun x ↦ f x = false)).card : ℝ) = (A.card : ℝ) := by
  have h := Finset.sum_filter_add_sum_filter_not A (fun x ↦ f x = true) (fun _ ↦ (1 : ℝ))
  have hnot : A.filter (fun x ↦ ¬(f x = true)) = A.filter (fun x ↦ f x = false) := by
    ext x; simp
  rw [hnot] at h
  simpa using h

/-- For a Boolean coloring $f : \alpha \to \mathrm{Bool}$, the coloring discrepancy equals half
the absolute value of the signed sum $\sum_{x \in A} \sigma(f)_x$. -/
theorem colorDiscrepancy_bool_eq_half_abs_sum (f : α → Bool) (A : Finset α) :
    colorDiscrepancy f A = (1 / 2 : ℝ) * |∑ x ∈ A, signVecOfBool f x| := by
  have hsum := sum_signVecOfBool_eq_card_sub f A
  have hcard := card_filter_true_add_false f A
  have htrue : ((A.filter (fun x ↦ f x = true)).card : ℝ) - (A.card : ℝ) / 2 =
      (1 / 2 : ℝ) * (∑ x ∈ A, signVecOfBool f x) := by linarith
  have hfalse : ((A.filter (fun x ↦ f x = false)).card : ℝ) - (A.card : ℝ) / 2 =
      -((1 / 2 : ℝ) * (∑ x ∈ A, signVecOfBool f x)) := by linarith
  rw [colorDiscrepancy_eq_sup']
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro c _
    cases c
    · simp only [Fintype.card_bool, Nat.cast_ofNat]
      rw [hfalse, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · simp only [Fintype.card_bool, Nat.cast_ofNat]
      rw [htrue, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · have hle := Finset.le_sup' (f := fun c : Bool ↦
      |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card Bool : ℝ)|)
      (Finset.mem_univ true)
    simp only [Fintype.card_bool, Nat.cast_ofNat] at hle
    rw [htrue, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hle
    exact hle

/-- Explicit `if`-expression form of `Discrepancy.colorDiscrepancy_bool_eq_half_abs_sum`. -/
theorem colorDiscrepancy_bool_eq_half_abs_sum_ite (f : α → Bool) (A : Finset α) :
    colorDiscrepancy f A = (1 / 2 : ℝ) * |∑ x ∈ A, if f x then (1 : ℝ) else -1| := by
  simpa [signVecOfBool_apply] using colorDiscrepancy_bool_eq_half_abs_sum f A

/-- Relative coloring discrepancy of a Boolean coloring expressed via its signed sum. -/
theorem relColorDiscrepancy_bool_eq_half_abs_sum_div (f : α → Bool) (A : Finset α) :
    relColorDiscrepancy f A = |∑ x ∈ A, signVecOfBool f x| / (2 * (A.card : ℝ)) := by
  rw [relColorDiscrepancy_def, colorDiscrepancy_bool_eq_half_abs_sum]
  ring

/-- A Boolean coloring has relative discrepancy at most $\varepsilon$ on a nonempty set $A$ if and
only if $\bigl|\sum_{x \in A} \sigma(f)_x\bigr| \le 2\varepsilon|A|$. -/
theorem relColorDiscrepancy_bool_le_iff {f : α → Bool} {A : Finset α} (hA : A.Nonempty) {ε : ℝ} :
    relColorDiscrepancy f A ≤ ε ↔ |∑ x ∈ A, signVecOfBool f x| ≤ 2 * ε * (A.card : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have h2pos : (0 : ℝ) < 2 * (A.card : ℝ) := by positivity
  rw [relColorDiscrepancy_bool_eq_half_abs_sum_div, div_le_iff₀ h2pos]
  constructor <;> intro h <;> linarith

/-- Every Boolean coloring has relative coloring discrepancy at most $1 / 2$. -/
theorem relColorDiscrepancy_bool_le_half (f : α → Bool) (A : Finset α) :
    relColorDiscrepancy f A ≤ 1 / 2 := by
  by_cases hA : A.Nonempty
  · rw [relColorDiscrepancy_bool_le_iff hA]
    calc |∑ x ∈ A, signVecOfBool f x|
        ≤ ∑ x ∈ A, |signVecOfBool f x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun x _ ↦ (isSignVector_signVecOfBool f).abs_eq_one x
      _ = 2 * (1 / 2 : ℝ) * (A.card : ℝ) := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, relColorDiscrepancy_empty]
    norm_num

/-- For any real function taking values in $\{-1, 1\}$ on $A$, the coloring discrepancy of its
induced Boolean coloring equals $\frac{1}{2}\bigl|\sum_{x \in A} f(x)\bigr|$. -/
theorem colorDiscrepancy_eq_half_abs_sum_of_sign {f : α → ℝ} {A : Finset α}
    [DecidablePred fun x ↦ f x = 1] (hf : ∀ x ∈ A, f x = 1 ∨ f x = -1) :
    colorDiscrepancy (fun x ↦ decide (f x = 1)) A = (1 / 2 : ℝ) * |∑ x ∈ A, f x| := by
  rw [colorDiscrepancy_bool_eq_half_abs_sum]
  congr 2
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [signVecOfBool_apply]
  rcases hf x hx with h | h
  · simp [h]
  · simp [h]
    norm_num

/-- For a hypercube sign vector $f \in \{-1, 1\}^\alpha$, the coloring discrepancy of its Boolean
indicator equals $\frac{1}{2}\bigl|\sum_{x \in A} f(x)\bigr|$. -/
theorem IsSignVector.colorDiscrepancy_eq_half_abs_sum {f : α → ℝ}
    [DecidablePred fun x ↦ f x = 1] (hf : IsSignVector f) (A : Finset α) :
    colorDiscrepancy (fun x ↦ decide (f x = 1)) A = (1 / 2 : ℝ) * |∑ x ∈ A, f x| :=
  colorDiscrepancy_eq_half_abs_sum_of_sign fun x _ ↦ hf x

end TwoColorings

/-! ### Section 3: Structural Bounds on Relative Discrepancy -/

section StructuralBounds

variable {α κ ι : Type*}

private lemma card_filter_powersetCard_mem [DecidableEq α] {B : Finset α} {x : α} {m : ℕ}
    (hx : x ∈ B) (hm : 1 ≤ m) :
    ((B.powersetCard m).filter (fun A ↦ x ∈ A)).card = (B.card - 1).choose (m - 1) := by
  have hbij : ((B.erase x).powersetCard (m - 1)).card =
      ((B.powersetCard m).filter (fun A ↦ x ∈ A)).card := by
    refine Finset.card_bij (fun S _ ↦ insert x S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hxS : x ∉ S := fun h ↦ (Finset.mem_erase.mp (hS.1 h)).1 rfl
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset hx (hS.1.trans (Finset.erase_subset x B)), ?_⟩,
        Finset.mem_insert_self x S⟩
      rw [Finset.card_insert_of_notMem hxS, hS.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_powersetCard] at hS₁ hS₂
      have hx₁ : x ∉ S₁ := fun h ↦ (Finset.mem_erase.mp (hS₁.1 h)).1 rfl
      have hx₂ : x ∉ S₂ := fun h ↦ (Finset.mem_erase.mp (hS₂.1 h)).1 rfl
      have := congrArg (fun T ↦ T.erase x) heq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      refine ⟨A.erase x, ?_, Finset.insert_erase hA.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase x hA.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hA.2, hA.1.2]
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

private lemma sum_card_filter_powersetCard {B : Finset α} (p : α → Prop) [DecidablePred p]
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ A ∈ B.powersetCard m, (A.filter p).card =
      (B.card - 1).choose (m - 1) * (B.filter p).card := by
  classical
  have hterm : ∀ A ∈ B.powersetCard m,
      (A.filter p).card = ∑ x ∈ B.filter p, if x ∈ A then 1 else 0 := by
    intro A hA
    have hAB : A ⊆ B := (Finset.mem_powersetCard.mp hA).1
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hxA, hpx⟩ ↦ ⟨⟨hAB hxA, hpx⟩, hxA⟩, fun ⟨⟨_, hpx⟩, hxA⟩ ↦ ⟨hxA, hpx⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  calc ∑ x ∈ B.filter p, ∑ A ∈ B.powersetCard m, (if x ∈ A then 1 else 0)
      = ∑ x ∈ B.filter p, ((B.powersetCard m).filter (fun A ↦ x ∈ A)).card :=
          Finset.sum_congr rfl fun x _ ↦ by simp [Finset.sum_boole]
    _ = ∑ _x ∈ B.filter p, (B.card - 1).choose (m - 1) :=
          Finset.sum_congr rfl fun x hx ↦
            card_filter_powersetCard_mem (Finset.mem_filter.mp hx).1 hm
    _ = (B.card - 1).choose (m - 1) * (B.filter p).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Averaging over $m$-subsets**: if every $m$-element subset $A \subseteq B$ has relative
coloring discrepancy at most $\varepsilon$ (with $1 \le m \le |B|$), then $B$ itself has relative
coloring discrepancy at most $\varepsilon$. -/
theorem relColorDiscrepancy_le_of_forall_subset_card [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : α → κ} {B : Finset α} {m : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hmB : m ≤ B.card)
    (hB : ∀ A ⊆ B, A.card = m → relColorDiscrepancy f A ≤ ε) :
    relColorDiscrepancy f B ≤ ε := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBne.card_pos
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hCpos : (0 : ℝ) < (B.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmB
  have hchoose_nat : B.card * (B.card - 1).choose (m - 1) = B.card.choose m * m := by
    have hsucc := Nat.add_one_mul_choose_eq (B.card - 1) (m - 1)
    have h1 : B.card - 1 + 1 = B.card := by omega
    have h2 : m - 1 + 1 = m := by omega
    rwa [h1, h2] at hsucc
  have hchoose_real : ((B.card - 1).choose (m - 1) : ℝ) / (m : ℝ) =
      (B.card.choose m : ℝ) / (B.card : ℝ) := by
    have hcr : (B.card : ℝ) * ((B.card - 1).choose (m - 1) : ℝ) =
        (B.card.choose m : ℝ) * (m : ℝ) := by exact_mod_cast hchoose_nat
    rw [div_eq_div_iff hmpos.ne' hBpos.ne']
    linarith
  rw [relColorDiscrepancy_le_iff hBne]
  intro c
  have hsum_real : ∑ A ∈ B.powersetCard m, ((A.filter (fun x ↦ f x = c)).card : ℝ) =
      ((B.card - 1).choose (m - 1) : ℝ) * ((B.filter (fun x ↦ f x = c)).card : ℝ) := by
    exact_mod_cast sum_card_filter_powersetCard (B := B) (fun x ↦ f x = c) hm
  have havg : ∑ A ∈ B.powersetCard m,
      (((A.filter (fun x ↦ f x = c)).card : ℝ) / (m : ℝ) - 1 / (Fintype.card κ : ℝ)) =
      (B.card.choose m : ℝ) *
        (((B.filter (fun x ↦ f x = c)).card : ℝ) / (B.card : ℝ) - 1 / (Fintype.card κ : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_real, Finset.sum_const,
      Finset.card_powersetCard, nsmul_eq_mul, mul_div_right_comm, hchoose_real]
    ring
  have habs_le : (B.card.choose m : ℝ) *
      |((B.filter (fun x ↦ f x = c)).card : ℝ) / (B.card : ℝ) - 1 / (Fintype.card κ : ℝ)| ≤
      (B.card.choose m : ℝ) * ε := by
    calc (B.card.choose m : ℝ) *
            |((B.filter (fun x ↦ f x = c)).card : ℝ) / (B.card : ℝ) -
              1 / (Fintype.card κ : ℝ)|
        = |(B.card.choose m : ℝ) *
            (((B.filter (fun x ↦ f x = c)).card : ℝ) / (B.card : ℝ) -
              1 / (Fintype.card κ : ℝ))| := by
            rw [abs_mul, abs_of_pos hCpos]
      _ = |∑ A ∈ B.powersetCard m,
            (((A.filter (fun x ↦ f x = c)).card : ℝ) / (m : ℝ) -
              1 / (Fintype.card κ : ℝ))| := by rw [havg]
      _ ≤ ∑ A ∈ B.powersetCard m,
            |((A.filter (fun x ↦ f x = c)).card : ℝ) / (m : ℝ) -
              1 / (Fintype.card κ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ B.powersetCard m, ε := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            obtain ⟨hAB, hAcard⟩ := Finset.mem_powersetCard.mp hA
            have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
            have hrel := (relColorDiscrepancy_le_iff hAne).mp (hB A hAB hAcard) c
            rwa [hAcard] at hrel
      _ = (B.card.choose m : ℝ) * ε := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  exact le_of_mul_le_mul_left habs_le hCpos

/-- **Averaging over $m$-subsets of an ambient set $U$**: if every $m$-element subset
$A \subseteq U$ has relative discrepancy at most $\varepsilon$ (with $1 \le m$), then every subset
$B \subseteq U$ of size at least $m$ has relative discrepancy at most $\varepsilon$. -/
theorem relColorDiscrepancy_le_of_powersetCard [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : α → κ} {U B : Finset α} {m : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hBU : B ⊆ U) (hmB : m ≤ B.card)
    (hU : ∀ A ⊆ U, A.card = m → relColorDiscrepancy f A ≤ ε) :
    relColorDiscrepancy f B ≤ ε :=
  relColorDiscrepancy_le_of_forall_subset_card hm hmB fun A hAB hcard ↦
    hU A (hAB.trans hBU) hcard

/-- **Disjoint union invariance**: if $A_i$ ($i \in I$) are pairwise disjoint nonempty finite sets
each having relative coloring discrepancy at most $\varepsilon$, then their union
$\bigcup_{i \in I} A_i$ also has relative coloring discrepancy at most $\varepsilon$. -/
theorem relColorDiscrepancy_biUnion_le [DecidableEq α] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : α → κ} {I : Finset ι} {A : ι → Finset α} {ε : ℝ}
    (hdisj : (I : Set ι).PairwiseDisjoint A) (hI : I.Nonempty)
    (hAne : ∀ i ∈ I, (A i).Nonempty)
    (hbound : ∀ i ∈ I, relColorDiscrepancy f (A i) ≤ ε) :
    relColorDiscrepancy f (I.biUnion A) ≤ ε := by
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨x₀, hx₀⟩ := hAne i₀ hi₀
  have hUne : (I.biUnion A).Nonempty := ⟨x₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hx₀⟩⟩
  rw [relColorDiscrepancy_le_iff_mul hUne]
  intro c
  have hdisj_c : (I : Set ι).PairwiseDisjoint fun i ↦ (A i).filter (fun x ↦ f x = c) :=
    fun i hi j hj hij ↦
      (hdisj hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hfilt_eq : (I.biUnion A).filter (fun x ↦ f x = c) =
      I.biUnion fun i ↦ (A i).filter (fun x ↦ f x = c) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨i, hi, hx⟩, hfx⟩ ↦ ⟨i, hi, hx, hfx⟩, fun ⟨i, hi, hx, hfx⟩ ↦ ⟨⟨i, hi, hx⟩, hfx⟩⟩
  have hcard_c : (((I.biUnion A).filter (fun x ↦ f x = c)).card : ℝ) =
      ∑ i ∈ I, (((A i).filter (fun x ↦ f x = c)).card : ℝ) := by
    rw [hfilt_eq, Finset.card_biUnion hdisj_c]
    exact_mod_cast rfl
  have hcard_U : ((I.biUnion A).card : ℝ) = ∑ i ∈ I, ((A i).card : ℝ) := by
    rw [Finset.card_biUnion hdisj]
    exact_mod_cast rfl
  have hdiff : (((I.biUnion A).filter (fun x ↦ f x = c)).card : ℝ) -
      ((I.biUnion A).card : ℝ) / (Fintype.card κ : ℝ) =
      ∑ i ∈ I, ((((A i).filter (fun x ↦ f x = c)).card : ℝ) -
        ((A i).card : ℝ) / (Fintype.card κ : ℝ)) := by
    rw [hcard_c, hcard_U, Finset.sum_div, Finset.sum_sub_distrib]
  calc |(((I.biUnion A).filter (fun x ↦ f x = c)).card : ℝ) -
          ((I.biUnion A).card : ℝ) / (Fintype.card κ : ℝ)|
      = |∑ i ∈ I, ((((A i).filter (fun x ↦ f x = c)).card : ℝ) -
          ((A i).card : ℝ) / (Fintype.card κ : ℝ))| := by rw [hdiff]
    _ ≤ ∑ i ∈ I, |(((A i).filter (fun x ↦ f x = c)).card : ℝ) -
          ((A i).card : ℝ) / (Fintype.card κ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, ε * ((A i).card : ℝ) :=
          Finset.sum_le_sum fun i hi ↦
            (relColorDiscrepancy_le_iff_mul (hAne i hi)).mp (hbound i hi) c
    _ = ε * ((I.biUnion A).card : ℝ) := by rw [← Finset.mul_sum, hcard_U]

/-- Binary specialization of disjoint union invariance for relative coloring discrepancy. -/
theorem relColorDiscrepancy_union_le [DecidableEq α] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : α → κ} {A B : Finset α} {ε : ℝ}
    (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAbound : relColorDiscrepancy f A ≤ ε) (hBbound : relColorDiscrepancy f B ≤ ε) :
    relColorDiscrepancy f (A ∪ B) ≤ ε := by
  let g : Bool → Finset α := fun b ↦ if b then A else B
  have hpair : ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint g := by
    intro i _ j _ hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hdisj.symm
    · exact hdisj
    · exact absurd rfl hij
  have hunion : (Finset.univ : Finset Bool).biUnion g = A ∪ B := by
    ext x; simp [g]
  rw [← hunion]
  refine relColorDiscrepancy_biUnion_le hpair Finset.univ_nonempty ?_ ?_
  · intro i _; cases i <;> simpa [g]
  · intro i _; cases i <;> simpa [g]

/-- Adding elements $A \setminus B$ to $B \subseteq A$ increases absolute coloring discrepancy by
at most $|A \setminus B|$. -/
theorem colorDiscrepancy_le_add_card_sdiff [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {f : α → κ} {A B : Finset α} (hBA : B ⊆ A) :
    colorDiscrepancy f A ≤ colorDiscrepancy f B + ((A \ B).card : ℝ) := by
  by_cases hκ : Nonempty κ
  · rw [colorDiscrepancy_le_iff]
    intro c
    have hdisj : Disjoint B (A \ B) := Finset.disjoint_sdiff
    have hunion : B ∪ (A \ B) = A := Finset.union_sdiff_of_subset hBA
    have hcard_A : (A.card : ℝ) = (B.card : ℝ) + ((A \ B).card : ℝ) := by
      have hnat : A.card = B.card + (A \ B).card := by
        calc A.card = (B ∪ (A \ B)).card := by rw [hunion]
          _ = B.card + (A \ B).card := Finset.card_union_of_disjoint hdisj
      exact_mod_cast hnat
    have hfilt_A : ((A.filter (fun x ↦ f x = c)).card : ℝ) =
        ((B.filter (fun x ↦ f x = c)).card : ℝ) +
          (((A \ B).filter (fun x ↦ f x = c)).card : ℝ) := by
      have hnat : (A.filter (fun x ↦ f x = c)).card =
          (B.filter (fun x ↦ f x = c)).card + ((A \ B).filter (fun x ↦ f x = c)).card := by
        calc (A.filter (fun x ↦ f x = c)).card
            = ((B ∪ (A \ B)).filter (fun x ↦ f x = c)).card := by rw [hunion]
          _ = (B.filter (fun x ↦ f x = c) ∪ (A \ B).filter (fun x ↦ f x = c)).card := by
                rw [Finset.filter_union]
          _ = (B.filter (fun x ↦ f x = c)).card + ((A \ B).filter (fun x ↦ f x = c)).card :=
                Finset.card_union_of_disjoint
                  (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      exact_mod_cast hnat
    have hsplit : ((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ) =
        (((B.filter (fun x ↦ f x = c)).card : ℝ) - (B.card : ℝ) / (Fintype.card κ : ℝ)) +
        ((((A \ B).filter (fun x ↦ f x = c)).card : ℝ) -
          ((A \ B).card : ℝ) / (Fintype.card κ : ℝ)) := by
      rw [hfilt_A, hcard_A]; ring
    have hBterm := abs_card_filter_sub_div_le_colorDiscrepancy f B c
    have hDterm : |(((A \ B).filter (fun x ↦ f x = c)).card : ℝ) -
        ((A \ B).card : ℝ) / (Fintype.card κ : ℝ)| ≤ ((A \ B).card : ℝ) :=
      (abs_card_filter_sub_div_le_colorDiscrepancy f (A \ B) c).trans
        (colorDiscrepancy_le_card f (A \ B))
    calc |((A.filter (fun x ↦ f x = c)).card : ℝ) - (A.card : ℝ) / (Fintype.card κ : ℝ)|
        = |(((B.filter (fun x ↦ f x = c)).card : ℝ) - (B.card : ℝ) / (Fintype.card κ : ℝ)) +
            ((((A \ B).filter (fun x ↦ f x = c)).card : ℝ) -
              ((A \ B).card : ℝ) / (Fintype.card κ : ℝ))| := by rw [hsplit]
      _ ≤ |((B.filter (fun x ↦ f x = c)).card : ℝ) - (B.card : ℝ) / (Fintype.card κ : ℝ)| +
            |(((A \ B).filter (fun x ↦ f x = c)).card : ℝ) -
              ((A \ B).card : ℝ) / (Fintype.card κ : ℝ)| := abs_add_le _ _
      _ ≤ colorDiscrepancy f B + ((A \ B).card : ℝ) := add_le_add hBterm hDterm
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    simp

/-- Weighted subset perturbation bound for relative coloring discrepancy. -/
theorem relColorDiscrepancy_le_mul_add_sdiff [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {f : α → κ} {A B : Finset α} (hBA : B ⊆ A) (hB : B.Nonempty) :
    relColorDiscrepancy f A ≤
      ((B.card : ℝ) / (A.card : ℝ)) * relColorDiscrepancy f B +
        ((A \ B).card : ℝ) / (A.card : ℝ) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hAne : A.Nonempty := hB.mono hBA
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
  have hmul : ((B.card : ℝ) / (A.card : ℝ)) * relColorDiscrepancy f B =
      colorDiscrepancy f B / (A.card : ℝ) := by
    rw [relColorDiscrepancy_def]
    field_simp [hBpos.ne', hApos.ne']
  rw [relColorDiscrepancy_def, hmul, ← add_div]
  exact div_le_div_of_nonneg_right (colorDiscrepancy_le_add_card_sdiff hBA) hApos.le

/-- **Subset perturbation**: if $B \subseteq A$ is nonempty and has relative coloring discrepancy
at most $\varepsilon$, then $A$ has relative coloring discrepancy at most
$\varepsilon + |A \setminus B| / |A|$. -/
theorem relColorDiscrepancy_le_of_subset [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {f : α → κ} {A B : Finset α} {ε : ℝ}
    (hBA : B ⊆ A) (hB : B.Nonempty) (hbound : relColorDiscrepancy f B ≤ ε) :
    relColorDiscrepancy f A ≤ ε + ((A \ B).card : ℝ) / (A.card : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (hB.mono hBA).card_pos
  have hratio : (B.card : ℝ) / (A.card : ℝ) ≤ 1 := by
    rw [div_le_one hApos]
    exact_mod_cast Finset.card_le_card hBA
  have hstep : ((B.card : ℝ) / (A.card : ℝ)) * relColorDiscrepancy f B ≤ ε := by
    calc ((B.card : ℝ) / (A.card : ℝ)) * relColorDiscrepancy f B
        ≤ 1 * relColorDiscrepancy f B :=
          mul_le_mul_of_nonneg_right hratio (relColorDiscrepancy_nonneg f B)
      _ = relColorDiscrepancy f B := one_mul _
      _ ≤ ε := hbound
  linarith [relColorDiscrepancy_le_mul_add_sdiff (f := f) hBA hB]

/-- Strict subset perturbation: if $B \subseteq A$ is nonempty and has relative coloring
discrepancy strictly less than $\varepsilon$, then $A$ has relative coloring discrepancy strictly
less than $\varepsilon + |A \setminus B| / |A|$. -/
theorem relColorDiscrepancy_lt_of_subset [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {f : α → κ} {A B : Finset α} {ε : ℝ}
    (hBA : B ⊆ A) (hB : B.Nonempty) (hbound : relColorDiscrepancy f B < ε) :
    relColorDiscrepancy f A < ε + ((A \ B).card : ℝ) / (A.card : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (hB.mono hBA).card_pos
  have hratio : (B.card : ℝ) / (A.card : ℝ) ≤ 1 := by
    rw [div_le_one hApos]
    exact_mod_cast Finset.card_le_card hBA
  have hstep : ((B.card : ℝ) / (A.card : ℝ)) * relColorDiscrepancy f B < ε := by
    calc ((B.card : ℝ) / (A.card : ℝ)) * relColorDiscrepancy f B
        ≤ 1 * relColorDiscrepancy f B :=
          mul_le_mul_of_nonneg_right hratio (relColorDiscrepancy_nonneg f B)
      _ = relColorDiscrepancy f B := one_mul _
      _ < ε := hbound
  linarith [relColorDiscrepancy_le_mul_add_sdiff (f := f) hBA hB]

end StructuralBounds

/-! ### Section 4: Open Low-Discrepancy Tower Problem -/

section OpenProblem

/-- **Low-Discrepancy Tower Problem (Open Problem)**: Does there exist $\varepsilon > 0$ such that
for every $\delta > 0$, every sufficiently large $k \in \mathbb{N}$, and every
$N \le \mathrm{tw}_{\lfloor \varepsilon k \rfloor}(2)$, there exists a $2$-coloring $\gamma$ of
the $k$-element subsets of $\mathrm{Fin}\,N$ such that every $(2k)$-element subset
$S \subseteq \mathrm{Fin}\,N$ has relative coloring discrepancy at most $\delta$ on
$\binom{S}{k}$?

This is an open problem in Ramsey and discrepancy theory (Pudlák–Rödl). Here `Nat.expTowerTwo`
satisfies `Nat.expTowerTwo 1 = 2` and `Nat.expTowerTwo (j + 1) = 2 ^ Nat.expTowerTwo j`, matching
the base-$2$ tower function $\mathrm{tw}_j(2)$ for all $j \ge 1$. -/
def LowDiscrepancyTowerProblem : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ N : ℕ, N ≤ Nat.expTowerTwo (Nat.floor (ε * (k : ℝ))) →
      ∃ γ : Finset (Fin N) → Bool,
        ∀ S : Finset (Fin N), S.card = 2 * k →
          relColorDiscrepancy γ (S.powersetCard k) ≤ δ

/-- Explicit definitional formula for `Discrepancy.LowDiscrepancyTowerProblem`. -/
theorem lowDiscrepancyTowerProblem_def :
    LowDiscrepancyTowerProblem =
      (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∀ N : ℕ, N ≤ Nat.expTowerTwo (Nat.floor (ε * (k : ℝ))) →
          ∃ γ : Finset (Fin N) → Bool,
            ∀ S : Finset (Fin N), S.card = 2 * k →
              relColorDiscrepancy γ (S.powersetCard k) ≤ δ) := (rfl)

/-- Characterization of `Discrepancy.LowDiscrepancyTowerProblem`. -/
@[simp, grind =] theorem lowDiscrepancyTowerProblem_iff :
    LowDiscrepancyTowerProblem ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∀ N : ℕ, N ≤ Nat.expTowerTwo (Nat.floor (ε * (k : ℝ))) →
          ∃ γ : Finset (Fin N) → Bool,
            ∀ S : Finset (Fin N), S.card = 2 * k →
              relColorDiscrepancy γ (S.powersetCard k) ≤ δ := Iff.rfl

/-- Equivalence between `Discrepancy.LowDiscrepancyTowerProblem` and the subtype-domain
formulation quantifying over colorings restricted to `{X : Finset (Fin N) // X.card = k}`. -/
theorem lowDiscrepancyTowerProblem_iff_subtype :
    LowDiscrepancyTowerProblem ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∀ N : ℕ, N ≤ Nat.expTowerTwo (Nat.floor (ε * (k : ℝ))) →
          ∃ γ : {X : Finset (Fin N) // X.card = k} → Bool,
            ∀ S : Finset (Fin N), S.card = 2 * k →
              relColorDiscrepancy γ
                (Finset.univ.filter fun X : {X : Finset (Fin N) // X.card = k} ↦ X.1 ⊆ S) ≤
                  δ := by
  simp only [lowDiscrepancyTowerProblem_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ forall₂_congr fun δ _ ↦
    exists_congr fun k₀ ↦ forall₂_congr fun k _ ↦ forall₂_congr fun N _ ↦ ?_
  have himg : ∀ S : Finset (Fin N),
      (Finset.univ.filter fun X : {X : Finset (Fin N) // X.card = k} ↦ X.1 ⊆ S).image
        Subtype.val = S.powersetCard k := by
    intro S
    ext X
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨Y, hYS, hYX⟩ ↦ ⟨hYX ▸ hYS, hYX ▸ Y.2⟩,
      fun ⟨hXS, hXk⟩ ↦ ⟨⟨X, hXk⟩, hXS, rfl⟩⟩
  have hinj : ∀ S : Finset (Fin N),
      Set.InjOn (Subtype.val : {X : Finset (Fin N) // X.card = k} → Finset (Fin N))
        (Finset.univ.filter fun X : {X : Finset (Fin N) // X.card = k} ↦ X.1 ⊆ S) :=
    fun _ _ _ _ _ h ↦ Subtype.ext h
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ ∘ Subtype.val, fun S hS ↦ ?_⟩
    have hrel := relColorDiscrepancy_image_of_injOn γ (hinj S)
    rw [himg S] at hrel
    rw [← hrel]
    exact hγ S hS
  · rintro ⟨γ, hγ⟩
    refine ⟨fun X ↦ if h : X.card = k then γ ⟨X, h⟩ else false, fun S hS ↦ ?_⟩
    have hrel := relColorDiscrepancy_image_of_injOn
      (fun X ↦ if h : X.card = k then γ ⟨X, h⟩ else false) (hinj S)
    rw [himg S] at hrel
    rw [hrel]
    have hcongr : relColorDiscrepancy
        ((fun X ↦ if h : X.card = k then γ ⟨X, h⟩ else false) ∘ Subtype.val)
        (Finset.univ.filter fun X : {X : Finset (Fin N) // X.card = k} ↦ X.1 ⊆ S) =
        relColorDiscrepancy γ
          (Finset.univ.filter fun X : {X : Finset (Fin N) // X.card = k} ↦ X.1 ⊆ S) := by
      refine relColorDiscrepancy_congr fun X _ ↦ ?_
      simp [Function.comp_apply, X.2]
    rw [hcongr]
    exact hγ S hS

end OpenProblem

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Balanced parity coloring on $\mathrm{Fin}\,4$ has coloring discrepancy $0$. -/
theorem colorDiscrepancy_fin4_balanced :
    colorDiscrepancy (fun i : Fin 4 ↦ decide (i.val % 2 = 0)) Finset.univ = 0 := by
  rw [colorDiscrepancy_bool_eq_half_abs_sum]
  have hsum : ∑ i : Fin 4, signVecOfBool (fun i : Fin 4 ↦ decide (i.val % 2 = 0)) i = 0 := by
    simp [Fin.sum_univ_four, signVecOfBool_apply]
  rw [hsum, abs_zero, mul_zero]

/-- Balanced parity coloring on $\mathrm{Fin}\,4$ has relative coloring discrepancy $0$. -/
theorem relColorDiscrepancy_fin4_balanced :
    relColorDiscrepancy (fun i : Fin 4 ↦ decide (i.val % 2 = 0)) Finset.univ = 0 := by
  rw [relColorDiscrepancy_def, colorDiscrepancy_fin4_balanced, zero_div]

/-- Monochromatic Boolean coloring on $\mathrm{Fin}\,4$ has coloring discrepancy $2$. -/
theorem colorDiscrepancy_fin4_const :
    colorDiscrepancy (fun _ : Fin 4 ↦ true) Finset.univ = 2 := by
  rw [colorDiscrepancy_bool_eq_half_abs_sum]
  have hsum : ∑ _i : Fin 4, signVecOfBool (fun _ : Fin 4 ↦ true) _i = 4 := by
    simp [signVecOfBool_apply]
  rw [hsum]
  norm_num

/-- Monochromatic Boolean coloring on $\mathrm{Fin}\,4$ achieves the maximal relative discrepancy
$1 / 2$ for two-colorings. -/
theorem relColorDiscrepancy_fin4_const :
    relColorDiscrepancy (fun _ : Fin 4 ↦ true) Finset.univ = 1 / 2 := by
  rw [relColorDiscrepancy_def, colorDiscrepancy_fin4_const]
  norm_num

/-- Singleton-indicator coloring on $\mathrm{Fin}\,4$ has relative discrepancy $1 / 4$. -/
theorem relColorDiscrepancy_fin4_singleton :
    relColorDiscrepancy (fun i : Fin 4 ↦ decide (i.val = 0)) Finset.univ = 1 / 4 := by
  rw [relColorDiscrepancy_bool_eq_half_abs_sum_div]
  have hsum : ∑ i : Fin 4, signVecOfBool (fun i : Fin 4 ↦ decide (i.val = 0)) i = -2 := by
    simp [Fin.sum_univ_four, signVecOfBool_apply]
    norm_num
  rw [hsum]
  norm_num

/-- Concrete witness on $\mathrm{Fin}\,6$ for disjoint union invariance: two disjoint $3$-element
blocks each have relative discrepancy $1 / 6$, and their union $\mathrm{Fin}\,6$ satisfies
relative discrepancy $0 \le 1 / 6$. -/
theorem relColorDiscrepancy_fin6_disjoint_union :
    let f : Fin 6 → Bool := fun i ↦ decide (i.val % 2 = 0)
    let A : Finset (Fin 6) := {0, 1, 2}
    let B : Finset (Fin 6) := {3, 4, 5}
    Disjoint A B ∧
      relColorDiscrepancy f A = 1 / 6 ∧
      relColorDiscrepancy f B = 1 / 6 ∧
      relColorDiscrepancy f (A ∪ B) = 0 := by
  intro f A B
  have hdisj : Disjoint A B := by decide
  have hA : relColorDiscrepancy f A = 1 / 6 := by
    rw [relColorDiscrepancy_bool_eq_half_abs_sum_div]
    have hsum : ∑ x ∈ A, signVecOfBool f x = 1 := by
      simp [A, f, signVecOfBool_apply]
    have hcard : A.card = 3 := by decide
    rw [hsum, hcard]
    norm_num
  have hB : relColorDiscrepancy f B = 1 / 6 := by
    rw [relColorDiscrepancy_bool_eq_half_abs_sum_div]
    have hsum : ∑ x ∈ B, signVecOfBool f x = -1 := by
      simp [B, f, signVecOfBool_apply]
    have hcard : B.card = 3 := by decide
    rw [hsum, hcard]
    norm_num
  have hAB : relColorDiscrepancy f (A ∪ B) = 0 := by
    have huniv : A ∪ B = Finset.univ := by decide
    rw [huniv, relColorDiscrepancy_bool_eq_half_abs_sum_div]
    have hsum : ∑ x : Fin 6, signVecOfBool f x = 0 := by
      simp [Fin.sum_univ_six, f, signVecOfBool_apply]
    rw [hsum]
    norm_num
  exact ⟨hdisj, hA, hB, hAB⟩

/-- Concrete witness on $\mathrm{Fin}\,6$ for subset perturbation: on $B = \{0, 1, 2, 3\}$ the
coloring is balanced (relative discrepancy $0$), while on $\mathrm{Fin}\,6$ its relative
discrepancy is $1 / 6 \le 0 + |A \setminus B| / |A| = 1 / 3$. -/
theorem relColorDiscrepancy_fin6_subset_perturbation :
    let f : Fin 6 → Bool := fun i ↦ decide (i.val % 2 = 0 ∨ 4 ≤ i.val)
    let B : Finset (Fin 6) := {0, 1, 2, 3}
    B ⊆ Finset.univ ∧
      relColorDiscrepancy f B = 0 ∧
      relColorDiscrepancy f Finset.univ = 1 / 6 ∧
      ((Finset.univ \ B).card : ℝ) / ((Finset.univ : Finset (Fin 6)).card : ℝ) = 1 / 3 := by
  intro f B
  have hB : relColorDiscrepancy f B = 0 := by
    rw [relColorDiscrepancy_bool_eq_half_abs_sum_div]
    have hsum : ∑ x ∈ B, signVecOfBool f x = 0 := by
      simp [B, f, signVecOfBool_apply]
    rw [hsum]
    norm_num
  have hU : relColorDiscrepancy f Finset.univ = 1 / 6 := by
    rw [relColorDiscrepancy_bool_eq_half_abs_sum_div]
    have hsum : ∑ x : Fin 6, signVecOfBool f x = 2 := by
      simp [Fin.sum_univ_six, f, signVecOfBool_apply]
      norm_num
    rw [hsum]
    norm_num
  have hdiff :
      ((Finset.univ \ B).card : ℝ) / ((Finset.univ : Finset (Fin 6)).card : ℝ) = 1 / 3 := by
    have hcard : (Finset.univ \ B).card = 2 := by decide
    rw [hcard]
    norm_num
  exact ⟨Finset.subset_univ B, hB, hU, hdiff⟩

end Witnesses

end Discrepancy
