/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.QtCatalan.Defs
public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Matrix.Basic

/-!
# The Garsia–Haglund $q,t$-Symmetry Theorem

States the Garsia–Haglund and Haiman $q,t$-symmetry pillar for the universal combinatorial
$q,t$-Catalan polynomial `Combinatorics.qtCatalanPoly`, derives commutative-semiring evaluation
symmetry and joint `(area, bounce)` and marginal fiber equidistribution corollaries, and provides
standard-axiom sharpness witnesses showing that `area` and `bounce` do not coincide pointwise and
that `[CommSemiring R]` in `qtCatalan_symm` cannot be weakened to `[Semiring R]`.

## Main declarations

- `Combinatorics.exists_gridDyckPath_area_ne_bounce`: unmarked theorem under standard Lean axioms
  showing that `area` and `bounce` differ pointwise on `GridDyckPath 2`.
- `Combinatorics.exists_semiring_qtCatalan_three_ne_symm`: unmarked sharpness theorem under
  standard Lean axioms constructing `2 × 2` matrices over `ℕ` with
  `qtCatalan 3 q t ≠ qtCatalan 3 t q`, demonstrating that commutativity is essential for `n ≥ 3`.
- `Combinatorics.garsiaHaglund_qtCatalanPoly_symm`: canonical `megatheorem` asserting
  `MvPolynomial.rename (Equiv.swap 0 1) (qtCatalanPoly n) = qtCatalanPoly n` for all `n : ℕ`
  (Haiman 2001/2002; Garsia–Haglund 2002).
- `Combinatorics.card_filter_gridDyckPath_area_bounce_symm`,
  `Combinatorics.card_gridDyckPath_area_bounce_symm`: `@[megatheorem_corollary]` joint
  `(area, bounce)` fiber cardinality symmetry on `GridDyckPath n`.
- `Combinatorics.qtCatalan_symm`: `@[megatheorem_corollary]` evaluation symmetry
  `qtCatalan n q t = qtCatalan n t q` over any commutative semiring `R`.
- `Combinatorics.card_gridDyckPath_area_eq_card_bounce`: `@[megatheorem_corollary]` marginal
  equidistribution of `area` and `bounce` on `GridDyckPath n`.
-/

@[expose] public section

namespace Combinatorics

/-! ### Standard-axiom non-triviality and hypothesis-sharpness witnesses -/

section StandardAxiomsSharpness

/-- Even at `n = 2` (where `qtCatalan 2 q t = q + t` is symmetric), `area` and `bounce` do not
coincide pointwise on `GridDyckPath 2`. -/
theorem exists_gridDyckPath_area_ne_bounce :
    ∃ D : GridDyckPath 2, D.area ≠ D.bounce := by
  by_contra! h
  have h0 := qtCatalan_two (2 : ℕ) 0
  have h2 := qtCatalan_two (2 : ℕ) 2
  have hfib := qtCatalan_eq_sum_fiber 2 (2 : ℕ) 0
  have hfib2 := qtCatalan_eq_sum_fiber 2 (2 : ℕ) 2
  have hdiag : ∀ a b : ℕ, a ≠ b →
      (Finset.univ.filter fun D : GridDyckPath 2 ↦ D.area = a ∧ D.bounce = b).card = 0 := by
    intro a b hab
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro D _ ⟨rfl, rfl⟩
    exact hab (h D)
  have heval0 : qtCatalan 2 (2 : ℕ) 0 =
      (Finset.univ.filter fun D : GridDyckPath 2 ↦ D.area = 0 ∧ D.bounce = 0).card := by
    rw [hfib]
    have hsum : ∀ a ∈ Finset.range 5,
        ∑ b ∈ Finset.range 5,
          (Finset.univ.filter fun D : GridDyckPath 2 ↦ D.area = a ∧ D.bounce = b).card •
            ((2 : ℕ) ^ a * 0 ^ b) =
        if a = 0 then
          (Finset.univ.filter fun D : GridDyckPath 2 ↦ D.area = 0 ∧ D.bounce = 0).card
        else 0 := by
      intro a ha
      rw [Finset.sum_eq_single a]
      · split_ifs with ha0
        · subst ha0; simp
        · simp [zero_pow ha0]
      · intro b _ hba
        rw [hdiag a b hba.symm, zero_smul]
      · intro ha'; exact absurd ha ha'
    rw [Finset.sum_congr rfl hsum]
    simp
  have hcard_le :
      (Finset.univ.filter fun D : GridDyckPath 2 ↦ D.area = 0 ∧ D.bounce = 0).card ≤ 2 := by
    calc
      (Finset.univ.filter fun D : GridDyckPath 2 ↦ D.area = 0 ∧ D.bounce = 0).card
        ≤ (Finset.univ : Finset (GridDyckPath 2)).card := Finset.card_filter_le _ _
      _ = Fintype.card (GridDyckPath 2) := Finset.card_univ
      _ = 2 := by rw [card_gridDyckPath, catalan_two]
  have hcard_eq :
      (Finset.univ.filter fun D : GridDyckPath 2 ↦ D.area = 0 ∧ D.bounce = 0).card = 2 := by
    omega
  have hall0 : ∀ D : GridDyckPath 2, D.area = 0 ∧ D.bounce = 0 := by
    have heq : Finset.univ.filter (fun D : GridDyckPath 2 ↦ D.area = 0 ∧ D.bounce = 0) =
        Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      rw [Finset.card_univ, card_gridDyckPath, catalan_two, hcard_eq]
    intro D
    have hmem : D ∈ Finset.univ.filter (fun D : GridDyckPath 2 ↦ D.area = 0 ∧ D.bounce = 0) := by
      rw [heq]; exact Finset.mem_univ D
    exact (Finset.mem_filter.mp hmem).2
  have heval2 : qtCatalan 2 (2 : ℕ) 2 = 2 := by
    rw [hfib2]
    have honly0 : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5, (a, b) ≠ (0, 0) →
        (Finset.univ.filter fun D : GridDyckPath 2 ↦ D.area = a ∧ D.bounce = b).card = 0 := by
      intro a _ b _ hab
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro D _ ⟨rfl, rfl⟩
      exact hab (Prod.ext (hall0 D).1 (hall0 D).2)
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [hcard_eq]
      · intro b hb hb0
        rw [honly0 0 (by simp) b hb (by simp [hb0]), zero_smul]
      · simp
    · intro a ha ha0
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [honly0 a ha b hb (by simp [ha0]), zero_smul]
    · simp
  omega

/-- Sharpness of `[CommSemiring R]` in `qtCatalan_symm`: in the noncommutative semiring
`Matrix (Fin 2) (Fin 2) ℕ`, there exist matrices `q, t` with `qtCatalan 3 q t ≠ qtCatalan 3 t q`. -/
theorem exists_semiring_qtCatalan_three_ne_symm :
    ∃ q t : Matrix (Fin 2) (Fin 2) ℕ, qtCatalan 3 q t ≠ qtCatalan 3 t q := by
  let q : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let t : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  refine ⟨q, t, fun h ↦ ?_⟩
  rw [qtCatalan_three, qtCatalan_three] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ ↦ M 0 0) h
  revert h00
  decide

end StandardAxiomsSharpness

/-! ### The Garsia–Haglund $q,t$-symmetry megatheorem and corollaries -/

section GarsiaHaglundPillar

/-- **Garsia–Haglund and Haiman $q,t$-Symmetry Theorem** (Haiman, 2001, *J. Amer. Math. Soc.* 14,
941–1006; Garsia–Haglund, 2002, *Discrete Math.* 256, 677–717): for every `n : ℕ`, the
combinatorial $q,t$-Catalan polynomial `qtCatalanPoly n ∈ MvPolynomial (Fin 2) ℤ` is invariant
under swapping the variables `X 0` (`area`) and `X 1` (`bounce`). -/
megatheorem garsiaHaglund_qtCatalanPoly_symm (n : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (qtCatalanPoly n) = qtCatalanPoly n

/-- Joint `(area, bounce)` Finset-filter cardinality symmetry on `GridDyckPath n`: the number of
grid Dyck paths of semilength `n` with `(area, bounce) = (a, b)` equals the number with
`(area, bounce) = (b, a)`. -/
@[megatheorem_corollary]
theorem card_filter_gridDyckPath_area_bounce_symm (n a b : ℕ) :
    (Finset.univ.filter fun D : GridDyckPath n ↦ D.area = a ∧ D.bounce = b).card =
      (Finset.univ.filter fun D : GridDyckPath n ↦ D.area = b ∧ D.bounce = a).card := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  let d' : Fin 2 →₀ ℕ := Finsupp.single 0 b + Finsupp.single 1 a
  have hmap : Finsupp.mapDomain σ d' = d := by
    simp [σ, d, d', Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_comm]
  have hsymm := congrArg (fun p ↦ p.coeff d) (garsiaHaglund_qtCatalanPoly_symm n)
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain σ σ.injective, hmap,
    coeff_qtCatalanPoly, coeff_qtCatalanPoly] at hsymm
  have hd : d 0 = a ∧ d 1 = b := by simp [d]
  have hd' : d' 0 = b ∧ d' 1 = a := by simp [d']
  rw [hd.1, hd.2, hd'.1, hd'.2] at hsymm
  exact Int.ofNat.inj hsymm.symm

/-- Joint `(area, bounce)` fiber cardinality symmetry on `GridDyckPath n`. -/
@[megatheorem_corollary]
theorem card_gridDyckPath_area_bounce_symm (n a b : ℕ) :
    Fintype.card {D : GridDyckPath n // D.area = a ∧ D.bounce = b} =
      Fintype.card {D : GridDyckPath n // D.area = b ∧ D.bounce = a} := by
  simp only [Fintype.card_subtype, card_filter_gridDyckPath_area_bounce_symm]

/-- Evaluation symmetry of the combinatorial $q,t$-Catalan polynomial over any commutative
semiring `R`: `qtCatalan n q t = qtCatalan n t q`. -/
@[megatheorem_corollary]
theorem qtCatalan_symm {R : Type*} [CommSemiring R] (n : ℕ) (q t : R) :
    qtCatalan n q t = qtCatalan n t q := by
  rw [qtCatalan_eq_sum_fiber n q t, qtCatalan_eq_sum_fiber n t q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [card_filter_gridDyckPath_area_bounce_symm n a b, mul_comm (q ^ a) (t ^ b)]

/-- Marginal equidistribution of `area` and `bounce` on `GridDyckPath n`: for every `n, k : ℕ`,
the number of semilength-`n` grid Dyck paths with `area = k` equals the number with
`bounce = k`. -/
@[megatheorem_corollary]
theorem card_gridDyckPath_area_eq_card_bounce (n k : ℕ) :
    Fintype.card {D : GridDyckPath n // D.area = k} =
      Fintype.card {D : GridDyckPath n // D.bounce = k} := by
  simp only [Fintype.card_subtype]
  have hpartA : (Finset.univ.filter fun D : GridDyckPath n ↦ D.area = k).card =
      ∑ b ∈ Finset.range (n * n + 1),
        (Finset.univ.filter fun D : GridDyckPath n ↦ D.area = k ∧ D.bounce = b).card := by
    have hmaps : ∀ D ∈ Finset.univ.filter (fun D : GridDyckPath n ↦ D.area = k),
        D.bounce ∈ Finset.range (n * n + 1) := fun D _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le D.bounce_le_mul_self)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card ?_
    ext D; simp
  have hpartB : (Finset.univ.filter fun D : GridDyckPath n ↦ D.bounce = k).card =
      ∑ b ∈ Finset.range (n * n + 1),
        (Finset.univ.filter fun D : GridDyckPath n ↦ D.area = b ∧ D.bounce = k).card := by
    have hmaps : ∀ D ∈ Finset.univ.filter (fun D : GridDyckPath n ↦ D.bounce = k),
        D.area ∈ Finset.range (n * n + 1) := fun D _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le D.area_le_mul_self)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card ?_
    ext D; simp [and_comm]
  rw [hpartA, hpartB]
  exact Finset.sum_congr rfl fun b _ ↦ card_filter_gridDyckPath_area_bounce_symm n k b

end GarsiaHaglundPillar

end Combinatorics
