/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.SetFamily.SubspaceExtremal
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-Intersecting Families of Projective Lines in PG(3, q)

This module develops enumeration bounds and structural case decompositions for families of
$2$-dimensional subspaces (projective lines) in a $4$-dimensional left vector space $U$ over a
finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, proved unconditionally under
standard Lean axioms:

1. **Incidence counts for single, paired, and tripled lines**:
   - Exact count $q^3 + 2q^2 + q + 1$ of lines meeting a fixed line $B$
     (`PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_eq`).
   - Exact count $(q + 1)^2$ of lines meeting two disjoint lines $B_1, B_2$ via the projective
     grid bijection
     (`PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_pair_of_disjoint`).
   - Incidence dichotomy $B_1 \sqcap B_2 \le A \lor A \le B_1 \sqcup B_2$ for lines meeting two
     distinct intersecting lines $B_1, B_2$
     (`PaperLib.Combinatorics.SetFamily.le_or_le_sup_of_not_disjoint_pair_of_not_disjoint`),
     and the bound $\le 2q^2 + q$ when additionally avoiding a third plane $H' \ne B_1 \sqcup B_2$
     (`PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_pair_of_not_disjoint_not_le`).
   - Triple-incidence bounds $\le q + 1$ for three pairwise disjoint lines and $\le 2q + 1$ for
     two disjoint lines together with a third line meeting one of them
     (`PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_triple_of_pairwise_disjoint`,
     `natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint`).
2. **Grid intersecting families and cross-intersecting families of lines**:
   - Any pairwise intersecting family of lines in the $(q+1) \times (q+1)$ grid of two skew lines
     has cardinality at most $q + 1$
     (`PaperLib.Combinatorics.SetFamily.natCard_intersecting_lines_in_grid_le`).
   - A system of $q + 1$ cross-intersecting families of lines with at least two nonempty families
     has total cardinality at most $q^3 + 2q^2 + 2q + 1$
     (`PaperLib.Combinatorics.SetFamily.sum_natCard_crossIntersecting_lines_le`).
   - Refined five-case structural classification for $q + 1$ cross-intersecting families avoiding a
     fixed plane $H'$
     (`PaperLib.Combinatorics.SetFamily.crossIntersecting_lines_avoiding_plane_cases`), and a
     four-case union-cardinality decomposition for arbitrary indexed cross-intersecting families
     (`PaperLib.Combinatorics.SetFamily.crossIntersecting_lines_union_cases`).

## Main results

- `PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_eq`
- `PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_pair_of_disjoint`
- `PaperLib.Combinatorics.SetFamily.le_or_le_sup_of_not_disjoint_pair_of_not_disjoint`
- `PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_pair_of_not_disjoint_not_le`
- `PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_triple_of_pairwise_disjoint`
- `PaperLib.Combinatorics.SetFamily.natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint`
- `PaperLib.Combinatorics.SetFamily.natCard_intersecting_lines_in_grid_le`
- `PaperLib.Combinatorics.SetFamily.sum_natCard_crossIntersecting_lines_le`
- `PaperLib.Combinatorics.SetFamily.crossIntersecting_lines_avoiding_plane_cases`
- `PaperLib.Combinatorics.SetFamily.crossIntersecting_lines_union_cases`

## References

- A. Blokhuis, A. E. Brouwer, and T. Szőnyi, *On the chromatic number of $q$-Kneser graphs*,
  Des. Codes Cryptogr. 65 (2012), no. 3, 187–197, Section 6, doi:10.1007/s10623-011-9513-1.
-/

public section

namespace PaperLib.Combinatorics.SetFamily

variable {F U : Type*} [DivisionRing F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-! ### Private dimension, Gaussian binomial, and set-cardinality helpers -/

private theorem qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private theorem qBinom_three_one (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private theorem qBinom_three_two (q : ℕ) : qBinom q 3 2 = q ^ 2 + q + 1 := by
  have h := qBinom_symm q (n := 3) (k := 1) (by omega)
  simpa [qBinom_three_one] using h

private theorem qBinom_four_two (q : ℕ) :
    qBinom q 4 2 = q ^ 4 + q ^ 3 + 2 * q ^ 2 + q + 1 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, qBinom_succ_succ,
    qBinom_three_two, qBinom_three_one]
  ring

private theorem two_le_natCard_divisionRing [Finite F] : 2 ≤ Nat.card F := by
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  omega

private theorem finite_submodule [Finite F] : Finite (Submodule F U) := by
  have : Finite U := Module.finite_of_finite F
  exact Finite.of_injective (fun W : Submodule F U ↦ (W : Set U)) SetLike.coe_injective

omit [FiniteDimensional F U] in
private theorem natCard_set_eq_ncard (s : Set (Submodule F U)) :
    Nat.card s = s.ncard :=
  Nat.card_coe_set_eq s

private theorem natCard_subset_le [Finite F] {s t : Set (Submodule F U)} (hst : s ⊆ t) :
    Nat.card s ≤ Nat.card t := by
  have : Finite (Submodule F U) := finite_submodule
  rw [natCard_set_eq_ncard, natCard_set_eq_ncard]
  exact Set.ncard_le_ncard hst (Set.toFinite t)

private theorem natCard_le_of_forall_le [Finite F] {s : Set (Submodule F U)}
    {p : Submodule F U → Prop} {n : ℕ}
    (hn : Nat.card {A : Submodule F U // p A} ≤ n) (h : ∀ A ∈ s, p A) :
    Nat.card s ≤ n :=
  (natCard_subset_le (t := {A : Submodule F U | p A}) h).trans hn

private theorem natCard_union_add_inter [Finite F] (s t : Set (Submodule F U)) :
    Nat.card (s ∪ t : Set (Submodule F U)) + Nat.card (s ∩ t : Set (Submodule F U)) =
      Nat.card s + Nat.card t := by
  have : Finite (Submodule F U) := finite_submodule
  simp only [natCard_set_eq_ncard]
  exact Set.ncard_union_add_ncard_inter s t (Set.toFinite s) (Set.toFinite t)

omit [FiniteDimensional F U] in
private theorem natCard_pair_le (x y : Submodule F U) :
    Nat.card ({x, y} : Set (Submodule F U)) ≤ 2 := by
  rw [natCard_set_eq_ncard]
  exact (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])

private theorem natCard_le_one_of_subsingleton [Finite F] {s : Set (Submodule F U)}
    (hs : s.Subsingleton) : Nat.card s ≤ 1 := by
  have : Finite (Submodule F U) := finite_submodule
  rw [natCard_set_eq_ncard]
  exact Set.ncard_le_one_iff_subsingleton.mpr hs

private theorem exists_third_of_two_lt_natCard [Finite F] {s : Set (Submodule F U)}
    {x y : Submodule F U} (h : ¬ Nat.card s ≤ 2) : ∃ z ∈ s, z ≠ x ∧ z ≠ y := by
  by_contra hno
  push Not at hno
  have hsub : s ⊆ ({x, y} : Set (Submodule F U)) := fun z hz ↦
    if hx : z = x then Or.inl hx else Or.inr (hno z hz hx)
  exact h ((natCard_subset_le hsub).trans (natCard_pair_le x y))

private theorem natCard_le_of_subset_compl_singleton [Finite F]
    {s t : Set (Submodule F U)} {x : Submodule F U}
    (hst : s ⊆ t) (hxt : x ∈ t) (hxs : x ∉ s) :
    Nat.card s + 1 ≤ Nat.card t := by
  have : Finite (Submodule F U) := finite_submodule
  have hle := Set.ncard_le_ncard (Set.insert_subset hxt hst) (Set.toFinite t)
  rw [Set.ncard_insert_of_notMem hxs (Set.toFinite s)] at hle
  simpa only [natCard_set_eq_ncard] using hle

private theorem natCard_le_of_inj_points [Finite F] {α : Type*} {B : Submodule F U}
    (hB : Module.finrank F B = 2)
    (f : α → {P : Submodule F U // P ≤ B ∧ Module.finrank F P = 1})
    (hfinj : Function.Injective f) :
    Nat.card α ≤ Nat.card F + 1 := by
  have : Finite (Submodule F U) := finite_submodule
  calc
    Nat.card α ≤ Nat.card {P : Submodule F U // P ≤ B ∧ Module.finrank F P = 1} :=
      Nat.card_le_card_of_injective f hfinj
    _ = Nat.card F + 1 := by
      rw [Submodule.natCard_le_and_finrank_eq B 1, hB, qBinom_two_one]

private theorem finrank_pos_of_not_disjoint {A B : Submodule F U} (h : ¬ Disjoint A B) :
    0 < Module.finrank F ↥(A ⊓ B) := by
  by_contra h0
  exact h (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)))

omit [FiniteDimensional F U] in
private theorem not_disjoint_of_finrank_pos {A B : Submodule F U}
    (h : 0 < Module.finrank F ↥(A ⊓ B)) : ¬ Disjoint A B := by
  intro hd
  have h0 : Module.finrank F ↥(A ⊓ B) = 0 := by rw [hd.eq_bot]; simp
  omega

private theorem finrank_inf_eq_one_of_ne {A B : Submodule F U}
    (hA : Module.finrank F A = 2) (hB : Module.finrank F B = 2)
    (hne : A ≠ B) (hnd : ¬ Disjoint A B) :
    Module.finrank F ↥(A ⊓ B) = 1 := by
  have hpos := finrank_pos_of_not_disjoint hnd
  have hle : Module.finrank F ↥(A ⊓ B) ≤ 2 := by
    have := Submodule.finrank_mono (inf_le_left : A ⊓ B ≤ A)
    omega
  by_contra h1
  have h1' : A ⊓ B = A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  have h2' : A ⊓ B = B := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  exact hne (h1'.symm.trans h2')

private theorem finrank_sup_eq_three_of_ne {A B : Submodule F U}
    (hA : Module.finrank F A = 2) (hB : Module.finrank F B = 2)
    (hne : A ≠ B) (hnd : ¬ Disjoint A B) :
    Module.finrank F ↥(A ⊔ B) = 3 := by
  have hinf := finrank_inf_eq_one_of_ne hA hB hne hnd
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

private theorem sup_eq_top_of_disjoint (hU : Module.finrank F U = 4)
    {B₁ B₂ : Submodule F U} (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2)
    (hdisj : Disjoint B₁ B₂) : B₁ ⊔ B₂ = ⊤ := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B₁ B₂
  have hinf : Module.finrank F ↥(B₁ ⊓ B₂) = 0 := by rw [hdisj.eq_bot]; simp
  exact Submodule.eq_top_of_finrank_eq (by omega)

private theorem finrank_inf_hyperplanes (hU : Module.finrank F U = 4)
    {H₁ H₂ : Submodule F U} (hH₁ : Module.finrank F H₁ = 3) (hH₂ : Module.finrank F H₂ = 3)
    (hne : H₁ ≠ H₂) : Module.finrank F ↥(H₁ ⊓ H₂) = 2 := by
  have hle : Module.finrank F ↥(H₁ ⊔ H₂) ≤ 4 := by
    simpa [hU] using Submodule.finrank_le (H₁ ⊔ H₂)
  have hge : 3 ≤ Module.finrank F ↥(H₁ ⊔ H₂) := by
    have := Submodule.finrank_mono (le_sup_left : H₁ ≤ H₁ ⊔ H₂)
    omega
  have hsup : Module.finrank F ↥(H₁ ⊔ H₂) = 4 := by
    by_contra h4
    have e1 : H₁ = H₁ ⊔ H₂ := Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
    have e2 : H₂ = H₁ ⊔ H₂ := Submodule.eq_of_le_of_finrank_eq le_sup_right (by omega)
    exact hne (e1.trans e2.symm)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
  omega

private theorem grid_inf_finrank_one {B₁ B₂ A : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hdisj : Disjoint B₁ B₂)
    (hA : Module.finrank F A = 2) (hA₁ : ¬ Disjoint A B₁) (hA₂ : ¬ Disjoint A B₂) :
    Module.finrank F ↥(A ⊓ B₁) = 1 := by
  have hne : A ≠ B₁ := by rintro rfl; exact hA₂ hdisj
  exact finrank_inf_eq_one_of_ne hA hB₁ hne hA₁

private theorem grid_sup_inf_eq_self {B₁ B₂ A : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2) (hdisj : Disjoint B₁ B₂)
    (hA : Module.finrank F A = 2) (hA₁ : ¬ Disjoint A B₁) (hA₂ : ¬ Disjoint A B₂) :
    (A ⊓ B₁) ⊔ (A ⊓ B₂) = A := by
  have h1 := grid_inf_finrank_one hB₁ hdisj hA hA₁ hA₂
  have h2 := grid_inf_finrank_one hB₂ hdisj.symm hA hA₂ hA₁
  have hdisj' : Disjoint (A ⊓ B₁) (A ⊓ B₂) := hdisj.mono inf_le_right inf_le_right
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B₁) (A ⊓ B₂)
  have hinf0 : Module.finrank F ↥((A ⊓ B₁) ⊓ (A ⊓ B₂)) = 0 := by rw [hdisj'.eq_bot]; simp
  exact Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) (by omega)

private theorem sup_eq_of_distinct_points {B P Q : Submodule F U}
    (hB : Module.finrank F B = 2) (hPB : P ≤ B) (hQB : Q ≤ B)
    (hP : Module.finrank F P = 1) (hQ : Module.finrank F Q = 1) (hne : P ≠ Q) :
    P ⊔ Q = B := by
  have h0 : Module.finrank F ↥(P ⊓ Q) = 0 := by
    by_contra hne0
    have hle1 : Module.finrank F ↥(P ⊓ Q) ≤ 1 := by
      have := Submodule.finrank_mono (inf_le_left : P ⊓ Q ≤ P)
      omega
    have e1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : P ⊓ Q ≤ P) (by omega)
    have e2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : P ⊓ Q ≤ Q) (by omega)
    exact hne (e1.symm.trans e2)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P Q
  exact Submodule.eq_of_le_of_finrank_eq (sup_le hPB hQB) (by omega)

private theorem natCard_lines_through_point_eq [Finite F]
    (hU : Module.finrank F U = 4) {P : Submodule F U} (hP : Module.finrank F P = 1) :
    Nat.card {A : Submodule F U | Module.finrank F A = 2 ∧ P ≤ A} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  have h := Submodule.natCard_le_and_le_and_finrank_eq (u := P) (a := (⊤ : Submodule F U))
    le_top 1
  have heq :
      {A : Submodule F U | Module.finrank F A = 2 ∧ P ≤ A} ≃
        {A : Submodule F U // P ≤ A ∧ A ≤ ⊤ ∧ Module.finrank F A = Module.finrank F P + 1} :=
    { toFun := fun ⟨A, hA, hPA⟩ ↦ ⟨A, hPA, le_top, by omega⟩
      invFun := fun ⟨A, hPA, _, hA⟩ ↦ ⟨A, by omega, hPA⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, h, finrank_top, hU, hP, show (4 : ℕ) - 1 = 3 from rfl, qBinom_three_one]

private theorem natCard_lines_in_plane_eq [Finite F]
    {H : Submodule F U} (hH : Module.finrank F H = 3) :
    Nat.card {A : Submodule F U | Module.finrank F A = 2 ∧ A ≤ H} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  have h := Submodule.natCard_le_and_finrank_eq H 2
  have heq :
      {A : Submodule F U | Module.finrank F A = 2 ∧ A ≤ H} ≃
        {A : Submodule F U // A ≤ H ∧ Module.finrank F A = 2} :=
    { toFun := fun ⟨A, hA, hAH⟩ ↦ ⟨A, hAH, hA⟩
      invFun := fun ⟨A, hAH, hA⟩ ↦ ⟨A, hA, hAH⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, h, hH, qBinom_three_two]

private theorem natCard_lines_point_or_plane_eq [Finite F]
    (hU : Module.finrank F U = 4) {P H : Submodule F U}
    (hPH : P ≤ H) (hP : Module.finrank F P = 1) (hH : Module.finrank F H = 3) :
    Nat.card {A : Submodule F U | Module.finrank F A = 2 ∧ (P ≤ A ∨ A ≤ H)} =
      2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  set S₁ : Set (Submodule F U) := {A | Module.finrank F A = 2 ∧ P ≤ A}
  set S₂ : Set (Submodule F U) := {A | Module.finrank F A = 2 ∧ A ≤ H}
  have hunion : {A : Submodule F U | Module.finrank F A = 2 ∧ (P ≤ A ∨ A ≤ H)} = S₁ ∪ S₂ := by
    ext A; simp [S₁, S₂, and_or_left]
  have hS₁ : Nat.card S₁ = Nat.card F ^ 2 + Nat.card F + 1 :=
    natCard_lines_through_point_eq hU hP
  have hS₂ : Nat.card S₂ = Nat.card F ^ 2 + Nat.card F + 1 :=
    natCard_lines_in_plane_eq hH
  have hInter : Nat.card (S₁ ∩ S₂ : Set (Submodule F U)) = Nat.card F + 1 := by
    have h := Submodule.natCard_le_and_le_and_finrank_eq hPH 1
    have heq :
        (S₁ ∩ S₂ : Set (Submodule F U)) ≃
          {A : Submodule F U // P ≤ A ∧ A ≤ H ∧ Module.finrank F A = Module.finrank F P + 1} :=
      { toFun := fun ⟨A, ⟨hA, hPA⟩, ⟨_, hAH⟩⟩ ↦ ⟨A, hPA, hAH, by omega⟩
        invFun := fun ⟨A, hPA, hAH, hA⟩ ↦ ⟨A, ⟨by omega, hPA⟩, ⟨by omega, hAH⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, h, hH, hP, show (3 : ℕ) - 1 = 2 from rfl, qBinom_two_one]
  have hinc := natCard_union_add_inter S₁ S₂
  rw [hS₁, hS₂, hInter] at hinc
  rw [hunion]
  omega

/-! ### Incidence counts for single, paired, and tripled lines -/

/-- In a $4$-dimensional left vector space $U$ over a finite division ring $F$ of cardinality $q$,
the number of $2$-dimensional subspaces meeting a fixed $2$-dimensional subspace $B$ non-trivially
is $q^3 + 2q^2 + q + 1$. -/
theorem natCard_lines_not_disjoint_eq [Finite F]
    (hU : Module.finrank F U = 4) {B : Submodule F U} (hB : Module.finrank F B = 2) :
    Nat.card {A : Submodule F U // Module.finrank F A = 2 ∧ ¬ Disjoint A B} =
      Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  set S_nd : Set (Submodule F U) := {A | Module.finrank F A = 2 ∧ ¬ Disjoint A B}
  set S_d : Set (Submodule F U) := {A | Module.finrank F A = 2 ∧ Disjoint A B}
  have hunion : S_nd ∪ S_d = {A : Submodule F U | Module.finrank F A = 2} := by
    ext A; simp only [Set.mem_union, Set.mem_ofPred_eq, S_nd, S_d]; tauto
  have hinter : S_nd ∩ S_d = ∅ := by
    ext A; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      S_nd, S_d]; tauto
  have htot : Nat.card {A : Submodule F U | Module.finrank F A = 2} =
      Nat.card F ^ 4 + Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + Nat.card F + 1 := by
    have h := Submodule.natCard_finrank_eq (F := F) (V := U) 2
    rw [hU, qBinom_four_two] at h
    exact h
  have hdisj : Nat.card S_d = Nat.card F ^ 4 := by
    have h := Submodule.natCard_finrank_eq_add_and_inf_eq B (⊥ : Submodule F U) bot_le 2
    have heq :
        S_d ≃ {A : Submodule F U //
          Module.finrank F A = Module.finrank F (⊥ : Submodule F U) + 2 ∧ A ⊓ B = ⊥} :=
      { toFun := fun ⟨A, hA, hd⟩ ↦ ⟨A, by simpa using hA, hd.eq_bot⟩
        invFun := fun ⟨A, hA, hb⟩ ↦ ⟨A, by simpa using hA, disjoint_iff.mpr hb⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, h, hU, hB, finrank_bot]
    simp [qBinom_self]
  have hinc := natCard_union_add_inter S_nd S_d
  have hempty : Nat.card (∅ : Set (Submodule F U)) = 0 := Nat.card_of_isEmpty
  rw [hunion, hinter, hempty, add_zero, htot, hdisj] at hinc
  change Nat.card S_nd = _
  omega

/-- In any finite-dimensional left vector space $U$ over a finite division ring $F$ of
cardinality $q$, the number of $2$-dimensional subspaces meeting two disjoint $2$-dimensional
subspaces $B_1, B_2$ non-trivially is $(q + 1)^2$. -/
theorem natCard_lines_not_disjoint_pair_of_disjoint [Finite F]
    {B₁ B₂ : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2) (hdisj : Disjoint B₁ B₂) :
    Nat.card {A : Submodule F U // Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂} =
      (Nat.card F + 1) ^ 2 := by
  let e :
      {A : Submodule F U // Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂} ≃
        {P₁ : Submodule F U // P₁ ≤ B₁ ∧ Module.finrank F P₁ = 1} ×
        {P₂ : Submodule F U // P₂ ≤ B₂ ∧ Module.finrank F P₂ = 1} :=
    { toFun := fun ⟨A, hA, h1, h2⟩ ↦
        (⟨A ⊓ B₁, inf_le_right, grid_inf_finrank_one hB₁ hdisj hA h1 h2⟩,
         ⟨A ⊓ B₂, inf_le_right, grid_inf_finrank_one hB₂ hdisj.symm hA h2 h1⟩)
      invFun := fun ⟨⟨P₁, hP₁B, hP₁⟩, ⟨P₂, hP₂B, hP₂⟩⟩ ↦
        ⟨P₁ ⊔ P₂, by
          have hd : Disjoint P₁ P₂ := hdisj.mono hP₁B hP₂B
          have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
          have hinf0 : Module.finrank F ↥(P₁ ⊓ P₂) = 0 := by rw [hd.eq_bot]; simp
          refine ⟨by omega, ?_, ?_⟩
          · apply not_disjoint_of_finrank_pos
            have hle := Submodule.finrank_mono (le_inf (le_sup_left : P₁ ≤ P₁ ⊔ P₂) hP₁B)
            omega
          · apply not_disjoint_of_finrank_pos
            have hle := Submodule.finrank_mono (le_inf (le_sup_right : P₂ ≤ P₁ ⊔ P₂) hP₂B)
            omega⟩
      left_inv := fun ⟨A, hA, h1, h2⟩ ↦
        Subtype.ext (grid_sup_inf_eq_self hB₁ hB₂ hdisj hA h1 h2)
      right_inv := fun ⟨⟨P₁, hP₁B, _⟩, ⟨P₂, hP₂B, _⟩⟩ ↦ by
        have h1 : (P₁ ⊔ P₂) ⊓ B₁ = P₁ := by
          rw [sup_inf_assoc_of_le P₂ hP₁B, (hdisj.symm.mono_left hP₂B).eq_bot, sup_bot_eq]
        have h2 : (P₁ ⊔ P₂) ⊓ B₂ = P₂ := by
          rw [sup_comm, sup_inf_assoc_of_le P₁ hP₂B, (hdisj.mono_left hP₁B).eq_bot, sup_bot_eq]
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2) }
  rw [Nat.card_congr e, Nat.card_prod, Submodule.natCard_le_and_finrank_eq B₁ 1,
    Submodule.natCard_le_and_finrank_eq B₂ 1, hB₁, hB₂, qBinom_two_one]
  ring

/-- Over any division ring $F$, if $B_1, B_2$ are distinct intersecting $2$-dimensional subspaces
and a $2$-dimensional subspace $A$ meets both $B_1$ and $B_2$ non-trivially, then either $A$
contains the intersection point $B_1 \sqcap B_2$ or $A$ lies in the plane $B_1 \sqcup B_2$. -/
theorem le_or_le_sup_of_not_disjoint_pair_of_not_disjoint
    {B₁ B₂ A : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2)
    (hne : B₁ ≠ B₂) (hnd : ¬ Disjoint B₁ B₂)
    (hA : Module.finrank F A = 2) (hA₁ : ¬ Disjoint A B₁) (hA₂ : ¬ Disjoint A B₂) :
    B₁ ⊓ B₂ ≤ A ∨ A ≤ B₁ ⊔ B₂ := by
  by_cases hle : B₁ ⊓ B₂ ≤ A
  · exact Or.inl hle
  · right
    by_cases h1 : A = B₁
    · exact h1 ▸ le_sup_left
    by_cases h2 : A = B₂
    · exact h2 ▸ le_sup_right
    have hP := finrank_inf_eq_one_of_ne hB₁ hB₂ hne hnd
    have hQ₁ := finrank_inf_eq_one_of_ne hA hB₁ h1 hA₁
    have hQ₂ := finrank_inf_eq_one_of_ne hA hB₂ h2 hA₂
    have hinf_eq : (A ⊓ B₁) ⊓ (A ⊓ B₂) = A ⊓ (B₁ ⊓ B₂) := by
      rw [inf_assoc, inf_left_comm B₁ A B₂, ← inf_assoc, inf_idem]
    have hinf0 : Module.finrank F ↥((A ⊓ B₁) ⊓ (A ⊓ B₂)) = 0 := by
      rw [hinf_eq]
      have hle1 : Module.finrank F ↥(A ⊓ (B₁ ⊓ B₂)) ≤ 1 := by
        have := Submodule.finrank_mono (inf_le_right : A ⊓ (B₁ ⊓ B₂) ≤ B₁ ⊓ B₂)
        omega
      by_contra hne0
      have heq := Submodule.eq_of_le_of_finrank_eq
        (inf_le_right : A ⊓ (B₁ ⊓ B₂) ≤ B₁ ⊓ B₂) (by omega)
      exact hle (heq ▸ inf_le_left)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B₁) (A ⊓ B₂)
    have hAeq : (A ⊓ B₁) ⊔ (A ⊓ B₂) = A :=
      Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) (by omega)
    rw [← hAeq]
    exact sup_le_sup inf_le_right inf_le_right

private theorem natCard_lines_not_disjoint_pair_of_not_disjoint_le [Finite F]
    (hU : Module.finrank F U = 4) {B₁ B₂ : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2)
    (hne : B₁ ≠ B₂) (hnd : ¬ Disjoint B₁ B₂) :
    Nat.card {A : Submodule F U |
        Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂} ≤
      2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have hP := finrank_inf_eq_one_of_ne hB₁ hB₂ hne hnd
  have hH := finrank_sup_eq_three_of_ne hB₁ hB₂ hne hnd
  calc
    Nat.card {A : Submodule F U | Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂}
        ≤ Nat.card {A : Submodule F U |
            Module.finrank F A = 2 ∧ (B₁ ⊓ B₂ ≤ A ∨ A ≤ B₁ ⊔ B₂)} :=
          natCard_subset_le fun A ⟨hA, hA₁, hA₂⟩ ↦
            ⟨hA, le_or_le_sup_of_not_disjoint_pair_of_not_disjoint hB₁ hB₂ hne hnd hA hA₁ hA₂⟩
    _ = 2 * Nat.card F ^ 2 + Nat.card F + 1 :=
          natCard_lines_point_or_plane_eq hU (inf_le_left.trans le_sup_left) hP hH

/-- In a $4$-dimensional left vector space $U$ over a finite division ring $F$ of cardinality $q$,
if $B_1, B_2$ are distinct intersecting $2$-dimensional subspaces and $H'$ is a $3$-dimensional
subspace distinct from $B_1 \sqcup B_2$, then at most $2q^2 + q$ two-dimensional subspaces avoid
$H'$ while meeting both $B_1$ and $B_2$. -/
theorem natCard_lines_not_disjoint_pair_of_not_disjoint_not_le [Finite F]
    (hU : Module.finrank F U = 4) {B₁ B₂ H' : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2)
    (hne : B₁ ≠ B₂) (hnd : ¬ Disjoint B₁ B₂)
    (hH' : Module.finrank F H' = 3) (hneH : B₁ ⊔ B₂ ≠ H') :
    Nat.card {A : Submodule F U //
        Module.finrank F A = 2 ∧ ¬ A ≤ H' ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂} ≤
      2 * Nat.card F ^ 2 + Nat.card F := by
  have hP := finrank_inf_eq_one_of_ne hB₁ hB₂ hne hnd
  have hH := finrank_sup_eq_three_of_ne hB₁ hB₂ hne hnd
  have hL := finrank_inf_hyperplanes hU hH hH' hneH
  set S : Set (Submodule F U) :=
    {A | Module.finrank F A = 2 ∧ ¬ A ≤ H' ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂}
  set T : Set (Submodule F U) :=
    {A | Module.finrank F A = 2 ∧ (B₁ ⊓ B₂ ≤ A ∨ A ≤ B₁ ⊔ B₂)}
  have hST : S ⊆ T := fun A ⟨hA, _, hA₁, hA₂⟩ ↦
    ⟨hA, le_or_le_sup_of_not_disjoint_pair_of_not_disjoint hB₁ hB₂ hne hnd hA hA₁ hA₂⟩
  have hle := natCard_le_of_subset_compl_singleton hST
    (⟨hL, Or.inr inf_le_left⟩ : (B₁ ⊔ B₂) ⊓ H' ∈ T)
    (fun h ↦ h.2.1 inf_le_right)
  have hT : Nat.card T = 2 * Nat.card F ^ 2 + Nat.card F + 1 :=
    natCard_lines_point_or_plane_eq hU (inf_le_left.trans le_sup_left) hP hH
  change Nat.card S ≤ _
  omega

/-- In a $4$-dimensional left vector space $U$ over a finite division ring $F$ of cardinality $q$,
at most $q + 1$ two-dimensional subspaces meet three pairwise disjoint $2$-dimensional subspaces
$B_1, B_2, B_3$. -/
theorem natCard_lines_not_disjoint_triple_of_pairwise_disjoint [Finite F]
    (hU : Module.finrank F U = 4) {B₁ B₂ B₃ : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2) (hB₃ : Module.finrank F B₃ = 2)
    (h12 : Disjoint B₁ B₂) (h13 : Disjoint B₁ B₃) (h23 : Disjoint B₂ B₃) :
    Nat.card {A : Submodule F U //
        Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂ ∧ ¬ Disjoint A B₃} ≤
      Nat.card F + 1 := by
  let f :
      {A : Submodule F U //
          Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂ ∧ ¬ Disjoint A B₃} →
        {P₁ : Submodule F U // P₁ ≤ B₁ ∧ Module.finrank F P₁ = 1} :=
    fun ⟨A, hA, hA₁, hA₂, _⟩ ↦
      ⟨A ⊓ B₁, inf_le_right, grid_inf_finrank_one hB₁ h12 hA hA₁ hA₂⟩
  refine natCard_le_of_inj_points hB₁ f ?_
  rintro ⟨A, hA, hA₁, hA₂, hA₃⟩ ⟨A', hA', hA'₁, hA'₂, hA'₃⟩ hfeq
  have hPeq : A ⊓ B₁ = A' ⊓ B₁ := congrArg Subtype.val hfeq
  set P₁ := A ⊓ B₁
  have hP₁B : P₁ ≤ B₁ := inf_le_right
  have hP₁ : Module.finrank F P₁ = 1 := grid_inf_finrank_one hB₁ h12 hA hA₁ hA₂
  have hH₂ : Module.finrank F ↥(P₁ ⊔ B₂) = 3 := by
    have hd : Disjoint P₁ B₂ := h12.mono_left hP₁B
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P₁ B₂
    have h0 : Module.finrank F ↥(P₁ ⊓ B₂) = 0 := by rw [hd.eq_bot]; simp
    omega
  have hH₃ : Module.finrank F ↥(P₁ ⊔ B₃) = 3 := by
    have hd : Disjoint P₁ B₃ := h13.mono_left hP₁B
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P₁ B₃
    have h0 : Module.finrank F ↥(P₁ ⊓ B₃) = 0 := by rw [hd.eq_bot]; simp
    omega
  have hHne : P₁ ⊔ B₂ ≠ P₁ ⊔ B₃ := by
    intro heq
    have htop : (⊤ : Submodule F U) ≤ P₁ ⊔ B₂ := by
      rw [← sup_eq_top_of_disjoint hU hB₂ hB₃ h23]
      exact sup_le le_sup_right (heq ▸ le_sup_right)
    have h4 := Submodule.finrank_mono htop
    rw [finrank_top, hU] at h4
    omega
  have hI := finrank_inf_hyperplanes hU hH₂ hH₃ hHne
  have hAle : A ≤ (P₁ ⊔ B₂) ⊓ (P₁ ⊔ B₃) := le_inf
    (by rw [← grid_sup_inf_eq_self hB₁ hB₂ h12 hA hA₁ hA₂]; exact sup_le_sup_left inf_le_right P₁)
    (by rw [← grid_sup_inf_eq_self hB₁ hB₃ h13 hA hA₁ hA₃]; exact sup_le_sup_left inf_le_right P₁)
  have hA'le : A' ≤ (P₁ ⊔ B₂) ⊓ (P₁ ⊔ B₃) := le_inf
    (by rw [← grid_sup_inf_eq_self hB₁ hB₂ h12 hA' hA'₁ hA'₂, ← hPeq]
        exact sup_le_sup_left inf_le_right P₁)
    (by rw [← grid_sup_inf_eq_self hB₁ hB₃ h13 hA' hA'₁ hA'₃, ← hPeq]
        exact sup_le_sup_left inf_le_right P₁)
  exact Subtype.ext ((Submodule.eq_of_le_of_finrank_eq hAle (by omega)).trans
    (Submodule.eq_of_le_of_finrank_eq hA'le (by omega)).symm)

/-- In a $4$-dimensional left vector space $U$ over a finite division ring $F$ of cardinality $q$,
if $B_1, B_2$ are disjoint $2$-dimensional subspaces and $B_3 \ne B_1$ is a $2$-dimensional
subspace meeting $B_1$, then at most $2q + 1$ two-dimensional subspaces meet all three of
$B_1, B_2, B_3$. -/
theorem natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint [Finite F]
    (hU : Module.finrank F U = 4) {B₁ B₂ B₃ : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2) (hB₃ : Module.finrank F B₃ = 2)
    (h12 : Disjoint B₁ B₂) (h13 : ¬ Disjoint B₁ B₃) (hne13 : B₁ ≠ B₃) :
    Nat.card {A : Submodule F U //
        Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂ ∧ ¬ Disjoint A B₃} ≤
      2 * Nat.card F + 1 := by
  have : Finite (Submodule F U) := finite_submodule
  set P₁ := B₁ ⊓ B₃
  set S₁ := B₁ ⊔ B₃
  set Q := B₂ ⊓ S₁
  have hP₁ : Module.finrank F P₁ = 1 := finrank_inf_eq_one_of_ne hB₁ hB₃ hne13 h13
  have hS₁ : Module.finrank F S₁ = 3 := finrank_sup_eq_three_of_ne hB₁ hB₃ hne13 h13
  have hB₂S₁_top : B₂ ⊔ S₁ = ⊤ := by
    rw [eq_top_iff, ← sup_eq_top_of_disjoint hU hB₁ hB₂ h12]
    exact sup_le (le_sup_left.trans le_sup_right) le_sup_left
  have hQ : Module.finrank F Q = 1 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B₂ S₁
    rw [hB₂S₁_top, finrank_top, hU] at hgrass
    change Module.finrank F ↥(B₂ ⊓ S₁) = 1
    omega
  set T₁ : Set (Submodule F U) := {A | Module.finrank F A = 2 ∧ P₁ ≤ A ∧ ¬ Disjoint A B₂}
  set T₂ : Set (Submodule F U) := {A | Module.finrank F A = 2 ∧ Q ≤ A ∧ A ≤ S₁}
  have hsub : {A : Submodule F U |
      Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂ ∧ ¬ Disjoint A B₃} ⊆
      T₁ ∪ T₂ := by
    rintro A ⟨hA, hA₁, hA₂, hA₃⟩
    rcases le_or_le_sup_of_not_disjoint_pair_of_not_disjoint
        hB₁ hB₃ hne13 h13 hA hA₁ hA₃ with hPA | hAS
    · exact Or.inl ⟨hA, hPA, hA₂⟩
    · right
      refine ⟨hA, ?_, hAS⟩
      have hle : A ⊓ B₂ ≤ Q := le_inf inf_le_right (inf_le_left.trans hAS)
      have hpos := finrank_pos_of_not_disjoint hA₂
      have hle1 := Submodule.finrank_mono hle
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)) ▸ inf_le_left
  have hT₁_le : Nat.card T₁ ≤ Nat.card F + 1 := by
    let g : T₁ → {P₂ : Submodule F U // P₂ ≤ B₂ ∧ Module.finrank F P₂ = 1} :=
      fun ⟨A, hA, hPA, hA₂⟩ ↦
        ⟨A ⊓ B₂, inf_le_right, by
          have hne : A ≠ B₂ := by
            intro hEq
            have hle : P₁ ≤ B₁ ⊓ B₂ := le_inf inf_le_left (hEq ▸ hPA)
            rw [h12.eq_bot] at hle
            have h0 : Module.finrank F P₁ = 0 := by rw [le_bot_iff.mp hle]; simp
            omega
          exact finrank_inf_eq_one_of_ne hA hB₂ hne hA₂⟩
    refine natCard_le_of_inj_points hB₂ g ?_
    rintro ⟨A, hA, hPA, hA₂⟩ ⟨A', hA', hPA', hA'₂⟩ hgeq
    have hQeq : A ⊓ B₂ = A' ⊓ B₂ := congrArg Subtype.val hgeq
    have hrec : ∀ {X : Submodule F U} (hX : Module.finrank F X = 2)
        (hPX : P₁ ≤ X) (hX₂ : ¬ Disjoint X B₂), P₁ ⊔ (X ⊓ B₂) = X := fun {X} hX hPX hX₂ ↦ by
      have hd : Disjoint P₁ (X ⊓ B₂) := h12.mono inf_le_left inf_le_right
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P₁ (X ⊓ B₂)
      have h0 : Module.finrank F ↥(P₁ ⊓ (X ⊓ B₂)) = 0 := by rw [hd.eq_bot]; simp
      have h2 : Module.finrank F ↥(X ⊓ B₂) = 1 := (g ⟨X, hX, hPX, hX₂⟩).2.2
      exact Submodule.eq_of_le_of_finrank_eq (sup_le hPX inf_le_left) (by omega)
    exact Subtype.ext ((hrec hA hPA hA₂).symm.trans
      ((congrArg (P₁ ⊔ ·) hQeq).trans (hrec hA' hPA' hA'₂)))
  have hT₂_eq : Nat.card T₂ = Nat.card F + 1 := by
    have h := Submodule.natCard_le_and_le_and_finrank_eq (u := Q) (a := S₁) inf_le_right 1
    have heq :
        T₂ ≃ {A : Submodule F U // Q ≤ A ∧ A ≤ S₁ ∧ Module.finrank F A = Module.finrank F Q + 1} :=
      { toFun := fun ⟨A, hA, hQA, hAS⟩ ↦ ⟨A, hQA, hAS, by omega⟩
        invFun := fun ⟨A, hQA, hAS, hA⟩ ↦ ⟨A, by omega, hQA, hAS⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, h, hS₁, hQ, show (3 : ℕ) - 1 = 2 from rfl, qBinom_two_one]
  have hmem_inter : P₁ ⊔ Q ∈ T₁ ∩ T₂ := by
    have hd : Disjoint P₁ Q := h12.mono inf_le_left inf_le_left
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P₁ Q
    have h0 : Module.finrank F ↥(P₁ ⊓ Q) = 0 := by rw [hd.eq_bot]; simp
    have hdimPQ : Module.finrank F ↥(P₁ ⊔ Q) = 2 := by omega
    refine ⟨⟨hdimPQ, le_sup_left, ?_⟩, ⟨hdimPQ, le_sup_right,
      sup_le (inf_le_left.trans le_sup_left) inf_le_right⟩⟩
    apply not_disjoint_of_finrank_pos
    have hle := Submodule.finrank_mono (le_inf (le_sup_right : Q ≤ P₁ ⊔ Q) (inf_le_left : Q ≤ B₂))
    omega
  have hinter_pos : 1 ≤ Nat.card (T₁ ∩ T₂ : Set (Submodule F U)) := by
    have : Nonempty (T₁ ∩ T₂ : Set (Submodule F U)) := ⟨⟨P₁ ⊔ Q, hmem_inter⟩⟩
    exact Nat.card_pos
  have hinc := natCard_union_add_inter T₁ T₂
  have hle_union : Nat.card {A : Submodule F U //
      Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂ ∧ ¬ Disjoint A B₃} ≤
      Nat.card (T₁ ∪ T₂ : Set (Submodule F U)) :=
    natCard_subset_le hsub
  omega

private theorem natCard_lines_not_disjoint_triple_of_two_disjoint [Finite F]
    (hU : Module.finrank F U = 4) {B₁ B₂ B₃ : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2) (hB₃ : Module.finrank F B₃ = 2)
    (h12 : Disjoint B₁ B₂) (hne13 : B₁ ≠ B₃) (hne23 : B₂ ≠ B₃) :
    Nat.card {A : Submodule F U |
        Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂ ∧ ¬ Disjoint A B₃} ≤
      2 * Nat.card F + 1 := by
  by_cases h13 : Disjoint B₁ B₃
  · by_cases h23 : Disjoint B₂ B₃
    · exact (natCard_lines_not_disjoint_triple_of_pairwise_disjoint
        hU hB₁ hB₂ hB₃ h12 h13 h23).trans (by omega)
    · exact natCard_le_of_forall_le
        (natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint
          hU hB₂ hB₁ hB₃ h12.symm h23 hne23)
        fun A ⟨hA, h1, h2, h3⟩ ↦ ⟨hA, h2, h1, h3⟩
  · exact natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint
      hU hB₁ hB₂ hB₃ h12 h13 hne13

/-! ### Projective grids and intersecting lines inside a grid -/

private theorem grid_not_disjoint_imp (hU : Module.finrank F U = 4)
    {B₁ B₂ A₁ A₂ : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2) (hdisj : Disjoint B₁ B₂)
    (hA₁ : Module.finrank F A₁ = 2) (hA₁₁ : ¬ Disjoint A₁ B₁) (hA₁₂ : ¬ Disjoint A₁ B₂)
    (hA₂ : Module.finrank F A₂ = 2) (hA₂₁ : ¬ Disjoint A₂ B₁) (hA₂₂ : ¬ Disjoint A₂ B₂)
    (hnd : ¬ Disjoint A₁ A₂) :
    A₁ ⊓ B₁ = A₂ ⊓ B₁ ∨ A₁ ⊓ B₂ = A₂ ⊓ B₂ := by
  by_contra h
  push Not at h
  obtain ⟨hne1, hne2⟩ := h
  have hsup1 := sup_eq_of_distinct_points hB₁ inf_le_right inf_le_right
    (grid_inf_finrank_one hB₁ hdisj hA₁ hA₁₁ hA₁₂)
    (grid_inf_finrank_one hB₁ hdisj hA₂ hA₂₁ hA₂₂) hne1
  have hsup2 := sup_eq_of_distinct_points hB₂ inf_le_right inf_le_right
    (grid_inf_finrank_one hB₂ hdisj.symm hA₁ hA₁₂ hA₁₁)
    (grid_inf_finrank_one hB₂ hdisj.symm hA₂ hA₂₂ hA₂₁) hne2
  have hAsup : A₁ ⊔ A₂ = ⊤ := by
    rw [← grid_sup_inf_eq_self hB₁ hB₂ hdisj hA₁ hA₁₁ hA₁₂,
      ← grid_sup_inf_eq_self hB₁ hB₂ hdisj hA₂ hA₂₁ hA₂₂,
      sup_sup_sup_comm, hsup1, hsup2, sup_eq_top_of_disjoint hU hB₁ hB₂ hdisj]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
  rw [hAsup, finrank_top, hU] at hgrass
  have hpos := finrank_pos_of_not_disjoint hnd
  omega

private theorem mem_pair_of_grid_not_disjoint_disjoint (hU : Module.finrank F U = 4)
    {B₁ B₂ A₁ A₂ C : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2) (hdisjB : Disjoint B₁ B₂)
    (hA₁ : Module.finrank F A₁ = 2) (hA₁₁ : ¬ Disjoint A₁ B₁) (hA₁₂ : ¬ Disjoint A₁ B₂)
    (hA₂ : Module.finrank F A₂ = 2) (hA₂₁ : ¬ Disjoint A₂ B₁) (hA₂₂ : ¬ Disjoint A₂ B₂)
    (hdisjA : Disjoint A₁ A₂)
    (hC : Module.finrank F C = 2) (hC₁ : ¬ Disjoint C B₁) (hC₂ : ¬ Disjoint C B₂)
    (hCA₁ : ¬ Disjoint C A₁) (hCA₂ : ¬ Disjoint C A₂) :
    C = (A₁ ⊓ B₁) ⊔ (A₂ ⊓ B₂) ∨ C = (A₂ ⊓ B₁) ⊔ (A₁ ⊓ B₂) := by
  have hne1 : A₁ ⊓ B₁ ≠ A₂ ⊓ B₁ := fun heq ↦ by
    have hle := Submodule.finrank_mono
      (le_inf (inf_le_left : A₁ ⊓ B₁ ≤ A₁) (heq ▸ (inf_le_left : A₂ ⊓ B₁ ≤ A₂)))
    have h1 := grid_inf_finrank_one hB₁ hdisjB hA₁ hA₁₁ hA₁₂
    exact not_disjoint_of_finrank_pos (by omega) hdisjA
  have hne2 : A₁ ⊓ B₂ ≠ A₂ ⊓ B₂ := fun heq ↦ by
    have hle := Submodule.finrank_mono
      (le_inf (inf_le_left : A₁ ⊓ B₂ ≤ A₁) (heq ▸ (inf_le_left : A₂ ⊓ B₂ ≤ A₂)))
    have h2 := grid_inf_finrank_one hB₂ hdisjB.symm hA₁ hA₁₂ hA₁₁
    exact not_disjoint_of_finrank_pos (by omega) hdisjA
  have h1 := grid_not_disjoint_imp hU hB₁ hB₂ hdisjB hC hC₁ hC₂ hA₁ hA₁₁ hA₁₂ hCA₁
  have h2 := grid_not_disjoint_imp hU hB₁ hB₂ hdisjB hC hC₁ hC₂ hA₂ hA₂₁ hA₂₂ hCA₂
  have hCeq := grid_sup_inf_eq_self hB₁ hB₂ hdisjB hC hC₁ hC₂
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact False.elim (hne1 (h1.symm.trans h2))
  · left; rw [← hCeq, h1, h2]
  · right; rw [← hCeq, h1, h2]
  · exact False.elim (hne2 (h1.symm.trans h2))

/-- In a $4$-dimensional left vector space $U$ over a finite division ring $F$ of cardinality $q$,
any pairwise non-disjoint family of $2$-dimensional subspaces contained in the projective grid of
two disjoint $2$-dimensional subspaces $B_1, B_2$ has cardinality at most $q + 1$. -/
theorem natCard_intersecting_lines_in_grid_le [Finite F]
    (hU : Module.finrank F U = 4) {B₁ B₂ : Submodule F U}
    (hB₁ : Module.finrank F B₁ = 2) (hB₂ : Module.finrank F B₂ = 2) (hdisj : Disjoint B₁ B₂)
    {𝒜 : Set (Submodule F U)}
    (hdim : ∀ A ∈ 𝒜, Module.finrank F A = 2)
    (hgrid : ∀ A ∈ 𝒜, ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂)
    (hinter : ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, ¬ Disjoint A₁ A₂) :
    Nat.card 𝒜 ≤ Nat.card F + 1 := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  by_cases hall1 : ∀ A ∈ 𝒜, A ⊓ B₁ = A₀ ⊓ B₁
  · refine natCard_le_of_inj_points hB₂
      (fun ⟨A, hA⟩ ↦ ⟨A ⊓ B₂, inf_le_right,
        grid_inf_finrank_one hB₂ hdisj.symm (hdim A hA) (hgrid A hA).2 (hgrid A hA).1⟩) ?_
    rintro ⟨A, hA⟩ ⟨A', hA'⟩ hfeq
    have h2 : A ⊓ B₂ = A' ⊓ B₂ := congrArg Subtype.val hfeq
    have h1 : A ⊓ B₁ = A' ⊓ B₁ := (hall1 A hA).trans (hall1 A' hA').symm
    apply Subtype.ext; dsimp only
    rw [← grid_sup_inf_eq_self hB₁ hB₂ hdisj (hdim A hA) (hgrid A hA).1 (hgrid A hA).2,
      ← grid_sup_inf_eq_self hB₁ hB₂ hdisj (hdim A' hA') (hgrid A' hA').1 (hgrid A' hA').2,
      h1, h2]
  · push Not at hall1
    obtain ⟨A₁, hA₁, hne1⟩ := hall1
    have hA₁₂ : A₁ ⊓ B₂ = A₀ ⊓ B₂ := (grid_not_disjoint_imp hU hB₁ hB₂ hdisj
      (hdim A₁ hA₁) (hgrid A₁ hA₁).1 (hgrid A₁ hA₁).2
      (hdim A₀ hA₀) (hgrid A₀ hA₀).1 (hgrid A₀ hA₀).2 (hinter A₁ hA₁ A₀ hA₀)).resolve_left hne1
    have hall2 : ∀ A ∈ 𝒜, A ⊓ B₂ = A₀ ⊓ B₂ := fun A hA ↦ by
      by_contra hne2
      have hA_A0 := (grid_not_disjoint_imp hU hB₁ hB₂ hdisj
        (hdim A hA) (hgrid A hA).1 (hgrid A hA).2
        (hdim A₀ hA₀) (hgrid A₀ hA₀).1 (hgrid A₀ hA₀).2 (hinter A hA A₀ hA₀)).resolve_right hne2
      have hA_A1 := (grid_not_disjoint_imp hU hB₁ hB₂ hdisj
        (hdim A hA) (hgrid A hA).1 (hgrid A hA).2
        (hdim A₁ hA₁) (hgrid A₁ hA₁).1 (hgrid A₁ hA₁).2
        (hinter A hA A₁ hA₁)).resolve_right (by rwa [hA₁₂])
      exact hne1 (hA_A1.symm.trans hA_A0)
    refine natCard_le_of_inj_points hB₁
      (fun ⟨A, hA⟩ ↦ ⟨A ⊓ B₁, inf_le_right,
        grid_inf_finrank_one hB₁ hdisj (hdim A hA) (hgrid A hA).1 (hgrid A hA).2⟩) ?_
    rintro ⟨A, hA⟩ ⟨A', hA'⟩ hgeq
    have h1 : A ⊓ B₁ = A' ⊓ B₁ := congrArg Subtype.val hgeq
    have h2 : A ⊓ B₂ = A' ⊓ B₂ := (hall2 A hA).trans (hall2 A' hA').symm
    apply Subtype.ext; dsimp only
    rw [← grid_sup_inf_eq_self hB₁ hB₂ hdisj (hdim A hA) (hgrid A hA).1 (hgrid A hA).2,
      ← grid_sup_inf_eq_self hB₁ hB₂ hdisj (hdim A' hA') (hgrid A' hA').1 (hgrid A' hA').2,
      h1, h2]

/-! ### Cross-intersecting line families -/

private theorem natCard_le_of_pairwise_not_disjoint [Finite F]
    (hU : Module.finrank F U = 4) {𝒞 : Set (Submodule F U)}
    (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 2)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    Nat.card 𝒞 ≤ Nat.card F ^ 2 + Nat.card F + 1 := by
  rcases exists_common_point_or_hyperplane_of_finrank_two hU hdim hinter with
    ⟨P, hP, hle⟩ | ⟨H, hH, hle⟩
  · exact natCard_le_of_forall_le (le_of_eq (natCard_lines_through_point_eq hU hP))
      fun A hA ↦ ⟨hdim A hA, hle A hA⟩
  · exact natCard_le_of_forall_le (le_of_eq (natCard_lines_in_plane_eq hH))
      fun A hA ↦ ⟨hdim A hA, hle A hA⟩

private theorem natCard_cross_le_grid [Finite F]
    {ι : Type*} {𝒢 : ι → Set (Submodule F U)}
    (hdim : ∀ i, ∀ A ∈ 𝒢 i, Module.finrank F A = 2)
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 j, ¬ Disjoint A B)
    {i j : ι} (hij : i ≠ j) {B₁ B₂ : Submodule F U}
    (hB₁ : B₁ ∈ 𝒢 j) (hB₂ : B₂ ∈ 𝒢 j) (hdisj : Disjoint B₁ B₂) :
    Nat.card (𝒢 i) ≤ (Nat.card F + 1) ^ 2 :=
  natCard_le_of_forall_le
    (le_of_eq (natCard_lines_not_disjoint_pair_of_disjoint
      (hdim j B₁ hB₁) (hdim j B₂ hB₂) hdisj))
    fun A hA ↦ ⟨hdim i A hA, hcross i j hij A hA B₁ hB₁, hcross i j hij A hA B₂ hB₂⟩

private theorem sum_natCard_le_six_mul_of_three_nonempty [Finite F]
    (hU : Module.finrank F U = 4)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Nat.card F + 1)
    {𝒢 : ι → Set (Submodule F U)}
    (hdim : ∀ i, ∀ A ∈ 𝒢 i, Module.finrank F A = 2)
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 j, ¬ Disjoint A B)
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {B₁ B₂ A₁ A₂ C : Submodule F U}
    (hB₁ : B₁ ∈ 𝒢 i₁) (hB₂ : B₂ ∈ 𝒢 i₁) (hdisjB : Disjoint B₁ B₂)
    (hA₁ : A₁ ∈ 𝒢 i₂) (hA₂ : A₂ ∈ 𝒢 i₂) (hdisjA : Disjoint A₁ A₂)
    (hC : C ∈ 𝒢 i₃) :
    ∑ i : ι, Nat.card (𝒢 i) ≤ 6 * Nat.card F := by
  classical
  have hneCA₁ : A₁ ≠ C := by rintro rfl; exact hcross i₂ i₃ h23 A₂ hA₂ A₁ hC hdisjA.symm
  have hneCB₁ : B₁ ≠ C := by rintro rfl; exact hcross i₁ i₃ h13 B₂ hB₂ B₁ hC hdisjB.symm
  have hGi₁ : Nat.card (𝒢 i₁) ≤ 2 * Nat.card F + 1 :=
    natCard_le_of_forall_le
      (natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint hU
        (hdim i₂ A₁ hA₁) (hdim i₂ A₂ hA₂) (hdim i₃ C hC) hdisjA
        (hcross i₂ i₃ h23 A₁ hA₁ C hC) hneCA₁)
      fun A hA ↦ ⟨hdim i₁ A hA, hcross i₁ i₂ h12 A hA A₁ hA₁,
        hcross i₁ i₂ h12 A hA A₂ hA₂, hcross i₁ i₃ h13 A hA C hC⟩
  have hGi₂ : Nat.card (𝒢 i₂) ≤ 2 * Nat.card F + 1 :=
    natCard_le_of_forall_le
      (natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint hU
        (hdim i₁ B₁ hB₁) (hdim i₁ B₂ hB₂) (hdim i₃ C hC) hdisjB
        (hcross i₁ i₃ h13 B₁ hB₁ C hC) hneCB₁)
      fun A hA ↦ ⟨hdim i₂ A hA, hcross i₂ i₁ h12.symm A hA B₁ hB₁,
        hcross i₂ i₁ h12.symm A hA B₂ hB₂, hcross i₂ i₃ h23 A hA C hC⟩
  have hGother : ∀ i, i ≠ i₁ → i ≠ i₂ → Nat.card (𝒢 i) ≤ 2 := fun i hi1 hi2 ↦
    (natCard_subset_le fun D hD ↦ mem_pair_of_grid_not_disjoint_disjoint hU
      (hdim i₁ B₁ hB₁) (hdim i₁ B₂ hB₂) hdisjB
      (hdim i₂ A₁ hA₁) (hcross i₂ i₁ h12.symm A₁ hA₁ B₁ hB₁)
      (hcross i₂ i₁ h12.symm A₁ hA₁ B₂ hB₂)
      (hdim i₂ A₂ hA₂) (hcross i₂ i₁ h12.symm A₂ hA₂ B₁ hB₁)
      (hcross i₂ i₁ h12.symm A₂ hA₂ B₂ hB₂) hdisjA
      (hdim i D hD) (hcross i i₁ hi1 D hD B₁ hB₁) (hcross i i₁ hi1 D hD B₂ hB₂)
      (hcross i i₂ hi2 D hD A₁ hA₁) (hcross i i₂ hi2 D hD A₂ hA₂)).trans
      (natCard_pair_le _ _)
  have hsum :
      ∑ i : ι, Nat.card (𝒢 i) =
        Nat.card (𝒢 i₁) + Nat.card (𝒢 i₂) +
          ∑ i ∈ (Finset.univ.erase i₁).erase i₂, Nat.card (𝒢 i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩),
      add_assoc]
  have hrest :
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, Nat.card (𝒢 i) ≤ (Nat.card F - 1) * 2 := by
    calc
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, Nat.card (𝒢 i)
          ≤ ∑ _i ∈ (Finset.univ.erase i₁).erase i₂, 2 :=
            Finset.sum_le_sum fun i hi ↦ by
              simp only [Finset.mem_erase] at hi
              exact hGother i hi.2.1 hi.1
      _ = ((Finset.univ.erase i₁).erase i₂).card * 2 := by simp
      _ = (Nat.card F - 1) * 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, hι]
            simp
  have hq : 2 ≤ Nat.card F := two_le_natCard_divisionRing (F := F)
  omega

omit [FiniteDimensional F U] in
private theorem complement_union_dim_and_grid {ι : Type*} {𝒢 : ι → Set (Submodule F U)}
    (hdim : ∀ i, ∀ A ∈ 𝒢 i, Module.finrank F A = 2)
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 j, ¬ Disjoint A B)
    {i₁ : ι} {B₁ B₂ : Submodule F U} (hB₁ : B₁ ∈ 𝒢 i₁) (hB₂ : B₂ ∈ 𝒢 i₁) :
    (∀ A ∈ ⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1, Module.finrank F A = 2) ∧
      (∀ A ∈ ⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1, ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂) :=
  ⟨fun A hA ↦ by rcases Set.mem_iUnion.mp hA with ⟨⟨i, _⟩, hAi⟩; exact hdim i A hAi,
   fun A hA ↦ by
     rcases Set.mem_iUnion.mp hA with ⟨⟨i, hi⟩, hAi⟩
     exact ⟨hcross i i₁ hi A hAi B₁ hB₁, hcross i i₁ hi A hAi B₂ hB₂⟩⟩

omit [FiniteDimensional F U] in
private theorem complement_union_nonempty {ι : Type*} {𝒢 : ι → Set (Submodule F U)}
    (hne2 : ∃ j₁ j₂, j₁ ≠ j₂ ∧ (𝒢 j₁).Nonempty ∧ (𝒢 j₂).Nonempty) (i₁ : ι) :
    (⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1).Nonempty := by
  obtain ⟨j₁, j₂, hjne, hj₁, hj₂⟩ := hne2
  by_cases h1 : j₁ = i₁
  · obtain ⟨M, hM⟩ := hj₂
    exact ⟨M, Set.mem_iUnion.mpr ⟨⟨j₂, fun h ↦ hjne (h1.trans h.symm)⟩, hM⟩⟩
  · obtain ⟨M, hM⟩ := hj₁
    exact ⟨M, Set.mem_iUnion.mpr ⟨⟨j₁, h1⟩, hM⟩⟩

omit [FiniteDimensional F U] in
private theorem exists_same_family_of_disjoint_in_complement
    {ι : Type*} {𝒢 : ι → Set (Submodule F U)}
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 j, ¬ Disjoint A B)
    {i₁ : ι} {A₁ A₂ : Submodule F U}
    (hA₁ : A₁ ∈ ⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1)
    (hA₂ : A₂ ∈ ⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1) (hdisj : Disjoint A₁ A₂) :
    ∃ i₂ : ι, i₂ ≠ i₁ ∧ A₁ ∈ 𝒢 i₂ ∧ A₂ ∈ 𝒢 i₂ := by
  rcases Set.mem_iUnion.mp hA₁ with ⟨⟨i₂, hi₂⟩, hA₁i⟩
  rcases Set.mem_iUnion.mp hA₂ with ⟨⟨i₂', hi₂'⟩, hA₂i⟩
  have heq : i₂' = i₂ := by
    by_contra hne
    exact hcross i₂ i₂' (Ne.symm hne) A₁ hA₁i A₂ hA₂i hdisj
  subst i₂'
  exact ⟨i₂, hi₂, hA₁i, hA₂i⟩

omit [FiniteDimensional F U] in
private theorem union_dim_and_inter {ι : Type*} {𝒢 : ι → Set (Submodule F U)}
    (hdim : ∀ i, ∀ A ∈ 𝒢 i, Module.finrank F A = 2)
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 j, ¬ Disjoint A B)
    (hall : ∀ i, ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 i, ¬ Disjoint A B) :
    (∀ A ∈ ⋃ i : ι, 𝒢 i, Module.finrank F A = 2) ∧
      (∀ A₁ ∈ ⋃ i : ι, 𝒢 i, ∀ A₂ ∈ ⋃ i : ι, 𝒢 i, ¬ Disjoint A₁ A₂) :=
  ⟨fun A hA ↦ by rcases Set.mem_iUnion.mp hA with ⟨i, hAi⟩; exact hdim i A hAi,
   fun A₁ hA₁ A₂ hA₂ ↦ by
     rcases Set.mem_iUnion.mp hA₁ with ⟨i, hA₁i⟩
     rcases Set.mem_iUnion.mp hA₂ with ⟨j, hA₂j⟩
     by_cases hij : i = j
     · subst hij; exact hall i A₁ hA₁i A₂ hA₂j
     · exact hcross i j hij A₁ hA₁i A₂ hA₂j⟩

omit [FiniteDimensional F U] in
private theorem sum_natCard_eq_add_of_two_support {ι : Type*} [Fintype ι]
    {𝒢 : ι → Set (Submodule F U)} {i₁ i₂ : ι} (hi₂ : i₂ ≠ i₁)
    (hthird : ∀ i, i ≠ i₁ → i ≠ i₂ → 𝒢 i = ∅) :
    ∑ i : ι, Nat.card (𝒢 i) = Nat.card (𝒢 i₁) + Nat.card (𝒢 i₂) := by
  classical
  have hrest0 : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, Nat.card (𝒢 i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_erase] at hi
      rw [hthird i hi.2.1 hi.1]; simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₂, Finset.mem_univ i₂⟩),
    hrest0, add_zero]

/-- If $q + 1$ families $\mathcal{G}_i$ of $2$-dimensional subspaces in a $4$-dimensional vector
space over a finite division ring of cardinality $q$ are pairwise cross-intersecting and at least
two of them are nonempty, then $\sum_i |\mathcal{G}_i| \le q^3 + 2q^2 + 2q + 1$. -/
theorem sum_natCard_crossIntersecting_lines_le [Finite F]
    (hU : Module.finrank F U = 4)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Nat.card F + 1)
    {𝒢 : ι → Set (Submodule F U)}
    (hdim : ∀ i, ∀ A ∈ 𝒢 i, Module.finrank F A = 2)
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 j, ¬ Disjoint A B)
    (hne2 : ∃ i₁ i₂, i₁ ≠ i₂ ∧ (𝒢 i₁).Nonempty ∧ (𝒢 i₂).Nonempty) :
    ∑ i : ι, Nat.card (𝒢 i) ≤ Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + 2 * Nat.card F + 1 := by
  classical
  have hq : 2 ≤ Nat.card F := two_le_natCard_divisionRing (F := F)
  by_cases hall : ∀ i, ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 i, ¬ Disjoint A B
  · calc
      ∑ i : ι, Nat.card (𝒢 i)
          ≤ ∑ _i : ι, (Nat.card F ^ 2 + Nat.card F + 1) :=
            Finset.sum_le_sum fun i _ ↦ natCard_le_of_pairwise_not_disjoint hU (hdim i) (hall i)
      _ = (Nat.card F + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by simp [hι]
      _ = Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + 2 * Nat.card F + 1 := by ring
  · push Not at hall
    obtain ⟨i₁, B₁, hB₁, B₂, hB₂, hdisjB⟩ := hall
    obtain ⟨h𝒞'dim, h𝒞'grid⟩ := complement_union_dim_and_grid hdim hcross hB₁ hB₂
    set 𝒞' : Set (Submodule F U) := ⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1
    by_cases hsub : 𝒞'.Subsingleton
    · obtain ⟨M, hM⟩ := complement_union_nonempty hne2 i₁
      rcases Set.mem_iUnion.mp hM with ⟨⟨j₀, hj₀⟩, hMj₀⟩
      have hGi₁ : Nat.card (𝒢 i₁) ≤ Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + Nat.card F + 1 :=
        natCard_le_of_forall_le (le_of_eq (natCard_lines_not_disjoint_eq hU (hdim j₀ M hMj₀)))
          fun A hA ↦ ⟨hdim i₁ A hA, hcross i₁ j₀ hj₀.symm A hA M hMj₀⟩
      have hrest : ∑ i ∈ Finset.univ.erase i₁, Nat.card (𝒢 i) ≤ Nat.card F := by
        calc
          ∑ i ∈ Finset.univ.erase i₁, Nat.card (𝒢 i)
              ≤ ∑ _i ∈ Finset.univ.erase i₁, 1 := Finset.sum_le_sum fun i hi ↦
                natCard_le_one_of_subsingleton
                  (hsub.anti fun A hA ↦ Set.mem_iUnion.mpr ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, hA⟩)
          _ = (Finset.univ.erase i₁).card := by simp
          _ = Nat.card F := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, hι]; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      omega
    · by_cases hinter : ∀ A₁ ∈ 𝒞', ∀ A₂ ∈ 𝒞', ¬ Disjoint A₁ A₂
      · rw [Set.not_subsingleton_iff] at hsub
        obtain ⟨C₁, hC₁, C₂, hC₂, hCne⟩ := hsub
        rcases Set.mem_iUnion.mp hC₁ with ⟨⟨j₁, hj₁⟩, hC₁j⟩
        rcases Set.mem_iUnion.mp hC₂ with ⟨⟨j₂, hj₂⟩, hC₂j⟩
        have hGi₁ : Nat.card (𝒢 i₁) ≤ 2 * Nat.card F ^ 2 + Nat.card F + 1 :=
          natCard_le_of_forall_le
            (natCard_lines_not_disjoint_pair_of_not_disjoint_le hU
              (hdim j₁ C₁ hC₁j) (hdim j₂ C₂ hC₂j) hCne (hinter C₁ hC₁ C₂ hC₂))
            fun A hA ↦ ⟨hdim i₁ A hA, hcross i₁ j₁ hj₁.symm A hA C₁ hC₁j,
              hcross i₁ j₂ hj₂.symm A hA C₂ hC₂j⟩
        have h𝒞'card := natCard_intersecting_lines_in_grid_le hU
          (hdim i₁ B₁ hB₁) (hdim i₁ B₂ hB₂) hdisjB h𝒞'dim h𝒞'grid hinter
        have hrest : ∑ i ∈ Finset.univ.erase i₁, Nat.card (𝒢 i) ≤
            Nat.card F * (Nat.card F + 1) := by
          calc
            ∑ i ∈ Finset.univ.erase i₁, Nat.card (𝒢 i)
                ≤ ∑ _i ∈ Finset.univ.erase i₁, (Nat.card F + 1) := Finset.sum_le_sum fun i hi ↦
                  (natCard_subset_le fun A hA ↦
                    Set.mem_iUnion.mpr ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, hA⟩).trans h𝒞'card
            _ = (Finset.univ.erase i₁).card * (Nat.card F + 1) := by simp
            _ = Nat.card F * (Nat.card F + 1) := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, hι]; simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        nlinarith
      · push Not at hinter
        obtain ⟨A₁, hA₁, A₂, hA₂, hdisjA⟩ := hinter
        obtain ⟨i₂, hi₂, hA₁i, hA₂i⟩ :=
          exists_same_family_of_disjoint_in_complement hcross hA₁ hA₂ hdisjA
        by_cases hthird : ∃ i₃, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ (𝒢 i₃).Nonempty
        · obtain ⟨i₃, h31, h32, C, hC⟩ := hthird
          have hle := sum_natCard_le_six_mul_of_three_nonempty hU hι hdim hcross
            hi₂.symm h31.symm h32.symm hB₁ hB₂ hdisjB hA₁i hA₂i hdisjA hC
          nlinarith
        · push Not at hthird
          have hGi₁ := natCard_cross_le_grid hdim hcross hi₂.symm hA₁i hA₂i hdisjA
          have hGi₂ := natCard_cross_le_grid hdim hcross hi₂ hB₁ hB₂ hdisjB
          rw [sum_natCard_eq_add_of_two_support hi₂ hthird]
          nlinarith

/-- Five-case structural classification for $q + 1$ pairwise cross-intersecting families of
$2$-dimensional subspaces in a $4$-dimensional vector space over a finite division ring of
cardinality $q$ whose members all avoid a fixed $3$-dimensional subspace $H'$. -/
theorem crossIntersecting_lines_avoiding_plane_cases [Finite F]
    (hU : Module.finrank F U = 4)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Nat.card F + 1)
    {H' : Submodule F U} (hH' : Module.finrank F H' = 3)
    {𝒢 : ι → Set (Submodule F U)}
    (hdim : ∀ i, ∀ A ∈ 𝒢 i, Module.finrank F A = 2)
    (havoid : ∀ i, ∀ A ∈ 𝒢 i, ¬ A ≤ H')
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 j, ¬ Disjoint A B)
    (hne2 : ∃ i₁ i₂, i₁ ≠ i₂ ∧ (𝒢 i₁).Nonempty ∧ (𝒢 i₂).Nonempty) :
    (∃ (i₀ : ι) (M' : Submodule F U), ∀ i, i ≠ i₀ → 𝒢 i ⊆ {M'}) ∨
    (∃ (i₁ : ι) (B₁ B₂ : Submodule F U),
        B₁ ∈ 𝒢 i₁ ∧ B₂ ∈ 𝒢 i₁ ∧ Disjoint B₁ B₂ ∧
        Nat.card (𝒢 i₁) ≤ 2 * Nat.card F ^ 2 + Nat.card F ∧
        ∀ i, i ≠ i₁ → Nat.card (𝒢 i) ≤ Nat.card F + 1) ∨
    (∑ i : ι, Nat.card (𝒢 i) ≤ max ((Nat.card F + 1) ^ 2 + 2) (6 * Nat.card F)) ∨
    (∃ R : Submodule F U, Module.finrank F R = 1 ∧ ∀ i, ∀ A ∈ 𝒢 i, R ≤ A) ∨
    (∃ K' : Submodule F U, Module.finrank F K' = 3 ∧ ∀ i, ∀ A ∈ 𝒢 i, A ≤ K') := by
  have hq : 2 ≤ Nat.card F := two_le_natCard_divisionRing (F := F)
  by_cases hall : ∀ i, ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 i, ¬ Disjoint A B
  · obtain ⟨h𝒰dim, h𝒰inter⟩ := union_dim_and_inter hdim hcross hall
    rcases exists_common_point_or_hyperplane_of_finrank_two hU h𝒰dim h𝒰inter with
      ⟨R, hR, hle⟩ | ⟨K', hK', hle⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨R, hR, fun i A hA ↦ hle A (Set.mem_iUnion.mpr ⟨i, hA⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨K', hK', fun i A hA ↦ hle A (Set.mem_iUnion.mpr ⟨i, hA⟩)⟩)))
  · push Not at hall
    obtain ⟨i₁, B₁, hB₁, B₂, hB₂, hdisjB⟩ := hall
    obtain ⟨h𝒞'dim, h𝒞'grid⟩ := complement_union_dim_and_grid hdim hcross hB₁ hB₂
    set 𝒞' : Set (Submodule F U) := ⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1
    by_cases hsub : 𝒞'.Subsingleton
    · left
      obtain ⟨M', hM'⟩ := complement_union_nonempty hne2 i₁
      exact ⟨i₁, M', fun i hi A hA ↦ hsub (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hA⟩) hM'⟩
    · by_cases hinter : ∀ A₁ ∈ 𝒞', ∀ A₂ ∈ 𝒞', ¬ Disjoint A₁ A₂
      · right; left
        rw [Set.not_subsingleton_iff] at hsub
        obtain ⟨C₁, hC₁, C₂, hC₂, hCne⟩ := hsub
        rcases Set.mem_iUnion.mp hC₁ with ⟨⟨j₁, hj₁⟩, hC₁j⟩
        rcases Set.mem_iUnion.mp hC₂ with ⟨⟨j₂, hj₂⟩, hC₂j⟩
        have hneH : C₁ ⊔ C₂ ≠ H' := fun heq ↦ havoid j₁ C₁ hC₁j (heq ▸ le_sup_left)
        have hGi₁ : Nat.card (𝒢 i₁) ≤ 2 * Nat.card F ^ 2 + Nat.card F :=
          natCard_le_of_forall_le
            (natCard_lines_not_disjoint_pair_of_not_disjoint_not_le hU
              (hdim j₁ C₁ hC₁j) (hdim j₂ C₂ hC₂j) hCne (hinter C₁ hC₁ C₂ hC₂) hH' hneH)
            fun A hA ↦ ⟨hdim i₁ A hA, havoid i₁ A hA,
              hcross i₁ j₁ hj₁.symm A hA C₁ hC₁j, hcross i₁ j₂ hj₂.symm A hA C₂ hC₂j⟩
        have h𝒞'card := natCard_intersecting_lines_in_grid_le hU
          (hdim i₁ B₁ hB₁) (hdim i₁ B₂ hB₂) hdisjB h𝒞'dim h𝒞'grid hinter
        exact ⟨i₁, B₁, B₂, hB₁, hB₂, hdisjB, hGi₁, fun i hi ↦
          (natCard_subset_le fun A hA ↦ Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hA⟩).trans h𝒞'card⟩
      · right; right; left
        push Not at hinter
        obtain ⟨A₁, hA₁, A₂, hA₂, hdisjA⟩ := hinter
        obtain ⟨i₂, hi₂, hA₁i, hA₂i⟩ :=
          exists_same_family_of_disjoint_in_complement hcross hA₁ hA₂ hdisjA
        by_cases hthird : ∃ i₃, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ (𝒢 i₃).Nonempty
        · obtain ⟨i₃, h31, h32, C, hC⟩ := hthird
          exact (sum_natCard_le_six_mul_of_three_nonempty hU hι hdim hcross
            hi₂.symm h31.symm h32.symm hB₁ hB₂ hdisjB hA₁i hA₂i hdisjA hC).trans (le_max_right _ _)
        · push Not at hthird
          have hGi₁_grid := natCard_cross_le_grid hdim hcross hi₂.symm hA₁i hA₂i hdisjA
          have hGi₂_grid := natCard_cross_le_grid hdim hcross hi₂ hB₁ hB₂ hdisjB
          refine le_trans ?_ (le_max_left _ _)
          rw [sum_natCard_eq_add_of_two_support hi₂ hthird]
          by_cases hle1 : Nat.card (𝒢 i₁) ≤ 2
          · omega
          by_cases hle2 : Nat.card (𝒢 i₂) ≤ 2
          · omega
          obtain ⟨B₃, hB₃, hB₃1, hB₃2⟩ := exists_third_of_two_lt_natCard (x := B₁) (y := B₂) hle1
          obtain ⟨A₃, hA₃, hA₃1, hA₃2⟩ := exists_third_of_two_lt_natCard (x := A₁) (y := A₂) hle2
          have hGi₁' : Nat.card (𝒢 i₁) ≤ 2 * Nat.card F + 1 :=
            natCard_le_of_forall_le
              (natCard_lines_not_disjoint_triple_of_two_disjoint hU
                (hdim i₂ A₁ hA₁i) (hdim i₂ A₂ hA₂i) (hdim i₂ A₃ hA₃) hdisjA hA₃1.symm hA₃2.symm)
              fun A hA ↦ ⟨hdim i₁ A hA, hcross i₁ i₂ hi₂.symm A hA A₁ hA₁i,
                hcross i₁ i₂ hi₂.symm A hA A₂ hA₂i, hcross i₁ i₂ hi₂.symm A hA A₃ hA₃⟩
          have hGi₂' : Nat.card (𝒢 i₂) ≤ 2 * Nat.card F + 1 :=
            natCard_le_of_forall_le
              (natCard_lines_not_disjoint_triple_of_two_disjoint hU
                (hdim i₁ B₁ hB₁) (hdim i₁ B₂ hB₂) (hdim i₁ B₃ hB₃) hdisjB hB₃1.symm hB₃2.symm)
              fun A hA ↦ ⟨hdim i₂ A hA, hcross i₂ i₁ hi₂ A hA B₁ hB₁,
                hcross i₂ i₁ hi₂ A hA B₂ hB₂, hcross i₂ i₁ hi₂ A hA B₃ hB₃⟩
          nlinarith

/-- Four-case union-cardinality decomposition for an arbitrarily indexed family of pairwise
cross-intersecting families of $2$-dimensional subspaces in a $4$-dimensional vector space over a
finite division ring of cardinality $q$. -/
theorem crossIntersecting_lines_union_cases [Finite F]
    (hU : Module.finrank F U = 4)
    {ι : Type*}
    {𝒢 : ι → Set (Submodule F U)}
    (hdim : ∀ i, ∀ A ∈ 𝒢 i, Module.finrank F A = 2)
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 j, ¬ Disjoint A B) :
    (∃ i₁ i₂ : ι, ∀ i, i ≠ i₁ → i ≠ i₂ → 𝒢 i = ∅) ∨
    (∃ (i₀ : ι) (M' : Submodule F U), ∀ i, i ≠ i₀ → 𝒢 i ⊆ {M'}) ∨
    (∃ i₁ : ι, Nat.card (⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1) ≤ Nat.card F + 1) ∨
    (Nat.card (⋃ i : ι, 𝒢 i) ≤ (Nat.card F + 1) ^ 2 + 2) := by
  have : Finite (Submodule F U) := finite_submodule
  have hq : 2 ≤ Nat.card F := two_le_natCard_divisionRing (F := F)
  by_cases hall : ∀ i, ∀ A ∈ 𝒢 i, ∀ B ∈ 𝒢 i, ¬ Disjoint A B
  · right; right; right
    obtain ⟨h𝒰dim, h𝒰inter⟩ := union_dim_and_inter hdim hcross hall
    have hle := natCard_le_of_pairwise_not_disjoint hU h𝒰dim h𝒰inter
    nlinarith
  · push Not at hall
    obtain ⟨i₁, B₁, hB₁, B₂, hB₂, hdisjB⟩ := hall
    obtain ⟨h𝒞'dim, h𝒞'grid⟩ := complement_union_dim_and_grid hdim hcross hB₁ hB₂
    set 𝒞' : Set (Submodule F U) := ⋃ i : {i : ι // i ≠ i₁}, 𝒢 i.1
    by_cases hinter : ∀ A₁ ∈ 𝒞', ∀ A₂ ∈ 𝒞', ¬ Disjoint A₁ A₂
    · right; right; left
      exact ⟨i₁, natCard_intersecting_lines_in_grid_le hU (hdim i₁ B₁ hB₁) (hdim i₁ B₂ hB₂) hdisjB
        h𝒞'dim h𝒞'grid hinter⟩
    · push Not at hinter
      obtain ⟨A₁, hA₁, A₂, hA₂, hdisjA⟩ := hinter
      obtain ⟨i₂, hi₂, hA₁i, hA₂i⟩ :=
        exists_same_family_of_disjoint_in_complement hcross hA₁ hA₂ hdisjA
      by_cases hthird : ∃ i₃, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ (𝒢 i₃).Nonempty
      · right; right; right
        obtain ⟨i₃, h31, h32, C, hC⟩ := hthird
        set L₁ := (A₁ ⊓ B₁) ⊔ (A₂ ⊓ B₂)
        set L₂ := (A₂ ⊓ B₁) ⊔ (A₁ ⊓ B₂)
        have hpair : ∀ i, i ≠ i₁ → i ≠ i₂ → ∀ D ∈ 𝒢 i, D = L₁ ∨ D = L₂ := fun i hi1 hi2 D hD ↦
          mem_pair_of_grid_not_disjoint_disjoint hU
            (hdim i₁ B₁ hB₁) (hdim i₁ B₂ hB₂) hdisjB
            (hdim i₂ A₁ hA₁i) (hcross i₂ i₁ hi₂ A₁ hA₁i B₁ hB₁)
            (hcross i₂ i₁ hi₂ A₁ hA₁i B₂ hB₂)
            (hdim i₂ A₂ hA₂i) (hcross i₂ i₁ hi₂ A₂ hA₂i B₁ hB₁)
            (hcross i₂ i₁ hi₂ A₂ hA₂i B₂ hB₂) hdisjA
            (hdim i D hD) (hcross i i₁ hi1 D hD B₁ hB₁) (hcross i i₁ hi1 D hD B₂ hB₂)
            (hcross i i₂ hi2 D hD A₁ hA₁i) (hcross i i₂ hi2 D hD A₂ hA₂i)
        have hexC' : ∃ C' : Submodule F U, ∀ i, i ≠ i₁ → i ≠ i₂ → ∀ D ∈ 𝒢 i, D = C ∨ D = C' := by
          rcases hpair i₃ h31 h32 C hC with rfl | rfl
          · exact ⟨L₂, hpair⟩
          · exact ⟨L₁, fun i hi1 hi2 D hD ↦ (hpair i hi1 hi2 D hD).symm⟩
        obtain ⟨C', hC'⟩ := hexC'
        set S₁ : Set (Submodule F U) :=
          {A | Module.finrank F A = 2 ∧ ¬ Disjoint A A₁ ∧ ¬ Disjoint A A₂ ∧ ¬ Disjoint A C}
        set S₂ : Set (Submodule F U) :=
          {A | Module.finrank F A = 2 ∧ ¬ Disjoint A B₁ ∧ ¬ Disjoint A B₂ ∧ ¬ Disjoint A C}
        have hneCA₁ : A₁ ≠ C := by rintro rfl; exact hcross i₂ i₃ h32.symm A₂ hA₂i A₁ hC hdisjA.symm
        have hneCB₁ : B₁ ≠ C := by rintro rfl; exact hcross i₁ i₃ h31.symm B₂ hB₂ B₁ hC hdisjB.symm
        have hS₁ : Nat.card S₁ ≤ 2 * Nat.card F + 1 :=
          natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint hU
            (hdim i₂ A₁ hA₁i) (hdim i₂ A₂ hA₂i) (hdim i₃ C hC) hdisjA
            (hcross i₂ i₃ h32.symm A₁ hA₁i C hC) hneCA₁
        have hS₂ : Nat.card S₂ ≤ 2 * Nat.card F + 1 :=
          natCard_lines_not_disjoint_triple_of_disjoint_and_not_disjoint hU
            (hdim i₁ B₁ hB₁) (hdim i₁ B₂ hB₂) (hdim i₃ C hC) hdisjB
            (hcross i₁ i₃ h31.symm B₁ hB₁ C hC) hneCB₁
        have hCC : ¬ Disjoint C C :=
          not_disjoint_of_finrank_pos (by rw [inf_idem, hdim i₃ C hC]; omega)
        have hCS₁ : C ∈ S₁ := ⟨hdim i₃ C hC, hcross i₃ i₂ h32 C hC A₁ hA₁i,
          hcross i₃ i₂ h32 C hC A₂ hA₂i, hCC⟩
        have hCS₂ : C ∈ S₂ := ⟨hdim i₃ C hC, hcross i₃ i₁ h31 C hC B₁ hB₁,
          hcross i₃ i₁ h31 C hC B₂ hB₂, hCC⟩
        have hinter_pos : 1 ≤ Nat.card (S₁ ∩ S₂ : Set (Submodule F U)) := by
          have : Nonempty (S₁ ∩ S₂ : Set (Submodule F U)) := ⟨⟨C, hCS₁, hCS₂⟩⟩
          exact Nat.card_pos
        have hinc := natCard_union_add_inter S₁ S₂
        have hUsub : (⋃ i : ι, 𝒢 i) ⊆ insert C' (S₁ ∪ S₂) := by
          intro D hD
          rcases Set.mem_iUnion.mp hD with ⟨i, hDi⟩
          by_cases h1 : i = i₁
          · subst h1
            exact Set.mem_insert_of_mem C' (Or.inl ⟨hdim i D hDi,
              hcross i i₂ hi₂.symm D hDi A₁ hA₁i, hcross i i₂ hi₂.symm D hDi A₂ hA₂i,
              hcross i i₃ h31.symm D hDi C hC⟩)
          by_cases h2 : i = i₂
          · subst h2
            exact Set.mem_insert_of_mem C' (Or.inr ⟨hdim i D hDi,
              hcross i i₁ hi₂ D hDi B₁ hB₁, hcross i i₁ hi₂ D hDi B₂ hB₂,
              hcross i i₃ h32.symm D hDi C hC⟩)
          rcases hC' i h1 h2 D hDi with rfl | hDC'
          · exact Set.mem_insert_of_mem C' (Or.inl hCS₁)
          · rw [hDC']; exact Set.mem_insert C' _
        have hins : Nat.card (insert C' (S₁ ∪ S₂) : Set (Submodule F U)) ≤
            Nat.card (S₁ ∪ S₂ : Set (Submodule F U)) + 1 := by
          simp only [natCard_set_eq_ncard]
          exact Set.ncard_insert_le C' (S₁ ∪ S₂)
        have hle := (natCard_subset_le hUsub).trans hins
        nlinarith
      · left
        push Not at hthird
        exact ⟨i₁, i₂, hthird⟩

end PaperLib.Combinatorics.SetFamily
