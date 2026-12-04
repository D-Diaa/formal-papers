/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.SetFamily.LineCrossIntersecting
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blocking-Line and Collinear-Pencil Bounds for Intersecting Planes in PG(5, q)

This module proves upper bounds on the cardinality of a pairwise intersecting family $\mathcal{C}$
of $3$-dimensional subspaces (projective planes) in a $6$-dimensional left vector space $W$ over a
finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, under the assumption that no
$1$-dimensional subspace lies in every plane of $\mathcal{C}$. All results are proved
unconditionally under standard Lean axioms and establish the key structural reductions toward the
Blokhuis–Brouwer–Szőnyi upper bound
$|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$:

1. **Blocking-line reduction**
   (`PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_exists_blocking_line`):
   If some $2$-dimensional subspace $L \le W$ meets every plane of $\mathcal{C}$, projecting
   $\mathcal{C}$ to the quotient $W / L \cong F^4$ produces $q + 1$ pairwise cross-intersecting
   families of projective lines with fibers of size at most $q^2$, yielding
   $|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$.
2. **Line-degree and point-degree bounds**
   (`PaperLib.Combinatorics.SetFamily.lineDeg_le_of_no_blocking_line`,
   `PaperLib.Combinatorics.SetFamily.pointDeg_le_of_lineDeg_le`,
   `PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_lineDeg_le`):
   When no blocking line exists, every line lies in at most $q^2 + q + 1$ planes of $\mathcal{C}$;
   uniform line-degree bound $m$ forces point-degree at most $m(q^2 + q + 1)$; and line-degree at
   most $q$ already implies $|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$.
3. **Collinear-pencil reduction**
   (`PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_collinear_pencil`):
   If both line-degree and solid-degree are at most $q + 1$ and some line $L$ lies in $q + 1$
   planes of $\mathcal{C}$ all contained in a $4$-dimensional subspace $S \ge L$, then every plane
   of $\mathcal{C}$ disjoint from $L$ meets $S$ in a line disjoint from $L$, giving at most
   $q^4(q + 1)$ such planes, while the planes meeting $L$ are bounded via the four-case
   cross-intersecting line decomposition in $W / L$.

## Main results

- `PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_exists_blocking_line`
- `PaperLib.Combinatorics.SetFamily.lineDeg_le_of_no_blocking_line`
- `PaperLib.Combinatorics.SetFamily.pointDeg_le_of_lineDeg_le`
- `PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_lineDeg_le`
- `PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_collinear_pencil`

## References

- A. Blokhuis, A. E. Brouwer, and T. Szőnyi, *On the chromatic number of $q$-Kneser graphs*,
  Des. Codes Cryptogr. 65 (2012), no. 3, 187–197, Theorem 6.1, doi:10.1007/s10623-011-9513-1.
-/

public section

namespace PaperLib.Combinatorics.SetFamily

section Helpers

variable {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]

/-! ### Private Gaussian binomial, cardinality, and subspace helpers -/

private theorem qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private theorem qBinom_three_one (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private theorem qBinom_four_one (q : ℕ) : qBinom q 4 1 = q ^ 3 + q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

private theorem two_le_natCard_divisionRing [Finite F] : 2 ≤ Nat.card F := by
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  omega

private theorem finite_submodule [Finite F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : Finite (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective

private theorem natCard_subset_le {α : Type*} [Finite α] {s t : Set α} (hst : s ⊆ t) :
    Nat.card s ≤ Nat.card t := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hst (Set.toFinite t)

private theorem natCard_union_le {α : Type*} (s t : Set α) :
    Nat.card (s ∪ t : Set α) ≤ Nat.card s + Nat.card t := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_union_le s t

private theorem natCard_biUnion_le_sum {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    Nat.card (⋃ i ∈ s, f i : Set α) ≤ ∑ i ∈ s, Nat.card (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hset : (⋃ i ∈ insert a s, f i : Set α) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hset]
    exact (natCard_union_le (f a) _).trans (Nat.add_le_add_left ih _)

private theorem natCard_iUnion_le_sum {α ι : Type*} [Fintype ι] (f : ι → Set α) :
    Nat.card (⋃ i : ι, f i : Set α) ≤ ∑ i : ι, Nat.card (f i) := by
  have hset : (⋃ i : ι, f i : Set α) = ⋃ i ∈ (Finset.univ : Finset ι), f i := by
    ext x; simp
  rw [hset]
  exact natCard_biUnion_le_sum Finset.univ f

private theorem natCard_iUnion_le_mul {α ι : Type*} [Finite ι] (f : ι → Set α)
    {c : ℕ} (hc : ∀ i, Nat.card (f i) ≤ c) :
    Nat.card (⋃ i : ι, f i : Set α) ≤ Nat.card ι * c := by
  have : Fintype ι := Fintype.ofFinite ι
  calc
    Nat.card (⋃ i : ι, f i : Set α) ≤ ∑ i : ι, Nat.card (f i) := natCard_iUnion_le_sum f
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ ↦ hc i
    _ = Fintype.card ι * c := by simp
    _ = Nat.card ι * c := by rw [Nat.card_eq_fintype_card]

private theorem exists_nonzero_mem_of_not_disjoint {A B : Submodule F W} (h : ¬ Disjoint A B) :
    ∃ v : W, v ∈ A ∧ v ∈ B ∧ v ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro v hv
  exact hno v hv.1 hv.2

private theorem comap_mkQ_map_mkQ_sup (L A : Submodule F W) :
    ((A ⊔ L).map L.mkQ).comap L.mkQ = A ⊔ L := by
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ]
  exact sup_eq_left.mpr le_sup_right

private theorem map_comap_subtype_eq {S A : Submodule F W} (hAS : A ≤ S) :
    (A.comap S.subtype).map S.subtype = A :=
  Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])

private theorem finrank_comap_subtype_eq {S A : Submodule F W} (hAS : A ≤ S) :
    Module.finrank F ↥(A.comap S.subtype) = Module.finrank F A := by
  rw [← Submodule.finrank_map_subtype_eq S (A.comap S.subtype), map_comap_subtype_eq hAS]

private theorem le_comap_mkQ (L : Submodule F W) (U : Submodule F (W ⧸ L)) :
    L ≤ U.comap L.mkQ := by
  intro x hx
  change L.mkQ x ∈ U
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]
  exact U.zero_mem

variable [FiniteDimensional F W]

private theorem finrank_pos_of_not_disjoint {A B : Submodule F W} (h : ¬ Disjoint A B) :
    0 < Module.finrank F ↥(A ⊓ B) := by
  by_contra h0
  exact h (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)))

private theorem exists_point_le_inf_of_not_disjoint {A B : Submodule F W} (h : ¬ Disjoint A B) :
    ∃ Q : Submodule F W, Q ≤ A ∧ Q ≤ B ∧ Module.finrank F Q = 1 := by
  have hpos := finrank_pos_of_not_disjoint h
  obtain ⟨Q, hQle, hQdim⟩ := Submodule.exists_le_and_finrank_eq (A ⊓ B) (h := 1) (by omega)
  exact ⟨Q, hQle.trans inf_le_left, hQle.trans inf_le_right, hQdim⟩

private theorem disjoint_of_finrank_one_of_not_le {P A : Submodule F W}
    (hP : Module.finrank F P = 1) (hPA : ¬ P ≤ A) : Disjoint P A := by
  by_contra hnd
  have hpos := finrank_pos_of_not_disjoint hnd
  have hle : Module.finrank F ↥(P ⊓ A) ≤ 1 := by
    have := Submodule.finrank_mono (inf_le_left : P ⊓ A ≤ P)
    omega
  have heq : P ⊓ A = P := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  exact hPA (heq ▸ inf_le_right)

private theorem finrank_sup_eq_two_of_disjoint_points {P Q : Submodule F W}
    (hP : Module.finrank F P = 1) (hQ : Module.finrank F Q = 1) (hd : Disjoint P Q) :
    Module.finrank F ↥(P ⊔ Q) = 2 := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have h0 : Module.finrank F ↥(P ⊓ Q) = 0 := by rw [hd.eq_bot]; simp
  omega

private theorem finrank_quotient_eq_four (hW : Module.finrank F W = 6)
    {L : Submodule F W} (hL : Module.finrank F L = 2) :
    Module.finrank F (W ⧸ L) = 4 := by
  have hq := Submodule.finrank_quotient_add_finrank L
  omega

private theorem finrank_map_mkQ_add {L M : Submodule F W} (hLM : L ≤ M) :
    Module.finrank F ↥(M.map L.mkQ) + Module.finrank F L = Module.finrank F M := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (L.mkQ.domRestrict M)
  have hrange : LinearMap.range (L.mkQ.domRestrict M) = M.map L.mkQ := by
    ext x
    simp [Submodule.mem_map]
  have hker : LinearMap.ker (L.mkQ.domRestrict M) = L.comap M.subtype := by
    ext ⟨x, hx⟩
    simp [LinearMap.mem_ker]
  rw [hrange, hker, finrank_comap_subtype_eq hLM] at hrn
  exact hrn

private theorem finrank_comap_mkQ (L : Submodule F W) (U : Submodule F (W ⧸ L)) :
    Module.finrank F ↥(U.comap L.mkQ) = Module.finrank F U + Module.finrank F L := by
  have hmap : (U.comap L.mkQ).map L.mkQ = U :=
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective L) U
  have h := finrank_map_mkQ_add (le_comap_mkQ L U)
  rw [hmap] at h
  omega

private theorem finrank_map_mkQ_sup_eq_two {L A : Submodule F W}
    (hL : Module.finrank F L = 2) (hA : Module.finrank F A = 3)
    (hinf : Module.finrank F ↥(A ⊓ L) = 1) :
    Module.finrank F ↥((A ⊔ L).map L.mkQ) = 2 := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A L
  have hq := finrank_map_mkQ_add (le_sup_right : L ≤ A ⊔ L)
  omega

private theorem not_disjoint_map_mkQ_sup {L P₁ P₂ A₁ A₂ : Submodule F W}
    (hP₁ : Module.finrank F P₁ = 1) (hP₂ : Module.finrank F P₂ = 1) (hne : P₁ ≠ P₂)
    (h1 : A₁ ⊓ L = P₁) (h2 : A₂ ⊓ L = P₂) (hnd : ¬ Disjoint A₁ A₂) :
    ¬ Disjoint ((A₁ ⊔ L).map L.mkQ) ((A₂ ⊔ L).map L.mkQ) := by
  obtain ⟨v, hv1, hv2, hv0⟩ := exists_nonzero_mem_of_not_disjoint hnd
  have hvL : v ∉ L := by
    intro hvL
    have hp1 : v ∈ P₁ := h1 ▸ ⟨hv1, hvL⟩
    have hp2 : v ∈ P₂ := h2 ▸ ⟨hv2, hvL⟩
    have hnotle : ¬ P₁ ≤ P₂ := fun hle ↦
      hne (Submodule.eq_of_le_of_finrank_eq hle (by omega))
    have hd : Disjoint P₁ P₂ := disjoint_of_finrank_one_of_not_le hP₁ hnotle
    have hbot : v ∈ (⊥ : Submodule F W) := hd.eq_bot ▸ (⟨hp1, hp2⟩ : v ∈ P₁ ⊓ P₂)
    exact hv0 ((Submodule.mem_bot F).mp hbot)
  intro hd
  have hmem1 : L.mkQ v ∈ (A₁ ⊔ L).map L.mkQ :=
    Submodule.mem_map_of_mem (Submodule.mem_sup_left hv1)
  have hmem2 : L.mkQ v ∈ (A₂ ⊔ L).map L.mkQ :=
    Submodule.mem_map_of_mem (Submodule.mem_sup_left hv2)
  have hbot : L.mkQ v ∈ (⊥ : Submodule F (W ⧸ L)) :=
    hd.eq_bot ▸ (⟨hmem1, hmem2⟩ : L.mkQ v ∈ (A₁ ⊔ L).map L.mkQ ⊓ (A₂ ⊔ L).map L.mkQ)
  exact hvL ((Submodule.Quotient.mk_eq_zero L).mp ((Submodule.mem_bot F).mp hbot))

private theorem finrank_inf_solid_eq_two
    {L S B : Submodule F W} (hL : Module.finrank F L = 2) (hS : Module.finrank F S = 4)
    (hLS : L ≤ S) (hB : Module.finrank F B = 3) (hdisj : Disjoint B L) (hSle : S ≤ B ⊔ L) :
    Module.finrank F ↥(B ⊓ S) = 2 := by
  have hBL : Module.finrank F ↥(B ⊔ L) = 5 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B L
    have h0 : Module.finrank F ↥(B ⊓ L) = 0 := by rw [hdisj.eq_bot]; simp
    omega
  have hBS_le : Module.finrank F ↥(B ⊔ S) ≤ 5 := by
    have := Submodule.finrank_mono (sup_le le_sup_left hSle)
    omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B S
  have hinf_le : Module.finrank F ↥(B ⊓ S) ≤ 3 := by
    have := Submodule.finrank_mono (inf_le_left : B ⊓ S ≤ B)
    omega
  by_contra hne2
  have hinf3 : Module.finrank F ↥(B ⊓ S) = 3 := by omega
  have hBS : B ≤ S := by
    have heq : B ⊓ S = B := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    exact heq ▸ inf_le_right
  have h54 := Submodule.finrank_mono (sup_le hBS hLS)
  omega

end Helpers

variable {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
  [FiniteDimensional F W]

private theorem natCard_fiber_le_sq {L P : Submodule F W}
    (hL : Module.finrank F L = 2) (hPL : P ≤ L) (hP : Module.finrank F P = 1)
    {U : Submodule F (W ⧸ L)} (hU : Module.finrank F U = 2) :
    Nat.card {A : Submodule F W |
      Module.finrank F A = 3 ∧ A ⊓ L = P ∧ (A ⊔ L).map L.mkQ = U} ≤ Nat.card F ^ 2 := by
  set S : Submodule F W := U.comap L.mkQ
  have hS : Module.finrank F S = 4 := by
    rw [finrank_comap_mkQ, hU, hL]
  have hLS : L ≤ S := le_comap_mkQ L U
  set a : Submodule F S := L.comap S.subtype
  set w : Submodule F S := P.comap S.subtype
  have hwa : w ≤ a := Submodule.comap_mono hPL
  have ha : Module.finrank F a = 2 := by rw [finrank_comap_subtype_eq hLS, hL]
  have hw : Module.finrank F w = 1 := by rw [finrank_comap_subtype_eq (hPL.trans hLS), hP]
  have : Finite (Submodule F S) := finite_submodule
  let f : {A : Submodule F W //
      Module.finrank F A = 3 ∧ A ⊓ L = P ∧ (A ⊔ L).map L.mkQ = U} →
      {b : Submodule F S // Module.finrank F b = Module.finrank F w + 2 ∧ b ⊓ a = w} :=
    fun ⟨A, hAdim, hAinf, hAmap⟩ ↦
      have hAS : A ≤ S := by
        have hsup : A ⊔ L = S := by rw [← comap_mkQ_map_mkQ_sup L A, hAmap]
        exact le_sup_left.trans hsup.le
      ⟨A.comap S.subtype, by
        refine ⟨by rw [finrank_comap_subtype_eq hAS, hAdim, hw], ?_⟩
        change A.comap S.subtype ⊓ L.comap S.subtype = P.comap S.subtype
        rw [← Submodule.comap_inf, hAinf]⟩
  have hfinj : Function.Injective f := by
    rintro ⟨A₁, _, _, hmap₁⟩ ⟨A₂, _, _, hmap₂⟩ heq
    have hAS₁ : A₁ ≤ S := by
      have hsup : A₁ ⊔ L = S := by rw [← comap_mkQ_map_mkQ_sup L A₁, hmap₁]
      exact le_sup_left.trans hsup.le
    have hAS₂ : A₂ ≤ S := by
      have hsup : A₂ ⊔ L = S := by rw [← comap_mkQ_map_mkQ_sup L A₂, hmap₂]
      exact le_sup_left.trans hsup.le
    have hcomap : A₁.comap S.subtype = A₂.comap S.subtype := congrArg Subtype.val heq
    have hmaps := congrArg (Submodule.map S.subtype) hcomap
    rw [map_comap_subtype_eq hAS₁, map_comap_subtype_eq hAS₂] at hmaps
    exact Subtype.ext hmaps
  calc
    Nat.card {A : Submodule F W |
        Module.finrank F A = 3 ∧ A ⊓ L = P ∧ (A ⊔ L).map L.mkQ = U}
        ≤ Nat.card {b : Submodule F S //
            Module.finrank F b = Module.finrank F w + 2 ∧ b ⊓ a = w} :=
          Nat.card_le_card_of_injective f hfinj
    _ = qBinom (Nat.card F) (Module.finrank F S - Module.finrank F a) 2 *
          Nat.card F ^ ((Module.finrank F a - Module.finrank F w) * 2) :=
          Submodule.natCard_finrank_eq_add_and_inf_eq a w hwa 2
    _ = Nat.card F ^ 2 := by
          rw [hS, ha, hw]
          simp [qBinom_self]

private theorem natCard_planes_through_line_le (hW : Module.finrank F W = 6)
    {L : Submodule F W} (hL : Module.finrank F L = 2) :
    Nat.card {A : Submodule F W | L ≤ A ∧ Module.finrank F A = 3} ≤
      Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1 := by
  have : Finite (Submodule F W) := finite_submodule
  have hsub : {A : Submodule F W | L ≤ A ∧ Module.finrank F A = 3} ⊆
      {A : Submodule F W | L ≤ A ∧ A ≤ (⊤ : Submodule F W) ∧
        Module.finrank F A = Module.finrank F L + 1} := by
    intro A ⟨hLA, hA⟩
    exact ⟨hLA, le_top, by omega⟩
  calc
    Nat.card {A : Submodule F W | L ≤ A ∧ Module.finrank F A = 3}
        ≤ Nat.card {A : Submodule F W // L ≤ A ∧ A ≤ (⊤ : Submodule F W) ∧
            Module.finrank F A = Module.finrank F L + 1} := natCard_subset_le hsub
    _ = qBinom (Nat.card F) (Module.finrank F (⊤ : Submodule F W) - Module.finrank F L) 1 :=
          Submodule.natCard_le_and_le_and_finrank_eq (le_top : L ≤ ⊤) 1
    _ = Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1 := by
          rw [finrank_top, hW, hL]
          exact qBinom_four_one (Nat.card F)

/-! ### Theorem 1: Blocking-line reduction -/

/-- If a pairwise intersecting family $\mathcal{C}$ of $3$-dimensional subspaces in a
$6$-dimensional left vector space $W$ over a finite division ring $F$ of cardinality $q$ has no
common $1$-dimensional subspace and admits a blocking $2$-dimensional subspace $L$ meeting every
member of $\mathcal{C}$, then $|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$. -/
theorem natCard_planes_le_of_exists_blocking_line
    (hW : Module.finrank F W = 6)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoP : ¬ ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    {L : Submodule F W} (hL : Module.finrank F L = 2)
    (hblock : ∀ A ∈ 𝒞, ¬ Disjoint A L) :
    Nat.card 𝒞 ≤
      Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
        2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have : Finite (Submodule F W) := finite_submodule
  have : Finite (Submodule F (W ⧸ L)) := finite_submodule
  let ι := {P : Submodule F W // P ≤ L ∧ Module.finrank F P = 1}
  have : Fintype ι := Fintype.ofFinite ι
  have hιcard : Fintype.card ι = Nat.card F + 1 := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_le_and_finrank_eq L 1, hL, qBinom_two_one]
  let 𝒞_L : Set (Submodule F W) := {A | A ∈ 𝒞 ∧ L ≤ A}
  let 𝒞_P : ι → Set (Submodule F W) := fun P ↦ {A | A ∈ 𝒞 ∧ A ⊓ L = P.1}
  let 𝒢 : ι → Set (Submodule F (W ⧸ L)) :=
    fun P ↦ (fun A : Submodule F W ↦ (A ⊔ L).map L.mkQ) '' 𝒞_P P
  have hcover : 𝒞 ⊆ 𝒞_L ∪ ⋃ P : ι, 𝒞_P P := by
    intro A hA
    have hpos := finrank_pos_of_not_disjoint (hblock A hA)
    have hle2 : Module.finrank F ↥(A ⊓ L) ≤ 2 := by
      have := Submodule.finrank_mono (inf_le_right : A ⊓ L ≤ L)
      omega
    by_cases h2 : Module.finrank F ↥(A ⊓ L) = 2
    · left
      have heq : A ⊓ L = L := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      exact ⟨hA, heq ▸ inf_le_left⟩
    · right
      have h1 : Module.finrank F ↥(A ⊓ L) = 1 := by omega
      exact Set.mem_iUnion.mpr ⟨⟨A ⊓ L, inf_le_right, h1⟩, hA, rfl⟩
  have h𝒢dim : ∀ P : ι, ∀ U ∈ 𝒢 P, Module.finrank F U = 2 := by
    rintro P U ⟨A, ⟨hA, hinf⟩, rfl⟩
    exact finrank_map_mkQ_sup_eq_two hL (hdim A hA) (hinf ▸ P.2.2)
  have h𝒢cross : ∀ P₁ P₂ : ι, P₁ ≠ P₂ →
      ∀ U₁ ∈ 𝒢 P₁, ∀ U₂ ∈ 𝒢 P₂, ¬ Disjoint U₁ U₂ := by
    rintro P₁ P₂ hne U₁ ⟨A₁, ⟨hA₁, hinf₁⟩, rfl⟩ U₂ ⟨A₂, ⟨hA₂, hinf₂⟩, rfl⟩
    exact not_disjoint_map_mkQ_sup P₁.2.2 P₂.2.2 (fun h ↦ hne (Subtype.ext h))
      hinf₁ hinf₂ (hinter A₁ hA₁ A₂ hA₂)
  have hne_one : ∃ P₁ : ι, (𝒢 P₁).Nonempty := by
    by_contra hnone
    push Not at hnone
    obtain ⟨P₀, hP₀L, hP₀dim⟩ := Submodule.exists_le_and_finrank_eq L (h := 1) (by omega)
    apply hnoP
    refine ⟨P₀, hP₀dim, fun A hA ↦ ?_⟩
    rcases hcover hA with ⟨_, hLA⟩ | hmem
    · exact hP₀L.trans hLA
    · rcases Set.mem_iUnion.mp hmem with ⟨P, hAP⟩
      have hne : (𝒢 P).Nonempty := ⟨(A ⊔ L).map L.mkQ, A, hAP, rfl⟩
      rw [hnone P] at hne
      exact False.elim (hne.ne_empty rfl)
  have hne2 : ∃ P₁ P₂ : ι, P₁ ≠ P₂ ∧ (𝒢 P₁).Nonempty ∧ (𝒢 P₂).Nonempty := by
    obtain ⟨P₁, hP₁ne⟩ := hne_one
    have hexA₂ : ∃ A₂ ∈ 𝒞, ¬ P₁.1 ≤ A₂ := by
      by_contra hall
      push Not at hall
      exact hnoP ⟨P₁.1, P₁.2.2, hall⟩
    obtain ⟨A₂, hA₂, hnotP₁⟩ := hexA₂
    rcases hcover hA₂ with ⟨_, hLA₂⟩ | hmem
    · exact False.elim (hnotP₁ (P₁.2.1.trans hLA₂))
    · rcases Set.mem_iUnion.mp hmem with ⟨P₂, hA₂P₂⟩
      have hne : P₁ ≠ P₂ := by
        rintro rfl
        exact hnotP₁ (hA₂P₂.2 ▸ inf_le_left)
      exact ⟨P₁, P₂, hne, hP₁ne, ⟨(A₂ ⊔ L).map L.mkQ, A₂, hA₂P₂, rfl⟩⟩
  have hsum𝒢 : ∑ P : ι, Nat.card (𝒢 P) ≤
      Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + 2 * Nat.card F + 1 :=
    sum_natCard_crossIntersecting_lines_le (finrank_quotient_eq_four hW hL)
      hιcard h𝒢dim h𝒢cross hne2
  have h𝒞P_le : ∀ P : ι, Nat.card (𝒞_P P) ≤ Nat.card (𝒢 P) * Nat.card F ^ 2 := by
    intro P
    have hsub : 𝒞_P P ⊆ ⋃ U : 𝒢 P,
        {A : Submodule F W |
          Module.finrank F A = 3 ∧ A ⊓ L = P.1 ∧ (A ⊔ L).map L.mkQ = U.1} := by
      intro A hA
      exact Set.mem_iUnion.mpr ⟨⟨(A ⊔ L).map L.mkQ, A, hA, rfl⟩,
        hdim A hA.1, hA.2, rfl⟩
    exact (natCard_subset_le hsub).trans
      (natCard_iUnion_le_mul _ fun U ↦ natCard_fiber_le_sq hL P.2.1 P.2.2 (h𝒢dim P U.1 U.2))
  have h𝒞L_le : Nat.card 𝒞_L ≤ Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1 :=
    (natCard_subset_le (s := 𝒞_L) (t := {A : Submodule F W | L ≤ A ∧ Module.finrank F A = 3})
      fun A hA ↦ ⟨hA.2, hdim A hA.1⟩).trans (natCard_planes_through_line_le hW hL)
  have hsumP : Nat.card (⋃ P : ι, 𝒞_P P : Set (Submodule F W)) ≤
      (∑ P : ι, Nat.card (𝒢 P)) * Nat.card F ^ 2 := by
    calc
      Nat.card (⋃ P : ι, 𝒞_P P : Set (Submodule F W))
          ≤ ∑ P : ι, Nat.card (𝒞_P P) := natCard_iUnion_le_sum 𝒞_P
      _ ≤ ∑ P : ι, Nat.card (𝒢 P) * Nat.card F ^ 2 := Finset.sum_le_sum fun P _ ↦ h𝒞P_le P
      _ = (∑ P : ι, Nat.card (𝒢 P)) * Nat.card F ^ 2 := (Finset.sum_mul _ _ _).symm
  have htot : Nat.card 𝒞 ≤ Nat.card 𝒞_L + (∑ P : ι, Nat.card (𝒢 P)) * Nat.card F ^ 2 :=
    ((natCard_subset_le hcover).trans (natCard_union_le _ _)).trans (Nat.add_le_add_left hsumP _)
  have hmul : (∑ P : ι, Nat.card (𝒢 P)) * Nat.card F ^ 2 ≤
      (Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + 2 * Nat.card F + 1) * Nat.card F ^ 2 :=
    Nat.mul_le_mul_right _ hsum𝒢
  nlinarith

/-! ### Theorems 2, 3, and 4: Line-degree and point-degree bounds -/

/-- If a pairwise intersecting family $\mathcal{C}$ of $3$-dimensional subspaces in a
finite-dimensional left vector space $W$ over a finite division ring $F$ of cardinality $q$ admits
no blocking $2$-dimensional subspace, then every $2$-dimensional subspace $L \le W$ lies in at
most $q^2 + q + 1$ members of $\mathcal{C}$. -/
theorem lineDeg_le_of_no_blocking_line
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoL : ¬ ∃ L : Submodule F W, Module.finrank F L = 2 ∧ ∀ A ∈ 𝒞, ¬ Disjoint A L)
    {L : Submodule F W} (hL : Module.finrank F L = 2) :
    Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤
      Nat.card F ^ 2 + Nat.card F + 1 := by
  have : Finite (Submodule F W) := finite_submodule
  have hex : ∃ A_L ∈ 𝒞, Disjoint A_L L := by
    by_contra hall
    push Not at hall
    exact hnoL ⟨L, hL, hall⟩
  obtain ⟨A_L, hAL_mem, hAL_disj⟩ := hex
  have hAL_dim : Module.finrank F A_L = 3 := hdim A_L hAL_mem
  have hinf_one : ∀ A ∈ 𝒞, L ≤ A → Module.finrank F ↥(A ⊓ A_L) = 1 := by
    intro A hA hLA
    have hpos := finrank_pos_of_not_disjoint (hinter A hA A_L hAL_mem)
    have hdisj' : Disjoint L (A ⊓ A_L) := hAL_disj.symm.mono_right inf_le_right
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L (A ⊓ A_L)
    have h0 : Module.finrank F ↥(L ⊓ (A ⊓ A_L)) = 0 := by rw [hdisj'.eq_bot]; simp
    have hle : Module.finrank F ↥(L ⊔ (A ⊓ A_L)) ≤ 3 := by
      have := Submodule.finrank_mono (sup_le hLA (inf_le_left : A ⊓ A_L ≤ A))
      have := hdim A hA
      omega
    omega
  have hsup_eq : ∀ A ∈ 𝒞, L ≤ A → L ⊔ (A ⊓ A_L) = A := by
    intro A hA hLA
    have h1 := hinf_one A hA hLA
    have hdisj' : Disjoint L (A ⊓ A_L) := hAL_disj.symm.mono_right inf_le_right
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L (A ⊓ A_L)
    have h0 : Module.finrank F ↥(L ⊓ (A ⊓ A_L)) = 0 := by rw [hdisj'.eq_bot]; simp
    have := hdim A hA
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hLA inf_le_left) (by omega)
  let f : {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} →
      {Q : Submodule F W // Q ≤ A_L ∧ Module.finrank F Q = 1} :=
    fun ⟨A, hA, hLA⟩ ↦ ⟨A ⊓ A_L, inf_le_right, hinf_one A hA hLA⟩
  have hfinj : Function.Injective f := by
    rintro ⟨A₁, hA₁, hLA₁⟩ ⟨A₂, hA₂, hLA₂⟩ heq
    have hinf : A₁ ⊓ A_L = A₂ ⊓ A_L := congrArg Subtype.val heq
    apply Subtype.ext
    change A₁ = A₂
    rw [← hsup_eq A₁ hA₁ hLA₁, ← hsup_eq A₂ hA₂ hLA₂, hinf]
  calc
    Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A}
        ≤ Nat.card {Q : Submodule F W // Q ≤ A_L ∧ Module.finrank F Q = 1} :=
          Nat.card_le_card_of_injective f hfinj
    _ = qBinom (Nat.card F) (Module.finrank F A_L) 1 :=
          Submodule.natCard_le_and_finrank_eq A_L 1
    _ = Nat.card F ^ 2 + Nat.card F + 1 := by rw [hAL_dim, qBinom_three_one]

/-- If a pairwise intersecting family $\mathcal{C}$ of $3$-dimensional subspaces has no common
$1$-dimensional subspace and every $2$-dimensional subspace lies in at most $m$ members of
$\mathcal{C}$, then every $1$-dimensional subspace $P$ lies in at most $m(q^2 + q + 1)$ members
of $\mathcal{C}$. -/
theorem pointDeg_le_of_lineDeg_le
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoP : ¬ ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    {m : ℕ} (hline : ∀ L : Submodule F W, Module.finrank F L = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ m)
    {P : Submodule F W} (hP : Module.finrank F P = 1) :
    Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤
      m * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have : Finite (Submodule F W) := finite_submodule
  have hex : ∃ A₁ ∈ 𝒞, ¬ P ≤ A₁ := by
    by_contra hall
    push Not at hall
    exact hnoP ⟨P, hP, hall⟩
  obtain ⟨A₁, hA₁, hPA₁⟩ := hex
  have hdisj : Disjoint P A₁ := disjoint_of_finrank_one_of_not_le hP hPA₁
  let ι := {Q : Submodule F W // Q ≤ A₁ ∧ Module.finrank F Q = 1}
  have hcover : {A : Submodule F W | A ∈ 𝒞 ∧ P ≤ A} ⊆
      ⋃ Q : ι, {A : Submodule F W | A ∈ 𝒞 ∧ P ⊔ Q.1 ≤ A} := by
    intro A ⟨hA, hPA⟩
    obtain ⟨Q, hQA, hQA₁, hQdim⟩ := exists_point_le_inf_of_not_disjoint (hinter A hA A₁ hA₁)
    exact Set.mem_iUnion.mpr ⟨⟨Q, hQA₁, hQdim⟩, hA, sup_le hPA hQA⟩
  have hterm : ∀ Q : ι, Nat.card {A : Submodule F W | A ∈ 𝒞 ∧ P ⊔ Q.1 ≤ A} ≤ m := fun Q ↦
    hline (P ⊔ Q.1) (finrank_sup_eq_two_of_disjoint_points hP Q.2.2 (hdisj.mono_right Q.2.1))
  calc
    Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A}
        ≤ Nat.card (⋃ Q : ι, {A : Submodule F W | A ∈ 𝒞 ∧ P ⊔ Q.1 ≤ A} : Set (Submodule F W)) :=
          natCard_subset_le hcover
    _ ≤ Nat.card ι * m := natCard_iUnion_le_mul _ hterm
    _ = m * (Nat.card F ^ 2 + Nat.card F + 1) := by
          rw [Submodule.natCard_le_and_finrank_eq A₁ 1, hdim A₁ hA₁, qBinom_three_one, mul_comm]

/-- If a pairwise intersecting family $\mathcal{C}$ of $3$-dimensional subspaces has no common
$1$-dimensional subspace and every $2$-dimensional subspace lies in at most $q$ members of
$\mathcal{C}$, then $|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$. -/
theorem natCard_planes_le_of_lineDeg_le
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoP : ¬ ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    (hline : ∀ L : Submodule F W, Module.finrank F L = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ Nat.card F) :
    Nat.card 𝒞 ≤
      Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
        2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have : Finite (Submodule F W) := finite_submodule
  by_cases hempty : 𝒞 = ∅
  · subst hempty; simp
  · obtain ⟨A₀, hA₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    let ι := {P : Submodule F W // P ≤ A₀ ∧ Module.finrank F P = 1}
    have hcover : 𝒞 ⊆ ⋃ P : ι, {A : Submodule F W | A ∈ 𝒞 ∧ P.1 ≤ A} := by
      intro A hA
      obtain ⟨P, hPA, hPA₀, hPdim⟩ := exists_point_le_inf_of_not_disjoint (hinter A hA A₀ hA₀)
      exact Set.mem_iUnion.mpr ⟨⟨P, hPA₀, hPdim⟩, hA, hPA⟩
    have hterm : ∀ P : ι, Nat.card {A : Submodule F W | A ∈ 𝒞 ∧ P.1 ≤ A} ≤
        Nat.card F * (Nat.card F ^ 2 + Nat.card F + 1) :=
      fun P ↦ pointDeg_le_of_lineDeg_le hdim hinter hnoP hline P.2.2
    have hle : Nat.card 𝒞 ≤
        (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F * (Nat.card F ^ 2 + Nat.card F + 1)) := by
      calc
        Nat.card 𝒞
            ≤ Nat.card (⋃ P : ι, {A : Submodule F W | A ∈ 𝒞 ∧ P.1 ≤ A} : Set (Submodule F W)) :=
              natCard_subset_le hcover
        _ ≤ Nat.card ι * (Nat.card F * (Nat.card F ^ 2 + Nat.card F + 1)) :=
              natCard_iUnion_le_mul _ hterm
        _ = (Nat.card F ^ 2 + Nat.card F + 1) *
              (Nat.card F * (Nat.card F ^ 2 + Nat.card F + 1)) := by
              rw [Submodule.natCard_le_and_finrank_eq A₀ 1, hdim A₀ hA₀, qBinom_three_one]
    have hpol :
        (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F * (Nat.card F ^ 2 + Nat.card F + 1)) + 1 =
          Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
            2 * Nat.card F ^ 2 + Nat.card F + 1 := by ring
    omega

/-! ### Private helpers for the collinear-pencil reduction -/

private theorem mem_of_collinear_pencil
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    {L S : Submodule F W} (hL : Module.finrank F L = 2) (hS : Module.finrank F S = 4)
    (hLS : L ≤ S)
    (hcardL : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} = Nat.card F + 1)
    (hleS : ∀ A ∈ 𝒞, L ≤ A → A ≤ S)
    {A : Submodule F W} (hLA : L ≤ A) (hAS : A ≤ S) (hAdim : Module.finrank F A = 3) :
    A ∈ 𝒞 := by
  have : Finite (Submodule F W) := finite_submodule
  let s : Set (Submodule F W) := {X | X ∈ 𝒞 ∧ L ≤ X}
  let t : Set (Submodule F W) :=
    {X | L ≤ X ∧ X ≤ S ∧ Module.finrank F X = Module.finrank F L + 1}
  have hst : s ⊆ t := fun X ⟨hX, hLX⟩ ↦ ⟨hLX, hleS X hX hLX, by rw [hdim X hX, hL]⟩
  have hcard_t : Nat.card t = Nat.card F + 1 := by
    change Nat.card {X : Submodule F W //
      L ≤ X ∧ X ≤ S ∧ Module.finrank F X = Module.finrank F L + 1} = Nat.card F + 1
    rw [Submodule.natCard_le_and_le_and_finrank_eq hLS 1, hS, hL]
    exact qBinom_two_one (Nat.card F)
  have hncard : t.ncard ≤ s.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard_t]
    exact le_of_eq hcardL.symm
  have heq : s = t := Set.eq_of_subset_of_ncard_le hst hncard (Set.toFinite t)
  have hAt : A ∈ t := ⟨hLA, hAS, by rw [hAdim, hL]⟩
  rw [← heq] at hAt
  exact hAt.1

private theorem solid_le_sup_of_disjoint_pencil
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    {L S : Submodule F W} (hL : Module.finrank F L = 2) (hS : Module.finrank F S = 4)
    (hLS : L ≤ S)
    (hcardL : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} = Nat.card F + 1)
    (hleS : ∀ A ∈ 𝒞, L ≤ A → A ≤ S)
    {B : Submodule F W} (hB : B ∈ 𝒞) (hdisj : Disjoint B L) :
    S ≤ B ⊔ L := by
  intro v hvS
  by_cases hvL : v ∈ L
  · exact Submodule.mem_sup_right hvL
  · have hv0 : v ≠ 0 := fun h0 ↦ hvL (h0 ▸ L.zero_mem)
    set A : Submodule F W := L ⊔ F ∙ v
    have hdisjLv : Disjoint L (F ∙ v) := by
      rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxL, hxv⟩
      rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hv' : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        exact hvL (hv' ▸ L.smul_mem c⁻¹ hxL)
    have hAdim : Module.finrank F A = 3 := by
      have hgrass : Module.finrank F A + Module.finrank F ↥(L ⊓ F ∙ v) =
          Module.finrank F L + Module.finrank F ↥(F ∙ v) :=
        Submodule.finrank_sup_add_finrank_inf_eq L (F ∙ v)
      have h0 : Module.finrank F ↥(L ⊓ F ∙ v) = 0 := by rw [hdisjLv.eq_bot]; simp
      have hspan : Module.finrank F ↥(F ∙ v) = 1 := finrank_span_singleton hv0
      omega
    have hA_mem : A ∈ 𝒞 :=
      mem_of_collinear_pencil hdim hL hS hLS hcardL hleS le_sup_left
        (sup_le hLS (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS))) hAdim
    obtain ⟨w, hwB, hwA, hw0⟩ := exists_nonzero_mem_of_not_disjoint (hinter B hB A hA_mem)
    rcases Submodule.mem_sup.mp hwA with ⟨l, hlL, u, hu, hlu⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      intro hc0
      have hwL : w ∈ L := by rw [← hlu, hc0, zero_smul, add_zero]; exact hlL
      have hbot : w ∈ (⊥ : Submodule F W) := hdisj.eq_bot ▸ (⟨hwB, hwL⟩ : w ∈ B ⊓ L)
      exact hw0 ((Submodule.mem_bot F).mp hbot)
    have hwl : w - l = c • v := by rw [← hlu]; abel
    have hv_eq : v = c⁻¹ • (w - l) := by rw [hwl, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hv_eq]
    exact (B ⊔ L).smul_mem c⁻¹
      ((B ⊔ L).sub_mem (Submodule.mem_sup_left hwB) (Submodule.mem_sup_right hlL))

private theorem natCard_disjoint_lines_in_solid
    {L S : Submodule F W} (hL : Module.finrank F L = 2) (hS : Module.finrank F S = 4)
    (hLS : L ≤ S) :
    Nat.card {M : Submodule F W // M ≤ S ∧ Module.finrank F M = 2 ∧ Disjoint M L} ≤
      Nat.card F ^ 4 := by
  have : Finite (Submodule F S) := finite_submodule
  set a : Submodule F S := L.comap S.subtype
  have ha : Module.finrank F a = 2 := by rw [finrank_comap_subtype_eq hLS, hL]
  let f : {M : Submodule F W // M ≤ S ∧ Module.finrank F M = 2 ∧ Disjoint M L} →
      {b : Submodule F S //
        Module.finrank F b = Module.finrank F (⊥ : Submodule F S) + 2 ∧ b ⊓ a = ⊥} :=
    fun ⟨M, hMS, hMdim, hMdisj⟩ ↦
      ⟨M.comap S.subtype, by
        refine ⟨by rw [finrank_comap_subtype_eq hMS, hMdim, finrank_bot, zero_add], ?_⟩
        change M.comap S.subtype ⊓ L.comap S.subtype = ⊥
        rw [← Submodule.comap_inf, hMdisj.eq_bot, Submodule.comap_bot, Submodule.ker_subtype]⟩
  have hfinj : Function.Injective f := by
    rintro ⟨M₁, hM₁S, _, _⟩ ⟨M₂, hM₂S, _, _⟩ heq
    have hcomap : M₁.comap S.subtype = M₂.comap S.subtype := congrArg Subtype.val heq
    have hmaps := congrArg (Submodule.map S.subtype) hcomap
    rw [map_comap_subtype_eq hM₁S, map_comap_subtype_eq hM₂S] at hmaps
    exact Subtype.ext hmaps
  calc
    Nat.card {M : Submodule F W // M ≤ S ∧ Module.finrank F M = 2 ∧ Disjoint M L}
        ≤ Nat.card {b : Submodule F S //
            Module.finrank F b = Module.finrank F (⊥ : Submodule F S) + 2 ∧ b ⊓ a = ⊥} :=
          Nat.card_le_card_of_injective f hfinj
    _ = qBinom (Nat.card F) (Module.finrank F S - Module.finrank F a) 2 *
          Nat.card F ^ ((Module.finrank F a - Module.finrank F (⊥ : Submodule F S)) * 2) :=
          Submodule.natCard_finrank_eq_add_and_inf_eq a ⊥ bot_le 2
    _ = Nat.card F ^ 4 := by
          rw [hS, ha, finrank_bot]
          simp [qBinom_self]

private theorem natCard_disjoint_part_le
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hline : ∀ M : Submodule F W, Module.finrank F M = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ M ≤ A} ≤ Nat.card F + 1)
    {L S : Submodule F W} (hL : Module.finrank F L = 2) (hS : Module.finrank F S = 4)
    (hLS : L ≤ S)
    (hcardL : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} = Nat.card F + 1)
    (hleS : ∀ A ∈ 𝒞, L ≤ A → A ≤ S) :
    Nat.card {B : Submodule F W | B ∈ 𝒞 ∧ Disjoint B L} ≤
      Nat.card F ^ 4 * (Nat.card F + 1) := by
  have : Finite (Submodule F W) := finite_submodule
  let ι := {M : Submodule F W // M ≤ S ∧ Module.finrank F M = 2 ∧ Disjoint M L}
  have hcover : {B : Submodule F W | B ∈ 𝒞 ∧ Disjoint B L} ⊆
      ⋃ M : ι, {B : Submodule F W | B ∈ 𝒞 ∧ M.1 ≤ B} := by
    intro B ⟨hB, hdisj⟩
    have hSle := solid_le_sup_of_disjoint_pencil hdim hinter hL hS hLS hcardL hleS hB hdisj
    have hBSdim := finrank_inf_solid_eq_two hL hS hLS (hdim B hB) hdisj hSle
    have hBSdisj : Disjoint (B ⊓ S) L := hdisj.mono_left inf_le_left
    exact Set.mem_iUnion.mpr ⟨⟨B ⊓ S, inf_le_right, hBSdim, hBSdisj⟩, hB, inf_le_left⟩
  calc
    Nat.card {B : Submodule F W | B ∈ 𝒞 ∧ Disjoint B L}
        ≤ Nat.card (⋃ M : ι, {B : Submodule F W | B ∈ 𝒞 ∧ M.1 ≤ B} : Set (Submodule F W)) :=
          natCard_subset_le hcover
    _ ≤ Nat.card ι * (Nat.card F + 1) :=
          natCard_iUnion_le_mul _ fun M ↦ hline M.1 M.2.2.1
    _ ≤ Nat.card F ^ 4 * (Nat.card F + 1) :=
          Nat.mul_le_mul_right _ (natCard_disjoint_lines_in_solid hL hS hLS)

private theorem natCard_preimage_planes_le_mul
    {𝒞 : Set (Submodule F W)}
    (hsolid : ∀ S : Submodule F W, Module.finrank F S = 4 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ S} ≤ Nat.card F + 1)
    {L : Submodule F W} (hL : Module.finrank F L = 2)
    {𝒰 : Set (Submodule F (W ⧸ L))} (h𝒰dim : ∀ U ∈ 𝒰, Module.finrank F U = 2)
    {R : Set (Submodule F W)} (hR𝒞 : ∀ A ∈ R, A ∈ 𝒞)
    (hRmap : ∀ A ∈ R, (A ⊔ L).map L.mkQ ∈ 𝒰) :
    Nat.card R ≤ Nat.card 𝒰 * (Nat.card F + 1) := by
  have : Finite (Submodule F W) := finite_submodule
  have : Finite (Submodule F (W ⧸ L)) := finite_submodule
  have hcover : R ⊆ ⋃ U : 𝒰, {A : Submodule F W | A ∈ 𝒞 ∧ A ≤ U.1.comap L.mkQ} := by
    intro A hA
    refine Set.mem_iUnion.mpr ⟨⟨(A ⊔ L).map L.mkQ, hRmap A hA⟩, hR𝒞 A hA, ?_⟩
    rw [comap_mkQ_map_mkQ_sup]
    exact le_sup_left
  have hterm : ∀ U : 𝒰,
      Nat.card {A : Submodule F W | A ∈ 𝒞 ∧ A ≤ U.1.comap L.mkQ} ≤ Nat.card F + 1 := by
    intro U
    exact hsolid (U.1.comap L.mkQ) (by rw [finrank_comap_mkQ, h𝒰dim U.1 U.2, hL])
  exact (natCard_subset_le hcover).trans (natCard_iUnion_le_mul _ hterm)

private theorem poly_branch1_le {q : ℕ} (hq : 2 ≤ q) :
    q ^ 4 * (q + 1) + 2 * ((q + 1) * (q ^ 2 + q + 1)) ≤
      q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h :
      (2 + r) ^ 5 + 2 * (2 + r) ^ 4 + 3 * (2 + r) ^ 3 + 2 * (2 + r) ^ 2 + (2 + r) + 1 =
        (2 + r) ^ 4 * ((2 + r) + 1) + 2 * (((2 + r) + 1) * ((2 + r) ^ 2 + (2 + r) + 1)) +
          (r ^ 4 + 9 * r ^ 3 + 28 * r ^ 2 + 33 * r + 9) := by ring
  omega

private theorem poly_branch3_le {q : ℕ} (hq : 2 ≤ q) :
    q ^ 4 * (q + 1) + (q + 1) * (q ^ 2 + q + 1) + (q + 1) * (q + 1) ≤
      q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h :
      (2 + r) ^ 5 + 2 * (2 + r) ^ 4 + 3 * (2 + r) ^ 3 + 2 * (2 + r) ^ 2 + (2 + r) + 1 =
        (2 + r) ^ 4 * ((2 + r) + 1) + ((2 + r) + 1) * ((2 + r) ^ 2 + (2 + r) + 1) +
          ((2 + r) + 1) * ((2 + r) + 1) +
          (r ^ 4 + 10 * r ^ 3 + 35 * r ^ 2 + 49 * r + 21) := by ring
  omega

private theorem poly_branch4_le {q : ℕ} (hq : 2 ≤ q) :
    q ^ 4 * (q + 1) + (q + 1) + ((q + 1) ^ 2 + 2) * (q + 1) ≤
      q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h :
      (2 + r) ^ 5 + 2 * (2 + r) ^ 4 + 3 * (2 + r) ^ 3 + 2 * (2 + r) ^ 2 + (2 + r) + 1 =
        (2 + r) ^ 4 * ((2 + r) + 1) + ((2 + r) + 1) +
          (((2 + r) + 1) ^ 2 + 2) * ((2 + r) + 1) +
          (r ^ 4 + 10 * r ^ 3 + 35 * r ^ 2 + 47 * r + 15) := by ring
  omega

/-! ### Theorem 5: Collinear-pencil reduction -/

/-- If a pairwise intersecting family $\mathcal{C}$ of $3$-dimensional subspaces in a
$6$-dimensional left vector space $W$ over a finite division ring $F$ of cardinality $q$ has no
common $1$-dimensional subspace, satisfies line-degree and solid-degree at most $q + 1$, and
contains a full collinear pencil of $q + 1$ planes through a $2$-dimensional subspace $L$ inside a
$4$-dimensional subspace $S \ge L$, then $|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$. -/
theorem natCard_planes_le_of_collinear_pencil
    (hW : Module.finrank F W = 6)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoP : ¬ ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    (hline : ∀ L : Submodule F W, Module.finrank F L = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ Nat.card F + 1)
    (hsolid : ∀ S : Submodule F W, Module.finrank F S = 4 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ S} ≤ Nat.card F + 1)
    {L S : Submodule F W} (hL : Module.finrank F L = 2) (hS : Module.finrank F S = 4)
    (hLS : L ≤ S)
    (hcardL : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} = Nat.card F + 1)
    (hleS : ∀ A ∈ 𝒞, L ≤ A → A ≤ S) :
    Nat.card 𝒞 ≤
      Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
        2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have : Finite (Submodule F W) := finite_submodule
  have : Finite (Submodule F (W ⧸ L)) := finite_submodule
  have hq : 2 ≤ Nat.card F := two_le_natCard_divisionRing (F := F)
  let Part1 : Set (Submodule F W) := {A | A ∈ 𝒞 ∧ ¬ Disjoint A L}
  let Part2 : Set (Submodule F W) := {A | A ∈ 𝒞 ∧ Disjoint A L}
  have hsplit : Nat.card 𝒞 ≤ Nat.card Part1 + Nat.card Part2 :=
    (natCard_subset_le fun A hA ↦ by
      by_cases hd : Disjoint A L
      · exact Or.inr ⟨hA, hd⟩
      · exact Or.inl ⟨hA, hd⟩).trans (natCard_union_le Part1 Part2)
  have hPart2 : Nat.card Part2 ≤ Nat.card F ^ 4 * (Nat.card F + 1) :=
    natCard_disjoint_part_le hdim hinter hline hL hS hLS hcardL hleS
  let ι := {P : Submodule F W // P ≤ L ∧ Module.finrank F P = 1}
  let 𝒞_L : Set (Submodule F W) := {A | A ∈ 𝒞 ∧ L ≤ A}
  let 𝒞_P : ι → Set (Submodule F W) := fun P ↦ {A | A ∈ 𝒞 ∧ A ⊓ L = P.1}
  let 𝒢 : ι → Set (Submodule F (W ⧸ L)) :=
    fun P ↦ (fun A : Submodule F W ↦ (A ⊔ L).map L.mkQ) '' 𝒞_P P
  have hPart1_cover : Part1 ⊆ 𝒞_L ∪ ⋃ P : ι, 𝒞_P P := by
    intro A ⟨hA, hnd⟩
    have hpos := finrank_pos_of_not_disjoint hnd
    have hle2 : Module.finrank F ↥(A ⊓ L) ≤ 2 := by
      have := Submodule.finrank_mono (inf_le_right : A ⊓ L ≤ L)
      omega
    by_cases h2 : Module.finrank F ↥(A ⊓ L) = 2
    · left
      have heq : A ⊓ L = L := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      exact ⟨hA, heq ▸ inf_le_left⟩
    · right
      exact Set.mem_iUnion.mpr ⟨⟨A ⊓ L, inf_le_right, by omega⟩, hA, rfl⟩
  have h𝒢dim : ∀ P : ι, ∀ U ∈ 𝒢 P, Module.finrank F U = 2 := by
    rintro P U ⟨A, ⟨hA, hinf⟩, rfl⟩
    exact finrank_map_mkQ_sup_eq_two hL (hdim A hA) (hinf ▸ P.2.2)
  have h𝒢cross : ∀ P₁ P₂ : ι, P₁ ≠ P₂ →
      ∀ U₁ ∈ 𝒢 P₁, ∀ U₂ ∈ 𝒢 P₂, ¬ Disjoint U₁ U₂ := by
    rintro P₁ P₂ hne U₁ ⟨A₁, ⟨hA₁, hinf₁⟩, rfl⟩ U₂ ⟨A₂, ⟨hA₂, hinf₂⟩, rfl⟩
    exact not_disjoint_map_mkQ_sup P₁.2.2 P₂.2.2 (fun h ↦ hne (Subtype.ext h))
      hinf₁ hinf₂ (hinter A₁ hA₁ A₂ hA₂)
  have hpt : ∀ P : ι, Nat.card {A : Submodule F W | A ∈ 𝒞 ∧ P.1 ≤ A} ≤
      (Nat.card F + 1) * (Nat.card F ^ 2 + Nat.card F + 1) :=
    fun P ↦ pointDeg_le_of_lineDeg_le hdim hinter hnoP hline P.2.2
  have hbranch3 : ∀ P₁ : ι,
      Nat.card (⋃ P : {P : ι // P ≠ P₁}, 𝒢 P.1 : Set (Submodule F (W ⧸ L))) ≤ Nat.card F + 1 →
      Nat.card Part1 ≤ (Nat.card F + 1) * (Nat.card F ^ 2 + Nat.card F + 1) +
        (Nat.card F + 1) * (Nat.card F + 1) := by
    intro P₁ h𝒰card
    let 𝒰 : Set (Submodule F (W ⧸ L)) := ⋃ P : {P : ι // P ≠ P₁}, 𝒢 P.1
    let R : Set (Submodule F W) := ⋃ P : {P : ι // P ≠ P₁}, 𝒞_P P.1
    have hsub : Part1 ⊆ {A | A ∈ 𝒞 ∧ P₁.1 ≤ A} ∪ R := by
      intro A hA
      rcases hPart1_cover hA with ⟨hA𝒞, hLA⟩ | hmem
      · exact Or.inl ⟨hA𝒞, P₁.2.1.trans hLA⟩
      · rcases Set.mem_iUnion.mp hmem with ⟨P, hAP⟩
        by_cases hPP₁ : P = P₁
        · subst hPP₁
          exact Or.inl ⟨hAP.1, hAP.2 ▸ inf_le_left⟩
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨P, hPP₁⟩, hAP⟩)
    have h𝒰dim : ∀ U ∈ 𝒰, Module.finrank F U = 2 := by
      intro U hU
      rcases Set.mem_iUnion.mp hU with ⟨⟨P, _⟩, hUP⟩
      exact h𝒢dim P U hUP
    have hR𝒞 : ∀ A ∈ R, A ∈ 𝒞 := by
      intro A hA
      rcases Set.mem_iUnion.mp hA with ⟨⟨P, _⟩, hAP⟩
      exact hAP.1
    have hRmap : ∀ A ∈ R, (A ⊔ L).map L.mkQ ∈ 𝒰 := by
      intro A hA
      rcases Set.mem_iUnion.mp hA with ⟨⟨P, hne⟩, hAP⟩
      exact Set.mem_iUnion.mpr ⟨⟨P, hne⟩, A, hAP, rfl⟩
    have hRle : Nat.card R ≤ (Nat.card F + 1) * (Nat.card F + 1) :=
      (natCard_preimage_planes_le_mul hsolid hL h𝒰dim hR𝒞 hRmap).trans
        (Nat.mul_le_mul_right _ h𝒰card)
    exact ((natCard_subset_le hsub).trans (natCard_union_le _ _)).trans
      (Nat.add_le_add (hpt P₁) hRle)
  rcases crossIntersecting_lines_union_cases (finrank_quotient_eq_four hW hL) h𝒢dim h𝒢cross with
    ⟨P₁, P₂, hsupp⟩ | ⟨P₀, M', hsubM⟩ | ⟨P₁, h𝒰card⟩ | h𝒰all
  · have hsub : Part1 ⊆ {A | A ∈ 𝒞 ∧ P₁.1 ≤ A} ∪ {A | A ∈ 𝒞 ∧ P₂.1 ≤ A} := by
      intro A hA
      rcases hPart1_cover hA with ⟨hA𝒞, hLA⟩ | hmem
      · exact Or.inl ⟨hA𝒞, P₁.2.1.trans hLA⟩
      · rcases Set.mem_iUnion.mp hmem with ⟨P, hAP⟩
        by_cases h1 : P = P₁
        · subst h1; exact Or.inl ⟨hAP.1, hAP.2 ▸ inf_le_left⟩
        by_cases h2 : P = P₂
        · subst h2; exact Or.inr ⟨hAP.1, hAP.2 ▸ inf_le_left⟩
        have hne : (𝒢 P).Nonempty := ⟨(A ⊔ L).map L.mkQ, A, hAP, rfl⟩
        rw [hsupp P h1 h2] at hne
        exact False.elim (hne.ne_empty rfl)
    have hPart1 : Nat.card Part1 ≤ 2 * ((Nat.card F + 1) * (Nat.card F ^ 2 + Nat.card F + 1)) := by
      have hu := ((natCard_subset_le hsub).trans (natCard_union_le _ _)).trans
        (Nat.add_le_add (hpt P₁) (hpt P₂))
      omega
    exact (hsplit.trans (Nat.add_le_add hPart1 hPart2)).trans (by
      have := poly_branch1_le hq
      omega)
  · have h𝒰sub : (⋃ P : {P : ι // P ≠ P₀}, 𝒢 P.1 : Set (Submodule F (W ⧸ L))) ⊆ {M'} := by
      intro U hU
      rcases Set.mem_iUnion.mp hU with ⟨⟨P, hne⟩, hUP⟩
      exact hsubM P hne hUP
    have h𝒰card :
        Nat.card (⋃ P : {P : ι // P ≠ P₀}, 𝒢 P.1 : Set (Submodule F (W ⧸ L))) ≤
          Nat.card F + 1 := by
      have h1 : Nat.card ({M'} : Set (Submodule F (W ⧸ L))) = 1 := by
        rw [Nat.card_coe_set_eq, Set.ncard_singleton]
      exact (natCard_subset_le h𝒰sub).trans (by omega)
    have hPart1 := hbranch3 P₀ h𝒰card
    exact (hsplit.trans (Nat.add_le_add hPart1 hPart2)).trans (by
      have := poly_branch3_le hq
      omega)
  · have hPart1 := hbranch3 P₁ h𝒰card
    exact (hsplit.trans (Nat.add_le_add hPart1 hPart2)).trans (by
      have := poly_branch3_le hq
      omega)
  · let 𝒰 : Set (Submodule F (W ⧸ L)) := ⋃ P : ι, 𝒢 P
    let R : Set (Submodule F W) := ⋃ P : ι, 𝒞_P P
    have h𝒰dim : ∀ U ∈ 𝒰, Module.finrank F U = 2 := by
      intro U hU
      rcases Set.mem_iUnion.mp hU with ⟨P, hUP⟩
      exact h𝒢dim P U hUP
    have hR𝒞 : ∀ A ∈ R, A ∈ 𝒞 := by
      intro A hA
      rcases Set.mem_iUnion.mp hA with ⟨P, hAP⟩
      exact hAP.1
    have hRmap : ∀ A ∈ R, (A ⊔ L).map L.mkQ ∈ 𝒰 := by
      intro A hA
      rcases Set.mem_iUnion.mp hA with ⟨P, hAP⟩
      exact Set.mem_iUnion.mpr ⟨P, A, hAP, rfl⟩
    have hRle : Nat.card R ≤ ((Nat.card F + 1) ^ 2 + 2) * (Nat.card F + 1) :=
      (natCard_preimage_planes_le_mul hsolid hL h𝒰dim hR𝒞 hRmap).trans
        (Nat.mul_le_mul_right _ h𝒰all)
    have hPart1 : Nat.card Part1 ≤
        (Nat.card F + 1) + ((Nat.card F + 1) ^ 2 + 2) * (Nat.card F + 1) := by
      have h𝒞L : Nat.card 𝒞_L = Nat.card F + 1 := hcardL
      exact ((natCard_subset_le hPart1_cover).trans (natCard_union_le _ _)).trans
        (by rw [h𝒞L]; exact Nat.add_le_add_left hRle _)
    exact (hsplit.trans (Nat.add_le_add hPart1 hPart2)).trans (by
      have := poly_branch4_le hq
      omega)

end PaperLib.Combinatorics.SetFamily
