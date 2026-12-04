module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.GCDMonoid.Finset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TautoSet

/-!
# Arithmetic Matroids: Molecules, Duality, Minors, and the GCD Property

This module develops the foundational theory of finite arithmetic matroids (D'Adderio–Moci 2013,
Brändén–Moci 2014) directly on Mathlib's `_root_.Matroid α`:

- **Molecules** (`PaperLib.Matroid.IsMolecule`): intervals `[X, Y]` decomposing into free elements
  `F` and torsion elements `T` with `M.rk S = M.rk X + (S ∩ F).ncard` for every `X ⊆ S ⊆ Y`,
  together with hereditary submolecule stability and Whitney duality (`IsMolecule.dual`).
- **The alternating signed multiplicity `PaperLib.Matroid.arithRho`**: its specialization on
  molecules, equal-rank intervals, Whitney duality invariance (`arithRho_dual_eq`), contraction
  invariance (`arithRho_contract_eq`), factorization under axiom `(A2)`
  (`mul_arithRho_eq_mul_of_axiom_A2`), and the Brändén–Moci equivalence reducing molecule positivity
  `(P)` to `(P1)` and `(P2)` (`forall_arithRho_nonneg_iff_p1_p2`).
- **Arithmetic matroids** (`PaperLib.Matroid.ArithmeticMatroid`): bundled finite matroids equipped
  with a positive multiplicity function satisfying `(A1)`, `(A2)`, and `(P)`, with constructors
  (`ArithmeticMatroid.ofP1P2`, `ArithmeticMatroid.trivial`), duality (`ArithmeticMatroid.dual`,
  `ArithmeticMatroid.dual_dual`), minors (`ArithmeticMatroid.delete`,
  `ArithmeticMatroid.contract`), bundled isomorphisms (`ArithmeticMatroid.Iso`), and the GCD
  property (`ArithmeticMatroid.HasGCDProperty`, `ArithmeticMatroid.hasGCDProperty_iff_finset_gcd`,
  `ArithmeticMatroid.hasGCDProperty_of_prod_coprime`).
- **Concrete witnesses**: `ArithmeticMatroid.trivial` satisfies `HasGCDProperty`, while a concrete
  arithmetic matroid on `_root_.Matroid.unif 1 2` (`m(∅) = 1, m({0}) = 2, m({1}) = 2,
  m({0, 1}) = 1`) violates `HasGCDProperty`.

## Main definitions

- `PaperLib.Matroid.IsMolecule`: molecules `(X, Y, F, T)` in a matroid `M`.
- `PaperLib.Matroid.arithRho`: alternating signed multiplicity sum `ρ(X, Y)`.
- `PaperLib.Matroid.ArithmeticMatroid`: finite arithmetic matroids satisfying `(A1)`, `(A2)`, `(P)`.
- `PaperLib.Matroid.ArithmeticMatroid.ofP1P2`: constructor from `(A1)`, `(A2)`, `(P1)`, `(P2)`.
- `PaperLib.Matroid.ArithmeticMatroid.dual`, `PaperLib.Matroid.ArithmeticMatroid.delete`,
  `PaperLib.Matroid.ArithmeticMatroid.contract`: duality and minors of arithmetic matroids.
- `PaperLib.Matroid.ArithmeticMatroid.Iso`: bundled isomorphisms of arithmetic matroids.
- `PaperLib.Matroid.ArithmeticMatroid.HasGCDProperty`: the basis-GCD property.
- `PaperLib.Matroid.ArithmeticMatroid.trivial`,
  `PaperLib.Matroid.ArithmeticMatroid.nonGCDWitness`: trivial and non-GCD arithmetic matroids.

## Main results

- `PaperLib.Matroid.IsMolecule.submolecule`, `PaperLib.Matroid.IsMolecule.of_rk_eq`,
  `PaperLib.Matroid.IsMolecule.dual`: structural stability and Whitney duality of molecules.
- `PaperLib.Matroid.arithRho_dual_eq`, `PaperLib.Matroid.arithRho_contract_eq`,
  `PaperLib.Matroid.mul_arithRho_eq_mul_of_axiom_A2`,
  `PaperLib.Matroid.forall_arithRho_nonneg_iff_p1_p2`: invariance, factorization, and the
  Brändén–Moci `(P) ↔ (P1) ∧ (P2)` equivalence.
- `PaperLib.Matroid.ArithmeticMatroid.dual_dual`,
  `PaperLib.Matroid.ArithmeticMatroid.contract_arithRho`: involutivity of duality and contraction
  invariance of `arithRho`.
- `PaperLib.Matroid.ArithmeticMatroid.hasGCDProperty_iff_finset_gcd`,
  `PaperLib.Matroid.ArithmeticMatroid.hasGCDProperty_of_prod_coprime`,
  `PaperLib.Matroid.ArithmeticMatroid.trivial_hasGCDProperty`,
  `PaperLib.Matroid.ArithmeticMatroid.exists_not_hasGCDProperty`: GCD characterizations and
  witnesses.

## References

- M. D'Adderio and L. Moci, *Arithmetic matroids, the Tutte polynomial and toric arrangements*,
  Adv. Math. **232** (2013), 335–367, doi:10.1016/j.aim.2012.09.001.
- P. Brändén and L. Moci, *The multivariate arithmetic Tutte polynomial*,
  Trans. Amer. Math. Soc. **366** (2014), no. 10, 5523–5540, doi:10.1090/s0002-9947-2014-06092-3.
- L. Moci, *A Tutte polynomial for toric arrangements*,
  Trans. Amer. Math. Soc. **364** (2012), no. 2, 1067–1088, doi:10.1090/s0002-9947-2011-05491-7.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford Univ. Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Univ. Press, 1997,
  doi:10.1017/cbo9780511805967.
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Molecules -/

section Molecule

variable {α : Type*} {M : _root_.Matroid α} {X Y F T S F' T' : Set α}

/-- A molecule `(X, Y, F, T)` in a matroid `M` is a ground-set interval `[X, Y]` partitioned into
three pairwise disjoint subsets `X`, `F` (free elements), and `T` (torsion elements) such that
`Y = X ∪ F ∪ T` and `M.rk S = M.rk X + (S ∩ F).ncard` for every `X ⊆ S ⊆ Y`. -/
@[expose] def IsMolecule (M : _root_.Matroid α) (X Y F T : Set α) : Prop :=
  X ⊆ M.E ∧ Y ⊆ M.E ∧ F ⊆ M.E ∧ T ⊆ M.E ∧
    Disjoint X F ∧ Disjoint X T ∧ Disjoint F T ∧
    Y = X ∪ F ∪ T ∧
    ∀ S, X ⊆ S → S ⊆ Y → M.rk S = M.rk X + (S ∩ F).ncard

/-- Unfolding characterization of `PaperLib.Matroid.IsMolecule`. -/
lemma isMolecule_def (M : _root_.Matroid α) (X Y F T : Set α) :
    IsMolecule M X Y F T ↔
      X ⊆ M.E ∧ Y ⊆ M.E ∧ F ⊆ M.E ∧ T ⊆ M.E ∧
        Disjoint X F ∧ Disjoint X T ∧ Disjoint F T ∧
        Y = X ∪ F ∪ T ∧
        ∀ S, X ⊆ S → S ⊆ Y → M.rk S = M.rk X + (S ∩ F).ncard :=
  Iff.rfl

/-- In a molecule `(X, Y, F, T)`, the lower endpoint `X` is contained in `Y`. -/
lemma IsMolecule.subset (h : IsMolecule M X Y F T) : X ⊆ Y := by
  rw [h.2.2.2.2.2.2.2.1]; exact subset_union_left.trans subset_union_left

/-- The rank formula on any subset `S` lying inside a molecule `[X, Y]`. -/
lemma IsMolecule.rk_eq (h : IsMolecule M X Y F T) (hXS : X ⊆ S) (hSY : S ⊆ Y) :
    M.rk S = M.rk X + (S ∩ F).ncard :=
  h.2.2.2.2.2.2.2.2 S hXS hSY

/-- In a molecule `(X, Y, F, T)`, adding `F` increases rank by `F.ncard`. -/
lemma IsMolecule.rk_union_left (h : IsMolecule M X Y F T) :
    M.rk (X ∪ F) = M.rk X + F.ncard := by
  have hXF_Y : X ∪ F ⊆ Y := by rw [h.2.2.2.2.2.2.2.1]; exact subset_union_left
  have hinter : (X ∪ F) ∩ F = F := inter_eq_right.mpr subset_union_right
  rw [h.rk_eq subset_union_left hXF_Y, hinter]

/-- In a molecule `(X, Y, F, T)`, adding `T` does not change rank. -/
lemma IsMolecule.rk_union_right (h : IsMolecule M X Y F T) :
    M.rk (X ∪ T) = M.rk X := by
  have hXT_Y : X ∪ T ⊆ Y := by
    rw [h.2.2.2.2.2.2.2.1]
    exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  have hinter : (X ∪ T) ∩ F = ∅ := by
    rw [union_inter_distrib_right, h.2.2.2.2.1.inter_eq, h.2.2.2.2.2.2.1.symm.inter_eq,
      union_empty]
  rw [h.rk_eq subset_union_left hXT_Y, hinter, ncard_empty, add_zero]

/-- In a molecule `(X, Y, F, T)`, the top set `Y` has rank `M.rk X + F.ncard`. -/
lemma IsMolecule.rk_top (h : IsMolecule M X Y F T) :
    M.rk Y = M.rk X + F.ncard := by
  have hFY : F ⊆ Y := by
    rw [h.2.2.2.2.2.2.2.1]; exact subset_union_right.trans subset_union_left
  rw [h.rk_eq h.subset Subset.rfl, inter_eq_right.mpr hFY]

/-- In a molecule `(X, Y, F, T)`, the set difference `Y \ X` equals `F ∪ T`. -/
lemma IsMolecule.sdiff_eq (h : IsMolecule M X Y F T) : Y \ X = F ∪ T := by
  obtain ⟨_, _, _, _, hXF, hXT, _, hY, _⟩ := h
  rw [hY, union_assoc, union_sdiff_left,
    (disjoint_union_right.mpr ⟨hXF, hXT⟩).symm.sdiff_eq_left]

/-- Any subsets `F' ⊆ F` and `T' ⊆ T` cut out a submolecule `(X, X ∪ F' ∪ T', F', T')`. -/
lemma IsMolecule.submolecule (h : IsMolecule M X Y F T) (hF' : F' ⊆ F) (hT' : T' ⊆ T) :
    IsMolecule M X (X ∪ F' ∪ T') F' T' := by
  obtain ⟨hXE, _, hFE, hTE, hXF, hXT, hFT, hY, hrk⟩ := h
  refine ⟨hXE, union_subset (union_subset hXE (hF'.trans hFE)) (hT'.trans hTE),
    hF'.trans hFE, hT'.trans hTE, hXF.mono_right hF', hXT.mono_right hT', hFT.mono hF' hT',
    rfl, fun S hXS hSY' ↦ ?_⟩
  have hSY : S ⊆ Y := hSY'.trans
    (by rw [hY]; exact union_subset_union (union_subset_union_right X hF') hT')
  have hinter : S ∩ F = S ∩ F' := by
    refine Subset.antisymm (fun e ⟨heS, heF⟩ ↦ ⟨heS, ?_⟩) (inter_subset_inter_right S hF')
    rcases hSY' heS with (heX | heF') | heT'
    · exact (hXF.le_bot ⟨heX, heF⟩).elim
    · exact heF'
    · exact (hFT.le_bot ⟨heF, hT' heT'⟩).elim
  rw [hrk S hXS hSY, hinter]

/-- Every equal-rank interval `X ⊆ Y ⊆ M.E` with `M.rk X = M.rk Y` is a pure-torsion molecule
`(X, Y, ∅, Y \ X)`. -/
lemma IsMolecule.of_rk_eq [RankFinite M] (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) (hrk : M.rk X = M.rk Y) :
    IsMolecule M X Y ∅ (Y \ X) := by
  refine ⟨hXY.trans hYE, hYE, empty_subset M.E, sdiff_subset.trans hYE, disjoint_empty _,
    disjoint_sdiff_self_right, empty_disjoint _,
    by rw [union_empty, union_sdiff_cancel hXY], fun S hXS hSY ↦ ?_⟩
  rw [inter_empty, ncard_empty, add_zero]
  exact le_antisymm ((M.rk_mono hSY).trans hrk.symm.le) (M.rk_mono hXS)

/-- Any molecule `(X, Y, F, T)` in a finite matroid `M` dualizes to a molecule
`(M.E \ Y, M.E \ X, T, F)` in `M✶`, swapping the free and torsion sets. -/
lemma IsMolecule.dual [M.Finite] (h : IsMolecule M X Y F T) :
    IsMolecule M✶ (M.E \ Y) (M.E \ X) T F := by
  have hXY : X ⊆ Y := h.subset
  have hrk_Y : M.rk Y = M.rk X + F.ncard := h.rk_top
  obtain ⟨hXE, hYE, hFE, hTE, hXF, hXT, hFT, hY, hrk⟩ := h
  have hFY : F ⊆ Y := by rw [hY]; exact subset_union_right.trans subset_union_left
  have hTY : T ⊆ Y := by rw [hY]; exact subset_union_right
  refine ⟨sdiff_subset, sdiff_subset, hTE, hFE,
    disjoint_sdiff_left.mono_right hTY, disjoint_sdiff_left.mono_right hFY, hFT.symm, ?_,
    fun S hS_low hS_high ↦ ?_⟩
  · ext e
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨heE, heX⟩
      by_cases heY : e ∈ Y
      · rw [hY] at heY
        rcases heY with (heX' | heF) | heT
        · exact (heX heX').elim
        · exact Or.inr heF
        · exact Or.inl (Or.inr heT)
      · exact Or.inl (Or.inl ⟨heE, heY⟩)
    · rintro ((⟨heE, heY⟩ | heT) | heF)
      · exact ⟨heE, fun heX ↦ heY (hXY heX)⟩
      · exact ⟨hTE heT, fun heX ↦ hXT.le_bot ⟨heX, heT⟩⟩
      · exact ⟨hFE heF, fun heX ↦ hXF.le_bot ⟨heX, heF⟩⟩
  · have hSE : S ⊆ M.E := hS_high.trans sdiff_subset
    have hcomp_low : X ⊆ M.E \ S := fun e heX ↦ ⟨hXE heX, fun heS ↦ (hS_high heS).2 heX⟩
    have hcomp_high : M.E \ S ⊆ Y := fun e ⟨heE, heS⟩ ↦
      by_contra fun heY ↦ heS (hS_low ⟨heE, heY⟩)
    have hS_rk := M.dual_rk_add_rank hSE
    have hEY_rk := M.dual_rk_add_rank (X := M.E \ Y) sdiff_subset
    rw [sdiff_sdiff_cancel_left hYE] at hEY_rk
    have hrk_comp := hrk (M.E \ S) hcomp_low hcomp_high
    have hS_split : S = (M.E \ Y) ∪ (S ∩ F) ∪ (S ∩ T) := by
      ext e
      simp only [mem_union, mem_inter_iff, mem_sdiff]
      constructor
      · intro heS
        by_cases heY : e ∈ Y
        · rw [hY] at heY
          rcases heY with (heX | heF) | heT
          · exact ((hS_high heS).2 heX).elim
          · exact Or.inl (Or.inr ⟨heS, heF⟩)
          · exact Or.inr ⟨heS, heT⟩
        · exact Or.inl (Or.inl ⟨hSE heS, heY⟩)
      · rintro ((⟨heE, heY⟩ | ⟨heS, _⟩) | ⟨heS, _⟩)
        · exact hS_low ⟨heE, heY⟩
        · exact heS
        · exact heS
    have hdisj1 : Disjoint (M.E \ Y) (S ∩ F) :=
      (disjoint_sdiff_left.mono_right hFY).mono_right inter_subset_right
    have hdisj2 : Disjoint ((M.E \ Y) ∪ (S ∩ F)) (S ∩ T) :=
      disjoint_union_left.mpr
        ⟨(disjoint_sdiff_left.mono_right hTY).mono_right inter_subset_right,
          hFT.mono inter_subset_right inter_subset_right⟩
    have hS_card : S.ncard = (M.E \ Y).ncard + (S ∩ F).ncard + (S ∩ T).ncard := by
      conv_lhs => rw [hS_split]
      rw [ncard_union_eq hdisj2
          (M.ground_finite.sdiff.union (M.set_finite _ (inter_subset_left.trans hSE)))
          (M.set_finite _ (inter_subset_left.trans hSE)),
        ncard_union_eq hdisj1 M.ground_finite.sdiff
          (M.set_finite _ (inter_subset_left.trans hSE))]
    have hF_split : F = (S ∩ F) ∪ ((M.E \ S) ∩ F) := by
      ext e
      simp only [mem_union, mem_inter_iff, mem_sdiff]
      constructor
      · intro heF
        by_cases heS : e ∈ S
        · exact Or.inl ⟨heS, heF⟩
        · exact Or.inr ⟨⟨hFE heF, heS⟩, heF⟩
      · rintro (⟨_, heF⟩ | ⟨_, heF⟩) <;> exact heF
    have hF_card : F.ncard = (S ∩ F).ncard + ((M.E \ S) ∩ F).ncard := by
      conv_lhs => rw [hF_split]
      exact ncard_union_eq (disjoint_sdiff_right.mono inter_subset_left inter_subset_left)
        (M.set_finite _ (inter_subset_right.trans hFE))
        (M.set_finite _ (inter_subset_right.trans hFE))
    omega

end Molecule

/-! ### 2. The Signed Multiplicity Function `arithRho` -/

section ArithRho

variable {α : Type*} {M : _root_.Matroid α} {m : Set α → ℕ} {X Y F T : Set α}

/-- The signed alternating multiplicity sum $\rho(X, Y)$ associated to a matroid `M` and a
multiplicity function `m : Set α → ℕ`:
`(-1)^((Y \ X).ncard - (M.rk Y - M.rk X)) * ∑ᶠ S ∈ Set.Icc X Y, (-1)^(Y.ncard - S.ncard) * m S`.
-/
@[expose] noncomputable def arithRho (M : _root_.Matroid α) (m : Set α → ℕ) (X Y : Set α) : ℤ :=
  (-1 : ℤ) ^ ((Y \ X).ncard - (M.rk Y - M.rk X)) *
    ∑ᶠ S ∈ Set.Icc X Y, (-1 : ℤ) ^ (Y.ncard - S.ncard) * (m S : ℤ)

/-- Unfolding equation for `PaperLib.Matroid.arithRho`. -/
lemma arithRho_def (M : _root_.Matroid α) (m : Set α → ℕ) (X Y : Set α) :
    arithRho M m X Y =
      (-1 : ℤ) ^ ((Y \ X).ncard - (M.rk Y - M.rk X)) *
        ∑ᶠ S ∈ Set.Icc X Y, (-1 : ℤ) ^ (Y.ncard - S.ncard) * (m S : ℤ) :=
  rfl

private lemma finite_Icc_of_finite {A B : Set α} (hB : B.Finite) : (Set.Icc A B).Finite :=
  hB.powerset.subset fun _ hS ↦ hS.2

private lemma neg_one_pow_eq_of_even_diff {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hb : Even b := Nat.even_iff.mpr (by omega)
    rw [Even.neg_one_pow ⟨k, rfl⟩, hb.neg_one_pow]
  · have hb : Odd b := Nat.odd_iff.mpr (by omega)
    rw [Odd.neg_one_pow ⟨k, rfl⟩, hb.neg_one_pow]

/-- On a molecule `(X, Y, F, T)` of a finite matroid `M`, the leading sign of `arithRho` is
`(-1) ^ T.ncard`. -/
theorem arithRho_eq_of_isMolecule [M.Finite] (h : IsMolecule M X Y F T) :
    arithRho M m X Y =
      (-1 : ℤ) ^ T.ncard *
        ∑ᶠ S ∈ Set.Icc X Y, (-1 : ℤ) ^ (Y.ncard - S.ncard) * (m S : ℤ) := by
  rw [arithRho_def, h.sdiff_eq, h.rk_top,
    ncard_union_eq h.2.2.2.2.2.2.1 (M.set_finite F h.2.2.1) (M.set_finite T h.2.2.2.1)]
  have hexp : F.ncard + T.ncard - (M.rk X + F.ncard - M.rk X) = T.ncard := by omega
  rw [hexp]

/-- On an equal-rank interval `X ⊆ Y ⊆ M.E` with `M.rk X = M.rk Y`, `arithRho` simplifies to
`∑ᶠ S ∈ Set.Icc X Y, (-1) ^ (S.ncard - X.ncard) * m S`. -/
theorem arithRho_eq_of_rk_eq [M.Finite] (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) (hrk : M.rk X = M.rk Y) :
    arithRho M m X Y = ∑ᶠ S ∈ Set.Icc X Y, (-1 : ℤ) ^ (S.ncard - X.ncard) * (m S : ℤ) := by
  rw [arithRho_def, hrk, Nat.sub_self, Nat.sub_zero, mul_finsum_mem]
  refine finsum_mem_congr rfl fun S ⟨hXS, hSY⟩ ↦ ?_
  have hYfin : Y.Finite := M.set_finite Y hYE
  have hXfin : X.Finite := hYfin.subset hXY
  have hSfin : S.Finite := hYfin.subset hSY
  have hYX : X.ncard + (Y \ X).ncard = Y.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_self_right hXfin hYfin.sdiff, union_sdiff_cancel hXY]
  have hXS_le : X.ncard ≤ S.ncard := ncard_le_ncard hXS hSfin
  have hSY_le : S.ncard ≤ Y.ncard := ncard_le_ncard hSY hYfin
  rw [← mul_assoc, ← pow_add]
  congr 1
  exact neg_one_pow_eq_of_even_diff (by omega)

/-- **Duality invariance of `arithRho`**: for any finite matroid `M` and `X ⊆ Y ⊆ M.E`,
`arithRho M✶ (fun S ↦ m (M.E \ S)) (M.E \ Y) (M.E \ X) = arithRho M m X Y`. -/
theorem arithRho_dual_eq [M.Finite] (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) :
    arithRho M✶ (fun S ↦ m (M.E \ S)) (M.E \ Y) (M.E \ X) = arithRho M m X Y := by
  have hXE : X ⊆ M.E := hXY.trans hYE
  rw [arithRho_def, arithRho_def, mul_finsum_mem, mul_finsum_mem]
  let φ : Set α → Set α := fun S ↦ M.E \ S
  have hbij : BijOn φ (Set.Icc X Y) (Set.Icc (M.E \ Y) (M.E \ X)) := by
    refine ⟨fun S ⟨hXS, hSY⟩ ↦ ⟨sdiff_subset_sdiff_right hSY, sdiff_subset_sdiff_right hXS⟩,
      fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_, fun S' ⟨hYS', hS'X⟩ ↦ ?_⟩
    · have h1 := hS₁.2.trans hYE; have h2 := hS₂.2.trans hYE
      rw [← sdiff_sdiff_cancel_left h1, ← sdiff_sdiff_cancel_left h2]
      exact congrArg (M.E \ ·) hEq
    · refine ⟨M.E \ S', ⟨?_, ?_⟩, sdiff_sdiff_cancel_left (hS'X.trans sdiff_subset)⟩
      · intro e heX; exact ⟨hXE heX, fun heS' ↦ (hS'X heS').2 heX⟩
      · intro e ⟨heE, heS'⟩; exact by_contra fun heY ↦ heS' (hYS' ⟨heE, heY⟩)
  rw [← finsum_mem_eq_of_bijOn φ hbij]
  intro S ⟨hXS, hSY⟩
  have hSE : S ⊆ M.E := hSY.trans hYE
  have hcomp : M.E \ (M.E \ S) = S := sdiff_sdiff_cancel_left hSE
  have hsdiff_dual : (M.E \ X) \ (M.E \ Y) = Y \ X := by
    ext e; simp only [mem_sdiff]
    exact ⟨fun ⟨⟨_, heX⟩, h⟩ ↦ ⟨by_contra fun heY ↦ h ⟨‹_›, heY⟩, heX⟩,
      fun ⟨heY, heX⟩ ↦ ⟨⟨hYE heY, heX⟩, fun h ↦ h.2 heY⟩⟩
  have hcard_EX : X.ncard + (M.E \ X).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite X hXE) M.ground_finite.sdiff,
      union_sdiff_cancel hXE]
  have hcard_EY : Y.ncard + (M.E \ Y).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite Y hYE) M.ground_finite.sdiff,
      union_sdiff_cancel hYE]
  have hcard_ES : S.ncard + (M.E \ S).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite S hSE) M.ground_finite.sdiff,
      union_sdiff_cancel hSE]
  have hcard_YX : X.ncard + (Y \ X).ncard = Y.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_self_right (M.set_finite X hXE) (M.set_finite Y hYE).sdiff,
      union_sdiff_cancel hXY]
  have hrk_EX := M.dual_rk_add_rank (X := M.E \ X) sdiff_subset
  have hrk_EY := M.dual_rk_add_rank (X := M.E \ Y) sdiff_subset
  rw [sdiff_sdiff_cancel_left hXE] at hrk_EX
  rw [sdiff_sdiff_cancel_left hYE] at hrk_EY
  have hrk_le : M.rk X ≤ M.rk Y := M.rk_mono hXY
  have hrk_dual_le : M✶.rk (M.E \ Y) ≤ M✶.rk (M.E \ X) :=
    M✶.rk_mono (sdiff_subset_sdiff_right hXY)
  have hsubmod : M.rk Y - M.rk X ≤ (Y \ X).ncard := by
    have h1 := M.rk_submod X (Y \ X)
    rw [disjoint_sdiff_self_right.inter_eq, rk_empty, zero_add, union_sdiff_cancel hXY] at h1
    have h2 : M.rk (Y \ X) ≤ (Y \ X).ncard := M.rk_le_ncard (M.set_finite Y hYE).sdiff
    omega
  have hXS_le : X.ncard ≤ S.ncard := ncard_le_ncard hXS (M.set_finite S hSE)
  have hSY_le : S.ncard ≤ Y.ncard := ncard_le_ncard hSY (M.set_finite Y hYE)
  change (-1 : ℤ) ^ ((Y \ X).ncard - (M.rk Y - M.rk X)) *
      ((-1 : ℤ) ^ (Y.ncard - S.ncard) * (m S : ℤ)) =
    (-1 : ℤ) ^ (((M.E \ X) \ (M.E \ Y)).ncard - (M✶.rk (M.E \ X) - M✶.rk (M.E \ Y))) *
      ((-1 : ℤ) ^ ((M.E \ X).ncard - (M.E \ S).ncard) * (m (M.E \ (M.E \ S)) : ℤ))
  rw [hcomp, hsdiff_dual, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 1
  exact neg_one_pow_eq_of_even_diff (by omega)

/-- **Contraction invariance of `arithRho`**: for any finite matroid `M`, any function
`m : Set α → ℕ`, any `T ⊆ M.E`, and any `X ⊆ Y ⊆ M.E \ T`, contracting `T` preserves `arithRho`
(and in particular preserves rank equality and `(P1)` without assuming `(P2)`). -/
theorem arithRho_contract_eq [M.Finite] (hT : T ⊆ M.E) (hXY : X ⊆ Y) (hY : Y ⊆ M.E \ T) :
    arithRho (M ／ T) (fun S ↦ m (S ∪ T)) X Y = arithRho M m (X ∪ T) (Y ∪ T) := by
  have hXT_disj : Disjoint X T := disjoint_sdiff_left.mono_left (hXY.trans hY)
  have hYT_disj : Disjoint Y T := disjoint_sdiff_left.mono_left hY
  have hYfin : Y.Finite := M.set_finite Y (hY.trans sdiff_subset)
  have hTfin : T.Finite := M.set_finite T hT
  have hrkX := M.contract_rk_add_rk_eq T X
  have hrkY := M.contract_rk_add_rk_eq T Y
  have hrk_diff : (M ／ T).rk Y - (M ／ T).rk X = M.rk (Y ∪ T) - M.rk (X ∪ T) := by omega
  have hsdiff : (Y ∪ T) \ (X ∪ T) = Y \ X := by
    ext e; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨heY | heT, h⟩
      · exact ⟨heY, fun heX ↦ h (Or.inl heX)⟩
      · exact (h (Or.inr heT)).elim
    · rintro ⟨heY, heX⟩
      exact ⟨Or.inl heY, fun h ↦ h.elim heX fun heT ↦ hYT_disj.le_bot ⟨heY, heT⟩⟩
  rw [arithRho_def, arithRho_def, hsdiff, hrk_diff]
  congr 1
  let φ : Set α → Set α := fun S ↦ S ∪ T
  have hbij : BijOn φ (Set.Icc X Y) (Set.Icc (X ∪ T) (Y ∪ T)) := by
    refine ⟨fun S ⟨hXS, hSY⟩ ↦ ⟨union_subset_union_left T hXS, union_subset_union_left T hSY⟩,
      fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_, fun S' ⟨hXS', hS'Y⟩ ↦ ?_⟩
    · have h1 := hYT_disj.mono_left hS₁.2; have h2 := hYT_disj.mono_left hS₂.2
      have hEq' : S₁ ∪ T = S₂ ∪ T := hEq
      simpa [union_sdiff_right, h1.sdiff_eq_left, h2.sdiff_eq_left] using congrArg (· \ T) hEq'
    · refine ⟨S' \ T, ⟨?_, ?_⟩, ?_⟩
      · exact subset_sdiff.mpr ⟨subset_union_left.trans hXS', hXT_disj⟩
      · intro e ⟨heS', heT⟩; exact (hS'Y heS').resolve_right heT
      · exact sdiff_union_of_subset (subset_union_right.trans hXS')
  rw [← finsum_mem_eq_of_bijOn φ hbij]
  intro S ⟨_, hSY⟩
  have hSfin : S.Finite := hYfin.subset hSY
  have hST_disj : Disjoint S T := hYT_disj.mono_left hSY
  have h1 : (Y ∪ T).ncard = Y.ncard + T.ncard := ncard_union_eq hYT_disj hYfin hTfin
  have h2 : (S ∪ T).ncard = S.ncard + T.ncard := ncard_union_eq hST_disj hSfin hTfin
  change (-1 : ℤ) ^ (Y.ncard - S.ncard) * (m (S ∪ T) : ℤ) =
    (-1 : ℤ) ^ ((Y ∪ T).ncard - (S ∪ T).ncard) * (m (S ∪ T) : ℤ)
  rw [h1, h2, Nat.add_sub_add_right]

/-- **Factorization of `arithRho` on molecules under `(A2)`** (Brändén–Moci):
if `(X, Y, F, T)` is a molecule in a finite matroid `M` and `m` satisfies `(A2)` on every
submolecule `(X, X ∪ F' ∪ T', F', T')` (`F' ⊆ F`, `T' ⊆ T`), then
`m X * arithRho M m X Y = arithRho M m X (X ∪ F) * arithRho M m X (X ∪ T)`. -/
theorem mul_arithRho_eq_mul_of_axiom_A2 [M.Finite] (h : IsMolecule M X Y F T)
    (hA2 : ∀ F' ⊆ F, ∀ T' ⊆ T, m X * m (X ∪ F' ∪ T') = m (X ∪ F') * m (X ∪ T')) :
    (m X : ℤ) * arithRho M m X Y =
      arithRho M m X (X ∪ F) * arithRho M m X (X ∪ T) := by
  have hF_mol : IsMolecule M X (X ∪ F) F ∅ := by
    simpa [union_empty] using h.submolecule Subset.rfl (empty_subset T)
  have hT_mol : IsMolecule M X (X ∪ T) ∅ T := by
    simpa [union_empty] using h.submolecule (empty_subset F) Subset.rfl
  rw [arithRho_eq_of_isMolecule h, arithRho_eq_of_isMolecule hF_mol,
    arithRho_eq_of_isMolecule hT_mol, ncard_empty, pow_zero, one_mul]
  obtain ⟨hXE, _, hFE, hTE, hXF, hXT, hFT, hY, _⟩ := h
  have hXfin : X.Finite := M.set_finite X hXE
  have hFfin : F.Finite := M.set_finite F hFE
  have hTfin : T.Finite := M.set_finite T hTE
  let φF : Set α → Set α := fun F' ↦ X ∪ F'
  let φT : Set α → Set α := fun T' ↦ X ∪ T'
  let φFT : Set α × Set α → Set α := fun p ↦ X ∪ p.1 ∪ p.2
  have hbijF : BijOn φF (𝒫 F) (Set.Icc X (X ∪ F)) := by
    refine ⟨fun F' hF' ↦ ⟨subset_union_left, union_subset_union_right X hF'⟩,
      fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_, fun S ⟨hXS, hSXF⟩ ↦ ?_⟩
    · have h1 := hXF.symm.mono_left hF₁; have h2 := hXF.symm.mono_left hF₂
      have hEq' : X ∪ F₁ = X ∪ F₂ := hEq
      simpa [union_sdiff_left, h1.sdiff_eq_left, h2.sdiff_eq_left] using congrArg (· \ X) hEq'
    · refine ⟨S \ X, fun e ⟨heS, heX⟩ ↦ (hSXF heS).resolve_left heX, union_sdiff_cancel hXS⟩
  have hbijT : BijOn φT (𝒫 T) (Set.Icc X (X ∪ T)) := by
    refine ⟨fun T' hT' ↦ ⟨subset_union_left, union_subset_union_right X hT'⟩,
      fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_, fun S ⟨hXS, hSXT⟩ ↦ ?_⟩
    · have h1 := hXT.symm.mono_left hT₁; have h2 := hXT.symm.mono_left hT₂
      have hEq' : X ∪ T₁ = X ∪ T₂ := hEq
      simpa [union_sdiff_left, h1.sdiff_eq_left, h2.sdiff_eq_left] using congrArg (· \ X) hEq'
    · refine ⟨S \ X, fun e ⟨heS, heX⟩ ↦ (hSXT heS).resolve_left heX, union_sdiff_cancel hXS⟩
  have hbijFT : BijOn φFT (𝒫 F ×ˢ 𝒫 T) (Set.Icc X Y) := by
    refine ⟨fun ⟨F', T'⟩ ⟨hF', hT'⟩ ↦ ⟨subset_union_left.trans subset_union_left, by
        rw [hY]; exact union_subset_union (union_subset_union_right X hF') hT'⟩,
      fun ⟨F₁, T₁⟩ ⟨hF₁, hT₁⟩ ⟨F₂, T₂⟩ ⟨hF₂, hT₂⟩ hEq ↦ ?_, fun S ⟨hXS, hSY⟩ ↦ ?_⟩
    · have hEq' : X ∪ F₁ ∪ T₁ = X ∪ F₂ ∪ T₂ := hEq
      refine Prod.ext ?_ ?_
      · have hF_eq : ∀ {F' T'}, F' ⊆ F → T' ⊆ T → (X ∪ F' ∪ T') ∩ F = F' :=
          fun {F' T'} hF' hT' ↦ by
            rw [union_inter_distrib_right, union_inter_distrib_right, hXF.inter_eq,
              inter_eq_left.mpr hF', (hFT.symm.mono_left hT').inter_eq, empty_union,
              union_empty]
        simpa [hF_eq hF₁ hT₁, hF_eq hF₂ hT₂] using congrArg (· ∩ F) hEq'
      · have hT_eq : ∀ {F' T'}, F' ⊆ F → T' ⊆ T → (X ∪ F' ∪ T') ∩ T = T' :=
          fun {F' T'} hF' hT' ↦ by
            rw [union_inter_distrib_right, union_inter_distrib_right, hXT.inter_eq,
              (hFT.mono_left hF').inter_eq, inter_eq_left.mpr hT', union_empty, empty_union]
        simpa [hT_eq hF₁ hT₁, hT_eq hF₂ hT₂] using congrArg (· ∩ T) hEq'
    · refine ⟨(S ∩ F, S ∩ T), ⟨inter_subset_right, inter_subset_right⟩, ?_⟩
      ext e; simp only [φFT, mem_union, mem_inter_iff]
      constructor
      · rintro ((heX | ⟨heS, _⟩) | ⟨heS, _⟩)
        · exact hXS heX
        · exact heS
        · exact heS
      · intro heS
        have heY := hSY heS; rw [hY] at heY
        rcases heY with (heX | heF) | heT
        · exact Or.inl (Or.inl heX)
        · exact Or.inl (Or.inr ⟨heS, heF⟩)
        · exact Or.inr ⟨heS, heT⟩
  have hY_card : Y.ncard = X.ncard + F.ncard + T.ncard := by
    rw [hY, ncard_union_eq (disjoint_union_left.mpr ⟨hXT, hFT⟩) (hXfin.union hFfin) hTfin,
      ncard_union_eq hXF hXfin hFfin]
  have hXF_card : (X ∪ F).ncard = X.ncard + F.ncard := ncard_union_eq hXF hXfin hFfin
  have hXT_card : (X ∪ T).ncard = X.ncard + T.ncard := ncard_union_eq hXT hXfin hTfin
  have hsum_F : ∑ᶠ S ∈ Set.Icc X (X ∪ F), (-1 : ℤ) ^ ((X ∪ F).ncard - S.ncard) * (m S : ℤ) =
      ∑ᶠ F' ∈ 𝒫 F, (-1 : ℤ) ^ (F.ncard - F'.ncard) * (m (X ∪ F') : ℤ) := by
    rw [← finsum_mem_eq_of_bijOn φF hbijF]
    intro F' (hF' : F' ⊆ F)
    change (-1 : ℤ) ^ (F.ncard - F'.ncard) * (m (X ∪ F') : ℤ) =
      (-1 : ℤ) ^ ((X ∪ F).ncard - (X ∪ F').ncard) * (m (X ∪ F') : ℤ)
    rw [hXF_card, ncard_union_eq (hXF.mono_right hF') hXfin (hFfin.subset hF'),
      Nat.add_sub_add_left]
  have hsum_T : ∑ᶠ S ∈ Set.Icc X (X ∪ T), (-1 : ℤ) ^ ((X ∪ T).ncard - S.ncard) * (m S : ℤ) =
      ∑ᶠ T' ∈ 𝒫 T, (-1 : ℤ) ^ (T.ncard - T'.ncard) * (m (X ∪ T') : ℤ) := by
    rw [← finsum_mem_eq_of_bijOn φT hbijT]
    intro T' (hT' : T' ⊆ T)
    change (-1 : ℤ) ^ (T.ncard - T'.ncard) * (m (X ∪ T') : ℤ) =
      (-1 : ℤ) ^ ((X ∪ T).ncard - (X ∪ T').ncard) * (m (X ∪ T') : ℤ)
    rw [hXT_card, ncard_union_eq (hXT.mono_right hT') hXfin (hTfin.subset hT'),
      Nat.add_sub_add_left]
  have hsum_FT : (m X : ℤ) * ∑ᶠ S ∈ Set.Icc X Y, (-1 : ℤ) ^ (Y.ncard - S.ncard) * (m S : ℤ) =
      ∑ᶠ p ∈ 𝒫 F ×ˢ 𝒫 T,
        ((-1 : ℤ) ^ (F.ncard - p.1.ncard) * (m (X ∪ p.1) : ℤ)) *
        ((-1 : ℤ) ^ (T.ncard - p.2.ncard) * (m (X ∪ p.2) : ℤ)) := by
    rw [mul_finsum_mem, ← finsum_mem_eq_of_bijOn φFT hbijFT]
    rintro ⟨F', T'⟩ ⟨hF' : F' ⊆ F, hT' : T' ⊆ T⟩
    have hF'fin : F'.Finite := hFfin.subset hF'
    have hT'fin : T'.Finite := hTfin.subset hT'
    have hS_card : (X ∪ F' ∪ T').ncard = X.ncard + F'.ncard + T'.ncard := by
      rw [ncard_union_eq (disjoint_union_left.mpr ⟨hXT.mono_right hT', hFT.mono hF' hT'⟩)
          (hXfin.union hF'fin) hT'fin,
        ncard_union_eq (hXF.mono_right hF') hXfin hF'fin]
    have hF'_le : F'.ncard ≤ F.ncard := ncard_le_ncard hF' hFfin
    have hT'_le : T'.ncard ≤ T.ncard := ncard_le_ncard hT' hTfin
    have hA2_cast : (m X : ℤ) * (m (X ∪ F' ∪ T') : ℤ) =
        (m (X ∪ F') : ℤ) * (m (X ∪ T') : ℤ) := by
      exact_mod_cast hA2 F' hF' T' hT'
    change ((-1 : ℤ) ^ (F.ncard - F'.ncard) * (m (X ∪ F') : ℤ)) *
        ((-1 : ℤ) ^ (T.ncard - T'.ncard) * (m (X ∪ T') : ℤ)) =
      (m X : ℤ) * ((-1 : ℤ) ^ (Y.ncard - (X ∪ F' ∪ T').ncard) * (m (X ∪ F' ∪ T') : ℤ))
    have hsub : Y.ncard - (X ∪ F' ∪ T').ncard =
        (F.ncard - F'.ncard) + (T.ncard - T'.ncard) := by
      omega
    rw [hsub, pow_add]
    calc ((-1 : ℤ) ^ (F.ncard - F'.ncard) * (m (X ∪ F') : ℤ)) *
            ((-1 : ℤ) ^ (T.ncard - T'.ncard) * (m (X ∪ T') : ℤ))
        = (-1 : ℤ) ^ (F.ncard - F'.ncard) * (-1 : ℤ) ^ (T.ncard - T'.ncard) *
            ((m (X ∪ F') : ℤ) * (m (X ∪ T') : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (F.ncard - F'.ncard) * (-1 : ℤ) ^ (T.ncard - T'.ncard) *
            ((m X : ℤ) * (m (X ∪ F' ∪ T') : ℤ)) := by rw [← hA2_cast]
      _ = (m X : ℤ) * ((-1 : ℤ) ^ (F.ncard - F'.ncard) * (-1 : ℤ) ^ (T.ncard - T'.ncard) *
            (m (X ∪ F' ∪ T') : ℤ)) := by ring
  have hprod_fin : hFfin.powerset.toFinset ×ˢ hTfin.powerset.toFinset =
      (hFfin.powerset.prod hTfin.powerset).toFinset := by ext p; simp
  have hmul_sum :
      (∑ᶠ F' ∈ 𝒫 F, (-1 : ℤ) ^ (F.ncard - F'.ncard) * (m (X ∪ F') : ℤ)) *
        (∑ᶠ T' ∈ 𝒫 T, (-1 : ℤ) ^ (T.ncard - T'.ncard) * (m (X ∪ T') : ℤ)) =
      ∑ᶠ p ∈ 𝒫 F ×ˢ 𝒫 T,
        ((-1 : ℤ) ^ (F.ncard - p.1.ncard) * (m (X ∪ p.1) : ℤ)) *
        ((-1 : ℤ) ^ (T.ncard - p.2.ncard) * (m (X ∪ p.2) : ℤ)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hFfin.powerset,
      finsum_mem_eq_finite_toFinset_sum _ hTfin.powerset,
      finsum_mem_eq_finite_toFinset_sum _ (hFfin.powerset.prod hTfin.powerset),
      ← hprod_fin, Finset.sum_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun F' _ ↦ Finset.mul_sum _ _ _
  rw [mul_left_comm (m X : ℤ), hsum_FT, ← hmul_sum, ← hsum_F, ← hsum_T]
  ring

/-- **Brändén–Moci Positivity Equivalence**: given a finite matroid `M` and a positive multiplicity
function `m` satisfying `(A2)` on all molecules, positivity `(P)` on all molecules is equivalent
to `(P1)` (positivity on equal-rank intervals of `M`) together with `(P2)` (positivity on
equal-rank intervals of `M✶` with dual multiplicity `S ↦ m (M.E \ S)`). -/
theorem forall_arithRho_nonneg_iff_p1_p2 [M.Finite]
    (hpos : ∀ S, 0 < m S)
    (hA2 : ∀ {X Y F T}, IsMolecule M X Y F T → m X * m Y = m (X ∪ F) * m (X ∪ T)) :
    (∀ X Y F T, IsMolecule M X Y F T → 0 ≤ arithRho M m X Y) ↔
      (∀ X Y, X ⊆ Y → Y ⊆ M.E → M.rk X = M.rk Y → 0 ≤ arithRho M m X Y) ∧
      (∀ X Y, X ⊆ Y → Y ⊆ M.E → M✶.rk X = M✶.rk Y →
        0 ≤ arithRho M✶ (fun S ↦ m (M.E \ S)) X Y) := by
  constructor
  · intro hP
    refine ⟨fun X Y hXY hYE hrk ↦ hP X Y ∅ (Y \ X) (IsMolecule.of_rk_eq hXY hYE hrk),
      fun X Y hXY hYE hrk ↦ ?_⟩
    have hdual_mol : IsMolecule M✶ X Y ∅ (Y \ X) := IsMolecule.of_rk_eq hXY hYE hrk
    have hprim_mol : IsMolecule M (M.E \ Y) (M.E \ X) (Y \ X) ∅ := by
      simpa [dual_dual, dual_ground] using hdual_mol.dual
    have h_eq : arithRho M✶ (fun S ↦ m (M.E \ S)) X Y = arithRho M m (M.E \ Y) (M.E \ X) := by
      have h := arithRho_dual_eq (M := M) (m := m) (sdiff_subset_sdiff_right hXY)
        (sdiff_subset (s := M.E) (t := X))
      rwa [sdiff_sdiff_cancel_left (hXY.trans hYE), sdiff_sdiff_cancel_left hYE] at h
    rw [h_eq]
    exact hP _ _ _ _ hprim_mol
  · rintro ⟨hP1, hP2⟩ X Y F T hmol
    have hfact := mul_arithRho_eq_mul_of_axiom_A2 (m := m) hmol
      (fun F' hF' T' hT' ↦ hA2 (hmol.submolecule hF' hT'))
    have hF_nonneg : 0 ≤ arithRho M m X (X ∪ F) := by
      have hXF_sub : X ⊆ X ∪ F := subset_union_left
      have hXF_E : X ∪ F ⊆ M.E := union_subset hmol.1 hmol.2.2.1
      rw [← arithRho_dual_eq hXF_sub hXF_E]
      refine hP2 (M.E \ (X ∪ F)) (M.E \ X)
        (sdiff_subset_sdiff_right hXF_sub) sdiff_subset ?_
      have h1 := M.dual_rk_add_rank (X := M.E \ (X ∪ F)) sdiff_subset
      have h2 := M.dual_rk_add_rank (X := M.E \ X) sdiff_subset
      rw [sdiff_sdiff_cancel_left hXF_E] at h1
      rw [sdiff_sdiff_cancel_left hmol.1] at h2
      have h3 : (X ∪ F).ncard = X.ncard + F.ncard :=
        ncard_union_eq hmol.2.2.2.2.1 (M.set_finite X hmol.1) (M.set_finite F hmol.2.2.1)
      have h4 : (M.E \ (X ∪ F)).ncard + (X ∪ F).ncard = M.E.ncard := by
        rw [add_comm, ← ncard_union_eq disjoint_sdiff_right (M.set_finite _ hXF_E)
          M.ground_finite.sdiff, union_sdiff_cancel hXF_E]
      have h5 : (M.E \ X).ncard + X.ncard = M.E.ncard := by
        rw [add_comm, ← ncard_union_eq disjoint_sdiff_right (M.set_finite X hmol.1)
          M.ground_finite.sdiff, union_sdiff_cancel hmol.1]
      have h6 := hmol.rk_union_left
      omega
    have hT_nonneg : 0 ≤ arithRho M m X (X ∪ T) :=
      hP1 X (X ∪ T) subset_union_left (union_subset hmol.1 hmol.2.2.2.1) hmol.rk_union_right.symm
    have hprod_nonneg : 0 ≤ (m X : ℤ) * arithRho M m X Y := by
      rw [hfact]; exact mul_nonneg hF_nonneg hT_nonneg
    exact nonneg_of_mul_nonneg_right hprod_nonneg (Int.natCast_pos.mpr (hpos X))

end ArithRho

/-! ### 3. Arithmetic Matroids: Structure, Duality, Minors, and Isomorphisms -/

/-- A finite **arithmetic matroid** on ambient type `α` (D'Adderio–Moci 2013, Brändén–Moci 2014):
a finite matroid `toMatroid` equipped with a positive multiplicity function `mult : Set α → ℕ`
depending only on `S ∩ toMatroid.E` and satisfying axioms `(A1)`, `(A2)`, and `(P)`. -/
structure ArithmeticMatroid (α : Type*) where
  /-- The underlying matroid. -/
  toMatroid : _root_.Matroid α
  /-- Finiteness of the underlying matroid. -/
  finite : toMatroid.Finite
  /-- The multiplicity function on subsets of `α`. -/
  mult : Set α → ℕ
  /-- `mult` depends only on the intersection with the ground set. -/
  mult_inter_ground : ∀ S, mult (S ∩ toMatroid.E) = mult S
  /-- Every subset has strictly positive multiplicity. -/
  mult_pos : ∀ S, 0 < mult S
  /-- Axiom `(A1)` (dependent case): adjoining a dependent element divides the multiplicity. -/
  axiom_A1_dep : ∀ {S e}, S ⊆ toMatroid.E → e ∈ toMatroid.E →
    toMatroid.rk (insert e S) = toMatroid.rk S → mult (insert e S) ∣ mult S
  /-- Axiom `(A1)` (independent case): adjoining a rank-increasing element multiplies the
  multiplicity. -/
  axiom_A1_indep : ∀ {S e}, S ⊆ toMatroid.E → e ∈ toMatroid.E →
    toMatroid.rk (insert e S) ≠ toMatroid.rk S → mult S ∣ mult (insert e S)
  /-- Axiom `(A2)`: multiplicativity across every molecule `(X, Y, F, T)`. -/
  axiom_A2 : ∀ {X Y F T}, IsMolecule toMatroid X Y F T →
    mult X * mult Y = mult (X ∪ F) * mult (X ∪ T)
  /-- Axiom `(P)`: nonnegativity of `arithRho` on every molecule. -/
  axiom_P : ∀ {X Y F T}, IsMolecule toMatroid X Y F T →
    0 ≤ arithRho toMatroid mult X Y

attribute [instance] ArithmeticMatroid.finite

namespace ArithmeticMatroid

section Core

variable {α β γ : Type*}

/-- Construct an `ArithmeticMatroid` from `(A1)`, `(A2)`, and the Brändén–Moci positivity axioms
`(P1)` and `(P2)`. -/
@[expose] def ofP1P2 (M : _root_.Matroid α) [hfin : M.Finite] (m : Set α → ℕ)
    (hinter : ∀ S, m (S ∩ M.E) = m S)
    (hpos : ∀ S, 0 < m S)
    (hA1_dep : ∀ {S e}, S ⊆ M.E → e ∈ M.E → M.rk (insert e S) = M.rk S → m (insert e S) ∣ m S)
    (hA1_indep : ∀ {S e},
      S ⊆ M.E → e ∈ M.E → M.rk (insert e S) ≠ M.rk S → m S ∣ m (insert e S))
    (hA2 : ∀ {X Y F T}, IsMolecule M X Y F T → m X * m Y = m (X ∪ F) * m (X ∪ T))
    (hP1 : ∀ X Y, X ⊆ Y → Y ⊆ M.E → M.rk X = M.rk Y → 0 ≤ arithRho M m X Y)
    (hP2 : ∀ X Y, X ⊆ Y → Y ⊆ M.E → M✶.rk X = M✶.rk Y →
      0 ≤ arithRho M✶ (fun S ↦ m (M.E \ S)) X Y) :
    ArithmeticMatroid α where
  toMatroid := M
  finite := hfin
  mult := m
  mult_inter_ground := hinter
  mult_pos := hpos
  axiom_A1_dep := hA1_dep
  axiom_A1_indep := hA1_indep
  axiom_A2 := hA2
  axiom_P := (forall_arithRho_nonneg_iff_p1_p2 hpos hA2).mpr ⟨hP1, hP2⟩ _ _ _ _

/-- Extensionality for arithmetic matroids: equality of underlying matroids and multiplicity
functions. -/
@[ext] theorem ext {A B : ArithmeticMatroid α}
    (hM : A.toMatroid = B.toMatroid) (hm : A.mult = B.mult) : A = B := by
  cases A; cases B; simp only at hM hm; subst hM; subst hm; rfl

/-- The dual arithmetic matroid `A.dual`, with underlying matroid `A.toMatroid✶` and multiplicity
`S ↦ A.mult (A.toMatroid.E \ S)`. -/
@[expose] def dual (A : ArithmeticMatroid α) : ArithmeticMatroid α where
  toMatroid := A.toMatroid✶
  finite := inferInstance
  mult := fun S ↦ A.mult (A.toMatroid.E \ S)
  mult_inter_ground := fun S ↦ by
    have hs : A.toMatroid.E \ (S ∩ A.toMatroid.E) = A.toMatroid.E \ S := by tauto_set
    rw [dual_ground, hs]
  mult_pos := fun S ↦ A.mult_pos _
  axiom_A1_dep := fun {S e} hSE heE hrk ↦ by
    have hSE' : S ⊆ A.toMatroid.E := hSE
    have heE' : e ∈ A.toMatroid.E := heE
    by_cases heS : e ∈ S
    · rw [insert_eq_of_mem heS]
    · have h1 := A.toMatroid.dual_rk_add_rank hSE'
      have h2 := A.toMatroid.dual_rk_add_rank (insert_subset heE' hSE')
      have hcard : (insert e S).ncard = S.ncard + 1 :=
        ncard_insert_of_notMem heS (A.toMatroid.set_finite S hSE')
      have hcomp : A.toMatroid.E \ S = insert e (A.toMatroid.E \ insert e S) := by
        ext x; simp only [mem_sdiff, mem_insert_iff]
        by_cases hxe : x = e
        · subst hxe; simp [heE', heS]
        · simp [hxe]
      rw [hrk, hcard] at h2
      have hrk_ne : A.toMatroid.rk (insert e (A.toMatroid.E \ insert e S)) ≠
          A.toMatroid.rk (A.toMatroid.E \ insert e S) := by
        rw [← hcomp]; omega
      rw [hcomp]
      exact A.axiom_A1_indep sdiff_subset heE' hrk_ne
  axiom_A1_indep := fun {S e} hSE heE hrk ↦ by
    have hSE' : S ⊆ A.toMatroid.E := hSE
    have heE' : e ∈ A.toMatroid.E := heE
    have heS : e ∉ S := fun h ↦ hrk (by rw [insert_eq_of_mem h])
    have h1 := A.toMatroid.dual_rk_add_rank hSE'
    have h2 := A.toMatroid.dual_rk_add_rank (insert_subset heE' hSE')
    have hcard : (insert e S).ncard = S.ncard + 1 :=
      ncard_insert_of_notMem heS (A.toMatroid.set_finite S hSE')
    have hmono : A.toMatroid✶.rk S ≤ A.toMatroid✶.rk (insert e S) :=
      A.toMatroid✶.rk_mono (subset_insert e S)
    have hstep : A.toMatroid✶.rk (insert e S) ≤ A.toMatroid✶.rk S + 1 :=
      A.toMatroid✶.rk_insert_le (A.toMatroid✶.isRkFinite_set S) e
    have hcomp : A.toMatroid.E \ S = insert e (A.toMatroid.E \ insert e S) := by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      by_cases hxe : x = e
      · subst hxe; simp [heE', heS]
      · simp [hxe]
    have hrk_eq : A.toMatroid.rk (insert e (A.toMatroid.E \ insert e S)) =
        A.toMatroid.rk (A.toMatroid.E \ insert e S) := by
      rw [← hcomp]; omega
    rw [hcomp]
    exact A.axiom_A1_dep sdiff_subset heE' hrk_eq
  axiom_A2 := fun {X Y F T} hmol ↦ by
    have hprim : IsMolecule A.toMatroid (A.toMatroid.E \ Y) (A.toMatroid.E \ X) T F := by
      simpa [_root_.Matroid.dual_dual, dual_ground] using hmol.dual
    have hEq := A.axiom_A2 hprim
    have h1 : A.toMatroid.E \ Y ∪ T = A.toMatroid.E \ (X ∪ F) := by
      obtain ⟨_, _, _, hTE, _, hXT, hFT, hY, _⟩ := hmol
      ext e; simp only [mem_union, mem_sdiff]
      constructor
      · rintro (⟨heE, heY⟩ | heT)
        · exact ⟨heE, fun h ↦ heY (by rw [hY]; exact Or.inl h)⟩
        · exact ⟨hTE heT, fun h ↦ h.elim (fun heX ↦ hXT.le_bot ⟨heX, heT⟩)
            (fun heF ↦ hFT.le_bot ⟨heF, heT⟩)⟩
      · rintro ⟨heE, hXF'⟩
        by_cases heT : e ∈ T
        · exact Or.inr heT
        · exact Or.inl ⟨heE, fun heY ↦ by
            rw [hY] at heY
            rcases heY with (heX | heF) | heT'
            · exact hXF' (Or.inl heX)
            · exact hXF' (Or.inr heF)
            · exact heT heT'⟩
    have h2 : A.toMatroid.E \ Y ∪ F = A.toMatroid.E \ (X ∪ T) := by
      obtain ⟨_, _, hFE, _, hXF, _, hFT, hY, _⟩ := hmol
      ext e; simp only [mem_union, mem_sdiff]
      constructor
      · rintro (⟨heE, heY⟩ | heF)
        · exact ⟨heE, fun h ↦ heY (by
            rw [hY]; exact h.elim (fun heX ↦ Or.inl (Or.inl heX)) Or.inr)⟩
        · exact ⟨hFE heF, fun h ↦ h.elim (fun heX ↦ hXF.le_bot ⟨heX, heF⟩)
            (fun heT ↦ hFT.le_bot ⟨heF, heT⟩)⟩
      · rintro ⟨heE, hXT'⟩
        by_cases heF : e ∈ F
        · exact Or.inr heF
        · exact Or.inl ⟨heE, fun heY ↦ by
            rw [hY] at heY
            rcases heY with (heX | heF') | heT
            · exact hXT' (Or.inl heX)
            · exact heF heF'
            · exact hXT' (Or.inr heT)⟩
    rw [h1, h2] at hEq
    linarith
  axiom_P := fun {X Y F T} hmol ↦ by
    have hprim : IsMolecule A.toMatroid (A.toMatroid.E \ Y) (A.toMatroid.E \ X) T F := by
      simpa [_root_.Matroid.dual_dual, dual_ground] using hmol.dual
    have hYE : Y ⊆ A.toMatroid.E := hmol.2.1
    have hXE : X ⊆ A.toMatroid.E := hmol.subset.trans hYE
    have h_eq := arithRho_dual_eq (M := A.toMatroid) (m := A.mult)
      (sdiff_subset_sdiff_right hmol.subset) (sdiff_subset (s := A.toMatroid.E) (t := X))
    rw [sdiff_sdiff_cancel_left hXE, sdiff_sdiff_cancel_left hYE] at h_eq
    rw [h_eq]
    exact A.axiom_P hprim

@[simp] lemma dual_toMatroid (A : ArithmeticMatroid α) : A.dual.toMatroid = A.toMatroid✶ := rfl

@[simp] lemma dual_mult (A : ArithmeticMatroid α) (S : Set α) :
    A.dual.mult S = A.mult (A.toMatroid.E \ S) := rfl

/-- Duality of arithmetic matroids is involutive. -/
@[simp] theorem dual_dual (A : ArithmeticMatroid α) : A.dual.dual = A := by
  refine ArithmeticMatroid.ext A.toMatroid.dual_dual (funext fun S ↦ ?_)
  have hs : A.toMatroid.E \ (A.toMatroid.E \ S) = S ∩ A.toMatroid.E := by tauto_set
  rw [dual_mult, dual_mult, dual_toMatroid, dual_ground, hs, A.mult_inter_ground]

/-- Deletion minor `A.delete D` of an arithmetic matroid `A` by a subset `D : Set α`. -/
@[expose] def delete (A : ArithmeticMatroid α) (D : Set α) : ArithmeticMatroid α where
  toMatroid := A.toMatroid ＼ D
  finite := inferInstance
  mult := fun S ↦ A.mult (S \ D)
  mult_inter_ground := fun S ↦ by
    have hs : (S ∩ (A.toMatroid.E \ D)) \ D = (S \ D) ∩ A.toMatroid.E := by tauto_set
    rw [delete_ground, hs, A.mult_inter_ground]
  mult_pos := fun S ↦ A.mult_pos _
  axiom_A1_dep := fun {S e} hSE heE hrk ↦ by
    rw [delete_ground] at hSE heE
    have hSD : S \ D = S := sdiff_eq_left.mpr (disjoint_sdiff_left.mono_left hSE)
    have hinsD : insert e S \ D = insert e S :=
      sdiff_eq_left.mpr (disjoint_sdiff_left.mono_left (insert_subset heE hSE))
    rw [delete_rk_eq, delete_rk_eq, hSD, hinsD] at hrk
    rw [hSD, hinsD]
    exact A.axiom_A1_dep (hSE.trans sdiff_subset) heE.1 hrk
  axiom_A1_indep := fun {S e} hSE heE hrk ↦ by
    rw [delete_ground] at hSE heE
    have hSD : S \ D = S := sdiff_eq_left.mpr (disjoint_sdiff_left.mono_left hSE)
    have hinsD : insert e S \ D = insert e S :=
      sdiff_eq_left.mpr (disjoint_sdiff_left.mono_left (insert_subset heE hSE))
    rw [delete_rk_eq, delete_rk_eq, hSD, hinsD] at hrk
    rw [hSD, hinsD]
    exact A.axiom_A1_indep (hSE.trans sdiff_subset) heE.1 hrk
  axiom_A2 := fun {X Y F T} hmol ↦ by
    obtain ⟨hXE, hYE, hFE, hTE, hXF, hXT, hFT, hY, hrk⟩ := hmol
    rw [delete_ground] at hXE hYE hFE hTE
    have h_sdiff : ∀ {U}, U ⊆ A.toMatroid.E \ D → U \ D = U := fun hU ↦
      sdiff_eq_left.mpr (disjoint_sdiff_left.mono_left hU)
    have hmol' : IsMolecule A.toMatroid X Y F T :=
      ⟨hXE.trans sdiff_subset, hYE.trans sdiff_subset, hFE.trans sdiff_subset,
        hTE.trans sdiff_subset, hXF, hXT, hFT, hY, fun S hXS hSY ↦ by
        have := hrk S hXS hSY
        rwa [delete_rk_eq, delete_rk_eq, h_sdiff (hSY.trans hYE), h_sdiff hXE] at this⟩
    rw [h_sdiff hXE, h_sdiff hYE, h_sdiff (union_subset hXE hFE), h_sdiff (union_subset hXE hTE)]
    exact A.axiom_A2 hmol'
  axiom_P := fun {X Y F T} hmol ↦ by
    obtain ⟨hXE, hYE, hFE, hTE, hXF, hXT, hFT, hY, hrk⟩ := hmol
    rw [delete_ground] at hXE hYE hFE hTE
    have h_sdiff : ∀ {U}, U ⊆ A.toMatroid.E \ D → U \ D = U := fun hU ↦
      sdiff_eq_left.mpr (disjoint_sdiff_left.mono_left hU)
    have hmol' : IsMolecule A.toMatroid X Y F T :=
      ⟨hXE.trans sdiff_subset, hYE.trans sdiff_subset, hFE.trans sdiff_subset,
        hTE.trans sdiff_subset, hXF, hXT, hFT, hY, fun S hXS hSY ↦ by
        have := hrk S hXS hSY
        rwa [delete_rk_eq, delete_rk_eq, h_sdiff (hSY.trans hYE), h_sdiff hXE] at this⟩
    have h_eq : arithRho (A.toMatroid ＼ D) (fun S ↦ A.mult (S \ D)) X Y =
        arithRho A.toMatroid A.mult X Y := by
      rw [arithRho_def, arithRho_def, delete_rk_eq, delete_rk_eq, h_sdiff hYE, h_sdiff hXE]
      congr 1
      refine finsum_mem_congr rfl fun S ⟨_, hSY⟩ ↦ ?_
      rw [h_sdiff (hSY.trans hYE)]
    rw [h_eq]
    exact A.axiom_P hmol'

@[simp] lemma delete_toMatroid (A : ArithmeticMatroid α) (D : Set α) :
    (A.delete D).toMatroid = A.toMatroid ＼ D := rfl

@[simp] lemma delete_mult (A : ArithmeticMatroid α) (D S : Set α) :
    (A.delete D).mult S = A.mult (S \ D) := rfl

/-- Contraction minor `A.contract C` of an arithmetic matroid `A` by a subset `C : Set α`,
defined by duality as `(A.dual.delete C).dual`. -/
@[expose] def contract (A : ArithmeticMatroid α) (C : Set α) : ArithmeticMatroid α :=
  (A.dual.delete C).dual

@[simp] lemma contract_toMatroid (A : ArithmeticMatroid α) (C : Set α) :
    (A.contract C).toMatroid = A.toMatroid ／ C := by
  simp [contract, dual_delete]

/-- Multiplicity formula for contraction:
`(A.contract C).mult S = A.mult (S ∪ (C ∩ A.toMatroid.E))`. -/
@[simp] lemma contract_mult (A : ArithmeticMatroid α) (C S : Set α) :
    (A.contract C).mult S = A.mult (S ∪ (C ∩ A.toMatroid.E)) := by
  simp only [contract, dual_mult, delete_mult, delete_toMatroid, dual_toMatroid, delete_ground,
    dual_ground]
  have hs : A.toMatroid.E \ (((A.toMatroid.E \ C) \ S) \ C) =
      (S ∪ (C ∩ A.toMatroid.E)) ∩ A.toMatroid.E := by tauto_set
  rw [hs, A.mult_inter_ground]

/-- Multiplicity formula for contraction by a subset `C ⊆ A.toMatroid.E`. -/
lemma contract_mult_of_subset (A : ArithmeticMatroid α) {C : Set α} (hC : C ⊆ A.toMatroid.E)
    (S : Set α) : (A.contract C).mult S = A.mult (S ∪ C) := by
  rw [contract_mult, inter_eq_left.mpr hC]

/-- Contraction preserves `arithRho` on every interval `X ⊆ Y ⊆ A.toMatroid.E \ C` when
`C ⊆ A.toMatroid.E`. -/
theorem contract_arithRho (A : ArithmeticMatroid α) {C X Y : Set α}
    (hC : C ⊆ A.toMatroid.E) (hXY : X ⊆ Y) (hY : Y ⊆ A.toMatroid.E \ C) :
    arithRho (A.contract C).toMatroid (A.contract C).mult X Y =
      arithRho A.toMatroid A.mult (X ∪ C) (Y ∪ C) := by
  have hfun : (A.contract C).mult = fun S ↦ A.mult (S ∪ C) :=
    funext (A.contract_mult_of_subset hC)
  rw [contract_toMatroid, hfun]
  exact arithRho_contract_eq hC hXY hY

/-- A bundled isomorphism between arithmetic matroids `A : ArithmeticMatroid α` and
`B : ArithmeticMatroid β`: a matroid isomorphism `toMatroidIso` preserving multiplicities on all
subsets of the ground set. -/
structure Iso (A : ArithmeticMatroid α) (B : ArithmeticMatroid β) where
  /-- The underlying matroid isomorphism. -/
  toMatroidIso : A.toMatroid.Iso B.toMatroid
  /-- Compatibility with multiplicities on subsets of `A.toMatroid.E`. -/
  mult_image : ∀ S ⊆ A.toMatroid.E, B.mult (toMatroidIso.image S) = A.mult S

namespace Iso

/-- Identity isomorphism on an arithmetic matroid. -/
@[expose] protected def refl (A : ArithmeticMatroid α) : A.Iso A where
  toMatroidIso := _root_.Matroid.Iso.refl A.toMatroid
  mult_image := fun S hS ↦ by rw [_root_.Matroid.Iso.refl_image hS]

/-- Inverse of an arithmetic matroid isomorphism. -/
@[expose] protected def symm {A : ArithmeticMatroid α} {B : ArithmeticMatroid β} (e : A.Iso B) :
    B.Iso A where
  toMatroidIso := e.toMatroidIso.symm
  mult_image := fun S hS ↦ by
    have h := e.mult_image (e.toMatroidIso.symm.image S)
      (e.toMatroidIso.symm.image_subset_ground S)
    rw [e.toMatroidIso.image_symm_image hS] at h
    exact h.symm

/-- Composition of arithmetic matroid isomorphisms. -/
@[expose] protected def trans {A : ArithmeticMatroid α} {B : ArithmeticMatroid β}
    {C : ArithmeticMatroid γ} (e₁ : A.Iso B) (e₂ : B.Iso C) : A.Iso C where
  toMatroidIso := e₁.toMatroidIso.trans e₂.toMatroidIso
  mult_image := fun S hS ↦ by
    rw [_root_.Matroid.Iso.trans_image,
      e₂.mult_image _ (e₁.toMatroidIso.image_subset_ground S), e₁.mult_image S hS]

end Iso

end Core

/-! ### 4. The GCD Property -/

section GCDProperty

variable {α : Type*}

/-- An arithmetic matroid `A` has the **GCD property** if for every `S ⊆ A.toMatroid.E`,
`A.mult S` is the greatest common divisor of `{A.mult I | A.toMatroid.IsBasis I S}` (expressed via
the universal property of `gcd`, avoiding `DecidableEq α`). -/
@[expose] def HasGCDProperty (A : ArithmeticMatroid α) : Prop :=
  ∀ S ⊆ A.toMatroid.E,
    (∀ I, A.toMatroid.IsBasis I S → A.mult S ∣ A.mult I) ∧
    ∀ d, (∀ I, A.toMatroid.IsBasis I S → d ∣ A.mult I) → d ∣ A.mult S

/-- Unfolding characterization of `ArithmeticMatroid.HasGCDProperty`. -/
lemma hasGCDProperty_def (A : ArithmeticMatroid α) :
    A.HasGCDProperty ↔
      ∀ S ⊆ A.toMatroid.E,
        (∀ I, A.toMatroid.IsBasis I S → A.mult S ∣ A.mult I) ∧
        ∀ d, (∀ I, A.toMatroid.IsBasis I S → d ∣ A.mult I) → d ∣ A.mult S :=
  Iff.rfl

/-- Equivalence between the universal-property formulation `HasGCDProperty` and the explicit
`Finset.gcd` over all `Finset` bases of `S`. -/
theorem hasGCDProperty_iff_finset_gcd (A : ArithmeticMatroid α)
    [∀ S, DecidablePred fun I : Finset α ↦ A.toMatroid.IsBasis (I : Set α) S] :
    A.HasGCDProperty ↔
      ∀ S ⊆ A.toMatroid.E,
        A.mult S =
          (A.finite.ground_finite.toFinset.powerset.filter
            (fun I : Finset α ↦ A.toMatroid.IsBasis (I : Set α) S)).gcd
              (fun I ↦ A.mult (I : Set α)) := by
  have hmem : ∀ (S : Set α) (I : Finset α),
      I ∈ A.finite.ground_finite.toFinset.powerset.filter
        (fun I : Finset α ↦ A.toMatroid.IsBasis (I : Set α) S) ↔
        A.toMatroid.IsBasis (I : Set α) S := fun S I ↦ by
    simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    intro hI x hx
    exact A.finite.ground_finite.mem_toFinset.mpr (hI.indep.subset_ground hx)
  constructor
  · intro h S hS
    obtain ⟨hdvd, huniv⟩ := h S hS
    refine Nat.dvd_antisymm ?_ ?_
    · rw [Finset.dvd_gcd_iff]
      intro I hI
      exact hdvd (I : Set α) ((hmem S I).mp hI)
    · refine huniv _ fun I hI ↦ ?_
      have hIfin : I.Finite := A.toMatroid.set_finite I hI.indep.subset_ground
      have hIcoe : (hIfin.toFinset : Set α) = I := hIfin.coe_toFinset
      have hImem : hIfin.toFinset ∈ A.finite.ground_finite.toFinset.powerset.filter
          (fun J : Finset α ↦ A.toMatroid.IsBasis (J : Set α) S) :=
        (hmem S hIfin.toFinset).mpr (hIcoe.symm ▸ hI)
      have hdvd' := Finset.gcd_dvd (f := fun J : Finset α ↦ A.mult (J : Set α)) hImem
      rwa [hIcoe] at hdvd'
  · intro h S hS
    have hEq := h S hS
    refine ⟨fun I hI ↦ ?_, fun d hd ↦ ?_⟩
    · have hIfin : I.Finite := A.toMatroid.set_finite I hI.indep.subset_ground
      have hIcoe : (hIfin.toFinset : Set α) = I := hIfin.coe_toFinset
      rw [hEq]
      have hdvd' := Finset.gcd_dvd (f := fun J : Finset α ↦ A.mult (J : Set α))
        ((hmem S hIfin.toFinset).mpr (hIcoe.symm ▸ hI))
      rwa [hIcoe] at hdvd'
    · rw [hEq, Finset.dvd_gcd_iff]
      intro I hI
      exact hd (I : Set α) ((hmem S I).mp hI)

private lemma nat_coprime_prod_right {ι : Type*} {t : Finset ι} {f : ι → ℕ} {a : ℕ}
    (h : ∀ i ∈ t, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul_right
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma nat_coprime_prod_left {ι : Type*} {t : Finset ι} {f : ι → ℕ} {b : ℕ}
    (h : ∀ i ∈ t, Nat.Coprime (f i) b) : Nat.Coprime (∏ i ∈ t, f i) b :=
  (nat_coprime_prod_right fun i hi ↦ (h i hi).symm).symm

/-- **Coprime-product closure of the GCD property**: if `A.mult S = ∏ i ∈ s, m i S` where the
factors `m i` are pairwise coprime across all subsets and each `m i` satisfies the basis-GCD
property on `A.toMatroid`, then `A` has the GCD property. -/
theorem hasGCDProperty_of_prod_coprime {ι : Type*} (A : ArithmeticMatroid α)
    (s : Finset ι) (m : ι → Set α → ℕ)
    (hprod : ∀ S ⊆ A.toMatroid.E, A.mult S = ∏ i ∈ s, m i S)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ S T, Nat.Coprime (m i S) (m j T))
    (hgcd : ∀ i ∈ s, ∀ S ⊆ A.toMatroid.E,
      (∀ I, A.toMatroid.IsBasis I S → m i S ∣ m i I) ∧
      ∀ d, (∀ I, A.toMatroid.IsBasis I S → d ∣ m i I) → d ∣ m i S) :
    A.HasGCDProperty := by
  classical
  intro S hS
  refine ⟨fun I hI ↦ ?_, fun d hd ↦ ?_⟩
  · rw [hprod S hS, hprod I hI.indep.subset_ground]
    exact Finset.prod_dvd_prod_of_dvd (fun i ↦ m i S) (fun i ↦ m i I)
      fun i hi ↦ (hgcd i hi S hS).1 I hI
  · rw [hprod S hS]
    suffices ∀ t : Finset ι, t ⊆ s →
        (∀ d' : ℕ, (∀ I, A.toMatroid.IsBasis I S → d' ∣ ∏ i ∈ t, m i I) →
          d' ∣ ∏ i ∈ t, m i S) from
      this s Finset.Subset.rfl d fun I hI ↦ by
        rw [← hprod I hI.indep.subset_ground]; exact hd I hI
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ d' hd'
      obtain ⟨I, hI⟩ := A.toMatroid.exists_isBasis S
      simpa using hd' I hI
    | @insert a t ha ih =>
      intro hts d' hd'
      have has : a ∈ s := hts (Finset.mem_insert_self a t)
      have hts' : t ⊆ s := (Finset.subset_insert a t).trans hts
      obtain ⟨I₀, hI₀⟩ := A.toMatroid.exists_isBasis S
      let d₁ := Nat.gcd d' (m a I₀)
      let d₂ := d' / d₁
      have hd₁_pos : 0 < d₁ := by
        rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
        · have hne : m a I₀ ≠ 0 := by
            intro h0
            have := A.mult_pos I₀
            rw [hprod I₀ hI₀.indep.subset_ground,
              ← Finset.mul_prod_erase s (fun i ↦ m i I₀) has, h0, zero_mul] at this
            omega
          simpa [d₁] using Nat.pos_of_ne_zero hne
        · exact Nat.gcd_pos_of_pos_left _ hd'_pos
      have hd'_eq : d' = d₁ * d₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d' (m a I₀))).symm
      have hd₁_dvd_all : ∀ I, A.toMatroid.IsBasis I S → d₁ ∣ m a I := fun I hI ↦ by
        have h1 : d₁ ∣ m a I * ∏ i ∈ t, m i I := by
          have hI' := hd' I hI
          rw [Finset.prod_insert ha] at hI'
          exact (Nat.gcd_dvd_left d' (m a I₀)).trans hI'
        have hcop₁ : Nat.Coprime d₁ (∏ i ∈ t, m i I) :=
          (nat_coprime_prod_right fun j hj ↦
            hcop a has j (hts' hj) (fun h ↦ ha (h ▸ hj)) I₀ I).coprime_dvd_left
            (Nat.gcd_dvd_right d' (m a I₀))
        exact hcop₁.dvd_of_dvd_mul_right h1
      have hd₂_dvd_all : ∀ I, A.toMatroid.IsBasis I S → d₂ ∣ ∏ i ∈ t, m i I := fun I hI ↦ by
        have hcop_d₂ : Nat.Coprime d₂ (m a I₀ / d₁) := Nat.coprime_div_gcd_div_gcd hd₁_pos
        have hd₂_dvd_prod₀ : d₂ ∣ ∏ i ∈ t, m i I₀ := by
          have h0 : d₁ * d₂ ∣ m a I₀ * ∏ i ∈ t, m i I₀ := by
            have hI₀' := hd' I₀ hI₀
            rw [Finset.prod_insert ha] at hI₀'
            rwa [← hd'_eq]
          have h0' : d₁ * d₂ ∣ d₁ * ((m a I₀ / d₁) * ∏ i ∈ t, m i I₀) := by
            rwa [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d' (m a I₀))]
          exact hcop_d₂.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hd₁_pos.ne').mp h0')
        have hcop₂ : Nat.Coprime d₂ (m a I) :=
          (nat_coprime_prod_left fun j hj ↦
            hcop j (hts' hj) a has (fun h ↦ ha (h ▸ hj)) I₀ I).coprime_dvd_left hd₂_dvd_prod₀
        have h2 : d₂ ∣ m a I * ∏ i ∈ t, m i I := by
          have hI' := hd' I hI
          rw [Finset.prod_insert ha] at hI'
          have hd₂_dvd_d' : d₂ ∣ d' := ⟨d₁, by rw [hd'_eq, mul_comm]⟩
          exact hd₂_dvd_d'.trans hI'
        exact hcop₂.dvd_of_dvd_mul_left h2
      rw [Finset.prod_insert ha, hd'_eq]
      exact mul_dvd_mul ((hgcd a has S hS).2 d₁ hd₁_dvd_all) (ih hts' d₂ hd₂_dvd_all)

end GCDProperty

/-! ### 5. Concrete Witnesses: Trivial Arithmetic Matroid and Non-GCD Witness -/

section Witnesses

variable {α : Type*}

private lemma finsum_Icc_neg_one_pow {X Y : Set α} (hXY : X ⊆ Y) (hY : Y.Finite) :
    ∑ᶠ S ∈ Set.Icc X Y, (-1 : ℤ) ^ (Y.ncard - S.ncard) =
      if X = Y then 1 else 0 := by
  by_cases hEq : X = Y
  · subst hEq; rw [Icc_self, finsum_mem_singleton, Nat.sub_self, pow_zero, ite_eq_left rfl]
  · rw [ite_eq_right hEq]
    obtain ⟨e, heY, heX⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hXY hEq)
    have hIcc : Set.Icc X Y = Set.Icc X (Y \ {e}) ∪ (insert e '' Set.Icc X (Y \ {e})) := by
      ext S; simp only [mem_Icc, mem_union, mem_image]
      by_cases heS : e ∈ S
      · refine ⟨fun ⟨hXS, hSY⟩ ↦ Or.inr ⟨S \ {e}, ⟨subset_sdiff_singleton hXS heX,
            sdiff_subset_sdiff_left hSY⟩, by rw [insert_sdiff_singleton, insert_eq_of_mem heS]⟩,
          ?_⟩
        rintro (⟨_, hS⟩ | ⟨T, ⟨hXT, hTY⟩, rfl⟩)
        · exact ((hS heS).2 rfl).elim
        · exact ⟨hXT.trans (subset_insert e T), insert_subset heY (hTY.trans sdiff_subset)⟩
      · refine ⟨fun ⟨hXS, hSY⟩ ↦ Or.inl ⟨hXS, subset_sdiff_singleton hSY heS⟩, ?_⟩
        rintro (⟨hXS, hSY⟩ | ⟨T, _, rfl⟩)
        · exact ⟨hXS, hSY.trans sdiff_subset⟩
        · exact (heS (mem_insert e T)).elim
    have hdisj : Disjoint (Set.Icc X (Y \ {e})) (insert e '' Set.Icc X (Y \ {e})) :=
      disjoint_iff_forall_ne.mpr fun S hS _ ⟨T, _, hEq'⟩ hST ↦
        (hS.2 (hST ▸ hEq' ▸ mem_insert e T)).2 rfl
    have hinj : InjOn (insert e) (Set.Icc X (Y \ {e})) := fun T₁ hT₁ T₂ hT₂ hEq' ↦ by
      have h1 : e ∉ T₁ := fun h ↦ (hT₁.2 h).2 rfl
      have h2 : e ∉ T₂ := fun h ↦ (hT₂.2 h).2 rfl
      simpa [insert_sdiff_self_of_notMem h1, insert_sdiff_self_of_notMem h2] using
        congrArg (· \ {e}) hEq'
    have hfin1 : (Set.Icc X (Y \ {e})).Finite := finite_Icc_of_finite hY.sdiff
    rw [hIcc, finsum_mem_union hdisj hfin1 (hfin1.image _), finsum_mem_image hinj]
    have hneg : ∀ T ∈ Set.Icc X (Y \ {e}), (-1 : ℤ) ^ (Y.ncard - (insert e T).ncard) =
        -((-1 : ℤ) ^ (Y.ncard - T.ncard)) := by
      intro T ⟨_, hTY⟩
      have heT : e ∉ T := fun h ↦ (hTY h).2 rfl
      have hTfin : T.Finite := hY.subset (hTY.trans sdiff_subset)
      have hTcard : (insert e T).ncard = T.ncard + 1 := ncard_insert_of_notMem heT hTfin
      have hle : T.ncard + 1 ≤ Y.ncard := by
        rw [← hTcard]; exact ncard_le_ncard (insert_subset heY (hTY.trans sdiff_subset)) hY
      rw [hTcard, show Y.ncard - T.ncard = (Y.ncard - (T.ncard + 1)) + 1 by omega, pow_succ]
      ring
    rw [finsum_mem_congr rfl hneg,
      finsum_mem_eq_finite_toFinset_sum _ hfin1, finsum_mem_eq_finite_toFinset_sum _ hfin1,
      Finset.sum_neg_distrib, add_neg_cancel]

/-- The **trivial arithmetic matroid** on any finite matroid `M`, with constant multiplicity `1`.
-/
@[expose] def trivial (M : _root_.Matroid α) [hfin : M.Finite] : ArithmeticMatroid α where
  toMatroid := M
  finite := hfin
  mult := fun _ ↦ 1
  mult_inter_ground := fun _ ↦ rfl
  mult_pos := fun _ ↦ Nat.one_pos
  axiom_A1_dep := fun _ _ _ ↦ dvd_refl 1
  axiom_A1_indep := fun _ _ _ ↦ dvd_refl 1
  axiom_A2 := fun _ ↦ rfl
  axiom_P := fun {X Y F T} hmol ↦ by
    rw [arithRho_eq_of_isMolecule hmol]
    have hsum :
        ∑ᶠ S ∈ Set.Icc X Y, (-1 : ℤ) ^ (Y.ncard - S.ncard) * ((1 : ℕ) : ℤ) =
          if X = Y then 1 else 0 := by
      simpa using finsum_Icc_neg_one_pow hmol.subset (M.set_finite Y hmol.2.1)
    rw [hsum]
    split_ifs with hXY
    · have hTe : T = ∅ := by
        have h1 := hmol.sdiff_eq
        rw [hXY, sdiff_self] at h1
        exact (union_empty_iff.mp h1.symm).2
      rw [hTe, ncard_empty, pow_zero, mul_one]; omega
    · rw [mul_zero]

@[simp] lemma trivial_toMatroid (M : _root_.Matroid α) [M.Finite] :
    (trivial M).toMatroid = M := rfl

@[simp] lemma trivial_mult (M : _root_.Matroid α) [M.Finite] (S : Set α) :
    (trivial M).mult S = 1 := rfl

/-- Every trivial arithmetic matroid satisfies the GCD property. -/
theorem trivial_hasGCDProperty (M : _root_.Matroid α) [M.Finite] : (trivial M).HasGCDProperty := by
  intro S _
  refine ⟨fun _ _ ↦ dvd_refl 1, fun d hd ↦ ?_⟩
  obtain ⟨I, hI⟩ := M.exists_isBasis S
  exact hd I hI

/-- Multiplicity for the non-GCD witness on `unif 1 2`: `2` on singletons, `1` elsewhere. -/
@[expose] noncomputable def nonGCDMult (S : Set (Fin 2)) : ℕ :=
  if S.ncard = 1 then 2 else 1

private lemma nonGCDMult_empty : nonGCDMult (∅ : Set (Fin 2)) = 1 := by
  simp [nonGCDMult]

private lemma nonGCDMult_singleton (i : Fin 2) : nonGCDMult ({i} : Set (Fin 2)) = 2 := by
  simp [nonGCDMult]

private lemma nonGCDMult_univ : nonGCDMult (univ : Set (Fin 2)) = 1 := by
  simp [nonGCDMult]

private lemma set_fin2_cases (S : Set (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]

private lemma union_eq_empty_iff {A B : Set (Fin 2)} : A ∪ B = ∅ ↔ A = ∅ ∧ B = ∅ :=
  union_empty_iff

lemma nonGCD_p1 (X Y : Set (Fin 2)) (hXY : X ⊆ Y) (hYE : Y ⊆ (unif 1 2).E)
    (hrk : (unif 1 2).rk X = (unif 1 2).rk Y) :
    0 ≤ arithRho (unif 1 2) nonGCDMult X Y := by
  rw [arithRho_eq_of_rk_eq hXY hYE hrk]
  rcases set_fin2_cases X with rfl | rfl | rfl | rfl <;>
    rcases set_fin2_cases Y with rfl | rfl | rfl | rfl
  · rw [Icc_self, finsum_mem_singleton]; simp [nonGCDMult]
  · rw [unif_rk_eq, unif_rk_eq] at hrk; simp at hrk
  · rw [unif_rk_eq, unif_rk_eq] at hrk; simp at hrk
  · rw [unif_rk_eq, unif_rk_eq] at hrk; simp at hrk
  · exfalso; exact notMem_empty (0 : Fin 2) (hXY (mem_singleton 0))
  · rw [Icc_self, finsum_mem_singleton]; simp [nonGCDMult]
  · exfalso; have := hXY (mem_singleton (0 : Fin 2)); simp at this
  · have hIcc : Set.Icc ({0} : Set (Fin 2)) univ = {{0}, univ} := by
      ext S; simp only [mem_Icc, mem_insert_iff, mem_singleton_iff]
      rcases set_fin2_cases S with rfl | rfl | rfl | rfl <;>
        simp [Set.ext_iff, Fin.forall_fin_two]
    have hnotmem : ({0} : Set (Fin 2)) ∉ ({univ} : Set (Set (Fin 2))) := by
      simp only [mem_singleton_iff]
      intro h; have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ mem_univ 1; simp at this
    rw [hIcc, finsum_mem_insert _ hnotmem (finite_singleton _), finsum_mem_singleton]
    simp [nonGCDMult]
  · exfalso; exact notMem_empty (1 : Fin 2) (hXY (mem_singleton 1))
  · exfalso; have := hXY (mem_singleton (1 : Fin 2)); simp at this
  · rw [Icc_self, finsum_mem_singleton]; simp [nonGCDMult]
  · have hIcc : Set.Icc ({1} : Set (Fin 2)) univ = {{1}, univ} := by
      ext S; simp only [mem_Icc, mem_insert_iff, mem_singleton_iff]
      rcases set_fin2_cases S with rfl | rfl | rfl | rfl <;>
        simp [Set.ext_iff, Fin.forall_fin_two]
    have hnotmem : ({1} : Set (Fin 2)) ∉ ({univ} : Set (Set (Fin 2))) := by
      simp only [mem_singleton_iff]
      intro h; have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ mem_univ 0; simp at this
    rw [hIcc, finsum_mem_insert _ hnotmem (finite_singleton _), finsum_mem_singleton]
    simp [nonGCDMult]
  · exfalso; exact notMem_empty (0 : Fin 2) (hXY (mem_univ 0))
  · exfalso; have := hXY (mem_univ (1 : Fin 2)); simp at this
  · exfalso; have := hXY (mem_univ (0 : Fin 2)); simp at this
  · rw [Icc_self, finsum_mem_singleton]; simp [nonGCDMult]

lemma nonGCD_p2 (X Y : Set (Fin 2)) (hXY : X ⊆ Y) (hYE : Y ⊆ (unif 1 2).E)
    (hrk : (unif 1 2)✶.rk X = (unif 1 2)✶.rk Y) :
    0 ≤ arithRho (unif 1 2)✶ (fun S ↦ nonGCDMult ((unif 1 2).E \ S)) X Y := by
  have hdual : (unif 1 2)✶ = unif 1 2 := by
    simp [unif_dual_eq (k := 1) (n := 2) (by omega)]
  have hfun : (fun S : Set (Fin 2) ↦ nonGCDMult ((unif 1 2).E \ S)) = nonGCDMult := by
    ext S
    rcases set_fin2_cases S with rfl | rfl | rfl | rfl <;>
      simp [nonGCDMult,
        show (univ : Set (Fin 2)) \ {0} = {1} by ext x; fin_cases x <;> simp,
        show (univ : Set (Fin 2)) \ {1} = {0} by ext x; fin_cases x <;> simp]
  rw [hdual] at hrk ⊢
  rw [hfun]
  exact nonGCD_p1 X Y hXY hYE hrk

/-- A concrete non-trivial arithmetic matroid on `unif 1 2` with `m(∅) = 1`, `m({0}) = m({1}) = 2`,
and `m({0, 1}) = 1`. -/
@[expose] noncomputable def nonGCDWitness : ArithmeticMatroid (Fin 2) :=
  ofP1P2 (unif 1 2) nonGCDMult
    (fun S ↦ by simp)
    (fun S ↦ by unfold nonGCDMult; split_ifs <;> omega)
    (fun {S e} _ _ hrk ↦ by
      rw [unif_rk_eq, unif_rk_eq] at hrk
      rcases set_fin2_cases S with rfl | rfl | rfl | rfl
      · simp at hrk
      · fin_cases e
        · simp
        · have hpair : insert (1 : Fin 2) {0} = univ := by ext x; fin_cases x <;> simp
          change nonGCDMult (insert (1 : Fin 2) {0}) ∣ nonGCDMult {0}
          rw [hpair, nonGCDMult_univ, nonGCDMult_singleton]; exact one_dvd 2
      · fin_cases e
        · have hpair : insert (0 : Fin 2) {1} = univ := by ext x; fin_cases x <;> simp
          change nonGCDMult (insert (0 : Fin 2) {1}) ∣ nonGCDMult {1}
          rw [hpair, nonGCDMult_univ, nonGCDMult_singleton]; exact one_dvd 2
        · simp
      · simp [insert_eq_of_mem (mem_univ e)])
    (fun {S e} _ _ hrk ↦ by
      rw [unif_rk_eq, unif_rk_eq] at hrk
      rcases set_fin2_cases S with rfl | rfl | rfl | rfl
      · rw [nonGCDMult_empty]; exact one_dvd _
      · fin_cases e
        · simp at hrk
        · have hpair : (insert (1 : Fin 2) ({0} : Set (Fin 2))) = univ := by
            ext x; fin_cases x <;> simp
          change min (insert (1 : Fin 2) ({0} : Set (Fin 2))).ncard 1 ≠
            min ({0} : Set (Fin 2)).ncard 1 at hrk
          rw [hpair] at hrk; simp at hrk
      · fin_cases e
        · have hpair : (insert (0 : Fin 2) ({1} : Set (Fin 2))) = univ := by
            ext x; fin_cases x <;> simp
          change min (insert (0 : Fin 2) ({1} : Set (Fin 2))).ncard 1 ≠
            min ({1} : Set (Fin 2)).ncard 1 at hrk
          rw [hpair] at hrk; simp at hrk
        · simp at hrk
      · simp [insert_eq_of_mem (mem_univ e)] at hrk)
    (fun {X Y F T} hmol ↦ by
      have hXY := hmol.subset
      have hFTu_eq := hmol.sdiff_eq
      have hrk_top := hmol.rk_top
      obtain ⟨_, _, _, _, _, _, hFT, _, hrk⟩ := hmol
      rcases set_fin2_cases X with rfl | rfl | rfl | rfl <;>
        rcases set_fin2_cases Y with rfl | rfl | rfl | rfl
      · have hFTu : F ∪ T = ∅ := by simpa using hFTu_eq.symm
        obtain ⟨rfl, rfl⟩ := union_eq_empty_iff.mp hFTu; simp
      · have hFTu : F ∪ T = {0} := by simpa using hFTu_eq.symm
        rcases set_fin2_cases F with rfl | rfl | rfl | rfl
        · rw [empty_union] at hFTu; subst hFTu; simp
        · have hT : T = ∅ := by
            ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
            have h0 : x = 0 := mem_singleton_iff.mp (hFTu ▸ Or.inr hx)
            subst h0; exact hFT.le_bot ⟨mem_singleton 0, hx⟩
          subst hT; simp [mul_comm]
        · exfalso
          have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hFTu ▸ Or.inl (mem_singleton 1)
          simp at this
        · exfalso; have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hFTu ▸ Or.inl (mem_univ 1)
          simp at this
      · have hFTu : F ∪ T = {1} := by simpa using hFTu_eq.symm
        rcases set_fin2_cases F with rfl | rfl | rfl | rfl
        · rw [empty_union] at hFTu; subst hFTu; simp
        · exfalso
          have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hFTu ▸ Or.inl (mem_singleton 0)
          simp at this
        · have hT : T = ∅ := by
            ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
            have h1 : x = 1 := mem_singleton_iff.mp (hFTu ▸ Or.inr hx)
            subst h1; exact hFT.le_bot ⟨mem_singleton 1, hx⟩
          subst hT; simp [mul_comm]
        · exfalso; have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hFTu ▸ Or.inl (mem_univ 0)
          simp at this
      · exfalso
        have hrk0 := hrk {0} (empty_subset _) (subset_univ _)
        have hrk1 := hrk {1} (empty_subset _) (subset_univ _)
        rw [unif_rk_eq, unif_rk_eq, ncard_empty, ncard_singleton] at hrk0 hrk1
        rw [unif_rk_eq, unif_rk_eq, ncard_empty] at hrk_top
        simp only [Nat.min_eq_left (Nat.zero_le 1), Nat.min_eq_left (le_refl 1), zero_add,
          ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
          Nat.min_eq_right (show 1 ≤ 2 by omega)] at hrk0 hrk1 hrk_top
        have h0F : (0 : Fin 2) ∈ F := by
          by_contra h0
          rw [disjoint_singleton_left.mpr h0 |>.inter_eq, ncard_empty] at hrk0; omega
        have h1F : (1 : Fin 2) ∈ F := by
          by_contra h1
          rw [disjoint_singleton_left.mpr h1 |>.inter_eq, ncard_empty] at hrk1; omega
        have hFu : F = univ := by ext x; fin_cases x <;> simp [h0F, h1F]
        rw [hFu] at hrk_top; simp at hrk_top
      · exfalso; exact notMem_empty (0 : Fin 2) (hXY (mem_singleton 0))
      · have hFTu : F ∪ T = ∅ := by simpa using hFTu_eq.symm
        obtain ⟨rfl, rfl⟩ := union_eq_empty_iff.mp hFTu; simp
      · exfalso; have := hXY (mem_singleton (0 : Fin 2)); simp at this
      · have hFTu : F ∪ T = {1} := by
          rw [show (univ : Set (Fin 2)) \ {0} = {1} by ext x; fin_cases x <;> simp] at hFTu_eq
          exact hFTu_eq.symm
        rcases set_fin2_cases F with rfl | rfl | rfl | rfl
        · rw [empty_union] at hFTu; subst hFTu
          have : ({0} : Set (Fin 2)) ∪ {1} = univ := by ext x; fin_cases x <;> simp
          rw [union_empty, this]
        · exfalso
          have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hFTu ▸ Or.inl (mem_singleton 0)
          simp at this
        · have hT : T = ∅ := by
            ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
            have h1 : x = 1 := mem_singleton_iff.mp (hFTu ▸ Or.inr hx)
            subst h1; exact hFT.le_bot ⟨mem_singleton 1, hx⟩
          subst hT
          have : ({0} : Set (Fin 2)) ∪ {1} = univ := by ext x; fin_cases x <;> simp
          rw [union_empty, this, mul_comm]
        · exfalso; have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hFTu ▸ Or.inl (mem_univ 0)
          simp at this
      · exfalso; exact notMem_empty (1 : Fin 2) (hXY (mem_singleton 1))
      · exfalso; have := hXY (mem_singleton (1 : Fin 2)); simp at this
      · have hFTu : F ∪ T = ∅ := by simpa using hFTu_eq.symm
        obtain ⟨rfl, rfl⟩ := union_eq_empty_iff.mp hFTu; simp
      · have hFTu : F ∪ T = {0} := by
          rw [show (univ : Set (Fin 2)) \ {1} = {0} by ext x; fin_cases x <;> simp] at hFTu_eq
          exact hFTu_eq.symm
        rcases set_fin2_cases F with rfl | rfl | rfl | rfl
        · rw [empty_union] at hFTu; subst hFTu
          have : ({1} : Set (Fin 2)) ∪ {0} = univ := by ext x; fin_cases x <;> simp
          rw [union_empty, this]
        · have hT : T = ∅ := by
            ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
            have h0 : x = 0 := mem_singleton_iff.mp (hFTu ▸ Or.inr hx)
            subst h0; exact hFT.le_bot ⟨mem_singleton 0, hx⟩
          subst hT
          have : ({1} : Set (Fin 2)) ∪ {0} = univ := by ext x; fin_cases x <;> simp
          rw [union_empty, this, mul_comm]
        · exfalso
          have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hFTu ▸ Or.inl (mem_singleton 1)
          simp at this
        · exfalso; have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hFTu ▸ Or.inl (mem_univ 1)
          simp at this
      · exfalso; exact notMem_empty (0 : Fin 2) (hXY (mem_univ 0))
      · exfalso; have := hXY (mem_univ (1 : Fin 2)); simp at this
      · exfalso; have := hXY (mem_univ (0 : Fin 2)); simp at this
      · have hFTu : F ∪ T = ∅ := by simpa using hFTu_eq.symm
        obtain ⟨rfl, rfl⟩ := union_eq_empty_iff.mp hFTu; simp)
    (fun X Y hXY hYE hrk ↦ nonGCD_p1 X Y hXY hYE hrk)
    (fun X Y hXY hYE hrk ↦ nonGCD_p2 X Y hXY hYE hrk)

/-- The GCD property is non-trivial: `nonGCDWitness` is a genuine arithmetic matroid on `unif 1 2`
that does not satisfy `HasGCDProperty`. -/
theorem exists_not_hasGCDProperty : ∃ A : ArithmeticMatroid (Fin 2), ¬ A.HasGCDProperty := by
  refine ⟨nonGCDWitness, fun h ↦ ?_⟩
  have h2 := (h univ (Subset.rfl)).2 2 fun I hI ↦ by
    have hcard : I.ncard = 1 := by
      have := hI.rk_eq_ncard
      change (unif 1 2).rk univ = I.ncard at this
      rw [unif_rk_eq] at this
      simp at this
      exact this.symm
    change 2 ∣ nonGCDMult I
    simp [nonGCDMult, hcard]
  change 2 ∣ nonGCDMult univ at h2
  rw [nonGCDMult_univ] at h2
  omega

end Witnesses

end ArithmeticMatroid

end PaperLib.Matroid
