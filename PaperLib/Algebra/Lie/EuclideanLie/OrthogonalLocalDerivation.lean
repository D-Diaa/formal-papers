module

public import PaperLib.Algebra.Lie.LocalMaps
public import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
public import Mathlib.Algebra.Lie.Killing

import Mathlib.Algebra.Lie.Derivation.Killing
import TauCeti.Algebra.Lie.Orthogonal.Killing

/-!
# Locally Inner Maps and Local Derivations of Orthogonal Lie Algebras

This module characterizes locally inner linear endomorphisms and local Lie derivations of the
definite orthogonal matrix Lie algebra `LieAlgebra.Orthogonal.so ι R` over commutative rings and
characteristic-zero fields.

1. **Locally inner linear maps (`PaperLib.LieAlgebra.Orthogonal.IsLocallyInner`)**: an `R`-linear
   endomorphism `Δ : so ι R →ₗ[R] so ι R` is locally inner if at every `X : so ι R` there exists
   `A : so ι R` with `Δ X = ⁅A, X⁆`. Locally inner maps contain all inner derivations and form an
   `R`-submodule of linear endomorphisms.
2. **Commutator entry readout and entry rigidity**: we compute the exact `(p, q)` matrix entry of
   `⁅A, skewSingle i j⁆` for any `A : so ι R` (`lie_skewSingle_apply`) and deduce off-support
   vanishing, diagonal-pair vanishing when `IsUnit (2 : R)`, and row/column readout of `A` off
   `{i, j}`. Evaluating a locally inner map `Δ` on single and two-term combinations of
   `skewSingle` generators forces support vanishing, skew-symmetry, and auxiliary-index
   independence of the candidate matrix entries `(Δ (skewSingle i j)).val k j`.
3. **Global innerness of locally inner maps (`exists_ad_eq_of_isLocallyInner`)**: over *any*
   commutative ring `R` with `IsUnit (2 : R)` and *any* finite index type `ι`, every locally inner
   `R`-linear map on `so ι R` equals `LieAlgebra.ad R (so ι R) B` for some global `B : so ι R`.
   The proof splits into `Fintype.card ι ≤ 2` (where `so ι R` is abelian via
   `isLieAbelian_so_of_card_le_two`, forcing `Δ = 0 = ad 0`) and `3 ≤ Fintype.card ι` (where `B`
   is reconstructed entrywise from `Δ` and verified on `soBasis h2`).
4. **Local derivations of `so ι K` in characteristic zero**: over any field `K` of characteristic
   zero, when `3 ≤ Fintype.card ι`, `so ι K` has trivial radical (`hasTrivialRadical_so`) and
   nondegenerate Killing form (`isKilling_so`), so every derivation is inner
   (`exists_ad_eq_of_derivation`) and hence every local derivation is inner
   (`exists_ad_eq_of_isLocalDerivation`). Combining with abelian rigidity for `Fintype.card ι ≤ 2`
   shows that for *every* finite index type `ι`, every local derivation of `so ι K` is a global
   derivation (`exists_derivation_eq_of_isLocalDerivation`) and no proper local derivation exists
   (`not_isProperLocalDerivation_so`).
5. **Sharpness**: on `so (Fin 2) R` over any nontrivial commutative ring with `2` invertible (and
   concretely over `ℚ`), `LinearMap.id` is a global (hence local) Lie derivation that is not inner,
   establishing sharpness of `3 ≤ Fintype.card ι` in `exists_ad_eq_of_derivation` and
   `exists_ad_eq_of_isLocalDerivation`.

## Main definitions

* `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner`: locally inner `R`-linear endomorphisms of
  `so ι R`.

## Main results

* `PaperLib.LieAlgebra.Orthogonal.isLocallyInner_def`,
  `PaperLib.LieAlgebra.Orthogonal.isLocallyInner_iff`,
  `PaperLib.LieAlgebra.Orthogonal.isLocallyInner_ad`,
  `PaperLib.LieAlgebra.Orthogonal.isLocallyInner_zero`,
  `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner.add`,
  `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner.neg`,
  `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner.sub`,
  `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner.smul`: unfolding and `R`-linear closure properties
  of locally inner linear endomorphisms of `so ι R`.
* `PaperLib.LieAlgebra.Orthogonal.val_apply_swap`,
  `PaperLib.LieAlgebra.Orthogonal.lie_skewSingle_apply`,
  `PaperLib.LieAlgebra.Orthogonal.lie_skewSingle_apply_of_ne`,
  `PaperLib.LieAlgebra.Orthogonal.lie_skewSingle_apply_self`,
  `PaperLib.LieAlgebra.Orthogonal.lie_skewSingle_apply_right`,
  `PaperLib.LieAlgebra.Orthogonal.lie_skewSingle_apply_left`: skew-symmetric entry swap and exact
  matrix entry formulas for `⁅A, skewSingle i j⁆`.
* `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner.apply_skewSingle_self`,
  `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner.apply_skewSingle_of_ne`,
  `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner.apply_skewSingle_add_swap`,
  `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner.apply_skewSingle_eq_of_ne`: entry rigidity of
  locally inner maps on elementary skew-symmetric generators.
* `PaperLib.LieAlgebra.Orthogonal.isLieAbelian_so_of_card_le_two`,
  `PaperLib.LieAlgebra.Orthogonal.exists_ad_eq_of_isLocallyInner`,
  `PaperLib.LieAlgebra.Orthogonal.isLocallyInner_iff_exists_ad_eq`: low-rank abelianness and global
  innerness of locally inner maps over any commutative ring with `IsUnit (2 : R)`.
* `PaperLib.LieAlgebra.Orthogonal.hasTrivialRadical_so`,
  `PaperLib.LieAlgebra.Orthogonal.isKilling_so`,
  `PaperLib.LieAlgebra.Orthogonal.exists_ad_eq_of_derivation`,
  `PaperLib.LieAlgebra.Orthogonal.exists_ad_eq_of_isLocalDerivation`,
  `PaperLib.LieAlgebra.Orthogonal.exists_derivation_eq_of_isLocalDerivation`,
  `PaperLib.LieAlgebra.Orthogonal.not_isProperLocalDerivation_so`: characteristic-zero structure and
  Ayupov–Kudaybergenov theorem for `so ι K`.
* `PaperLib.LieAlgebra.Orthogonal.exists_derivation_eq_id_so_fin_two`,
  `PaperLib.LieAlgebra.Orthogonal.isLocalDerivation_id_so_fin_two`,
  `PaperLib.LieAlgebra.Orthogonal.not_isLocallyInner_id_so_fin_two`,
  `PaperLib.LieAlgebra.Orthogonal.not_exists_ad_eq_id_so_fin_two`,
  `PaperLib.LieAlgebra.Orthogonal.id_so_fin_two_rat_sharpness`: sharpness of `3 ≤ Fintype.card ι`
  on `so (Fin 2)`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972,
  ISBN 0-387-90053-5, DOI: 10.1007/978-1-4612-6398-2.
* V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Springer, 1984,
  ISBN 0-387-90969-9, DOI: 10.1007/978-1-4612-1126-6.
* R. V. Kadison, *Local derivations*, Journal of Algebra (1990),
  DOI: 10.1016/0021-8693(90)90095-6.
* D. R. Larson and A. R. Sourour, *Local derivations and local automorphisms of B(X)*,
  Proceedings of Symposia in Pure Mathematics (1990), DOI: 10.1090/pspum/051.2/1077437.
* M. Itoh, *Capelli Elements for the Orthogonal Lie Algebras*, Journal of Lie Theory (2000),
  DOI: 10.5802/jolt.217.
-/

public section

namespace PaperLib.LieAlgebra.Orthogonal

open _root_.LieAlgebra.Orthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Locally inner linear maps on `so ι R` -/

section LocallyInner

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- An `R`-linear endomorphism `Δ : so ι R →ₗ[R] so ι R` is *locally inner* if for every
`X : so ι R` there exists `A : so ι R` such that `Δ X = ⁅A, X⁆`. -/
def IsLocallyInner (Δ : so ι R →ₗ[R] so ι R) : Prop :=
  ∀ X : so ι R, ∃ A : so ι R, Δ X = ⁅A, X⁆

/-- Definitional unfolding of `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner`. -/
theorem isLocallyInner_def {Δ : so ι R →ₗ[R] so ι R} :
    IsLocallyInner Δ ↔ ∀ X : so ι R, ∃ A : so ι R, Δ X = ⁅A, X⁆ :=
  Iff.rfl

/-- Characterization of `PaperLib.LieAlgebra.Orthogonal.IsLocallyInner`. -/
@[grind =]
theorem isLocallyInner_iff {Δ : so ι R →ₗ[R] so ι R} :
    IsLocallyInner Δ ↔ ∀ X : so ι R, ∃ A : so ι R, Δ X = ⁅A, X⁆ :=
  Iff.rfl

/-- Every inner derivation `LieAlgebra.ad R (so ι R) B` is locally inner. -/
theorem isLocallyInner_ad (B : so ι R) :
    IsLocallyInner (_root_.LieAlgebra.ad R (so ι R) B) :=
  fun _ ↦ ⟨B, rfl⟩

/-- The zero `R`-linear endomorphism on `so ι R` is locally inner. -/
theorem isLocallyInner_zero : IsLocallyInner (0 : so ι R →ₗ[R] so ι R) :=
  fun _ ↦ ⟨0, by simp⟩

/-- The sum of two locally inner `R`-linear maps on `so ι R` is locally inner. -/
theorem IsLocallyInner.add {Δ₁ Δ₂ : so ι R →ₗ[R] so ι R}
    (h₁ : IsLocallyInner Δ₁) (h₂ : IsLocallyInner Δ₂) :
    IsLocallyInner (Δ₁ + Δ₂) := fun X ↦ by
  obtain ⟨A₁, hA₁⟩ := h₁ X
  obtain ⟨A₂, hA₂⟩ := h₂ X
  exact ⟨A₁ + A₂, by simp [hA₁, hA₂, add_lie]⟩

/-- The negation of a locally inner `R`-linear map on `so ι R` is locally inner. -/
theorem IsLocallyInner.neg {Δ : so ι R →ₗ[R] so ι R} (h : IsLocallyInner Δ) :
    IsLocallyInner (-Δ) := fun X ↦ by
  obtain ⟨A, hA⟩ := h X
  exact ⟨-A, by simp [hA]⟩

/-- The difference of two locally inner `R`-linear maps on `so ι R` is locally inner. -/
theorem IsLocallyInner.sub {Δ₁ Δ₂ : so ι R →ₗ[R] so ι R}
    (h₁ : IsLocallyInner Δ₁) (h₂ : IsLocallyInner Δ₂) :
    IsLocallyInner (Δ₁ - Δ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Any `R`-scalar multiple of a locally inner `R`-linear map on `so ι R` is locally inner. -/
theorem IsLocallyInner.smul (r : R) {Δ : so ι R →ₗ[R] so ι R} (h : IsLocallyInner Δ) :
    IsLocallyInner (r • Δ) := fun X ↦ by
  obtain ⟨A, hA⟩ := h X
  exact ⟨r • A, by simp [hA]⟩

end LocallyInner

/-! ### 2. Matrix commutator entry formula and locally inner entry rigidity -/

section EntryRigidity

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Skew-symmetry of matrix entries for `A : so ι R`: `A.val i j = -A.val j i`. -/
theorem val_apply_swap (A : so ι R) (i j : ι) : A.val i j = -A.val j i := by
  have h := congrFun (congrFun ((mem_so ι R A.val).mp A.2) j) i
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h

/-- Exact `(p, q)` matrix entry of the commutator `⁅A, skewSingle i j⁆` in `so ι R`. -/
theorem lie_skewSingle_apply (A : so ι R) (i j p q : ι) :
    ((⁅A, skewSingle (R := R) i j⁆ : so ι R) : Matrix ι ι R) p q =
      (if j = q then A.val p i else 0) - (if i = q then A.val p j else 0) -
        (if i = p then A.val j q else 0) + (if j = p then A.val i q else 0) := by
  have hmul_right (M : Matrix ι ι R) (a b r s : ι) :
      (M * Matrix.single a b (1 : R)) r s = if b = s then M r a else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hbs : b = s
    · subst hbs
      simp
    · simp [hbs]
  have hmul_left (M : Matrix ι ι R) (a b r s : ι) :
      (Matrix.single a b (1 : R) * M) r s = if a = r then M b s else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul]
    by_cases har : a = r
    · subst har
      simp
    · simp [har]
  change (A.val * (skewSingle (R := R) i j : Matrix ι ι R) -
      (skewSingle (R := R) i j : Matrix ι ι R) * A.val) p q = _
  rw [val_skewSingle, mul_sub, sub_mul, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
    hmul_right, hmul_right, hmul_left, hmul_left]
  ring

/-- Off-support vanishing of `⁅A, skewSingle i j⁆`: at any `(p, q)` with `p, q ∉ {i, j}`, the
`(p, q)` entry vanishes. -/
theorem lie_skewSingle_apply_of_ne (A : so ι R) {i j p q : ι}
    (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j) :
    ((⁅A, skewSingle (R := R) i j⁆ : so ι R) : Matrix ι ι R) p q = 0 := by
  rw [lie_skewSingle_apply]
  simp [hpi.symm, hpj.symm, hqi.symm, hqj.symm]

/-- Generator-support vanishing of `⁅A, skewSingle i j⁆`: when `IsUnit (2 : R)`, the `(i, j)`
entry of `⁅A, skewSingle i j⁆` vanishes. -/
theorem lie_skewSingle_apply_self (h2 : IsUnit (2 : R)) (A : so ι R) (i j : ι) :
    ((⁅A, skewSingle (R := R) i j⁆ : so ι R) : Matrix ι ι R) i j = 0 := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [lie_skewSingle_apply]
    simp [hij, Ne.symm hij, diag_eq_zero_of_mem_so h2 A.2]

/-- Column readout of `A : so ι R` from `⁅A, skewSingle i j⁆`: for `i ≠ j` and `k ∉ {i, j}`, the
`(k, j)` entry of `⁅A, skewSingle i j⁆` equals `A.val k i`. -/
theorem lie_skewSingle_apply_right (A : so ι R) {i j k : ι}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ((⁅A, skewSingle (R := R) i j⁆ : so ι R) : Matrix ι ι R) k j = A.val k i := by
  rw [lie_skewSingle_apply]
  simp [hij, hki.symm, hkj.symm]

/-- Row readout of `A : so ι R` from `⁅A, skewSingle i j⁆`: for `i ≠ j` and `k ∉ {i, j}`, the
`(i, k)` entry of `⁅A, skewSingle i j⁆` equals `A.val k j`. -/
theorem lie_skewSingle_apply_left (A : so ι R) {i j k : ι}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ((⁅A, skewSingle (R := R) i j⁆ : so ι R) : Matrix ι ι R) i k = A.val k j := by
  rw [lie_skewSingle_apply]
  simp [hij.symm, hki.symm, hkj.symm, val_apply_swap A k j]

/-- For a locally inner map `Δ` on `so ι R` with `IsUnit (2 : R)`, the `(i, j)` entry of
`Δ (skewSingle i j)` vanishes. -/
theorem IsLocallyInner.apply_skewSingle_self (h2 : IsUnit (2 : R))
    {Δ : so ι R →ₗ[R] so ι R} (hΔ : IsLocallyInner Δ) (i j : ι) :
    (Δ (skewSingle i j)).val i j = 0 := by
  obtain ⟨A, hA⟩ := hΔ (skewSingle i j)
  rw [hA]
  exact lie_skewSingle_apply_self h2 A i j

/-- For a locally inner map `Δ` on `so ι R`, `Δ (skewSingle i j)` vanishes at every `(p, q)` off
`{i, j}`. -/
theorem IsLocallyInner.apply_skewSingle_of_ne {Δ : so ι R →ₗ[R] so ι R}
    (hΔ : IsLocallyInner Δ) {i j p q : ι}
    (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j) :
    (Δ (skewSingle i j)).val p q = 0 := by
  obtain ⟨A, hA⟩ := hΔ (skewSingle i j)
  rw [hA]
  exact lie_skewSingle_apply_of_ne A hpi hpj hqi hqj

/-- Skew-symmetry of readout entries for a locally inner map `Δ` on `so ι R`: when
`IsUnit (2 : R)` and `i, j, k` are pairwise distinct,
`(Δ (skewSingle i j)).val k j + (Δ (skewSingle k j)).val i j = 0`. -/
theorem IsLocallyInner.apply_skewSingle_add_swap (h2 : IsUnit (2 : R))
    {Δ : so ι R →ₗ[R] so ι R} (hΔ : IsLocallyInner Δ) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    (Δ (skewSingle i j)).val k j + (Δ (skewSingle k j)).val i j = 0 := by
  obtain ⟨A, hA⟩ := hΔ (skewSingle i j + skewSingle k j)
  rw [map_add, lie_add] at hA
  have hkj_entry : (Δ (skewSingle i j)).val k j = A.val k i := by
    have h := congrFun (congrFun (congrArg Subtype.val hA) k) j
    simp only [AddMemClass.coe_add, Matrix.add_apply, hΔ.apply_skewSingle_self h2 k j,
      lie_skewSingle_apply_self h2 A k j, add_zero,
      lie_skewSingle_apply_right A hij hik.symm hkj] at h
    exact h
  have hij_entry : (Δ (skewSingle k j)).val i j = A.val i k := by
    have h := congrFun (congrFun (congrArg Subtype.val hA) i) j
    simp only [AddMemClass.coe_add, Matrix.add_apply, hΔ.apply_skewSingle_self h2 i j,
      lie_skewSingle_apply_self h2 A i j, zero_add,
      lie_skewSingle_apply_right A hkj hik hij] at h
    exact h
  rw [hkj_entry, hij_entry, val_apply_swap A k i, neg_add_cancel]

/-- Auxiliary-index independence for a locally inner map `Δ` on `so ι R`: for `i ≠ k` and
`j₁, j₂ ∉ {i, k}`, `(Δ (skewSingle i j₁)).val k j₁ = (Δ (skewSingle i j₂)).val k j₂`. -/
theorem IsLocallyInner.apply_skewSingle_eq_of_ne {Δ : so ι R →ₗ[R] so ι R}
    (hΔ : IsLocallyInner Δ) {i k j₁ j₂ : ι}
    (hik : i ≠ k) (hj₁i : j₁ ≠ i) (hj₁k : j₁ ≠ k) (hj₂i : j₂ ≠ i) (hj₂k : j₂ ≠ k) :
    (Δ (skewSingle i j₁)).val k j₁ = (Δ (skewSingle i j₂)).val k j₂ := by
  by_cases hj : j₁ = j₂
  · subst hj
    rfl
  · obtain ⟨A, hA⟩ := hΔ (skewSingle i j₁ + skewSingle i j₂)
    rw [map_add, lie_add] at hA
    have h1 : (Δ (skewSingle i j₁)).val k j₁ = A.val k i := by
      have h := congrFun (congrFun (congrArg Subtype.val hA) k) j₁
      simp only [AddMemClass.coe_add, Matrix.add_apply,
        hΔ.apply_skewSingle_of_ne hik.symm hj₂k.symm hj₁i hj,
        lie_skewSingle_apply_of_ne A hik.symm hj₂k.symm hj₁i hj, add_zero,
        lie_skewSingle_apply_right A hj₁i.symm hik.symm hj₁k.symm] at h
      exact h
    have h2 : (Δ (skewSingle i j₂)).val k j₂ = A.val k i := by
      have h := congrFun (congrFun (congrArg Subtype.val hA) k) j₂
      simp only [AddMemClass.coe_add, Matrix.add_apply,
        hΔ.apply_skewSingle_of_ne hik.symm hj₁k.symm hj₂i (Ne.symm hj),
        lie_skewSingle_apply_of_ne A hik.symm hj₁k.symm hj₂i (Ne.symm hj), zero_add,
        lie_skewSingle_apply_right A hj₂i.symm hik.symm hj₂k.symm] at h
      exact h
    exact h1.trans h2.symm

end EntryRigidity

/-! ### 3. Low-rank abelianness and global innerness of locally inner maps -/

private lemma exists_ne_ne_of_three_le_card {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) (a b : ι) :
    ∃ c : ι, c ≠ a ∧ c ≠ b := by
  classical
  have hab : ({a, b} : Finset ι).card ≤ 2 := Finset.card_le_two
  have hpos : 0 < (Finset.univ \ {a, b} : Finset ι).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.2⟩

section GlobalInnerness

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- When `IsUnit (2 : R)` and `Fintype.card ι ≤ 2`, the orthogonal Lie algebra `so ι R` is
abelian (its rank is `0` or `1`). -/
theorem isLieAbelian_so_of_card_le_two (h2 : IsUnit (2 : R)) (hcard : Fintype.card ι ≤ 2) :
    IsLieAbelian (so ι R) := by
  let e := Fintype.equivFin ι
  let _ : LinearOrder ι := LinearOrder.lift' e e.injective
  have hsub : Subsingleton {p : ι × ι // p.1 < p.2} := by
    refine ⟨fun p q ↦ ?_⟩
    have hp1 : (e p.1.1).val < (e p.1.2).val := p.2
    have hq1 : (e q.1.1).val < (e q.1.2).val := q.2
    apply Subtype.ext
    apply Prod.ext
    · exact e.injective (Fin.ext (by omega))
    · exact e.injective (Fin.ext (by omega))
  refine ⟨fun X Y ↦ ?_⟩
  rcases isEmpty_or_nonempty {p : ι × ι // p.1 < p.2} with hemp | ⟨⟨p₀⟩⟩
  · have hX : X = 0 := (soBasis h2).ext_elem fun p ↦ hemp.elim p
    rw [hX, zero_lie]
  · have huniv : (Finset.univ : Finset {p : ι × ι // p.1 < p.2}) = {p₀} := by
      ext q
      simp [Subsingleton.elim q p₀]
    have hX : X = ((soBasis h2).repr X p₀) • soBasis h2 p₀ := by
      conv_lhs => rw [← (soBasis h2).sum_repr X]
      rw [huniv, Finset.sum_singleton]
    have hY : Y = ((soBasis h2).repr Y p₀) • soBasis h2 p₀ := by
      conv_lhs => rw [← (soBasis h2).sum_repr Y]
      rw [huniv, Finset.sum_singleton]
    rw [hX, hY, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- Over any commutative ring `R` with `IsUnit (2 : R)` and any finite index type `ι`, every
locally inner `R`-linear endomorphism of `so ι R` is globally inner. -/
theorem exists_ad_eq_of_isLocallyInner (h2 : IsUnit (2 : R))
    {Δ : so ι R →ₗ[R] so ι R} (hΔ : IsLocallyInner Δ) :
    ∃ B : so ι R, _root_.LieAlgebra.ad R (so ι R) B = Δ := by
  by_cases hcard : 3 ≤ Fintype.card ι
  · let third (p q : ι) : ι := (exists_ne_ne_of_three_le_card hcard p q).choose
    have hthird (p q : ι) : third p q ≠ p ∧ third p q ≠ q :=
      (exists_ne_ne_of_three_le_card hcard p q).choose_spec
    let Bmat : Matrix ι ι R := Matrix.of fun p q ↦
      if p = q then 0 else (Δ (skewSingle q (third p q))).val p (third p q)
    have hBmat_apply {p q j : ι} (hpq : p ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
        Bmat p q = (Δ (skewSingle q j)).val p j := by
      simp only [Bmat, Matrix.of_apply, hpq, ↓reduceIte]
      exact hΔ.apply_skewSingle_eq_of_ne hpq.symm (hthird p q).2 (hthird p q).1 hjq hjp
    have hBmem : Bmat ∈ so ι R := by
      rw [mem_so]
      ext p q
      simp only [Matrix.transpose_apply, Matrix.neg_apply]
      by_cases hpq : p = q
      · subst hpq
        simp [Bmat]
      · obtain ⟨j, hjp, hjq⟩ := exists_ne_ne_of_three_le_card hcard p q
        rw [hBmat_apply (Ne.symm hpq) hjq hjp, hBmat_apply hpq hjp hjq]
        exact eq_neg_of_add_eq_zero_left
          (hΔ.apply_skewSingle_add_swap h2 hjp.symm hpq hjq.symm)
    let B : so ι R := ⟨Bmat, hBmem⟩
    have hskew (i j : ι) (hij : i ≠ j) :
        ⁅B, skewSingle (R := R) i j⁆ = Δ (skewSingle i j) := by
      have hcol (k : ι) (hki : k ≠ i) (hkj : k ≠ j) :
          ((⁅B, skewSingle (R := R) i j⁆ : so ι R) : Matrix ι ι R) k j =
            (Δ (skewSingle i j)).val k j := by
        rw [lie_skewSingle_apply_right B hij hki hkj]
        exact hBmat_apply hki hkj.symm hij.symm
      have hrow (k : ι) (hki : k ≠ i) (hkj : k ≠ j) :
          ((⁅B, skewSingle (R := R) i j⁆ : so ι R) : Matrix ι ι R) i k =
            (Δ (skewSingle i j)).val i k := by
        rw [lie_skewSingle_apply_left B hij hki hkj]
        change Bmat k j = (Δ (skewSingle i j)).val i k
        rw [hBmat_apply hkj hki.symm hij, skewSingle_swap, map_neg, NegMemClass.coe_neg,
          Matrix.neg_apply, ← val_apply_swap (Δ (skewSingle i j)) i k]
      apply Subtype.ext
      ext p q
      by_cases hp : p = i ∨ p = j <;> by_cases hq : q = i ∨ q = j
      · rcases hp with hp | hp <;> rcases hq with hq | hq
        · rw [hp, hq, diag_eq_zero_of_mem_so h2 (⁅B, skewSingle i j⁆).2,
            diag_eq_zero_of_mem_so h2 (Δ (skewSingle i j)).2]
        · rw [hp, hq, lie_skewSingle_apply_self h2 B i j, hΔ.apply_skewSingle_self h2 i j]
        · rw [hp, hq, val_apply_swap ⁅B, skewSingle i j⁆ j i,
            val_apply_swap (Δ (skewSingle i j)) j i,
            lie_skewSingle_apply_self h2 B i j, hΔ.apply_skewSingle_self h2 i j]
        · rw [hp, hq, diag_eq_zero_of_mem_so h2 (⁅B, skewSingle i j⁆).2,
            diag_eq_zero_of_mem_so h2 (Δ (skewSingle i j)).2]
      · push Not at hq
        rcases hp with rfl | rfl
        · exact hrow q hq.1 hq.2
        · rw [val_apply_swap ⁅B, skewSingle i p⁆ p q, val_apply_swap (Δ (skewSingle i p)) p q,
            hcol q hq.1 hq.2]
      · push Not at hp
        rcases hq with rfl | rfl
        · rw [val_apply_swap ⁅B, skewSingle q j⁆ p q, val_apply_swap (Δ (skewSingle q j)) p q,
            hrow p hp.1 hp.2]
        · exact hcol p hp.1 hp.2
      · push Not at hp hq
        rw [lie_skewSingle_apply_of_ne B hp.1 hp.2 hq.1 hq.2,
          hΔ.apply_skewSingle_of_ne hp.1 hp.2 hq.1 hq.2]
    let e := Fintype.equivFin ι
    let _ : LinearOrder ι := LinearOrder.lift' e e.injective
    refine ⟨B, (soBasis (R := R) h2).ext fun p ↦ ?_⟩
    rw [soBasis_apply, _root_.LieAlgebra.ad_apply]
    exact hskew p.1.1 p.1.2 p.2.ne
  · have _ : IsLieAbelian (so ι R) := isLieAbelian_so_of_card_le_two h2 (by omega)
    refine ⟨0, ?_⟩
    ext X : 1
    obtain ⟨A, hA⟩ := hΔ X
    simp [hA, trivial_lie_zero]

/-- Characterization of locally inner maps on `so ι R` when `IsUnit (2 : R)`: `Δ` is locally inner
if and only if `Δ = LieAlgebra.ad R (so ι R) B` for some `B : so ι R`. -/
theorem isLocallyInner_iff_exists_ad_eq (h2 : IsUnit (2 : R)) {Δ : so ι R →ₗ[R] so ι R} :
    IsLocallyInner Δ ↔ ∃ B : so ι R, _root_.LieAlgebra.ad R (so ι R) B = Δ :=
  ⟨exists_ad_eq_of_isLocallyInner h2, fun ⟨B, hB⟩ ↦ hB ▸ isLocallyInner_ad B⟩

end GlobalInnerness

/-! ### 4. Ayupov–Kudaybergenov theorem for `so ι K` in characteristic zero -/

section LocalDerivationsCharZero

variable {ι K : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

/-- Over a field `K` of characteristic zero with `3 ≤ Fintype.card ι`, the orthogonal Lie algebra
`so ι K` has trivial solvable radical. -/
theorem hasTrivialRadical_so (hcard : 3 ≤ Fintype.card ι) :
    _root_.LieAlgebra.HasTrivialRadical K (so ι K) :=
  TauCeti.hasTrivialRadical_so K hcard

/-- Over a field `K` of characteristic zero with `3 ≤ Fintype.card ι`, the Killing form of
`so ι K` is nondegenerate (`LieAlgebra.IsKilling K (so ι K)`). -/
theorem isKilling_so (hcard : 3 ≤ Fintype.card ι) :
    _root_.LieAlgebra.IsKilling K (so ι K) := by
  have : Module.Finite K (so ι K) := finite_so_of_isUnit_two (IsUnit.mk0 (2 : K) two_ne_zero)
  have : _root_.LieAlgebra.HasTrivialRadical K (so ι K) := hasTrivialRadical_so hcard
  infer_instance

/-- Over a field `K` of characteristic zero with `3 ≤ Fintype.card ι`, every Lie derivation of
`so ι K` is inner (`LieDerivation.ad K (so ι K) B = D`). -/
theorem exists_ad_eq_of_derivation (hcard : 3 ≤ Fintype.card ι)
    (D : LieDerivation K (so ι K) (so ι K)) :
    ∃ B : so ι K, LieDerivation.ad K (so ι K) B = D := by
  have : Module.Finite K (so ι K) := finite_so_of_isUnit_two (IsUnit.mk0 (2 : K) two_ne_zero)
  have : _root_.LieAlgebra.IsKilling K (so ι K) := isKilling_so hcard
  exact LieDerivation.IsKilling.exists_eq_ad D

/-- **Ayupov–Kudaybergenov theorem for `so ι K` (innerness for `3 ≤ Fintype.card ι`)**: over a
field `K` of characteristic zero with `3 ≤ Fintype.card ι`, every local Lie derivation of `so ι K`
is an inner derivation `LieAlgebra.ad K (so ι K) B`. -/
theorem exists_ad_eq_of_isLocalDerivation (hcard : 3 ≤ Fintype.card ι)
    {Δ : so ι K →ₗ[K] so ι K} (hΔ : LieDerivation.IsLocalDerivation Δ) :
    ∃ B : so ι K, _root_.LieAlgebra.ad K (so ι K) B = Δ := by
  apply exists_ad_eq_of_isLocallyInner (IsUnit.mk0 (2 : K) two_ne_zero)
  intro X
  obtain ⟨D, hDX⟩ := LieDerivation.isLocalDerivation_iff.mp hΔ X
  obtain ⟨A, rfl⟩ := exists_ad_eq_of_derivation hcard D
  exact ⟨A, by simpa using hDX⟩

/-- **Global derivation rigidity of local derivations on `so ι K`**: over a field `K` of
characteristic zero and for *every* finite index type `ι`, every local Lie derivation of `so ι K`
is the underlying linear map of a global Lie derivation. -/
theorem exists_derivation_eq_of_isLocalDerivation
    {Δ : so ι K →ₗ[K] so ι K} (hΔ : LieDerivation.IsLocalDerivation Δ) :
    ∃ D : LieDerivation K (so ι K) (so ι K), (D : so ι K →ₗ[K] so ι K) = Δ := by
  by_cases hcard : 3 ≤ Fintype.card ι
  · obtain ⟨B, hB⟩ := exists_ad_eq_of_isLocalDerivation hcard hΔ
    exact ⟨LieDerivation.ad K (so ι K) B, by simp [hB]⟩
  · have _ : IsLieAbelian (so ι K) :=
      isLieAbelian_so_of_card_le_two (IsUnit.mk0 (2 : K) two_ne_zero) (by omega)
    exact LieDerivation.exists_derivation_eq_of_isLieAbelian Δ

/-- Over a field `K` of characteristic zero and for *every* finite index type `ι`, the orthogonal
Lie algebra `so ι K` admits no proper local Lie derivations. -/
theorem not_isProperLocalDerivation_so (Δ : so ι K →ₗ[K] so ι K) :
    ¬ LieDerivation.IsProperLocalDerivation Δ := by
  rw [LieDerivation.isProperLocalDerivation_iff]
  rintro ⟨hloc, hnot⟩
  exact hnot (exists_derivation_eq_of_isLocalDerivation hloc)

end LocalDerivationsCharZero

/-! ### 5. Sharpness of `3 ≤ Fintype.card ι` and concrete witnesses -/

section SharpnessAndWitnesses

variable {R : Type*} [CommRing R]

/-- On `so (Fin 2) R` with `IsUnit (2 : R)`, the identity linear map is a global Lie derivation. -/
theorem exists_derivation_eq_id_so_fin_two (h2 : IsUnit (2 : R)) :
    ∃ D : LieDerivation R (so (Fin 2) R) (so (Fin 2) R),
      (D : so (Fin 2) R →ₗ[R] so (Fin 2) R) = LinearMap.id := by
  have _ : IsLieAbelian (so (Fin 2) R) := isLieAbelian_so_of_card_le_two h2 (by simp)
  exact LieDerivation.exists_derivation_eq_of_isLieAbelian LinearMap.id

/-- On `so (Fin 2) R` with `IsUnit (2 : R)`, the identity linear map is a local Lie derivation. -/
theorem isLocalDerivation_id_so_fin_two (h2 : IsUnit (2 : R)) :
    LieDerivation.IsLocalDerivation (LinearMap.id : so (Fin 2) R →ₗ[R] so (Fin 2) R) := by
  obtain ⟨D, hD⟩ := exists_derivation_eq_id_so_fin_two h2
  rw [← hD]
  exact LieDerivation.isLocalDerivation_toLinearMap D

/-- On `so (Fin 2) R` over a nontrivial commutative ring `R` with `IsUnit (2 : R)`, the identity
linear map is not locally inner. -/
theorem not_isLocallyInner_id_so_fin_two [Nontrivial R] (h2 : IsUnit (2 : R)) :
    ¬ IsLocallyInner (LinearMap.id : so (Fin 2) R →ₗ[R] so (Fin 2) R) := by
  intro hloc
  have hzero : (1 : R) = 0 := by
    simpa [skewSingle_apply] using hloc.apply_skewSingle_self h2 (0 : Fin 2) 1
  exact one_ne_zero hzero

/-- **Sharpness of `3 ≤ Fintype.card ι` for innerness**: over any nontrivial commutative ring `R`
with `IsUnit (2 : R)`, `LinearMap.id` on `so (Fin 2) R` is a global (hence local) Lie derivation
that is not inner (`¬ ∃ B, LieAlgebra.ad R (so (Fin 2) R) B = LinearMap.id`). -/
theorem not_exists_ad_eq_id_so_fin_two [Nontrivial R] (h2 : IsUnit (2 : R)) :
    ¬ ∃ B : so (Fin 2) R, _root_.LieAlgebra.ad R (so (Fin 2) R) B = LinearMap.id := by
  rintro ⟨B, hB⟩
  exact not_isLocallyInner_id_so_fin_two h2 (hB ▸ isLocallyInner_ad B)

/-- Concrete sharpness witness on `so (Fin 2) ℚ`: `LinearMap.id` is a local Lie derivation of
`so (Fin 2) ℚ`, yet is not inner. -/
theorem id_so_fin_two_rat_sharpness :
    LieDerivation.IsLocalDerivation (LinearMap.id : so (Fin 2) ℚ →ₗ[ℚ] so (Fin 2) ℚ) ∧
      ¬ ∃ B : so (Fin 2) ℚ, _root_.LieAlgebra.ad ℚ (so (Fin 2) ℚ) B = LinearMap.id :=
  ⟨isLocalDerivation_id_so_fin_two (IsUnit.mk0 (2 : ℚ) two_ne_zero),
    not_exists_ad_eq_id_so_fin_two (IsUnit.mk0 (2 : ℚ) two_ne_zero)⟩

/-- Concrete positive and negative benchmark witness on the non-simple semisimple orthogonal Lie
algebra `so (Fin 4) ℚ` (`3 ≤ Fintype.card (Fin 4)`):
1. `3 ≤ Fintype.card (Fin 4)`;
2. `LieAlgebra.ad ℚ (so (Fin 4) ℚ) (skewSingle 0 1 + skewSingle 2 3)` is a nonzero local Lie
   derivation;
3. `LinearMap.id` is not a local Lie derivation on `so (Fin 4) ℚ`;
4. every local Lie derivation of `so (Fin 4) ℚ` is inner. -/
private theorem so_fin_four_rat_witness :
    let B₀ : so (Fin 4) ℚ := skewSingle 0 1 + skewSingle 2 3
    3 ≤ Fintype.card (Fin 4) ∧
      _root_.LieAlgebra.ad ℚ (so (Fin 4) ℚ) B₀ ≠ 0 ∧
      LieDerivation.IsLocalDerivation (_root_.LieAlgebra.ad ℚ (so (Fin 4) ℚ) B₀) ∧
      ¬ LieDerivation.IsLocalDerivation (LinearMap.id : so (Fin 4) ℚ →ₗ[ℚ] so (Fin 4) ℚ) ∧
      ∀ Δ : so (Fin 4) ℚ →ₗ[ℚ] so (Fin 4) ℚ,
        LieDerivation.IsLocalDerivation Δ →
          ∃ B : so (Fin 4) ℚ, _root_.LieAlgebra.ad ℚ (so (Fin 4) ℚ) B = Δ := by
  have hcard : 3 ≤ Fintype.card (Fin 4) := by decide
  refine ⟨hcard, ?_, ?_, ?_, fun Δ hΔ ↦ exists_ad_eq_of_isLocalDerivation hcard hΔ⟩
  · intro had
    have hval := congrArg (fun Y : so (Fin 4) ℚ ↦ Y.val 0 2)
      (LinearMap.congr_fun had (skewSingle 1 2))
    simp only [_root_.LieAlgebra.ad_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply] at hval
    rw [lie_skewSingle_apply_right _ (by decide) (by decide) (by decide)] at hval
    simp only [AddMemClass.coe_add, Matrix.add_apply, skewSingle_apply] at hval
    norm_num at hval
  · rw [← LieDerivation.coe_ad_apply_eq_ad_apply]
    exact LieDerivation.isLocalDerivation_toLinearMap _
  · intro hid
    obtain ⟨B, hB⟩ := exists_ad_eq_of_isLocalDerivation hcard hid
    have hloc : IsLocallyInner (LinearMap.id : so (Fin 4) ℚ →ₗ[ℚ] so (Fin 4) ℚ) :=
      hB ▸ isLocallyInner_ad B
    have hzero := hloc.apply_skewSingle_self (IsUnit.mk0 (2 : ℚ) two_ne_zero) (0 : Fin 4) 1
    simp only [LinearMap.id_apply, skewSingle_apply] at hzero
    norm_num at hzero

end SharpnessAndWitnesses

end PaperLib.LieAlgebra.Orthogonal
