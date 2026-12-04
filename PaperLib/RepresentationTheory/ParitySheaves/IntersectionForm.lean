module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber

import Mathlib.Algebra.Order.Field.Rat
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Minuscule Coweights, Idempotent Splitting Rank, and Local Intersection Pairings

This module develops three foundational components used in parity sheaf theory:

1. **Minuscule coweights (`IsMinusculeCoweight`) and dominant coweights (`DominantCoweight`)**:
   minimal elements of preordered weight/coweight sets, together with the dominance partial order
   on `DominantCoweight P b` for a `RootPairing P` with base `b` induced by `TauCeti.posRootCone`,
   and the standard proof that for a reduced integral root pairing `P : RootPairing ι ℤ M N`
   (`Finite ι`), any dominant coweight pairing at most `1` with every positive root is minuscule.
2. **Idempotent factorizations and rank conjugation**: canonical linear equivalence
   `idempotentFactorRangeEquiv` between `LinearMap.range p` and `LinearMap.range f` when
   `j ∘ p = f`, `p ∘ p = p`, and `ker j ≤ ker p`, implying `LinearMap.rank p = LinearMap.rank f`,
   plus rank invariance under domain and codomain linear equivalences
   (`rank_eq_of_linearEquiv_conj`).
3. **Algebraic local intersection pairings (`LocalIntersectionPairing`)**: graded linear-algebraic
   pairing data (`bmToLocalCoh`, `localToCohZ`, `cohCup`, `cohOne`, `cupWithCohZ`, `degreeMap`)
   together with the graded $H^*(Z)$-module cup-product compatibility axioms (`cupWithCohZ_one`,
   `cupWithCohZ_assoc`, `localToCohZ_cupWithCohZ`), the induced Borel–Moore pairing `bmPairing`,
   the local intersection form `intersectionForm` and its rank `intersectionFormRank`,
   nondegeneracy `IsNondegenerate`, idempotent rank splitting, and rank/nondegeneracy invariance
   under compatible degreewise linear equivalences (`IsCompatibleEquiv`, `comapEquiv`).

The `LocalIntersectionPairing` API operates purely at the graded linear-algebraic layer; geometric
sheaf/cohomology realization and the Decomposition Theorem itself lie outside this algebraic layer.
All definitions and theorems are proved `sorry`-free under standard Lean axioms.

All declarations live in `namespace PaperLib.RepresentationTheory.ParitySheaves`.

## Main definitions

- `ParitySheaves.IsMinusculeCoweight`, `ParitySheaves.DominantCoweight`,
  `ParitySheaves.idempotentFactorRangeEquiv`, `ParitySheaves.degreeCastLinearEquiv`,
  `ParitySheaves.LocalIntersectionPairing`,
  `ParitySheaves.LocalIntersectionPairing.localCupProduct`,
  `ParitySheaves.LocalIntersectionPairing.bmPairing`,
  `ParitySheaves.LocalIntersectionPairing.intersectionForm`,
  `ParitySheaves.LocalIntersectionPairing.intersectionFormRank`,
  `ParitySheaves.LocalIntersectionPairing.IsNondegenerate`,
  `ParitySheaves.LocalIntersectionPairing.IsCompatibleEquiv`,
  `ParitySheaves.LocalIntersectionPairing.comapEquiv`

## Main results

- `ParitySheaves.le_iff_eq_of_isMinusculeCoweight`,
  `ParitySheaves.iic_eq_singleton_of_isMinusculeCoweight`,
  `ParitySheaves.iio_eq_empty_of_isMinusculeCoweight`,
  `ParitySheaves.DominantCoweight.isMinusculeCoweight_of_root'_le_one`,
  `ParitySheaves.DominantCoweight.isMinusculeCoweight_zero`
- `ParitySheaves.rank_eq_of_idempotentFactorization`,
  `ParitySheaves.rank_eq_of_linearEquiv_conj`
- `ParitySheaves.LocalIntersectionPairing.rank_eq_intersectionFormRank_of_idempotentFactorization`,
  `ParitySheaves.LocalIntersectionPairing.IsCompatibleEquiv.intersectionFormRank_eq`,
  `ParitySheaves.LocalIntersectionPairing.IsCompatibleEquiv.isNondegenerate_iff`

## References

- D. Juteau, C. Mautner, G. Williamson, *Parity sheaves*, J. Amer. Math. Soc. 27 (2014),
  1169–1212, DOI: `10.1090/s0894-0347-2014-00804-3`.
- P. Fiebig, G. Williamson, *Parity sheaves, moment graphs and the $p$-smooth locus of Schubert
  varieties*, Ann. Inst. Fourier (Grenoble) 64 (2014), 489–536, DOI: `10.5802/aif.2856`.
- P. N. Achar, *Perverse Sheaves and Applications to Representation Theory*, Math. Surveys Monogr.
  258, Amer. Math. Soc., 2021, DOI: `10.1090/surv/258`.
- M. Kashiwara, P. Schapira, *Sheaves on Manifolds*, Grundlehren Math. Wiss. 292, Springer, 1990,
  DOI: `10.1007/978-3-662-02661-8`.
-/

public section

namespace PaperLib.RepresentationTheory.ParitySheaves

section MinusculeCoweights

variable {Weight : Type*}

/-- An element `μ` of a type equipped with `≤` is a minuscule coweight if `∀ ν, ν ≤ μ → ν = μ`. -/
@[expose] def IsMinusculeCoweight [LE Weight] (μ : Weight) : Prop :=
  ∀ ν : Weight, ν ≤ μ → ν = μ

/-- Unfolding characterization of `IsMinusculeCoweight μ` as `∀ ν, ν ≤ μ → ν = μ`. -/
theorem isMinusculeCoweight_iff [LE Weight] (μ : Weight) :
    IsMinusculeCoweight μ ↔ ∀ ν : Weight, ν ≤ μ → ν = μ := Iff.rfl

/-- For a minuscule coweight `μ` in a preorder, `ν ≤ μ ↔ ν = μ`. -/
theorem le_iff_eq_of_isMinusculeCoweight [Preorder Weight] {μ : Weight}
    (hmin : IsMinusculeCoweight μ) (ν : Weight) : ν ≤ μ ↔ ν = μ :=
  ⟨hmin ν, fun h ↦ h ▸ le_rfl⟩

/-- For a minuscule coweight `μ` in a preorder, the principal lower set `Set.Iic μ` is `{μ}`. -/
lemma iic_eq_singleton_of_isMinusculeCoweight [Preorder Weight] {μ : Weight}
    (hmin : IsMinusculeCoweight μ) : Set.Iic μ = {μ} := by
  ext ν; simp [le_iff_eq_of_isMinusculeCoweight hmin]

/-- For a minuscule coweight `μ` in a preorder, the strict lower set `Set.Iio μ` is empty. -/
lemma iio_eq_empty_of_isMinusculeCoweight [Preorder Weight] {μ : Weight}
    (hmin : IsMinusculeCoweight μ) : Set.Iio μ = ∅ := by
  ext ν
  simp only [Set.mem_Iio, lt_iff_le_not_ge, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hle hnotge ↦ hnotge (hmin ν hle ▸ le_rfl)

end MinusculeCoweights

/-- Dominant coweights of a `RootPairing P` relative to a base `b`, lying in
`P.flip.dominantChamber b.flip`. -/
@[ext]
structure DominantCoweight {ι R M N : Type*} [CommRing R] [Preorder R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) where
  /-- Underlying coweight vector in `N`. -/
  val : N
  /-- Membership in the dominant Weyl chamber of `P.flip` with respect to `b.flip`. -/
  mem_dominantChamber : val ∈ P.flip.dominantChamber b.flip

namespace DominantCoweight

section Basic

variable {ι R M N : Type*} [CommRing R] [Preorder R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} {b : P.Base}

/-- The zero dominant coweight `0`. -/
instance instZero : Zero (DominantCoweight P b) where
  zero :=
    { val := 0
      mem_dominantChamber := by
        rw [RootPairing.mem_dominantChamber]
        intro i _
        simp }

/-- The underlying vector of `0 : DominantCoweight P b` is `0`. -/
@[simp, grind =]
lemma val_zero : (0 : DominantCoweight P b).val = 0 := rfl

/-- Characterization of `P.flip.dominantChamber b.flip` in terms of `P.root' i` for `i ∈ b.support`.
-/
lemma mem_dominantChamber_iff (P : RootPairing ι R M N) (b : P.Base) (μ : N) :
    μ ∈ P.flip.dominantChamber b.flip ↔ ∀ i ∈ b.support, 0 ≤ P.root' i μ := by
  rw [RootPairing.mem_dominantChamber, b.flip_support]
  rfl

/-- Any dominant coweight `μ : DominantCoweight P b` pairs nonnegatively with all simple roots
`i ∈ b.support`. -/
lemma root'_nonneg (μ : DominantCoweight P b) {i : ι} (hi : i ∈ b.support) :
    0 ≤ P.root' i μ.val :=
  (mem_dominantChamber_iff P b μ.val).mp μ.mem_dominantChamber i hi

/-- The coroot dominance partial order on `DominantCoweight P b`: `ν ≤ μ` iff `μ.val - ν.val`
lies in `TauCeti.posRootCone P.flip b.flip`. -/
instance instPartialOrder [CharZero R] : PartialOrder (DominantCoweight P b) where
  le ν μ := μ.val - ν.val ∈ TauCeti.posRootCone P.flip b.flip
  le_refl μ := by
    rw [sub_self]
    exact zero_mem _
  le_trans ν μ ρ hνμ hμρ := by
    have hsum : (ρ.val - μ.val) + (μ.val - ν.val) = ρ.val - ν.val :=
      sub_add_sub_cancel ρ.val μ.val ν.val
    rw [← hsum]
    exact add_mem hμρ hνμ
  le_antisymm ν μ hνμ hμν := by
    have hadd : (μ.val - ν.val) + (ν.val - μ.val) = 0 := by abel
    have hz := TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P.flip b.flip hνμ hμν hadd
    exact DominantCoweight.ext (sub_eq_zero.mp hz).symm

/-- Characterization of the dominance order on `DominantCoweight P b`. -/
lemma le_iff [CharZero R] {ν μ : DominantCoweight P b} :
    ν ≤ μ ↔ μ.val - ν.val ∈ TauCeti.posRootCone P.flip b.flip := by
  change (μ.val - ν.val ∈ TauCeti.posRootCone P.flip b.flip) ↔ _
  rfl

end Basic

section MinusculeCriteria

private lemma isPos_or_isPos_neg {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (b : P.Base) (i : ι) :
    let _ := P.indexNeg
    b.IsPos i ∨ b.IsPos (-i) := by
  let _ := P.indexNeg
  by_cases hi : b.IsPos i
  · exact Or.inl hi
  · right
    rw [RootPairing.Base.isPos_iff] at hi ⊢
    have hne := b.height_ne_zero i
    obtain ⟨f, _, _, hsum⟩ := b.exists_root_eq_sum_int i
    have hneg : P.root (-i) = ∑ j ∈ b.support, (-f j) • P.root j := by
      rw [P.root_neg_index, hsum]
      simp_rw [← Finset.sum_neg_distrib, neg_smul]
    rw [b.height_eq_sum hneg, Finset.sum_neg_distrib, ← b.height_eq_sum hsum]
    omega

private lemma root'_nonneg_of_isPos {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (b : P.Base) {μ : N}
    (hdom : ∀ j ∈ b.support, 0 ≤ P.root' j μ) {i : ι} (hi : b.IsPos i) :
    0 ≤ P.root' i μ := by
  obtain ⟨f, _, hpos | hneg, hsum⟩ := b.exists_root_eq_sum_int i
  · have hsum_root' : P.root' i μ = ∑ j ∈ b.support, f j * P.root' j μ := by
      change P.toLinearMap (P.root i) μ = _
      rw [hsum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change P.toLinearMap (f j • P.root j) μ = f j * P.toLinearMap (P.root j) μ
      simp [map_smul]
    rw [hsum_root']
    exact Finset.sum_nonneg fun j hj ↦ mul_nonneg ((Pi.lt_def.mp hpos).left j) (hdom j hj)
  · exfalso
    rw [RootPairing.Base.isPos_iff, b.height_eq_sum hsum] at hi
    have hle : ∑ j ∈ b.support, f j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ (Pi.lt_def.mp hneg).left j
    omega

private lemma root'_neg_index {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (i : ι) (x : N) :
    let _ := P.indexNeg
    P.root' (-i) x = -P.root' i x := by
  let _ := P.indexNeg
  change P.toLinearMap (P.root (-i)) x = -P.toLinearMap (P.root i) x
  rw [P.root_neg_index, map_neg, LinearMap.neg_apply]

private lemma root'_le_one_of_isPos_le_one {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (b : P.Base) {μ : N}
    (hdom : ∀ j ∈ b.support, 0 ≤ P.root' j μ)
    (hle : ∀ i : ι, b.IsPos i → P.root' i μ ≤ 1) (i : ι) :
    P.root' i μ ≤ 1 := by
  let _ := P.indexNeg
  rcases isPos_or_isPos_neg P b i with hi | hneg
  · exact hle i hi
  · have hnonneg := root'_nonneg_of_isPos P b hdom hneg
    rw [root'_neg_index] at hnonneg
    omega

private lemma root'_weylGroup_smul {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (w : P.flip.weylGroup) (k : ι) (x : N) :
    P.root' k (w • x) = P.root' (P.flip.weylGroupToPerm w⁻¹ k) x := by
  change P.flip.coroot' k ((w : P.flip.Aut) • x) =
    P.flip.coroot' (P.flip.weylGroupToPerm w⁻¹ k) x
  convert P.flip.coroot'_smul (w : P.flip.Aut) k x using 2
  rw [map_inv, Equiv.Perm.coe_inv]
  congr 1

private lemma weylGroup_ofIdx_flip_smul {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (j : ι) (x : N) :
    RootPairing.weylGroup.ofIdx P.flip j • x = x - P.root' j x • P.coroot j := by
  rw [RootPairing.weylGroup.ofIdx_smul]
  simp [RootPairing.reflection_apply]

private lemma eq_of_weylGroup_smul_eq {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) [Finite ι] [P.IsReduced] [P.flip.IsReduced] (b : P.Base)
    {μ ν : DominantCoweight P b} :
    ∀ (n : ℕ) (w : P.flip.weylGroup),
      (TauCeti.weylCoxeterSystem P.flip b.flip).length w = n →
      w • μ.val = ν.val → ν.val = μ.val := by
  let cs := TauCeti.weylCoxeterSystem P.flip b.flip
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hw
    by_cases hw1 : w = 1
    · subst hw1; rw [one_smul] at hw; exact hw.symm
    · obtain ⟨k, hk⟩ := cs.exists_leftDescent_of_ne_one hw1
      have hk_right : cs.IsRightDescent w⁻¹ k := by
        rw [← inv_inv w, cs.isLeftDescent_inv_iff] at hk
        exact hk
      have hlen_inv : cs.length (w⁻¹ * cs.simple k) < cs.length w⁻¹ := by
        rw [← cs.isRightDescent_iff.mp hk_right]; omega
      rw [TauCeti.weylCoxeterSystem_simple, TauCeti.length_weylCoxeterSystem_eq,
        TauCeti.length_weylCoxeterSystem_eq] at hlen_inv
      have hk_pos_flip : b.flip.IsPos k.val :=
        RootPairing.Base.isPos_of_mem_support k.property
      have hk_inv : k.val ∈ TauCeti.inversions P.flip b.flip w⁻¹ :=
        (TauCeti.ncard_inversions_mul_ofIdx_lt_iff P.flip b.flip w⁻¹ hk_pos_flip).mp hlen_inv
      have hnot_pos_flip : ¬ b.flip.IsPos (P.flip.weylGroupToPerm w⁻¹ k.val) :=
        ((TauCeti.mem_inversions P.flip b.flip w⁻¹ k.val).mp hk_inv).right
      have hnot_pos : ¬ b.IsPos (P.flip.weylGroupToPerm w⁻¹ k.val) := by
        rwa [← RootPairing.Base.isPos_flip_iff P b]
      let _ := P.indexNeg
      have hneg_pos : b.IsPos (-(P.flip.weylGroupToPerm w⁻¹ k.val)) := by
        rcases isPos_or_isPos_neg P b (P.flip.weylGroupToPerm w⁻¹ k.val) with h | h
        · exact absurd h hnot_pos
        · exact h
      have hnonneg_neg :=
        root'_nonneg_of_isPos P b (fun j hj ↦ μ.root'_nonneg hj) hneg_pos
      rw [root'_neg_index] at hnonneg_neg
      have hle_zero : P.root' k.val ν.val ≤ 0 := by
        rw [← hw, root'_weylGroup_smul]
        omega
      have hk_supp : k.val ∈ b.support := by
        let ki : ι := k.val
        have hk_mem : ki ∈ b.flip.support := k.property
        rwa [b.flip_support] at hk_mem
      have hge_zero : 0 ≤ P.root' k.val ν.val := ν.root'_nonneg hk_supp
      have hzero : P.root' k.val ν.val = 0 := le_antisymm hle_zero hge_zero
      have hfix : cs.simple k • ν.val = ν.val := by
        change (TauCeti.weylCoxeterSystem P.flip b.flip).simple k • ν.val = ν.val
        rw [TauCeti.weylCoxeterSystem_simple, weylGroup_ofIdx_flip_smul, hzero, zero_smul,
          sub_zero]
      have hmul_eq : (cs.simple k * w) • μ.val = ν.val := by
        rw [mul_smul, hw, hfix]
      have hlen_lt : cs.length (cs.simple k * w) < n := by
        have hdec := cs.isLeftDescent_iff.mp hk
        change cs.length (cs.simple k * w) + 1 = cs.length w at hdec
        change cs.length w = n at hn
        omega
      exact ih (cs.length (cs.simple k * w)) hlen_lt (cs.simple k * w) rfl hmul_eq

private lemma coeffs_zero_of_forall_root'_eq_zero {ι M N : Type*}
    [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι] [P.IsReduced]
    (b : P.Base) (c : ι → ℕ)
    (hx : ∀ i : ι, P.root' i (∑ j ∈ b.support, (c j : ℕ) • P.coroot j) = 0) :
    ∀ j ∈ b.support, c j = 0 := by
  let x := ∑ j ∈ b.support, (c j : ℕ) • P.coroot j
  let rho2 := TauCeti.twoWeylVector P b
  have hzero : P.toLinearMap rho2 x = 0 := by
    have htwo : P.toLinearMap rho2 x =
        (P.toLinearMap.flip x) (∑ i ∈ TauCeti.posRootsFinset P b, P.root i) := by
      change P.toLinearMap (TauCeti.twoWeylVector P b) x = _
      rw [TauCeti.twoWeylVector_def]; rfl
    rw [htwo, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hx i
  have hsum : P.toLinearMap rho2 x = 2 * ∑ j ∈ b.support, (c j : ℤ) := by
    change P.toLinearMap rho2 (∑ j ∈ b.support, (c j : ℕ) • P.coroot j) = _
    rw [map_sum]
    have hterm : ∀ j ∈ b.support,
        P.toLinearMap rho2 ((c j : ℕ) • P.coroot j) = 2 * (c j : ℤ) := fun j hj ↦ by
      rw [map_nsmul, nsmul_eq_mul]
      have h2 : P.toLinearMap rho2 (P.coroot j) = 2 :=
        TauCeti.coroot'_twoWeylVector P b hj
      rw [h2]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_zero : ∑ j ∈ b.support, (c j : ℤ) = 0 := by linarith
  have hnonneg : ∀ j ∈ b.support, (0 : ℤ) ≤ (c j : ℤ) := fun j _ ↦ Int.natCast_nonneg (c j)
  have hcz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
  intro j hj
  exact Int.ofNat.inj (hcz j hj)

private lemma two_mul_rootForm_coroot {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) [Fintype ι] (j : ι) (x : N) :
    2 * P.flip.RootForm (P.coroot j) x =
      P.flip.RootForm (P.coroot j) (P.coroot j) * P.root' j x := by
  have h1 : P.flip.RootForm (P.coroot j) x =
      ∑ i : ι, P.root' i (P.coroot j) * P.root' i x := by
    rw [P.flip.rootForm_apply_apply]; rfl
  have h2 : P.flip.RootForm (P.coroot j) x =
      ∑ i : ι, P.root' (P.flip.reflectionPerm j i) (P.coroot j) *
        P.root' (P.flip.reflectionPerm j i) x := by
    rw [h1]
    exact (Equiv.sum_comp (P.flip.reflectionPerm j)
      (fun i ↦ P.root' i (P.coroot j) * P.root' i x)).symm
  have hterm : ∀ i : ι,
      P.root' (P.flip.reflectionPerm j i) (P.coroot j) *
        P.root' (P.flip.reflectionPerm j i) x =
      -(P.root' i (P.coroot j) * P.root' i x) +
        P.root' j x * (P.root' i (P.coroot j) * P.root' i (P.coroot j)) := fun i ↦ by
    have ha : P.root' (P.flip.reflectionPerm j i) (P.coroot j) = -P.root' i (P.coroot j) := by
      change P.flip.coroot' (P.flip.reflectionPerm j i) (P.flip.root j) = _
      rw [← P.flip.coroot'_reflection, P.flip.reflection_apply_self, map_neg]; rfl
    have hb : P.root' (P.flip.reflectionPerm j i) x =
        P.root' i x - P.root' j x * P.root' i (P.coroot j) := by
      change P.flip.coroot' (P.flip.reflectionPerm j i) x = _
      rw [← P.flip.coroot'_reflection, P.flip.reflection_apply, map_sub, map_smul, smul_eq_mul]
      rfl
    rw [ha, hb]; ring
  have hself : P.flip.RootForm (P.coroot j) (P.coroot j) =
      ∑ i : ι, P.root' i (P.coroot j) * P.root' i (P.coroot j) := by
    rw [P.flip.rootForm_apply_apply]; rfl
  have hsum : P.flip.RootForm (P.coroot j) x =
      -P.flip.RootForm (P.coroot j) x +
        P.root' j x * P.flip.RootForm (P.coroot j) (P.coroot j) := by
    nth_rw 1 [h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [← h1, ← hself]
  linarith

private lemma eq_of_weylGroup_smul_sub_eq_sum {ι M N : Type*}
    [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι] [P.IsReduced]
    (b : P.Base) {μ ν : DominantCoweight P b}
    (hle : ∀ i : ι, b.IsPos i → P.root' i μ.val ≤ 1) :
    ∀ (n : ℕ) (w : P.flip.weylGroup) (c : ι → ℕ),
      (∑ j ∈ b.support, c j) = n →
      w • μ.val - ν.val = ∑ j ∈ b.support, (c j : ℕ) • P.coroot j → ν = μ := by
  classical
  cases nonempty_fintype ι
  let _ : P.flip.IsReduced := P.flip_isReduced
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w c hsum_c hdiff
    by_cases hn0 : n = 0
    · subst hn0
      have hc0 : ∀ j ∈ b.support, c j = 0 :=
        Finset.sum_eq_zero_iff.mp hsum_c
      have hw0 : w • μ.val - ν.val = 0 := by
        rw [hdiff]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [hc0 j hj]
      have hweq : w • μ.val = ν.val := sub_eq_zero.mp hw0
      exact DominantCoweight.ext (eq_of_weylGroup_smul_eq P b _ w rfl hweq)
    · let x := w • μ.val - ν.val
      by_cases hroot0 : ∀ i : ι, P.root' i x = 0
      · have hc0 := coeffs_zero_of_forall_root'_eq_zero P b c fun i ↦ by
          rw [← hdiff]; exact hroot0 i
        have hx0 : x = 0 := by
          change w • μ.val - ν.val = 0
          rw [hdiff]
          exact Finset.sum_eq_zero fun j hj ↦ by simp [hc0 j hj]
        exact DominantCoweight.ext
          (eq_of_weylGroup_smul_eq P b _ w rfl (sub_eq_zero.mp hx0))
      · push Not at hroot0
        obtain ⟨i₀, hi₀⟩ := hroot0
        have hform_pos : 0 < P.flip.RootForm x x := by
          rw [P.flip.rootForm_apply_apply]
          refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
        have htwo_pos :
            0 < ∑ j ∈ b.support, (c j : ℤ) *
              (P.flip.RootForm (P.coroot j) (P.coroot j) * P.root' j x) := by
          have hexpand : 2 * P.flip.RootForm x x =
              ∑ j ∈ b.support, (c j : ℤ) *
                (P.flip.RootForm (P.coroot j) (P.coroot j) * P.root' j x) := by
            calc 2 * P.flip.RootForm x x
                = 2 * P.flip.RootForm (∑ j ∈ b.support, (c j : ℕ) • P.coroot j) x := by
                    rw [show x = ∑ j ∈ b.support, (c j : ℕ) • P.coroot j from hdiff]
              _ = ∑ j ∈ b.support, (c j : ℤ) * (2 * P.flip.RootForm (P.coroot j) x) := by
                    rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]; ring
              _ = ∑ j ∈ b.support, (c j : ℤ) *
                    (P.flip.RootForm (P.coroot j) (P.coroot j) * P.root' j x) := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [two_mul_rootForm_coroot]
          linarith
        have hex_j : ∃ j ∈ b.support,
            0 < (c j : ℤ) * (P.flip.RootForm (P.coroot j) (P.coroot j) * P.root' j x) := by
          by_contra! hle0
          have hsum_le : ∑ j ∈ b.support,
              (c j : ℤ) * (P.flip.RootForm (P.coroot j) (P.coroot j) * P.root' j x) ≤ 0 :=
            Finset.sum_nonpos hle0
          linarith
        obtain ⟨j, hj, hj_pos⟩ := hex_j
        have hform_j : 0 ≤ P.flip.RootForm (P.coroot j) (P.coroot j) := by
          rw [P.flip.rootForm_apply_apply]
          exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        have hcj_pos : 0 < c j := by
          by_contra hc0
          have hcz : (c j : ℤ) = 0 := by omega
          rw [hcz, zero_mul] at hj_pos
          exact lt_irrefl 0 hj_pos
        have hroot_j_pos : 0 < P.root' j x := by
          have hcz_pos : (0 : ℤ) ≤ c j := Int.natCast_nonneg _
          by_contra hle0
          have hprod_le :
              (c j : ℤ) * (P.flip.RootForm (P.coroot j) (P.coroot j) * P.root' j x) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hcz_pos
              (mul_nonpos_of_nonneg_of_nonpos hform_j (not_lt.mp hle0))
          exact absurd hj_pos (not_lt.mpr hprod_le)
        have hdiff_eval : P.root' j x = P.root' j (w • μ.val) - P.root' j ν.val := by
          change P.root' j (w • μ.val - ν.val) = _
          rw [map_sub]
        have hw_le : P.root' j (w • μ.val) ≤ 1 := by
          rw [root'_weylGroup_smul]
          exact root'_le_one_of_isPos_le_one P b (fun k hk ↦ μ.root'_nonneg hk) hle _
        have hν_nonneg : 0 ≤ P.root' j ν.val := ν.root'_nonneg hj
        have hw_eq_one : P.root' j (w • μ.val) = 1 := by omega
        let w' : P.flip.weylGroup := RootPairing.weylGroup.ofIdx P.flip j * w
        let c' : ι → ℕ := Function.update c j (c j - 1)
        have hw'_smul : w' • μ.val = w • μ.val - P.coroot j := by
          change (RootPairing.weylGroup.ofIdx P.flip j * w) • μ.val = _
          rw [mul_smul, weylGroup_ofIdx_flip_smul, hw_eq_one, one_smul]
        have hdiff' : w' • μ.val - ν.val = ∑ k ∈ b.support, (c' k : ℕ) • P.coroot k := by
          have hsum_split :
              (∑ k ∈ b.support, (c k : ℕ) • P.coroot k) =
                (c j : ℕ) • P.coroot j + ∑ k ∈ b.support.erase j, (c k : ℕ) • P.coroot k :=
            (Finset.add_sum_erase b.support (fun k ↦ (c k : ℕ) • P.coroot k) hj).symm
          have hsum_split' :
              (∑ k ∈ b.support, (c' k : ℕ) • P.coroot k) =
                (c' j : ℕ) • P.coroot j + ∑ k ∈ b.support.erase j, (c' k : ℕ) • P.coroot k :=
            (Finset.add_sum_erase b.support (fun k ↦ (c' k : ℕ) • P.coroot k) hj).symm
          have hrest :
              ∑ k ∈ b.support.erase j, (c' k : ℕ) • P.coroot k =
                ∑ k ∈ b.support.erase j, (c k : ℕ) • P.coroot k :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          have hc'_j : c' j = c j - 1 := Function.update_self j _ c
          have hstep :
              (c j : ℕ) • P.coroot j - P.coroot j = (c j - 1 : ℕ) • P.coroot j := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcj_pos.ne'
            rw [hm, succ_nsmul, add_sub_cancel_right, Nat.succ_sub_one]
          rw [hw'_smul, sub_right_comm, hdiff, hsum_split, hsum_split', hrest, hc'_j,
            add_sub_right_comm, hstep]
        have hsum_c' : ∑ k ∈ b.support, c' k = n - 1 := by
          have h1 := (Finset.add_sum_erase b.support c hj).symm
          have h2 := (Finset.add_sum_erase b.support c' hj).symm
          have hrest : ∑ k ∈ b.support.erase j, c' k = ∑ k ∈ b.support.erase j, c k :=
            Finset.sum_congr rfl fun k hk ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hk) _ c
          have hcj' : c' j = c j - 1 := Function.update_self j _ c
          omega
        exact ih (n - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos) w' c' hsum_c' hdiff'

/-- For a reduced integral root pairing `P : RootPairing ι ℤ M N` with `[Finite ι]`, any dominant
coweight `μ : DominantCoweight P b` pairing at most `1` with all positive roots is minuscule. -/
theorem isMinusculeCoweight_of_root'_le_one {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Finite ι] [P.IsReduced] {b : P.Base} {μ : DominantCoweight P b}
    (hle : ∀ i : ι, b.IsPos i → P.root' i μ.val ≤ 1) : IsMinusculeCoweight μ := by
  intro ν hν
  rw [DominantCoweight.le_iff, TauCeti.mem_posRootCone] at hν
  obtain ⟨c, hc⟩ := hν
  have hc' : (1 : P.flip.weylGroup) • μ.val - ν.val =
      ∑ j ∈ b.support, (c j : ℕ) • P.coroot j := by
    rw [one_smul, hc, b.flip_support]
    rfl
  exact eq_of_weylGroup_smul_sub_eq_sum P b hle _ 1 c rfl hc'

/-- The zero coweight `0 : DominantCoweight P b` of a reduced integral root pairing with
`[Finite ι]` is minuscule. -/
theorem isMinusculeCoweight_zero {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) [Finite ι] [P.IsReduced] (b : P.Base) :
    IsMinusculeCoweight (0 : DominantCoweight P b) :=
  isMinusculeCoweight_of_root'_le_one fun _ _ ↦ by simp

end MinusculeCriteria

end DominantCoweight

universe u v w

section IdempotentRank

/-- Canonical `k`-linear equivalence between `LinearMap.range p` and `LinearMap.range f`
induced by an idempotent factorization `j ∘ p = f`, `p ∘ p = p`, and `ker j ≤ ker p`. -/
@[expose] noncomputable def idempotentFactorRangeEquiv {k V W : Type u} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {f : V →ₗ[k] W} {p : V →ₗ[k] V} {j : V →ₗ[k] W}
    (hj : j.comp p = f) (hp : p.comp p = p) (hker : LinearMap.ker j ≤ LinearMap.ker p) :
    LinearMap.range p ≃ₗ[k] LinearMap.range f :=
  LinearEquiv.ofBijective
    { toFun := fun y ↦ ⟨j y.val, by
        rcases y.property with ⟨x, hx⟩
        exact ⟨x, by rw [← hx, ← LinearMap.comp_apply, hj]⟩⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add j y₁.val y₂.val)
      map_smul' := fun c y ↦ Subtype.ext (map_smul j c y.val) }
    ⟨by
      rintro ⟨y₁, x₁, rfl⟩ ⟨y₂, x₂, rfl⟩ hEq
      apply Subtype.ext
      have hsub : p x₁ - p x₂ ∈ LinearMap.ker j := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact Subtype.ext_iff.mp hEq
      have hkp : p (p x₁ - p x₂) = 0 := hker hsub
      have hidem₁ : p (p x₁) = p x₁ := LinearMap.congr_fun hp x₁
      have hidem₂ : p (p x₂) = p x₂ := LinearMap.congr_fun hp x₂
      rw [map_sub, hidem₁, hidem₂, sub_eq_zero] at hkp
      exact hkp,
     by
      rintro ⟨_, x, rfl⟩
      exact ⟨⟨p x, x, rfl⟩, Subtype.ext (LinearMap.congr_fun hj x)⟩⟩

/-- Forward evaluation of `idempotentFactorRangeEquiv` via `j`. -/
@[simp, grind =] lemma idempotentFactorRangeEquiv_apply {k V W : Type u} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {f : V →ₗ[k] W} {p : V →ₗ[k] V} {j : V →ₗ[k] W}
    (hj : j.comp p = f) (hp : p.comp p = p) (hker : LinearMap.ker j ≤ LinearMap.ker p)
    (y : LinearMap.range p) :
    (idempotentFactorRangeEquiv hj hp hker y : W) = j y.val := rfl

/-- Inverse of `idempotentFactorRangeEquiv` sends `f x` to `p x`. -/
@[simp, grind =] lemma idempotentFactorRangeEquiv_symm_apply {k V W : Type u} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {f : V →ₗ[k] W} {p : V →ₗ[k] V} {j : V →ₗ[k] W}
    (hj : j.comp p = f) (hp : p.comp p = p) (hker : LinearMap.ker j ≤ LinearMap.ker p)
    (x : V) :
    ((idempotentFactorRangeEquiv hj hp hker).symm ⟨f x, x, rfl⟩ : V) = p x := by
  have h : idempotentFactorRangeEquiv hj hp hker ⟨p x, x, rfl⟩ = ⟨f x, x, rfl⟩ :=
    Subtype.ext (LinearMap.congr_fun hj x)
  exact congrArg Subtype.val ((idempotentFactorRangeEquiv hj hp hker).symm_apply_eq.mpr h.symm)

/-- Idempotent factorization rank theorem: if `j ∘ p = f`, `p ∘ p = p`, and `ker j ≤ ker p`, then
`LinearMap.rank p = LinearMap.rank f`. -/
theorem rank_eq_of_idempotentFactorization {k V W : Type u} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {f : V →ₗ[k] W} {p : V →ₗ[k] V} {j : V →ₗ[k] W}
    (hj : j.comp p = f) (hp : p.comp p = p) (hker : LinearMap.ker j ≤ LinearMap.ker p) :
    LinearMap.rank p = LinearMap.rank f :=
  (idempotentFactorRangeEquiv hj hp hker).rank_eq

/-- Rank invariance `rank(f) = rank(f')` under domain and codomain linear equivalences. -/
theorem rank_eq_of_linearEquiv_conj {k V₁ W₁ V₂ W₂ : Type u} [CommRing k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup W₂] [Module k W₂]
    (f : V₁ →ₗ[k] W₁) (f' : V₂ →ₗ[k] W₂) (eV : V₁ ≃ₗ[k] V₂) (eW : W₁ ≃ₗ[k] W₂)
    (hcomm : f'.comp eV.toLinearMap = eW.toLinearMap.comp f) :
    LinearMap.rank f = LinearMap.rank f' := by
  have hf' : f' = (eW.toLinearMap.comp f).comp eV.symm.toLinearMap := by
    ext x; simpa using LinearMap.congr_fun hcomm (eV.symm x)
  have hf : f = (eW.symm.toLinearMap.comp f').comp eV.toLinearMap := by
    ext x; simpa using congrArg eW.symm (LinearMap.congr_fun hcomm x).symm
  refine le_antisymm ?_ ?_
  · rw [hf]; exact le_trans (LinearMap.rank_comp_le_left _ _) (LinearMap.rank_comp_le_right _ _)
  · rw [hf']; exact le_trans (LinearMap.rank_comp_le_left _ _) (LinearMap.rank_comp_le_right _ _)

end IdempotentRank

section DegreeCast

/-- Cast linear equivalence along an integer degree equality `a = b`. -/
@[expose] def degreeCastLinearEquiv (k : Type u) [Semiring k] (M : ℤ → Type v)
    [∀ n, AddCommMonoid (M n)] [∀ n, Module k (M n)] {a b : ℤ} (h : a = b) :
    M a ≃ₗ[k] M b :=
  h ▸ LinearEquiv.refl k (M a)

/-- Definitional expansion of `degreeCastLinearEquiv` along `h : a = b`. -/
lemma degreeCastLinearEquiv_def {k : Type u} [Semiring k] (M : ℤ → Type v)
    [∀ n, AddCommMonoid (M n)] [∀ n, Module k (M n)] {a b : ℤ} (h : a = b) :
    degreeCastLinearEquiv k M h = (h ▸ LinearEquiv.refl k (M a)) := rfl

/-- Along `rfl : a = a`, `degreeCastLinearEquiv` reduces to `LinearEquiv.refl`. -/
@[simp, grind =] lemma degreeCastLinearEquiv_refl {k : Type u} [Semiring k] (M : ℤ → Type v)
    [∀ n, AddCommMonoid (M n)] [∀ n, Module k (M n)] (a : ℤ) :
    degreeCastLinearEquiv k M (rfl : a = a) = LinearEquiv.refl k (M a) := rfl

/-- Any family of degreewise linear equivalences commutes with `degreeCastLinearEquiv`. -/
lemma degreeCastLinearEquiv_apply_linearEquiv {k : Type u} [Semiring k]
    {M₁ : ℤ → Type v} {M₂ : ℤ → Type w}
    [∀ n, AddCommMonoid (M₁ n)] [∀ n, Module k (M₁ n)]
    [∀ n, AddCommMonoid (M₂ n)] [∀ n, Module k (M₂ n)]
    (e : ∀ n : ℤ, M₁ n ≃ₗ[k] M₂ n) {a b : ℤ} (h : a = b) (u : M₁ a) :
    degreeCastLinearEquiv k M₂ h (e a u) = e b (degreeCastLinearEquiv k M₁ h u) := by
  subst h; rfl

end DegreeCast

/-- Graded algebraic local intersection pairing of dimension `d` over `k` on graded `k`-modules
`BM`, `LocalCoh`, and `CohZ` modeling Borel–Moore homology `BM_m(Z; k)`, local cohomology
`H^a_Z(X̃; k)`, and cohomology `H^a(Z; k)` together with the graded `CohZ`-module cup-product
compatibility axioms. -/
@[ext]
structure LocalIntersectionPairing (k : Type u) [CommRing k] (d : ℤ)
    (BM LocalCoh CohZ : ℤ → Type u)
    [∀ m, AddCommGroup (BM m)] [∀ m, Module k (BM m)]
    [∀ a, AddCommGroup (LocalCoh a)] [∀ a, Module k (LocalCoh a)]
    [∀ a, AddCommGroup (CohZ a)] [∀ a, Module k (CohZ a)] where
  /-- Poincaré/Verdier duality `BM_m(Z; k) ≃ₗ[k] H^{2d - m}_Z(X̃; k)`. -/
  bmToLocalCoh : ∀ m : ℤ, BM m ≃ₗ[k] LocalCoh (2 * d - m)
  /-- Support-forgetting linear map `H^a_Z(X̃; k) →ₗ[k] H^a(Z; k)`. -/
  localToCohZ : ∀ a : ℤ, LocalCoh a →ₗ[k] CohZ a
  /-- Graded cohomology cup product `H^a(Z; k) →ₗ[k] H^b(Z; k) →ₗ[k] H^{a + b}(Z; k)`. -/
  cohCup : ∀ a b : ℤ, CohZ a →ₗ[k] CohZ b →ₗ[k] CohZ (a + b)
  /-- Cohomology unit `1 ∈ H^0(Z; k)`. -/
  cohOne : CohZ 0
  /-- Cup-product pairing `H^a_Z(X̃; k) →ₗ[k] H^b(Z; k) →ₗ[k] H^{a + b}_Z(X̃; k)`. -/
  cupWithCohZ : ∀ a b : ℤ, LocalCoh a →ₗ[k] CohZ b →ₗ[k] LocalCoh (a + b)
  /-- Unitality of `cupWithCohZ` with respect to `cohOne`. -/
  cupWithCohZ_one : ∀ (a : ℤ) (u : LocalCoh a),
    degreeCastLinearEquiv k LocalCoh (add_zero a) (cupWithCohZ a 0 u cohOne) = u
  /-- Graded associativity of `cupWithCohZ` with `cohCup`. -/
  cupWithCohZ_assoc : ∀ (a b c : ℤ) (u : LocalCoh a) (y : CohZ b) (z : CohZ c),
    degreeCastLinearEquiv k LocalCoh (add_assoc a b c)
      (cupWithCohZ (a + b) c (cupWithCohZ a b u y) z) =
      cupWithCohZ a (b + c) u (cohCup b c y z)
  /-- Compatibility of `localToCohZ` with `cupWithCohZ` and `cohCup`. -/
  localToCohZ_cupWithCohZ : ∀ (a b : ℤ) (u : LocalCoh a) (y : CohZ b),
    localToCohZ (a + b) (cupWithCohZ a b u y) = cohCup a b (localToCohZ a u) y
  /-- The degree linear functional `deg : BM_0(Z; k) →ₗ[k] k`. -/
  degreeMap : BM 0 →ₗ[k] k

section PairingAPI

variable {k : Type u} [CommRing k] {d : ℤ} {BM LocalCoh CohZ : ℤ → Type u}
  [∀ m, AddCommGroup (BM m)] [∀ m, Module k (BM m)]
  [∀ a, AddCommGroup (LocalCoh a)] [∀ a, Module k (LocalCoh a)]
  [∀ a, AddCommGroup (CohZ a)] [∀ a, Module k (CohZ a)]

/-- Local cup product composing `cupWithCohZ` with the support-forgetting map `localToCohZ`. -/
@[expose] def LocalIntersectionPairing.localCupProduct
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (a b : ℤ) :
    LocalCoh a →ₗ[k] LocalCoh b →ₗ[k] LocalCoh (a + b) :=
  (P.cupWithCohZ a b).compl₂ (P.localToCohZ b)

/-- Definitional expansion of `LocalIntersectionPairing.localCupProduct`. -/
lemma LocalIntersectionPairing.localCupProduct_def
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (a b : ℤ) :
    P.localCupProduct a b = (P.cupWithCohZ a b).compl₂ (P.localToCohZ b) := rfl

/-- Evaluation of `P.localCupProduct a b u v` via `P.cupWithCohZ` and `P.localToCohZ`. -/
@[simp, grind =] lemma LocalIntersectionPairing.localCupProduct_apply
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (a b : ℤ)
    (u : LocalCoh a) (v : LocalCoh b) :
    P.localCupProduct a b u v = P.cupWithCohZ a b u (P.localToCohZ b v) := rfl

/-- The support-forgetting map `localToCohZ` intertwines `localCupProduct` with `cohCup`. -/
lemma LocalIntersectionPairing.localToCohZ_localCupProduct
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (a b : ℤ)
    (u : LocalCoh a) (v : LocalCoh b) :
    P.localToCohZ (a + b) (P.localCupProduct a b u v) =
      P.cohCup a b (P.localToCohZ a u) (P.localToCohZ b v) := by
  rw [LocalIntersectionPairing.localCupProduct_apply, P.localToCohZ_cupWithCohZ]

/-- Associativity of `localCupProduct` up to the degree cast `add_assoc a b c`. -/
lemma LocalIntersectionPairing.localCupProduct_assoc
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (a b c : ℤ)
    (u : LocalCoh a) (v : LocalCoh b) (w : LocalCoh c) :
    degreeCastLinearEquiv k LocalCoh (add_assoc a b c)
      (P.localCupProduct (a + b) c (P.localCupProduct a b u v) w) =
      P.localCupProduct a (b + c) u (P.localCupProduct b c v w) := by
  simp only [LocalIntersectionPairing.localCupProduct_apply]
  rw [P.cupWithCohZ_assoc, P.localToCohZ_cupWithCohZ]

/-- Borel–Moore intersection pairing induced by `localCupProduct` and `bmToLocalCoh`. -/
@[expose] def LocalIntersectionPairing.bmPairing
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (a b : ℤ) :
    BM (2 * d - a) →ₗ[k] BM (2 * d - b) →ₗ[k] BM (2 * d - (a + b)) :=
  let eA := (P.bmToLocalCoh (2 * d - a)).trans (degreeCastLinearEquiv k LocalCoh (by ring))
  let eB := (P.bmToLocalCoh (2 * d - b)).trans (degreeCastLinearEquiv k LocalCoh (by ring))
  let eOut :=
    (degreeCastLinearEquiv k LocalCoh (by ring)).trans (P.bmToLocalCoh (2 * d - (a + b))).symm
  (((P.localCupProduct a b).compr₂ eOut.toLinearMap).compl₂ eB.toLinearMap).comp eA.toLinearMap

/-- Definitional expansion of `LocalIntersectionPairing.bmPairing`. -/
lemma LocalIntersectionPairing.bmPairing_def
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (a b : ℤ) :
    P.bmPairing a b = ((((P.localCupProduct a b).compr₂
      ((degreeCastLinearEquiv k LocalCoh (by ring)).trans
        (P.bmToLocalCoh (2 * d - (a + b))).symm).toLinearMap).compl₂
      ((P.bmToLocalCoh (2 * d - b)).trans
        (degreeCastLinearEquiv k LocalCoh (by ring))).toLinearMap).comp
      ((P.bmToLocalCoh (2 * d - a)).trans
        (degreeCastLinearEquiv k LocalCoh (by ring))).toLinearMap) := rfl

/-- Local intersection form `B_Z^m : BM (d - m) →ₗ[k] BM (d + m) →ₗ[k] k`. -/
@[expose] def LocalIntersectionPairing.intersectionForm
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) :
    BM (d - m) →ₗ[k] BM (d + m) →ₗ[k] k :=
  let eLeft := (P.bmToLocalCoh (d - m)).trans (degreeCastLinearEquiv k LocalCoh (by ring))
  let eRight := (P.bmToLocalCoh (d + m)).trans (degreeCastLinearEquiv k LocalCoh (by ring))
  let eDeg : LocalCoh ((d + m) + (d - m)) ≃ₗ[k] BM 0 :=
    (degreeCastLinearEquiv k LocalCoh (by ring)).trans (P.bmToLocalCoh 0).symm
  (((P.localCupProduct (d + m) (d - m)).compr₂ (P.degreeMap.comp eDeg.toLinearMap)).compl₂
    eRight.toLinearMap).comp eLeft.toLinearMap

/-- Definitional expansion of `LocalIntersectionPairing.intersectionForm`. -/
lemma LocalIntersectionPairing.intersectionForm_def
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) :
    P.intersectionForm m = ((((P.localCupProduct (d + m) (d - m)).compr₂
      (P.degreeMap.comp (((degreeCastLinearEquiv k LocalCoh (by ring)).trans
        (P.bmToLocalCoh 0).symm).toLinearMap))).compl₂
      ((P.bmToLocalCoh (d + m)).trans
        (degreeCastLinearEquiv k LocalCoh (by ring))).toLinearMap).comp
      ((P.bmToLocalCoh (d - m)).trans
        (degreeCastLinearEquiv k LocalCoh (by ring))).toLinearMap) := rfl

/-- Explicit formula for `P.intersectionForm m x y` via `degreeMap` and `(P.bmToLocalCoh 0).symm`.
-/
theorem LocalIntersectionPairing.intersectionForm_eq_degreeMap_comp_cup
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) (x : BM (d - m)) (y : BM (d + m)) :
    P.intersectionForm m x y = P.degreeMap ((P.bmToLocalCoh 0).symm
      (degreeCastLinearEquiv k LocalCoh (by ring) (P.cupWithCohZ (d + m) (d - m)
        (degreeCastLinearEquiv k LocalCoh (by ring) (P.bmToLocalCoh (d - m) x))
        (P.localToCohZ (d - m)
          (degreeCastLinearEquiv k LocalCoh (by ring) (P.bmToLocalCoh (d + m) y)))))) := rfl

/-- Rank `rank_k(B_Z^m)` of the local intersection form in degree shift `m`. -/
@[expose] noncomputable def LocalIntersectionPairing.intersectionFormRank
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) : Cardinal :=
  LinearMap.rank (P.intersectionForm m)

/-- `P.intersectionFormRank m` equals `LinearMap.rank (P.intersectionForm m)`. -/
@[simp, grind =] lemma LocalIntersectionPairing.intersectionFormRank_eq_rank
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) :
    P.intersectionFormRank m = LinearMap.rank (P.intersectionForm m) := rfl

/-- Over `[Nontrivial k]`, `P.intersectionForm m = 0` implies `P.intersectionFormRank m = 0`. -/
theorem LocalIntersectionPairing.intersectionFormRank_eq_zero_of_eq_zero
    [Nontrivial k] (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ)
    (h0 : P.intersectionForm m = 0) : P.intersectionFormRank m = 0 := by
  rw [LocalIntersectionPairing.intersectionFormRank_eq_rank, h0, LinearMap.rank_zero]

/-- Nondegeneracy of `P` in degree shift `m`: `(∀ y, B_Z^m(x, y) = 0) → x = 0`. -/
@[expose] def LocalIntersectionPairing.IsNondegenerate
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) : Prop :=
  ∀ x : BM (d - m), (∀ y : BM (d + m), P.intersectionForm m x y = 0) → x = 0

/-- Unfolding characterization of `LocalIntersectionPairing.IsNondegenerate`. -/
lemma LocalIntersectionPairing.isNondegenerate_iff
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) :
    P.IsNondegenerate m ↔
      ∀ x : BM (d - m), (∀ y : BM (d + m), P.intersectionForm m x y = 0) → x = 0 := Iff.rfl

/-- `P.IsNondegenerate m` holds if and only if the curried `P.intersectionForm m` is injective. -/
lemma LocalIntersectionPairing.isNondegenerate_iff_injective
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) :
    P.IsNondegenerate m ↔ Function.Injective (P.intersectionForm m) := by
  rw [LocalIntersectionPairing.isNondegenerate_iff, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun h x hx ↦ h x fun y ↦ ?_, fun h x hx ↦ h x ?_⟩
  · rw [LinearMap.mem_ker] at hx; exact LinearMap.congr_fun hx y
  · rw [LinearMap.mem_ker]; ext y; exact hx y

/-- Under `IsNondegenerate`, `intersectionFormRank m` equals `Module.rank k (BM (d - m))`. -/
theorem LocalIntersectionPairing.intersectionFormRank_eq_rank_of_isNondegenerate
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ) (hNondeg : P.IsNondegenerate m) :
    P.intersectionFormRank m = Module.rank k (BM (d - m)) :=
  (LinearEquiv.ofInjective (P.intersectionForm m)
    ((P.isNondegenerate_iff_injective m).mp hNondeg)).symm.rank_eq

/-- Idempotent factorization rank theorem for `LocalIntersectionPairing`: if an idempotent `p`
and `j` satisfy `j ∘ p = P.intersectionForm m`, `p ∘ p = p`, and `ker j ≤ ker p`, then
`LinearMap.rank p = P.intersectionFormRank m`. -/
theorem LocalIntersectionPairing.rank_eq_intersectionFormRank_of_idempotentFactorization
    (P : LocalIntersectionPairing k d BM LocalCoh CohZ) (m : ℤ)
    (p : BM (d - m) →ₗ[k] BM (d - m)) (j : BM (d - m) →ₗ[k] (BM (d + m) →ₗ[k] k))
    (hj : j.comp p = P.intersectionForm m) (hp : p.comp p = p)
    (hker : LinearMap.ker j ≤ LinearMap.ker p) :
    LinearMap.rank p = P.intersectionFormRank m :=
  rank_eq_of_idempotentFactorization hj hp hker

end PairingAPI

section ComparisonInvariance

variable {k : Type u} [CommRing k] {d : ℤ}
  {BM₁ LocalCoh₁ CohZ₁ BM₂ LocalCoh₂ CohZ₂ : ℤ → Type u}
  [∀ m, AddCommGroup (BM₁ m)] [∀ m, Module k (BM₁ m)]
  [∀ a, AddCommGroup (LocalCoh₁ a)] [∀ a, Module k (LocalCoh₁ a)]
  [∀ a, AddCommGroup (CohZ₁ a)] [∀ a, Module k (CohZ₁ a)]
  [∀ m, AddCommGroup (BM₂ m)] [∀ m, Module k (BM₂ m)]
  [∀ a, AddCommGroup (LocalCoh₂ a)] [∀ a, Module k (LocalCoh₂ a)]
  [∀ a, AddCommGroup (CohZ₂ a)] [∀ a, Module k (CohZ₂ a)]

/-- Compatibility of degreewise `k`-linear equivalences `(bmEquiv, localCohEquiv, cohZEquiv)` with
pairings `P₁` and `P₂`: intertwining duality, support-forgetting, cohomology cup products and unit,
module cup products, and degree maps. -/
@[expose] def LocalIntersectionPairing.IsCompatibleEquiv
    (P₁ : LocalIntersectionPairing k d BM₁ LocalCoh₁ CohZ₁)
    (P₂ : LocalIntersectionPairing k d BM₂ LocalCoh₂ CohZ₂)
    (bmEquiv : ∀ m : ℤ, BM₁ m ≃ₗ[k] BM₂ m) (localCohEquiv : ∀ a : ℤ, LocalCoh₁ a ≃ₗ[k] LocalCoh₂ a)
    (cohZEquiv : ∀ a : ℤ, CohZ₁ a ≃ₗ[k] CohZ₂ a) : Prop :=
  (∀ m x, P₂.bmToLocalCoh m (bmEquiv m x) = localCohEquiv (2 * d - m) (P₁.bmToLocalCoh m x)) ∧
  (∀ a u, P₂.localToCohZ a (localCohEquiv a u) = cohZEquiv a (P₁.localToCohZ a u)) ∧
  (∀ a b y z, P₂.cohCup a b (cohZEquiv a y) (cohZEquiv b z) =
    cohZEquiv (a + b) (P₁.cohCup a b y z)) ∧
  cohZEquiv 0 P₁.cohOne = P₂.cohOne ∧
  (∀ a b u v, P₂.cupWithCohZ a b (localCohEquiv a u) (cohZEquiv b v) =
    localCohEquiv (a + b) (P₁.cupWithCohZ a b u v)) ∧
  ∀ z, P₂.degreeMap (bmEquiv 0 z) = P₁.degreeMap z

/-- Unfolding characterization of `LocalIntersectionPairing.IsCompatibleEquiv`. -/
theorem LocalIntersectionPairing.isCompatibleEquiv_iff
    (P₁ : LocalIntersectionPairing k d BM₁ LocalCoh₁ CohZ₁)
    (P₂ : LocalIntersectionPairing k d BM₂ LocalCoh₂ CohZ₂)
    (bmEquiv : ∀ m : ℤ, BM₁ m ≃ₗ[k] BM₂ m) (localCohEquiv : ∀ a : ℤ, LocalCoh₁ a ≃ₗ[k] LocalCoh₂ a)
    (cohZEquiv : ∀ a : ℤ, CohZ₁ a ≃ₗ[k] CohZ₂ a) :
    P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv ↔
      (∀ m x, P₂.bmToLocalCoh m (bmEquiv m x) =
        localCohEquiv (2 * d - m) (P₁.bmToLocalCoh m x)) ∧
      (∀ a u, P₂.localToCohZ a (localCohEquiv a u) = cohZEquiv a (P₁.localToCohZ a u)) ∧
      (∀ a b y z, P₂.cohCup a b (cohZEquiv a y) (cohZEquiv b z) =
        cohZEquiv (a + b) (P₁.cohCup a b y z)) ∧
      cohZEquiv 0 P₁.cohOne = P₂.cohOne ∧
      (∀ a b u v, P₂.cupWithCohZ a b (localCohEquiv a u) (cohZEquiv b v) =
        localCohEquiv (a + b) (P₁.cupWithCohZ a b u v)) ∧
      ∀ z, P₂.degreeMap (bmEquiv 0 z) = P₁.degreeMap z := Iff.rfl

section CompatibleEquivProjections

variable {P₁ : LocalIntersectionPairing k d BM₁ LocalCoh₁ CohZ₁}
  {P₂ : LocalIntersectionPairing k d BM₂ LocalCoh₂ CohZ₂}
  {bmEquiv : ∀ m : ℤ, BM₁ m ≃ₗ[k] BM₂ m} {localCohEquiv : ∀ a : ℤ, LocalCoh₁ a ≃ₗ[k] LocalCoh₂ a}
  {cohZEquiv : ∀ a : ℤ, CohZ₁ a ≃ₗ[k] CohZ₂ a}

/-- Intertwining of Poincaré/Verdier duality `bmToLocalCoh` under `IsCompatibleEquiv`. -/
lemma LocalIntersectionPairing.IsCompatibleEquiv.bmToLocalCoh_bmEquiv
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) (m : ℤ) (x : BM₁ m) :
    P₂.bmToLocalCoh m (bmEquiv m x) = localCohEquiv (2 * d - m) (P₁.bmToLocalCoh m x) := by
  rcases hC with ⟨h, _, _, _, _, _⟩; exact h m x

/-- Intertwining of the support-forgetting map `localToCohZ` under `IsCompatibleEquiv`. -/
lemma LocalIntersectionPairing.IsCompatibleEquiv.localToCohZ_localCohEquiv
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) (a : ℤ) (u : LocalCoh₁ a) :
    P₂.localToCohZ a (localCohEquiv a u) = cohZEquiv a (P₁.localToCohZ a u) := by
  rcases hC with ⟨_, h, _, _, _, _⟩; exact h a u

/-- Intertwining of the cohomology cup product `cohCup` under `IsCompatibleEquiv`. -/
lemma LocalIntersectionPairing.IsCompatibleEquiv.cohCup_cohZEquiv
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv)
    (a b : ℤ) (y : CohZ₁ a) (z : CohZ₁ b) :
    P₂.cohCup a b (cohZEquiv a y) (cohZEquiv b z) =
      cohZEquiv (a + b) (P₁.cohCup a b y z) := by
  rcases hC with ⟨_, _, h, _, _, _⟩; exact h a b y z

/-- Preservation of the cohomology unit `cohOne` under `IsCompatibleEquiv`. -/
lemma LocalIntersectionPairing.IsCompatibleEquiv.cohOne_cohZEquiv
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) :
    cohZEquiv 0 P₁.cohOne = P₂.cohOne := by
  rcases hC with ⟨_, _, _, h, _, _⟩; exact h

/-- Intertwining of the cup-product pairing `cupWithCohZ` under `IsCompatibleEquiv`. -/
lemma LocalIntersectionPairing.IsCompatibleEquiv.cupWithCohZ_equiv
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv)
    (a b : ℤ) (u : LocalCoh₁ a) (v : CohZ₁ b) :
    P₂.cupWithCohZ a b (localCohEquiv a u) (cohZEquiv b v) =
      localCohEquiv (a + b) (P₁.cupWithCohZ a b u v) := by
  rcases hC with ⟨_, _, _, _, h, _⟩; exact h a b u v

/-- Intertwining of the degree functional `degreeMap` under `IsCompatibleEquiv`. -/
lemma LocalIntersectionPairing.IsCompatibleEquiv.degreeMap_bmEquiv
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) (z : BM₁ 0) :
    P₂.degreeMap (bmEquiv 0 z) = P₁.degreeMap z := by
  rcases hC with ⟨_, _, _, _, _, h⟩; exact h z

end CompatibleEquivProjections

/-- Pullback of a local intersection pairing `P₂` along `(bmEquiv, localCohEquiv, cohZEquiv)`. -/
@[expose] def LocalIntersectionPairing.comapEquiv
    (P₂ : LocalIntersectionPairing k d BM₂ LocalCoh₂ CohZ₂)
    (bmEquiv : ∀ m : ℤ, BM₁ m ≃ₗ[k] BM₂ m) (localCohEquiv : ∀ a : ℤ, LocalCoh₁ a ≃ₗ[k] LocalCoh₂ a)
    (cohZEquiv : ∀ a : ℤ, CohZ₁ a ≃ₗ[k] CohZ₂ a) :
    LocalIntersectionPairing k d BM₁ LocalCoh₁ CohZ₁ where
  bmToLocalCoh m :=
    (bmEquiv m).trans ((P₂.bmToLocalCoh m).trans (localCohEquiv (2 * d - m)).symm)
  localToCohZ a :=
    (cohZEquiv a).symm.toLinearMap.comp ((P₂.localToCohZ a).comp (localCohEquiv a).toLinearMap)
  cohCup a b :=
    (((P₂.cohCup a b).compr₂ (cohZEquiv (a + b)).symm.toLinearMap).compl₂
      (cohZEquiv b).toLinearMap).comp (cohZEquiv a).toLinearMap
  cohOne := (cohZEquiv 0).symm P₂.cohOne
  cupWithCohZ a b :=
    (((P₂.cupWithCohZ a b).compr₂ (localCohEquiv (a + b)).symm.toLinearMap).compl₂
      (cohZEquiv b).toLinearMap).comp (localCohEquiv a).toLinearMap
  cupWithCohZ_one a u := by
    dsimp
    rw [LinearEquiv.apply_symm_apply,
      degreeCastLinearEquiv_apply_linearEquiv (fun n ↦ (localCohEquiv n).symm) (add_zero a),
      P₂.cupWithCohZ_one, LinearEquiv.symm_apply_apply]
  cupWithCohZ_assoc a b c u y z := by
    dsimp
    rw [LinearEquiv.apply_symm_apply,
      degreeCastLinearEquiv_apply_linearEquiv (fun n ↦ (localCohEquiv n).symm) (add_assoc a b c),
      P₂.cupWithCohZ_assoc, LinearEquiv.apply_symm_apply]
  localToCohZ_cupWithCohZ a b u y := by
    dsimp
    rw [LinearEquiv.apply_symm_apply, P₂.localToCohZ_cupWithCohZ, LinearEquiv.apply_symm_apply]
  degreeMap := P₂.degreeMap.comp (bmEquiv 0).toLinearMap

section CompatibleEquivInvariance

variable {P₁ : LocalIntersectionPairing k d BM₁ LocalCoh₁ CohZ₁}
  {P₂ : LocalIntersectionPairing k d BM₂ LocalCoh₂ CohZ₂}
  {bmEquiv : ∀ m : ℤ, BM₁ m ≃ₗ[k] BM₂ m} {localCohEquiv : ∀ a : ℤ, LocalCoh₁ a ≃ₗ[k] LocalCoh₂ a}
  {cohZEquiv : ∀ a : ℤ, CohZ₁ a ≃ₗ[k] CohZ₂ a}

/-- Commutation of `(bmToLocalCoh 0).symm` with `localCohEquiv` and `bmEquiv 0`. -/
lemma LocalIntersectionPairing.IsCompatibleEquiv.bmToLocalCoh_zero_symm_localCohEquiv
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) (w : LocalCoh₁ (2 * d - 0)) :
    (P₂.bmToLocalCoh 0).symm (localCohEquiv (2 * d - 0) w) =
      bmEquiv 0 ((P₁.bmToLocalCoh 0).symm w) := by
  have h0 := hC.bmToLocalCoh_bmEquiv 0 ((P₁.bmToLocalCoh 0).symm w)
  rw [LinearEquiv.apply_symm_apply] at h0
  exact (LinearEquiv.symm_apply_eq (P₂.bmToLocalCoh 0)).mpr h0.symm

/-- Compatible degreewise equivalences preserve `intersectionForm` in all degree shifts `m`. -/
theorem LocalIntersectionPairing.IsCompatibleEquiv.intersectionForm_apply_bmEquiv
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv)
    (m : ℤ) (x : BM₁ (d - m)) (y : BM₁ (d + m)) :
    P₂.intersectionForm m (bmEquiv (d - m) x) (bmEquiv (d + m) y) =
      P₁.intersectionForm m x y := by
  rw [LocalIntersectionPairing.intersectionForm_eq_degreeMap_comp_cup,
    LocalIntersectionPairing.intersectionForm_eq_degreeMap_comp_cup,
    hC.bmToLocalCoh_bmEquiv (d - m) x,
    degreeCastLinearEquiv_apply_linearEquiv localCohEquiv (by ring) (P₁.bmToLocalCoh (d - m) x),
    hC.bmToLocalCoh_bmEquiv (d + m) y,
    degreeCastLinearEquiv_apply_linearEquiv localCohEquiv (by ring) (P₁.bmToLocalCoh (d + m) y),
    hC.localToCohZ_localCohEquiv (d - m), hC.cupWithCohZ_equiv (d + m) (d - m),
    degreeCastLinearEquiv_apply_linearEquiv localCohEquiv (by ring),
    hC.bmToLocalCoh_zero_symm_localCohEquiv, hC.degreeMap_bmEquiv]

/-- Intertwining of the curried `intersectionForm` under compatible degreewise equivalences. -/
theorem LocalIntersectionPairing.IsCompatibleEquiv.intersectionForm_intertwined
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) (m : ℤ) :
    (P₂.intersectionForm m).comp (bmEquiv (d - m)).toLinearMap =
      (LinearEquiv.arrowCongr (bmEquiv (d + m)) (LinearEquiv.refl k k)).toLinearMap.comp
        (P₁.intersectionForm m) := by
  ext x y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_apply]
  simpa using hC.intersectionForm_apply_bmEquiv m x ((bmEquiv (d + m)).symm y)

/-- Rank invariance of `intersectionForm` under compatible degreewise equivalences. -/
theorem LocalIntersectionPairing.IsCompatibleEquiv.intersectionForm_rank_eq
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) (m : ℤ) :
    LinearMap.rank (P₁.intersectionForm m) = LinearMap.rank (P₂.intersectionForm m) :=
  rank_eq_of_linearEquiv_conj (P₁.intersectionForm m) (P₂.intersectionForm m)
    (bmEquiv (d - m)) (LinearEquiv.arrowCongr (bmEquiv (d + m)) (LinearEquiv.refl k k))
    (hC.intersectionForm_intertwined m)

/-- Invariance of `intersectionFormRank` under compatible degreewise equivalences. -/
theorem LocalIntersectionPairing.IsCompatibleEquiv.intersectionFormRank_eq
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) (m : ℤ) :
    P₁.intersectionFormRank m = P₂.intersectionFormRank m :=
  hC.intersectionForm_rank_eq m

/-- Under compatible degreewise equivalences, `P₁.IsNondegenerate m ↔ P₂.IsNondegenerate m`. -/
theorem LocalIntersectionPairing.IsCompatibleEquiv.isNondegenerate_iff
    (hC : P₁.IsCompatibleEquiv P₂ bmEquiv localCohEquiv cohZEquiv) (m : ℤ) :
    P₁.IsNondegenerate m ↔ P₂.IsNondegenerate m := by
  refine ⟨fun h₁ x₂ hx₂ ↦ ?_, fun h₂ x₁ hx₁ ↦ ?_⟩
  · have hx₁ : (bmEquiv (d - m)).symm x₂ = 0 := h₁ _ fun y₁ ↦ by
      have h := hC.intersectionForm_apply_bmEquiv m ((bmEquiv (d - m)).symm x₂) y₁
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm.trans (hx₂ (bmEquiv (d + m) y₁))
    exact (bmEquiv (d - m)).symm.injective (hx₁.trans (map_zero _).symm)
  · have hx₂ : bmEquiv (d - m) x₁ = 0 := h₂ _ fun y₂ ↦ by
      have h := hC.intersectionForm_apply_bmEquiv m x₁ ((bmEquiv (d + m)).symm y₂)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.trans (hx₁ ((bmEquiv (d + m)).symm y₂))
    exact (bmEquiv (d - m)).injective (hx₂.trans (map_zero _).symm)

end CompatibleEquivInvariance

/-- Automatic compatibility of `(bmEquiv, localCohEquiv, cohZEquiv)` between `P₂.comapEquiv` and
`P₂`. -/
theorem LocalIntersectionPairing.isCompatibleEquiv_comapEquiv
    (P₂ : LocalIntersectionPairing k d BM₂ LocalCoh₂ CohZ₂)
    (bmEquiv : ∀ m : ℤ, BM₁ m ≃ₗ[k] BM₂ m) (localCohEquiv : ∀ a : ℤ, LocalCoh₁ a ≃ₗ[k] LocalCoh₂ a)
    (cohZEquiv : ∀ a : ℤ, CohZ₁ a ≃ₗ[k] CohZ₂ a) :
    (P₂.comapEquiv bmEquiv localCohEquiv cohZEquiv).IsCompatibleEquiv P₂
      bmEquiv localCohEquiv cohZEquiv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl⟩ <;> intros <;>
    simp [LocalIntersectionPairing.comapEquiv]

/-- Intersection form rank invariance under `LocalIntersectionPairing.comapEquiv`. -/
theorem LocalIntersectionPairing.intersectionFormRank_comapEquiv
    (P₂ : LocalIntersectionPairing k d BM₂ LocalCoh₂ CohZ₂)
    (bmEquiv : ∀ m : ℤ, BM₁ m ≃ₗ[k] BM₂ m) (localCohEquiv : ∀ a : ℤ, LocalCoh₁ a ≃ₗ[k] LocalCoh₂ a)
    (cohZEquiv : ∀ a : ℤ, CohZ₁ a ≃ₗ[k] CohZ₂ a) (m : ℤ) :
    (P₂.comapEquiv bmEquiv localCohEquiv cohZEquiv).intersectionFormRank m =
      P₂.intersectionFormRank m :=
  (LocalIntersectionPairing.isCompatibleEquiv_comapEquiv P₂ bmEquiv localCohEquiv
    cohZEquiv).intersectionFormRank_eq m

/-- Reflexivity of `LocalIntersectionPairing.IsCompatibleEquiv` along identity equivalences. -/
lemma LocalIntersectionPairing.isCompatibleEquiv_refl
    (P₁ : LocalIntersectionPairing k d BM₁ LocalCoh₁ CohZ₁) :
    P₁.IsCompatibleEquiv P₁ (fun m ↦ LinearEquiv.refl k (BM₁ m))
      (fun a ↦ LinearEquiv.refl k (LocalCoh₁ a)) (fun a ↦ LinearEquiv.refl k (CohZ₁ a)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, rfl, fun _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩

end ComparisonInvariance

section NonVacuityWitnesses

example : IsMinusculeCoweight (0 : ℕ) :=
  (isMinusculeCoweight_iff 0).mpr fun _ ↦ Nat.le_zero.mp

example : ¬ IsMinusculeCoweight (1 : ℕ) :=
  fun h ↦ by have := h 0 (Nat.zero_le 1); omega

private abbrev TypeA1Flip :=
  (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).flip

private abbrev typeA1FlipBase : TypeA1Flip.Base :=
  (TauCeti.DynkinType.typeASimplyConnectedBase 1).flip

private lemma typeA1Flip_isReduced : TypeA1Flip.IsReduced := by
  refine RootPairing.IsReduced.mk fun i j _ ↦ ?_
  let e := TauCeti.DynkinType.typeAIndexEquiv 1
  obtain ⟨p, hp⟩ := e.surjective i
  obtain ⟨q, hq⟩ := e.surjective j
  subst hp hq
  have hval : ∀ r : TauCeti.DynkinType.TypeAIndex 1,
      TypeA1Flip.root (e r) = fun _ ↦ if r.val.fst < r.val.snd then (1 : ℤ) else -1 := fun r ↦ by
    ext k
    change (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot (e r) k = _
    rw [TauCeti.DynkinType.coroot_typeAIndexEquiv]
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rcases r with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · simp
    · simp
    · exact absurd rfl hab
  rw [hval, hval]
  split_ifs
  · left; rfl
  · right; ext k; norm_num
  · right; ext k; norm_num
  · left; rfl

private lemma typeA1FlipBase_support_mem_iff (i : Fin (1 * (1 + 1))) :
    i ∈ typeA1FlipBase.support ↔ i = 0 := by
  change i ∈ (TauCeti.DynkinType.typeASimplyConnectedBase 1).flip.support ↔ i = 0
  rw [RootPairing.Base.flip_support, TauCeti.DynkinType.mem_typeASimplyConnectedBase_support]
  have hi := i.isLt
  exact ⟨fun h ↦ Fin.ext (by simp only [Fin.val_zero]; omega), fun h ↦ by simp [h]⟩

private lemma typeA1Flip_root'_zero (μ : Fin 1 → ℤ) :
    TypeA1Flip.root' 0 μ = μ 0 := by
  change (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot' 0 μ = μ 0
  have h0 : (0 : Fin (1 * (1 + 1))) = TauCeti.DynkinType.typeASimpleIndex 1 0 :=
    Fin.ext (by simp)
  change (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).toLinearMap μ
    ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot 0) = μ 0
  rw [h0, TauCeti.DynkinType.coroot_typeASimpleIndex,
    TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum, dotProduct_single, mul_one]

private lemma typeA1Flip_coroot_zero :
    TypeA1Flip.coroot 0 = fun _ ↦ (2 : ℤ) := by
  change (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).root 0 = fun _ ↦ 2
  have h0 : (0 : Fin (1 * (1 + 1))) = TauCeti.DynkinType.typeASimpleIndex 1 0 :=
    Fin.ext (by simp)
  rw [h0, TauCeti.DynkinType.root_typeASimpleIndex]
  ext k
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  exact congrFun (CartanMatrix.A_diag 1) 0

private lemma typeA1Flip_root_one :
    TypeA1Flip.root 1 = -TypeA1Flip.root 0 := by
  let e := TauCeti.DynkinType.typeAIndexEquiv 1
  let r0 : TauCeti.DynkinType.TypeAIndex 1 := ⟨(0, 1), by decide⟩
  let r1 : TauCeti.DynkinType.TypeAIndex 1 := ⟨(1, 0), by decide⟩
  have hr0_val : TypeA1Flip.root (e r0) = fun _ ↦ (1 : ℤ) := by
    ext k
    change (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot (e r0) k = 1
    rw [TauCeti.DynkinType.coroot_typeAIndexEquiv]
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    decide
  have hr1_val : TypeA1Flip.root (e r1) = fun _ ↦ (-1 : ℤ) := by
    ext k
    change (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot (e r1) k = -1
    rw [TauCeti.DynkinType.coroot_typeAIndexEquiv]
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    decide
  have h0_val : TypeA1Flip.root 0 = fun _ ↦ (1 : ℤ) := by
    ext k
    change (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot 0 k = 1
    have h0 : (0 : Fin (1 * (1 + 1))) = TauCeti.DynkinType.typeASimpleIndex 1 0 :=
      Fin.ext (by simp)
    rw [h0, TauCeti.DynkinType.coroot_typeASimpleIndex]
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp
  have he0 : e r0 = 0 := by
    apply TypeA1Flip.root.injective
    rw [hr0_val, h0_val]
  have hne : r1 ≠ r0 := by decide
  have he1 : e r1 = 1 := by
    have hne' : (e r1).val ≠ 0 := by
      intro h0
      exact e.injective.ne hne (by rw [he0]; exact Fin.ext h0)
    have hlt := (e r1).isLt
    have h1val : (1 : Fin (1 * (1 + 1))).val = 1 := rfl
    exact Fin.ext (by rw [h1val]; omega)
  rw [← he1, hr1_val, h0_val]
  rfl

private lemma typeA1Flip_isPos_iff (i : Fin (1 * (1 + 1))) :
    typeA1FlipBase.IsPos i ↔ i = 0 := by
  change (TauCeti.DynkinType.typeASimplyConnectedBase 1).flip.IsPos i ↔ i = 0
  constructor
  · intro hi
    by_contra hne
    have hne_val : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
    have hlt := i.isLt
    have h1val : (1 : Fin (1 * (1 + 1))).val = 1 := rfl
    have h1 : i = 1 := Fin.ext (by rw [h1val]; omega)
    subst h1
    have hsupp : typeA1FlipBase.support = {0} := by
      ext j; rw [typeA1FlipBase_support_mem_iff, Finset.mem_singleton]
    have hsum : TypeA1Flip.root 1 = ∑ j ∈ typeA1FlipBase.support, (-1 : ℤ) • TypeA1Flip.root j := by
      rw [hsupp, Finset.sum_singleton, neg_one_smul, typeA1Flip_root_one]
    rw [RootPairing.Base.isPos_iff, typeA1FlipBase.height_eq_sum hsum, hsupp,
      Finset.sum_singleton] at hi
    omega
  · intro h0
    subst h0
    exact RootPairing.Base.isPos_of_mem_support ((typeA1FlipBase_support_mem_iff 0).mpr rfl)

example : IsMinusculeCoweight (0 : DominantCoweight TypeA1Flip typeA1FlipBase) := by
  let _ := typeA1Flip_isReduced
  exact DominantCoweight.isMinusculeCoweight_zero TypeA1Flip typeA1FlipBase

private def typeA1FundCoweight : DominantCoweight TypeA1Flip typeA1FlipBase where
  val := fun _ ↦ 1
  mem_dominantChamber := (DominantCoweight.mem_dominantChamber_iff _ _ _).mpr fun i hi ↦ by
    rw [(typeA1FlipBase_support_mem_iff i).mp hi, typeA1Flip_root'_zero]
    change (0 : ℤ) ≤ 1; omega

example : IsMinusculeCoweight typeA1FundCoweight ∧ typeA1FundCoweight ≠ 0 := by
  let _ := typeA1Flip_isReduced
  refine ⟨DominantCoweight.isMinusculeCoweight_of_root'_le_one fun i hi ↦ ?_, ?_⟩
  · rw [(typeA1Flip_isPos_iff i).mp hi, typeA1Flip_root'_zero]; rfl
  · intro h
    have hval := congrArg (fun μ : DominantCoweight TypeA1Flip typeA1FlipBase ↦ μ.val 0) h
    simp [typeA1FundCoweight] at hval

private def typeA1SimpleCoroot : DominantCoweight TypeA1Flip typeA1FlipBase where
  val := fun _ ↦ 2
  mem_dominantChamber := (DominantCoweight.mem_dominantChamber_iff _ _ _).mpr fun i hi ↦ by
    rw [(typeA1FlipBase_support_mem_iff i).mp hi, typeA1Flip_root'_zero]
    change (0 : ℤ) ≤ 2; omega

example : (0 : DominantCoweight TypeA1Flip typeA1FlipBase) < typeA1SimpleCoroot ∧
    ¬ IsMinusculeCoweight typeA1SimpleCoroot := by
  have hle : (0 : DominantCoweight TypeA1Flip typeA1FlipBase) ≤ typeA1SimpleCoroot := by
    rw [DominantCoweight.le_iff, TauCeti.mem_posRootCone]
    refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
    rw [DominantCoweight.val_zero, sub_zero]
    have hsupp : typeA1FlipBase.flip.support = {0} := by
      ext i
      rw [RootPairing.Base.flip_support, typeA1FlipBase_support_mem_iff, Finset.mem_singleton]
    rw [hsupp, Finset.sum_singleton]
    simp only [ite_true, one_smul]
    change (fun _ ↦ (2 : ℤ)) = TypeA1Flip.coroot 0
    exact typeA1Flip_coroot_zero.symm
  have hne : (0 : DominantCoweight TypeA1Flip typeA1FlipBase) ≠ typeA1SimpleCoroot := by
    intro h
    have hval := congrArg (fun μ : DominantCoweight TypeA1Flip typeA1FlipBase ↦ μ.val 0) h
    simp [typeA1SimpleCoroot] at hval
  have hlt : (0 : DominantCoweight TypeA1Flip typeA1FlipBase) < typeA1SimpleCoroot :=
    lt_of_le_of_ne hle hne
  exact ⟨hlt, fun hmin ↦ hne (hmin 0 hle)⟩

private lemma degreeCastLinearEquiv_const {k : Type u} [Semiring k] (N : Type v)
    [AddCommMonoid N] [Module k N] {a b : ℤ} (h : a = b) (x : N) :
    degreeCastLinearEquiv k (fun _ ↦ N) h x = x := by
  subst h; rfl

private def scalarLocalIntersectionPairing (k : Type u) [CommRing k] (d : ℤ) (c : k) :
    LocalIntersectionPairing k d (fun _ ↦ k) (fun _ ↦ k) (fun _ ↦ k) where
  bmToLocalCoh _ := LinearEquiv.refl k k
  localToCohZ _ := LinearMap.id
  cohCup _ _ := LinearMap.mul k k
  cohOne := (1 : k)
  cupWithCohZ _ _ := LinearMap.mul k k
  cupWithCohZ_one a u := by
    rw [degreeCastLinearEquiv_const]; simp
  cupWithCohZ_assoc a b c u y z := by
    rw [degreeCastLinearEquiv_const]; simp [mul_assoc]
  localToCohZ_cupWithCohZ _ _ _ _ := rfl
  degreeMap := c • LinearMap.id

example (d m : ℤ) : (scalarLocalIntersectionPairing ℚ d 1).IsNondegenerate m := by
  intro x hx
  simpa [scalarLocalIntersectionPairing, degreeCastLinearEquiv,
    LocalIntersectionPairing.intersectionForm_eq_degreeMap_comp_cup] using hx 1

example (d m : ℤ) : ¬ (scalarLocalIntersectionPairing ℚ d 0).IsNondegenerate m := by
  intro h
  have h10 : (1 : ℚ) = 0 := h 1 fun y ↦ by
    simp [scalarLocalIntersectionPairing, degreeCastLinearEquiv,
      LocalIntersectionPairing.intersectionForm_eq_degreeMap_comp_cup]
  exact one_ne_zero h10

private def rankTwoLocalIntersectionPairing (d : ℤ) :
    LocalIntersectionPairing ℚ d (fun _ ↦ Fin 3 → ℚ) (fun _ ↦ Fin 3 → ℚ) (fun _ ↦ Fin 3 → ℚ) where
  bmToLocalCoh _ := LinearEquiv.refl ℚ (Fin 3 → ℚ)
  localToCohZ _ := LinearMap.id
  cohCup _ _ := LinearMap.mul ℚ (Fin 3 → ℚ)
  cohOne := fun _ ↦ 1
  cupWithCohZ _ _ := LinearMap.mul ℚ (Fin 3 → ℚ)
  cupWithCohZ_one a u := by
    rw [degreeCastLinearEquiv_const]
    ext i; simp
  cupWithCohZ_assoc a b c u y z := by
    rw [degreeCastLinearEquiv_const]
    ext i; simp [mul_assoc]
  localToCohZ_cupWithCohZ _ _ _ _ := rfl
  degreeMap := LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) 0 +
    LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) 1

private def rankTwoProj : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v i := if i = 2 then 0 else v i
  map_add' _ _ := by ext i; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> simp

private lemma rankTwoProj_ne_zero : rankTwoProj ≠ 0 :=
  fun h0 ↦ one_ne_zero (congr_fun (LinearMap.congr_fun h0 (fun _ ↦ 1)) 0)

private lemma rankTwoProj_ne_id : rankTwoProj ≠ LinearMap.id :=
  fun hid ↦ zero_ne_one (congr_fun (LinearMap.congr_fun hid (fun _ ↦ 1)) 2)

example (d m : ℤ) :
    LinearMap.rank rankTwoProj = (rankTwoLocalIntersectionPairing d).intersectionFormRank m ∧
      rankTwoProj ≠ 0 ∧ rankTwoProj ≠ LinearMap.id := by
  refine ⟨?_, rankTwoProj_ne_zero, rankTwoProj_ne_id⟩
  refine (rankTwoLocalIntersectionPairing d).rank_eq_intersectionFormRank_of_idempotentFactorization
    m rankTwoProj ((rankTwoLocalIntersectionPairing d).intersectionForm m) ?_ ?_ (fun x hx ↦ ?_)
  · ext u v
    simp [rankTwoProj, rankTwoLocalIntersectionPairing, degreeCastLinearEquiv,
      LocalIntersectionPairing.intersectionForm_eq_degreeMap_comp_cup]
  · ext u i; dsimp [rankTwoProj]; split_ifs <;> rfl
  · have h0 := LinearMap.congr_fun hx (fun j ↦ if j = 0 then 1 else 0)
    have h1 := LinearMap.congr_fun hx (fun j ↦ if j = 1 then 1 else 0)
    simp only [rankTwoLocalIntersectionPairing, degreeCastLinearEquiv,
      LocalIntersectionPairing.intersectionForm_eq_degreeMap_comp_cup] at h0 h1
    ext i
    match i with
    | ⟨0, _⟩ => simpa [rankTwoProj] using h0
    | ⟨1, _⟩ => simpa [rankTwoProj] using h1
    | ⟨2, _⟩ => rfl

example (d m : ℤ) :
    ¬ ((0 : (Fin 3 → ℚ) →ₗ[ℚ] ((Fin 3 → ℚ) →ₗ[ℚ] ℚ)).comp
        (0 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) =
      (rankTwoLocalIntersectionPairing d).intersectionForm m) := by
  intro h
  have h0 := LinearMap.congr_fun (LinearMap.congr_fun h (fun _ ↦ 1)) (fun _ ↦ 1)
  simp [rankTwoLocalIntersectionPairing, degreeCastLinearEquiv,
    LocalIntersectionPairing.intersectionForm_eq_degreeMap_comp_cup] at h0
  exact absurd h0.symm (add_pos zero_lt_one zero_lt_one).ne'

private def rankTwoSwapEquiv : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (0 : Fin 3) 1)

example (d : ℤ) :
    (rankTwoLocalIntersectionPairing d).IsCompatibleEquiv
      (rankTwoLocalIntersectionPairing d)
      (fun _ ↦ rankTwoSwapEquiv) (fun _ ↦ rankTwoSwapEquiv) (fun _ ↦ rankTwoSwapEquiv) ∧
      rankTwoSwapEquiv ≠ LinearEquiv.refl ℚ (Fin 3 → ℚ) := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ u v ↦ ?_, ?_, fun _ _ u v ↦ ?_,
    fun z ↦ ?_⟩, ?_⟩
  · ext i; simp [rankTwoLocalIntersectionPairing, rankTwoSwapEquiv]
  · ext i; simp [rankTwoLocalIntersectionPairing, rankTwoSwapEquiv]
  · ext i; simp [rankTwoLocalIntersectionPairing, rankTwoSwapEquiv]
  · simp [rankTwoLocalIntersectionPairing, rankTwoSwapEquiv, add_comm]
  · intro h
    have h0 := congr_fun (LinearEquiv.congr_fun h (fun i : Fin 3 ↦ if i = 0 then 1 else 0)) 0
    simp [rankTwoSwapEquiv] at h0

example {k : Type u} [CommRing k] [Nontrivial k] (d : ℤ) :
    ¬ (scalarLocalIntersectionPairing k d 0).IsCompatibleEquiv
      (scalarLocalIntersectionPairing k d 1)
      (fun _ ↦ LinearEquiv.refl k k) (fun _ ↦ LinearEquiv.refl k k)
      (fun _ ↦ LinearEquiv.refl k k) := by
  rw [LocalIntersectionPairing.isCompatibleEquiv_iff]; intro h
  rcases h with ⟨_, _, _, _, _, hdeg⟩
  have h1 := hdeg (1 : k); simp [scalarLocalIntersectionPairing] at h1

end NonVacuityWitnesses

end PaperLib.RepresentationTheory.ParitySheaves
