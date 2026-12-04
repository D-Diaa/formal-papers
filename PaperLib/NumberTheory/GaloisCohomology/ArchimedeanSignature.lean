/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Archimedean Involution Cohomology and Signature Euler Factors

This module formalizes the local Tate cohomology of additive involutions modeling real-place
Galois groups `Gal(ℂ/ℝ) ≃ ℤ/2ℤ`, proves that the real-place Herbrand quotient of any finite
abelian module equals `1`, and establishes the archimedean signature cancellation and `𝔽_p`-defect
formulas governing Tate's global Euler–Poincaré characteristic over an algebraic number field `F`.

## Main declarations

* `GaloisCohomology.ArchimedeanSignature.IsInvolution`,
  `GaloisCohomology.ArchimedeanSignature.involutionFixed`,
  `GaloisCohomology.ArchimedeanSignature.normHom`,
  `GaloisCohomology.ArchimedeanSignature.diffHom`,
  `GaloisCohomology.ArchimedeanSignature.tateH0`,
  `GaloisCohomology.ArchimedeanSignature.tateH1`: additive involutions, fixed subgroups, norm and
  difference endomorphisms, and the two-periodic Tate cohomology quotients.
* `GaloisCohomology.ArchimedeanSignature.natCard_tateH0_eq_natCard_tateH1`,
  `GaloisCohomology.ArchimedeanSignature.natCard_tateH0_eq_one_of_odd`,
  `GaloisCohomology.ArchimedeanSignature.natCard_tateH1_eq_one_of_odd`,
  `GaloisCohomology.ArchimedeanSignature.natCard_involutionFixed_neg_zmod`: Herbrand quotient `= 1`
  for finite modules, odd-order vanishing, and explicit `gcd(n, 2)` evaluation for conjugation on
  `ZMod n`.
* `GaloisCohomology.ArchimedeanSignature.IsArchimedeanAction`,
  `GaloisCohomology.ArchimedeanSignature.archimedeanFixedProd`,
  `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio`,
  `GaloisCohomology.ArchimedeanSignature.archimedeanFixedProd_eq_realProd_mul`,
  `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio_eq_realProd_div`: global
  archimedean fixed-point product, rational Euler–Poincaré factor, and cancellation of the
  `nrComplexPlaces F` factors against `Module.finrank ℚ F = nrRealPlaces F + 2 * nrComplexPlaces F`.
* `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio_of_nrRealPlaces_eq_zero`,
  `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio_refl`,
  `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio_refl_eq_one_iff`,
  `GaloisCohomology.ArchimedeanSignature.muNArchimedeanAction`,
  `GaloisCohomology.ArchimedeanSignature.archimedeanFixedProd_muN`,
  `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio_muN`: specializations to totally
  imaginary fields, trivial actions, and `μ_n`-conjugation actions.
* `GaloisCohomology.ArchimedeanSignature.finrank_archimedean_defect_eq`: additive `𝔽_p`-dimension
  signature defect formula over `ZMod p`.
* `nrRealPlaces_rat`, `nrComplexPlaces_rat`,
  `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio_rat_refl_zmod3`,
  `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio_rat_muN_three`,
  `GaloisCohomology.ArchimedeanSignature.tateArchimedeanEulerRatio_rat_muN_three_ne_refl`:
  signature of `ℚ` (`r₁ = 1, r₂ = 0`) and sharpness counterexample separating `μ₃`-conjugation
  (`1 / 3`) from the trivial action (`1`) on `ZMod 3`.

## Source correspondence

Literature references:
* J. S. Milne (2006), *Arithmetic Duality Theorems*, 2nd ed., BookSurge, Ch. I §4–§5 (Theorem 5.1).
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren 323, Springer, Ch. VIII §6–§7 (Theorem 8.7.4).
-/

public section

namespace PaperLib.GaloisCohomology.ArchimedeanSignature

open NumberField

attribute [local instance] Classical.propDecidable

/-! ### 1. Real-Place Involution Cohomology and the Herbrand Quotient -/

section RealInvolution

variable {M : Type*} [AddCommGroup M]

/-- An additive automorphism `σ : M ≃+ M` is an involution if `σ (σ m) = m` for every `m : M`. -/
@[expose] def IsInvolution (σ : M ≃+ M) : Prop :=
  ∀ m : M, σ (σ m) = m

/-- An additive involution coincides with its inverse additive equivalence. -/
theorem IsInvolution.symm_eq {σ : M ≃+ M} (hσ : IsInvolution σ) : σ.symm = σ := by
  ext m
  exact σ.injective (by simp [hσ m])

/-- The identity additive equivalence on any abelian group is an involution. -/
theorem isInvolution_refl (A : Type*) [AddCommGroup A] : IsInvolution (AddEquiv.refl A) :=
  fun _ ↦ rfl

/-- The negation additive equivalence `m ↦ -m` on any abelian group is an involution. -/
theorem isInvolution_neg (A : Type*) [AddCommGroup A] : IsInvolution (AddEquiv.neg A) :=
  fun m ↦ neg_neg m

/-- The inverse of an additive involution is again an involution. -/
theorem isInvolution_symm {σ : M ≃+ M} (hσ : IsInvolution σ) : IsInvolution σ.symm := by
  rw [hσ.symm_eq]
  exact hσ

/-- Fixed-point additive subgroup `{m : M | σ m = m}` of an additive automorphism `σ`. -/
@[expose] def involutionFixed (σ : M ≃+ M) : AddSubgroup M where
  carrier := {m : M | σ m = m}
  add_mem' {a b} ha hb := by
    change σ (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero σ
  neg_mem' {a} ha := by
    change σ (-a) = -a
    rw [map_neg, ha]

@[simp]
theorem mem_involutionFixed {σ : M ≃+ M} {m : M} : m ∈ involutionFixed σ ↔ σ m = m :=
  Iff.rfl

@[simp]
theorem involutionFixed_refl (A : Type*) [AddCommGroup A] :
    involutionFixed (AddEquiv.refl A) = ⊤ := by
  ext m
  simp

/-- The fixed subgroup of the identity equivalence has the same `Nat.card` as the ambient group. -/
theorem natCard_involutionFixed_refl (A : Type*) [AddCommGroup A] :
    Nat.card (involutionFixed (AddEquiv.refl A)) = Nat.card A := by
  rw [involutionFixed_refl]
  exact Nat.card_congr (Equiv.Set.univ A)

/-- The norm additive homomorphism `m ↦ m + σ m` attached to `σ : M ≃+ M`. -/
@[expose] def normHom (σ : M ≃+ M) : M →+ M where
  toFun m := m + σ m
  map_zero' := by simp
  map_add' a b := by
    rw [map_add]
    abel

@[simp]
theorem normHom_apply (σ : M ≃+ M) (m : M) : normHom σ m = m + σ m :=
  rfl

@[simp]
theorem normHom_neg (A : Type*) [AddCommGroup A] : normHom (AddEquiv.neg A) = 0 := by
  ext m
  exact add_neg_cancel m

/-- An element belongs to `(normHom σ).ker` if and only if `σ` negates it. -/
theorem mem_ker_normHom_iff (σ : M ≃+ M) (m : M) :
    m ∈ (normHom σ).ker ↔ σ m = -m := by
  rw [AddMonoidHom.mem_ker, normHom_apply, add_comm, add_eq_zero_iff_eq_neg]

/-- The difference additive homomorphism `m ↦ σ m - m` attached to `σ : M ≃+ M`. -/
@[expose] def diffHom (σ : M ≃+ M) : M →+ M where
  toFun m := σ m - m
  map_zero' := by simp
  map_add' a b := by
    rw [map_add]
    abel

@[simp]
theorem diffHom_apply (σ : M ≃+ M) (m : M) : diffHom σ m = σ m - m :=
  rfl

@[simp]
theorem diffHom_refl (A : Type*) [AddCommGroup A] : diffHom (AddEquiv.refl A) = 0 := by
  ext m
  exact sub_self m

/-- The kernel of the difference homomorphism `diffHom σ` equals `involutionFixed σ`. -/
theorem ker_diffHom_eq_involutionFixed (σ : M ≃+ M) :
    (diffHom σ).ker = involutionFixed σ := by
  ext m
  rw [AddMonoidHom.mem_ker, diffHom_apply, sub_eq_zero, mem_involutionFixed]

/-- For an involution `σ`, the composite `(diffHom σ).comp (normHom σ)` vanishes identically. -/
theorem diffHom_comp_normHom {σ : M ≃+ M} (hσ : IsInvolution σ) :
    (diffHom σ).comp (normHom σ) = 0 := by
  ext m
  rw [AddMonoidHom.comp_apply, normHom_apply, diffHom_apply, map_add, hσ m,
    AddMonoidHom.zero_apply]
  abel

/-- For an involution `σ`, the composite `(normHom σ).comp (diffHom σ)` vanishes identically. -/
theorem normHom_comp_diffHom {σ : M ≃+ M} (hσ : IsInvolution σ) :
    (normHom σ).comp (diffHom σ) = 0 := by
  ext m
  rw [AddMonoidHom.comp_apply, diffHom_apply, normHom_apply, map_sub, hσ m,
    AddMonoidHom.zero_apply]
  abel

/-- For an involution `σ`, the image of `normHom σ` is contained in `(diffHom σ).ker`. -/
theorem range_normHom_le_ker_diffHom {σ : M ≃+ M} (hσ : IsInvolution σ) :
    (normHom σ).range ≤ (diffHom σ).ker := by
  rintro _ ⟨m, rfl⟩
  rw [AddMonoidHom.mem_ker]
  exact DFunLike.congr_fun (diffHom_comp_normHom hσ) m

/-- For an involution `σ`, the image of `diffHom σ` is contained in `(normHom σ).ker`. -/
theorem range_diffHom_le_ker_normHom {σ : M ≃+ M} (hσ : IsInvolution σ) :
    (diffHom σ).range ≤ (normHom σ).ker := by
  rintro _ ⟨m, rfl⟩
  rw [AddMonoidHom.mem_ker]
  exact DFunLike.congr_fun (normHom_comp_diffHom hσ) m

/-- Zeroth Tate cohomology `(diffHom σ).ker ⧸ ((normHom σ).range.addSubgroupOf (diffHom σ).ker)`
of an additive automorphism `σ : M ≃+ M`. -/
abbrev tateH0 (σ : M ≃+ M) : Type _ :=
  (diffHom σ).ker ⧸ ((normHom σ).range.addSubgroupOf (diffHom σ).ker)

/-- First Tate cohomology `(normHom σ).ker ⧸ ((diffHom σ).range.addSubgroupOf (normHom σ).ker)`
of an additive automorphism `σ : M ≃+ M`. -/
abbrev tateH1 (σ : M ≃+ M) : Type _ :=
  (normHom σ).ker ⧸ ((diffHom σ).range.addSubgroupOf (normHom σ).ker)

/-- Twice any `σ`-fixed element belongs to `(normHom σ).range`. -/
theorem two_nsmul_mem_range_normHom_of_mem_ker_diffHom {σ : M ≃+ M} {m : M}
    (hm : m ∈ (diffHom σ).ker) : 2 • m ∈ (normHom σ).range := by
  refine ⟨m, ?_⟩
  have hfix : σ m = m := by
    rwa [ker_diffHom_eq_involutionFixed, mem_involutionFixed] at hm
  rw [normHom_apply, hfix, two_nsmul]

/-- Twice any `σ`-anti-fixed element belongs to `(diffHom σ).range`. -/
theorem two_nsmul_mem_range_diffHom_of_mem_ker_normHom {σ : M ≃+ M} {m : M}
    (hm : m ∈ (normHom σ).ker) : 2 • m ∈ (diffHom σ).range := by
  refine ⟨-m, ?_⟩
  have hanti : σ m = -m := (mem_ker_normHom_iff σ m).mp hm
  rw [diffHom_apply, map_neg, hanti, neg_neg, sub_neg_eq_add, two_nsmul]

/-- Multiplication by `2` annihilates `tateH0 σ`. -/
theorem two_nsmul_tateH0_eq_zero (σ : M ≃+ M) (x : tateH0 σ) : 2 • x = 0 := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact two_nsmul_mem_range_normHom_of_mem_ker_diffHom hm

/-- Multiplication by `2` annihilates `tateH1 σ`. -/
theorem two_nsmul_tateH1_eq_zero (σ : M ≃+ M) (x : tateH1 σ) : 2 • x = 0 := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact two_nsmul_mem_range_diffHom_of_mem_ker_normHom hm

private lemma natCard_addSubgroupOf_eq_of_le {H K : AddSubgroup M} (hHK : H ≤ K) :
    Nat.card (H.addSubgroupOf K) = Nat.card H := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hHK y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_eq_natCard_ker_mul_natCard_range (f : M →+ M) :
    Nat.card M = Nat.card f.ker * Nat.card f.range := by
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have hquot : Nat.card (M ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [hlag, hquot, mul_comm]

/-- Lagrange factorization `|ker(diffHom σ)| = |tateH0 σ| * |im(normHom σ)|` for an involution. -/
theorem natCard_ker_diffHom_eq_mul {σ : M ≃+ M} (hσ : IsInvolution σ) :
    Nat.card (diffHom σ).ker = Nat.card (tateH0 σ) * Nat.card (normHom σ).range := by
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((normHom σ).range.addSubgroupOf (diffHom σ).ker)
  rwa [natCard_addSubgroupOf_eq_of_le (range_normHom_le_ker_diffHom hσ)] at hlag

/-- Lagrange factorization `|ker(normHom σ)| = |tateH1 σ| * |im(diffHom σ)|` for an involution. -/
theorem natCard_ker_normHom_eq_mul {σ : M ≃+ M} (hσ : IsInvolution σ) :
    Nat.card (normHom σ).ker = Nat.card (tateH1 σ) * Nat.card (diffHom σ).range := by
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((diffHom σ).range.addSubgroupOf (normHom σ).ker)
  rwa [natCard_addSubgroupOf_eq_of_le (range_diffHom_le_ker_normHom hσ)] at hlag

/-- Real-place Herbrand quotient theorem: for any finite abelian group `M` and additive involution
`σ : M ≃+ M`, the Tate cohomology groups `tateH0 σ` and `tateH1 σ` have equal cardinality. -/
theorem natCard_tateH0_eq_natCard_tateH1 [Finite M] {σ : M ≃+ M} (hσ : IsInvolution σ) :
    Nat.card (tateH0 σ) = Nat.card (tateH1 σ) := by
  have hM_norm := natCard_eq_natCard_ker_mul_natCard_range (normHom σ)
  have hM_diff := natCard_eq_natCard_ker_mul_natCard_range (diffHom σ)
  rw [natCard_ker_normHom_eq_mul hσ] at hM_norm
  rw [natCard_ker_diffHom_eq_mul hσ] at hM_diff
  have heq : Nat.card (tateH0 σ) * (Nat.card (normHom σ).range * Nat.card (diffHom σ).range) =
      Nat.card (tateH1 σ) * (Nat.card (normHom σ).range * Nat.card (diffHom σ).range) := by
    calc
      Nat.card (tateH0 σ) * (Nat.card (normHom σ).range * Nat.card (diffHom σ).range)
          = (Nat.card (tateH0 σ) * Nat.card (normHom σ).range) * Nat.card (diffHom σ).range :=
        (mul_assoc _ _ _).symm
      _ = Nat.card M := hM_diff.symm
      _ = (Nat.card (tateH1 σ) * Nat.card (diffHom σ).range) * Nat.card (normHom σ).range :=
        hM_norm
      _ = Nat.card (tateH1 σ) * (Nat.card (normHom σ).range * Nat.card (diffHom σ).range) := by
        rw [mul_assoc, mul_comm (Nat.card (diffHom σ).range)]
  have hpos : 0 < Nat.card (normHom σ).range * Nat.card (diffHom σ).range :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.mul_right_cancel hpos heq

/-- If `M` is an abelian group with `Odd (Nat.card M)`, then `tateH0 σ` has cardinality `1` for
every involution `σ : M ≃+ M`. -/
theorem natCard_tateH0_eq_one_of_odd {σ : M ≃+ M} (hσ : IsInvolution σ)
    (hodd : Odd (Nat.card M)) : Nat.card (tateH0 σ) = 1 := by
  have hdvd : Nat.card (tateH0 σ) ∣ Nat.card M := by
    refine ⟨Nat.card (normHom σ).range * Nat.card (diffHom σ).range, ?_⟩
    calc
      Nat.card M = Nat.card (diffHom σ).ker * Nat.card (diffHom σ).range :=
        natCard_eq_natCard_ker_mul_natCard_range (diffHom σ)
      _ = (Nat.card (tateH0 σ) * Nat.card (normHom σ).range) * Nat.card (diffHom σ).range := by
        rw [natCard_ker_diffHom_eq_mul hσ]
      _ = Nat.card (tateH0 σ) * (Nat.card (normHom σ).range * Nat.card (diffHom σ).range) :=
        mul_assoc _ _ _
  obtain ⟨k, hk⟩ := Odd.of_dvd_nat hodd hdvd
  have hsub : Subsingleton (tateH0 σ) := by
    refine Subsingleton.intro fun x y ↦ ?_
    have hcard : Nat.card (tateH0 σ) • (x - y) = 0 := card_nsmul_eq_zero'
    rw [hk, add_nsmul, one_nsmul, mul_comm, mul_nsmul, two_nsmul_tateH0_eq_zero, zero_add] at hcard
    exact sub_eq_zero.mp hcard
  exact Nat.card_unique

/-- If `M` is a finite abelian group of odd order, then `tateH1 σ` has cardinality `1` for every
involution `σ : M ≃+ M`. -/
theorem natCard_tateH1_eq_one_of_odd [Finite M] {σ : M ≃+ M} (hσ : IsInvolution σ)
    (hodd : Odd (Nat.card M)) : Nat.card (tateH1 σ) = 1 := by
  rw [← natCard_tateH0_eq_natCard_tateH1 hσ]
  exact natCard_tateH0_eq_one_of_odd hσ hodd

end RealInvolution

/-! ### 1b. Explicit Evaluation on `ZMod n` under Negation -/

section ZModNegation

/-- The negation involution `x ↦ -x` on `ZMod n`, modeling complex conjugation `ζ ↦ ζ⁻¹` on
`μ_n(ℂ)`. -/
@[expose] def negEquiv (n : ℕ) : ZMod n ≃+ ZMod n :=
  AddEquiv.neg (ZMod n)

@[simp]
theorem negEquiv_apply (n : ℕ) (x : ZMod n) : negEquiv n x = -x :=
  rfl

/-- Concrete involution producer on `ZMod n` via `negEquiv n`. -/
theorem isInvolution_negEquiv (n : ℕ) : IsInvolution (negEquiv n) :=
  isInvolution_neg (ZMod n)

private lemma mem_involutionFixed_neg_zmod_iff (n : ℕ) [NeZero n] (x : ZMod n) :
    x ∈ involutionFixed (AddEquiv.neg (ZMod n)) ↔ x.val = 0 ∨ 2 * x.val = n := by
  rw [mem_involutionFixed, AddEquiv.neg_apply, neg_eq_iff_add_eq_zero, ← ZMod.val_eq_zero,
    ZMod.val_add]
  have hx : x.val < n := ZMod.val_lt x
  have hlt : x.val + x.val < n + n := Nat.add_lt_add hx hx
  constructor
  · intro hmod
    by_cases hsum : x.val + x.val < n
    · left
      rw [Nat.mod_eq_of_lt hsum] at hmod
      omega
    · right
      have hmod2 : (x.val + x.val) % n = x.val + x.val - n := by
        rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hsum)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod2] at hmod
      omega
  · rintro (h0 | hhalf)
    · simp [h0]
    · have hsum : x.val + x.val = n := by omega
      rw [hsum, Nat.mod_self]

/-- Under the negation involution `x ↦ -x` on `ZMod n` (`n ≠ 0`), the fixed subgroup has exact
cardinality `Nat.gcd n 2`. -/
theorem natCard_involutionFixed_neg_zmod (n : ℕ) [NeZero n] :
    Nat.card (involutionFixed (AddEquiv.neg (ZMod n))) = Nat.gcd n 2 := by
  have hn : 0 < n := NeZero.pos n
  by_cases heven : Even n
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp heven
    have hk : 0 < k := by omega
    have hset : (Finset.univ.filter fun x : ZMod (2 * k) ↦
        x ∈ involutionFixed (AddEquiv.neg (ZMod (2 * k)))) = {0, (k : ZMod (2 * k))} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, mem_involutionFixed_neg_zmod_iff]
      constructor
      · rintro (h0 | h2)
        · exact Or.inl ((ZMod.val_eq_zero x).mp h0)
        · right
          have hxk : x.val = k := by omega
          calc
            x = (x.val : ZMod (2 * k)) := (ZMod.natCast_zmod_val x).symm
            _ = (k : ZMod (2 * k)) := by rw [hxk]
      · rintro (rfl | rfl)
        · left
          exact ZMod.val_zero
        · right
          have hklt : k < 2 * k := by omega
          rw [ZMod.val_natCast_of_lt hklt]
    have hne : (0 : ZMod (2 * k)) ≠ (k : ZMod (2 * k)) := by
      intro h0k
      have hv := congrArg ZMod.val h0k
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hcard : Nat.card (involutionFixed (AddEquiv.neg (ZMod (2 * k)))) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter _)
        (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))),
        hset, Finset.card_pair hne]
    have hgcd : Nat.gcd (2 * k) 2 = 2 :=
      Nat.gcd_eq_right ⟨k, rfl⟩
    rw [hcard, hgcd]
  · have hset : (Finset.univ.filter fun x : ZMod n ↦
        x ∈ involutionFixed (AddEquiv.neg (ZMod n))) = {0} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, mem_involutionFixed_neg_zmod_iff]
      constructor
      · rintro (h0 | h2)
        · exact (ZMod.val_eq_zero x).mp h0
        · exact False.elim (heven ⟨x.val, by omega⟩)
      · rintro rfl
        exact Or.inl ZMod.val_zero
    have hcard : Nat.card (involutionFixed (AddEquiv.neg (ZMod n))) = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter _)
        (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))),
        hset, Finset.card_singleton]
    have hcop : Nat.Coprime 2 n := by
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun hdvd ↦ heven ?_)
      exact even_iff_two_dvd.mpr hdvd
    have hgcd : Nat.gcd n 2 = 1 := hcop.symm.gcd_eq_one
    rw [hcard, hgcd]

/-- Under negation on `ZMod n` (`n ≠ 0`), `tateH0` has cardinality `Nat.gcd n 2`. -/
theorem natCard_tateH0_neg_zmod (n : ℕ) [NeZero n] :
    Nat.card (tateH0 (AddEquiv.neg (ZMod n))) = Nat.gcd n 2 := by
  have hmul := natCard_ker_diffHom_eq_mul (isInvolution_neg (ZMod n))
  have hrange : Nat.card (normHom (AddEquiv.neg (ZMod n))).range = 1 := by
    rw [normHom_neg, AddMonoidHom.range_zero]
    exact Nat.card_unique
  rw [ker_diffHom_eq_involutionFixed, hrange, mul_one] at hmul
  rw [← hmul, natCard_involutionFixed_neg_zmod]

/-- Under negation on `ZMod n` (`n ≠ 0`), `tateH1` has cardinality `Nat.gcd n 2`. -/
theorem natCard_tateH1_neg_zmod (n : ℕ) [NeZero n] :
    Nat.card (tateH1 (AddEquiv.neg (ZMod n))) = Nat.gcd n 2 := by
  rw [← natCard_tateH0_eq_natCard_tateH1 (isInvolution_neg (ZMod n)), natCard_tateH0_neg_zmod]

end ZModNegation

/-! ### 2. Number-Field Archimedean Euler–Poincaré Ratio and Signature Cancellation -/

section ArchimedeanEulerRatio

/-- An archimedean Galois action on an abelian group `M` over a field `F` assigns an additive
involution `σ w : M ≃+ M` to each infinite place `w` of `F` that acts trivially whenever `w` is
complex. -/
@[expose] def IsArchimedeanAction (F : Type*) [Field F] {M : Type*} [AddCommGroup M]
    (σ : InfinitePlace F → (M ≃+ M)) : Prop :=
  (∀ w : InfinitePlace F, ∀ m : M, σ w (σ w m) = m) ∧
    (∀ w : InfinitePlace F, w.IsComplex → σ w = AddEquiv.refl M)

/-- Every local factor of an archimedean action is an involution. -/
theorem IsArchimedeanAction.isInvolution {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    {σ : InfinitePlace F → (M ≃+ M)} (hσ : IsArchimedeanAction F σ) (w : InfinitePlace F) :
    IsInvolution (σ w) :=
  hσ.1 w

/-- Every complex-place factor of an archimedean action equals `AddEquiv.refl M`. -/
theorem IsArchimedeanAction.eq_refl_of_isComplex {F : Type*} [Field F] {M : Type*}
    [AddCommGroup M] {σ : InfinitePlace F → (M ≃+ M)} (hσ : IsArchimedeanAction F σ)
    {w : InfinitePlace F} (hw : w.IsComplex) : σ w = AddEquiv.refl M :=
  hσ.2 w hw

/-- Constant identity action producer for `IsArchimedeanAction`. -/
theorem isArchimedeanAction_refl (F : Type*) [Field F] (M : Type*) [AddCommGroup M] :
    IsArchimedeanAction F (fun _ ↦ AddEquiv.refl M) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- On a totally real number field (`nrComplexPlaces F = 0`), every family of involutions defines
an archimedean action. -/
theorem isArchimedeanAction_of_nrComplexPlaces_eq_zero {F : Type*} [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] {σ : InfinitePlace F → (M ≃+ M)}
    (hcplx : InfinitePlace.nrComplexPlaces F = 0)
    (hinv : ∀ w : InfinitePlace F, IsInvolution (σ w)) :
    IsArchimedeanAction F σ := by
  refine ⟨hinv, fun w hw ↦ ?_⟩
  have hne : Nonempty {v : InfinitePlace F // v.IsComplex} := ⟨⟨w, hw⟩⟩
  have hpos : 0 < InfinitePlace.nrComplexPlaces F := Fintype.card_pos
  omega

/-- Product `∏ w : InfinitePlace F, Nat.card (involutionFixed (σ w))` of fixed-point cardinalities
across all archimedean places of a number field `F`. -/
@[expose] noncomputable def archimedeanFixedProd (F : Type*) [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] (σ : InfinitePlace F → (M ≃+ M)) : ℕ :=
  ∏ w : InfinitePlace F, Nat.card (involutionFixed (σ w))

/-- Global archimedean Euler–Poincaré ratio
`(archimedeanFixedProd F σ : ℚ) / (Nat.card M : ℚ) ^ Module.finrank ℚ F` governing Tate's global
Euler characteristic formula. -/
@[expose] noncomputable def tateArchimedeanEulerRatio (F : Type*) [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] (σ : InfinitePlace F → (M ≃+ M)) : ℚ :=
  (archimedeanFixedProd F σ : ℚ) / ((Nat.card M : ℚ) ^ Module.finrank ℚ F)

private lemma card_filter_isReal_eq (F : Type*) [Field F] [NumberField F] :
    (Finset.univ.filter (InfinitePlace.IsReal (K := F))).card =
      InfinitePlace.nrRealPlaces F := by
  exact (Fintype.card_subtype (InfinitePlace.IsReal (K := F))).symm

private lemma filter_not_isReal_eq_isComplex (F : Type*) [Field F] [NumberField F] :
    Finset.univ.filter (fun w : InfinitePlace F ↦ ¬w.IsReal) =
      Finset.univ.filter (InfinitePlace.IsComplex (K := F)) := by
  ext w
  simp [InfinitePlace.not_isReal_iff_isComplex]

private lemma card_filter_isComplex_eq (F : Type*) [Field F] [NumberField F] :
    (Finset.univ.filter (InfinitePlace.IsComplex (K := F))).card =
      InfinitePlace.nrComplexPlaces F := by
  exact (Fintype.card_subtype (InfinitePlace.IsComplex (K := F))).symm

/-- Archimedean fixed-point product decomposition: complex places contribute
`(Nat.card M) ^ nrComplexPlaces F`, isolating the real-place fixed-point product. -/
theorem archimedeanFixedProd_eq_realProd_mul (F : Type*) [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] {σ : InfinitePlace F → (M ≃+ M)}
    (hσ : IsArchimedeanAction F σ) :
    archimedeanFixedProd F σ =
      (∏ w ∈ Finset.univ.filter InfinitePlace.IsReal,
        Nat.card (involutionFixed (σ w))) *
        (Nat.card M) ^ InfinitePlace.nrComplexPlaces F := by
  unfold archimedeanFixedProd
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (InfinitePlace.IsReal (K := F)),
    filter_not_isReal_eq_isComplex]
  congr 1
  have hcplx : ∀ w ∈ Finset.univ.filter (InfinitePlace.IsComplex (K := F)),
      Nat.card (involutionFixed (σ w)) = Nat.card M := by
    intro w hw
    rw [hσ.eq_refl_of_isComplex (Finset.mem_filter.mp hw).2, natCard_involutionFixed_refl]
  rw [Finset.prod_congr rfl hcplx, Finset.prod_const, card_filter_isComplex_eq]

/-- Signature cancellation theorem for Tate's archimedean Euler–Poincaré ratio: canceling
`(Nat.card M) ^ nrComplexPlaces F` against the degree formula
`Module.finrank ℚ F = nrRealPlaces F + 2 * nrComplexPlaces F` reduces the denominator exponent from
`[F : ℚ]` to `Fintype.card (InfinitePlace F)`. -/
theorem tateArchimedeanEulerRatio_eq_realProd_div (F : Type*) [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] [Finite M] {σ : InfinitePlace F → (M ≃+ M)}
    (hσ : IsArchimedeanAction F σ) :
    tateArchimedeanEulerRatio F σ =
      (∏ w ∈ Finset.univ.filter InfinitePlace.IsReal,
        (Nat.card (involutionFixed (σ w)) : ℚ)) /
        ((Nat.card M : ℚ) ^ Fintype.card (InfinitePlace F)) := by
  unfold tateArchimedeanEulerRatio
  rw [archimedeanFixedProd_eq_realProd_mul F hσ, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  have hrank : Module.finrank ℚ F =
      Fintype.card (InfinitePlace F) + InfinitePlace.nrComplexPlaces F := by
    have hdeg := (InfinitePlace.card_add_two_mul_card_eq_rank F).symm
    have hcard := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
    omega
  rw [hrank, pow_add]
  have hM_pos : 0 < Nat.card M := Nat.card_pos
  have hpow_ne : ((Nat.card M : ℚ) ^ InfinitePlace.nrComplexPlaces F) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM_pos))
  exact mul_div_mul_right _ _ hpow_ne

/-- On a totally imaginary number field (`nrRealPlaces F = 0`), `tateArchimedeanEulerRatio F σ`
equals `((Nat.card M : ℚ) ^ nrComplexPlaces F)⁻¹`, independently of the archimedean action `σ`. -/
theorem tateArchimedeanEulerRatio_of_nrRealPlaces_eq_zero (F : Type*) [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] [Finite M] {σ : InfinitePlace F → (M ≃+ M)}
    (hσ : IsArchimedeanAction F σ) (hreal : InfinitePlace.nrRealPlaces F = 0) :
    tateArchimedeanEulerRatio F σ =
      ((Nat.card M : ℚ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ := by
  rw [tateArchimedeanEulerRatio_eq_realProd_div F hσ]
  have hemp : Finset.univ.filter (InfinitePlace.IsReal (K := F)) = ∅ := by
    rw [← Finset.card_eq_zero, card_filter_isReal_eq, hreal]
  have hcard : Fintype.card (InfinitePlace F) = InfinitePlace.nrComplexPlaces F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hreal, zero_add]
  rw [hemp, Finset.prod_empty, hcard, one_div]

/-- Any two archimedean actions on `M` over a totally imaginary field `F` have identical
archimedean Euler–Poincaré ratios. -/
theorem tateArchimedeanEulerRatio_eq_of_nrRealPlaces_eq_zero (F : Type*) [Field F]
    [NumberField F] {M : Type*} [AddCommGroup M] [Finite M]
    {σ₁ σ₂ : InfinitePlace F → (M ≃+ M)} (hσ₁ : IsArchimedeanAction F σ₁)
    (hσ₂ : IsArchimedeanAction F σ₂) (hreal : InfinitePlace.nrRealPlaces F = 0) :
    tateArchimedeanEulerRatio F σ₁ = tateArchimedeanEulerRatio F σ₂ := by
  rw [tateArchimedeanEulerRatio_of_nrRealPlaces_eq_zero F hσ₁ hreal,
    tateArchimedeanEulerRatio_of_nrRealPlaces_eq_zero F hσ₂ hreal]

/-- If `F` contains a primitive `k`-th root of unity with `2 < k`, then `F` has no real places and
its archimedean Euler–Poincaré ratio is `((Nat.card M : ℚ) ^ nrComplexPlaces F)⁻¹`. -/
theorem tateArchimedeanEulerRatio_of_isPrimitiveRoot {F : Type*} [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] [Finite M] {σ : InfinitePlace F → (M ≃+ M)}
    (hσ : IsArchimedeanAction F σ) {ζ : F} {k : ℕ} (hk : 2 < k) (hζ : IsPrimitiveRoot ζ k) :
    tateArchimedeanEulerRatio F σ =
      ((Nat.card M : ℚ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ :=
  tateArchimedeanEulerRatio_of_nrRealPlaces_eq_zero F hσ
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hk hζ)

/-- For the trivial archimedean action `fun _ ↦ AddEquiv.refl M`, the fixed-point product equals
`(Nat.card M) ^ Fintype.card (InfinitePlace F)`. -/
theorem archimedeanFixedProd_refl (F : Type*) [Field F] [NumberField F]
    (M : Type*) [AddCommGroup M] :
    archimedeanFixedProd F (fun _ ↦ AddEquiv.refl M) =
      (Nat.card M) ^ Fintype.card (InfinitePlace F) := by
  unfold archimedeanFixedProd
  simp [Finset.card_univ]

/-- For the trivial archimedean action `fun _ ↦ AddEquiv.refl M`, the global archimedean
Euler–Poincaré ratio equals `((Nat.card M : ℚ) ^ nrComplexPlaces F)⁻¹`. -/
theorem tateArchimedeanEulerRatio_refl (F : Type*) [Field F] [NumberField F]
    (M : Type*) [AddCommGroup M] [Finite M] :
    tateArchimedeanEulerRatio F (fun _ ↦ AddEquiv.refl M) =
      ((Nat.card M : ℚ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ := by
  rw [tateArchimedeanEulerRatio_eq_realProd_div F (isArchimedeanAction_refl F M)]
  simp only [natCard_involutionFixed_refl, Finset.prod_const]
  rw [card_filter_isReal_eq, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F, pow_add]
  have hM_pos : 0 < Nat.card M := Nat.card_pos
  have hpow_ne : ((Nat.card M : ℚ) ^ InfinitePlace.nrRealPlaces F) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM_pos))
  have hdiv : ((Nat.card M : ℚ) ^ InfinitePlace.nrRealPlaces F) /
      (((Nat.card M : ℚ) ^ InfinitePlace.nrRealPlaces F) *
        ((Nat.card M : ℚ) ^ InfinitePlace.nrComplexPlaces F)) =
      1 / ((Nat.card M : ℚ) ^ InfinitePlace.nrComplexPlaces F) := by
    rw [← div_div, div_self hpow_ne]
  rw [hdiv, one_div]

/-- The trivial-action Euler–Poincaré ratio equals `1` if and only if `F` is totally real
(`nrComplexPlaces F = 0`) or `M` is subsingleton. -/
theorem tateArchimedeanEulerRatio_refl_eq_one_iff (F : Type*) [Field F] [NumberField F]
    (M : Type*) [AddCommGroup M] [Finite M] :
    tateArchimedeanEulerRatio F (fun _ ↦ AddEquiv.refl M) = 1 ↔
      InfinitePlace.nrComplexPlaces F = 0 ∨ Subsingleton M := by
  rw [tateArchimedeanEulerRatio_refl, inv_eq_one, ← Nat.cast_pow, Nat.cast_eq_one,
    Nat.pow_eq_one]
  constructor
  · rintro (hcard | hcplx)
    · exact Or.inr (Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard))
    · exact Or.inl hcplx
  · rintro (hcplx | hsub)
    · exact Or.inr hcplx
    · exact Or.inl Nat.card_unique

/-- Canonical cyclotomic `μ_n`-conjugation archimedean action on `ZMod n`: acts by negation `-id`
at every real place of `F` and by `+id` at every complex place of `F`. -/
@[expose] noncomputable def muNArchimedeanAction (F : Type*) [Field F] (n : ℕ)
    (w : InfinitePlace F) : ZMod n ≃+ ZMod n :=
  if w.IsReal then AddEquiv.neg (ZMod n) else AddEquiv.refl (ZMod n)

@[simp]
theorem muNArchimedeanAction_of_isReal {F : Type*} [Field F] (n : ℕ) {w : InfinitePlace F}
    (hw : w.IsReal) : muNArchimedeanAction F n w = AddEquiv.neg (ZMod n) := by
  unfold muNArchimedeanAction
  exact ite_eq_left hw

@[simp]
theorem muNArchimedeanAction_of_isComplex {F : Type*} [Field F] (n : ℕ) {w : InfinitePlace F}
    (hw : w.IsComplex) : muNArchimedeanAction F n w = AddEquiv.refl (ZMod n) := by
  unfold muNArchimedeanAction
  exact ite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)

/-- The `μ_n`-conjugation family `muNArchimedeanAction F n` is a valid archimedean action. -/
theorem isArchimedeanAction_muN (F : Type*) [Field F] (n : ℕ) :
    IsArchimedeanAction F (muNArchimedeanAction F n) := by
  refine ⟨fun w m ↦ ?_, fun w hw ↦ muNArchimedeanAction_of_isComplex n hw⟩
  rcases InfinitePlace.isReal_or_isComplex w with hreal | hcplx
  · rw [muNArchimedeanAction_of_isReal n hreal]
    exact neg_neg m
  · rw [muNArchimedeanAction_of_isComplex n hcplx]
    rfl

/-- Explicit evaluation of `archimedeanFixedProd` for the `μ_n`-conjugation action (`n ≠ 0`). -/
theorem archimedeanFixedProd_muN (F : Type*) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    archimedeanFixedProd F (muNArchimedeanAction F n) =
      (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F *
        n ^ InfinitePlace.nrComplexPlaces F := by
  rw [archimedeanFixedProd_eq_realProd_mul F (isArchimedeanAction_muN F n), Nat.card_zmod]
  congr 1
  have hreal : ∀ w ∈ Finset.univ.filter (InfinitePlace.IsReal (K := F)),
      Nat.card (involutionFixed (muNArchimedeanAction F n w)) = Nat.gcd n 2 := by
    intro w hw
    rw [muNArchimedeanAction_of_isReal n (Finset.mem_filter.mp hw).2,
      natCard_involutionFixed_neg_zmod]
  rw [Finset.prod_congr rfl hreal, Finset.prod_const, card_filter_isReal_eq]

/-- Explicit evaluation of `tateArchimedeanEulerRatio` for the `μ_n`-conjugation action
(`n ≠ 0`). -/
theorem tateArchimedeanEulerRatio_muN (F : Type*) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] :
    tateArchimedeanEulerRatio F (muNArchimedeanAction F n) =
      ((Nat.gcd n 2 : ℚ) ^ InfinitePlace.nrRealPlaces F) /
        ((n : ℚ) ^ Fintype.card (InfinitePlace F)) := by
  rw [tateArchimedeanEulerRatio_eq_realProd_div F (isArchimedeanAction_muN F n), Nat.card_zmod]
  congr 1
  have hreal : ∀ w ∈ Finset.univ.filter (InfinitePlace.IsReal (K := F)),
      (Nat.card (involutionFixed (muNArchimedeanAction F n w)) : ℚ) = (Nat.gcd n 2 : ℚ) := by
    intro w hw
    rw [muNArchimedeanAction_of_isReal n (Finset.mem_filter.mp hw).2,
      natCard_involutionFixed_neg_zmod]
  rw [Finset.prod_congr rfl hreal, Finset.prod_const, card_filter_isReal_eq]

end ArchimedeanEulerRatio

/-! ### 3. Prime-Field Dimension Signature Defect Formula -/

section PrimeFieldDefect

private lemma sum_sub_of_le {α : Type*} (s : Finset α) (d : ℕ) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≤ d) :
    (∑ x ∈ s, f x) ≤ s.card * d ∧ (∑ x ∈ s, (d - f x)) = s.card * d - ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≤ d := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x ≤ d := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    obtain ⟨hle_s, hsum_s⟩ := ih hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_one_mul, hsum_s]
    omega

/-- Additive `𝔽_p`-dimension signature defect formula: for `[Fact p.Prime]`, a finite-dimensional
`ZMod p`-vector space `M`, and `ZMod p`-linear automorphisms `σ w` that act trivially at every
complex place `w` of `F`, the global archimedean dimension defect splits into the sum of real-place
codimensions plus `nrComplexPlaces F * finrank (ZMod p) M`. -/
theorem finrank_archimedean_defect_eq (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    [FiniteDimensional (ZMod p) M] (σ : InfinitePlace F → (M ≃ₗ[ZMod p] M))
    (hcplx : ∀ w : InfinitePlace F, w.IsComplex → σ w = LinearEquiv.refl (ZMod p) M) :
    Module.finrank ℚ F * Module.finrank (ZMod p) M -
        ∑ w : InfinitePlace F,
          Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id)) =
      (∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
          (Module.finrank (ZMod p) M -
            Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id)))) +
        InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M := by
  set d : ℕ := Module.finrank (ZMod p) M
  set k : InfinitePlace F → ℕ :=
    fun w ↦ Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))
  have hk_le : ∀ w : InfinitePlace F, k w ≤ d :=
    fun w ↦ Submodule.finrank_le (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))
  have hsplit : (∑ w : InfinitePlace F, k w) =
      (∑ w ∈ Finset.univ.filter InfinitePlace.IsReal, k w) +
        (∑ w ∈ Finset.univ.filter InfinitePlace.IsComplex, k w) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (InfinitePlace.IsReal (K := F)),
      filter_not_isReal_eq_isComplex]
  have hcplx_sum : (∑ w ∈ Finset.univ.filter InfinitePlace.IsComplex, k w) =
      InfinitePlace.nrComplexPlaces F * d := by
    have hval : ∀ w ∈ Finset.univ.filter (InfinitePlace.IsComplex (K := F)), k w = d := by
      intro w hw
      have hsw : σ w = LinearEquiv.refl (ZMod p) M := hcplx w (Finset.mem_filter.mp hw).2
      change Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id)) = d
      rw [hsw]
      have hzero : (LinearEquiv.refl (ZMod p) M).toLinearMap - LinearMap.id = 0 :=
        sub_self LinearMap.id
      rw [hzero, LinearMap.ker_zero, finrank_top]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, card_filter_isComplex_eq, smul_eq_mul]
  obtain ⟨hreal_le, hreal_sub⟩ := sum_sub_of_le
    (Finset.univ.filter (InfinitePlace.IsReal (K := F))) d k (fun w _ ↦ hk_le w)
  rw [card_filter_isReal_eq] at hreal_le hreal_sub
  have hdeg : Module.finrank ℚ F * d =
      InfinitePlace.nrRealPlaces F * d + 2 * (InfinitePlace.nrComplexPlaces F * d) := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank F, add_mul, mul_assoc]
  rw [hdeg, hsplit, hcplx_sum, hreal_sub]
  omega

/-- The kernel of `(σ w).toLinearMap - LinearMap.id` has cardinality `p ^ finrank` and agrees in
cardinality with `involutionFixed (σ w).toAddEquiv`. -/
theorem natCard_involutionFixed_toAddEquiv_eq_pow_finrank (p : ℕ) [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [FiniteDimensional (ZMod p) M]
    (τ : M ≃ₗ[ZMod p] M) :
    Nat.card (involutionFixed τ.toAddEquiv) =
      p ^ Module.finrank (ZMod p) (LinearMap.ker (τ.toLinearMap - LinearMap.id)) := by
  have heq : Nat.card (involutionFixed τ.toAddEquiv) =
      Nat.card (LinearMap.ker (τ.toLinearMap - LinearMap.id)) := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, ?_⟩
        invFun := fun y ↦ ⟨y.1, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      exact x.2
    · have hy := LinearMap.mem_ker.mp y.2
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hy
      exact hy
  rw [heq, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

end PrimeFieldDefect

/-! ### 4. Concrete Instantiation over `ℚ` and Sharpness Counterexample -/

section RationalInstantiation

/-- The rational number field `ℚ` has exactly `1` real infinite place. -/
theorem nrRealPlaces_rat : InfinitePlace.nrRealPlaces ℚ = 1 :=
  InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

/-- The rational number field `ℚ` has `0` complex infinite places. -/
theorem nrComplexPlaces_rat : InfinitePlace.nrComplexPlaces ℚ = 0 :=
  InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

/-- The rational number field `ℚ` has a single archimedean place in total. -/
theorem fintypeCard_infinitePlace_rat : Fintype.card (InfinitePlace ℚ) = 1 := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_rat,
    nrComplexPlaces_rat]

/-- Over `ℚ`, the trivial archimedean action on `ZMod 3` has Euler–Poincaré ratio `1`. -/
theorem tateArchimedeanEulerRatio_rat_refl_zmod3 :
    tateArchimedeanEulerRatio ℚ (fun _ ↦ AddEquiv.refl (ZMod 3)) = 1 := by
  rw [tateArchimedeanEulerRatio_refl, nrComplexPlaces_rat, pow_zero, inv_one]

/-- Over `ℚ`, the cyclotomic `μ₃`-conjugation action on `ZMod 3` has Euler–Poincaré ratio
`1 / 3`. -/
theorem tateArchimedeanEulerRatio_rat_muN_three :
    tateArchimedeanEulerRatio ℚ (muNArchimedeanAction ℚ 3) = 1 / 3 := by
  rw [tateArchimedeanEulerRatio_muN, nrRealPlaces_rat, fintypeCard_infinitePlace_rat, pow_one,
    pow_one]
  have hgcd : Nat.gcd 3 2 = 1 := by decide
  rw [hgcd, Nat.cast_one, Nat.cast_ofNat]

/-- Sharpness counterexample over `ℚ`: trivializing the real-place Galois action on `ZMod 3`
changes Tate's archimedean Euler–Poincaré ratio from `1 / 3` to `1`, falsifying the global Euler
characteristic formula if real-place conjugation is omitted. -/
theorem tateArchimedeanEulerRatio_rat_muN_three_ne_refl :
    tateArchimedeanEulerRatio ℚ (muNArchimedeanAction ℚ 3) ≠
      tateArchimedeanEulerRatio ℚ (fun _ ↦ AddEquiv.refl (ZMod 3)) := by
  rw [tateArchimedeanEulerRatio_rat_muN_three, tateArchimedeanEulerRatio_rat_refl_zmod3]
  norm_num

end RationalInstantiation

end PaperLib.GaloisCohomology.ArchimedeanSignature
