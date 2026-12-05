/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.AffineMonoid.Gordan
public import PaperLib.RingTheory.ReesAlgebra.IntersectionAlgebra.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Monomial Intersection Algebras, Exponent Submonoids, and Real Cones

For a commutative semiring `k` and exponent tuples `a, b : Fin n → ℕ`, this module develops the
monomial theory of the intersection algebra
`ℬ_R(I, J) = PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b)`
of two principal monomial ideals `I = (x ^ a)` and `J = (x ^ b)` in `R = MvPolynomial (Fin n) k`.

We characterize powers of principal monomial ideals without cancellation or domain hypotheses,
define the exponent submonoid `monomialIntersectionSubmonoid a b ≤ (Fin (n + 2) → ℤ)`, prove
pointedness, finite generation via Diophantine Gordan's lemma (`AddMonoidHom.fg_nonnegSubmonoid`),
affine permanence, full-rank lattice generation, and positive-multiple saturation (normality),
identify its real conical hull with the polyhedral cone `monomialIntersectionRealCone a b`, and
construct the canonical monoid-algebra isomorphism `finMonomialIntersectionAlgEquiv`.

## Main declarations

* `PaperLib.MvPolynomial.finMonomialIdeal`, `PaperLib.MvPolynomial.finMonomialIdeal_def`,
  `PaperLib.MvPolynomial.mem_finMonomialIdeal_pow_iff`,
  `PaperLib.MvPolynomial.mem_finMonomialIdeal_pow_iff_support`,
  `PaperLib.MvPolynomial.monomial_mem_finMonomialIdeal_pow_of_le`,
  `PaperLib.MvPolynomial.monomial_mem_finMonomialIdeal_pow_iff`,
  `PaperLib.MvPolynomial.monomial_mem_finMonomialIdeal_pow_iff'`,
  `PaperLib.MvPolynomial.mem_finMonomialIntersectionAlgebra_iff`.
* `PaperLib.MvPolynomial.monomialIntersectionSubmonoid`,
  `PaperLib.MvPolynomial.monomialIntersectionSubmonoid_def`,
  `PaperLib.MvPolynomial.mem_monomialIntersectionSubmonoid_iff`,
  `PaperLib.MvPolynomial.coord_nonneg_of_mem_monomialIntersectionSubmonoid`,
  `PaperLib.MvPolynomial.subsingleton_addUnits_monomialIntersectionSubmonoid`,
  `PaperLib.MvPolynomial.fg_monomialIntersectionSubmonoid`,
  `PaperLib.MvPolynomial.instAddMonoidFGMonomialIntersectionSubmonoid`,
  `PaperLib.MvPolynomial.instIsAffineAddMonoidMonomialIntersectionSubmonoid`,
  `PaperLib.MvPolynomial.isFullRank_monomialIntersectionSubmonoid`,
  `PaperLib.MvPolynomial.closure_monomialIntersectionSubmonoid_eq_top`,
  `PaperLib.MvPolynomial.nsmulSaturated_monomialIntersectionSubmonoid`.
* `PaperLib.MvPolynomial.monomialIntersectionRealCone`,
  `PaperLib.MvPolynomial.monomialIntersectionRealCone_def`,
  `PaperLib.MvPolynomial.mem_monomialIntersectionRealCone_iff`,
  `PaperLib.MvPolynomial.coord_nonneg_of_mem_monomialIntersectionRealCone`,
  `PaperLib.MvPolynomial.hull_monomialIntersectionSubmonoid_eq_realCone`,
  `PaperLib.MvPolynomial.mem_monomialIntersectionSubmonoid_iff_mem_realCone`,
  `PaperLib.MvPolynomial.mem_monomialIntersectionSubmonoid_iff_mem_hull`.
* `PaperLib.MvPolynomial.monomialIntersectionVec`,
  `PaperLib.MvPolynomial.finMonomialIntersectionAlgEquiv`,
  `PaperLib.MvPolynomial.finMonomialIntersectionAlgEquiv_def`,
  `PaperLib.MvPolynomial.finMonomialIntersectionAlgEquiv_coeff`,
  `PaperLib.MvPolynomial.finMonomialIntersectionAlgEquiv_single`,
  `PaperLib.MvPolynomial.finMonomialIntersectionAlgEquiv_symm_single`,
  `PaperLib.MvPolynomial.finMonomialIntersectionAlgEquiv_apply_zero`,
  `PaperLib.MvPolynomial.mem_map_finMonomialIntersectionAlgEquiv_homogeneousIdeal_iff`.

## References

* Ezra Miller and Bernd Sturmfels, *Combinatorial Commutative Algebra*, Springer (2005),
  DOI: 10.1007/b138602.
* Winfried Bruns and Joseph Gubeladze, *Polytopes, Rings, and K-Theory*, Springer (2009),
  DOI: 10.1007/b105283.
* David A. Cox, John B. Little, and Henry K. Schenck, *Toric Varieties*,
  American Mathematical Society (2011), DOI: 10.1090/gsm/124.
* William Fulton, *Introduction to Toric Varieties (AM-131)*, Princeton University Press (1993),
  DOI: 10.1515/9781400882526.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Auxiliary coordinate indexing helpers on `Fin (n + 2)` -/

private lemma fin_addTwo_cases {n : ℕ} (j : Fin (n + 2)) :
    j = 0 ∨ j = 1 ∨ ∃ i : Fin n, j = Fin.addNat i 2 := by
  rcases j with ⟨val, hval⟩
  match val with
  | 0 => exact Or.inl (Fin.ext rfl)
  | 1 => exact Or.inr (Or.inl (Fin.ext rfl))
  | k + 2 => exact Or.inr (Or.inr ⟨⟨k, by omega⟩, Fin.ext rfl⟩)

private def vecAddTwo {α : Type*} {n : ℕ} (x y : α) (z : Fin n → α) : Fin (n + 2) → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨k + 2, hk⟩ => z ⟨k, by omega⟩

private lemma vecAddTwo_zero {α : Type*} {n : ℕ} (x y : α) (z : Fin n → α) :
    vecAddTwo x y z 0 = x := rfl

private lemma vecAddTwo_one {α : Type*} {n : ℕ} (x y : α) (z : Fin n → α) :
    vecAddTwo x y z 1 = y := rfl

private lemma vecAddTwo_addNat {α : Type*} {n : ℕ} (x y : α) (z : Fin n → α) (i : Fin n) :
    vecAddTwo x y z (Fin.addNat i 2) = z i := by rcases i with ⟨k, hk⟩; rfl

private lemma addMonoidAlgebra_coeff_finsetSum {ι R M : Type*} [Semiring R]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-! ### Principal monomial ideals -/

section PrincipalMonomialIdeal

variable {k : Type*} [CommSemiring k] {n : ℕ}

variable (k) in
/-- The principal monomial ideal `(x ^ a)` of `MvPolynomial (Fin n) k` generated by the monic
monomial with exponent tuple `a : Fin n → ℕ`. -/
noncomputable def finMonomialIdeal (a : Fin n → ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span {monomial (Finsupp.equivFunOnFinite.symm a) (1 : k)}

/-- Definitional span equation for `PaperLib.MvPolynomial.finMonomialIdeal`. -/
theorem finMonomialIdeal_def (a : Fin n → ℕ) :
    finMonomialIdeal k a =
      Ideal.span {monomial (Finsupp.equivFunOnFinite.symm a) (1 : k)} := (rfl)

/-- Power membership criterion for a principal monomial ideal: `f ∈ (x ^ a) ^ r` if and only if
every nonzero monomial exponent `d` of `f` satisfies `a i * r ≤ d i` for all `i : Fin n`. -/
@[grind =]
theorem mem_finMonomialIdeal_pow_iff {a : Fin n → ℕ} {r : ℕ} {f : MvPolynomial (Fin n) k} :
    f ∈ (finMonomialIdeal k a) ^ r ↔
      ∀ d : Fin n →₀ ℕ, f.coeff d ≠ 0 → ∀ i : Fin n, a i * r ≤ d i := by
  classical
  let s : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  have hpow : (finMonomialIdeal k a) ^ r = Ideal.span {monomial (r • s) (1 : k)} := by
    rw [finMonomialIdeal_def, Ideal.span_singleton_pow, monomial_pow, one_pow]
  rw [hpow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ d hne i
    have hle : r • s ≤ d := by
      by_contra hnot; apply hne; rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne1 : r • s ≠ x.1 := fun h ↦ hnot (h ▸ (Finset.mem_antidiagonal.mp hx) ▸ le_self_add)
      simp [coeff_monomial, hne1]
    simpa [s, smul_eq_mul, mul_comm] using hle i
  · intro h
    refine ⟨∑ d ∈ f.support, monomial (d - r • s) (f.coeff d), ?_⟩
    rw [Finset.mul_sum]; conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hle : r • s ≤ d := fun i ↦ by
      simpa [s, smul_eq_mul, mul_comm] using h d (mem_support_iff.mp hd) i
    rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]

/-- Support-form power membership criterion for `finMonomialIdeal k a`. -/
theorem mem_finMonomialIdeal_pow_iff_support {a : Fin n → ℕ} {r : ℕ}
    {f : MvPolynomial (Fin n) k} :
    f ∈ (finMonomialIdeal k a) ^ r ↔ ∀ d ∈ f.support, ∀ i : Fin n, a i * r ≤ d i := by
  rw [mem_finMonomialIdeal_pow_iff]
  exact ⟨fun h d hd ↦ h d (mem_support_iff.mp hd), fun h d hd ↦ h d (mem_support_iff.mpr hd)⟩

/-- A monomial `monomial d c` lies in `(finMonomialIdeal k a) ^ r` whenever `a i * r ≤ d i` for
all `i : Fin n`. -/
theorem monomial_mem_finMonomialIdeal_pow_of_le {a : Fin n → ℕ} {r : ℕ} {d : Fin n →₀ ℕ}
    (c : k) (h : ∀ i : Fin n, a i * r ≤ d i) :
    monomial d c ∈ (finMonomialIdeal k a) ^ r := by
  classical
  rw [mem_finMonomialIdeal_pow_iff]; intro e he
  by_cases hde : d = e
  · subst hde; exact h
  · simp [coeff_monomial, hde] at he

/-- A nonzero monomial `monomial d c` (`c ≠ 0`) lies in `(finMonomialIdeal k a) ^ r` iff
`a i * r ≤ d i` for all `i : Fin n`. -/
@[grind =]
theorem monomial_mem_finMonomialIdeal_pow_iff {a : Fin n → ℕ} {r : ℕ} {d : Fin n →₀ ℕ} {c : k}
    (hc : c ≠ 0) :
    monomial d c ∈ (finMonomialIdeal k a) ^ r ↔ ∀ i : Fin n, a i * r ≤ d i := by
  classical
  exact ⟨fun h i ↦ mem_finMonomialIdeal_pow_iff.mp h d (by simpa [coeff_monomial] using hc) i,
    monomial_mem_finMonomialIdeal_pow_of_le c⟩

/-- Unconditional monomial membership criterion for `(finMonomialIdeal k a) ^ r`. -/
theorem monomial_mem_finMonomialIdeal_pow_iff' {a : Fin n → ℕ} {r : ℕ} {d : Fin n →₀ ℕ} {c : k} :
    monomial d c ∈ (finMonomialIdeal k a) ^ r ↔ c = 0 ∨ ∀ i : Fin n, a i * r ≤ d i := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp [hc, monomial_mem_finMonomialIdeal_pow_iff hc]

/-- Coefficientwise membership characterization for the intersection algebra of two principal
monomial ideals `finMonomialIdeal k a` and `finMonomialIdeal k b`. -/
theorem mem_finMonomialIntersectionAlgebra_iff {a b : Fin n → ℕ}
    {f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)} :
    f ∈ PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b) ↔
      ∀ (e : Fin 2 →₀ ℕ) (d : Fin n →₀ ℕ), (f.coeff e).coeff d ≠ 0 →
        ∀ i : Fin n, a i * e 0 ≤ d i ∧ b i * e 1 ≤ d i := by
  rw [PaperLib.Ideal.mem_intersectionAlgebra_iff]
  exact ⟨fun hf e d hd i ↦ ⟨mem_finMonomialIdeal_pow_iff.mp (hf e).1 d hd i,
      mem_finMonomialIdeal_pow_iff.mp (hf e).2 d hd i⟩,
    fun hf e ↦ ⟨mem_finMonomialIdeal_pow_iff.mpr fun d hd i ↦ (hf e d hd i).1,
      mem_finMonomialIdeal_pow_iff.mpr fun d hd i ↦ (hf e d hd i).2⟩⟩

end PrincipalMonomialIdeal

/-! ### Exponent submonoid `monomialIntersectionSubmonoid` -/

section ExponentSubmonoid

/-- The affine exponent submonoid `𝒮(a, b) ⊆ ℤ^{n+2}` associated to two principal monomial
ideals `(x ^ a)` and `(x ^ b)` in `k[x_1, ..., x_n]`, consisting of vectors
`(r, s, z_1, ..., z_n)` with `0 ≤ r`, `0 ≤ s`, `a_i r ≤ z_i`, and `b_i s ≤ z_i`. -/
def monomialIntersectionSubmonoid {n : ℕ} (a b : Fin n → ℕ) :
    AddSubmonoid (Fin (n + 2) → ℤ) where
  carrier := {w : Fin (n + 2) → ℤ |
    0 ≤ w 0 ∧ 0 ≤ w 1 ∧
      ∀ i : Fin n,
        (a i : ℤ) * w 0 ≤ w (Fin.addNat i 2) ∧ (b i : ℤ) * w 1 ≤ w (Fin.addNat i 2)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    refine ⟨add_nonneg hu.1 hv.1, add_nonneg hu.2.1 hv.2.1, fun i ↦ ?_⟩
    exact ⟨by simpa [Pi.add_apply, mul_add] using add_le_add (hu.2.2 i).1 (hv.2.2 i).1,
      by simpa [Pi.add_apply, mul_add] using add_le_add (hu.2.2 i).2 (hv.2.2 i).2⟩

/-- Carrier identity for `PaperLib.MvPolynomial.monomialIntersectionSubmonoid`. -/
theorem monomialIntersectionSubmonoid_def {n : ℕ} (a b : Fin n → ℕ) :
    (monomialIntersectionSubmonoid a b : Set (Fin (n + 2) → ℤ)) =
      {w : Fin (n + 2) → ℤ |
        0 ≤ w 0 ∧ 0 ≤ w 1 ∧
          ∀ i : Fin n,
            (a i : ℤ) * w 0 ≤ w (Fin.addNat i 2) ∧ (b i : ℤ) * w 1 ≤ w (Fin.addNat i 2)} := (rfl)

/-- Membership characterization for `PaperLib.MvPolynomial.monomialIntersectionSubmonoid`. -/
@[grind =]
theorem mem_monomialIntersectionSubmonoid_iff {n : ℕ} {a b : Fin n → ℕ}
    {w : Fin (n + 2) → ℤ} :
    w ∈ monomialIntersectionSubmonoid a b ↔
      0 ≤ w 0 ∧ 0 ≤ w 1 ∧
        ∀ i : Fin n,
          (a i : ℤ) * w 0 ≤ w (Fin.addNat i 2) ∧ (b i : ℤ) * w 1 ≤ w (Fin.addNat i 2) :=
  Iff.rfl

/-- Every coordinate of a vector in `monomialIntersectionSubmonoid a b` is nonnegative. -/
theorem coord_nonneg_of_mem_monomialIntersectionSubmonoid {n : ℕ} {a b : Fin n → ℕ}
    {w : Fin (n + 2) → ℤ} (hw : w ∈ monomialIntersectionSubmonoid a b) (j : Fin (n + 2)) :
    0 ≤ w j := by
  rcases fin_addTwo_cases j with rfl | rfl | ⟨i, rfl⟩
  · exact hw.1
  · exact hw.2.1
  · exact le_trans (mul_nonneg (Nat.cast_nonneg _) hw.1) (hw.2.2 i).1

/-- `monomialIntersectionSubmonoid a b` is pointed (`Subsingleton (AddUnits _)`). -/
theorem subsingleton_addUnits_monomialIntersectionSubmonoid {n : ℕ} (a b : Fin n → ℕ) :
    Subsingleton (AddUnits (monomialIntersectionSubmonoid a b)) := by
  rw [AddCommMonoid.subsingleton_addUnits_iff]; intro u v huv; ext j
  have hsum : u.1 j + v.1 j = 0 := by
    simpa only [AddSubmonoid.coe_add, ZeroMemClass.coe_zero, Pi.add_apply, Pi.zero_apply] using
      congrFun (congrArg Subtype.val huv) j
  have hu := coord_nonneg_of_mem_monomialIntersectionSubmonoid u.2 j
  have hv := coord_nonneg_of_mem_monomialIntersectionSubmonoid v.2 j
  change u.1 j = 0; omega

/-- Pointedness instance for `monomialIntersectionSubmonoid a b`. -/
instance instSubsingletonAddUnitsMonomialIntersectionSubmonoid {n : ℕ} (a b : Fin n → ℕ) :
    Subsingleton (AddUnits (monomialIntersectionSubmonoid a b)) :=
  subsingleton_addUnits_monomialIntersectionSubmonoid a b

private def definingForms {n : ℕ} (a b : Fin n → ℕ) :
    Fin 2 ⊕ Fin n ⊕ Fin n → ((Fin (n + 2) → ℤ) →+ ℤ)
  | Sum.inl 0 => Pi.evalAddMonoidHom (fun _ : Fin (n + 2) ↦ ℤ) 0
  | Sum.inl 1 => Pi.evalAddMonoidHom (fun _ : Fin (n + 2) ↦ ℤ) 1
  | Sum.inr (Sum.inl i) =>
    { toFun := fun w ↦ w (Fin.addNat i 2) - (a i : ℤ) * w 0
      map_zero' := by simp
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring }
  | Sum.inr (Sum.inr i) =>
    { toFun := fun w ↦ w (Fin.addNat i 2) - (b i : ℤ) * w 1
      map_zero' := by simp
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring }

private lemma monomialIntersectionSubmonoid_eq_nonnegSubmonoid {n : ℕ} (a b : Fin n → ℕ) :
    monomialIntersectionSubmonoid a b = AddMonoidHom.nonnegSubmonoid (definingForms a b) := by
  ext w
  simp only [mem_monomialIntersectionSubmonoid_iff, AddMonoidHom.mem_nonnegSubmonoid_iff]
  refine ⟨fun ⟨h0, h1, hi⟩ idx ↦ ?_, fun h ↦ ⟨h (Sum.inl 0), h (Sum.inl 1), fun i ↦
    ⟨sub_nonneg.mp (h (Sum.inr (Sum.inl i))), sub_nonneg.mp (h (Sum.inr (Sum.inr i)))⟩⟩⟩
  rcases idx with (j | (i | i))
  · fin_cases j
    · exact h0
    · exact h1
  · exact sub_nonneg.mpr (hi i).1
  · exact sub_nonneg.mpr (hi i).2

/-- By Diophantine Gordan's lemma (`AddMonoidHom.fg_nonnegSubmonoid`),
`monomialIntersectionSubmonoid a b` is finitely generated. -/
theorem fg_monomialIntersectionSubmonoid {n : ℕ} (a b : Fin n → ℕ) :
    (monomialIntersectionSubmonoid a b).FG := by
  rw [monomialIntersectionSubmonoid_eq_nonnegSubmonoid]
  exact AddMonoidHom.fg_nonnegSubmonoid (definingForms a b)

/-- Finite generation instance for `monomialIntersectionSubmonoid a b`. -/
instance instAddMonoidFGMonomialIntersectionSubmonoid {n : ℕ} (a b : Fin n → ℕ) :
    AddMonoid.FG (monomialIntersectionSubmonoid a b) :=
  (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (fg_monomialIntersectionSubmonoid a b)

/-- Affine additive monoid instance for `monomialIntersectionSubmonoid a b`. -/
instance instIsAffineAddMonoidMonomialIntersectionSubmonoid {n : ℕ} (a b : Fin n → ℕ) :
    IsAffineAddMonoid (monomialIntersectionSubmonoid a b) :=
  (fg_monomialIntersectionSubmonoid a b).isAffineAddMonoid

/-- Every lattice vector `w : Fin (n + 2) → ℤ` can be shifted into
`monomialIntersectionSubmonoid a b` by an element `s ∈ monomialIntersectionSubmonoid a b`. -/
theorem isFullRank_monomialIntersectionSubmonoid {n : ℕ} (a b : Fin n → ℕ)
    (w : Fin (n + 2) → ℤ) :
    ∃ s ∈ monomialIntersectionSubmonoid a b, w + s ∈ monomialIntersectionSubmonoid a b := by
  let s₀ : ℤ := max 0 (-w 0)
  let s₁ : ℤ := max 0 (-w 1)
  let s₂ : Fin n → ℤ := fun i ↦
    max (max ((a i : ℤ) * s₀) ((b i : ℤ) * s₁))
      (max ((a i : ℤ) * (w 0 + s₀) - w (Fin.addNat i 2))
        ((b i : ℤ) * (w 1 + s₁) - w (Fin.addNat i 2)))
  refine ⟨vecAddTwo s₀ s₁ s₂, ?_, ?_⟩
  · refine ⟨le_max_left _ _, le_max_left _ _, fun i ↦ ?_⟩
    rw [vecAddTwo_zero, vecAddTwo_one, vecAddTwo_addNat]
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  · refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [Pi.add_apply, vecAddTwo_zero]; have : -w 0 ≤ s₀ := le_max_right _ _; omega
    · rw [Pi.add_apply, vecAddTwo_one]; have : -w 1 ≤ s₁ := le_max_right _ _; omega
    · simp only [Pi.add_apply, vecAddTwo_zero, vecAddTwo_one, vecAddTwo_addNat]
      have h1 : (a i : ℤ) * (w 0 + s₀) - w (Fin.addNat i 2) ≤ s₂ i :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : (b i : ℤ) * (w 1 + s₁) - w (Fin.addNat i 2) ≤ s₂ i :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      exact ⟨by omega, by omega⟩

/-- `monomialIntersectionSubmonoid a b` generates the full ambient lattice `Fin (n + 2) → ℤ` as
an additive subgroup. -/
theorem closure_monomialIntersectionSubmonoid_eq_top {n : ℕ} (a b : Fin n → ℕ) :
    AddSubgroup.closure (monomialIntersectionSubmonoid a b : Set (Fin (n + 2) → ℤ)) = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_
  obtain ⟨s, hs, hws⟩ := isFullRank_monomialIntersectionSubmonoid a b w
  rw [show w = (w + s) - s from (add_sub_cancel_right w s).symm]
  exact sub_mem (AddSubgroup.subset_closure hws) (AddSubgroup.subset_closure hs)

/-- `monomialIntersectionSubmonoid a b` is saturated under positive natural multiples (normal). -/
theorem nsmulSaturated_monomialIntersectionSubmonoid {n : ℕ} (a b : Fin n → ℕ) :
    (monomialIntersectionSubmonoid a b).NSMulSaturated := by
  intro k u hu
  by_cases hk : k = 0
  · exact Or.inl hk
  · refine Or.inr ?_
    have hk0 : (0 : ℤ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    refine ⟨nonneg_of_mul_nonneg_right (by simpa [nsmul_eq_mul] using hu.1) hk0,
      nonneg_of_mul_nonneg_right (by simpa [nsmul_eq_mul] using hu.2.1) hk0, fun i ↦ ?_⟩
    have ha : (k : ℤ) * ((a i : ℤ) * u 0) ≤ (k : ℤ) * u (Fin.addNat i 2) := by
      have := (hu.2.2 i).1; simp only [Pi.smul_apply, nsmul_eq_mul] at this; linarith
    have hb : (k : ℤ) * ((b i : ℤ) * u 1) ≤ (k : ℤ) * u (Fin.addNat i 2) := by
      have := (hu.2.2 i).2; simp only [Pi.smul_apply, nsmul_eq_mul] at this; linarith
    exact ⟨le_of_mul_le_mul_left ha hk0, le_of_mul_le_mul_left hb hk0⟩

end ExponentSubmonoid

/-! ### Real polyhedral cone `monomialIntersectionRealCone` and conical hull -/

section RealCone

/-- The real polyhedral pointed cone `C(a, b) ⊆ ℝ^{n+2}` defined by the same homogeneous linear
inequalities as `monomialIntersectionSubmonoid a b`. -/
def monomialIntersectionRealCone {n : ℕ} (a b : Fin n → ℕ) :
    PointedCone ℝ (Fin (n + 2) → ℝ) where
  carrier := {v : Fin (n + 2) → ℝ |
    0 ≤ v 0 ∧ 0 ≤ v 1 ∧
      ∀ i : Fin n,
        (a i : ℝ) * v 0 ≤ v (Fin.addNat i 2) ∧ (b i : ℝ) * v 1 ≤ v (Fin.addNat i 2)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    refine ⟨add_nonneg hu.1 hv.1, add_nonneg hu.2.1 hv.2.1, fun i ↦ ?_⟩
    exact ⟨by simpa [Pi.add_apply, mul_add] using add_le_add (hu.2.2 i).1 (hv.2.2 i).1,
      by simpa [Pi.add_apply, mul_add] using add_le_add (hu.2.2 i).2 (hv.2.2 i).2⟩
  smul_mem' c {v} hv := by
    have hc : 0 ≤ (c : ℝ) := c.2
    refine ⟨mul_nonneg hc hv.1, mul_nonneg hc hv.2.1, fun i ↦ ⟨?_, ?_⟩⟩
    · change (a i : ℝ) * ((c : ℝ) * v 0) ≤ (c : ℝ) * v (Fin.addNat i 2)
      calc (a i : ℝ) * ((c : ℝ) * v 0) = (c : ℝ) * ((a i : ℝ) * v 0) := by ring
        _ ≤ (c : ℝ) * v (Fin.addNat i 2) := mul_le_mul_of_nonneg_left (hv.2.2 i).1 hc
    · change (b i : ℝ) * ((c : ℝ) * v 1) ≤ (c : ℝ) * v (Fin.addNat i 2)
      calc (b i : ℝ) * ((c : ℝ) * v 1) = (c : ℝ) * ((b i : ℝ) * v 1) := by ring
        _ ≤ (c : ℝ) * v (Fin.addNat i 2) := mul_le_mul_of_nonneg_left (hv.2.2 i).2 hc

/-- Carrier identity for `PaperLib.MvPolynomial.monomialIntersectionRealCone`. -/
theorem monomialIntersectionRealCone_def {n : ℕ} (a b : Fin n → ℕ) :
    (monomialIntersectionRealCone a b : Set (Fin (n + 2) → ℝ)) =
      {v : Fin (n + 2) → ℝ |
        0 ≤ v 0 ∧ 0 ≤ v 1 ∧
          ∀ i : Fin n,
            (a i : ℝ) * v 0 ≤ v (Fin.addNat i 2) ∧ (b i : ℝ) * v 1 ≤ v (Fin.addNat i 2)} := (rfl)

/-- Membership characterization for `PaperLib.MvPolynomial.monomialIntersectionRealCone`. -/
@[grind =]
theorem mem_monomialIntersectionRealCone_iff {n : ℕ} {a b : Fin n → ℕ}
    {v : Fin (n + 2) → ℝ} :
    v ∈ monomialIntersectionRealCone a b ↔
      0 ≤ v 0 ∧ 0 ≤ v 1 ∧
        ∀ i : Fin n,
          (a i : ℝ) * v 0 ≤ v (Fin.addNat i 2) ∧ (b i : ℝ) * v 1 ≤ v (Fin.addNat i 2) :=
  Iff.rfl

/-- Every coordinate of a vector in `monomialIntersectionRealCone a b` is nonnegative. -/
theorem coord_nonneg_of_mem_monomialIntersectionRealCone {n : ℕ} {a b : Fin n → ℕ}
    {v : Fin (n + 2) → ℝ} (hv : v ∈ monomialIntersectionRealCone a b) (j : Fin (n + 2)) :
    0 ≤ v j := by
  rcases fin_addTwo_cases j with rfl | rfl | ⟨i, rfl⟩
  · exact hv.1
  · exact hv.2.1
  · exact le_trans (mul_nonneg (Nat.cast_nonneg _) hv.1) (hv.2.2 i).1

private def intVecToReal {n : ℕ} (u : Fin (n + 2) → ℤ) : Fin (n + 2) → ℝ := fun j ↦ (u j : ℝ)

private def liftZ {n : ℕ} (a b : Fin n → ℕ) (p q : ℕ) : Fin (n + 2) → ℤ :=
  vecAddTwo (p : ℤ) (q : ℤ) (fun i ↦ max ((a i : ℤ) * p) ((b i : ℤ) * q))

private def liftR {n : ℕ} (a b : Fin n → ℕ) (x y : ℝ) : Fin (n + 2) → ℝ :=
  vecAddTwo x y (fun i ↦ max ((a i : ℝ) * x) ((b i : ℝ) * y))

private lemma liftZ_mem {n : ℕ} (a b : Fin n → ℕ) (p q : ℕ) :
    liftZ a b p q ∈ monomialIntersectionSubmonoid a b := by
  refine ⟨Nat.cast_nonneg p, Nat.cast_nonneg q, fun i ↦ ?_⟩
  simp only [liftZ, vecAddTwo_zero, vecAddTwo_one, vecAddTwo_addNat]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private lemma intVecToReal_liftZ {n : ℕ} (a b : Fin n → ℕ) (p q : ℕ) :
    intVecToReal (liftZ a b p q) = liftR a b (p : ℝ) (q : ℝ) := by
  funext j
  rcases fin_addTwo_cases j with rfl | rfl | ⟨i, rfl⟩
  · simp [intVecToReal, liftZ, liftR, vecAddTwo_zero]
  · simp [intVecToReal, liftZ, liftR, vecAddTwo_one]
  · simp [intVecToReal, liftZ, liftR, vecAddTwo_addNat, Int.cast_max]

private lemma single_addNat_mem {n : ℕ} (a b : Fin n → ℕ) (i : Fin n) :
    Pi.single (Fin.addNat i 2) (1 : ℤ) ∈ monomialIntersectionSubmonoid a b := by
  have h0 : Fin.addNat i 2 ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
  have h1 : Fin.addNat i 2 ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this
  refine ⟨by simp [Pi.single_eq_of_ne h0.symm], by simp [Pi.single_eq_of_ne h1.symm], fun j ↦ ?_⟩
  simp only [Pi.single_eq_of_ne h0.symm, Pi.single_eq_of_ne h1.symm, mul_zero]
  by_cases hj : j = i
  · subst hj; simp
  · have hne : Fin.addNat j 2 ≠ Fin.addNat i 2 := fun h ↦
      hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    simp [Pi.single_eq_of_ne hne]

private lemma cross_mul_le {x y c d u v : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (h1 : c * x ≤ d * y) (h2 : u * y ≤ v * x) : c * u ≤ d * v :=
  le_of_mul_le_mul_right (by nlinarith) hx

private lemma exists_upper_bracket_ray {n : ℕ} (a b : Fin n → ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ∃ p₂ q₂ : ℕ, 0 < q₂ ∧ (p₂ : ℝ) * y ≤ (q₂ : ℝ) * x ∧
      (∀ i : Fin n, (b i : ℝ) * y ≤ (a i : ℝ) * x → (b i : ℝ) * q₂ ≤ (a i : ℝ) * p₂) ∧
      (∀ i : Fin n, (a i : ℝ) * x < (b i : ℝ) * y → (a i : ℝ) * p₂ ≤ (b i : ℝ) * q₂) := by
  classical
  let loPos := Finset.univ.filter fun i : Fin n ↦ (b i : ℝ) * y ≤ (a i : ℝ) * x ∧ 0 < b i
  by_cases hne : loPos.Nonempty
  · obtain ⟨i₂, hi₂, hmin⟩ :=
      Finset.exists_min_image loPos (fun i ↦ (a i : ℝ) / (b i : ℝ)) hne
    have hmem := (Finset.mem_filter.mp hi₂).2
    have hb₂ : (0 : ℝ) < b i₂ := Nat.cast_pos.mpr hmem.2
    have ha₂ : 0 < a i₂ := Nat.cast_pos.mp <|
      pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hb₂ hy) hmem.1) hx.le
    refine ⟨b i₂, a i₂, ha₂, hmem.1, fun i hi ↦ ?_,
      fun i hi ↦ cross_mul_le hx (Nat.cast_nonneg _) hb₂.le hi.le hmem.1⟩
    by_cases hbi : b i = 0
    · rw [hbi, Nat.cast_zero, zero_mul]; positivity
    · have hle := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, Nat.pos_of_ne_zero hbi⟩)
      rw [div_le_div_iff₀ hb₂ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hbi))] at hle; linarith
  · refine ⟨0, 1, Nat.one_pos, by simp [hx.le], fun i hi ↦ ?_, fun _ _ ↦ by simp⟩
    by_cases hbi : b i = 0
    · simp [hbi]
    · exact (hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, Nat.pos_of_ne_zero hbi⟩⟩).elim

private lemma exists_lower_bracket_ray {n : ℕ} (a b : Fin n → ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ∃ p₁ q₁ : ℕ, 0 < p₁ ∧ (q₁ : ℝ) * x < (p₁ : ℝ) * y ∧
      (∀ i : Fin n, (b i : ℝ) * y ≤ (a i : ℝ) * x → (b i : ℝ) * q₁ ≤ (a i : ℝ) * p₁) ∧
      (∀ i : Fin n, (a i : ℝ) * x < (b i : ℝ) * y → (a i : ℝ) * p₁ ≤ (b i : ℝ) * q₁) := by
  classical
  let hiPos := Finset.univ.filter fun i : Fin n ↦ (a i : ℝ) * x < (b i : ℝ) * y ∧ 0 < a i
  by_cases hne : hiPos.Nonempty
  · obtain ⟨i₁, hi₁, hmax⟩ :=
      Finset.exists_max_image hiPos (fun i ↦ (a i : ℝ) / (b i : ℝ)) hne
    have hmem := (Finset.mem_filter.mp hi₁).2
    have hb₁_pos : 0 < b i₁ := Nat.cast_pos.mp <| pos_of_mul_pos_left
      (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hx.le) hmem.1) hy.le
    have hb₁ : (0 : ℝ) < b i₁ := Nat.cast_pos.mpr hb₁_pos
    refine ⟨b i₁, a i₁, hb₁_pos, hmem.1,
      fun i hi ↦ by
        have := cross_mul_le hx hb₁.le (Nat.cast_nonneg _) hmem.1.le hi; linarith,
      fun i hi ↦ ?_⟩
    by_cases hai : a i = 0
    · rw [hai, Nat.cast_zero, zero_mul]; positivity
    · have hbi_pos : (0 : ℝ) < b i := pos_of_mul_pos_left
        (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hx.le) hi) hy.le
      have hle := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, Nat.pos_of_ne_zero hai⟩)
      rw [div_le_div_iff₀ hbi_pos hb₁] at hle; linarith
  · refine ⟨1, 0, Nat.one_pos, by simp [hy], fun _ _ ↦ by simp, fun i hi ↦ ?_⟩
    by_cases hai : a i = 0
    · simp [hai]
    · exact (hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, Nat.pos_of_ne_zero hai⟩⟩).elim

private lemma liftR_mem_hull_of_pos {n : ℕ} (a b : Fin n → ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    liftR a b x y ∈
      PointedCone.hull ℝ (intVecToReal ''
        (monomialIntersectionSubmonoid a b : Set (Fin (n + 2) → ℤ))) := by
  let C := PointedCone.hull ℝ (intVecToReal ''
    (monomialIntersectionSubmonoid a b : Set (Fin (n + 2) → ℤ)))
  obtain ⟨p₂, q₂, hq₂, hpq₂, hlo₂, hhi₂⟩ := exists_upper_bracket_ray a b hx hy
  obtain ⟨p₁, q₁, hp₁, hpq₁, hlo₁, hhi₁⟩ := exists_lower_bracket_ray a b hx hy
  let Δ : ℝ := (p₁ : ℝ) * q₂ - (q₁ : ℝ) * p₂
  have hΔ : 0 < Δ := by
    by_cases hp₂ : p₂ = 0
    · simp only [Δ, hp₂, Nat.cast_zero, mul_zero, sub_zero]
      exact mul_pos (Nat.cast_pos.mpr hp₁) (Nat.cast_pos.mpr hq₂)
    · have hp₂R : (0 : ℝ) < p₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp₂)
      have := lt_of_mul_lt_mul_right (show (q₁ : ℝ) * p₂ * x < (p₁ : ℝ) * q₂ * x by nlinarith) hx.le
      linarith
  let s : ℝ := (x * q₂ - y * p₂) / Δ; let t : ℝ := (p₁ * y - q₁ * x) / Δ
  have hs : 0 ≤ s := div_nonneg (by linarith) hΔ.le
  have ht : 0 ≤ t := div_nonneg (by linarith) hΔ.le
  have hxs : s * p₁ + t * p₂ = x := by
    dsimp only [s, t]; have : Δ ≠ 0 := hΔ.ne'; field_simp; dsimp only [Δ]; ring
  have hyt : s * q₁ + t * q₂ = y := by
    dsimp only [s, t]; have : Δ ≠ 0 := hΔ.ne'; field_simp; dsimp only [Δ]; ring
  have heq : liftR a b x y =
      s • intVecToReal (liftZ a b p₁ q₁) + t • intVecToReal (liftZ a b p₂ q₂) := by
    rw [intVecToReal_liftZ, intVecToReal_liftZ]; funext j
    rcases fin_addTwo_cases j with rfl | rfl | ⟨i, rfl⟩
    · simp only [liftR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecAddTwo_zero]; exact hxs.symm
    · simp only [liftR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecAddTwo_one]; exact hyt.symm
    · simp only [liftR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecAddTwo_addNat]
      by_cases hi : (b i : ℝ) * y ≤ (a i : ℝ) * x
      · rw [max_eq_left hi, max_eq_left (hlo₁ i hi), max_eq_left (hlo₂ i hi), ← hxs]; ring
      · push Not at hi
        rw [max_eq_right hi.le, max_eq_right (hhi₁ i hi), max_eq_right (hhi₂ i hi), ← hyt]; ring
  rw [heq]
  exact C.add_mem
    (C.smul_mem hs (PointedCone.subset_hull ⟨liftZ a b p₁ q₁, liftZ_mem a b p₁ q₁, rfl⟩))
    (C.smul_mem ht (PointedCone.subset_hull ⟨liftZ a b p₂ q₂, liftZ_mem a b p₂ q₂, rfl⟩))

/-- The real conical hull of `monomialIntersectionSubmonoid a b` inside `Fin (n + 2) → ℝ` equals
the polyhedral cone `monomialIntersectionRealCone a b`. -/
theorem hull_monomialIntersectionSubmonoid_eq_realCone {n : ℕ} (a b : Fin n → ℕ) :
    PointedCone.hull ℝ ((fun u : Fin (n + 2) → ℤ ↦ fun j ↦ (u j : ℝ)) ''
        (monomialIntersectionSubmonoid a b : Set (Fin (n + 2) → ℤ))) =
      monomialIntersectionRealCone a b := by
  let C := PointedCone.hull ℝ (intVecToReal ''
    (monomialIntersectionSubmonoid a b : Set (Fin (n + 2) → ℤ)))
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸
      ⟨Int.cast_nonneg hu.1, Int.cast_nonneg hu.2.1, fun i ↦
        ⟨by change (a i : ℝ) * (u 0 : ℝ) ≤ (u (Fin.addNat i 2) : ℝ); exact_mod_cast (hu.2.2 i).1,
         by change (b i : ℝ) * (u 1 : ℝ) ≤ (u (Fin.addNat i 2) : ℝ); exact_mod_cast (hu.2.2 i).2⟩⟩)
    fun v hv ↦ ?_
  have hbase : liftR a b (v 0) (v 1) ∈ C := by
    rcases eq_or_lt_of_le hv.1 with h0 | hx
    · rw [show liftR a b (v 0) (v 1) = v 1 • intVecToReal (liftZ a b 0 1) by
        rw [intVecToReal_liftZ]; funext j; rcases fin_addTwo_cases j with rfl | rfl | ⟨i, rfl⟩
        · simp [liftR, vecAddTwo_zero, ← h0]
        · simp [liftR, vecAddTwo_one]
        · simp only [liftR, vecAddTwo_addNat, Pi.smul_apply, smul_eq_mul, ← h0, mul_zero,
            Nat.cast_zero, Nat.cast_one, mul_one]
          rw [max_eq_right (mul_nonneg (Nat.cast_nonneg _) hv.2.1),
            max_eq_right (Nat.cast_nonneg _), mul_comm]]
      exact C.smul_mem hv.2.1 (PointedCone.subset_hull ⟨liftZ a b 0 1, liftZ_mem a b 0 1, rfl⟩)
    · rcases eq_or_lt_of_le hv.2.1 with h1 | hy
      · rw [show liftR a b (v 0) (v 1) = v 0 • intVecToReal (liftZ a b 1 0) by
          rw [intVecToReal_liftZ]; funext j; rcases fin_addTwo_cases j with rfl | rfl | ⟨i, rfl⟩
          · simp [liftR, vecAddTwo_zero]
          · simp [liftR, vecAddTwo_one, ← h1]
          · simp only [liftR, vecAddTwo_addNat, Pi.smul_apply, smul_eq_mul, ← h1, mul_zero,
              Nat.cast_zero, Nat.cast_one, mul_one]
            rw [max_eq_left (mul_nonneg (Nat.cast_nonneg _) hv.1),
              max_eq_left (Nat.cast_nonneg _), mul_comm]]
        exact C.smul_mem hv.1 (PointedCone.subset_hull ⟨liftZ a b 1 0, liftZ_mem a b 1 0, rfl⟩)
      · exact liftR_mem_hull_of_pos a b hx hy
  have hdecomp : v = liftR a b (v 0) (v 1) +
      ∑ i : Fin n, (v (Fin.addNat i 2) - max ((a i : ℝ) * v 0) ((b i : ℝ) * v 1)) •
        intVecToReal (Pi.single (Fin.addNat i 2) (1 : ℤ)) := by
    funext j; rcases fin_addTwo_cases j with rfl | rfl | ⟨i, rfl⟩
    · have hz : ∀ k : Fin n, Fin.addNat k 2 ≠ 0 := fun k h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [liftR, vecAddTwo_zero, intVecToReal, Pi.single_eq_of_ne (hz _).symm]
    · have ho : ∀ k : Fin n, Fin.addNat k 2 ≠ 1 := fun k h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [liftR, vecAddTwo_one, intVecToReal, Pi.single_eq_of_ne (ho _).symm]
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftR,
        vecAddTwo_addNat, intVecToReal]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by
        have hne : Fin.addNat i 2 ≠ Fin.addNat k 2 := fun h ↦
          hki (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        simp [Pi.single_eq_of_ne hne]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp
  rw [hdecomp]
  exact C.add_mem hbase (C.sum_mem fun i _ ↦ C.smul_mem
    (sub_nonneg.mpr (max_le (hv.2.2 i).1 (hv.2.2 i).2))
    (PointedCone.subset_hull ⟨Pi.single (Fin.addNat i 2) 1, single_addNat_mem a b i, rfl⟩))

/-- Normality (saturation) relative to `monomialIntersectionRealCone a b`: an integer vector lies
in `monomialIntersectionSubmonoid a b` iff its real cast lies in
`monomialIntersectionRealCone a b`. -/
theorem mem_monomialIntersectionSubmonoid_iff_mem_realCone {n : ℕ} (a b : Fin n → ℕ)
    (u : Fin (n + 2) → ℤ) :
    u ∈ monomialIntersectionSubmonoid a b ↔
      (fun j ↦ (u j : ℝ)) ∈ (monomialIntersectionRealCone a b : Set (Fin (n + 2) → ℝ)) := by
  simp only [mem_monomialIntersectionSubmonoid_iff, SetLike.mem_coe,
    mem_monomialIntersectionRealCone_iff]
  refine ⟨fun ⟨h0, h1, hi⟩ ↦ ⟨Int.cast_nonneg h0, Int.cast_nonneg h1,
      fun i ↦ ⟨by exact_mod_cast (hi i).1, by exact_mod_cast (hi i).2⟩⟩,
    fun ⟨h0, h1, hi⟩ ↦ ⟨Int.cast_nonneg_iff.mp h0, Int.cast_nonneg_iff.mp h1,
      fun i ↦ ⟨by exact_mod_cast (hi i).1, by exact_mod_cast (hi i).2⟩⟩⟩

/-- Normality (saturation) relative to the real conical hull of
`monomialIntersectionSubmonoid a b`. -/
theorem mem_monomialIntersectionSubmonoid_iff_mem_hull {n : ℕ} (a b : Fin n → ℕ)
    (u : Fin (n + 2) → ℤ) :
    u ∈ monomialIntersectionSubmonoid a b ↔
      (fun j ↦ (u j : ℝ)) ∈
        PointedCone.hull ℝ ((fun w : Fin (n + 2) → ℤ ↦ fun j ↦ (w j : ℝ)) ''
          (monomialIntersectionSubmonoid a b : Set (Fin (n + 2) → ℤ))) := by
  rw [hull_monomialIntersectionSubmonoid_eq_realCone]
  exact mem_monomialIntersectionSubmonoid_iff_mem_realCone a b u

end RealCone

/-! ### Semigroup algebra presentation `finMonomialIntersectionAlgEquiv` -/

section SemigroupPresentation

/-- Packs a bidegree `e : Fin 2 →₀ ℕ` and monomial exponent `d : Fin n →₀ ℕ` into an exponent
vector `(e 0, e 1, d 0, ..., d (n - 1)) : Fin (n + 2) → ℤ`. -/
def monomialIntersectionVec {n : ℕ} (e : Fin 2 →₀ ℕ) (d : Fin n →₀ ℕ) : Fin (n + 2) → ℤ :=
  vecAddTwo (e 0 : ℤ) (e 1 : ℤ) (fun i ↦ (d i : ℤ))

@[simp, grind =]
theorem monomialIntersectionVec_zero {n : ℕ} (e : Fin 2 →₀ ℕ) (d : Fin n →₀ ℕ) :
    monomialIntersectionVec e d 0 = (e 0 : ℤ) := (rfl)

@[simp, grind =]
theorem monomialIntersectionVec_one {n : ℕ} (e : Fin 2 →₀ ℕ) (d : Fin n →₀ ℕ) :
    monomialIntersectionVec e d 1 = (e 1 : ℤ) := (rfl)

@[simp, grind =]
theorem monomialIntersectionVec_addNat {n : ℕ} (e : Fin 2 →₀ ℕ) (d : Fin n →₀ ℕ) (i : Fin n) :
    monomialIntersectionVec e d (Fin.addNat i 2) = (d i : ℤ) :=
  vecAddTwo_addNat _ _ _ i

/-- `monomialIntersectionVec e d` belongs to `monomialIntersectionSubmonoid a b` iff
`a i * e 0 ≤ d i` and `b i * e 1 ≤ d i` for all `i : Fin n`. -/
@[grind =]
theorem monomialIntersectionVec_mem_iff {n : ℕ} (a b : Fin n → ℕ) (e : Fin 2 →₀ ℕ)
    (d : Fin n →₀ ℕ) :
    monomialIntersectionVec e d ∈ monomialIntersectionSubmonoid a b ↔
      ∀ i : Fin n, a i * e 0 ≤ d i ∧ b i * e 1 ≤ d i := by
  simp only [mem_monomialIntersectionSubmonoid_iff, monomialIntersectionVec_zero,
    monomialIntersectionVec_one, monomialIntersectionVec_addNat, Nat.cast_nonneg, true_and]
  exact forall_congr' fun i ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

private noncomputable def unpackBideg {n : ℕ} (w : Fin (n + 2) → ℤ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (w 0).toNat + Finsupp.single 1 (w 1).toNat

private noncomputable def unpackExp {n : ℕ} (w : Fin (n + 2) → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (w (Fin.addNat i 2)).toNat)

private lemma unpackBideg_zero {n : ℕ} (w : Fin (n + 2) → ℤ) :
    unpackBideg w 0 = (w 0).toNat := by simp [unpackBideg]

private lemma unpackBideg_one {n : ℕ} (w : Fin (n + 2) → ℤ) :
    unpackBideg w 1 = (w 1).toNat := by simp [unpackBideg]

private lemma unpackExp_apply {n : ℕ} (w : Fin (n + 2) → ℤ) (i : Fin n) :
    unpackExp w i = (w (Fin.addNat i 2)).toNat := rfl

private lemma unpackBideg_pack {n : ℕ} (e : Fin 2 →₀ ℕ) (d : Fin n →₀ ℕ) :
    unpackBideg (monomialIntersectionVec e d) = e := by ext j; fin_cases j <;> simp [unpackBideg]

private lemma unpackExp_pack {n : ℕ} (e : Fin 2 →₀ ℕ) (d : Fin n →₀ ℕ) :
    unpackExp (monomialIntersectionVec e d) = d := by ext i; simp [unpackExp]

private lemma pack_unpack {n : ℕ} {w : Fin (n + 2) → ℤ} (hw : ∀ j, 0 ≤ w j) :
    monomialIntersectionVec (unpackBideg w) (unpackExp w) = w := by
  funext j
  rcases fin_addTwo_cases j with rfl | rfl | ⟨i, rfl⟩
  · rw [monomialIntersectionVec_zero, unpackBideg_zero, Int.toNat_of_nonneg (hw 0)]
  · rw [monomialIntersectionVec_one, unpackBideg_one, Int.toNat_of_nonneg (hw 1)]
  · rw [monomialIntersectionVec_addNat, unpackExp_apply, Int.toNat_of_nonneg (hw (Fin.addNat i 2))]

private lemma unpackBideg_add {n : ℕ} {a b : Fin n → ℕ}
    (u v : monomialIntersectionSubmonoid a b) :
    unpackBideg (u + v).1 = unpackBideg u.1 + unpackBideg v.1 := by
  ext j; have := u.2.1; have := v.2.1; have := u.2.2.1; have := v.2.2.1
  fin_cases j
  · change unpackBideg (u + v).1 0 = unpackBideg u.1 0 + unpackBideg v.1 0
    rw [unpackBideg_zero, unpackBideg_zero, unpackBideg_zero]
    change (u.1 0 + v.1 0).toNat = (u.1 0).toNat + (v.1 0).toNat; omega
  · change unpackBideg (u + v).1 1 = unpackBideg u.1 1 + unpackBideg v.1 1
    rw [unpackBideg_one, unpackBideg_one, unpackBideg_one]
    change (u.1 1 + v.1 1).toNat = (u.1 1).toNat + (v.1 1).toNat; omega

private lemma unpackExp_add {n : ℕ} {a b : Fin n → ℕ}
    (u v : monomialIntersectionSubmonoid a b) :
    unpackExp (u + v).1 = unpackExp u.1 + unpackExp v.1 := by
  ext i
  have := coord_nonneg_of_mem_monomialIntersectionSubmonoid u.2 (Fin.addNat i 2)
  have := coord_nonneg_of_mem_monomialIntersectionSubmonoid v.2 (Fin.addNat i 2)
  simp only [unpackExp_apply, AddSubmonoid.coe_add, Pi.add_apply, Finsupp.add_apply]; omega

private lemma monomial_unpack_mem {k : Type*} [CommSemiring k] {n : ℕ} {a b : Fin n → ℕ}
    (w : monomialIntersectionSubmonoid a b) (c : k) :
    monomial (unpackBideg w.1) (monomial (unpackExp w.1) c) ∈
      PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b) := by
  rw [PaperLib.Ideal.monomial_mem_intersectionAlgebra_iff]
  have hwz : ∀ i : Fin n, 0 ≤ w.1 (Fin.addNat i 2) := fun i ↦
    coord_nonneg_of_mem_monomialIntersectionSubmonoid w.2 (Fin.addNat i 2)
  refine ⟨monomial_mem_finMonomialIdeal_pow_of_le c fun i ↦ ?_,
    monomial_mem_finMonomialIdeal_pow_of_le c fun i ↦ ?_⟩
  · rw [unpackBideg_zero, unpackExp_apply]
    have h : (a i : ℤ) * ((w.1 0).toNat : ℤ) ≤ ((w.1 (Fin.addNat i 2)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg w.2.1, Int.toNat_of_nonneg (hwz i)]; exact (w.2.2.2 i).1
    exact_mod_cast h
  · rw [unpackBideg_one, unpackExp_apply]
    have h : (b i : ℤ) * ((w.1 1).toNat : ℤ) ≤ ((w.1 (Fin.addNat i 2)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg w.2.2.1, Int.toNat_of_nonneg (hwz i)]; exact (w.2.2.2 i).2
    exact_mod_cast h

private noncomputable def monomialIntersectionInvHom (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ) :
    AddMonoidAlgebra k (monomialIntersectionSubmonoid a b) →ₐ[k]
      PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b) :=
  AddMonoidAlgebra.lift k _ _
    { toFun := fun w ↦
        ⟨monomial (unpackBideg w.toAdd.1) (monomial (unpackExp w.toAdd.1) (1 : k)),
          monomial_unpack_mem w.toAdd 1⟩
      map_one' := Subtype.ext <| by
        change monomial (unpackBideg (0 : Fin (n + 2) → ℤ))
            (monomial (unpackExp (0 : Fin (n + 2) → ℤ)) (1 : k)) = 1
        have hb : unpackBideg (0 : Fin (n + 2) → ℤ) = 0 := by
          ext j; fin_cases j <;> simp [unpackBideg]
        have he : unpackExp (0 : Fin (n + 2) → ℤ) = 0 := by ext i; simp [unpackExp]
        rw [hb, he, monomial_zero', monomial_zero', map_one, map_one]
      map_mul' := fun u v ↦ Subtype.ext <| by
        change monomial (unpackBideg (u.toAdd + v.toAdd).1)
            (monomial (unpackExp (u.toAdd + v.toAdd).1) 1) =
          monomial (unpackBideg u.toAdd.1) (monomial (unpackExp u.toAdd.1) 1) *
            monomial (unpackBideg v.toAdd.1) (monomial (unpackExp v.toAdd.1) 1)
        rw [unpackBideg_add, unpackExp_add, monomial_mul_monomial, monomial_mul_monomial, mul_one] }

private lemma coe_monomialIntersectionInvHom_single (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ) (w : monomialIntersectionSubmonoid a b) (c : k) :
    (monomialIntersectionInvHom k a b (AddMonoidAlgebra.single w c) :
        MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)) =
      monomial (unpackBideg w.1) (monomial (unpackExp w.1) c) := by
  rw [monomialIntersectionInvHom, AddMonoidAlgebra.lift_single]
  change (c • monomial (unpackBideg w.1) (monomial (unpackExp w.1) (1 : k))) = _
  rw [smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private noncomputable def monomialIntersectionToFun (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ)
    (f : PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b)) :
    AddMonoidAlgebra k (monomialIntersectionSubmonoid a b) := by
  classical
  exact ∑ e ∈ (f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).support,
    ∑ d ∈ ((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff e).support,
      if h : monomialIntersectionVec e d ∈ monomialIntersectionSubmonoid a b then
        AddMonoidAlgebra.single ⟨monomialIntersectionVec e d, h⟩
          (((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff e).coeff d)
      else 0

private lemma monomialIntersectionToFun_coeff (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ)
    (f : PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b))
    (w : monomialIntersectionSubmonoid a b) :
    (monomialIntersectionToFun k a b f).coeff w =
      ((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff (unpackBideg w.1)).coeff
        (unpackExp w.1) := by
  classical
  unfold monomialIntersectionToFun
  rw [addMonoidAlgebra_coeff_finsetSum]; simp_rw [addMonoidAlgebra_coeff_finsetSum]
  have hterm : ∀ e d,
      (if h : monomialIntersectionVec e d ∈ monomialIntersectionSubmonoid a b then
          AddMonoidAlgebra.single ⟨monomialIntersectionVec e d, h⟩
            (((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff e).coeff d)
        else 0).coeff w =
        if e = unpackBideg w.1 ∧ d = unpackExp w.1 then
          ((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff e).coeff d
        else 0 := fun e d ↦ by
    by_cases heq : e = unpackBideg w.1 ∧ d = unpackExp w.1
    · rcases heq with ⟨rfl, rfl⟩
      have hpack := pack_unpack (coord_nonneg_of_mem_monomialIntersectionSubmonoid w.2)
      have hmem : monomialIntersectionVec (unpackBideg w.1) (unpackExp w.1) ∈
          monomialIntersectionSubmonoid a b := by rw [hpack]; exact w.2
      rw [dite_eq_left hmem, ite_eq_left ⟨rfl, rfl⟩, AddMonoidAlgebra.coeff_single,
        show (⟨_, hmem⟩ : monomialIntersectionSubmonoid a b) = w from Subtype.ext hpack,
        Finsupp.single_eq_same]
    · rw [ite_eq_right heq]
      by_cases hmem : monomialIntersectionVec e d ∈ monomialIntersectionSubmonoid a b
      · rw [dite_eq_left hmem, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
        intro hsub; apply heq
        exact ⟨by simpa [unpackBideg_pack] using
            congrArg (fun u : monomialIntersectionSubmonoid a b ↦ unpackBideg u.1) hsub.symm,
          by simpa [unpackExp_pack] using
            congrArg (fun u : monomialIntersectionSubmonoid a b ↦ unpackExp u.1) hsub.symm⟩
      · rw [dite_eq_right hmem]; simp
  simp_rw [hterm]
  by_cases he : unpackBideg w.1 ∈ (f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).support
  · rw [Finset.sum_eq_single (unpackBideg w.1) (fun e _ hew ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [hew]) (fun h ↦ (h he).elim)]
    simp_rw [true_and, Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · exact (notMem_support_iff.mp hd).symm
  · rw [notMem_support_iff.mp he]; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact Finset.sum_eq_zero fun e he' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [show e ≠ unpackBideg w.1 from fun h ↦ he (h ▸ he')]

private lemma monomialIntersectionInvHom_toFun (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ)
    (f : PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b)) :
    monomialIntersectionInvHom k a b (monomialIntersectionToFun k a b f) = f := by
  classical
  apply Subtype.ext; unfold monomialIntersectionToFun
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]; simp_rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  conv_rhs => rw [(f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hinner := ((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff e).as_sum
  conv_rhs => rw [hinner, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hmem : monomialIntersectionVec e d ∈ monomialIntersectionSubmonoid a b :=
    (monomialIntersectionVec_mem_iff a b e d).mpr
      (mem_finMonomialIntersectionAlgebra_iff.mp f.2 e d (mem_support_iff.mp hd))
  rw [dite_eq_left hmem, coe_monomialIntersectionInvHom_single, unpackBideg_pack, unpackExp_pack]

private lemma monomialIntersectionToFun_invHom (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ)
    (g : AddMonoidAlgebra k (monomialIntersectionSubmonoid a b)) :
    monomialIntersectionToFun k a b (monomialIntersectionInvHom k a b g) = g := by
  classical
  induction g using AddMonoidAlgebra.induction with
  | zero => ext w; rw [map_zero, monomialIntersectionToFun_coeff]; simp
  | single_add u c p _ _ ih =>
    ext w
    rw [monomialIntersectionToFun_coeff, map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hp : ((monomialIntersectionInvHom k a b p :
        MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff (unpackBideg w.1)).coeff
        (unpackExp w.1) = p.coeff w := by rw [← monomialIntersectionToFun_coeff, ih]
    rw [hp, coe_monomialIntersectionInvHom_single, coeff_monomial]
    by_cases hwu : u = w
    · subst hwu; simp [AddMonoidAlgebra.coeff_single, coeff_monomial]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hwu)]
      split_ifs with hb
      · rw [coeff_monomial, ite_eq_right]
        intro he; apply hwu; ext j
        have hu := pack_unpack (coord_nonneg_of_mem_monomialIntersectionSubmonoid u.2)
        have hw := pack_unpack (coord_nonneg_of_mem_monomialIntersectionSubmonoid w.2)
        exact congrFun (by rw [← hu, ← hw, hb, he] : u.1 = w.1) j
      · simp

/-- Canonical `k`-algebra isomorphism identifying the intersection algebra of two principal
monomial ideals `(x ^ a)` and `(x ^ b)` in `MvPolynomial (Fin n) k` with the affine monoid algebra
`AddMonoidAlgebra k (monomialIntersectionSubmonoid a b)`. -/
noncomputable def finMonomialIntersectionAlgEquiv (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ) :
    PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b) ≃ₐ[k]
      AddMonoidAlgebra k (monomialIntersectionSubmonoid a b) :=
  (AlgEquiv.ofBijective (monomialIntersectionInvHom k a b)
    (Function.bijective_iff_has_inverse.mpr
      ⟨monomialIntersectionToFun k a b,
        monomialIntersectionToFun_invHom k a b,
        monomialIntersectionInvHom_toFun k a b⟩)).symm

/-- Coefficient formula for `finMonomialIntersectionAlgEquiv`: the `w`-th coefficient is the
`(unpackBideg w, unpackExp w)`-th nested polynomial coefficient of `f`. -/
@[simp, grind =]
theorem finMonomialIntersectionAlgEquiv_coeff (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ)
    (f : PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b))
    (w : monomialIntersectionSubmonoid a b) :
    (finMonomialIntersectionAlgEquiv k a b f).coeff w =
      ((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff
        (Finsupp.single 0 (w.1 0).toNat + Finsupp.single 1 (w.1 1).toNat)).coeff
        (Finsupp.equivFunOnFinite.symm fun i ↦ (w.1 (Fin.addNat i 2)).toNat) := by
  have heq : finMonomialIntersectionAlgEquiv k a b f = monomialIntersectionToFun k a b f :=
    (Function.bijective_iff_has_inverse.mpr
      ⟨monomialIntersectionToFun k a b,
        monomialIntersectionToFun_invHom k a b,
        monomialIntersectionInvHom_toFun k a b⟩).1 <|
      ((finMonomialIntersectionAlgEquiv k a b).symm_apply_apply f).trans
        (monomialIntersectionInvHom_toFun k a b f).symm
  rw [heq]; exact monomialIntersectionToFun_coeff k a b f w

/-- Coefficientwise characterization of `finMonomialIntersectionAlgEquiv k a b f = g`. -/
theorem finMonomialIntersectionAlgEquiv_def (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ)
    (f : PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b))
    (g : AddMonoidAlgebra k (monomialIntersectionSubmonoid a b)) :
    finMonomialIntersectionAlgEquiv k a b f = g ↔
      ∀ w : monomialIntersectionSubmonoid a b,
        g.coeff w = ((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff
          (Finsupp.single 0 (w.1 0).toNat + Finsupp.single 1 (w.1 1).toNat)).coeff
          (Finsupp.equivFunOnFinite.symm fun i ↦ (w.1 (Fin.addNat i 2)).toNat) :=
  ⟨fun h w ↦ by rw [← h, finMonomialIntersectionAlgEquiv_coeff],
    fun h ↦ by ext w; rw [finMonomialIntersectionAlgEquiv_coeff, h w]⟩

/-- Explicit evaluation of `(finMonomialIntersectionAlgEquiv k a b).symm` on a single monomial
term `AddMonoidAlgebra.single w c`. -/
@[simp]
theorem finMonomialIntersectionAlgEquiv_symm_single (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ) (w : monomialIntersectionSubmonoid a b) (c : k) :
    ((finMonomialIntersectionAlgEquiv k a b).symm (AddMonoidAlgebra.single w c) :
        MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)) =
      monomial (Finsupp.single 0 (w.1 0).toNat + Finsupp.single 1 (w.1 1).toNat)
        (monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (w.1 (Fin.addNat i 2)).toNat) c) :=
  coe_monomialIntersectionInvHom_single k a b w c

/-- Forward evaluation of `finMonomialIntersectionAlgEquiv` on a single monomial term. -/
@[simp]
theorem finMonomialIntersectionAlgEquiv_single (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ) (e : Fin 2 →₀ ℕ) (d : Fin n →₀ ℕ) (c : k)
    (h : ∀ i : Fin n, a i * e 0 ≤ d i ∧ b i * e 1 ≤ d i) :
    finMonomialIntersectionAlgEquiv k a b
        ⟨monomial e (monomial d c),
          PaperLib.Ideal.monomial_mem_intersectionAlgebra_iff.mpr
            ⟨monomial_mem_finMonomialIdeal_pow_of_le c fun i ↦ (h i).1,
              monomial_mem_finMonomialIdeal_pow_of_le c fun i ↦ (h i).2⟩⟩ =
      AddMonoidAlgebra.single
        ⟨monomialIntersectionVec e d, (monomialIntersectionVec_mem_iff a b e d).mpr h⟩ c := by
  apply (finMonomialIntersectionAlgEquiv k a b).symm.injective
  rw [AlgEquiv.symm_apply_apply]; apply Subtype.ext
  rw [finMonomialIntersectionAlgEquiv_symm_single]
  change monomial e (monomial d c) =
    monomial (unpackBideg (monomialIntersectionVec e d))
      (monomial (unpackExp (monomialIntersectionVec e d)) c)
  rw [unpackBideg_pack, unpackExp_pack]

/-- Constant-term relation: the `0`-th monoid-algebra coefficient of
`finMonomialIntersectionAlgEquiv k a b f` equals `constantCoeff (f.coeff 0)`. -/
@[grind =]
theorem finMonomialIntersectionAlgEquiv_apply_zero (k : Type*) [CommSemiring k] {n : ℕ}
    (a b : Fin n → ℕ)
    (f : PaperLib.Ideal.intersectionAlgebra (finMonomialIdeal k a) (finMonomialIdeal k b)) :
    (finMonomialIntersectionAlgEquiv k a b f).coeff 0 =
      constantCoeff ((f : MvPolynomial (Fin 2) (MvPolynomial (Fin n) k)).coeff 0) := by
  rw [finMonomialIntersectionAlgEquiv_coeff]
  have hb : (Finsupp.single (0 : Fin 2) ((0 : monomialIntersectionSubmonoid a b).1 0).toNat +
      Finsupp.single (1 : Fin 2) ((0 : monomialIntersectionSubmonoid a b).1 1).toNat) = 0 := by
    ext j; fin_cases j <;> simp
  have he : (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦
      ((0 : monomialIntersectionSubmonoid a b).1 (Fin.addNat i 2)).toNat) = 0 := by
    ext i; simp
  rw [hb, he, ← constantCoeff_eq]

/-- Under `finMonomialIntersectionAlgEquiv`, the homogeneous augmentation ideal maps onto the
ideal of elements with vanishing constant (`0`-th) coefficient. -/
theorem mem_map_finMonomialIntersectionAlgEquiv_homogeneousIdeal_iff (k : Type*)
    [CommSemiring k] {n : ℕ} (a b : Fin n → ℕ)
    (g : AddMonoidAlgebra k (monomialIntersectionSubmonoid a b)) :
    g ∈ (PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal
        (finMonomialIdeal k a) (finMonomialIdeal k b)).map
        (finMonomialIntersectionAlgEquiv k a b).toRingHom ↔
      g.coeff 0 = 0 := by
  let e := finMonomialIntersectionAlgEquiv k a b
  constructor
  · intro hg
    have hmem : e.symm g ∈ PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal
        (finMonomialIdeal k a) (finMonomialIdeal k b) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨y, hy, rfl⟩; simpa [e] using hy
      · simp
      · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact add_mem hx₁ hx₂
      · intro c x₁ _ hx₁; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx₁
    have h0 := PaperLib.Ideal.mem_intersectionAlgebraHomogeneousIdeal_iff.mp hmem
    simpa [e, h0] using finMonomialIntersectionAlgEquiv_apply_zero k a b (e.symm g)
  · intro hg0
    have hmem : e.symm g ∈ PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal
        (finMonomialIdeal k a) (finMonomialIdeal k b) := by
      rw [PaperLib.Ideal.mem_intersectionAlgebraHomogeneousIdeal_iff]
      simpa [e, hg0] using (finMonomialIntersectionAlgEquiv_apply_zero k a b (e.symm g)).symm
    rw [show g = e (e.symm g) from (e.apply_symm_apply g).symm]
    exact Ideal.mem_map_of_mem e.toRingHom hmem

end SemigroupPresentation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative membership witnesses for `monomialIntersectionSubmonoid ![2] ![3]` on
`Fin 3 → ℤ`: `(1, 1, 3)` satisfies `2·1 ≤ 3` and `3·1 ≤ 3`, while `(1, 1, 2)` violates `3·1 ≤ 2`. -/
private theorem witness_monomialIntersectionSubmonoid_int :
    ![(1 : ℤ), 1, 3] ∈ monomialIntersectionSubmonoid ![2] ![3] ∧
      ![(1 : ℤ), 1, 2] ∉ monomialIntersectionSubmonoid ![2] ![3] := by
  refine ⟨⟨by decide, by decide, fun i ↦ by fin_cases i; decide⟩, fun h ↦ ?_⟩
  have h2 := (h.2.2 0).2
  simp [Fin.addNat] at h2

end Witnesses

end PaperLib.MvPolynomial
