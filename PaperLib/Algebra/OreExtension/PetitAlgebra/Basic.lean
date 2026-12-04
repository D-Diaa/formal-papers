module

public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Petit Remainder Algebras, Left Euclidean Division, Eigenrings, and Nuclei

This module develops Petit's nonassociative remainder algebras
`S_f = R_m = {g ∈ R[X; σ, δ] | g = 0 ∨ deg g < m}` over an associative unital `k`-algebra ring
`R` for any divisor `f : OreExtension σ δ` with `hf : IsUnit f.leadingCoeff` and
`hm : 1 ≤ f.natDegree`: right-remainder identities, left Euclidean division via the opposite Ore
extension when `σ` is bijective, `PetitAlgebra` and `LeftPetitAlgebra` structures and duality,
right invariance, semi-invariance, idealizer, eigenring, core nuclei theorems, and concrete
associative and nonassociative witnesses.

## Main definitions

- `PaperLib.OreExtension.divLeftByUnit`, `PaperLib.OreExtension.modLeftByUnit`: left Euclidean
  quotient and remainder when `σ` is bijective.
- `PaperLib.OreExtension.PetitAlgebra`, `PaperLib.OreExtension.LeftPetitAlgebra`: right and left
  Petit remainder algebras (`toOre`, `ofOre`, `toPetitC`, `t`, `monomialBasis`, `congrUnitMul`,
  `degOneEquiv`).
- `PaperLib.OreExtension.IsRightInvariant`, `IsRightSemiInvariant`, `IsWeakSemiInvariant`,
  `idealizer`, `eigenring`: invariance predicates, idealizer, and eigenring.

## Main results

- `PaperLib.OreExtension.modByUnit_add`, `modByUnit_smul`, `modByUnit_mul_modByUnit_right`,
  `modByUnit_unit_mul`, `mul_divLeftByUnit_add_modLeftByUnit`,
  `divLeft_modLeft_unique_of_isUnit_leadingCoeff`, `petitAlgebraMulOppositeEquiv`:
  Euclidean remainder properties and opposite-algebra duality.
- `PaperLib.OreExtension.toPetitC_mem_leftNucleus`, `toPetitC_mem_middleNucleus`,
  `rightNucleus_eq_eigenring`, `isAssociative_iff_isRightInvariant`,
  `mem_rightNucleus_t_iff_pow_assoc`, `eigenringEquivEndOp`:
  nuclei, associativity vs. right invariance, power-associativity, and eigenring endomorphisms.
- `PaperLib.OreExtension.isRightInvariant_and_associative_rat_X_sq_sub_two`,
  `not_isRightInvariant_and_not_associative_complex_conj_X_sq_sub_I`: positive/negative witnesses.

## References

- O. Ore, *Theory of Non-Commutative Polynomials*, Ann. of Math. 34 (1933), doi:10.2307/1968173.
- J.-C. Petit, *Sur certains quasi-corps généralisant un type d'anneau-quotient*,
  Sém. Dubreil–Pisot (1966/1967), Exp. 13.
- A. Steele, *Nonassociative cyclic algebras*, Israel J. Math. **200** (2014),
  doi:10.1007/s11856-014-0021-7.
- K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings*,
  Cambridge University Press, 2004, doi:10.1017/cbo9780511841699.
- T. Y. Lam, *A First Course in Noncommutative Rings*, GTM 131, Springer, 2001,
  doi:10.1007/978-1-4419-8616-0.
-/

public section

noncomputable section

open scoped NonUnitalAlgEquiv

namespace PaperLib.OreExtension

open TauCeti (OreExtension SigmaDerivation)
open TauCeti.OreExtension

/-! ### 1. Remainder (`modByUnit`) algebraicity and left Euclidean division -/

section ModByUnitAPI

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Addition preserves the Petit degree bound `p = 0 ∨ p.natDegree < f.natDegree`. -/
theorem eq_zero_or_natDegree_lt_add {f p q : OreExtension σ δ}
    (hp : p = 0 ∨ p.natDegree < f.natDegree) (hq : q = 0 ∨ q.natDegree < f.natDegree) :
    p + q = 0 ∨ (p + q).natDegree < f.natDegree := by
  rcases hp with rfl | hp
  · simpa using hq
  · rcases hq with rfl | hq
    · simpa using Or.inr hp
    · exact Or.inr ((natDegree_add_le p q).trans_lt (max_lt hp hq))

/-- Negation preserves the Petit degree bound `p = 0 ∨ p.natDegree < f.natDegree`. -/
theorem eq_zero_or_natDegree_lt_neg {f p : OreExtension σ δ}
    (hp : p = 0 ∨ p.natDegree < f.natDegree) :
    -p = 0 ∨ (-p).natDegree < f.natDegree := by
  rcases hp with rfl | hp
  · exact Or.inl neg_zero
  · exact Or.inr (by simpa [natDegree_neg] using hp)

/-- Subtraction preserves the Petit degree bound `p = 0 ∨ p.natDegree < f.natDegree`. -/
theorem eq_zero_or_natDegree_lt_sub {f p q : OreExtension σ δ}
    (hp : p = 0 ∨ p.natDegree < f.natDegree) (hq : q = 0 ∨ q.natDegree < f.natDegree) :
    p - q = 0 ∨ (p - q).natDegree < f.natDegree := by
  rw [sub_eq_add_neg]
  exact eq_zero_or_natDegree_lt_add hp (eq_zero_or_natDegree_lt_neg hq)

/-- Left constant multiplication preserves the Petit degree bound. -/
theorem eq_zero_or_natDegree_lt_C_mul (r : R) {f p : OreExtension σ δ}
    (hp : p = 0 ∨ p.natDegree < f.natDegree) :
    C r * p = 0 ∨ (C r * p).natDegree < f.natDegree := by
  rcases hp with rfl | hp
  · exact Or.inl (mul_zero _)
  · exact Or.inr ((natDegree_mul_le (C r) p).trans_lt (by simpa [natDegree_C] using hp))

/-- Left multiplication by a constant unit `C u` preserves natural degree. -/
@[simp, grind =]
theorem natDegree_C_unit_mul (u : Rˣ) (f : OreExtension σ δ) :
    (C (σ := σ) (δ := δ) (u : R) * f).natDegree = f.natDegree := by
  refine le_antisymm ((natDegree_mul_le (C (u : R)) f).trans (by simp)) ?_
  have h : f = C (σ := σ) (δ := δ) (↑u⁻¹ : R) * (C (u : R) * f) := by
    rw [← mul_assoc, ← C_mul, Units.inv_mul, C_one, one_mul]
  conv_lhs => rw [h]
  exact (natDegree_mul_le (C (↑u⁻¹ : R)) _).trans (by simp)

/-- Left multiplication by a constant unit `C u` scales the leading coefficient by `u`. -/
@[simp, grind =]
theorem leadingCoeff_C_unit_mul (u : Rˣ) (f : OreExtension σ δ) :
    (C (σ := σ) (δ := δ) (u : R) * f).leadingCoeff = (u : R) * f.leadingCoeff := by
  rw [leadingCoeff_def, natDegree_C_unit_mul, coeff_C_mul, ← leadingCoeff_def]

/-- Scaling a unit-leading Ore polynomial on the left by `C u` preserves unit leading
coefficient. -/
theorem isUnit_leadingCoeff_C_unit_mul (u : Rˣ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) : IsUnit (C (σ := σ) (δ := δ) (u : R) * f).leadingCoeff := by
  rw [leadingCoeff_C_unit_mul]
  exact u.isUnit.mul hf

/-- The right-division remainder of `0` is `0`. -/
@[simp, grind =]
theorem modByUnit_zero {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff) :
    modByUnit (0 : OreExtension σ δ) hf = 0 :=
  (eq_divByUnit_and_modByUnit_of_eq (s := 0) hf (by simp) (Or.inl rfl)).2.symm

/-- Right-division remainder by a unit-leading Ore polynomial is additive. -/
@[simp, grind =]
theorem modByUnit_add (p q : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) :
    modByUnit (p + q) hf = modByUnit p hf + modByUnit q hf := by
  have heq : p + q = (divByUnit p hf + divByUnit q hf) * f + (modByUnit p hf + modByUnit q hf) := by
    rw [add_mul, add_add_add_comm, divByUnit_mul_add_modByUnit, divByUnit_mul_add_modByUnit]
  exact (eq_divByUnit_and_modByUnit_of_eq hf heq
    (eq_zero_or_natDegree_lt_add (modByUnit_eq_zero_or_natDegree_lt p hf)
      (modByUnit_eq_zero_or_natDegree_lt q hf))).2.symm

/-- Right-division remainder commutes with negation. -/
@[simp, grind =]
theorem modByUnit_neg (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) : modByUnit (-p) hf = -modByUnit p hf := by
  have heq : -p = (-divByUnit p hf) * f + (-modByUnit p hf) := by
    rw [neg_mul, ← neg_add, divByUnit_mul_add_modByUnit]
  exact (eq_divByUnit_and_modByUnit_of_eq hf heq
    (eq_zero_or_natDegree_lt_neg (modByUnit_eq_zero_or_natDegree_lt p hf))).2.symm

/-- Right-division remainder commutes with subtraction. -/
@[simp, grind =]
theorem modByUnit_sub (p q : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) :
    modByUnit (p - q) hf = modByUnit p hf - modByUnit q hf := by
  rw [sub_eq_add_neg, modByUnit_add, modByUnit_neg, ← sub_eq_add_neg]

/-- Right-division remainder is left `R`-linear. -/
@[simp, grind =]
theorem modByUnit_C_mul (r : R) (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) : modByUnit (C r * p) hf = C r * modByUnit p hf := by
  have heq : C r * p = (C r * divByUnit p hf) * f + C r * modByUnit p hf := by
    rw [mul_assoc, ← mul_add, divByUnit_mul_add_modByUnit]
  exact (eq_divByUnit_and_modByUnit_of_eq hf heq
    (eq_zero_or_natDegree_lt_C_mul r (modByUnit_eq_zero_or_natDegree_lt p hf))).2.symm

/-- Right-division remainder is `k`-linear. -/
@[simp, grind =]
theorem modByUnit_smul (c : k) (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) : modByUnit (c • p) hf = c • modByUnit p hf := by
  rw [Algebra.smul_def, Algebra.smul_def, OreExtension.algebraMap_apply, modByUnit_C_mul]

/-- Any Ore polynomial of degree strictly smaller than `f.natDegree` is fixed by `modByUnit`. -/
theorem modByUnit_of_natDegree_lt {p f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hp : p.natDegree < f.natDegree) : modByUnit p hf = p :=
  (eq_divByUnit_and_modByUnit_of_eq (s := 0) hf (by simp) (Or.inr hp)).2.symm

/-- Any Ore polynomial that is `0` or has degree `< f.natDegree` is fixed by `modByUnit`. -/
theorem modByUnit_of_eq_zero_or_natDegree_lt {p f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hp : p = 0 ∨ p.natDegree < f.natDegree) : modByUnit p hf = p := by
  rcases hp with rfl | hp
  · exact modByUnit_zero hf
  · exact modByUnit_of_natDegree_lt hf hp

/-- Right-division remainder is idempotent. -/
@[simp, grind =]
theorem modByUnit_modByUnit (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) : modByUnit (modByUnit p hf) hf = modByUnit p hf :=
  modByUnit_of_eq_zero_or_natDegree_lt hf (modByUnit_eq_zero_or_natDegree_lt p hf)

/-- Adding a left multiple `s * f` does not change `modByUnit`. -/
@[grind =]
theorem modByUnit_mul_add (s p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) : modByUnit (s * f + p) hf = modByUnit p hf := by
  have heq : s * f + p = (s + divByUnit p hf) * f + modByUnit p hf := by
    rw [add_mul, add_assoc, divByUnit_mul_add_modByUnit]
  exact (eq_divByUnit_and_modByUnit_of_eq hf heq (modByUnit_eq_zero_or_natDegree_lt p hf)).2.symm

/-- Left multiplication absorbs prior remainder reduction on the right:
`modByUnit (p * modByUnit q hf) hf = modByUnit (p * q) hf`. -/
@[simp, grind =]
theorem modByUnit_mul_modByUnit_right (p q : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) : modByUnit (p * modByUnit q hf) hf = modByUnit (p * q) hf := by
  have hq : modByUnit q hf = q - divByUnit q hf * f := by
    rw [eq_sub_iff_add_eq', divByUnit_mul_add_modByUnit]
  rw [hq, mul_sub, modByUnit_sub, ← mul_assoc,
    (modByUnit_eq_zero_iff_exists_mul _ hf).mpr ⟨p * divByUnit q hf, rfl⟩, sub_zero]

/-- Scaling the divisor `f` on the left by a constant unit `C u` does not change `modByUnit`. -/
theorem modByUnit_unit_mul (u : Rˣ) (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff)
    (hf_u : IsUnit (C (σ := σ) (δ := δ) (u : R) * f).leadingCoeff) :
    modByUnit p hf_u = modByUnit p hf := by
  have heq : p = (divByUnit p hf * C (↑u⁻¹ : R)) * (C (u : R) * f) + modByUnit p hf := by
    rw [mul_assoc, ← mul_assoc (C (↑u⁻¹ : R)), ← C_mul, Units.inv_mul, C_one, one_mul,
      divByUnit_mul_add_modByUnit]
  have hdeg : modByUnit p hf = 0 ∨
      (modByUnit p hf).natDegree < (C (σ := σ) (δ := δ) (u : R) * f).natDegree := by
    rw [natDegree_C_unit_mul]; exact modByUnit_eq_zero_or_natDegree_lt p hf
  exact (eq_divByUnit_and_modByUnit_of_eq hf_u heq hdeg).2.symm

end ModByUnitAPI

section LeftDivision

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

private theorem leadingCoeff_mulOppositeAlgEquiv (eσ : R ≃ₐ[k] R)
    (δ' : SigmaDerivation eσ.toAlgHom) (f : OreExtension eσ.toAlgHom δ') :
    (mulOppositeAlgEquiv eσ δ' (MulOpposite.op f)).leadingCoeff =
      MulOpposite.op ((eσ.symm : R → R)^[f.natDegree] f.leadingCoeff) := by
  have hdeg : (mulOppositeAlgEquiv eσ δ' (MulOpposite.op f)).natDegree = f.natDegree :=
    natDegree_mulOppositeAlgEquiv eσ δ' (MulOpposite.op f)
  rw [leadingCoeff_def, hdeg, mulOppositeAlgEquiv_def, MulOpposite.unop_op, finsetSum_coeff]
  by_cases hf : f = 0
  · subst hf; simp [leadingCoeff_zero]
  · rw [Finset.sum_eq_single f.natDegree]
    · rw [coeff_X_pow_mul_C_self, leadingCoeff_def]
      have hiter : ∀ n (a : R), ((oppositeTwist eσ : Rᵐᵒᵖ → Rᵐᵒᵖ)^[n]) (MulOpposite.op a) =
          MulOpposite.op ((eσ.symm : R → R)^[n] a) := by
        intro n; induction n with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            oppositeTwist_op]
      exact hiter f.natDegree (coeff f f.natDegree)
    · intro i hi hne
      have hi' : i ≤ f.natDegree :=
        le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
      exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_X_pow_mul_C_le i _).trans_lt (lt_of_le_of_ne hi' hne))
    · intro hmem
      exfalso; apply leadingCoeff_eq_zero.not.mpr hf
      rw [leadingCoeff_def, coeff_def]; exact Finsupp.notMem_support_iff.mp hmem

/-- Passing to the opposite Ore extension via `mulOppositeAlgEquivOfBijective` preserves having a
unit leading coefficient. -/
theorem isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective (hσ : Function.Bijective σ)
    {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff) :
    IsUnit (mulOppositeAlgEquivOfBijective hσ δ (MulOpposite.op f)).leadingCoeff := by
  have hlc :
      (mulOppositeAlgEquivOfBijective hσ δ (MulOpposite.op f)).leadingCoeff =
        MulOpposite.op (((AlgEquiv.ofBijective σ hσ).symm : R → R)^[f.natDegree] f.leadingCoeff) :=
    leadingCoeff_mulOppositeAlgEquiv (AlgEquiv.ofBijective σ hσ) δ f
  rw [hlc]
  have hiter : ∀ n (a : R), IsUnit a →
      IsUnit (((AlgEquiv.ofBijective σ hσ).symm : R → R)^[n] a) := by
    intro n; induction n with
    | zero => intro a ha; exact ha
    | succ n ih =>
      intro a ha; rw [Function.iterate_succ_apply']
      exact (ih a ha).map (AlgEquiv.ofBijective σ hσ).symm.toRingHom
  exact (hiter f.natDegree f.leadingCoeff hf).op

/-- The unique right quotient `s` in left Euclidean division `p = f * s + r` when `σ` is bijective
and `f` has a unit leading coefficient. -/
@[expose] def divLeftByUnit (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ) : OreExtension σ δ :=
  let φ := mulOppositeAlgEquivOfBijective hσ δ
  (φ.symm (divByUnit (φ (MulOpposite.op p))
    (isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective hσ hf))).unop

/-- The unique remainder `r` in left Euclidean division `p = f * s + r` when `σ` is bijective and
`f` has a unit leading coefficient. -/
@[expose] def modLeftByUnit (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ) : OreExtension σ δ :=
  let φ := mulOppositeAlgEquivOfBijective hσ δ
  (φ.symm (modByUnit (φ (MulOpposite.op p))
    (isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective hσ hf))).unop

/-- Left Euclidean division identity `f * divLeftByUnit p hf hσ + modLeftByUnit p hf hσ = p`. -/
@[simp, grind =]
theorem mul_divLeftByUnit_add_modLeftByUnit (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ) :
    f * divLeftByUnit p hf hσ + modLeftByUnit p hf hσ = p := by
  let φ := mulOppositeAlgEquivOfBijective hσ δ
  have hdiv := divByUnit_mul_add_modByUnit (φ (MulOpposite.op p))
    (isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective hσ hf)
  simpa only [divLeftByUnit, modLeftByUnit, φ, map_add, map_mul, AlgEquiv.symm_apply_apply,
    MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op] using
    congrArg (fun z ↦ (φ.symm z).unop) hdiv

/-- The left-division remainder `modLeftByUnit p hf hσ` is either `0` or has degree
`< f.natDegree`. -/
theorem modLeftByUnit_eq_zero_or_natDegree_lt (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ) :
    modLeftByUnit p hf hσ = 0 ∨ (modLeftByUnit p hf hσ).natDegree < f.natDegree := by
  let φ := mulOppositeAlgEquivOfBijective hσ δ
  rcases modByUnit_eq_zero_or_natDegree_lt (φ (MulOpposite.op p))
      (isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective hσ hf) with h0 | hdeg
  · exact Or.inl (by simp only [modLeftByUnit, φ, h0, map_zero, MulOpposite.unop_zero])
  · exact Or.inr (by
      simpa only [modLeftByUnit, φ, natDegree_unop_mulOppositeAlgEquivOfBijective_symm,
        natDegree_mulOppositeAlgEquivOfBijective, MulOpposite.unop_op] using hdeg)

/-- Uniqueness of quotient and remainder in left Euclidean division when `σ` is bijective. -/
theorem divLeft_modLeft_unique_of_isUnit_leadingCoeff {f p s₁ r₁ s₂ r₂ : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ)
    (h₁ : p = f * s₁ + r₁) (hr₁ : r₁ = 0 ∨ r₁.natDegree < f.natDegree)
    (h₂ : p = f * s₂ + r₂) (hr₂ : r₂ = 0 ∨ r₂.natDegree < f.natDegree) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  let φ := mulOppositeAlgEquivOfBijective hσ δ
  have hmap : ∀ {s r}, p = f * s + r →
      φ (MulOpposite.op p) =
        φ (MulOpposite.op s) * φ (MulOpposite.op f) + φ (MulOpposite.op r) := fun h ↦ by
    simpa only [MulOpposite.op_add, MulOpposite.op_mul, map_add, map_mul] using
      congrArg (fun z ↦ φ (MulOpposite.op z)) h
  have hdeg : ∀ {r}, (r = 0 ∨ r.natDegree < f.natDegree) →
      φ (MulOpposite.op r) = 0 ∨ (φ (MulOpposite.op r)).natDegree < (φ (MulOpposite.op f)).natDegree
    | _, Or.inl rfl => Or.inl (by simp)
    | _, Or.inr h => Or.inr (by simpa [φ] using h)
  obtain ⟨hs, hr⟩ := div_mod_unique_of_isUnit_leadingCoeff
    (isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective hσ hf)
    (hmap h₁) (hdeg hr₁) (hmap h₂) (hdeg hr₂)
  exact ⟨MulOpposite.op_injective (φ.injective hs), MulOpposite.op_injective (φ.injective hr)⟩

/-- Characterization of `divLeftByUnit` and `modLeftByUnit` by division equation and degree
bound. -/
theorem eq_divLeftByUnit_and_modLeftByUnit_of_eq {f p s r : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ)
    (hp : p = f * s + r) (hr : r = 0 ∨ r.natDegree < f.natDegree) :
    s = divLeftByUnit p hf hσ ∧ r = modLeftByUnit p hf hσ :=
  divLeft_modLeft_unique_of_isUnit_leadingCoeff hf hσ hp hr
    (mul_divLeftByUnit_add_modLeftByUnit p hf hσ).symm
    (modLeftByUnit_eq_zero_or_natDegree_lt p hf hσ)

@[simp, grind =]
theorem modLeftByUnit_zero {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hσ : Function.Bijective σ) : modLeftByUnit (0 : OreExtension σ δ) hf hσ = 0 :=
  (eq_divLeftByUnit_and_modLeftByUnit_of_eq (s := 0) hf hσ (by simp) (Or.inl rfl)).2.symm

@[simp, grind =]
theorem modLeftByUnit_add (p q : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ) :
    modLeftByUnit (p + q) hf hσ = modLeftByUnit p hf hσ + modLeftByUnit q hf hσ := by
  have heq : p + q = f * (divLeftByUnit p hf hσ + divLeftByUnit q hf hσ) +
      (modLeftByUnit p hf hσ + modLeftByUnit q hf hσ) := by
    rw [mul_add, add_add_add_comm, mul_divLeftByUnit_add_modLeftByUnit,
      mul_divLeftByUnit_add_modLeftByUnit]
  exact (eq_divLeftByUnit_and_modLeftByUnit_of_eq hf hσ heq
    (eq_zero_or_natDegree_lt_add (modLeftByUnit_eq_zero_or_natDegree_lt p hf hσ)
      (modLeftByUnit_eq_zero_or_natDegree_lt q hf hσ))).2.symm

@[simp, grind =]
theorem modLeftByUnit_neg (p : OreExtension σ δ) {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ) :
    modLeftByUnit (-p) hf hσ = -modLeftByUnit p hf hσ := by
  have heq : -p = f * (-divLeftByUnit p hf hσ) + (-modLeftByUnit p hf hσ) := by
    rw [mul_neg, ← neg_add, mul_divLeftByUnit_add_modLeftByUnit]
  exact (eq_divLeftByUnit_and_modLeftByUnit_of_eq hf hσ heq
    (eq_zero_or_natDegree_lt_neg (modLeftByUnit_eq_zero_or_natDegree_lt p hf hσ))).2.symm

/-- Any Ore polynomial of degree `< f.natDegree` (or `0`) is fixed by `modLeftByUnit`. -/
theorem modLeftByUnit_of_eq_zero_or_natDegree_lt {p f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hσ : Function.Bijective σ)
    (hp : p = 0 ∨ p.natDegree < f.natDegree) : modLeftByUnit p hf hσ = p :=
  (eq_divLeftByUnit_and_modLeftByUnit_of_eq (s := 0) hf hσ (by simp) hp).2.symm

end LeftDivision

/-! ### 2. Petit remainder algebra `PetitAlgebra` and left-remainder duality -/

section PetitAlgebraDef

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- Petit's nonassociative remainder algebra `S_f = R_m = {g ∈ R[X; σ, δ] | g = 0 ∨ deg g < m}`
equipped with right-remainder multiplication `x * y = (x.1 * y.1) mod_r f`. -/
@[expose] def PetitAlgebra {f : OreExtension σ δ} (_hf : IsUnit f.leadingCoeff)
    (_hm : 1 ≤ f.natDegree) : Type _ :=
  {g : OreExtension σ δ // g = 0 ∨ g.natDegree < f.natDegree}

namespace PetitAlgebra

variable {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff} {hm : 1 ≤ f.natDegree}

/-- Definitional unfolding of `PetitAlgebra`. -/
theorem petitAlgebra_def :
    PetitAlgebra hf hm = {g : OreExtension σ δ // g = 0 ∨ g.natDegree < f.natDegree} := rfl

/-- Underlying Ore polynomial of an element of `PetitAlgebra hf hm`. -/
@[expose] def toOre (x : PetitAlgebra hf hm) : OreExtension σ δ := x.1

/-- Definitional unfolding of `PetitAlgebra.toOre`. -/
theorem toOre_def (x : PetitAlgebra hf hm) : x.toOre = x.1 := rfl

/-- Degree bound satisfied by `x.toOre`. -/
theorem toOre_eq_zero_or_natDegree_lt (x : PetitAlgebra hf hm) :
    x.toOre = 0 ∨ x.toOre.natDegree < f.natDegree := x.2

/-- Since `1 ≤ f.natDegree`, every element satisfies `x.toOre.natDegree < f.natDegree`. -/
theorem natDegree_toOre_lt (x : PetitAlgebra hf hm) : x.toOre.natDegree < f.natDegree := by
  rcases x.2 with h0 | hlt
  · rw [toOre_def, h0, natDegree_zero]; omega
  · exact hlt

@[ext]
theorem ext {x y : PetitAlgebra hf hm} (h : x.toOre = y.toOre) : x = y := Subtype.ext h

/-- `PetitAlgebra.toOre` is injective. -/
theorem toOre_injective : Function.Injective (toOre (hf := hf) (hm := hm)) := fun _ _ h ↦ ext h

/-- Canonical projection `R[X; σ, δ] → PetitAlgebra hf hm` taking right Euclidean remainders. -/
@[expose] def ofOre (p : OreExtension σ δ) : PetitAlgebra hf hm :=
  ⟨modByUnit p hf, modByUnit_eq_zero_or_natDegree_lt p hf⟩

@[simp, grind =] theorem toOre_ofOre (p : OreExtension σ δ) :
    (ofOre (hf := hf) (hm := hm) p).toOre = modByUnit p hf := rfl
@[simp, grind =] theorem ofOre_toOre (x : PetitAlgebra hf hm) :
    ofOre (hf := hf) (hm := hm) x.toOre = x :=
  ext (modByUnit_of_eq_zero_or_natDegree_lt hf x.toOre_eq_zero_or_natDegree_lt)

/-- `ofOre` acts as the identity on Ore polynomials of natural degree `< f.natDegree`. -/
theorem toOre_ofOre_of_natDegree_lt {p : OreExtension σ δ} (hp : p.natDegree < f.natDegree) :
    (ofOre (hf := hf) (hm := hm) p).toOre = p := modByUnit_of_natDegree_lt hf hp

/-- Zero element of `PetitAlgebra hf hm`. -/
instance instZero : Zero (PetitAlgebra hf hm) := ⟨⟨0, Or.inl rfl⟩⟩
/-- Addition on `PetitAlgebra hf hm`. -/
instance instAdd : Add (PetitAlgebra hf hm) :=
  ⟨fun x y ↦ ⟨x.toOre + y.toOre, eq_zero_or_natDegree_lt_add x.2 y.2⟩⟩
/-- Negation on `PetitAlgebra hf hm`. -/
instance instNeg : Neg (PetitAlgebra hf hm) :=
  ⟨fun x ↦ ⟨-x.toOre, eq_zero_or_natDegree_lt_neg x.2⟩⟩
/-- Subtraction on `PetitAlgebra hf hm`. -/
instance instSub : Sub (PetitAlgebra hf hm) :=
  ⟨fun x y ↦ ⟨x.toOre - y.toOre, eq_zero_or_natDegree_lt_sub x.2 y.2⟩⟩
/-- Multiplicative identity `1 = ofOre 1` of `PetitAlgebra hf hm`. -/
instance instOne : One (PetitAlgebra hf hm) := ⟨ofOre 1⟩
/-- Petit right-remainder multiplication `x * y = ofOre (x.toOre * y.toOre)`. -/
instance instMul : Mul (PetitAlgebra hf hm) := ⟨fun x y ↦ ofOre (x.toOre * y.toOre)⟩
/-- Natural number scalar action on `PetitAlgebra hf hm`. -/
instance instNSMul : SMul ℕ (PetitAlgebra hf hm) :=
  ⟨fun n x ↦ ⟨C (n : R) * x.toOre, eq_zero_or_natDegree_lt_C_mul (n : R) x.2⟩⟩
/-- Integer scalar action on `PetitAlgebra hf hm`. -/
instance instZSMul : SMul ℤ (PetitAlgebra hf hm) :=
  ⟨fun n x ↦ ⟨C (n : R) * x.toOre, eq_zero_or_natDegree_lt_C_mul (n : R) x.2⟩⟩
/-- Left `R`-scalar multiplication on `PetitAlgebra hf hm`. -/
instance instSMulR : SMul R (PetitAlgebra hf hm) :=
  ⟨fun r x ↦ ⟨C r * x.toOre, eq_zero_or_natDegree_lt_C_mul r x.2⟩⟩
/-- Central `k`-scalar multiplication on `PetitAlgebra hf hm`. -/
instance instSMulk : SMul k (PetitAlgebra hf hm) :=
  ⟨fun c x ↦ ⟨c • x.toOre, by
    rw [Algebra.smul_def, OreExtension.algebraMap_apply]
    exact eq_zero_or_natDegree_lt_C_mul (algebraMap k R c) x.2⟩⟩

@[simp, grind =] theorem toOre_zero : (0 : PetitAlgebra hf hm).toOre = 0 := rfl
@[simp, grind =] theorem toOre_add (x y : PetitAlgebra hf hm) :
    (x + y).toOre = x.toOre + y.toOre := rfl
@[simp, grind =] theorem toOre_neg (x : PetitAlgebra hf hm) : (-x).toOre = -x.toOre := rfl
@[simp, grind =] theorem toOre_sub (x y : PetitAlgebra hf hm) :
    (x - y).toOre = x.toOre - y.toOre := rfl
@[simp, grind =] theorem toOre_one : (1 : PetitAlgebra hf hm).toOre = 1 :=
  modByUnit_of_natDegree_lt hf (by rw [natDegree_one]; omega)
@[simp, grind =] theorem toOre_mul (x y : PetitAlgebra hf hm) :
    (x * y).toOre = modByUnit (x.toOre * y.toOre) hf := rfl
@[simp, grind =] theorem toOre_smul_R (r : R) (x : PetitAlgebra hf hm) :
    (r • x).toOre = C r * x.toOre := rfl
@[simp, grind =] theorem toOre_smul_k (c : k) (x : PetitAlgebra hf hm) :
    (c • x).toOre = c • x.toOre := rfl

/-- `AddCommGroup` structure on `PetitAlgebra hf hm`. -/
instance instAddCommGroup : AddCommGroup (PetitAlgebra hf hm) :=
  toOre_injective.addCommGroup toOre toOre_zero toOre_add toOre_neg toOre_sub
    (fun x n ↦ by
      change C (n : R) * x.toOre = n • x.toOre
      rw [← CRingHom_eq_C, map_natCast, nsmul_eq_mul])
    (fun x n ↦ by
      change C (n : R) * x.toOre = n • x.toOre
      rw [← CRingHom_eq_C, map_intCast, zsmul_eq_mul])

/-- Unital nonassociative ring structure on `PetitAlgebra hf hm`. -/
instance instNonAssocRing : NonAssocRing (PetitAlgebra hf hm) where
  __ := (inferInstance : AddCommGroup (PetitAlgebra hf hm))
  left_distrib x y z := ext <| by simp only [toOre_mul, toOre_add, mul_add, modByUnit_add]
  right_distrib x y z := ext <| by simp only [toOre_mul, toOre_add, add_mul, modByUnit_add]
  zero_mul x := ext <| by simp only [toOre_mul, toOre_zero, zero_mul, modByUnit_zero]
  mul_zero x := ext <| by simp only [toOre_mul, toOre_zero, mul_zero, modByUnit_zero]
  one_mul x := ext <| by
    simp only [toOre_mul, toOre_one, one_mul,
      modByUnit_of_eq_zero_or_natDegree_lt hf x.toOre_eq_zero_or_natDegree_lt]
  mul_one x := ext <| by
    simp only [toOre_mul, toOre_one, mul_one,
      modByUnit_of_eq_zero_or_natDegree_lt hf x.toOre_eq_zero_or_natDegree_lt]

/-- Left `R`-module structure on `PetitAlgebra hf hm`. -/
instance instModuleR : Module R (PetitAlgebra hf hm) :=
  toOre_injective.module R ⟨⟨toOre, toOre_zero⟩, toOre_add⟩
    (fun r x ↦ (toOre_smul_R r x).trans (smul_eq_C_mul r x.toOre).symm)

/-- Central `k`-module structure on `PetitAlgebra hf hm`. -/
instance instModulek : Module k (PetitAlgebra hf hm) :=
  toOre_injective.module k ⟨⟨toOre, toOre_zero⟩, toOre_add⟩ toOre_smul_k

/-- Left `R`-scalar tower compatibility on `PetitAlgebra hf hm`. -/
instance instIsScalarTowerR :
    IsScalarTower R (PetitAlgebra hf hm) (PetitAlgebra hf hm) where
  smul_assoc r x y := ext <| by
    change modByUnit ((C r * x.toOre) * y.toOre) hf = C r * modByUnit (x.toOre * y.toOre) hf
    rw [mul_assoc, modByUnit_C_mul]

/-- Scalar tower `k` over `R` on `PetitAlgebra hf hm`. -/
instance instIsScalarTowerkR : IsScalarTower k R (PetitAlgebra hf hm) where
  smul_assoc c r x := ext <| by
    rw [toOre_smul_R, toOre_smul_k, toOre_smul_R, Algebra.smul_def, Algebra.smul_def,
      OreExtension.algebraMap_apply, C_mul, mul_assoc]

/-- Left `k`-scalar tower compatibility on `PetitAlgebra hf hm`. -/
instance instIsScalarTowerk :
    IsScalarTower k (PetitAlgebra hf hm) (PetitAlgebra hf hm) where
  smul_assoc c x y := ext <| by
    change modByUnit ((c • x.toOre) * y.toOre) hf = c • modByUnit (x.toOre * y.toOre) hf
    rw [smul_mul_assoc, modByUnit_smul]

/-- Right `k`-scalar commutativity on `PetitAlgebra hf hm`. -/
instance instSMulCommClassk :
    SMulCommClass k (PetitAlgebra hf hm) (PetitAlgebra hf hm) where
  smul_comm c x y := ext <| by
    change c • modByUnit (x.toOre * y.toOre) hf = modByUnit (x.toOre * (c • y.toOre)) hf
    rw [mul_smul_comm, modByUnit_smul]

@[simp, grind =] theorem ofOre_zero : ofOre (hf := hf) (hm := hm) 0 = 0 := ext (modByUnit_zero hf)
@[simp, grind =] theorem ofOre_one : ofOre (hf := hf) (hm := hm) 1 = 1 := rfl
@[simp, grind =] theorem ofOre_add (p q : OreExtension σ δ) :
    ofOre (hf := hf) (hm := hm) (p + q) = ofOre p + ofOre q := ext (modByUnit_add p q hf)
@[simp, grind =] theorem ofOre_neg (p : OreExtension σ δ) :
    ofOre (hf := hf) (hm := hm) (-p) = -ofOre p := ext (modByUnit_neg p hf)
@[simp, grind =] theorem ofOre_sub (p q : OreExtension σ δ) :
    ofOre (hf := hf) (hm := hm) (p - q) = ofOre p - ofOre q := ext (modByUnit_sub p q hf)
@[simp, grind =] theorem ofOre_smul_k (c : k) (p : OreExtension σ δ) :
    ofOre (hf := hf) (hm := hm) (c • p) = c • ofOre p := ext (modByUnit_smul c p hf)
@[simp, grind =] theorem ofOre_C_mul (r : R) (p : OreExtension σ δ) :
    ofOre (hf := hf) (hm := hm) (C r * p) = r • ofOre p := ext (modByUnit_C_mul r p hf)

/-- Right multiplication absorbs prior remainder reduction: `x * ofOre q = ofOre (x.toOre * q)`. -/
@[simp, grind =]
theorem mul_ofOre (x : PetitAlgebra hf hm) (q : OreExtension σ δ) :
    x * ofOre (hf := hf) (hm := hm) q = ofOre (x.toOre * q) :=
  ext (modByUnit_mul_modByUnit_right x.toOre q hf)

/-- Canonical embedding `R → PetitAlgebra hf hm`, sending `r` to `ofOre (C r)`. -/
@[expose] def toPetitC (r : R) : PetitAlgebra hf hm := ofOre (C r)

@[simp, grind =] theorem toOre_toPetitC (r : R) :
    (toPetitC (hf := hf) (hm := hm) r).toOre = C r :=
  toOre_ofOre_of_natDegree_lt (by rw [natDegree_C]; omega)
@[simp, grind =] theorem toPetitC_zero : toPetitC (hf := hf) (hm := hm) 0 = 0 := ext (by simp)
@[simp, grind =] theorem toPetitC_one : toPetitC (hf := hf) (hm := hm) 1 = 1 := ext (by simp)
@[simp, grind =] theorem toPetitC_add (r s : R) :
    toPetitC (hf := hf) (hm := hm) (r + s) = toPetitC r + toPetitC s := ext (by simp)
@[simp, grind =] theorem toPetitC_neg (r : R) :
    toPetitC (hf := hf) (hm := hm) (-r) = -toPetitC r := ext (by simp)
@[simp, grind =] theorem toPetitC_sub (r s : R) :
    toPetitC (hf := hf) (hm := hm) (r - s) = toPetitC r - toPetitC s := ext (by simp)
@[simp, grind =] theorem toPetitC_mul (r s : R) :
    toPetitC (hf := hf) (hm := hm) (r * s) = toPetitC r * toPetitC s :=
  ext (by rw [toOre_mul, toOre_toPetitC, toOre_toPetitC, toOre_toPetitC, ← C_mul,
    modByUnit_of_natDegree_lt hf (by rw [natDegree_C]; omega)])

/-- Left multiplication by `toPetitC r` agrees with the left `R`-module action `r • x`. -/
@[simp, grind =]
theorem toPetitC_mul_eq_smul (r : R) (x : PetitAlgebra hf hm) :
    toPetitC (hf := hf) (hm := hm) r * x = r • x :=
  ext <| by
    rw [toOre_mul, toOre_toPetitC, toOre_smul_R, modByUnit_C_mul,
      modByUnit_of_eq_zero_or_natDegree_lt hf x.toOre_eq_zero_or_natDegree_lt]

/-- `toPetitC` is injective. -/
theorem toPetitC_injective : Function.Injective (toPetitC (hf := hf) (hm := hm)) := fun _ _ h ↦
  C_injective (by simpa only [toOre_toPetitC] using congrArg toOre h)

/-- The canonical generator `t := ofOre X` in `PetitAlgebra hf hm`. -/
@[expose] def t : PetitAlgebra hf hm := ofOre X

/-- Definitional unfolding of `PetitAlgebra.t`. -/
theorem t_def : (t (hf := hf) (hm := hm)) = ofOre X := rfl

/-- When `2 ≤ f.natDegree`, the generator `t` has underlying Ore polynomial `X`. -/
@[simp, grind =]
theorem toOre_t (hm2 : 2 ≤ f.natDegree) : (t (hf := hf) (hm := hm)).toOre = X := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
    exact Subsingleton.elim _ _
  · exact toOre_ofOre_of_natDegree_lt (by rw [natDegree_X]; omega)

/-- When `x.toOre.natDegree + y.toOre.natDegree < f.natDegree`, Petit multiplication agrees with
ordinary Ore polynomial multiplication. -/
theorem mul_eq_of_natDegree_add_lt {x y : PetitAlgebra hf hm}
    (hxy : x.toOre.natDegree + y.toOre.natDegree < f.natDegree) :
    (x * y).toOre = x.toOre * y.toOre :=
  modByUnit_of_natDegree_lt hf ((natDegree_mul_le x.toOre y.toOre).trans_lt hxy)

/-- Explicit left `R`-linear equivalence identifying `PetitAlgebra hf hm` with
`Fin f.natDegree →₀ R` via left coefficients. -/
@[expose] def coeffFinsuppEquiv : PetitAlgebra hf hm ≃ₗ[R] (Fin f.natDegree →₀ R) where
  toFun x := Finsupp.equivFunOnFinite.symm fun i : Fin f.natDegree ↦ coeff x.toOre i
  invFun v := ⟨∑ i : Fin f.natDegree, monomial (i : ℕ) (v i), by
    refine Or.inr ?_
    have hle : (∑ i : Fin f.natDegree, monomial (σ := σ) (δ := δ) (i : ℕ) (v i)).natDegree ≤
        f.natDegree - 1 := by
      refine natDegree_le_iff.mpr fun j hj ↦ ?_
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [coeff_monomial, ite_eq_right (by omega)]
    omega⟩
  map_add' x y := by
    ext i
    change coeff (x + y).toOre i = coeff x.toOre i + coeff y.toOre i
    rw [toOre_add, coeff_add]
  map_smul' r x := by
    ext i
    change coeff (r • x).toOre i = r * coeff x.toOre i
    rw [toOre_smul_R, coeff_C_mul]
  left_inv x := ext <| OreExtension.ext fun n ↦ by
    change coeff (∑ i : Fin f.natDegree, monomial (σ := σ) (δ := δ) (i : ℕ) (coeff x.toOre i)) n =
      coeff x.toOre n
    rw [finsetSum_coeff]
    by_cases hn : n < f.natDegree
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro i _ hne
        rw [coeff_monomial, ite_eq_right (fun h ↦ hne (Fin.ext h))]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le x.natDegree_toOre_lt (not_lt.mp hn))]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial, ite_eq_right (by omega)]
  right_inv v := by
    ext i
    change coeff (∑ j : Fin f.natDegree, monomial (σ := σ) (δ := δ) (j : ℕ) (v j)) i = v i
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      rw [coeff_monomial, ite_eq_right (fun h ↦ hne (Fin.ext h))]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Explicit left `R`-module basis of `PetitAlgebra hf hm` indexed by `Fin f.natDegree`, sending
`i` to `ofOre (X ^ (i : ℕ))`. -/
@[expose] def monomialBasis : Module.Basis (Fin f.natDegree) R (PetitAlgebra hf hm) :=
  Module.Basis.ofRepr (coeffFinsuppEquiv (hf := hf) (hm := hm))

/-- Evaluating `monomialBasis` at `i : Fin f.natDegree` yields `ofOre (X ^ (i : ℕ))`. -/
@[simp, grind =]
theorem monomialBasis_apply (i : Fin f.natDegree) :
    monomialBasis (hf := hf) (hm := hm) i = ofOre (X ^ (i : ℕ)) := by
  refine ext ?_
  have hlt : (X (σ := σ) (δ := δ) ^ (i : ℕ)).natDegree < f.natDegree := by
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
      rw [Subsingleton.elim (X ^ (i : ℕ)) 0, natDegree_zero]; omega
    · rw [natDegree_X_pow]; exact i.2
  rw [toOre_ofOre, modByUnit_of_natDegree_lt hf hlt]
  change (∑ j : Fin f.natDegree, monomial (j : ℕ) (Finsupp.single i (1 : R) j)) = X ^ (i : ℕ)
  rw [Finset.sum_eq_single i]
  · simp [X_pow_eq_monomial]
  · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Coordinates of `x : PetitAlgebra hf hm` in `monomialBasis` are the left coefficients of
`x.toOre`. -/
@[simp, grind =]
theorem monomialBasis_repr_apply (x : PetitAlgebra hf hm) (i : Fin f.natDegree) :
    (monomialBasis (hf := hf) (hm := hm)).repr x i = coeff x.toOre i := by
  change (Finsupp.equivFunOnFinite.symm fun j : Fin f.natDegree ↦ coeff x.toOre j) i = _
  simp

/-- Scaling `f` on the left by a constant unit `C u` yields a non-unital `k`-algebra equivalence. -/
@[expose] def congrUnitMul (u : Rˣ)
    (hf_u : IsUnit (C (σ := σ) (δ := δ) (u : R) * f).leadingCoeff)
    (hm_u : 1 ≤ (C (σ := σ) (δ := δ) (u : R) * f).natDegree) :
    PetitAlgebra hf hm ≃ₙₐ[k] PetitAlgebra hf_u hm_u where
  toFun x := ⟨x.toOre, by
    rcases x.toOre_eq_zero_or_natDegree_lt with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (by rw [natDegree_C_unit_mul]; exact hlt)⟩
  invFun y := ⟨y.toOre, by
    rcases y.toOre_eq_zero_or_natDegree_lt with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (by rwa [natDegree_C_unit_mul] at hlt)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := ext <| by
    change modByUnit (x.toOre * y.toOre) hf = modByUnit (x.toOre * y.toOre) hf_u
    exact (modByUnit_unit_mul u (x.toOre * y.toOre) hf hf_u).symm
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toOre_congrUnitMul (u : Rˣ)
    (hf_u : IsUnit (C (σ := σ) (δ := δ) (u : R) * f).leadingCoeff)
    (hm_u : 1 ≤ (C (σ := σ) (δ := δ) (u : R) * f).natDegree) (x : PetitAlgebra hf hm) :
    (congrUnitMul u hf_u hm_u x).toOre = x.toOre := rfl

@[simp, grind =]
theorem toOre_congrUnitMul_symm (u : Rˣ)
    (hf_u : IsUnit (C (σ := σ) (δ := δ) (u : R) * f).leadingCoeff)
    (hm_u : 1 ≤ (C (σ := σ) (δ := δ) (u : R) * f).natDegree) (y : PetitAlgebra hf_u hm_u) :
    ((congrUnitMul (hf := hf) (hm := hm) u hf_u hm_u).symm y).toOre = y.toOre := rfl

/-- When `f.natDegree = 1`, `PetitAlgebra hf hm` is canonically ring-isomorphic to `R`. -/
@[expose] def degOneEquiv (h1 : f.natDegree = 1) : PetitAlgebra hf hm ≃+* R where
  toFun x := coeff x.toOre 0
  invFun r := toPetitC r
  left_inv x := ext <| by
    have hdeg0 : x.toOre.natDegree = 0 := by have := x.natDegree_toOre_lt; omega
    change (toPetitC (hf := hf) (hm := hm) (coeff x.toOre 0)).toOre = x.toOre
    rw [toOre_toPetitC]
    exact (eq_C_coeff_zero_of_natDegree_eq_zero hdeg0).symm
  right_inv r := by
    change coeff (toPetitC (hf := hf) (hm := hm) r).toOre 0 = r
    rw [toOre_toPetitC, coeff_C]; simp
  map_add' x y := by rw [toOre_add, coeff_add]
  map_mul' x y := by
    have hx0 : x.toOre = C (coeff x.toOre 0) :=
      eq_C_coeff_zero_of_natDegree_eq_zero (by have := x.natDegree_toOre_lt; omega)
    have hy0 : y.toOre = C (coeff y.toOre 0) :=
      eq_C_coeff_zero_of_natDegree_eq_zero (by have := y.natDegree_toOre_lt; omega)
    rw [toOre_mul, hx0, hy0, ← C_mul,
      modByUnit_of_natDegree_lt hf (by rw [natDegree_C]; omega), coeff_C]; simp

@[simp, grind =] theorem degOneEquiv_apply (h1 : f.natDegree = 1) (x : PetitAlgebra hf hm) :
    degOneEquiv h1 x = coeff x.toOre 0 := rfl
@[simp, grind =] theorem degOneEquiv_symm_apply (h1 : f.natDegree = 1) (r : R) :
    (degOneEquiv (hf := hf) (hm := hm) h1).symm r = toPetitC r := rfl

end PetitAlgebra

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- Petit's left-remainder nonassociative algebra `_f S` equipped with
`x * y = (x.1 * y.1) mod_l f`, defined when `σ` is bijective and `f` has unit leading coefficient
with `1 ≤ f.natDegree`. -/
@[expose] def LeftPetitAlgebra {f : OreExtension σ δ} (_hf : IsUnit f.leadingCoeff)
    (_hm : 1 ≤ f.natDegree) (_hσ : Function.Bijective σ) : Type _ :=
  {g : OreExtension σ δ // g = 0 ∨ g.natDegree < f.natDegree}

namespace LeftPetitAlgebra

variable {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff} {hm : 1 ≤ f.natDegree}
  {hσ : Function.Bijective σ}

/-- Definitional unfolding of `LeftPetitAlgebra`. -/
theorem leftPetitAlgebra_def :
    LeftPetitAlgebra hf hm hσ = {g : OreExtension σ δ // g = 0 ∨ g.natDegree < f.natDegree} := rfl

/-- Underlying Ore polynomial of an element of `LeftPetitAlgebra hf hm hσ`. -/
@[expose] def toOre (x : LeftPetitAlgebra hf hm hσ) : OreExtension σ δ := x.1

/-- Degree bound satisfied by `x.toOre`. -/
theorem toOre_eq_zero_or_natDegree_lt (x : LeftPetitAlgebra hf hm hσ) :
    x.toOre = 0 ∨ x.toOre.natDegree < f.natDegree := x.2

@[ext]
theorem ext {x y : LeftPetitAlgebra hf hm hσ} (h : x.toOre = y.toOre) : x = y := Subtype.ext h

/-- `LeftPetitAlgebra.toOre` is injective. -/
theorem toOre_injective : Function.Injective (toOre (hf := hf) (hm := hm) (hσ := hσ)) :=
  fun _ _ h ↦ ext h

/-- Canonical projection `R[X; σ, δ] → LeftPetitAlgebra hf hm hσ` via left Euclidean remainder. -/
@[expose] def ofOre (p : OreExtension σ δ) : LeftPetitAlgebra hf hm hσ :=
  ⟨modLeftByUnit p hf hσ, modLeftByUnit_eq_zero_or_natDegree_lt p hf hσ⟩

/-- Zero element of `LeftPetitAlgebra hf hm hσ`. -/
instance instZero : Zero (LeftPetitAlgebra hf hm hσ) := ⟨⟨0, Or.inl rfl⟩⟩
/-- Addition on `LeftPetitAlgebra hf hm hσ`. -/
instance instAdd : Add (LeftPetitAlgebra hf hm hσ) :=
  ⟨fun x y ↦ ⟨x.toOre + y.toOre, eq_zero_or_natDegree_lt_add x.2 y.2⟩⟩
/-- Negation on `LeftPetitAlgebra hf hm hσ`. -/
instance instNeg : Neg (LeftPetitAlgebra hf hm hσ) :=
  ⟨fun x ↦ ⟨-x.toOre, eq_zero_or_natDegree_lt_neg x.2⟩⟩
/-- Subtraction on `LeftPetitAlgebra hf hm hσ`. -/
instance instSub : Sub (LeftPetitAlgebra hf hm hσ) :=
  ⟨fun x y ↦ ⟨x.toOre - y.toOre, eq_zero_or_natDegree_lt_sub x.2 y.2⟩⟩
/-- Multiplicative identity `1 = ofOre 1` of `LeftPetitAlgebra hf hm hσ`. -/
instance instOne : One (LeftPetitAlgebra hf hm hσ) := ⟨ofOre 1⟩
/-- Petit left-remainder multiplication `x * y = ofOre (x.toOre * y.toOre)`. -/
instance instMul : Mul (LeftPetitAlgebra hf hm hσ) :=
  ⟨fun x y ↦ ofOre (x.toOre * y.toOre)⟩
/-- Natural number scalar action on `LeftPetitAlgebra hf hm hσ`. -/
instance instNSMul : SMul ℕ (LeftPetitAlgebra hf hm hσ) :=
  ⟨fun n x ↦ ⟨C (n : R) * x.toOre, eq_zero_or_natDegree_lt_C_mul (n : R) x.2⟩⟩
/-- Integer scalar action on `LeftPetitAlgebra hf hm hσ`. -/
instance instZSMul : SMul ℤ (LeftPetitAlgebra hf hm hσ) :=
  ⟨fun n x ↦ ⟨C (n : R) * x.toOre, eq_zero_or_natDegree_lt_C_mul (n : R) x.2⟩⟩

@[simp, grind =] theorem toOre_zero : (0 : LeftPetitAlgebra hf hm hσ).toOre = 0 := rfl
@[simp, grind =] theorem toOre_add (x y : LeftPetitAlgebra hf hm hσ) :
    (x + y).toOre = x.toOre + y.toOre := rfl
@[simp, grind =] theorem toOre_neg (x : LeftPetitAlgebra hf hm hσ) : (-x).toOre = -x.toOre := rfl
@[simp, grind =] theorem toOre_sub (x y : LeftPetitAlgebra hf hm hσ) :
    (x - y).toOre = x.toOre - y.toOre := rfl
@[simp, grind =] theorem toOre_one : (1 : LeftPetitAlgebra hf hm hσ).toOre = 1 :=
  modLeftByUnit_of_eq_zero_or_natDegree_lt hf hσ (Or.inr (by rw [natDegree_one]; omega))
@[simp, grind =] theorem toOre_mul (x y : LeftPetitAlgebra hf hm hσ) :
    (x * y).toOre = modLeftByUnit (x.toOre * y.toOre) hf hσ := rfl

/-- `AddCommGroup` structure on `LeftPetitAlgebra hf hm hσ`. -/
instance instAddCommGroup : AddCommGroup (LeftPetitAlgebra hf hm hσ) :=
  toOre_injective.addCommGroup toOre toOre_zero toOre_add toOre_neg toOre_sub
    (fun x n ↦ by
      change C (n : R) * x.toOre = n • x.toOre
      rw [← CRingHom_eq_C, map_natCast, nsmul_eq_mul])
    (fun x n ↦ by
      change C (n : R) * x.toOre = n • x.toOre
      rw [← CRingHom_eq_C, map_intCast, zsmul_eq_mul])

/-- Unital nonassociative ring structure on `LeftPetitAlgebra hf hm hσ`. -/
instance instNonAssocRing : NonAssocRing (LeftPetitAlgebra hf hm hσ) where
  __ := (inferInstance : AddCommGroup (LeftPetitAlgebra hf hm hσ))
  left_distrib x y z := ext <| by simp only [toOre_mul, toOre_add, mul_add, modLeftByUnit_add]
  right_distrib x y z := ext <| by simp only [toOre_mul, toOre_add, add_mul, modLeftByUnit_add]
  zero_mul x := ext <| by simp only [toOre_mul, toOre_zero, zero_mul, modLeftByUnit_zero]
  mul_zero x := ext <| by simp only [toOre_mul, toOre_zero, mul_zero, modLeftByUnit_zero]
  one_mul x := ext <| by
    rw [toOre_mul, toOre_one, one_mul]
    exact modLeftByUnit_of_eq_zero_or_natDegree_lt hf hσ x.toOre_eq_zero_or_natDegree_lt
  mul_one x := ext <| by
    rw [toOre_mul, toOre_one, mul_one]
    exact modLeftByUnit_of_eq_zero_or_natDegree_lt hf hσ x.toOre_eq_zero_or_natDegree_lt

end LeftPetitAlgebra

/-- **Opposite-algebra duality between right and left Petit algebras**: when `σ` is bijective,
`(PetitAlgebra hf hm)ᵐᵒᵖ` is canonically ring-isomorphic to the left-remainder Petit algebra over
the opposite Ore extension via `mulOppositeAlgEquivOfBijective`. -/
@[expose] def petitAlgebraMulOppositeEquiv {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree) (hσ : Function.Bijective σ) :
    (PetitAlgebra hf hm)ᵐᵒᵖ ≃+*
      LeftPetitAlgebra
        (isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective hσ hf)
        (by simpa [natDegree_mulOppositeAlgEquivOfBijective] using hm)
        (oppositeTwist_bijective (AlgEquiv.ofBijective σ hσ)) :=
  let φ := mulOppositeAlgEquivOfBijective hσ δ
  let fop := φ (MulOpposite.op f)
  let hfop := isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective hσ hf
  let hσop := oppositeTwist_bijective (AlgEquiv.ofBijective σ hσ)
  { toFun := fun x ↦
      ⟨φ (MulOpposite.op x.unop.toOre), by
        rcases x.unop.toOre_eq_zero_or_natDegree_lt with h0 | hlt
        · exact Or.inl (by simp [h0])
        · exact Or.inr (by simpa [fop, φ] using hlt)⟩
    invFun := fun y ↦
      MulOpposite.op ⟨(φ.symm y.toOre).unop, by
        rcases y.toOre_eq_zero_or_natDegree_lt with h0 | hlt
        · exact Or.inl (by simp [h0])
        · exact Or.inr (by simpa [fop, φ] using hlt)⟩
    left_inv := fun x ↦ MulOpposite.unop_injective <| PetitAlgebra.ext <| by
      change (φ.symm (φ (MulOpposite.op x.unop.toOre))).unop = x.unop.toOre
      rw [AlgEquiv.symm_apply_apply, MulOpposite.unop_op]
    right_inv := fun y ↦ LeftPetitAlgebra.ext <| by
      change φ (MulOpposite.op (φ.symm y.toOre).unop) = y.toOre
      rw [MulOpposite.op_unop, AlgEquiv.apply_symm_apply]
    map_add' := fun x y ↦ LeftPetitAlgebra.ext <| by
      change φ (MulOpposite.op (x.unop.toOre + y.unop.toOre)) =
        φ (MulOpposite.op x.unop.toOre) + φ (MulOpposite.op y.unop.toOre)
      rw [MulOpposite.op_add, map_add]
    map_mul' := fun x y ↦ LeftPetitAlgebra.ext <| by
      change φ (MulOpposite.op (modByUnit (y.unop.toOre * x.unop.toOre) hf)) =
        modLeftByUnit (φ (MulOpposite.op x.unop.toOre) * φ (MulOpposite.op y.unop.toOre))
          hfop hσop
      have hdiv := divByUnit_mul_add_modByUnit (y.unop.toOre * x.unop.toOre) hf
      have hdiv_op : φ (MulOpposite.op x.unop.toOre) * φ (MulOpposite.op y.unop.toOre) =
          fop * φ (MulOpposite.op (divByUnit (y.unop.toOre * x.unop.toOre) hf)) +
            φ (MulOpposite.op (modByUnit (y.unop.toOre * x.unop.toOre) hf)) := by
        simpa only [fop, φ, MulOpposite.op_add, MulOpposite.op_mul, map_add, map_mul] using
          congrArg (fun z ↦ φ (MulOpposite.op z)) hdiv.symm
      have hdeg : φ (MulOpposite.op (modByUnit (y.unop.toOre * x.unop.toOre) hf)) = 0 ∨
          (φ (MulOpposite.op (modByUnit (y.unop.toOre * x.unop.toOre) hf))).natDegree <
            fop.natDegree := by
        rcases modByUnit_eq_zero_or_natDegree_lt (y.unop.toOre * x.unop.toOre) hf with h0 | hlt
        · exact Or.inl (by simp [h0])
        · exact Or.inr (by simpa [fop, φ] using hlt)
      exact (eq_divLeftByUnit_and_modLeftByUnit_of_eq hfop hσop hdiv_op hdeg).2 }

@[simp, grind =]
theorem toOre_petitAlgebraMulOppositeEquiv {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree) (hσ : Function.Bijective σ)
    (x : (PetitAlgebra hf hm)ᵐᵒᵖ) :
    (petitAlgebraMulOppositeEquiv hf hm hσ x).toOre =
      mulOppositeAlgEquivOfBijective hσ δ (MulOpposite.op x.unop.toOre) := rfl

@[simp, grind =]
theorem toOre_unop_petitAlgebraMulOppositeEquiv_symm {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree) (hσ : Function.Bijective σ)
    (y : LeftPetitAlgebra
      (isUnit_leadingCoeff_mulOppositeAlgEquivOfBijective hσ hf)
      (by simpa [natDegree_mulOppositeAlgEquivOfBijective] using hm)
      (oppositeTwist_bijective (AlgEquiv.ofBijective σ hσ))) :
    ((petitAlgebraMulOppositeEquiv hf hm hσ).symm y).unop.toOre =
      ((mulOppositeAlgEquivOfBijective hσ δ).symm y.toOre).unop := rfl

end PetitAlgebraDef

/-! ### 3. Invariance, semi-invariance, idealizer, eigenring, and core nuclei theorems -/

section InvarianceAndNuclei

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- An Ore polynomial `f` is *right invariant* if `f * g ∈ Ideal.span {f}` for all `g`. -/
@[expose] def IsRightInvariant (f : OreExtension σ δ) : Prop :=
  ∀ g : OreExtension σ δ, f * g ∈ Ideal.span ({f} : Set (OreExtension σ δ))

/-- Definitional unfolding of `IsRightInvariant`. -/
theorem isRightInvariant_def (f : OreExtension σ δ) :
    IsRightInvariant f ↔
      ∀ g : OreExtension σ δ, f * g ∈ Ideal.span ({f} : Set (OreExtension σ δ)) := Iff.rfl

/-- An Ore polynomial `f` is *right semi-invariant* if for every `r : R`,
`∃ s : R, f * C r = C s * f`. -/
@[expose] def IsRightSemiInvariant (f : OreExtension σ δ) : Prop :=
  ∀ r : R, ∃ s : R, f * C r = C s * f

@[grind =]
theorem isRightSemiInvariant_iff (f : OreExtension σ δ) :
    IsRightSemiInvariant f ↔ ∀ r : R, ∃ s : R, f * C r = C s * f := Iff.rfl

/-- An Ore polynomial `f` is *weakly semi-invariant* with respect to `L : Set R` if for every
`r ∈ L` there exists `s : R` such that `f * C r = C s * f`. -/
@[expose] def IsWeakSemiInvariant (L : Set R) (f : OreExtension σ δ) : Prop :=
  ∀ r ∈ L, ∃ s : R, f * C r = C s * f

@[grind =]
theorem isWeakSemiInvariant_iff (L : Set R) (f : OreExtension σ δ) :
    IsWeakSemiInvariant L f ↔ ∀ r ∈ L, ∃ s : R, f * C r = C s * f := Iff.rfl

/-- Right semi-invariance implies weak semi-invariance with respect to any subset `L ⊆ R`. -/
theorem IsRightSemiInvariant.isWeakSemiInvariant {f : OreExtension σ δ}
    (hf : IsRightSemiInvariant f) (L : Set R) : IsWeakSemiInvariant L f := fun r _ ↦ hf r

@[grind =]
theorem isWeakSemiInvariant_univ_iff (f : OreExtension σ δ) :
    IsWeakSemiInvariant (Set.univ : Set R) f ↔ IsRightSemiInvariant f :=
  ⟨fun h r ↦ h r trivial, fun h r _ ↦ h r⟩

/-- The *idealizer* `I(f) = {g | f * g ∈ Ideal.span {f}}` as a unital subring of `OreExtension σ δ`.
-/
@[expose] def idealizer (f : OreExtension σ δ) : Subring (OreExtension σ δ) where
  carrier := {g : OreExtension σ δ | f * g ∈ Ideal.span ({f} : Set (OreExtension σ δ))}
  one_mem' := by
    change f * 1 ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    rw [mul_one]; exact Ideal.subset_span (Set.mem_singleton f)
  mul_mem' {a b} ha hb := by
    change f * (a * b) ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hb
    rw [← mul_assoc, ← hp, mul_assoc, ← hq, ← mul_assoc]
    exact Ideal.mem_span_singleton'.mpr ⟨p * q, rfl⟩
  zero_mem' := by
    change f * 0 ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    rw [mul_zero]; exact Submodule.zero_mem _
  add_mem' {a b} ha hb := by
    change f * (a + b) ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    rw [mul_add]; exact Submodule.add_mem _ ha hb
  neg_mem' {a} ha := by
    change f * (-a) ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    rw [mul_neg]; exact Submodule.neg_mem _ ha

/-- Carrier set definition of `idealizer`. -/
theorem idealizer_def (f : OreExtension σ δ) :
    (idealizer f : Set (OreExtension σ δ)) =
      {g : OreExtension σ δ | f * g ∈ Ideal.span ({f} : Set (OreExtension σ δ))} := rfl

@[simp, grind =]
theorem mem_idealizer_iff {f g : OreExtension σ δ} :
    g ∈ idealizer f ↔ f * g ∈ Ideal.span ({f} : Set (OreExtension σ δ)) := Iff.rfl

/-- An Ore polynomial `f` is right invariant if and only if `f * C r ∈ Ideal.span {f}` for all
`r : R` and `f * X ∈ Ideal.span {f}`. -/
theorem isRightInvariant_iff {f : OreExtension σ δ} :
    IsRightInvariant f ↔
      (∀ r : R, f * C r ∈ Ideal.span ({f} : Set (OreExtension σ δ))) ∧
        f * X ∈ Ideal.span ({f} : Set (OreExtension σ δ)) := by
  refine ⟨fun h ↦ ⟨fun r ↦ h (C r), h X⟩, fun ⟨hC, hX⟩ g ↦ ?_⟩
  change g ∈ idealizer f
  induction g using induction_on_mul with
  | C r => exact hC r
  | X => exact hX
  | add p q hp hq => exact add_mem hp hq
  | mul p q hp hq => exact mul_mem hp hq

/-- Right invariance of `f` is equivalent to `idealizer f = ⊤`. -/
theorem isRightInvariant_iff_idealizer_eq_top {f : OreExtension σ δ} :
    IsRightInvariant f ↔ idealizer f = ⊤ :=
  ⟨fun h ↦ by ext g; simp [mem_idealizer_iff, h g],
    fun h g ↦ by have : g ∈ idealizer f := h ▸ trivial; exact this⟩

/-- The *eigenring* `E(f) = {u : PetitAlgebra hf hm | f * u.toOre ∈ Ideal.span {f}}`. -/
@[expose] def eigenring {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) : NonUnitalSubring (PetitAlgebra hf hm) where
  carrier := {u : PetitAlgebra hf hm | f * u.toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ))}
  mul_mem' {a b} ha hb := by
    change f * (a * b).toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    have hmul : (a * b).toOre = a.toOre * b.toOre - divByUnit (a.toOre * b.toOre) hf * f := by
      rw [PetitAlgebra.toOre_mul, eq_sub_iff_add_eq', divByUnit_mul_add_modByUnit]
    rw [hmul, mul_sub]
    refine Submodule.sub_mem _ ((idealizer f).mul_mem ha hb) ?_
    rw [← mul_assoc]
    exact Ideal.mem_span_singleton'.mpr ⟨f * divByUnit (a.toOre * b.toOre) hf, rfl⟩
  zero_mem' := by
    change f * (0 : PetitAlgebra hf hm).toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    rw [PetitAlgebra.toOre_zero, mul_zero]; exact Submodule.zero_mem _
  add_mem' {a b} ha hb := by
    change f * (a + b).toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    rw [PetitAlgebra.toOre_add, mul_add]; exact Submodule.add_mem _ ha hb
  neg_mem' {a} ha := by
    change f * (-a).toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ))
    rw [PetitAlgebra.toOre_neg, mul_neg]; exact Submodule.neg_mem _ ha

/-- Carrier set definition of `eigenring`. -/
theorem eigenring_def {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree) :
    (eigenring hf hm : Set (PetitAlgebra hf hm)) =
      {u : PetitAlgebra hf hm | f * u.toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ))} := rfl

@[simp, grind =]
theorem mem_eigenring_iff {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff}
    {hm : 1 ≤ f.natDegree} {u : PetitAlgebra hf hm} :
    u ∈ eigenring hf hm ↔ f * u.toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ)) := Iff.rfl

/-- `1` belongs to `eigenring hf hm`. -/
theorem one_mem_eigenring {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) : (1 : PetitAlgebra hf hm) ∈ eigenring hf hm := by
  rw [mem_eigenring_iff, PetitAlgebra.toOre_one, mul_one]
  exact Ideal.subset_span (Set.mem_singleton f)

/-- Associator criterion in `PetitAlgebra hf hm`: `(x * y) * z = x * (y * z)` iff
`divByUnit (x.toOre * y.toOre) hf * f * z.toOre ∈ Ideal.span {f}`. -/
theorem petit_mul_assoc_iff {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff}
    {hm : 1 ≤ f.natDegree} (x y z : PetitAlgebra hf hm) :
    x * y * z = x * (y * z) ↔
      divByUnit (x.toOre * y.toOre) hf * f * z.toOre ∈
        Ideal.span ({f} : Set (OreExtension σ δ)) := by
  have hxy : (x * y).toOre = x.toOre * y.toOre - divByUnit (x.toOre * y.toOre) hf * f := by
    rw [PetitAlgebra.toOre_mul, eq_sub_iff_add_eq', divByUnit_mul_add_modByUnit]
  have hlhs : (x * y * z).toOre =
      modByUnit (x.toOre * y.toOre * z.toOre) hf -
        modByUnit (divByUnit (x.toOre * y.toOre) hf * f * z.toOre) hf := by
    rw [PetitAlgebra.toOre_mul, hxy, sub_mul, modByUnit_sub]
  have hrhs : (x * (y * z)).toOre = modByUnit (x.toOre * y.toOre * z.toOre) hf := by
    rw [PetitAlgebra.toOre_mul, PetitAlgebra.toOre_mul, modByUnit_mul_modByUnit_right, mul_assoc]
  constructor
  · intro h
    have hto := congrArg PetitAlgebra.toOre h
    rw [hlhs, hrhs, sub_eq_self] at hto
    exact (modByUnit_eq_zero_iff _ hf).mp hto
  · intro h
    refine PetitAlgebra.ext ?_
    rw [hlhs, hrhs, (modByUnit_eq_zero_iff _ hf).mpr h, sub_zero]

/-- Every constant `toPetitC r` lies in the left nucleus of `PetitAlgebra hf hm`. -/
theorem toPetitC_mem_leftNucleus {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff}
    {hm : 1 ≤ f.natDegree} (r : R) :
    PetitAlgebra.toPetitC (hf := hf) (hm := hm) r ∈ NonAssocRing.leftNucleus (PetitAlgebra hf hm) :=
  NonAssocRing.mem_leftNucleus_iff_mul_assoc.mpr fun x y ↦ by
    rw [PetitAlgebra.toPetitC_mul_eq_smul, PetitAlgebra.toPetitC_mul_eq_smul, smul_mul_assoc]

/-- Every constant `toPetitC r` lies in the middle nucleus of `PetitAlgebra hf hm`. -/
theorem toPetitC_mem_middleNucleus {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff}
    {hm : 1 ≤ f.natDegree} (r : R) :
    PetitAlgebra.toPetitC (hf := hf) (hm := hm) r ∈
      NonAssocRing.middleNucleus (PetitAlgebra hf hm) := by
  refine NonAssocRing.mem_middleNucleus_iff_mul_assoc.mpr fun x y ↦ ?_
  rw [petit_mul_assoc_iff]
  have hdeg : (x.toOre * C r).natDegree < f.natDegree :=
    (natDegree_mul_le x.toOre (C r)).trans_lt (by simpa [natDegree_C] using x.natDegree_toOre_lt)
  have hq0 :
      divByUnit (x.toOre * (PetitAlgebra.toPetitC (hf := hf) (hm := hm) r).toOre) hf = 0 := by
    rw [PetitAlgebra.toOre_toPetitC]
    exact (eq_divByUnit_and_modByUnit_of_eq (s := 0) hf (by simp) (Or.inr hdeg)).1.symm
  rw [hq0, zero_mul, zero_mul]
  exact Submodule.zero_mem _

private theorem divByUnit_X_mul_X_pow_sub_one_eq_C_inv {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hm2 : 2 ≤ f.natDegree) :
    ∃ u : Rˣ, divByUnit (X * X ^ (f.natDegree - 1)) hf = C (u : R) := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
    exact ⟨1, Subsingleton.elim _ _⟩
  · rcases hf with ⟨v, hv⟩
    refine ⟨v⁻¹, ?_⟩
    have hpow : (X (σ := σ) (δ := δ)) * X ^ (f.natDegree - 1) = X ^ f.natDegree := by
      rw [← pow_succ', show f.natDegree - 1 + 1 = f.natDegree by omega]
    rw [hpow]
    set r := X (σ := σ) (δ := δ) ^ f.natDegree - C (↑v⁻¹ : R) * f
    have hdeg_r : r.natDegree < f.natDegree := by
      have hle : r.natDegree ≤ f.natDegree - 1 := by
        refine natDegree_le_iff.mpr fun j hj ↦ ?_
        rw [coeff_sub, coeff_C_mul]
        by_cases hjm : j = f.natDegree
        · subst j
          rw [X_pow_eq_monomial, coeff_monomial]
          simp only [↓reduceIte, ← leadingCoeff_def, ← hv, Units.inv_mul, sub_self]
        · have hjgt : f.natDegree < j := by omega
          rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; exact hjgt),
            coeff_eq_zero_of_natDegree_lt hjgt, mul_zero, sub_zero]
      omega
    exact (eq_divByUnit_and_modByUnit_of_eq (hq := ⟨v, hv⟩) (by simp [r]) (Or.inr hdeg_r)).1.symm

/-- **Petit's Right Nucleus Theorem**: for any ring `R` and any unit-leading Ore polynomial `f`
with `2 ≤ f.natDegree`, the right nucleus of `PetitAlgebra hf hm` equals `eigenring hf hm`. -/
theorem rightNucleus_eq_eigenring {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) :
    NonAssocRing.rightNucleus (PetitAlgebra hf hm) = eigenring hf hm := by
  ext z
  rw [NonAssocRing.mem_rightNucleus_iff_mul_assoc, mem_eigenring_iff]
  constructor
  · intro hz
    let x : PetitAlgebra hf hm := PetitAlgebra.t
    let y : PetitAlgebra hf hm := PetitAlgebra.ofOre (X ^ (f.natDegree - 1))
    have hxy := (petit_mul_assoc_iff x y z).mp (hz x y)
    have hy : y.toOre = X ^ (f.natDegree - 1) := by
      rcases subsingleton_or_nontrivial R with hsub | hnontriv
      · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
        exact Subsingleton.elim _ _
      · exact PetitAlgebra.toOre_ofOre_of_natDegree_lt (by rw [natDegree_X_pow]; omega)
    rw [PetitAlgebra.toOre_t hm2, hy] at hxy
    obtain ⟨u, hu⟩ := divByUnit_X_mul_X_pow_sub_one_eq_C_inv hf hm2
    rw [hu] at hxy
    have hmul : C (↑u⁻¹ : R) * (C (u : R) * f * z.toOre) ∈
        Ideal.span ({f} : Set (OreExtension σ δ)) := Ideal.mul_mem_left _ _ hxy
    simpa only [← mul_assoc, ← C_mul, Units.inv_mul, C_one, one_mul] using hmul
  · intro hz x y
    rw [petit_mul_assoc_iff, mul_assoc]
    exact Ideal.mul_mem_left _ _ hz

/-- **Associativity vs. Eigenring**: when `2 ≤ f.natDegree`, `PetitAlgebra hf hm` is associative
if and only if `eigenring hf hm = ⊤`. -/
theorem isAssociative_iff_eigenring_eq_top {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) :
    (∀ x y z : PetitAlgebra hf hm, x * y * z = x * (y * z)) ↔ eigenring hf hm = ⊤ := by
  rw [← rightNucleus_eq_eigenring hf hm hm2]
  constructor
  · intro hassoc
    ext z
    rw [NonAssocRing.mem_rightNucleus_iff_mul_assoc]
    exact ⟨fun _ ↦ trivial, fun _ x y ↦ hassoc x y z⟩
  · intro htop x y z
    have hz : z ∈ NonAssocRing.rightNucleus (PetitAlgebra hf hm) := htop ▸ trivial
    exact NonAssocRing.mem_rightNucleus_iff_mul_assoc.mp hz x y

/-- **Petit's Associativity Theorem**: when `2 ≤ f.natDegree`, `PetitAlgebra hf hm` is associative
if and only if `f` is right invariant. -/
theorem isAssociative_iff_isRightInvariant {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) :
    (∀ x y z : PetitAlgebra hf hm, x * y * z = x * (y * z)) ↔ IsRightInvariant f := by
  rw [isAssociative_iff_eigenring_eq_top hf hm hm2]
  constructor
  · intro htop
    rw [isRightInvariant_iff]
    refine ⟨fun r ↦ ?_, ?_⟩
    · have hr : PetitAlgebra.toPetitC (hf := hf) (hm := hm) r ∈ eigenring hf hm := htop ▸ trivial
      simpa only [mem_eigenring_iff, PetitAlgebra.toOre_toPetitC] using hr
    · have ht : PetitAlgebra.t (hf := hf) (hm := hm) ∈ eigenring hf hm := htop ▸ trivial
      simpa only [mem_eigenring_iff, PetitAlgebra.toOre_t hm2] using ht
  · intro hinv
    ext u
    simp [mem_eigenring_iff, hinv u.toOre]

/-- When `f` is right invariant, `PetitAlgebra hf hm` is an associative `Ring`. -/
@[expose, instance_reducible]
def ringOfIsRightInvariant {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hinv : IsRightInvariant f) : Ring (PetitAlgebra hf hm) where
  __ := (inferInstance : NonAssocRing (PetitAlgebra hf hm))
  mul_assoc x y z := by
    rw [petit_mul_assoc_iff, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hinv z.toOre)

/-- When `f` is right invariant, `PetitAlgebra hf hm` carries an associative `Algebra k` structure.
-/
@[expose, instance_reducible]
def algebraOfIsRightInvariant {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hinv : IsRightInvariant f) :
    @Algebra k (PetitAlgebra hf hm) _ (ringOfIsRightInvariant hf hm hinv).toSemiring :=
  let _ : Ring (PetitAlgebra hf hm) := ringOfIsRightInvariant hf hm hinv
  { algebraMap :=
      { toFun := fun c ↦ c • (1 : PetitAlgebra hf hm)
        map_one' := one_smul k _
        map_mul' := fun c d ↦ by
          change (c * d) • (1 : PetitAlgebra hf hm) = (c • 1) * (d • 1)
          rw [smul_mul_assoc, mul_smul_comm, mul_one, mul_smul]
        map_zero' := zero_smul k _
        map_add' := fun c d ↦ add_smul c d _ }
    commutes' := fun c x ↦ by
      change (c • 1) * x = x * (c • 1)
      rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    smul_def' := fun c x ↦ by
      change c • x = (c • 1) * x
      rw [smul_mul_assoc, one_mul] }

/-- **Power-associativity criterion for `t`**: when `2 ≤ f.natDegree`, `t` lies in the right
nucleus of `PetitAlgebra hf hm` if and only if
`(t * ofOre (X ^ (f.natDegree - 1))) * t = t * (ofOre (X ^ (f.natDegree - 1)) * t)`. -/
theorem mem_rightNucleus_t_iff_pow_assoc {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) :
    PetitAlgebra.t (hf := hf) (hm := hm) ∈ NonAssocRing.rightNucleus (PetitAlgebra hf hm) ↔
      (PetitAlgebra.t (hf := hf) (hm := hm) * PetitAlgebra.ofOre (X ^ (f.natDegree - 1))) *
          PetitAlgebra.t =
        PetitAlgebra.t *
          (PetitAlgebra.ofOre (X ^ (f.natDegree - 1)) * PetitAlgebra.t) := by
  constructor
  · intro ht
    exact NonAssocRing.mem_rightNucleus_iff_mul_assoc.mp ht _ _
  · intro hassoc
    rw [rightNucleus_eq_eigenring hf hm hm2, mem_eigenring_iff, PetitAlgebra.toOre_t hm2]
    have h := (petit_mul_assoc_iff
      (PetitAlgebra.t (hf := hf) (hm := hm))
      (PetitAlgebra.ofOre (hf := hf) (hm := hm) (X ^ (f.natDegree - 1)))
      (PetitAlgebra.t (hf := hf) (hm := hm))).mp hassoc
    have hy : (PetitAlgebra.ofOre (hf := hf) (hm := hm) (X ^ (f.natDegree - 1))).toOre =
        X ^ (f.natDegree - 1) := by
      rcases subsingleton_or_nontrivial R with hsub | hnontriv
      · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
        exact Subsingleton.elim _ _
      · exact PetitAlgebra.toOre_ofOre_of_natDegree_lt (by rw [natDegree_X_pow]; omega)
    rw [PetitAlgebra.toOre_t hm2, hy] at h
    obtain ⟨u, hu⟩ := divByUnit_X_mul_X_pow_sub_one_eq_C_inv hf hm2
    rw [hu] at h
    have hmul : C (↑u⁻¹ : R) * (C (u : R) * f * X) ∈
        Ideal.span ({f} : Set (OreExtension σ δ)) := Ideal.mul_mem_left _ _ h
    simpa only [← mul_assoc, ← C_mul, Units.inv_mul, C_one, one_mul] using hmul

/-- Associative unital `Ring` structure on `eigenring hf hm`. -/
instance instRingEigenring {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff}
    {hm : 1 ≤ f.natDegree} : Ring (eigenring hf hm) where
  __ := (inferInstance : NonUnitalNonAssocRing (eigenring hf hm))
  one := ⟨1, one_mem_eigenring hf hm⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_assoc a b c := Subtype.ext <| by
    change a.1 * b.1 * c.1 = a.1 * (b.1 * c.1)
    rw [petit_mul_assoc_iff, mul_assoc]
    exact Ideal.mul_mem_left _ _ c.2

/-- Left `OreExtension`-linear endomorphism of `OreExtension σ δ ⧸ Ideal.span {f}` given by right
multiplication by an eigenring element `u`. -/
@[expose] def rightMulQuotEnd {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff}
    {hm : 1 ≤ f.natDegree} (u : eigenring hf hm) :
    Module.End (OreExtension σ δ)
      (OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) :=
  Submodule.liftQ (Ideal.span ({f} : Set (OreExtension σ δ)))
    ((Ideal.span ({f} : Set (OreExtension σ δ))).mkQ.comp
      (LinearMap.mulRight (OreExtension σ δ) u.1.toOre))
    fun p hp ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ s u.2

@[simp, grind =]
theorem rightMulQuotEnd_mk {f : OreExtension σ δ} {hf : IsUnit f.leadingCoeff}
    {hm : 1 ≤ f.natDegree} (u : eigenring hf hm) (p : OreExtension σ δ) :
    rightMulQuotEnd u (Submodule.Quotient.mk p) = Submodule.Quotient.mk (p * u.1.toOre) := rfl

/-- **Eigenring Endomorphism Theorem**: `eigenring hf hm` is canonically ring-isomorphic to
`(Module.End (OreExtension σ δ) (OreExtension σ δ ⧸ Ideal.span {f}))ᵐᵒᵖ`. -/
@[expose] def eigenringEquivEndOp {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) :
    eigenring hf hm ≃+*
      (Module.End (OreExtension σ δ)
        (OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))))ᵐᵒᵖ where
  toFun u := MulOpposite.op (rightMulQuotEnd u)
  invFun φ :=
    ⟨PetitAlgebra.ofOre (Quotient.out (φ.unop (Submodule.Quotient.mk 1))), by
      rw [mem_eigenring_iff, PetitAlgebra.toOre_ofOre]
      set q := Quotient.out (φ.unop (Submodule.Quotient.mk (1 : OreExtension σ δ)))
      have hmk_q : (Submodule.Quotient.mk q :
          OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) =
          φ.unop (Submodule.Quotient.mk 1) := Submodule.Quotient.mk_out _
      have hfq : f * q ∈ Ideal.span ({f} : Set (OreExtension σ δ)) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← smul_eq_mul, Submodule.Quotient.mk_smul,
          hmk_q, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        have hf0 : (Submodule.Quotient.mk f :
            OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton f))
        rw [hf0, map_zero]
      have hmod : modByUnit q hf = q - divByUnit q hf * f := by
        rw [eq_sub_iff_add_eq', divByUnit_mul_add_modByUnit]
      rw [hmod, mul_sub]
      refine Submodule.sub_mem _ hfq ?_
      rw [← mul_assoc]
      exact Ideal.mem_span_singleton'.mpr ⟨f * divByUnit q hf, rfl⟩⟩
  left_inv u := Subtype.ext <| PetitAlgebra.ext <| by
    change modByUnit
      (Quotient.out (rightMulQuotEnd u (Submodule.Quotient.mk 1))) hf = u.1.toOre
    rw [rightMulQuotEnd_mk, one_mul]
    set q := Quotient.out (Submodule.Quotient.mk u.1.toOre :
      OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ)))
    have hdiff : q - u.1.toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ)) :=
      (Submodule.Quotient.eq (Ideal.span ({f} : Set (OreExtension σ δ)))).mp
        (Submodule.Quotient.mk_out _)
    have h0 : modByUnit (q - u.1.toOre) hf = 0 := (modByUnit_eq_zero_iff _ hf).mpr hdiff
    rw [modByUnit_sub, sub_eq_zero,
      modByUnit_of_eq_zero_or_natDegree_lt hf u.1.toOre_eq_zero_or_natDegree_lt] at h0
    exact h0
  right_inv φ := MulOpposite.unop_injective <| LinearMap.ext fun z ↦ by
    induction z using Submodule.Quotient.induction_on with
    | H p =>
      change Submodule.Quotient.mk (p * modByUnit
        (Quotient.out (φ.unop (Submodule.Quotient.mk 1))) hf) = φ.unop (Submodule.Quotient.mk p)
      set q := Quotient.out (φ.unop (Submodule.Quotient.mk (1 : OreExtension σ δ)))
      have hmod_eq : (Submodule.Quotient.mk (p * modByUnit q hf) :
          OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) =
          Submodule.Quotient.mk (p * q) := by
        rw [Submodule.Quotient.eq]
        have hq : modByUnit q hf = q - divByUnit q hf * f := by
          rw [eq_sub_iff_add_eq', divByUnit_mul_add_modByUnit]
        rw [hq, mul_sub, sub_sub_cancel_left, ← mul_assoc, ← neg_mul]
        exact Ideal.mem_span_singleton'.mpr ⟨-(p * divByUnit q hf), rfl⟩
      rw [hmod_eq, ← smul_eq_mul, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_out, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  map_add' u v := MulOpposite.unop_injective <| LinearMap.ext fun z ↦ by
    induction z using Submodule.Quotient.induction_on with
    | H p =>
      rw [MulOpposite.unop_op, MulOpposite.unop_add, MulOpposite.unop_op, MulOpposite.unop_op,
        LinearMap.add_apply, rightMulQuotEnd_mk, rightMulQuotEnd_mk, rightMulQuotEnd_mk]
      change Submodule.Quotient.mk (p * (u.1.toOre + v.1.toOre)) =
        Submodule.Quotient.mk (p * u.1.toOre) + Submodule.Quotient.mk (p * v.1.toOre)
      rw [mul_add, Submodule.Quotient.mk_add]
  map_mul' u v := MulOpposite.unop_injective <| LinearMap.ext fun z ↦ by
    induction z using Submodule.Quotient.induction_on with
    | H p =>
      change Submodule.Quotient.mk (p * (u.1 * v.1).toOre) =
        rightMulQuotEnd v (rightMulQuotEnd u (Submodule.Quotient.mk p))
      rw [rightMulQuotEnd_mk, rightMulQuotEnd_mk, Submodule.Quotient.eq, PetitAlgebra.toOre_mul]
      have hq : modByUnit (u.1.toOre * v.1.toOre) hf =
          u.1.toOre * v.1.toOre - divByUnit (u.1.toOre * v.1.toOre) hf * f := by
        rw [eq_sub_iff_add_eq', divByUnit_mul_add_modByUnit]
      rw [hq, mul_sub, mul_assoc p u.1.toOre v.1.toOre, sub_sub_cancel_left, ← mul_assoc,
        ← neg_mul]
      exact Ideal.mem_span_singleton'.mpr ⟨-(p * divByUnit (u.1.toOre * v.1.toOre) hf), rfl⟩

/-- Forward action of `eigenringEquivEndOp u` on a quotient class `Submodule.Quotient.mk p`. -/
@[simp, grind =]
theorem eigenringEquivEndOp_apply_mk {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (u : eigenring hf hm) (p : OreExtension σ δ) :
    (eigenringEquivEndOp hf hm u).unop (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (p * u.1.toOre) := rfl

end InvarianceAndNuclei

/-! ### 4. Concrete associative and nonassociative Petit algebra witnesses -/

section Witnesses

private theorem natDegree_X_sq_sub_C {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (a : R) :
    (X (σ := σ) (δ := δ) ^ 2 - C a).natDegree = 2 := by
  refine le_antisymm ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
  simp

private theorem leadingCoeff_X_sq_sub_C {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (a : R) :
    (X (σ := σ) (δ := δ) ^ 2 - C a).leadingCoeff = 1 := by
  rw [leadingCoeff_def, natDegree_X_sq_sub_C, coeff_sub, X_pow_eq_monomial, coeff_monomial,
    coeff_C]
  simp

/-- Positive witness: `f = X ^ 2 - C 2` in `ℚ[X; id, 0]` is right invariant and defines an
associative Petit algebra. -/
theorem isRightInvariant_and_associative_rat_X_sq_sub_two :
    let f : OreExtension (AlgHom.id ℚ ℚ) 0 := X ^ 2 - C (2 : ℚ)
    have hf : IsUnit f.leadingCoeff := by rw [leadingCoeff_X_sq_sub_C]; exact isUnit_one
    have hm : 1 ≤ f.natDegree := by rw [natDegree_X_sq_sub_C]; omega
    IsRightInvariant f ∧ ∀ x y z : PetitAlgebra hf hm, x * y * z = x * (y * z) := by
  intro f hf hm
  have hcomm : ∀ p q : OreExtension (AlgHom.id ℚ ℚ) 0, p * q = q * p :=
    mul_comm_iff.mpr ⟨fun a b ↦ mul_comm a b, rfl, rfl⟩
  have hinv : IsRightInvariant f := fun g ↦ by
    rw [hcomm f g]; exact Ideal.mem_span_singleton'.mpr ⟨g, rfl⟩
  have hm2 : 2 ≤ f.natDegree := by rw [natDegree_X_sq_sub_C]
  exact ⟨hinv, (isAssociative_iff_isRightInvariant hf hm hm2).mpr hinv⟩

/-- Negative witness (Dickson 1906 / Petit 1966): `f = X ^ 2 - C I` in `ℂ[X; conj, 0]` is not
right invariant and defines a genuinely nonassociative Petit algebra. -/
theorem not_isRightInvariant_and_not_associative_complex_conj_X_sq_sub_I :
    let f : OreExtension Complex.conjAe.toAlgHom 0 := X ^ 2 - C Complex.I
    have hf : IsUnit f.leadingCoeff := by rw [leadingCoeff_X_sq_sub_C]; exact isUnit_one
    have hm : 1 ≤ f.natDegree := by rw [natDegree_X_sq_sub_C]; omega
    ¬ IsRightInvariant f ∧ ¬ ∀ x y z : PetitAlgebra hf hm, x * y * z = x * (y * z) := by
  intro f hf hm
  have hm2 : 2 ≤ f.natDegree := by rw [natDegree_X_sq_sub_C]
  have hnot_inv : ¬ IsRightInvariant f := by
    intro hinv
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hinv X)
    have hX_ne : (X : OreExtension Complex.conjAe.toAlgHom 0) ≠ 0 := monic_X.ne_zero
    have hf_monic : f.Monic := leadingCoeff_X_sq_sub_C Complex.I
    have hf_ne : f ≠ 0 := hf_monic.ne_zero
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hq
      have hdeg := congrArg natDegree hq
      rw [natDegree_mul Complex.conjAe.injective hf_ne hX_ne, natDegree_X_sq_sub_C, natDegree_X,
        natDegree_zero] at hdeg
      omega
    have hq_deg : q.natDegree = 1 := by
      have hdeg := congrArg natDegree hq
      rw [natDegree_mul Complex.conjAe.injective hq_ne hf_ne,
        natDegree_mul Complex.conjAe.injective hf_ne hX_ne, natDegree_X_sq_sub_C, natDegree_X]
        at hdeg
      omega
    have hq_lc : coeff q 1 = 1 := by
      have hlc := congrArg leadingCoeff hq
      rw [hf_monic.leadingCoeff_mul q, monic_X.leadingCoeff_mul f, leadingCoeff_def, hq_deg,
        monic_iff.mp hf_monic] at hlc
      exact hlc
    set c : ℂ := coeff q 0
    have hq_eq : q = X + C c := by
      ext n
      match n with
      | 0 => simp [c, coeff_add, coeff_X, coeff_C]
      | 1 => simp [coeff_add, coeff_X, coeff_C, hq_lc]
      | n + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2), coeff_add, coeff_X,
          coeff_C]
        simp
    have hX_I : (X : OreExtension Complex.conjAe.toAlgHom 0) * C Complex.I =
        C (-Complex.I) * X := by
      rw [X_mul_C]
      change C ((starRingEnd ℂ) Complex.I) * X + C 0 = C (-Complex.I) * X
      simp
    have hlhs : q * f = X ^ 3 + C c * X ^ 2 + C Complex.I * X - C (c * Complex.I) := by
      rw [hq_eq, add_mul, mul_sub, mul_sub, ← pow_succ', ← C_mul, hX_I, map_neg, neg_mul,
        sub_neg_eq_add]
      abel
    have hrhs : f * X = X ^ 3 - C Complex.I * X := by rw [sub_mul, ← pow_succ]
    rw [hlhs, hrhs] at hq
    have hc1 := congrArg (fun p ↦ coeff p 1) hq
    have hX3 : coeff ((X : OreExtension Complex.conjAe.toAlgHom 0) ^ 3) 1 = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial]; simp
    have hcX2 : coeff (C c * (X : OreExtension Complex.conjAe.toAlgHom 0) ^ 2) 1 = 0 := by
      rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp
    have hCIX : coeff (C Complex.I * (X : OreExtension Complex.conjAe.toAlgHom 0)) 1 =
        Complex.I := by
      rw [← pow_one X, C_mul_X_pow_eq_monomial, coeff_monomial]; simp
    simp only [coeff_add, coeff_sub, hX3, hcX2, hCIX, coeff_C, Nat.one_ne_zero, ↓reduceIte,
      zero_add, sub_zero, zero_sub] at hc1
    have hI : (Complex.I : ℂ).im = (-Complex.I : ℂ).im := congrArg Complex.im hc1
    norm_num at hI
  exact ⟨hnot_inv, (isAssociative_iff_isRightInvariant hf hm hm2).not.mpr hnot_inv⟩

end Witnesses

end PaperLib.OreExtension
