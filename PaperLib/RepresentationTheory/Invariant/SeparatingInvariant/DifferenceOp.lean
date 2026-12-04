module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Polynomial Difference Operators, Monomial Cancellation, and Lucas Base-p Helpers

Reusable infrastructure for multivariate polynomial difference operators `Δ_σ = σ - 1` associated
to an `R`-algebra endomorphism `σ` of `MvPolynomial κ R`, the monomial "appears in" and "lies
above" relations, the cancellation lemma for `σ`-invariant polynomials, the Frobenius power
identity `(σ - 1) ^ (p ^ s) = σ ^ (p ^ s) - 1` in prime characteristic `p`, and Lucas's theorem
helpers for explicit base-`p` expansions and prime-power binomial coefficients.

## Main definitions

* `PaperLib.MvPolynomial.AppearsIn`: predicate that a monomial exponent `M` has nonzero
  coefficient in a multivariate polynomial `f`.
* `PaperLib.MvPolynomial.algHomIterate`: iterated `R`-algebra endomorphism `σ ^ n` defined
  recursively via `AlgHom.id` and `AlgHom.comp`.
* `PaperLib.MvPolynomial.diffOp`: the `R`-linear difference operator `Δ_σ = σ - id`.
* `PaperLib.MvPolynomial.LiesAbove`: predicate that `M'` appears in `diffOp σ (monomial M 1)`.

## Main results

* `PaperLib.MvPolynomial.coeff_diffOp_eq_sum`,
  `PaperLib.MvPolynomial.coeff_diffOp_eq_sum_of_subset`: monomial-by-monomial and finite-subset
  expansions of `(diffOp σ f).coeff M'`.
* `PaperLib.MvPolynomial.sum_coeff_mul_coeff_diffOp_eq_zero`,
  `PaperLib.MvPolynomial.add_mul_coeff_diffOp_eq_zero_of_subset`: finite-subset and two-monomial
  coefficient cancellation identities for `σ`-invariant polynomials.
* `PaperLib.MvPolynomial.exists_ne_appearsIn_of_diffOp_eq_zero`,
  `PaperLib.MvPolynomial.exists_ne_appearsIn_and_liesAbove`: monomial cancellation lemma for
  polynomials annihilated by `diffOp σ` (in particular, `σ`-invariant polynomials) over rings
  with `NoZeroDivisors`.
* `PaperLib.MvPolynomial.diffOp_pow_char_pow`,
  `PaperLib.MvPolynomial.algHomIterate_char_pow_apply`: Frobenius power identity
  `(diffOp σ) ^ (p ^ s) = diffOp (algHomIterate σ (p ^ s))` in prime characteristic `p`.
* `PaperLib.Nat.sum_Iic_mul_pow_lt`, `PaperLib.Nat.sum_Iic_mul_pow_div_mod`: upper bound and
  base-`p` digit extraction for finite sums `∑ i ∈ Finset.Iic m, c i * p ^ i` with
  `∀ i ≤ m, c i < p`.
* `PaperLib.Nat.choose_modEq_prod_Iic_of_basePExpansion`,
  `PaperLib.Nat.cast_choose_eq_prod_Iic_of_basePExpansion`: Lucas's theorem for explicit base-`p`
  expansions and its cast into commutative semirings of characteristic `p`.
* `PaperLib.Nat.choose_pow_modEq_div_pow_mod`,
  `PaperLib.Nat.cast_choose_pow_ne_zero_of_div_mod_ne_zero`: unconditional prime-power binomial
  congruence `a.choose (p ^ t) ≡ a / p ^ t % p [MOD p]` and nonzero cast criterion in
  characteristic `p`.
* `PaperLib.Nat.exists_pow_dvd_and_div_mod_ne_zero_of_not_pow_dvd`,
  `PaperLib.Nat.not_pow_dvd_sub_of_pow_dvd_of_lt`: base-`p` divisibility and guarded subtraction
  helpers.

## References

* H. E. A. Eddy Campbell and David L. Wehlau, *Modular Invariant Theory*, Springer, 2011,
  doi:10.1007/978-3-642-17404-9.
* Gregor Kemper, *Separating invariants*, Journal of Symbolic Computation, 2009,
  doi:10.1016/j.jsc.2008.02.012.
* Mátyás Domokos, *Typical separating invariants*, Transformation Groups, 2007,
  doi:10.1007/s00031-005-1131-4.
* Harm Derksen and Gregor Kemper, *Computational Invariant Theory*, Springer, 2002,
  doi:10.1007/978-3-662-04958-7.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section CommSemiring

variable {κ R : Type*} [CommSemiring R]

/-- A monomial exponent `M` appears in a multivariate polynomial `f` if the coefficient of `M`
in `f` is nonzero. -/
def AppearsIn (M : κ →₀ ℕ) (f : MvPolynomial κ R) : Prop :=
  f.coeff M ≠ 0

lemma appearsIn_def (M : κ →₀ ℕ) (f : MvPolynomial κ R) :
    AppearsIn M f = (f.coeff M ≠ 0) := by
  rw [AppearsIn]

@[simp, grind =]
lemma appearsIn_iff {M : κ →₀ ℕ} {f : MvPolynomial κ R} :
    AppearsIn M f ↔ f.coeff M ≠ 0 :=
  Iff.rfl

/-- `AppearsIn M f` holds iff `M` lies in `f.support`. -/
lemma appearsIn_iff_mem_support {M : κ →₀ ℕ} {f : MvPolynomial κ R} :
    AppearsIn M f ↔ M ∈ f.support :=
  mem_support_iff.symm

/-- No monomial appears in the zero polynomial. -/
lemma not_appearsIn_zero (M : κ →₀ ℕ) :
    ¬ AppearsIn M (0 : MvPolynomial κ R) := by
  simp

lemma appearsIn_monomial_self_iff (M : κ →₀ ℕ) {c : R} :
    AppearsIn M (monomial M c) ↔ c ≠ 0 := by
  classical
  simp [coeff_monomial]

/-- A monomial with nonzero coefficient appears in itself. -/
lemma appearsIn_monomial_self (M : κ →₀ ℕ) {c : R} (hc : c ≠ 0) :
    AppearsIn M (monomial M c) :=
  (appearsIn_monomial_self_iff M).mpr hc

lemma appearsIn_smul_iff [NoZeroDivisors R] {c : R} {M : κ →₀ ℕ} {f : MvPolynomial κ R} :
    AppearsIn M (c • f) ↔ c ≠ 0 ∧ AppearsIn M f := by
  simp [smul_eq_mul]

/-- Over a nontrivial semiring, every monomial exponent appears in some polynomial. -/
lemma exists_appearsIn [Nontrivial R] (M : κ →₀ ℕ) :
    ∃ f : MvPolynomial κ R, AppearsIn M f :=
  ⟨monomial M 1, appearsIn_monomial_self M one_ne_zero⟩

/-- Every monomial exponent fails to appear in the zero polynomial. -/
lemma exists_not_appearsIn (M : κ →₀ ℕ) :
    ∃ f : MvPolynomial κ R, ¬ AppearsIn M f :=
  ⟨0, not_appearsIn_zero M⟩

/-- The `n`-th iterate of an `R`-algebra endomorphism `σ` of `MvPolynomial κ R`, packaged as an
`R`-algebra endomorphism. -/
noncomputable def algHomIterate (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) :
    ℕ → MvPolynomial κ R →ₐ[R] MvPolynomial κ R
  | 0 => AlgHom.id R (MvPolynomial κ R)
  | n + 1 => σ.comp (algHomIterate σ n)

@[simp]
lemma algHomIterate_zero (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) :
    algHomIterate σ 0 = AlgHom.id R (MvPolynomial κ R) := by
  rw [algHomIterate]

@[simp]
lemma algHomIterate_succ (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (n : ℕ) :
    algHomIterate σ (n + 1) = σ.comp (algHomIterate σ n) := by
  rw [algHomIterate]

lemma algHomIterate_one (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) :
    algHomIterate σ 1 = σ :=
  AlgHom.comp_id σ

/-- Iterating an algebra endomorphism `m + n` times is composing the `m`-th and `n`-th iterates. -/
lemma algHomIterate_add (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (m n : ℕ) :
    algHomIterate σ (m + n) = (algHomIterate σ m).comp (algHomIterate σ n) := by
  induction m with
  | zero => simp [AlgHom.id_comp]
  | succ m ih =>
    rw [Nat.succ_add, algHomIterate_succ, ih, algHomIterate_succ, AlgHom.comp_assoc]

/-- The `n`-th iterate `algHomIterate σ n` agrees with the `Module.End` / `End` power `σ ^ n`. -/
lemma algHomIterate_eq_pow (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (n : ℕ) :
    algHomIterate σ n = σ ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [algHomIterate_succ, ih, pow_succ']
    rfl

lemma algHomIterate_apply (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (n : ℕ)
    (f : MvPolynomial κ R) :
    algHomIterate σ n f = (⇑σ)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [algHomIterate_succ, AlgHom.comp_apply, ih, Function.iterate_succ_apply']

@[simp]
lemma toLinearMap_algHomIterate (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (n : ℕ) :
    (algHomIterate σ n).toLinearMap = (σ.toLinearMap : Module.End R (MvPolynomial κ R)) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine LinearMap.ext fun f ↦ ?_
    rw [algHomIterate_succ, AlgHom.toLinearMap_apply, AlgHom.comp_apply, pow_succ',
      mul_apply_eq_comp, ← ih, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]

end CommSemiring

section CommRing

variable {κ R : Type*} [CommRing R]

/-- Given an `R`-algebra endomorphism `σ` of `MvPolynomial κ R`, the difference operator
`Δ_σ = σ - id` is the `R`-linear map sending `f` to `σ f - f`. -/
noncomputable def diffOp (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) :
    MvPolynomial κ R →ₗ[R] MvPolynomial κ R :=
  σ.toLinearMap - LinearMap.id

lemma diffOp_def (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) :
    diffOp σ = σ.toLinearMap - LinearMap.id := by
  rw [diffOp]

@[simp, grind =]
lemma diffOp_apply (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (f : MvPolynomial κ R) :
    diffOp σ f = σ f - f := by
  rw [diffOp]
  rfl

@[grind =]
lemma diffOp_eq_zero_iff (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (f : MvPolynomial κ R) :
    diffOp σ f = 0 ↔ σ f = f :=
  sub_eq_zero

lemma coeff_diffOp_apply (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (f : MvPolynomial κ R)
    (M' : κ →₀ ℕ) :
    (diffOp σ f).coeff M' = (σ f).coeff M' - f.coeff M' :=
  (lcoeff R M').map_sub (σ f) f

/-- Monomial-by-monomial expansion of `(diffOp σ f).coeff M'` over `f.support`. -/
lemma coeff_diffOp_eq_sum (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R)
    (f : MvPolynomial κ R) (M' : κ →₀ ℕ) :
    (diffOp σ f).coeff M' =
      ∑ M ∈ f.support, f.coeff M * (diffOp σ (monomial M 1)).coeff M' := by
  conv_lhs => rw [as_sum f]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hsmul : (monomial M (f.coeff M) : MvPolynomial κ R) = f.coeff M • monomial M 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, coeff_smul, smul_eq_mul]

/-- A monomial exponent `M` lies above `M'` with respect to an `R`-algebra endomorphism `σ` if
`M'` appears in `diffOp σ (monomial M 1) = σ (monomial M 1) - monomial M 1`. -/
def LiesAbove (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (M M' : κ →₀ ℕ) : Prop :=
  AppearsIn M' (diffOp σ (monomial M 1))

lemma liesAbove_def (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (M M' : κ →₀ ℕ) :
    LiesAbove σ M M' = AppearsIn M' (diffOp σ (monomial M 1)) := by
  rw [LiesAbove]

@[simp, grind =]
lemma liesAbove_iff {σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R} {M M' : κ →₀ ℕ} :
    LiesAbove σ M M' ↔ (σ (monomial M 1) - monomial M 1).coeff M' ≠ 0 :=
  Iff.rfl

/-- For distinct monomials `M ≠ M'`, `M` lies above `M'` iff `M'` has nonzero coefficient in
`σ (monomial M 1)`. -/
lemma liesAbove_of_ne {σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R} {M M' : κ →₀ ℕ}
    (hne : M ≠ M') :
    LiesAbove σ M M' ↔ (σ (monomial M 1)).coeff M' ≠ 0 := by
  classical
  simp [coeff_monomial, hne]

/-- No monomial lies above another with respect to the identity endomorphism. -/
lemma not_liesAbove_id (M M' : κ →₀ ℕ) :
    ¬ LiesAbove (AlgHom.id R (MvPolynomial κ R)) M M' := by
  simp

/-- Over a nontrivial ring with nonempty variable index type, some endomorphism witnesses
`LiesAbove`. -/
lemma exists_liesAbove [Nontrivial R] [Nonempty κ] :
    ∃ (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (M M' : κ →₀ ℕ), LiesAbove σ M M' := by
  classical
  obtain ⟨v⟩ := ‹Nonempty κ›
  refine ⟨aeval (fun w ↦ X w + 1), Finsupp.single v 1, 0, ?_⟩
  have hne : Finsupp.single v 1 ≠ (0 : κ →₀ ℕ) :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  rw [liesAbove_of_ne hne]
  have heval :
      aeval (fun w : κ ↦ (X w + 1 : MvPolynomial κ R)) (monomial (Finsupp.single v 1) (1 : R)) =
        X v + 1 := by
    rw [← X, aeval_X]
  rw [heval]
  simp [coeff_X, hne]

/-- The identity endomorphism witnesses that `LiesAbove` can fail for any pair `(M, M')`. -/
lemma exists_not_liesAbove (M M' : κ →₀ ℕ) :
    ∃ σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R, ¬ LiesAbove σ M M' :=
  ⟨AlgHom.id R (MvPolynomial κ R), not_liesAbove_id M M'⟩

/-- If every monomial exponent `N` appearing in `f` that lies above `M'` belongs to a finite set
`S`, then `(diffOp σ f).coeff M'` can be computed by summing over `S`. -/
lemma coeff_diffOp_eq_sum_of_subset (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R)
    (f : MvPolynomial κ R) (M' : κ →₀ ℕ) (S : Finset (κ →₀ ℕ))
    (hS : ∀ N, AppearsIn N f → LiesAbove σ N M' → N ∈ S) :
    (diffOp σ f).coeff M' =
      ∑ N ∈ S, f.coeff N * (diffOp σ (monomial N 1)).coeff M' := by
  classical
  rw [coeff_diffOp_eq_sum]
  have h1 :
      ∑ N ∈ f.support, f.coeff N * (diffOp σ (monomial N 1)).coeff M' =
        ∑ N ∈ f.support ∪ S, f.coeff N * (diffOp σ (monomial N 1)).coeff M' := by
    refine Finset.sum_subset Finset.subset_union_left fun N _ hN ↦ ?_
    rw [notMem_support_iff.mp hN, zero_mul]
  have h2 :
      ∑ N ∈ S, f.coeff N * (diffOp σ (monomial N 1)).coeff M' =
        ∑ N ∈ f.support ∪ S, f.coeff N * (diffOp σ (monomial N 1)).coeff M' := by
    refine Finset.sum_subset Finset.subset_union_right fun N _ hN_S ↦ ?_
    by_cases hN_app : AppearsIn N f
    · have hnot : ¬ LiesAbove σ N M' := fun hab ↦ hN_S (hS N hN_app hab)
      rw [liesAbove_def, appearsIn_iff, not_not] at hnot
      rw [hnot, mul_zero]
    · rw [appearsIn_iff, not_not] at hN_app
      rw [hN_app, zero_mul]
  exact h1.trans h2.symm

/-- For a `σ`-invariant polynomial `f`, if every monomial appearing in `f` and lying above `M'`
belongs to a finite set `S`, then the weighted sum of `diffOp σ` coefficients over `S` vanishes. -/
theorem sum_coeff_mul_coeff_diffOp_eq_zero {σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R}
    {f : MvPolynomial κ R} {M' : κ →₀ ℕ} {S : Finset (κ →₀ ℕ)}
    (hinv : σ f = f) (hS : ∀ N, AppearsIn N f → LiesAbove σ N M' → N ∈ S) :
    ∑ N ∈ S, f.coeff N * (diffOp σ (monomial N 1)).coeff M' = 0 := by
  rw [← coeff_diffOp_eq_sum_of_subset σ f M' S hS, (diffOp_eq_zero_iff σ f).mpr hinv]
  simp

/-- Two-monomial cancellation: if `f` is `σ`-invariant and every monomial appearing in `f` and
lying above `M'` is either `M₁` or `M₂` (with `M₁ ≠ M₂`), then the two contributions to
`(diffOp σ f).coeff M'` cancel. -/
theorem add_mul_coeff_diffOp_eq_zero_of_subset {σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R}
    {f : MvPolynomial κ R} {M₁ M₂ M' : κ →₀ ℕ} (hinv : σ f = f) (hne : M₁ ≠ M₂)
    (hsub : ∀ N, AppearsIn N f → LiesAbove σ N M' → N = M₁ ∨ N = M₂) :
    f.coeff M₁ * (diffOp σ (monomial M₁ 1)).coeff M' +
      f.coeff M₂ * (diffOp σ (monomial M₂ 1)).coeff M' = 0 := by
  classical
  have hsum := sum_coeff_mul_coeff_diffOp_eq_zero (S := ({M₁, M₂} : Finset (κ →₀ ℕ))) hinv
    (fun N hN hab ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsub N hN hab)
  simpa [Finset.sum_pair hne] using hsum

/-- Cancellation lemma for polynomials annihilated by `diffOp σ`: over a commutative ring `R`
without zero divisors, if `diffOp σ f = 0`, a monomial `M` appears in `f`, and `M` lies above
`M'` with respect to `σ`, then there exists another monomial `M'' ≠ M` appearing in `f` that
also lies above `M'`. -/
theorem exists_ne_appearsIn_of_diffOp_eq_zero [NoZeroDivisors R]
    {σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R} {f : MvPolynomial κ R} {M M' : κ →₀ ℕ}
    (hΔ : diffOp σ f = 0) (hM : AppearsIn M f) (habove : LiesAbove σ M M') :
    ∃ M'' ≠ M, AppearsIn M'' f ∧ LiesAbove σ M'' M' := by
  by_contra! hno
  have hsum : (diffOp σ f).coeff M' = 0 := by simp [hΔ]
  rw [coeff_diffOp_eq_sum_of_subset σ f M' {M} (fun N hN hab ↦ ?_)] at hsum
  · rw [Finset.sum_singleton] at hsum
    exact mul_ne_zero hM habove hsum
  · rw [Finset.mem_singleton]
    by_contra hne
    exact hno N hne hN hab

/-- Cancellation lemma for `σ`-invariant polynomials: over a commutative ring `R` without zero
divisors, if `σ f = f`, a monomial `M` appears in `f`, and `M` lies above `M'`, then there exists
another monomial `M'' ≠ M` appearing in `f` that also lies above `M'`. -/
theorem exists_ne_appearsIn_and_liesAbove [NoZeroDivisors R]
    {σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R} {f : MvPolynomial κ R} {M M' : κ →₀ ℕ}
    (hinv : σ f = f) (hM : AppearsIn M f) (habove : LiesAbove σ M M') :
    ∃ M'' ≠ M, AppearsIn M'' f ∧ LiesAbove σ M'' M' :=
  exists_ne_appearsIn_of_diffOp_eq_zero ((diffOp_eq_zero_iff σ f).mpr hinv) hM habove

private lemma algebraMap_end_injective :
    Function.Injective (algebraMap R (Module.End R (MvPolynomial κ R))) := by
  intro r₁ r₂ h
  have h1 := congrArg (fun φ : Module.End R (MvPolynomial κ R) ↦ (φ 1).coeff 0) h
  simpa [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one] using h1

/-- Frobenius power identity for the difference operator: in prime characteristic `p`,
`(diffOp σ) ^ (p ^ s) = diffOp (algHomIterate σ (p ^ s))` as elements of
`Module.End R (MvPolynomial κ R)`. -/
theorem diffOp_pow_char_pow {p : ℕ} [Fact p.Prime] [CharP R p]
    (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (s : ℕ) :
    (diffOp σ) ^ (p ^ s) = diffOp (algHomIterate σ (p ^ s)) := by
  have hchar : CharP (Module.End R (MvPolynomial κ R)) p :=
    charP_of_injective_algebraMap (algebraMap_end_injective (κ := κ) (R := R)) p
  have hsub : (diffOp σ : Module.End R (MvPolynomial κ R)) = σ.toLinearMap - 1 := rfl
  rw [hsub, sub_pow_char_pow_of_commute (p := p) (n := s) (Commute.one_right _), one_pow,
    ← toLinearMap_algHomIterate]
  rfl

/-- Applying the `p ^ s`-th iterate of an algebra endomorphism `σ` in prime characteristic `p`
adds `(diffOp σ) ^ (p ^ s)` to the identity. -/
theorem algHomIterate_char_pow_apply {p : ℕ} [Fact p.Prime] [CharP R p]
    (σ : MvPolynomial κ R →ₐ[R] MvPolynomial κ R) (s : ℕ) (f : MvPolynomial κ R) :
    algHomIterate σ (p ^ s) f = f + ((diffOp σ) ^ (p ^ s)) f := by
  have h := LinearMap.congr_fun (diffOp_pow_char_pow (p := p) σ s) f
  rw [diffOp_apply] at h
  exact (eq_sub_iff_add_eq'.mp h).symm

end CommRing

end PaperLib.MvPolynomial

namespace PaperLib.Nat

open _root_.Nat Finset

/-- Upper bound for a base-`p` expansion of length `m + 1`: if `c i < p` for all `i ≤ m`, then
`∑ i ∈ Iic m, c i * p ^ i < p ^ (m + 1)`. -/
theorem sum_Iic_mul_pow_lt {p m : ℕ} {c : ℕ → ℕ} (hc : ∀ i ≤ m, c i < p) :
    (∑ i ∈ Iic m, c i * p ^ i) < p ^ (m + 1) := by
  induction m with
  | zero =>
    rw [← _root_.Nat.range_succ_eq_Iic, range_one, sum_singleton, pow_zero, mul_one, pow_one]
    exact hc 0 le_rfl
  | succ m ih =>
    rw [← _root_.Nat.range_succ_eq_Iic, sum_range_succ, _root_.Nat.range_succ_eq_Iic]
    have h1 : (∑ x ∈ Iic m, c x * p ^ x) < p ^ (m + 1) :=
      ih fun i hi ↦ hc i (_root_.Nat.le_succ_of_le hi)
    have h2 : c (m + 1) + 1 ≤ p := hc (m + 1) le_rfl
    have h3 : (c (m + 1) + 1) * p ^ (m + 1) ≤ p * p ^ (m + 1) :=
      _root_.Nat.mul_le_mul_right _ h2
    calc (∑ x ∈ Iic m, c x * p ^ x) + c (m + 1) * p ^ (m + 1)
        < p ^ (m + 1) + c (m + 1) * p ^ (m + 1) := _root_.Nat.add_lt_add_right h1 _
      _ = (c (m + 1) + 1) * p ^ (m + 1) := by ring
      _ ≤ p * p ^ (m + 1) := h3
      _ = p ^ (m + 2) := by ring

/-- Base-`p` digit extraction: if `c i < p` for all `i ≤ m` and `k ≤ m`, then the `k`-th base-`p`
digit of `∑ i ∈ Iic m, c i * p ^ i` is `c k`. -/
theorem sum_Iic_mul_pow_div_mod {p m : ℕ} {c : ℕ → ℕ} (hc : ∀ i ≤ m, c i < p) {k : ℕ}
    (hk : k ≤ m) :
    (∑ i ∈ Iic m, c i * p ^ i) / p ^ k % p = c k := by
  have hp : 0 < p := lt_of_le_of_lt (_root_.Nat.zero_le _) (hc k hk)
  induction m with
  | zero =>
    have hk0 : k = 0 := _root_.Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [← _root_.Nat.range_succ_eq_Iic, range_one, sum_singleton, pow_zero, mul_one,
      _root_.Nat.div_one, _root_.Nat.mod_eq_of_lt (hc 0 le_rfl)]
  | succ m ih =>
    rw [← _root_.Nat.range_succ_eq_Iic, sum_range_succ, _root_.Nat.range_succ_eq_Iic]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hlt_sum : (∑ x ∈ Iic m, c x * p ^ x) < p ^ (m + 1) :=
        sum_Iic_mul_pow_lt fun i hi ↦ hc i (_root_.Nat.le_succ_of_le hi)
      rw [_root_.Nat.add_mul_div_right _ _ (pow_pos hp (m + 1)), _root_.Nat.div_eq_of_lt hlt_sum,
        zero_add, _root_.Nat.mod_eq_of_lt (hc (m + 1) le_rfl)]
    · have hpow : c (m + 1) * p ^ (m + 1) = (c (m + 1) * p ^ (m - k) * p) * p ^ k := by
        have hexp : m + 1 = m - k + 1 + k := by omega
        rw [hexp, pow_add, pow_succ, ← mul_assoc, ← mul_assoc]
      rw [hpow, _root_.Nat.add_mul_div_right _ _ (pow_pos hp k), _root_.Nat.add_mul_mod_self_right]
      exact ih (fun i hi ↦ hc i (_root_.Nat.le_succ_of_le hi)) (_root_.Nat.lt_succ_iff.mp hlt)

/-- Lucas's theorem for explicit base-`p` expansions: if `p` is prime and
`t = ∑ i ∈ Iic m, c i * p ^ i`, `s = ∑ i ∈ Iic m, d i * p ^ i` with `c i < p` and `d i < p` for
all `i ≤ m`, then `t.choose s ≡ ∏ i ∈ Iic m, (c i).choose (d i) [MOD p]`. -/
theorem choose_modEq_prod_Iic_of_basePExpansion {p m t s : ℕ} [Fact p.Prime] {c d : ℕ → ℕ}
    (ht : t = ∑ i ∈ Iic m, c i * p ^ i) (hs : s = ∑ i ∈ Iic m, d i * p ^ i)
    (hc : ∀ i ≤ m, c i < p) (hd : ∀ i ≤ m, d i < p) :
    t.choose s ≡ ∏ i ∈ Iic m, (c i).choose (d i) [MOD p] := by
  have ht_lt : t < p ^ (m + 1) := ht ▸ sum_Iic_mul_pow_lt hc
  have hs_lt : s < p ^ (m + 1) := hs ▸ sum_Iic_mul_pow_lt hd
  have hlucas := Choose.choose_modEq_prod_range_choose_nat (p := p) ht_lt hs_lt
  rw [_root_.Nat.range_succ_eq_Iic] at hlucas
  refine hlucas.trans ?_
  have hprod :
      ∏ i ∈ Iic m, (t / p ^ i % p).choose (s / p ^ i % p) =
        ∏ i ∈ Iic m, (c i).choose (d i) := by
    refine prod_congr rfl fun i hi ↦ ?_
    rw [mem_Iic] at hi
    rw [ht, sum_Iic_mul_pow_div_mod hc hi, hs, sum_Iic_mul_pow_div_mod hd hi]
  rw [hprod]

/-- Cast version of Lucas's theorem into any commutative semiring `R` of prime characteristic `p`:
if `t = ∑ i ∈ Iic m, c i * p ^ i` and `s = ∑ i ∈ Iic m, d i * p ^ i` with `c i, d i < p` for all
`i ≤ m`, then `(t.choose s : R) = ∏ i ∈ Iic m, ((c i).choose (d i) : R)`. -/
theorem cast_choose_eq_prod_Iic_of_basePExpansion {R : Type*} [CommSemiring R]
    {p m t s : ℕ} [Fact p.Prime] [CharP R p] {c d : ℕ → ℕ}
    (ht : t = ∑ i ∈ Iic m, c i * p ^ i) (hs : s = ∑ i ∈ Iic m, d i * p ^ i)
    (hc : ∀ i ≤ m, c i < p) (hd : ∀ i ≤ m, d i < p) :
    ((t.choose s : ℕ) : R) = ∏ i ∈ Iic m, (((c i).choose (d i) : ℕ) : R) := by
  rw [← _root_.Nat.cast_prod]
  exact CharP.natCast_eq_natCast' R p (choose_modEq_prod_Iic_of_basePExpansion ht hs hc hd)

/-- Unconditional prime-power binomial congruence: for any prime `p` and any `a, t : ℕ`,
`a.choose (p ^ t) ≡ a / p ^ t % p [MOD p]`. -/
theorem choose_pow_modEq_div_pow_mod {p t a : ℕ} [hp : Fact p.Prime] :
    a.choose (p ^ t) ≡ a / p ^ t % p [MOD p] := by
  induction t generalizing a with
  | zero =>
    rw [pow_zero, _root_.Nat.choose_one_right, _root_.Nat.div_one]
    exact (_root_.Nat.mod_modEq a p).symm
  | succ t ih =>
    have hstep : a.choose (p ^ (t + 1)) ≡
        (a % p).choose (p ^ (t + 1) % p) * (a / p).choose (p ^ (t + 1) / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hmod : p ^ (t + 1) % p = 0 := by
      rw [pow_succ, _root_.Nat.mul_mod_left]
    have hdiv : p ^ (t + 1) / p = p ^ t := by
      rw [pow_succ, _root_.Nat.mul_div_cancel _ hp.out.pos]
    rw [hmod, hdiv, _root_.Nat.choose_zero_right, one_mul] at hstep
    refine hstep.trans ?_
    simpa [pow_succ', _root_.Nat.div_div_eq_div_mul] using ih (a := a / p)

/-- In any additive monoid with one of prime characteristic `p` (in particular, any commutative
ring of characteristic `p`), if `(a / p ^ t) % p ≠ 0`, then `((a.choose (p ^ t) : ℕ) : R) ≠ 0`. -/
theorem cast_choose_pow_ne_zero_of_div_mod_ne_zero {R : Type*} [AddMonoidWithOne R]
    {p t a : ℕ} [hp : Fact p.Prime] [CharP R p] (hmod : a / p ^ t % p ≠ 0) :
    ((a.choose (p ^ t) : ℕ) : R) ≠ 0 := by
  have hcast : ((a.choose (p ^ t) : ℕ) : R) = ((a / p ^ t % p : ℕ) : R) :=
    CharP.natCast_eq_natCast' R p (choose_pow_modEq_div_pow_mod (p := p))
  rw [hcast, Ne, CharP.cast_eq_zero_iff R p]
  intro hdvd_mod
  exact hmod (_root_.Nat.eq_zero_of_dvd_of_lt hdvd_mod (_root_.Nat.mod_lt _ hp.out.pos))

/-- If `¬ p ^ s ∣ a` (which automatically entails `a ≠ 0`), then there exists `t < s` such that
`p ^ t ∣ a` and `(a / p ^ t) % p ≠ 0`. -/
theorem exists_pow_dvd_and_div_mod_ne_zero_of_not_pow_dvd {p s a : ℕ} (hndvd : ¬ p ^ s ∣ a) :
    ∃ t < s, p ^ t ∣ a ∧ a / p ^ t % p ≠ 0 := by
  induction s with
  | zero =>
    rw [pow_zero] at hndvd
    exact absurd (one_dvd a) hndvd
  | succ s ih =>
    by_cases hs : p ^ s ∣ a
    · refine ⟨s, _root_.Nat.lt_succ_self s, hs, ?_⟩
      intro hmod
      apply hndvd
      obtain ⟨k, hk⟩ := _root_.Nat.dvd_of_mod_eq_zero hmod
      have ha : a = p ^ s * (a / p ^ s) := (_root_.Nat.mul_div_cancel' hs).symm
      rw [ha, hk, pow_succ, ← mul_assoc]
      exact dvd_mul_right (p ^ s * p) k
    · obtain ⟨t, hts, htdvd, htmod⟩ := ih hs
      exact ⟨t, _root_.Nat.lt_succ_of_lt hts, htdvd, htmod⟩

/-- Guarded `ℕ` subtraction divisibility lemma: if `p ^ t ∣ a`, `0 < d < p ^ t`, and `p ^ t ≤ a`
(ensuring `a - d` does not truncate at `0`), then `¬ p ^ t ∣ (a - d)`. -/
theorem not_pow_dvd_sub_of_pow_dvd_of_lt {p t a d : ℕ} (hdvd : p ^ t ∣ a)
    (hd_pos : 0 < d) (hd_lt : d < p ^ t) (hle : p ^ t ≤ a) :
    ¬ p ^ t ∣ (a - d) := by
  intro hdvd_sub
  have h_eq : d = a - (a - d) := by omega
  have hdvd_d : p ^ t ∣ d := h_eq ▸ _root_.Nat.dvd_sub hdvd hdvd_sub
  have hpt_le : p ^ t ≤ d := _root_.Nat.le_of_dvd hd_pos hdvd_d
  omega

end PaperLib.Nat
