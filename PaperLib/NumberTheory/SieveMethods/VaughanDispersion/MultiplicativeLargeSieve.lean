module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum

import PaperLib.NumberTheory.Analytic.LargeSieve.MontgomeryVaughan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multiplicative Large Sieve, Gauss-Sum Reduction, and Bilinear Dispersion

This module develops the single-modulus and multi-modulus multiplicative large sieve for Dirichlet
character polynomials following H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapters 27
and 28, together with R. C. Vaughan's bilinear character-sum dispersion framework:

- **Dirichlet and additive character polynomials**: `charPoly` and `addCharPoly` on half-open
  natural-number intervals `(M₀, M₀ + N]`, their linearity, interval-splitting identities, trivial
  Cauchy–Schwarz benchmarks, and conductor reduction `charPoly_primitiveCharacter_of_coprime` for
  sequences supported coprimely to the modulus.
- **Single-modulus orthogonality, progression variance, and Bessel bound**: exact character
  Plancherel identity `single_modulus_orthogonality`, mean-subtracted progression variance identity
  `progression_variance_eq_sum_ne_one`, residue-fiber bound `card_Ioc_filter_zmod_eq_le`, and the
  single-modulus Bessel inequality `single_modulus_bessel_bound`.
- **Primitive Gauss-sum Fourier expansion and Davenport's local bound**: unit-group Gauss-sum
  representation `primitive_char_gaussSum_expansion` and exponential representation
  `primitive_char_exp_expansion` of primitive characters, polynomial norm identity
  `mul_norm_charPoly_sq_of_isPrimitive`, and Davenport's additive-to-multiplicative reduction
  `davenport_primitive_to_additive_bound` (with exact equality at `q = 1` and explicit prime-modulus
  deficit identity `davenport_prime_modulus_identity`).
- **Multi-modulus and decoupled rectangular bilinear multiplicative large sieve**: sharp `(N + Q^2)`
  bound `multiplicative_large_sieve_sharp`, Davenport `(N + π Q^2)` bound
  `multiplicative_large_sieve`, sub-range `(Q₀, Q]` and unweighted variants, and decoupled
  rectangular bilinear bounds `bilinear_multiplicative_large_sieve_of_one_le`,
  `bilinear_multiplicative_large_sieve_sharp`, `bilinear_multiplicative_large_sieve`,
  `bilinear_multiplicative_large_sieve_unweighted`, and `bilinear_double_sum_large_sieve`.
- **Small-parameter evaluations and sharpness counterexamples**: exact evaluations at `Q = 1, 2, 3`,
  prime-modulus primitive character count `card_primitive_of_prime` (`p - 2`), failure of
  Davenport's local bound without the primitive filter at `q = 2, N = 2`
  (`not_davenport_bound_without_primitive_filter`), and quadratic `Q^2`-growth witness at `N = 1`
  (`sum_prime_sub_two_le_single_term_lhs`, `exists_single_term_lhs_gt`).

## Main declarations

- `charPoly`, `addCharPoly`, `charPoly_primitiveCharacter_of_coprime`
- `single_modulus_orthogonality`, `progression_variance_eq_sum_ne_one`,
  `single_modulus_bessel_bound`
- `norm_gaussSum_sq_of_isPrimitive`, `gaussSum_inv_stdAddChar_ne_zero`,
  `primitive_char_gaussSum_expansion`, `primitive_char_exp_expansion`,
  `davenport_primitive_to_additive_bound`
- `multiplicative_large_sieve_sharp`, `multiplicative_large_sieve`,
  `bilinear_multiplicative_large_sieve`, `bilinear_multiplicative_large_sieve_unweighted`
- `not_davenport_bound_without_primitive_filter`, `sum_prime_sub_two_le_single_term_lhs`,
  `exists_single_term_lhs_gt`
-/

@[expose] public section

open scoped Finset
open ZMod

namespace NumberTheory.SieveMethods.VaughanDispersion.MultiplicativeLargeSieve

/-- Local classical decidability of `DirichletCharacter.IsPrimitive` modulo `q`. -/
noncomputable local instance instDecidablePredIsPrimitive (q : ℕ) :
    DecidablePred (DirichletCharacter.IsPrimitive (R := ℂ) (n := q)) := Classical.decPred _

/-! ### 1. Dirichlet and Additive Character Polynomials on Half-Open Intervals -/

/-- Finite Dirichlet character polynomial
`S(c, M₀, N; χ) = ∑_{n ∈ (M₀, M₀ + N]} c(n) χ(n)` modulo `q`. -/
noncomputable def charPoly (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * χ (n : ZMod q)

/-- Definitional expansion of `charPoly`. -/
theorem charPoly_def (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly c M₀ N χ = ∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * χ (n : ZMod q) :=
  rfl

/-- At interval length `N = 0`, `charPoly` vanishes identically. -/
@[simp, grind =]
theorem charPoly_zero_length (c : ℕ → ℂ) (M₀ : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly c M₀ 0 χ = 0 := by
  simp [charPoly_def]

/-- For the zero coefficient sequence, `charPoly` vanishes identically. -/
@[simp, grind =]
theorem charPoly_zero_coeff (M₀ N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly 0 M₀ N χ = 0 := by
  simp [charPoly_def]

/-- Single-term evaluation of `charPoly` at length `N = 1`. -/
@[simp, grind =]
theorem charPoly_one_length (c : ℕ → ℂ) (M₀ : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly c M₀ 1 χ = c (M₀ + 1) * χ ((M₀ + 1 : ℕ) : ZMod q) := by
  have hIoc : Finset.Ioc M₀ (M₀ + 1) = {M₀ + 1} := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  rw [charPoly_def, hIoc, Finset.sum_singleton]

/-- Right-endpoint step recurrence for `charPoly` on `(M₀, M₀ + (N + 1)]`. -/
theorem charPoly_succ_length (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly c M₀ (N + 1) χ =
      charPoly c M₀ N χ + c (M₀ + N + 1) * χ ((M₀ + N + 1 : ℕ) : ZMod q) := by
  have hins : Finset.Ioc M₀ (M₀ + (N + 1)) = insert (M₀ + N + 1) (Finset.Ioc M₀ (M₀ + N)) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnot : M₀ + N + 1 ∉ Finset.Ioc M₀ (M₀ + N) := by
    simp only [Finset.mem_Ioc]
    omega
  rw [charPoly_def, charPoly_def, hins, Finset.sum_insert hnot, add_comm]

/-- Pointwise congruence of `charPoly` over `n ∈ (M₀, M₀ + N]`. -/
theorem charPoly_congr {c₁ c₂ : ℕ → ℂ} {M₀ N q : ℕ} (χ : DirichletCharacter ℂ q)
    (hc : ∀ n ∈ Finset.Ioc M₀ (M₀ + N), c₁ n = c₂ n) :
    charPoly c₁ M₀ N χ = charPoly c₂ M₀ N χ := by
  rw [charPoly_def, charPoly_def]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [hc n hn]

/-- Additivity of `charPoly` in the coefficient sequence. -/
theorem charPoly_add (c₁ c₂ : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly (c₁ + c₂) M₀ N χ = charPoly c₁ M₀ N χ + charPoly c₂ M₀ N χ := by
  simp only [charPoly_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Subtraction law for `charPoly` in the coefficient sequence. -/
theorem charPoly_sub (c₁ c₂ : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly (c₁ - c₂) M₀ N χ = charPoly c₁ M₀ N χ - charPoly c₂ M₀ N χ := by
  simp only [charPoly_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `charPoly` in the coefficient sequence. -/
theorem charPoly_smul (z : ℂ) (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly (fun n ↦ z * c n) M₀ N χ = z * charPoly c M₀ N χ := by
  rw [charPoly_def, charPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Interval concatenation identity for `charPoly` across `(M₀, M₀ + N₁]` and
`(M₀ + N₁, M₀ + N₁ + N₂]`. -/
theorem charPoly_add_length (c : ℕ → ℂ) (M₀ N₁ N₂ : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charPoly c M₀ (N₁ + N₂) χ = charPoly c M₀ N₁ χ + charPoly c (M₀ + N₁) N₂ χ := by
  have hunion :
      Finset.Ioc M₀ (M₀ + (N₁ + N₂)) =
        Finset.Ioc M₀ (M₀ + N₁) ∪ Finset.Ioc (M₀ + N₁) (M₀ + N₁ + N₂) := by
    rw [← add_assoc]
    exact (Finset.Ioc_union_Ioc_eq_Ioc
      (Nat.le_add_right M₀ N₁) (Nat.le_add_right (M₀ + N₁) N₂)).symm
  rw [charPoly_def, charPoly_def, charPoly_def, hunion]
  exact Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

/-- Conductor reduction for `charPoly`: when `c` vanishes on integers not coprime to `q`,
evaluating `charPoly` at `χ` agrees with evaluating at its inducing primitive character
`χ.primitiveCharacter`. -/
theorem charPoly_primitiveCharacter_of_coprime {c : ℕ → ℂ} {M₀ N q : ℕ}
    (χ : DirichletCharacter ℂ q)
    (hcop : ∀ n ∈ Finset.Ioc M₀ (M₀ + N), c n ≠ 0 → Nat.Coprime n q) :
    charPoly c M₀ N χ = charPoly c M₀ N χ.primitiveCharacter := by
  rw [charPoly_def, charPoly_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  by_cases hcn : c n = 0
  · simp [hcn]
  · have hcZ : IsCoprime (n : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hcop n hn hcn)
    have hval := χ.primitiveCharacter_apply_of_isCoprime hcZ
    rw [Int.cast_natCast, Int.cast_natCast] at hval
    rw [hval]

/-- Finite additive character polynomial
`A(c, M₀, N; b) = ∑_{n ∈ (M₀, M₀ + N]} c(n) stdAddChar(b n)` modulo `q`. -/
noncomputable def addCharPoly (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] (b : ZMod q) : ℂ :=
  ∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * stdAddChar (b * (n : ZMod q))

/-- Definitional expansion of `addCharPoly`. -/
theorem addCharPoly_def (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] (b : ZMod q) :
    addCharPoly c M₀ N b = ∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * stdAddChar (b * (n : ZMod q)) :=
  rfl

/-- At interval length `N = 0`, `addCharPoly` vanishes identically. -/
@[simp, grind =]
theorem addCharPoly_zero_length (c : ℕ → ℂ) (M₀ : ℕ) {q : ℕ} [NeZero q] (b : ZMod q) :
    addCharPoly c M₀ 0 b = 0 := by
  simp [addCharPoly_def]

/-- For the zero coefficient sequence, `addCharPoly` vanishes identically. -/
@[simp, grind =]
theorem addCharPoly_zero_coeff (M₀ N : ℕ) {q : ℕ} [NeZero q] (b : ZMod q) :
    addCharPoly 0 M₀ N b = 0 := by
  simp [addCharPoly_def]

/-- At zero additive frequency `b = 0`, `addCharPoly` sums the coefficients on `(M₀, M₀ + N]`. -/
@[simp, grind =]
theorem addCharPoly_zero_freq (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] :
    addCharPoly c M₀ N (0 : ZMod q) = ∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n := by
  rw [addCharPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [zero_mul, AddChar.map_zero_eq_one, mul_one]

/-- Additivity of `addCharPoly` in the coefficient sequence. -/
theorem addCharPoly_add (c₁ c₂ : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] (b : ZMod q) :
    addCharPoly (c₁ + c₂) M₀ N b = addCharPoly c₁ M₀ N b + addCharPoly c₂ M₀ N b := by
  simp only [addCharPoly_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `addCharPoly` in the coefficient sequence. -/
theorem addCharPoly_smul (z : ℂ) (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] (b : ZMod q) :
    addCharPoly (fun n ↦ z * c n) M₀ N b = z * addCharPoly c M₀ N b := by
  rw [addCharPoly_def, addCharPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-! ### 2. Single-Modulus Orthogonality, Progression Variance, and Bessel Bound -/

/-- Every complex Dirichlet character mod `q ≥ 1` has norm `1` on units of `ZMod q`. -/
theorem norm_char_apply_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod q)ˣ) ?_ Fintype.card_ne_zero
  rw [← map_pow, ← hx.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
    map_one]

/-- Every complex Dirichlet character mod `q ≥ 1` is bounded by `1` in norm everywhere on
`ZMod q`. -/
theorem norm_char_apply_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · exact (norm_char_apply_of_isUnit χ hx).le
  · rw [MulChar.map_nonunit χ hx, norm_zero]
    exact zero_le_one

/-- Triangle inequality bound `‖charPoly c M₀ N χ‖ ≤ ∑_{n ∈ (M₀, M₀ + N]} ‖c n‖`. -/
theorem norm_charPoly_le_sum_norm (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ‖charPoly c M₀ N χ‖ ≤ ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ := by
  rw [charPoly_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_char_apply_le_one χ _)

/-- Trivial Cauchy–Schwarz bound `‖charPoly c M₀ N χ‖ ^ 2 ≤ N ∑_{n ∈ (M₀, M₀ + N]} ‖c n‖ ^ 2`. -/
theorem norm_charPoly_sq_le (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ‖charPoly c M₀ N χ‖ ^ 2 ≤ (N : ℝ) * ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_charPoly_le_sum_norm c M₀ N χ) 2
  have h2 : (∑ n ∈ Finset.Ioc M₀ (M₀ + N), 1 * ‖c n‖) ^ 2 ≤
      (∑ _n ∈ Finset.Ioc M₀ (M₀ + N), (1 : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M₀ (M₀ + N)) (fun _ ↦ 1) (fun n ↦ ‖c n‖)
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left,
    nsmul_one] at h2
  exact h1.trans h2

private lemma star_char_apply_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hx : IsUnit x) : star (χ x) = χ x⁻¹ := by
  have hnorm : ‖χ x‖ = 1 := norm_char_apply_of_isUnit χ hx
  have hne : χ x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (χ x) * χ x = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  have h2 : χ x⁻¹ * χ x = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit x hx, map_one]
  exact h1.trans h2.symm

private lemma star_inv_char_apply_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hx : IsUnit x) : star (χ⁻¹ x) = χ x := by
  have hnorm : ‖χ⁻¹ x‖ = 1 := norm_char_apply_of_isUnit χ⁻¹ hx
  have hne : χ⁻¹ x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (χ⁻¹ x) * χ⁻¹ x = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  have h2 : χ x * χ⁻¹ x = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hx]
  exact h1.trans h2.symm

private lemma orthogonal_norm_sq_sum {ι α : Type*} [Fintype α] [DecidableEq ι]
    (S : Finset ι) (w : ι → ℂ) (K : α → ι → ℂ) {C : ℝ}
    (hK : ∀ a ∈ S, ∀ b ∈ S, ∑ x : α, K x a * star (K x b) = if a = b then (C : ℂ) else 0) :
    ∑ x : α, ‖∑ a ∈ S, K x a * w a‖ ^ 2 = C * ∑ a ∈ S, ‖w a‖ ^ 2 := by
  have hC : (∑ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ)) =
      (C : ℂ) * ∑ a ∈ S, ((‖w a‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, (w a * star (w b)) * (K x a * star (K x b)) := fun x ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [star_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_comm]
    trans ∑ b ∈ S, (w a * star (w b)) * (if a = b then (C : ℂ) else 0)
    · exact Finset.sum_congr rfl fun b hb ↦ by rw [← Finset.mul_sum, hK a ha b hb]
    · rw [Finset.sum_eq_single a]
      · simp [Complex.mul_conj', mul_comm]
      · intro b _ hba
        simp [Ne.symm hba]
      · intro hnot
        exact absurd ha hnot
  exact_mod_cast hC

/-- Parseval identity on `(ZMod q)ˣ` against all Dirichlet characters `χ` modulo `q`. -/
theorem sum_norm_units_mul_char_sq {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * w u‖ ^ 2 =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖w u‖ ^ 2 := by
  refine orthogonal_norm_sq_sum Finset.univ w
    (fun (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) ↦ χ u) fun u _ v _ ↦ ?_
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      χ u * star (χ v) = χ (v : ZMod q)⁻¹ * χ u := fun χ ↦ by
    rw [star_char_apply_of_isUnit χ v.isUnit, mul_comm]
  simp_rw [hterm]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit (u : ZMod q)]
  by_cases huv : u = v
  · subst huv
    simp
  · have hval : (v : ZMod q) ≠ (u : ZMod q) := fun h ↦ huv (Units.ext h.symm)
    simp [huv, hval]

/-- Parseval identity on `(ZMod q)ˣ` against inverse Dirichlet characters `χ⁻¹` modulo `q`. -/
theorem sum_norm_units_mul_char_inv_sq {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2 =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖w u‖ ^ 2 := by
  refine orthogonal_norm_sq_sum Finset.univ w
    (fun (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) ↦ χ⁻¹ u) fun u _ v _ ↦ ?_
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      χ⁻¹ u * star (χ⁻¹ v) = χ (u : ZMod q)⁻¹ * χ v := fun χ ↦ by
    have hu_ne : χ u ≠ 0 := fun h0 ↦ by
      have hn := norm_char_apply_of_isUnit χ u.isUnit
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hinv : χ⁻¹ u = χ (u : ZMod q)⁻¹ := mul_right_cancel₀ hu_ne <| by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit, ← map_mul,
        ZMod.inv_mul_of_unit _ u.isUnit, map_one]
    rw [star_inv_char_apply_of_isUnit χ v.isUnit, hinv]
  simp_rw [hterm]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)]
  simp [Units.val_inj]

/-- Decomposition of `charPoly c M₀ N χ` along reduced residue classes `u : (ZMod q)ˣ`. -/
theorem charPoly_eq_sum_units (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    charPoly c M₀ N χ =
      ∑ u : (ZMod q)ˣ, χ u *
        ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), c n := by
  rw [charPoly_def]
  have hunit_only :
      ∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * χ (n : ZMod q) =
        ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ IsUnit (n : ZMod q)),
          c n * χ (n : ZMod q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hu
    · rfl
    · rw [MulChar.map_nonunit χ hu, mul_zero]
  have hbiUnion :
      (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ IsUnit (n : ZMod q)) =
        Finset.univ.biUnion (fun u : (ZMod q)ˣ ↦
          (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hn, hu⟩ ↦ ⟨hu.unit, hn, hu.unit_spec.symm⟩,
      fun ⟨u, hn, heq⟩ ↦ ⟨hn, heq ▸ u.isUnit⟩⟩
  rw [hunit_only, hbiUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(Finset.mem_filter.mp hn).2, mul_comm]
  · intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun n hnu hnv ↦ huv ?_
    exact Units.ext ((Finset.mem_filter.mp hnu).2.symm.trans (Finset.mem_filter.mp hnv).2)

/-- **Single-modulus multiplicative character orthogonality (Plancherel identity)**:
summing `‖charPoly c M₀ N χ‖ ^ 2` over all Dirichlet characters modulo `q` (`q ≠ 0`) equals `φ(q)`
times the `ℓ²` norm of the coprime residue-class sums. -/
theorem single_modulus_orthogonality (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖charPoly c M₀ N χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ,
        ‖∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), c n‖ ^ 2 := by
  simp_rw [charPoly_eq_sum_units c M₀ N]
  exact sum_norm_units_mul_char_sq _

/-- Evaluation of `charPoly` at the principal character `1 : DirichletCharacter ℂ q` as the sum
over integers in `(M₀, M₀ + N]` coprime to `q`. -/
theorem charPoly_principal_eq_sum_coprime (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} :
    charPoly c M₀ N (1 : DirichletCharacter ℂ q) =
      ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ Nat.Coprime n q), c n := by
  rw [charPoly_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with hcop
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop), mul_one]
  · have hnu : ¬ IsUnit (n : ZMod q) := fun hu ↦ hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
    rw [MulChar.map_nonunit _ hnu, mul_zero]

/-- **Mean-subtracted progression variance identity**: for `q ≠ 0`, the variance of coprime
progression sums of `c` around `(φ(q))⁻¹ ∑_{\gcd(n, q) = 1} c(n)` equals `(φ(q))⁻¹` times the sum
of `‖charPoly c M₀ N χ‖ ^ 2` over non-principal characters (`χ.conductor ≠ 1`). -/
theorem progression_variance_eq_sum_ne_one (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] :
    (q.totient : ℝ) * ∑ u : (ZMod q)ˣ,
      ‖(∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), c n) -
        ((q.totient : ℂ)⁻¹ *
          ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ Nat.Coprime n q), c n)‖ ^ 2 =
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.conductor ≠ 1),
        ‖charPoly c M₀ N χ‖ ^ 2 := by
  classical
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr NeZero.one_le)
  let A : (ZMod q)ˣ → ℂ :=
    fun u ↦ ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), c n
  let S : ℂ := ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ Nat.Coprime n q), c n
  have hsum_A : ∑ u : (ZMod q)ˣ, A u = S := by
    have h1 := (charPoly_eq_sum_units c M₀ N (1 : DirichletCharacter ℂ q)).symm.trans
      (charPoly_principal_eq_sum_coprime c M₀ N)
    simpa [A, S] using h1
  have hcard_u : Fintype.card (ZMod q)ˣ = q.totient := ZMod.card_units_eq_totient q
  have hvar_C :
      ((∑ u : (ZMod q)ˣ, ‖A u - (q.totient : ℂ)⁻¹ * S‖ ^ 2 : ℝ) : ℂ) =
        ((∑ u : (ZMod q)ˣ, ‖A u‖ ^ 2 : ℝ) : ℂ) -
          ((q.totient : ℝ)⁻¹ * ‖S‖ ^ 2 : ℝ) := by
    have htot_C_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
    have hstar_tot : star (q.totient : ℂ) = (q.totient : ℂ) := by
      rw [Complex.star_def, Complex.conj_natCast]
    have hexp : ∀ u : (ZMod q)ˣ,
        ((‖A u - (q.totient : ℂ)⁻¹ * S‖ ^ 2 : ℝ) : ℂ) =
          ((‖A u‖ ^ 2 : ℝ) : ℂ) - A u * ((q.totient : ℂ)⁻¹ * star S) -
            star (A u) * ((q.totient : ℂ)⁻¹ * S) +
              (q.totient : ℂ)⁻¹ * (q.totient : ℂ)⁻¹ * ((‖S‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
      rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow,
        ← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj',
        ← Complex.star_def, star_sub, star_mul, star_inv₀, hstar_tot]
      ring
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← star_sum, hsum_A, Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow,
      ← Complex.mul_conj', ← Complex.star_def]
    field_simp [htot_C_ne]
    ring
  have hvar_R :
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖A u - (q.totient : ℂ)⁻¹ * S‖ ^ 2 =
        (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖A u‖ ^ 2 - ‖S‖ ^ 2 := by
    have hre : ∑ u : (ZMod q)ˣ, ‖A u - (q.totient : ℂ)⁻¹ * S‖ ^ 2 =
        ∑ u : (ZMod q)ˣ, ‖A u‖ ^ 2 - (q.totient : ℝ)⁻¹ * ‖S‖ ^ 2 := by
      exact_mod_cast hvar_C
    rw [hre, mul_sub, ← mul_assoc, mul_inv_cancel₀ htot_pos.ne', one_mul]
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ q, ‖charPoly c M₀ N χ‖ ^ 2 =
        ‖S‖ ^ 2 +
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.conductor ≠ 1),
            ‖charPoly c M₀ N χ‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q ↦ ‖charPoly c M₀ N χ‖ ^ 2)
      (Finset.mem_univ (1 : DirichletCharacter ℂ q)), charPoly_principal_eq_sum_coprime]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext χ
    simp [DirichletCharacter.eq_one_iff_conductor_eq_one]
  have horth := single_modulus_orthogonality c M₀ N (q := q)
  dsimp [A, S] at hvar_R hsplit_char
  linarith

/-- Every residue class `a : ZMod q` intersects the half-open interval `(M₀, M₀ + N]`
in at most `N / q + 1` integers. -/
theorem card_Ioc_filter_zmod_eq_le {q : ℕ} (M₀ N : ℕ) (a : ZMod q) :
    #((Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = a)) ≤ N / q + 1 := by
  let S : Finset ℕ := (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = a)
  rcases S.eq_empty_or_nonempty with hS | hS
  · change #S ≤ N / q + 1
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  · let n₀ : ℕ := S.min' hS
    have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hS
    have hn₀_Ioc : M₀ < n₀ ∧ n₀ ≤ M₀ + N := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₀_mem).1
    have hn₀_mod : (n₀ : ZMod q) = a := (Finset.mem_filter.mp hn₀_mem).2
    have hdvd : ∀ n ∈ S, q ∣ n - n₀ := fun n hn ↦ by
      have hn_ge : n₀ ≤ n := Finset.min'_le S n hn
      have hn_mod : (n : ZMod q) = a := (Finset.mem_filter.mp hn).2
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hn_ge, hn_mod, hn₀_mod, sub_self]
    have hcard : #S ≤ #(Finset.range (N / q + 1)) := by
      refine Finset.card_le_card_of_injOn (fun n : ℕ ↦ (n - n₀) / q) (fun n hn ↦ ?_) ?_
      · have hn_S : n ∈ S := Finset.mem_coe.mp hn
        have hn_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn_S).1
        have hsub_le : n - n₀ ≤ N := by omega
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)))
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have hn₁_S : n₁ ∈ S := Finset.mem_coe.mp hn₁
        have hn₂_S : n₂ ∈ S := Finset.mem_coe.mp hn₂
        have hge₁ : n₀ ≤ n₁ := Finset.min'_le S n₁ hn₁_S
        have hge₂ : n₀ ≤ n₂ := Finset.min'_le S n₂ hn₂_S
        have hmul₁ := Nat.mul_div_cancel' (hdvd n₁ hn₁_S)
        have hmul₂ := Nat.mul_div_cancel' (hdvd n₂ hn₂_S)
        have hsub_eq : n₁ - n₀ = n₂ - n₀ := by rw [← hmul₁, ← hmul₂, heq]
        omega
    simpa [S] using hcard

/-- **Coprime-supported single-modulus Bessel bound**: summing `‖charPoly c M₀ N χ‖ ^ 2` over all
Dirichlet characters modulo `q` (`q ≠ 0`) is at most
`φ(q) (N / q + 1) ∑_{n ∈ (M₀, M₀ + N], gcd(n, q) = 1} ‖c n‖ ^ 2`. -/
theorem single_modulus_bessel_coprime_bound (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖charPoly c M₀ N χ‖ ^ 2 ≤
      (q.totient : ℝ) * ((N : ℝ) / q + 1) *
        ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ Nat.Coprime n q), ‖c n‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hdiv_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := by
    rw [le_div_iff₀ hq_pos]
    exact_mod_cast Nat.div_mul_le_self N q
  have hfiber : ∀ u : (ZMod q)ˣ,
      ‖∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), c n‖ ^ 2 ≤
        ((N : ℝ) / q + 1) *
          ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), ‖c n‖ ^ 2 := by
    intro u
    let Su := (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u)
    have hcs1 : ‖∑ n ∈ Su, c n‖ ^ 2 ≤ (∑ n ∈ Su, 1 * ‖c n‖) ^ 2 := by
      simp only [one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Su c) 2
    have hcs2 : (∑ n ∈ Su, 1 * ‖c n‖) ^ 2 ≤ (#Su : ℝ) * ∑ n ∈ Su, ‖c n‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Su (fun _ ↦ 1) (fun n ↦ ‖c n‖)
    have hcard_R : (#Su : ℝ) ≤ (N : ℝ) / q + 1 := by
      have hcard_N : (#Su : ℝ) ≤ ((N / q + 1 : ℕ) : ℝ) := by
        exact_mod_cast card_Ioc_filter_zmod_eq_le M₀ N (u : ZMod q)
      rw [Nat.cast_add, Nat.cast_one] at hcard_N
      linarith
    exact (hcs1.trans hcs2).trans
      (mul_le_mul_of_nonneg_right hcard_R (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hpart :
      ∑ u : (ZMod q)ˣ,
          ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), ‖c n‖ ^ 2 =
        ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ Nat.Coprime n q), ‖c n‖ ^ 2 := by
    have hbiUnion :
        (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ Nat.Coprime n q) =
          Finset.univ.biUnion (fun u : (ZMod q)ˣ ↦
            (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hn, hcop⟩ ↦ ?_, fun ⟨u, hn, heq⟩ ↦ ?_⟩
      · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
        exact ⟨hu.unit, hn, hu.unit_spec.symm⟩
      · exact ⟨hn, (ZMod.isUnit_iff_coprime n q).mp (heq ▸ u.isUnit)⟩
    rw [hbiUnion, Finset.sum_biUnion]
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun n hnu hnv ↦ huv ?_
    exact Units.ext ((Finset.mem_filter.mp hnu).2.symm.trans (Finset.mem_filter.mp hnv).2)
  rw [single_modulus_orthogonality c M₀ N, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∑ u : (ZMod q)ˣ,
        ‖∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), c n‖ ^ 2
      ≤ ∑ u : (ZMod q)ˣ, ((N : ℝ) / q + 1) *
          ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), ‖c n‖ ^ 2 :=
        Finset.sum_le_sum fun u _ ↦ hfiber u
    _ = ((N : ℝ) / q + 1) * ∑ u : (ZMod q)ˣ,
          ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ (n : ZMod q) = u), ‖c n‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = ((N : ℝ) / q + 1) *
          ∑ n ∈ (Finset.Ioc M₀ (M₀ + N)).filter (fun n : ℕ ↦ Nat.Coprime n q), ‖c n‖ ^ 2 := by
        rw [hpart]

/-- **Single-modulus Dirichlet character Bessel bound**: for every `q ≠ 0`,
`∑_{χ mod q} ‖charPoly c M₀ N χ‖ ^ 2 ≤ φ(q) (N / q + 1) ∑_{n ∈ (M₀, M₀ + N]} ‖c n‖ ^ 2`. -/
theorem single_modulus_bessel_bound (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖charPoly c M₀ N χ‖ ^ 2 ≤
      (q.totient : ℝ) * ((N : ℝ) / q + 1) * ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 := by
  refine (single_modulus_bessel_coprime_bound c M₀ N).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-! ### 3. Gauss-Sum Expansion of Primitive Characters & Davenport Ch. 27 Theorem 2 -/

/-- For any primitive Dirichlet character `χ` mod `q ≥ 1`, the squared modulus of its Gauss sum
against `ZMod.stdAddChar` equals `q`. -/
theorem norm_gaussSum_sq_of_isPrimitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ ^ 2 = (q : ℝ) := by
  rw [hχ.norm_gaussSum (ZMod.isPrimitive_stdAddChar q), Real.sq_sqrt (Nat.cast_nonneg q)]

/-- For any primitive Dirichlet character `χ` mod `q ≥ 1`, the squared modulus of the inverse
character Gauss sum `gaussSum χ⁻¹ stdAddChar` equals `q`. -/
theorem norm_gaussSum_inv_sq_of_isPrimitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ⁻¹ stdAddChar‖ ^ 2 = (q : ℝ) :=
  norm_gaussSum_sq_of_isPrimitive hχ.inv

/-- Nonvanishing of `gaussSum χ⁻¹ stdAddChar` for any primitive `χ` mod `q ≥ 1`. -/
theorem gaussSum_inv_stdAddChar_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    gaussSum χ⁻¹ stdAddChar ≠ 0 :=
  DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar q)

/-- Shifted Gauss-sum identity over `(ZMod q)ˣ` for any primitive character `χ` mod `q ≥ 1`:
`χ(n) τ(χ⁻¹) = ∑_{b ∈ (ZMod q)ˣ} χ⁻¹(b) stdAddChar(b n)`. -/
theorem mul_gaussSum_inv_eq_sum_units {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (n : ℕ) :
    χ (n : ZMod q) * gaussSum χ⁻¹ stdAddChar =
      ∑ b : (ZMod q)ˣ, χ⁻¹ b * stdAddChar ((b : ZMod q) * (n : ZMod q)) := by
  classical
  have hshift := gaussSum_mulShift_of_isPrimitive stdAddChar hχ.inv (n : ZMod q)
  rw [inv_inv] at hshift
  rw [← hshift, gaussSum]
  have hunit_filter :
      ∑ x : ZMod q, χ⁻¹ x * (stdAddChar.mulShift (n : ZMod q)) x =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ IsUnit x),
          χ⁻¹ x * stdAddChar (x * (n : ZMod q)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [AddChar.mulShift_apply, mul_comm (n : ZMod q) x]
    · rw [MulChar.map_nonunit _ hx, zero_mul]
  rw [hunit_filter]
  refine Finset.sum_bij (fun (x : ZMod q) hx ↦ (Finset.mem_filter.mp hx).2.unit)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have hv := congrArg (Units.val : (ZMod q)ˣ → ZMod q) heq
      simpa [IsUnit.unit_spec] using hv)
    (fun b _ ↦ ⟨(b : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isUnit⟩,
      Units.ext (IsUnit.unit_spec b.isUnit)⟩)
    fun x hx ↦ ?_
  simp [IsUnit.unit_spec]

/-- **Exact Gauss-sum Fourier expansion of a primitive Dirichlet character**: for every primitive
`χ : DirichletCharacter ℂ q` (`q ≠ 0`) and every `n : ℕ`,
`χ(n) = τ(χ⁻¹)⁻¹ ∑_{b ∈ (ZMod q)ˣ} χ⁻¹(b) stdAddChar(b n)`. -/
theorem primitive_char_gaussSum_expansion {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (n : ℕ) :
    χ (n : ZMod q) =
      (gaussSum χ⁻¹ stdAddChar)⁻¹ *
        ∑ b : (ZMod q)ˣ, χ⁻¹ b * stdAddChar ((b : ZMod q) * (n : ZMod q)) := by
  have hg_ne := gaussSum_inv_stdAddChar_ne_zero hχ
  rw [← mul_gaussSum_inv_eq_sum_units hχ n, mul_comm (χ (n : ZMod q)), inv_mul_cancel_left₀ hg_ne]

/-- **Analytic rational-exponential expansion of a primitive Dirichlet character** in terms of
`exp(2π i b n / q)` over `b ∈ (ZMod q)ˣ`. -/
theorem primitive_char_exp_expansion {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (n : ℕ) :
    χ (n : ZMod q) =
      (gaussSum χ⁻¹ stdAddChar)⁻¹ *
        ∑ b : (ZMod q)ˣ, χ⁻¹ b *
          Complex.exp (2 * Real.pi * Complex.I * (((b : ZMod q).val * n : ℕ) : ℂ) / q) := by
  rw [primitive_char_gaussSum_expansion hχ n]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  have hcast : (b : ZMod q) * (n : ZMod q) = ((((b : ZMod q).val * n : ℕ) : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe, Int.cast_natCast]

/-- Gauss-sum factorization of `charPoly c M₀ N χ` as a character twist of `addCharPoly` on
`(ZMod q)ˣ` whenever `χ` is primitive. -/
theorem charPoly_mul_gaussSum_inv_eq {q : ℕ} [NeZero q] (c : ℕ → ℂ) (M₀ N : ℕ)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    charPoly c M₀ N χ * gaussSum χ⁻¹ stdAddChar =
      ∑ b : (ZMod q)ˣ, χ⁻¹ b * addCharPoly c M₀ N (b : ZMod q) := by
  rw [charPoly_def, Finset.sum_mul]
  trans ∑ n ∈ Finset.Ioc M₀ (M₀ + N),
      ∑ b : (ZMod q)ˣ, χ⁻¹ b * (c n * stdAddChar ((b : ZMod q) * (n : ZMod q)))
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, mul_gaussSum_inv_eq_sum_units hχ n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [addCharPoly_def, Finset.mul_sum]

/-- Norm-squared Gauss-sum identity for a primitive Dirichlet character polynomial:
`q ‖charPoly c M₀ N χ‖ ^ 2 = ‖∑_{b ∈ (ZMod q)ˣ} χ⁻¹(b) addCharPoly c M₀ N b‖ ^ 2`. -/
theorem mul_norm_charPoly_sq_of_isPrimitive {q : ℕ} [NeZero q] (c : ℕ → ℂ) (M₀ N : ℕ)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (q : ℝ) * ‖charPoly c M₀ N χ‖ ^ 2 =
      ‖∑ b : (ZMod q)ˣ, χ⁻¹ b * addCharPoly c M₀ N (b : ZMod q)‖ ^ 2 := by
  rw [← charPoly_mul_gaussSum_inv_eq c M₀ N hχ, norm_mul, mul_pow,
    norm_gaussSum_inv_sq_of_isPrimitive hχ, mul_comm]

/-- **Davenport Ch. 27 Theorem 2 (Additive-to-Multiplicative Local Reduction)**:
for any `q ≥ 1` (`[NeZero q]`),
`(q / φ(q)) ∑_{χ* mod q} ‖charPoly c M₀ N χ‖ ^ 2 ≤ ∑_{b ∈ (ZMod q)ˣ} ‖∑_{n} c_n stdAddChar(b n)‖^2`.
-/
theorem davenport_primitive_to_additive_bound (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} [NeZero q] :
    (q : ℝ) / (q.totient : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2 ≤
      ∑ b : (ZMod q)ˣ,
        ‖∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * stdAddChar ((b : ZMod q) * (n : ZMod q))‖ ^ 2 := by
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr NeZero.one_le)
  simp_rw [← addCharPoly_def c M₀ N]
  rw [div_mul_eq_mul_div, div_le_iff₀' htot_pos, Finset.mul_sum,
    ← sum_norm_units_mul_char_inv_sq (fun b : (ZMod q)ˣ ↦ addCharPoly c M₀ N (b : ZMod q))]
  have heq :
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
          (q : ℝ) * ‖charPoly c M₀ N χ‖ ^ 2 =
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
          ‖∑ b : (ZMod q)ˣ, χ⁻¹ b * addCharPoly c M₀ N (b : ZMod q)‖ ^ 2 :=
    Finset.sum_congr rfl fun χ hχ ↦
      mul_norm_charPoly_sq_of_isPrimitive c M₀ N (Finset.mem_filter.mp hχ).2
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-- At level `q = 1`, Davenport's local additive-to-multiplicative bound holds with **exact
equality** because the unique character mod `1` is primitive. -/
theorem davenport_primitive_to_additive_eq_one (c : ℕ → ℂ) (M₀ N : ℕ) :
    ((1 : ℕ) : ℝ) / ((Nat.totient 1 : ℕ) : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 1 ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2 =
      ∑ b : (ZMod 1)ˣ,
        ‖∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * stdAddChar ((b : ZMod 1) * (n : ZMod 1))‖ ^ 2 := by
  have hflt :
      Finset.univ.filter (fun χ : DirichletCharacter ℂ 1 ↦ χ.IsPrimitive) = Finset.univ :=
    Finset.filter_eq_self.mpr fun χ _ ↦ by
      rw [DirichletCharacter.level_one χ]
      exact DirichletCharacter.isPrimitive_one_level_one
  rw [Nat.totient_one, Nat.cast_one, div_one, one_mul, hflt, Fintype.sum_unique,
    Fintype.sum_unique]
  congr 2
  rw [charPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 : (default : DirichletCharacter ℂ 1) = 1 := DirichletCharacter.level_one _
  have hz : ((default : (ZMod 1)ˣ) : ZMod 1) * (n : ZMod 1) = 0 := Subsingleton.elim _ _
  have hu : IsUnit (n : ZMod 1) := by
    rw [Subsingleton.elim (n : ZMod 1) 1]
    exact isUnit_one
  rw [h1, MulChar.one_apply hu, hz, AddChar.map_zero_eq_one]

/-! ### 4. Multi-Modulus Multiplicative Large Sieve & Decoupled Bilinear Dispersion -/

private lemma sum_Ioc_int_eq_sum_Ioc_nat {β : Type*} [AddCommMonoid β]
    (M₀ N : ℕ) (f : ℤ → β) :
    ∑ m ∈ Finset.Ioc (M₀ : ℤ) ((M₀ : ℤ) + N), f m =
      ∑ n ∈ Finset.Ioc M₀ (M₀ + N), f (n : ℤ) := by
  symm
  refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
    (fun n hn ↦ Finset.mem_Ioc.mpr ⟨by exact_mod_cast (Finset.mem_Ioc.mp hn).1,
      by exact_mod_cast (Finset.mem_Ioc.mp hn).2⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun m hm ↦ by
      have hm1 := (Finset.mem_Ioc.mp hm).1
      have hm2 := (Finset.mem_Ioc.mp hm).2
      exact ⟨m.natAbs, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, Int.natAbs_of_nonneg (by omega)⟩)
    (fun _ _ ↦ rfl)

private lemma sum_units_stdAddChar_eq_farey_trigPoly {q : ℕ} (hq1 : 1 ≤ q)
    (c : ℕ → ℂ) (M₀ N : ℕ) :
    have : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq1⟩
    ∑ b : (ZMod q)ˣ,
        ‖∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * stdAddChar ((b : ZMod q) * (n : ZMod q))‖ ^ 2 =
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly (fun m : ℤ ↦ if 0 ≤ m then c m.natAbs else 0)
          (M₀ : ℤ) N ((a : ℝ) / q)‖ ^ 2 := by
  have hne : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq1⟩
  let cZ : ℤ → ℂ := fun m ↦ if 0 ≤ m then c m.natAbs else 0
  have htrig_val : ∀ u : (ZMod q)ˣ,
      CircleMethod.trigPoly cZ (M₀ : ℤ) N (((u : ZMod q).val : ℝ) / q) =
        ∑ n ∈ Finset.Ioc M₀ (M₀ + N), c n * stdAddChar ((u : ZMod q) * (n : ZMod q)) := by
    intro u
    rw [CircleMethod.trigPoly_def, sum_Ioc_int_eq_sum_Ioc_nat]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    simp only [cZ, hn0, ↓reduceIte, Int.natAbs_natCast]
    congr 1
    have hexp : ((n : ℤ) : ℝ) * (((u : ZMod q).val : ℝ) / q) =
        ((((u : ZMod q).val * n : ℕ) : ℤ) : ℝ) / q := by
      push_cast
      ring
    rw [hexp, CircleMethod.stdExp_div_eq_stdAddChar, Int.cast_natCast, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  simp_rw [← htrig_val]
  rcases eq_or_lt_of_le hq1 with rfl | hq2
  · have hflt1 : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
    rw [hflt1, Finset.sum_singleton, Fintype.sum_unique,
      Nat.lt_one_iff.mp (ZMod.val_lt ((default : (ZMod 1)ˣ) : ZMod 1))]
    simp only [Nat.cast_zero, Nat.cast_one, div_one]
    have hper := CircleMethod.trigPoly_periodic cZ (M₀ : ℤ) N 0
    rw [zero_add] at hper
    rw [hper]
  · refine Finset.sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q).val)
      (fun u _ ↦ by
        have hu_unit : IsUnit (((u : ZMod q).val : ℕ) : ZMod q) := by
          rw [ZMod.natCast_zmod_val]
          exact u.isUnit
        have hcop : Nat.Coprime (u : ZMod q).val q := (ZMod.isUnit_iff_coprime _ q).mp hu_unit
        have hpos : 1 ≤ (u : ZMod q).val := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, Nat.coprime_zero_left] at hcop
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (ZMod.val_lt _).le⟩, hcop⟩)
      (fun u₁ _ u₂ _ heq ↦ Units.ext (ZMod.val_injective q heq))
      (fun a ha ↦ by
        obtain ⟨ha_I, hcop⟩ := Finset.mem_filter.mp ha
        have hlt : a < q := lt_of_le_of_ne (Finset.mem_Icc.mp ha_I).2 fun h ↦
          hq2.ne' ((Nat.coprime_self q).mp (h ▸ hcop))
        refine ⟨IsUnit.unit ((ZMod.isUnit_iff_coprime a q).mpr hcop), Finset.mem_univ _, ?_⟩
        rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt])
      (fun _ _ ↦ rfl)

private lemma davenport_primitive_to_farey_trigPoly (c : ℕ → ℂ) (M₀ N : ℕ) {q : ℕ} (hq1 : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2 ≤
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly (fun m : ℤ ↦ if 0 ≤ m then c m.natAbs else 0)
          (M₀ : ℤ) N ((a : ℝ) / q)‖ ^ 2 := by
  have hne : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq1⟩
  exact (davenport_primitive_to_additive_bound c M₀ N (q := q)).trans_eq
    (sum_units_stdAddChar_eq_farey_trigPoly hq1 c M₀ N)

/-- **Sharp Montgomery–Vaughan Multiplicative Large Sieve**: for all `M₀, N, Q : ℕ`,
`∑_{1 ≤ q ≤ Q} (q / φ(q)) ∑_{χ* mod q} ‖charPoly c M₀ N χ‖ ^ 2 ≤ (N + Q^2) ∑_{n} ‖c n‖ ^ 2`. -/
theorem multiplicative_large_sieve_sharp (c : ℕ → ℂ) (M₀ N Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · let cZ : ℤ → ℂ := fun m ↦ if 0 ≤ m then c m.natAbs else 0
    have hnorm_eq :
        ∑ m ∈ Finset.Ioc (M₀ : ℤ) ((M₀ : ℤ) + N), ‖cZ m‖ ^ 2 =
          ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 := by
      rw [sum_Ioc_int_eq_sum_Ioc_nat]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [cZ, Int.natCast_nonneg n]
    refine (Finset.sum_le_sum fun q hq ↦
      davenport_primitive_to_farey_trigPoly c M₀ N (Finset.mem_Icc.mp hq).1).trans ?_
    rw [← hnorm_eq]
    exact LargeSieve.farey_large_sieve_mv hQ cZ (M₀ : ℤ) N

/-- Parameterized multiplicative large sieve for any constant `C_LS ≥ 1` on `Q^2`. -/
theorem multiplicative_large_sieve_of_one_le (c : ℕ → ℂ) (M₀ N Q : ℕ)
    {C_LS : ℝ} (hC : 1 ≤ C_LS) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2) ≤
      ((N : ℝ) + C_LS * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 := by
  refine (multiplicative_large_sieve_sharp c M₀ N Q).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith [sq_nonneg (Q : ℝ)]

/-- **Davenport Ch. 27 Multiplicative Large Sieve** (`(N + π Q^2)` bound):
`∑_{1 ≤ q ≤ Q} (q / φ(q)) ∑_{χ* mod q} ‖charPoly c M₀ N χ‖ ^ 2 ≤ (N + π Q^2) ∑_{n} ‖c n‖ ^ 2`. -/
theorem multiplicative_large_sieve (c : ℕ → ℂ) (M₀ N Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2) ≤
      ((N : ℝ) + Real.pi * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 :=
  multiplicative_large_sieve_of_one_le c M₀ N Q (by linarith [Real.two_le_pi])

/-- Sub-range multiplicative large sieve on `Q₀ < q ≤ Q` for any `C_LS ≥ 1`. -/
theorem multiplicative_large_sieve_Ioc_of_one_le (c : ℕ → ℂ) (M₀ N Q₀ Q : ℕ)
    {C_LS : ℝ} (hC : 1 ≤ C_LS) :
    ∑ q ∈ Finset.Ioc Q₀ Q, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2) ≤
      ((N : ℝ) + C_LS * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 := by
  have hsub : Finset.Ioc Q₀ Q ⊆ Finset.Icc 1 Q := fun q hq ↦ by
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp hq
    exact Finset.mem_Icc.mpr ⟨by omega, hq2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ ?_).trans
    (multiplicative_large_sieve_of_one_le c M₀ N Q hC)
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unweighted multiplicative large sieve on `1 ≤ q ≤ Q`: since `q / φ(q) ≥ 1` for every `q ≥ 1`,
the unweighted primitive character second moment satisfies the same `(N + π Q^2)` bound. -/
theorem multiplicative_large_sieve_unweighted (c : ℕ → ℂ) (M₀ N Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2) ≤
      ((N : ℝ) + Real.pi * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₀ (M₀ + N), ‖c n‖ ^ 2 := by
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans (multiplicative_large_sieve c M₀ N Q)
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have htot_le : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hone_le : 1 ≤ (q : ℝ) / q.totient := (one_le_div htot_pos).mpr htot_le
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hone_le

/-- **Decoupled Rectangular Bilinear Multiplicative Large Sieve (general `C_LS ≥ 1`)**:
Cauchy–Schwarz over `(q, χ)` on `Q₀ < q ≤ Q` decouples the product of character polynomials on
`(M₀, M₀ + M]` and `(K₀, K₀ + K]`. -/
theorem bilinear_multiplicative_large_sieve_of_one_le
    (α β : ℕ → ℂ) (M₀ M K₀ K Q₀ Q : ℕ) {C_LS : ℝ} (hC : 1 ≤ C_LS) :
    ∑ q ∈ Finset.Ioc Q₀ Q, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly α M₀ M χ‖ * ‖charPoly β K₀ K χ‖) ≤
      Real.sqrt ((M : ℝ) + C_LS * (Q : ℝ) ^ 2) *
        Real.sqrt ((K : ℝ) + C_LS * (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β k‖ ^ 2) := by
  let S : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (Finset.Ioc Q₀ Q).sigma fun q ↦
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)
  let f : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun p ↦ Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖charPoly α M₀ M p.2‖
  let g : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun p ↦ Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖charPoly β K₀ K p.2‖
  have hlhs :
      ∑ q ∈ Finset.Ioc Q₀ Q, ((q : ℝ) / q.totient) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
          ‖charPoly α M₀ M χ‖ * ‖charPoly β K₀ K χ‖) =
        ∑ p ∈ S, f p * g p := by
    dsimp [S, f, g]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hrt := Real.mul_self_sqrt (by positivity : 0 ≤ (q : ℝ) / q.totient)
    linear_combination -hrt * (‖charPoly α M₀ M χ‖ * ‖charPoly β K₀ K χ‖)
  have hsq : ∀ (u : ℕ → ℂ) (L₀ L : ℕ),
      (∑ p ∈ S, (Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖charPoly u L₀ L p.2‖) ^ 2) ≤
        ((L : ℝ) + C_LS * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc L₀ (L₀ + L), ‖u n‖ ^ 2 := by
    intro u L₀ L
    have heq :
        (∑ p ∈ S, (Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖charPoly u L₀ L p.2‖) ^ 2) =
          ∑ q ∈ Finset.Ioc Q₀ Q, ((q : ℝ) / q.totient) *
            (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
              ‖charPoly u L₀ L χ‖ ^ 2) := by
      dsimp [S]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [heq]
    exact multiplicative_large_sieve_Ioc_of_one_le u L₀ L Q₀ Q hC
  have hM_nn : 0 ≤ (M : ℝ) + C_LS * (Q : ℝ) ^ 2 := by
    have hC0 : 0 ≤ C_LS := zero_le_one.trans hC
    positivity
  have hK_nn : 0 ≤ (K : ℝ) + C_LS * (Q : ℝ) ^ 2 := by
    have hC0 : 0 ≤ C_LS := zero_le_one.trans hC
    positivity
  have hSα_nn : 0 ≤ ∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_le :
      (∑ p ∈ S, f p * g p) ^ 2 ≤
        (((M : ℝ) + C_LS * (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2) *
          (((K : ℝ) + C_LS * (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β k‖ ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq S f g).trans
      (mul_le_mul (hsq α M₀ M) (hsq β K₀ K)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hM_nn hSα_nn))
  have hsqrt_rearr :
      Real.sqrt ((M : ℝ) + C_LS * (Q : ℝ) ^ 2) *
          Real.sqrt ((K : ℝ) + C_LS * (Q : ℝ) ^ 2) *
          Real.sqrt (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2) *
          Real.sqrt (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β k‖ ^ 2) =
        Real.sqrt ((((M : ℝ) + C_LS * (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2) *
          (((K : ℝ) + C_LS * (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β k‖ ^ 2)) := by
    rw [Real.sqrt_mul (mul_nonneg hM_nn hSα_nn), Real.sqrt_mul hM_nn, Real.sqrt_mul hK_nn]
    ring
  rw [hlhs, hsqrt_rearr]
  exact Real.le_sqrt_of_sq_le hprod_le

/-- **Sharp Decoupled Rectangular Bilinear Multiplicative Large Sieve (`C_LS = 1`)** on
`Q₀ < q ≤ Q`. -/
theorem bilinear_multiplicative_large_sieve_sharp
    (α β : ℕ → ℂ) (M₀ M K₀ K Q₀ Q : ℕ) :
    ∑ q ∈ Finset.Ioc Q₀ Q, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly α M₀ M χ‖ * ‖charPoly β K₀ K χ‖) ≤
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((K : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β k‖ ^ 2) := by
  simpa using bilinear_multiplicative_large_sieve_of_one_le α β M₀ M K₀ K Q₀ Q le_rfl

/-- **Decoupled Rectangular Bilinear Multiplicative Large Sieve (`C_LS = π`)** on `Q₀ < q ≤ Q`. -/
theorem bilinear_multiplicative_large_sieve
    (α β : ℕ → ℂ) (M₀ M K₀ K Q₀ Q : ℕ) :
    ∑ q ∈ Finset.Ioc Q₀ Q, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly α M₀ M χ‖ * ‖charPoly β K₀ K χ‖) ≤
      Real.sqrt ((M : ℝ) + Real.pi * (Q : ℝ) ^ 2) *
        Real.sqrt ((K : ℝ) + Real.pi * (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β k‖ ^ 2) :=
  bilinear_multiplicative_large_sieve_of_one_le α β M₀ M K₀ K Q₀ Q (by linarith [Real.two_le_pi])

/-- **Unweighted Decoupled Rectangular Bilinear Multiplicative Large Sieve** on `Q₀ < q ≤ Q`. -/
theorem bilinear_multiplicative_large_sieve_unweighted
    (α β : ℕ → ℂ) (M₀ M K₀ K Q₀ Q : ℕ) :
    ∑ q ∈ Finset.Ioc Q₀ Q,
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly α M₀ M χ‖ * ‖charPoly β K₀ K χ‖) ≤
      Real.sqrt ((M : ℝ) + Real.pi * (Q : ℝ) ^ 2) *
        Real.sqrt ((K : ℝ) + Real.pi * (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β k‖ ^ 2) := by
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
    (bilinear_multiplicative_large_sieve α β M₀ M K₀ K Q₀ Q)
  have hq1 : 1 ≤ q := by
    have := (Finset.mem_Ioc.mp hq).1
    omega
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hone_le : 1 ≤ (q : ℝ) / q.totient :=
    (one_le_div htot_pos).mpr (by exact_mod_cast q.totient_le)
  exact le_mul_of_one_le_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hone_le

/-- Multiplicative convolution factorization of a rectangular bilinear character sum into the
product `charPoly α M₀ M χ * charPoly β K₀ K χ`. -/
theorem sum_rect_mul_char_eq_charPoly_mul (α β : ℕ → ℂ) (M₀ M K₀ K : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ∑ k ∈ Finset.Ioc K₀ (K₀ + K),
      α m * β k * χ ((m * k : ℕ) : ZMod q)) =
      charPoly α M₀ M χ * charPoly β K₀ K χ := by
  rw [charPoly_def, charPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_mul, map_mul]
  ring

/-- **Coupled Double-Sum Rectangular Bilinear Multiplicative Large Sieve** on `Q₀ < q ≤ Q`. -/
theorem bilinear_double_sum_large_sieve
    (α β : ℕ → ℂ) (M₀ M K₀ K Q₀ Q : ℕ) :
    ∑ q ∈ Finset.Ioc Q₀ Q, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M₀ (M₀ + M), ∑ k ∈ Finset.Ioc K₀ (K₀ + K),
          α m * β k * χ ((m * k : ℕ) : ZMod q)‖) ≤
      Real.sqrt ((M : ℝ) + Real.pi * (Q : ℝ) ^ 2) *
        Real.sqrt ((K : ℝ) + Real.pi * (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α m‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β k‖ ^ 2) := by
  simp_rw [sum_rect_mul_char_eq_charPoly_mul, norm_mul]
  exact bilinear_multiplicative_large_sieve α β M₀ M K₀ K Q₀ Q

/-! ### 5. Prime-Modulus Primitive Counts, Small-Parameter Evaluations, & Sharpness Witnesses -/

/-- For a prime modulus `p`, a Dirichlet character `χ : DirichletCharacter ℂ p` is primitive if and
only if it is non-principal (`χ ≠ 1`). -/
theorem isPrimitive_iff_ne_one_of_prime {p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ p) :
    χ.IsPrimitive ↔ χ ≠ 1 := by
  have hne : NeZero p := ⟨hp.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def, ne_eq, DirichletCharacter.eq_one_iff_conductor_eq_one]
  rcases hp.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with h1 | hp_eq
  · rw [h1]
    exact ⟨fun h ↦ absurd h.symm hp.ne_one, fun h ↦ absurd rfl h⟩
  · rw [hp_eq]
    exact ⟨fun _ ↦ hp.ne_one, fun _ ↦ rfl⟩

/-- For every prime modulus `p`, the number of primitive Dirichlet characters modulo `p` is
`p - 2`. -/
theorem card_primitive_of_prime {p : ℕ} (hp : p.Prime) :
    #(Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive)) = p - 2 := by
  classical
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hflt :
      Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive) =
        Finset.univ.erase (1 : DirichletCharacter ℂ p) := by
    ext χ
    simp [isPrimitive_iff_ne_one_of_prime hp χ]
  have hcard_all : Fintype.card (DirichletCharacter ℂ p) = p - 1 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p, Nat.totient_prime hp]
  rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_all]
  omega

/-- At prime modulus `p`, Davenport's local primitive character sum plus the principal deficit
`(p - 1)⁻¹ ‖∑_{b ∈ (ZMod p)ˣ} addCharPoly c M₀ N b‖ ^ 2` equals the full additive unit energy. -/
theorem davenport_prime_modulus_identity (c : ℕ → ℂ) (M₀ N : ℕ) {p : ℕ} (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ((p : ℝ) / ((p : ℝ) - 1)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive),
        ‖charPoly c M₀ N χ‖ ^ 2) +
      (((p : ℝ) - 1)⁻¹ * ‖∑ b : (ZMod p)ˣ, addCharPoly c M₀ N (b : ZMod p)‖ ^ 2) =
      ∑ b : (ZMod p)ˣ, ‖addCharPoly c M₀ N (b : ZMod p)‖ ^ 2 := by
  classical
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hp1_pos : 0 < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have htot_eq : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  let w : (ZMod p)ˣ → ℂ := fun b ↦ addCharPoly c M₀ N (b : ZMod p)
  have hparseval := sum_norm_units_mul_char_inv_sq w
  rw [htot_eq] at hparseval
  have hflt :
      Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive) =
        Finset.univ.erase (1 : DirichletCharacter ℂ p) := by
    ext χ
    simp [isPrimitive_iff_ne_one_of_prime hp χ]
  have hone :
      ‖∑ b : (ZMod p)ˣ, (1 : DirichletCharacter ℂ p)⁻¹ b * w b‖ ^ 2 =
        ‖∑ b : (ZMod p)ˣ, w b‖ ^ 2 := by
    congr 2
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inv_one, MulChar.one_apply b.isUnit, one_mul]
  have herase :
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
          ‖∑ b : (ZMod p)ˣ, χ⁻¹ b * w b‖ ^ 2 =
        (p : ℝ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive),
          ‖charPoly c M₀ N χ‖ ^ 2 := by
    rw [← hflt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    exact (mul_norm_charPoly_sq_of_isPrimitive c M₀ N (Finset.mem_filter.mp hχ).2).symm
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ p ↦ ‖∑ b : (ZMod p)ˣ, χ⁻¹ b * w b‖ ^ 2)
    (Finset.mem_univ (1 : DirichletCharacter ℂ p))
  rw [hone, herase] at hsplit
  have hcomb :
      ‖∑ b : (ZMod p)ˣ, w b‖ ^ 2 +
        (p : ℝ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive),
          ‖charPoly c M₀ N χ‖ ^ 2 =
        ((p : ℝ) - 1) * ∑ b : (ZMod p)ˣ, ‖w b‖ ^ 2 :=
    hsplit.trans hparseval
  apply mul_left_cancel₀ hp1_pos.ne'
  calc ((p : ℝ) - 1) *
        (((p : ℝ) / ((p : ℝ) - 1)) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive),
            ‖charPoly c M₀ N χ‖ ^ 2) +
          (((p : ℝ) - 1)⁻¹ * ‖∑ b : (ZMod p)ˣ, w b‖ ^ 2))
      = ‖∑ b : (ZMod p)ˣ, w b‖ ^ 2 +
          (p : ℝ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive),
            ‖charPoly c M₀ N χ‖ ^ 2 := by
        field_simp [hp1_pos.ne']
        ring
    _ = ((p : ℝ) - 1) * ∑ b : (ZMod p)ˣ, ‖w b‖ ^ 2 := hcomb

/-- Modulus `q = 2` admits zero primitive Dirichlet characters. -/
theorem filter_isPrimitive_level_two_eq_empty :
    Finset.univ.filter (fun χ : DirichletCharacter ℂ 2 ↦ χ.IsPrimitive) = ∅ := by
  rw [← Finset.card_eq_zero]
  simpa using card_primitive_of_prime Nat.prime_two

/-- Small-parameter sanity check at `q = 3, M₀ = 0, N = 1, c ≡ 1`: Davenport's local primitive
sum evaluates to `3 / 2`, while the additive unit-frequency RHS evaluates to `2`. -/
theorem small_param_eval_level_three_single :
    ((3 : ℝ) / (Nat.totient 3 : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 3 ↦ χ.IsPrimitive),
        ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2 = 3 / 2) ∧
    (∑ b : (ZMod 3)ˣ,
      ‖∑ n ∈ Finset.Ioc (0 : ℕ) (0 + 1),
        (1 : ℂ) * stdAddChar ((b : ZMod 3) * (n : ZMod 3))‖ ^ 2 = 2) := by
  have htot3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have hchar1 : ∀ χ : DirichletCharacter ℂ 3, ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2 = 1 := fun χ ↦ by
    rw [charPoly_one_length, zero_add, one_mul, Nat.cast_one, map_one, norm_one, one_pow]
  have hcard3 := card_primitive_of_prime Nat.prime_three
  constructor
  · simp_rw [hchar1]
    rw [Finset.sum_const, hcard3, htot3]
    norm_num
  · have hadd1 : ∀ b : (ZMod 3)ˣ,
        ‖∑ n ∈ Finset.Ioc (0 : ℕ) (0 + 1),
          (1 : ℂ) * stdAddChar ((b : ZMod 3) * (n : ZMod 3))‖ ^ 2 = 1 := fun b ↦ by
      have hIoc : Finset.Ioc (0 : ℕ) (0 + 1) = {1} := by decide
      have hcast : (b : ZMod 3) * ((1 : ℕ) : ZMod 3) = (((b : ZMod 3).val : ℤ) : ZMod 3) := by
        rw [Nat.cast_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hexp_arg :
          (2 : ℂ) * Real.pi * Complex.I * ((b : ZMod 3).val : ℤ) / (3 : ℕ) =
            ((2 * Real.pi * (b : ZMod 3).val / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hIoc, Finset.sum_singleton, one_mul, hcast, ZMod.stdAddChar_coe, hexp_arg,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    simp_rw [hadd1]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient 3, htot3]
    norm_num

/-- Small-parameter multi-modulus evaluations at `Q = 1, 2, 3` (`M₀ = 0, N = 1, c ≡ 1`) and
`Q = 2` (`M₀ = 0, N = 2, c ≡ 1`). -/
theorem small_param_multi_modulus_evals :
    (∑ q ∈ Finset.Icc (1 : ℕ) 1, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2) = 1) ∧
    (∑ q ∈ Finset.Icc (1 : ℕ) 2, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2) = 1) ∧
    (∑ q ∈ Finset.Icc (1 : ℕ) 3, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2) = 5 / 2) ∧
    (∑ q ∈ Finset.Icc (1 : ℕ) 2, ((q : ℝ) / q.totient) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖charPoly (fun _ ↦ 1) 0 2 χ‖ ^ 2) = 4) := by
  have hflt1 :
      Finset.univ.filter (fun χ : DirichletCharacter ℂ 1 ↦ χ.IsPrimitive) = Finset.univ :=
    Finset.filter_eq_self.mpr fun χ _ ↦ by
      rw [DirichletCharacter.level_one χ]
      exact DirichletCharacter.isPrimitive_one_level_one
  have h1_N1 :
      (((1 : ℕ) : ℝ) / (Nat.totient 1 : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 1 ↦ χ.IsPrimitive),
          ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2 = 1 := by
    rw [Nat.totient_one, Nat.cast_one, div_one, one_mul, hflt1, Fintype.sum_unique,
      charPoly_one_length, zero_add, one_mul, Nat.cast_one, map_one, norm_one, one_pow]
  have h1_N2 :
      (((1 : ℕ) : ℝ) / (Nat.totient 1 : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 1 ↦ χ.IsPrimitive),
          ‖charPoly (fun _ ↦ 1) 0 2 χ‖ ^ 2 = 4 := by
    have h1 : (default : DirichletCharacter ℂ 1) = 1 := DirichletCharacter.level_one _
    have hu2 : IsUnit ((2 : ℕ) : ZMod 1) := by
      rw [Subsingleton.elim ((2 : ℕ) : ZMod 1) 1]
      exact isUnit_one
    rw [Nat.totient_one, Nat.cast_one, div_one, one_mul, hflt1, Fintype.sum_unique,
      charPoly_succ_length, charPoly_one_length, h1, zero_add, one_mul, one_mul, Nat.cast_one,
      map_one, MulChar.one_apply hu2]
    norm_num
  have hIcc1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hIcc2 : Finset.Icc (1 : ℕ) 2 = insert 2 {1} := by decide
  have hIcc3 : Finset.Icc (1 : ℕ) 3 = insert 3 (insert 2 {1}) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hIcc1, Finset.sum_singleton]
    exact h1_N1
  · rw [hIcc2, Finset.sum_insert (by decide), Finset.sum_singleton,
      filter_isPrimitive_level_two_eq_empty, Finset.sum_empty, mul_zero, zero_add]
    exact h1_N1
  · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      filter_isPrimitive_level_two_eq_empty, Finset.sum_empty, mul_zero, zero_add]
    have h3 := small_param_eval_level_three_single.1
    push_cast at h1_N1 h3 ⊢
    linarith
  · rw [hIcc2, Finset.sum_insert (by decide), Finset.sum_singleton,
      filter_isPrimitive_level_two_eq_empty, Finset.sum_empty, mul_zero, zero_add]
    exact h1_N2

/-- **Counterexample evaluation at `q = 2, M₀ = 0, N = 2, c ≡ 1`**: if the primitive-character
filter is omitted at `q = 2`, the unfiltered Dirichlet character sum equals `2`, whereas the
unit-frequency additive exponential sum on the right-hand side vanishes identically (`0`). -/
theorem unfiltered_davenport_counterexample_eval :
    (((2 : ℝ) / (Nat.totient 2 : ℝ)) *
      ∑ χ : DirichletCharacter ℂ 2, ‖charPoly (fun _ ↦ 1) 0 2 χ‖ ^ 2 = 2) ∧
    (∑ b : (ZMod 2)ˣ,
      ‖∑ n ∈ Finset.Ioc (0 : ℕ) (0 + 2),
        (1 : ℂ) * stdAddChar ((b : ZMod 2) * (n : ZMod 2))‖ ^ 2 = 0) := by
  have htot2 : Nat.totient 2 = 1 := Nat.totient_prime Nat.prime_two
  constructor
  · have hcard_char : Fintype.card (DirichletCharacter ℂ 2) = 1 := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 2, htot2]
    have huniv_char : (Finset.univ : Finset (DirichletCharacter ℂ 2)) = {1} := by
      ext χ
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fintype.card_le_one_iff.mp hcard_char.le χ 1
    have h2_zero : ((2 : ℕ) : ZMod 2) = 0 := by decide
    have hval1 : charPoly (fun _ ↦ 1) 0 2 (1 : DirichletCharacter ℂ 2) = 1 := by
      rw [charPoly_succ_length, charPoly_one_length, zero_add, one_mul, one_mul, Nat.cast_one,
        map_one, show (1 + 1 : ℕ) = 2 from rfl, h2_zero,
        DirichletCharacter.map_zero' _ (by decide : (2 : ℕ) ≠ 1), add_zero]
    rw [htot2, Nat.cast_one, div_one, huniv_char, Finset.sum_singleton, hval1]
    norm_num
  · have hcard_u : Fintype.card (ZMod 2)ˣ = 1 := by
      rw [ZMod.card_units_eq_totient 2, htot2]
    have huniv_u : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fintype.card_le_one_iff.mp hcard_u.le b 1
    have hIoc2 : Finset.Ioc (0 : ℕ) (0 + 2) = insert 1 {2} := by decide
    have hstd1 : stdAddChar ((1 : ℕ) : ZMod 2) = -1 := by
      have hc : ((1 : ℕ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by decide
      have harg : (2 : ℂ) * Real.pi * Complex.I * (1 : ℤ) / (2 : ℕ) = Real.pi * Complex.I := by
        push_cast
        ring
      rw [hc, ZMod.stdAddChar_coe, harg, Complex.exp_pi_mul_I]
    have hstd2 : stdAddChar ((2 : ℕ) : ZMod 2) = 1 := by
      have hc : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [hc, AddChar.map_zero_eq_one]
    rw [huniv_u, Finset.sum_singleton, Units.val_one, hIoc2, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp_rw [one_mul]
    rw [hstd1, hstd2, neg_add_cancel, norm_zero]
    norm_num

/-- **Necessity of the Primitive-Character Filter in Davenport Ch. 27 Theorem 2**:
at `q = 2, M₀ = 0, N = 2, c ≡ 1`, dropping the `χ.IsPrimitive` filter strictly violates Davenport's
local bound (`2 ≤ 0` fails). -/
theorem not_davenport_bound_without_primitive_filter :
    ¬ (((2 : ℝ) / (Nat.totient 2 : ℝ)) *
      ∑ χ : DirichletCharacter ℂ 2, ‖charPoly (fun _ ↦ 1) 0 2 χ‖ ^ 2 ≤
      ∑ b : (ZMod 2)ˣ,
        ‖∑ n ∈ Finset.Ioc (0 : ℕ) (0 + 2),
          (1 : ℂ) * stdAddChar ((b : ZMod 2) * (n : ZMod 2))‖ ^ 2) := by
  obtain ⟨hlhs, hrhs⟩ := unfiltered_davenport_counterexample_eval
  rw [hlhs, hrhs]
  norm_num

/-- **Quadratic `Q^2`-growth witness on a 1-term sequence (`M₀ = 0, N = 1, c ≡ 1`)**:
for every `Q : ℕ`, the multi-modulus primitive character sum is at least the prime sum
`∑_{p ≤ Q, p prime} (p - 2)`. -/
theorem sum_prime_sub_two_le_single_term_lhs (Q : ℕ) :
    ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, ((p : ℝ) - 2) ≤
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
          ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2) := by
  have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆ Finset.Icc 1 Q := Finset.filter_subset _ _
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
  have hchar1 : ∀ χ : DirichletCharacter ℂ p, ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2 = 1 := fun χ ↦ by
    rw [charPoly_one_length, zero_add, one_mul, Nat.cast_one, map_one, norm_one, one_pow]
  simp_rw [hchar1]
  rw [Finset.sum_const, card_primitive_of_prime hp_pr, nsmul_one, Nat.cast_sub hp_pr.two_le,
    Nat.cast_ofNat]
  have htot_pos : (0 : ℝ) < p.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp_pr.pos)
  have hone_le : 1 ≤ (p : ℝ) / p.totient :=
    (one_le_div htot_pos).mpr (by exact_mod_cast p.totient_le)
  exact le_mul_of_one_le_left (by linarith) hone_le

/-- **Unboundedness in `Q` at fixed length `N = 1`**: no bound depending solely on `N` and
`∑ ‖c n‖ ^ 2` (here both equal to `1`) can hold uniformly in `Q`, as the `N = 1` primitive
character sum exceeds any real constant `B` for suitable `Q`. -/
theorem exists_single_term_lhs_gt (B : ℝ) :
    ∃ Q : ℕ, B <
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
          ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2) := by
  let K : ℕ := ⌈max B 0⌉₊ + 3
  obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes K
  refine ⟨p, ?_⟩
  have hp_mem : p ∈ (Finset.Icc 1 p).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, le_rfl⟩, hp_pr⟩
  have hB_lt : B < (p : ℝ) - 2 := by
    have hceil : B ≤ (⌈max B 0⌉₊ : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    have hpR : (K : ℝ) ≤ p := by exact_mod_cast hp_ge
    have hK_eq : (K : ℝ) = (⌈max B 0⌉₊ : ℝ) + 3 := by
      dsimp [K]
      push_cast
      ring
    linarith
  have hsingle : (p : ℝ) - 2 ≤ ∑ r ∈ (Finset.Icc 1 p).filter Nat.Prime, ((r : ℝ) - 2) := by
    refine Finset.single_le_sum (f := fun r : ℕ ↦ (r : ℝ) - 2) (fun r hr ↦ ?_) hp_mem
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_filter.mp hr).2.two_le
    linarith
  exact hB_lt.trans_le (hsingle.trans (sum_prime_sub_two_le_single_term_lhs p))

end NumberTheory.SieveMethods.VaughanDispersion.MultiplicativeLargeSieve
