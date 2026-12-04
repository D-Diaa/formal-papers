module

public import PaperLib.NumberTheory.FaltingsMordell.FermatCurve

/-!
# Generalized Diagonal Fermat Curves and Primitive Integer Solutions

This module extends the smooth projective plane curve and Fermat curve infrastructure of
`PaperLib.NumberTheory.FaltingsMordell.FermatCurve` to generalized diagonal Fermat curves
`a X₀ⁿ + b X₁ⁿ + c X₂ⁿ = 0` over commutative rings, fields, algebraic number fields, and `ℤ`:

1. **Diagonal Fermat polynomials and nonsingularity**: defines `diagonalFermatPoly R a b c n`,
   establishes homogeneity, evaluation, base-change map, dehomogenizations, partial derivatives,
   universal nonsingularity and irreducibility when `a, b, c, n ≠ 0` in `K`, and sharpness
   counterexamples showing that vanishing of any coefficient destroys universal nonsingularity
   for all `n ≥ 2`.
2. **Diagonal Fermat projective curves and `HasFaltingsMordell` finiteness**: defines
   `diagonalFermatCurve R a b c n`, establishes properness, smoothness of relative dimension `1`,
   geometric integrality, the cohomological genus formula `(n - 1) * (n - 2) / 2`, and (Lean with
   standard axioms)
   finiteness of projective `K`-rational points and affine solutions under `HasFaltingsMordell K`
   for `n ≥ 4`.
3. **Primitive integer solutions, number-field corollaries, and sharpness**: defines the
   projective and nonzero-coordinate primitive integer solution sets
   `projPrimitiveDiagonalFermatSolutions` and `primitiveDiagonalFermatSolutions`, characterizes
   triple coprimality via the unit ideal `Ideal.span {x, y, z} = ⊤`, transfers finiteness from
   `HasFaltingsMordell ℚ` across all three affine charts via `2`-to-`1` primitive fibers, deduces
   unconditional `@[megatheorem_corollary]` finiteness over number fields and `ℤ`, and proves
   sharpness under standard Lean axioms witnesses at `n = 1`, `n = 2` (Pythagorean triples), and
   `c = 0` (`n = 4`).

## Main declarations

- `TauCeti`: `diagonalFermatPoly`, `diagonalFermatPoly_def`, `isHomogeneous_diagonalFermatPoly`,
  `aeval_diagonalFermatPoly`, `eval_diagonalFermatPoly`, `map_diagonalFermatPoly`,
  `diagonalFermatPoly_one_one_neg_one`, `dehomogenize_zero_diagonalFermatPoly`,
  `dehomogenize_one_diagonalFermatPoly`, `dehomogenize_two_diagonalFermatPoly`,
  `aeval_pderiv_zero_diagonalFermatPoly`, `aeval_pderiv_one_diagonalFermatPoly`,
  `aeval_pderiv_two_diagonalFermatPoly`, `exists_aeval_pderiv_diagonalFermatPoly_ne_zero`,
  `isUniversallyNonsingular_diagonalFermatPoly`, `instIsUniversallyNonsingularDiagonalFermatPoly`,
  `irreducible_diagonalFermatPoly`,
  `not_isUniversallyNonsingular_diagonalFermatPoly_of_eq_zero_left`,
  `not_isUniversallyNonsingular_diagonalFermatPoly_of_eq_zero_mid`,
  `not_isUniversallyNonsingular_diagonalFermatPoly_of_eq_zero_right`
- `TauCeti.AlgebraicGeometry` (under standard Lean axioms): `diagonalFermatCurve`,
  `diagonalFermatCurve_def`,
  `isProper_diagonalFermatCurve_over`, `smoothOfRelativeDimension_one_diagonalFermatCurve`,
  `geometricallyIntegral_diagonalFermatCurve`, `genus_diagonalFermatCurve_of_neZero`,
  `genus_diagonalFermatCurve`, `finite_rationalPoint_diagonalFermatCurve`,
  `finite_diagonalFermat_affine_solutions`, `projPrimitiveDiagonalFermatSolutions`,
  `projPrimitiveDiagonalFermatSolutions_def`, `mem_projPrimitiveDiagonalFermatSolutions_iff`,
  `primitiveDiagonalFermatSolutions`, `primitiveDiagonalFermatSolutions_def`,
  `mem_primitiveDiagonalFermatSolutions_iff`, `primitiveDiagonalFermatSolutions_subset_proj`,
  `gcd_triple_eq_one_iff_ideal_span_eq_top`,
  `finite_projPrimitiveDiagonalFermatSolutions_of_hasFaltingsMordell`,
  `finite_primitiveDiagonalFermatSolutions_of_hasFaltingsMordell`,
  `infinite_projPrimitiveDiagonalFermatSolutions_one`,
  `infinite_primitiveDiagonalFermatSolutions_two`,
  `infinite_projPrimitiveDiagonalFermatSolutions_zero_coeff`
- `TauCeti.AlgebraicGeometry` (`@[megatheorem_corollary]`):
  `finite_diagonalFermat_of_numberField`, `finite_diagonalFermat_primitive_solutions`
-/

public noncomputable section

open AlgebraicGeometry MvPolynomial

universe u

/-! ### 1. Diagonal Fermat polynomials and universal nonsingularity -/

namespace TauCeti

section DiagonalFermatPoly

variable (R : Type*) [CommRing R]

/-- The **diagonal Fermat homogeneous polynomial**
`a X₀ⁿ + b X₁ⁿ + c X₂ⁿ ∈ R[X₀, X₁, X₂]`. -/
def diagonalFermatPoly (a b c : R) (n : ℕ) : MvPolynomial (Fin 3) R :=
  C a * X 0 ^ n + C b * X 1 ^ n + C c * X 2 ^ n

/-- Definitional expansion of `diagonalFermatPoly`. -/
theorem diagonalFermatPoly_def (a b c : R) (n : ℕ) :
    diagonalFermatPoly R a b c n = C a * X 0 ^ n + C b * X 1 ^ n + C c * X 2 ^ n := (rfl)

/-- `diagonalFermatPoly R a b c n` is homogeneous of degree `n`. -/
theorem isHomogeneous_diagonalFermatPoly (a b c : R) (n : ℕ) :
    (diagonalFermatPoly R a b c n).IsHomogeneous n := by
  have hterm (r : R) (i : Fin 3) :
      (C r * (X i : MvPolynomial (Fin 3) R) ^ n).IsHomogeneous n := by
    simpa using (isHomogeneous_C (Fin 3) r).mul (isHomogeneous_X_pow (R := R) i n)
  rw [diagonalFermatPoly_def]
  exact ((hterm a 0).add (hterm b 1)).add (hterm c 2)

/-- Specializing `diagonalFermatPoly` to `(1, 1, -1)` recovers `fermatPoly`. -/
@[simp, grind =]
theorem diagonalFermatPoly_one_one_neg_one (n : ℕ) :
    diagonalFermatPoly R 1 1 (-1) n = fermatPoly R n := by
  simp [diagonalFermatPoly_def, fermatPoly_def, sub_eq_add_neg]

variable {R}

/-- `aeval` formula for `diagonalFermatPoly`. -/
@[simp, grind =]
theorem aeval_diagonalFermatPoly {A : Type*} [CommRing A] [Algebra R A] (a b c : R) (n : ℕ)
    (v : Fin 3 → A) :
    aeval v (diagonalFermatPoly R a b c n) =
      algebraMap R A a * v 0 ^ n + algebraMap R A b * v 1 ^ n + algebraMap R A c * v 2 ^ n := by
  simp [diagonalFermatPoly_def]

/-- `eval` formula for `diagonalFermatPoly`. -/
@[simp, grind =]
theorem eval_diagonalFermatPoly (a b c : R) (n : ℕ) (v : Fin 3 → R) :
    eval v (diagonalFermatPoly R a b c n) = a * v 0 ^ n + b * v 1 ^ n + c * v 2 ^ n :=
  aeval_diagonalFermatPoly a b c n v

/-- Coefficient base change of `diagonalFermatPoly` along a ring homomorphism `φ : R →+* S`. -/
@[simp, grind =]
theorem map_diagonalFermatPoly {S : Type*} [CommRing S] (φ : R →+* S) (a b c : R) (n : ℕ) :
    (diagonalFermatPoly R a b c n).map φ = diagonalFermatPoly S (φ a) (φ b) (φ c) n := by
  simp [diagonalFermatPoly_def]

variable (R) in
/-- Dehomogenization of `diagonalFermatPoly R a b c n` at `X₀ = 1`. -/
@[simp, grind =]
theorem dehomogenize_zero_diagonalFermatPoly (a b c : R) (n : ℕ) :
    dehomogenize 0 (diagonalFermatPoly R a b c n) = C a + C b * X 0 ^ n + C c * X 1 ^ n := by
  simp only [diagonalFermatPoly_def, map_add, map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, dehomogenize_X]
  change C a * 1 ^ n + C b * X 0 ^ n + C c * X 1 ^ n = C a + C b * X 0 ^ n + C c * X 1 ^ n
  rw [one_pow, mul_one]

variable (R) in
/-- Dehomogenization of `diagonalFermatPoly R a b c n` at `X₁ = 1`. -/
@[simp, grind =]
theorem dehomogenize_one_diagonalFermatPoly (a b c : R) (n : ℕ) :
    dehomogenize 1 (diagonalFermatPoly R a b c n) = C a * X 0 ^ n + C b + C c * X 1 ^ n := by
  simp only [diagonalFermatPoly_def, map_add, map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, dehomogenize_X]
  change C a * X 0 ^ n + C b * 1 ^ n + C c * X 1 ^ n = C a * X 0 ^ n + C b + C c * X 1 ^ n
  rw [one_pow, mul_one]

variable (R) in
/-- Dehomogenization of `diagonalFermatPoly R a b c n` at `X₂ = 1`. -/
@[simp, grind =]
theorem dehomogenize_two_diagonalFermatPoly (a b c : R) (n : ℕ) :
    dehomogenize 2 (diagonalFermatPoly R a b c n) = C a * X 0 ^ n + C b * X 1 ^ n + C c := by
  simp only [diagonalFermatPoly_def, map_add, map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, dehomogenize_X]
  change C a * X 0 ^ n + C b * X 1 ^ n + C c * 1 ^ n = C a * X 0 ^ n + C b * X 1 ^ n + C c
  rw [one_pow, mul_one]

/-- Evaluation of the `0`-th partial derivative of `diagonalFermatPoly`. -/
@[simp, grind =]
theorem aeval_pderiv_zero_diagonalFermatPoly {A : Type*} [CommRing A] [Algebra R A] (a b c : R)
    (n : ℕ) (v : Fin 3 → A) :
    aeval v (pderiv 0 (diagonalFermatPoly R a b c n)) =
      algebraMap R A a * (n * v 0 ^ (n - 1)) := by
  simp [diagonalFermatPoly_def, Derivation.leibniz, Derivation.leibniz_pow]

/-- Evaluation of the `1`-st partial derivative of `diagonalFermatPoly`. -/
@[simp, grind =]
theorem aeval_pderiv_one_diagonalFermatPoly {A : Type*} [CommRing A] [Algebra R A] (a b c : R)
    (n : ℕ) (v : Fin 3 → A) :
    aeval v (pderiv 1 (diagonalFermatPoly R a b c n)) =
      algebraMap R A b * (n * v 1 ^ (n - 1)) := by
  simp [diagonalFermatPoly_def, Derivation.leibniz, Derivation.leibniz_pow]

/-- Evaluation of the `2`-nd partial derivative of `diagonalFermatPoly`. -/
@[simp, grind =]
theorem aeval_pderiv_two_diagonalFermatPoly {A : Type*} [CommRing A] [Algebra R A] (a b c : R)
    (n : ℕ) (v : Fin 3 → A) :
    aeval v (pderiv 2 (diagonalFermatPoly R a b c n)) =
      algebraMap R A c * (n * v 2 ^ (n - 1)) := by
  simp [diagonalFermatPoly_def, Derivation.leibniz, Derivation.leibniz_pow]

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]

/-- Over an integral domain `A` in which `a, b, c, n` are all nonzero, every nonzero point
`v : Fin 3 → A` has a nonvanishing partial derivative of `diagonalFermatPoly R a b c n`. -/
theorem exists_aeval_pderiv_diagonalFermatPoly_ne_zero {a b c : R} {n : ℕ}
    (ha : algebraMap R A a ≠ 0) (hb : algebraMap R A b ≠ 0) (hc : algebraMap R A c ≠ 0)
    (hnA : (n : A) ≠ 0) {v : Fin 3 → A} (hv : v ≠ 0) :
    ∃ j : Fin 3, aeval v (pderiv j (diagonalFermatPoly R a b c n)) ≠ 0 := by
  obtain ⟨j, hvj⟩ := Function.ne_iff.mp hv
  have hpow : (n : A) * v j ^ (n - 1) ≠ 0 := mul_ne_zero hnA (pow_ne_zero (n - 1) hvj)
  refine ⟨j, ?_⟩
  fin_cases j
  · simpa using mul_ne_zero ha hpow
  · simpa using mul_ne_zero hb hpow
  · simpa using mul_ne_zero hc hpow

end Domain

section Field

/-- Over a field `K` with `a, b, c ≠ 0` and `(n : K) ≠ 0`, `diagonalFermatPoly K a b c n` is
universally nonsingular over `K`. -/
theorem isUniversallyNonsingular_diagonalFermatPoly {K : Type u} [Field K] {a b c : K} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hnK : (n : K) ≠ 0) :
    IsUniversallyNonsingular (diagonalFermatPoly K a b c n) where
  exists_aeval_pderiv_ne_zero Ω _ _ _ v hv _ := by
    have hnΩ : (n : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap K Ω) n]; exact (map_ne_zero (algebraMap K Ω)).mpr hnK
    exact exists_aeval_pderiv_diagonalFermatPoly_ne_zero
      ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb) ((map_ne_zero _).mpr hc) hnΩ hv

/-- Typeclass instance for universal nonsingularity of `diagonalFermatPoly K a b c n` under
`NeZero` instances on `a, b, c` and `(n : K)`. -/
instance instIsUniversallyNonsingularDiagonalFermatPoly (K : Type u) [Field K]
    (a b c : K) (n : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero (n : K)] :
    IsUniversallyNonsingular (diagonalFermatPoly K a b c n) :=
  isUniversallyNonsingular_diagonalFermatPoly (NeZero.ne a) (NeZero.ne b) (NeZero.ne c)
    (NeZero.ne (n : K))

/-- Over a field `K` with `a, b, c ≠ 0` and `(n : K) ≠ 0`, `diagonalFermatPoly K a b c n` is
irreducible in `K[X₀, X₁, X₂]`. -/
theorem irreducible_diagonalFermatPoly {K : Type*} [Field K] {a b c : K} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hnK : (n : K) ≠ 0) :
    Irreducible (diagonalFermatPoly K a b c n) :=
  (isUniversallyNonsingular_diagonalFermatPoly ha hb hc hnK).irreducible
    (isHomogeneous_diagonalFermatPoly K a b c n)
    (Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hnK Nat.cast_zero))

private theorem not_isUniversallyNonsingular_diagonalFermatPoly_aux {K : Type u} [Field K]
    {a b c : K} {n : ℕ} (hn : 2 ≤ n) (i : Fin 3) (hi : ![a, b, c] i = 0) :
    ¬ IsUniversallyNonsingular (diagonalFermatPoly K a b c n) := by
  intro h
  let v : Fin 3 → AlgebraicClosure K := Pi.single i 1
  have hv : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : AlgebraicClosure K) ≠ 0)
    (by simpa [v] using congrFun h0 i)
  have hzero_n : (0 : AlgebraicClosure K) ^ n = 0 := zero_pow (by omega)
  have hzero_pred : (0 : AlgebraicClosure K) ^ (n - 1) = 0 := zero_pow (by omega)
  have hvG : aeval v (diagonalFermatPoly K a b c n) = 0 := by
    fin_cases i
    · have ha : a = 0 := hi; simp [v, ha, hzero_n]
    · have hb : b = 0 := hi; simp [v, hb, hzero_n]
    · have hc : c = 0 := hi; simp [v, hc, hzero_n]
  obtain ⟨j, hj⟩ := h.exists_aeval_pderiv_ne_zero (AlgebraicClosure K) v hv hvG
  refine hj ?_
  fin_cases i
  · have ha : a = 0 := hi; fin_cases j <;> simp [v, ha, hzero_pred]
  · have hb : b = 0 := hi; fin_cases j <;> simp [v, hb, hzero_pred]
  · have hc : c = 0 := hi; fin_cases j <;> simp [v, hc, hzero_pred]

/-- Sharpness witness: for `n ≥ 2`, setting the `X₀ⁿ` coefficient to `0` destroys universal
nonsingularity of `diagonalFermatPoly K 0 b c n`. -/
theorem not_isUniversallyNonsingular_diagonalFermatPoly_of_eq_zero_left {K : Type u} [Field K]
    (b c : K) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUniversallyNonsingular (diagonalFermatPoly K 0 b c n) :=
  not_isUniversallyNonsingular_diagonalFermatPoly_aux hn 0 rfl

/-- Sharpness witness: for `n ≥ 2`, setting the `X₁ⁿ` coefficient to `0` destroys universal
nonsingularity of `diagonalFermatPoly K a 0 c n`. -/
theorem not_isUniversallyNonsingular_diagonalFermatPoly_of_eq_zero_mid {K : Type u} [Field K]
    (a c : K) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUniversallyNonsingular (diagonalFermatPoly K a 0 c n) :=
  not_isUniversallyNonsingular_diagonalFermatPoly_aux hn 1 rfl

/-- Sharpness witness: for `n ≥ 2`, setting the `X₂ⁿ` coefficient to `0` destroys universal
nonsingularity of `diagonalFermatPoly K a b 0 n`. -/
theorem not_isUniversallyNonsingular_diagonalFermatPoly_of_eq_zero_right {K : Type u} [Field K]
    (a b : K) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUniversallyNonsingular (diagonalFermatPoly K a b 0 n) :=
  not_isUniversallyNonsingular_diagonalFermatPoly_aux hn 2 rfl

end Field

end DiagonalFermatPoly

end TauCeti

/-! ### 2. Diagonal Fermat projective curves and `HasFaltingsMordell` finiteness -/

namespace TauCeti.AlgebraicGeometry

/-- The **diagonal Fermat projective plane curve**
`C_{a,b,c,n} = Proj (R[X₀, X₁, X₂] ⧸ (a X₀ⁿ + b X₁ⁿ + c X₂ⁿ))`. -/
abbrev diagonalFermatCurve (R : Type u) [CommRing R] (a b c : R) (n : ℕ) : Scheme.{u} :=
  projectivePlaneCurve (isHomogeneous_diagonalFermatPoly R a b c n)

/-- Definitional expansion of `diagonalFermatCurve`. -/
theorem diagonalFermatCurve_def (R : Type u) [CommRing R] (a b c : R) (n : ℕ) :
    diagonalFermatCurve R a b c n =
      projectivePlaneCurve (isHomogeneous_diagonalFermatPoly R a b c n) := (rfl)

/-- For any commutative ring `R`, coefficients `a, b, c : R`, and `n : ℕ`,
`diagonalFermatCurve R a b c n` is proper over `Spec R`. -/
theorem isProper_diagonalFermatCurve_over (R : Type u) [CommRing R] (a b c : R) (n : ℕ) :
    IsProper (diagonalFermatCurve R a b c n ↘ Spec (.of R)) := inferInstance

/-- Over a field `K` with `a, b, c ≠ 0` and `(n : K) ≠ 0`, `diagonalFermatCurve K a b c n` is
smooth of relative dimension `1` over `Spec K`. -/
theorem smoothOfRelativeDimension_one_diagonalFermatCurve {K : Type u} [Field K] {a b c : K}
    {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hnK : (n : K) ≠ 0) :
    SmoothOfRelativeDimension 1 (diagonalFermatCurve K a b c n ↘ Spec (.of K)) :=
  have := isUniversallyNonsingular_diagonalFermatPoly ha hb hc hnK; inferInstance

/-- Over a field `K` with `a, b, c ≠ 0` and `(n : K) ≠ 0`, `diagonalFermatCurve K a b c n` is
geometrically integral over `Spec K`. -/
theorem geometricallyIntegral_diagonalFermatCurve {K : Type u} [Field K] {a b c : K} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hnK : (n : K) ≠ 0) :
    GeometricallyIntegral (diagonalFermatCurve K a b c n ↘ Spec (.of K)) :=
  projectivePlaneCurve.geometricallyIntegral (isHomogeneous_diagonalFermatPoly K a b c n)
    (Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hnK Nat.cast_zero))
    (isUniversallyNonsingular_diagonalFermatPoly ha hb hc hnK)

/-- Cohomological genus `(n - 1) * (n - 2) / 2` for `diagonalFermatCurve K a b c n` under `NeZero`
instances. -/
theorem genus_diagonalFermatCurve_of_neZero (K : Type u) [Field K] (a b c : K) (n : ℕ)
    [NeZero a] [NeZero b] [NeZero c] [NeZero n] [NeZero (n : K)] :
    (diagonalFermatCurve K a b c n).genus K = (n - 1) * (n - 2) / 2 :=
  projectivePlaneCurve.genus_of_neZero (isHomogeneous_diagonalFermatPoly K a b c n)

/-- **Cohomological genus of the diagonal Fermat curve**: over a field `K` with `a, b, c ≠ 0` and
`(n : K) ≠ 0`, `(diagonalFermatCurve K a b c n).genus K = (n - 1) * (n - 2) / 2`. -/
theorem genus_diagonalFermatCurve {K : Type u} [Field K] {a b c : K} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hnK : (n : K) ≠ 0) :
    have : NeZero a := ⟨ha⟩
    have : NeZero b := ⟨hb⟩
    have : NeZero c := ⟨hc⟩
    have : NeZero n := ⟨by rintro rfl; exact hnK Nat.cast_zero⟩
    have : NeZero (n : K) := ⟨hnK⟩
    (diagonalFermatCurve K a b c n).genus K = (n - 1) * (n - 2) / 2 :=
  let _ : NeZero a := ⟨ha⟩
  let _ : NeZero b := ⟨hb⟩
  let _ : NeZero c := ⟨hc⟩
  let _ : NeZero n := ⟨by rintro rfl; exact hnK Nat.cast_zero⟩
  let _ : NeZero (n : K) := ⟨hnK⟩
  genus_diagonalFermatCurve_of_neZero K a b c n

/-- Over a field `K` satisfying `HasFaltingsMordell K`, if `a, b, c ≠ 0`, `(n : K) ≠ 0`, and
`4 ≤ n`, then `diagonalFermatCurve K a b c n` has finitely many `K`-rational points. -/
theorem finite_rationalPoint_diagonalFermatCurve {K : Type u} [Field K] [HasFaltingsMordell K]
    {a b c : K} {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hnK : (n : K) ≠ 0)
    (hn : 4 ≤ n) :
    Finite ((diagonalFermatCurve K a b c n ↘ Spec (.of K)).RationalPoint K) :=
  projectivePlaneCurve.finite_rationalPoint (isHomogeneous_diagonalFermatPoly K a b c n) hn
    (isUniversallyNonsingular_diagonalFermatPoly ha hb hc hnK)

/-- Over a field `K` satisfying `HasFaltingsMordell K`, if `a, b, c ≠ 0`, `(n : K) ≠ 0`, and
`4 ≤ n`, then the affine solution set `{p : K × K | a * p.1 ^ n + b * p.2 ^ n + c = 0}` is
finite. -/
theorem finite_diagonalFermat_affine_solutions {K : Type u} [Field K] [HasFaltingsMordell K]
    {a b c : K} {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hnK : (n : K) ≠ 0)
    (hn : 4 ≤ n) :
    {p : K × K | a * p.1 ^ n + b * p.2 ^ n + c = 0}.Finite := by
  have hfin : {q : Fin 2 → K |
      aeval q (dehomogenize 2 (diagonalFermatPoly K a b c n)) = 0}.Finite :=
    projectivePlaneCurve.finite_dehomogenize_zeros (isHomogeneous_diagonalFermatPoly K a b c n)
      hn (isUniversallyNonsingular_diagonalFermatPoly ha hb hc hnK) 2
  let pairToVec : K × K → (Fin 2 → K) := fun p ↦ ![p.1, p.2]
  have hinj : Function.Injective pairToVec := fun p₁ p₂ h ↦
    Prod.ext (by simpa [pairToVec] using congrFun h 0) (by simpa [pairToVec] using congrFun h 1)
  refine (hfin.preimage hinj.injOn).subset fun p hp ↦ ?_
  change aeval ![p.1, p.2] (dehomogenize 2 (diagonalFermatPoly K a b c n)) = 0
  simpa using hp

/-! ### 3. Primitive integer solutions and number-field corollaries -/

/-- The set of **projective primitive integer solutions** `(x, y, z) ∈ ℤ³ \ {(0, 0, 0)}` to
`a xⁿ + b yⁿ + c zⁿ = 0` with `gcd(gcd(x, y), z) = 1`. -/
def projPrimitiveDiagonalFermatSolutions (a b c : ℤ) (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | p ≠ (0, 0, 0) ∧ a * p.1 ^ n + b * p.2.1 ^ n + c * p.2.2 ^ n = 0 ∧
    Int.gcd (Int.gcd p.1 p.2.1) p.2.2 = 1}

/-- Definitional expansion of `projPrimitiveDiagonalFermatSolutions`. -/
theorem projPrimitiveDiagonalFermatSolutions_def (a b c : ℤ) (n : ℕ) :
    projPrimitiveDiagonalFermatSolutions a b c n =
      {p | p ≠ (0, 0, 0) ∧ a * p.1 ^ n + b * p.2.1 ^ n + c * p.2.2 ^ n = 0 ∧
        Int.gcd (Int.gcd p.1 p.2.1) p.2.2 = 1} := (rfl)

/-- Membership characterization for `projPrimitiveDiagonalFermatSolutions`. -/
@[simp, grind =]
theorem mem_projPrimitiveDiagonalFermatSolutions_iff {a b c : ℤ} {n : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ projPrimitiveDiagonalFermatSolutions a b c n ↔
      p ≠ (0, 0, 0) ∧ a * p.1 ^ n + b * p.2.1 ^ n + c * p.2.2 ^ n = 0 ∧
        Int.gcd (Int.gcd p.1 p.2.1) p.2.2 = 1 := Iff.rfl

/-- The set of **nonzero-coordinate primitive integer solutions** `(x, y, z) ∈ ℤ³` with
`x ≠ 0`, `y ≠ 0`, `z ≠ 0`, `a xⁿ + b yⁿ + c zⁿ = 0`, and `gcd(gcd(x, y), z) = 1`. -/
def primitiveDiagonalFermatSolutions (a b c : ℤ) (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ a * p.1 ^ n + b * p.2.1 ^ n + c * p.2.2 ^ n = 0 ∧
    Int.gcd (Int.gcd p.1 p.2.1) p.2.2 = 1}

/-- Definitional expansion of `primitiveDiagonalFermatSolutions`. -/
theorem primitiveDiagonalFermatSolutions_def (a b c : ℤ) (n : ℕ) :
    primitiveDiagonalFermatSolutions a b c n =
      {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ a * p.1 ^ n + b * p.2.1 ^ n + c * p.2.2 ^ n = 0 ∧
        Int.gcd (Int.gcd p.1 p.2.1) p.2.2 = 1} := (rfl)

/-- Membership characterization for `primitiveDiagonalFermatSolutions`. -/
@[simp, grind =]
theorem mem_primitiveDiagonalFermatSolutions_iff {a b c : ℤ} {n : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ primitiveDiagonalFermatSolutions a b c n ↔
      p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ a * p.1 ^ n + b * p.2.1 ^ n + c * p.2.2 ^ n = 0 ∧
        Int.gcd (Int.gcd p.1 p.2.1) p.2.2 = 1 := Iff.rfl

/-- Every nonzero-coordinate primitive solution is a projective primitive solution. -/
theorem primitiveDiagonalFermatSolutions_subset_proj (a b c : ℤ) (n : ℕ) :
    primitiveDiagonalFermatSolutions a b c n ⊆ projPrimitiveDiagonalFermatSolutions a b c n := by
  rintro ⟨x, y, z⟩ ⟨hx, _, _, heq, hgcd⟩
  refine ⟨fun h0 ↦ hx (congrArg Prod.fst h0), heq, hgcd⟩

/-- Three integers `x, y, z : ℤ` have `Int.gcd (Int.gcd x y) z = 1` if and only if they generate
the unit ideal `⊤` of `ℤ`. -/
theorem gcd_triple_eq_one_iff_ideal_span_eq_top (x y z : ℤ) :
    Int.gcd (Int.gcd x y) z = 1 ↔ Ideal.span ({x, y, z} : Set ℤ) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  constructor
  · intro h
    have hbez1 := Int.gcd_eq_gcd_ab (Int.gcd x y : ℤ) z
    have hbez2 := Int.gcd_eq_gcd_ab x y
    rw [h, Nat.cast_one, hbez2] at hbez1
    rw [hbez1]
    have hx : x ∈ Ideal.span ({x, y, z} : Set ℤ) := Ideal.subset_span (by simp)
    have hy : y ∈ Ideal.span ({x, y, z} : Set ℤ) := Ideal.subset_span (by simp)
    have hz : z ∈ Ideal.span ({x, y, z} : Set ℤ) := Ideal.subset_span (by simp)
    have hxy : x * Int.gcdA x y + y * Int.gcdB x y ∈ Ideal.span ({x, y, z} : Set ℤ) :=
      Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hy)
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hxy) (Ideal.mul_mem_right _ _ hz)
  · intro h1
    let d : ℤ := (Int.gcd (Int.gcd x y) z : ℤ)
    have hd_x : d ∣ x := dvd_trans (Int.gcd_dvd_left (Int.gcd x y : ℤ) z) (Int.gcd_dvd_left x y)
    have hd_y : d ∣ y := dvd_trans (Int.gcd_dvd_left (Int.gcd x y : ℤ) z) (Int.gcd_dvd_right x y)
    have hd_z : d ∣ z := Int.gcd_dvd_right (Int.gcd x y : ℤ) z
    have hle : Ideal.span ({x, y, z} : Set ℤ) ≤ Ideal.span {d} := by
      rw [Ideal.span_le]
      rintro w (rfl | rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr hd_x
      · exact Ideal.mem_span_singleton.mpr hd_y
      · exact Ideal.mem_span_singleton.mpr hd_z
    have hd1 : d ∣ 1 := Ideal.mem_span_singleton.mp (hle h1)
    have hunit : d.natAbs = 1 := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hd1)
    simpa [d] using hunit

private theorem dvd_third_of_mul_eq {x₁ y₁ z₁ x₂ y₂ z₂ : ℤ}
    (hg₁ : Int.gcd (Int.gcd x₁ y₁) z₁ = 1)
    (hx : x₁ * z₂ = x₂ * z₁) (hy : y₁ * z₂ = y₂ * z₁) : z₁ ∣ z₂ := by
  have htop : Ideal.span ({x₁, y₁, z₁} : Set ℤ) = ⊤ :=
    (gcd_triple_eq_one_iff_ideal_span_eq_top x₁ y₁ z₁).mp hg₁
  let S : Submodule ℤ ℤ := Submodule.comap (LinearMap.mulRight ℤ z₂) (Ideal.span {z₁})
  have hle : Ideal.span ({x₁, y₁, z₁} : Set ℤ) ≤ S := by
    rw [Ideal.span_le]
    rintro w (rfl | rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨x₂, hx.trans (mul_comm x₂ z₁)⟩
    · exact Ideal.mem_span_singleton.mpr ⟨y₂, hy.trans (mul_comm y₂ z₁)⟩
    · exact Ideal.mem_span_singleton.mpr ⟨z₂, rfl⟩
  have h1 : (1 : ℤ) ∈ S := hle (htop.symm ▸ Submodule.mem_top)
  simpa [S, Ideal.mem_span_singleton] using h1

private theorem finite_projPrimitive_chart_two (hFM : HasFaltingsMordell ℚ)
    {a b c : ℤ} {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 4 ≤ n) :
    {p : ℤ × ℤ × ℤ | p ∈ projPrimitiveDiagonalFermatSolutions a b c n ∧ p.2.2 ≠ 0}.Finite := by
  have hQfin : {q : ℚ × ℚ | (a : ℚ) * q.1 ^ n + (b : ℚ) * q.2 ^ n + (c : ℚ) = 0}.Finite :=
    finite_diagonalFermat_affine_solutions (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb)
      (Int.cast_ne_zero.mpr hc) (by exact_mod_cast (by omega : n ≠ 0)) hn
  have : Finite {q : ℚ × ℚ | (a : ℚ) * q.1 ^ n + (b : ℚ) * q.2 ^ n + (c : ℚ) = 0} :=
    hQfin.to_subtype
  let mapToChart :
      {p : ℤ × ℤ × ℤ | p ∈ projPrimitiveDiagonalFermatSolutions a b c n ∧ p.2.2 ≠ 0} →
        {q : ℚ × ℚ | (a : ℚ) * q.1 ^ n + (b : ℚ) * q.2 ^ n + (c : ℚ) = 0} × Bool :=
    fun ⟨⟨x, y, z⟩, ⟨_, heq, _⟩, hz⟩ ↦
      (⟨((x : ℚ) / (z : ℚ), (y : ℚ) / (z : ℚ)), by
        have hzn : (z : ℚ) ^ n ≠ 0 := pow_ne_zero n (Int.cast_ne_zero.mpr hz)
        have heqQ : (a : ℚ) * (x : ℚ) ^ n + (b : ℚ) * (y : ℚ) ^ n + (c : ℚ) * (z : ℚ) ^ n = 0 := by
          exact_mod_cast heq
        change (a : ℚ) * ((x : ℚ) / (z : ℚ)) ^ n + (b : ℚ) * ((y : ℚ) / (z : ℚ)) ^ n + (c : ℚ) = 0
        refine mul_right_cancel₀ hzn ?_
        rw [zero_mul, add_mul, add_mul, mul_assoc, div_pow, div_mul_cancel₀ _ hzn,
          mul_assoc, div_pow, div_mul_cancel₀ _ hzn]
        exact heqQ⟩, decide (0 < z))
  have hinj : Function.Injective mapToChart := by
    rintro ⟨⟨x₁, y₁, z₁⟩, ⟨_, _, hg₁⟩, hz₁⟩ ⟨⟨x₂, y₂, z₂⟩, ⟨_, _, hg₂⟩, hz₂⟩ hmap
    have hq : ((x₁ : ℚ) / (z₁ : ℚ), (y₁ : ℚ) / (z₁ : ℚ)) =
        ((x₂ : ℚ) / (z₂ : ℚ), (y₂ : ℚ) / (z₂ : ℚ)) := congrArg (Subtype.val ∘ Prod.fst) hmap
    have hsgn : decide (0 < z₁) = decide (0 < z₂) := congrArg Prod.snd hmap
    have hx_mul : x₁ * z₂ = x₂ * z₁ := Int.cast_injective (α := ℚ) <| by
      simpa using (div_eq_div_iff (Int.cast_ne_zero.mpr hz₁) (Int.cast_ne_zero.mpr hz₂)).mp
        (congrArg Prod.fst hq)
    have hy_mul : y₁ * z₂ = y₂ * z₁ := Int.cast_injective (α := ℚ) <| by
      simpa using (div_eq_div_iff (Int.cast_ne_zero.mpr hz₁) (Int.cast_ne_zero.mpr hz₂)).mp
        (congrArg Prod.snd hq)
    have hdvd₁ : z₁ ∣ z₂ := dvd_third_of_mul_eq hg₁ hx_mul hy_mul
    have hdvd₂ : z₂ ∣ z₁ := dvd_third_of_mul_eq hg₂ hx_mul.symm hy_mul.symm
    have habs : z₁.natAbs = z₂.natAbs :=
      Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd₁) (Int.natAbs_dvd_natAbs.mpr hdvd₂)
    have hpos : 0 < z₁ ↔ 0 < z₂ := by simpa [decide_eq_decide] using hsgn
    have hzeq : z₁ = z₂ := by
      rcases Int.natAbs_eq z₁ with h1 | h1 <;> rcases Int.natAbs_eq z₂ with h2 | h2 <;> omega
    subst hzeq
    cases mul_right_cancel₀ hz₁ hx_mul
    cases mul_right_cancel₀ hz₁ hy_mul
    rfl
  exact Set.finite_coe_iff.mp (Finite.of_injective mapToChart hinj)

/-- Under standard Lean axioms, finiteness transfer: under `HasFaltingsMordell ℚ`, for nonzero
integers `a, b, c`
and `n ≥ 4`, the set of projective primitive integer solutions to `a xⁿ + b yⁿ + c zⁿ = 0` is
finite. -/
theorem finite_projPrimitiveDiagonalFermatSolutions_of_hasFaltingsMordell
    (hFM : HasFaltingsMordell ℚ) {a b c : ℤ} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 4 ≤ n) :
    (projPrimitiveDiagonalFermatSolutions a b c n).Finite := by
  let S := projPrimitiveDiagonalFermatSolutions a b c n
  have h2 : {p : ℤ × ℤ × ℤ | p ∈ S ∧ p.2.2 ≠ 0}.Finite :=
    finite_projPrimitive_chart_two hFM ha hb hc hn
  have h1 : {p : ℤ × ℤ × ℤ | p ∈ S ∧ p.2.1 ≠ 0}.Finite := by
    let swap12 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun ⟨x, y, z⟩ ↦ (x, z, y)
    have hinj : Function.Injective swap12 := fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h ↦ by
      simp only [swap12, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    refine ((finite_projPrimitive_chart_two hFM ha hc hb hn).preimage hinj.injOn).subset ?_
    rintro ⟨x, y, z⟩ ⟨⟨hne, heq, hgcd⟩, hy⟩
    refine ⟨⟨fun h0 ↦ hne (by
      simp only [swap12, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl, rfl⟩; rfl),
      by linear_combination heq, ?_⟩, hy⟩
    rw [gcd_triple_eq_one_iff_ideal_span_eq_top] at hgcd ⊢
    have hset : ({x, z, y} : Set ℤ) = {x, y, z} := by ext w; simp [or_comm]
    rwa [hset]
  have h0 : {p : ℤ × ℤ × ℤ | p ∈ S ∧ p.1 ≠ 0}.Finite := by
    let rot : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun ⟨x, y, z⟩ ↦ (y, z, x)
    have hinj : Function.Injective rot := fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h ↦ by
      simp only [rot, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    refine ((finite_projPrimitive_chart_two hFM hb hc ha hn).preimage hinj.injOn).subset ?_
    rintro ⟨x, y, z⟩ ⟨⟨hne, heq, hgcd⟩, hx⟩
    refine ⟨⟨fun h0 ↦ hne (by
      simp only [rot, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl, rfl⟩; rfl),
      by linear_combination heq, ?_⟩, hx⟩
    rw [gcd_triple_eq_one_iff_ideal_span_eq_top] at hgcd ⊢
    have hset : ({y, z, x} : Set ℤ) = {x, y, z} := by ext w; simp [or_left_comm, or_comm]
    rwa [hset]
  refine ((h0.union h1).union h2).subset fun ⟨x, y, z⟩ hp ↦ ?_
  by_cases hx : x ≠ 0
  · exact Or.inl (Or.inl ⟨hp, hx⟩)
  · by_cases hy : y ≠ 0
    · exact Or.inl (Or.inr ⟨hp, hy⟩)
    · by_cases hz : z ≠ 0
      · exact Or.inr ⟨hp, hz⟩
      · push Not at hx hy hz
        exact absurd (by simp [hx, hy, hz]) hp.1

/-- Under standard Lean axioms, finiteness transfer: under `HasFaltingsMordell ℚ`, for nonzero
integers `a, b, c`
and `n ≥ 4`, the set of nonzero-coordinate primitive integer solutions to
`a xⁿ + b yⁿ + c zⁿ = 0` is finite. -/
theorem finite_primitiveDiagonalFermatSolutions_of_hasFaltingsMordell
    (hFM : HasFaltingsMordell ℚ) {a b c : ℤ} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 4 ≤ n) :
    (primitiveDiagonalFermatSolutions a b c n).Finite :=
  (finite_projPrimitiveDiagonalFermatSolutions_of_hasFaltingsMordell hFM ha hb hc hn).subset
    (primitiveDiagonalFermatSolutions_subset_proj a b c n)

/-- **Faltings finiteness for generalized diagonal Fermat curves over number fields**: for an
algebraic number field `K`, nonzero `a, b, c : K`, and `n ≥ 4`, both the projective curve
`diagonalFermatCurve K a b c n` has finitely many `K`-rational points and the affine equation
`a xⁿ + b yⁿ + c = 0` has only finitely many solutions `(x, y) ∈ K × K`. -/
@[megatheorem_corollary]
theorem finite_diagonalFermat_of_numberField {K : Type u} [Field K] [NumberField K]
    {a b c : K} {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 4 ≤ n) :
    Finite ((diagonalFermatCurve K a b c n ↘ Spec (.of K)).RationalPoint K) ∧
      {p : K × K | a * p.1 ^ n + b * p.2 ^ n + c = 0}.Finite :=
  let _ : HasFaltingsMordell K := hasFaltingsMordell_of_numberField K
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  ⟨finite_rationalPoint_diagonalFermatCurve ha hb hc hn0 hn,
    finite_diagonalFermat_affine_solutions ha hb hc hn0 hn⟩

/-- **Fermat--Faltings finiteness of primitive diagonal integer solutions**: for nonzero integers
`a, b, c` and `n ≥ 4`, both the set of projective primitive integer solutions
(`(x, y, z) ≠ (0, 0, 0)`, `a xⁿ + b yⁿ + c zⁿ = 0`, `gcd(gcd(x, y), z) = 1`) and the subset of
nonzero-coordinate primitive integer solutions (`x, y, z ≠ 0`) are finite. -/
@[megatheorem_corollary]
theorem finite_diagonalFermat_primitive_solutions {a b c : ℤ} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 4 ≤ n) :
    (projPrimitiveDiagonalFermatSolutions a b c n).Finite ∧
      (primitiveDiagonalFermatSolutions a b c n).Finite :=
  ⟨finite_projPrimitiveDiagonalFermatSolutions_of_hasFaltingsMordell hasFaltingsMordell_rat
      ha hb hc hn,
    finite_primitiveDiagonalFermatSolutions_of_hasFaltingsMordell hasFaltingsMordell_rat
      ha hb hc hn⟩

/-! ### 4. Sharpness witnesses (under standard Lean axioms) -/

/-- Sharpness witness at degree `n = 1` (under standard Lean axioms): `x + y - z = 0` has
infinitely many projective
primitive integer solutions `(1, k, k + 1)`. -/
theorem infinite_projPrimitiveDiagonalFermatSolutions_one :
    (projPrimitiveDiagonalFermatSolutions 1 1 (-1) 1).Infinite := by
  let f : ℕ → ℤ × ℤ × ℤ := fun k ↦ (1, (k : ℤ), (k : ℤ) + 1)
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ h ↦ ?_) fun k ↦ ?_
  · have h2 : (k₁ : ℤ) = (k₂ : ℤ) := congrArg (fun p ↦ p.2.1) h
    omega
  · refine ⟨fun h0 ↦ one_ne_zero (congrArg Prod.fst h0), by ring, ?_⟩
    simp [f]

/-- Sharpness witness at degree `n = 2` (under standard Lean axioms): `x² + y² - z² = 0` has
infinitely many
nonzero-coordinate primitive integer solutions (Pythagorean triples). -/
theorem infinite_primitiveDiagonalFermatSolutions_two :
    (primitiveDiagonalFermatSolutions 1 1 (-1) 2).Infinite := by
  let f : ℕ → ℤ × ℤ × ℤ := fun k ↦
    let m : ℤ := (k : ℤ) + 1
    (2 * m + 1, 2 * m ^ 2 + 2 * m, 2 * m ^ 2 + 2 * m + 1)
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ h ↦ ?_) fun k ↦ ?_
  · have h1 : 2 * ((k₁ : ℤ) + 1) + 1 = 2 * ((k₂ : ℤ) + 1) + 1 := congrArg Prod.fst h
    omega
  · let m : ℤ := (k : ℤ) + 1
    have hm : 1 ≤ m := by omega
    have hcop : Int.gcd (2 * m + 1) (2 * m ^ 2 + 2 * m) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp ⟨2 * m + 1, -2, by ring⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by ring, ?_⟩
    simp [f, m, hcop]

/-- Sharpness witness for nonzero coefficients at `n = 4` (under standard Lean axioms): when `c =
0`, the equation
`x⁴ - y⁴ + 0 * z⁴ = 0` has infinitely many projective primitive integer solutions `(1, 1, k)`. -/
theorem infinite_projPrimitiveDiagonalFermatSolutions_zero_coeff :
    (projPrimitiveDiagonalFermatSolutions 1 (-1) 0 4).Infinite := by
  let f : ℕ → ℤ × ℤ × ℤ := fun k ↦ (1, 1, (k : ℤ))
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ h ↦ ?_) fun k ↦ ?_
  · have h3 : (k₁ : ℤ) = (k₂ : ℤ) := congrArg (fun p ↦ p.2.2) h
    omega
  · refine ⟨fun h0 ↦ one_ne_zero (congrArg Prod.fst h0), by ring, ?_⟩
    simp [f]

end TauCeti.AlgebraicGeometry
