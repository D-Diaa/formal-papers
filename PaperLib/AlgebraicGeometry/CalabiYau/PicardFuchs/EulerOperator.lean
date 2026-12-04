module

public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Operator

/-!
# General Euler Differential Operators, Principal Symbols, and Palindrome Duality

General Euler-logarithmic differential operators `L = ∑_{k} z^k · P_k(θ)` on formal power
series `R⟦X⟧` over a commutative ring `R`, represented canonically as `L : Polynomial (R[X])`
whose `k`-th coefficient `L.coeff k : R[X]` acts via `Polynomial.aeval (PowerSeries.eulerTheta R)`.

## Main declarations

- `PowerSeries.coeff_aeval_eulerTheta_ring`, `PowerSeries.map_aeval_eulerTheta`,
  `PowerSeries.eulerTheta_X_pow_mul`, `PowerSeries.aeval_eulerTheta_X_pow_mul`.
- `PowerSeries.eulerDiffOp`, `PowerSeries.eulerDiffOp_def`, `PowerSeries.eulerDiffOp_C`,
  `PowerSeries.eulerDiffOp_monomial`, `PowerSeries.eulerDiffOp_X_pow_mul`,
  `PowerSeries.eulerDiffOp_apply_X_pow_mul`, `PowerSeries.coeff_eulerDiffOp`,
  `PowerSeries.map_eulerDiffOp`.
- `PowerSeries.indicialPolyAtZero`, `PowerSeries.principalSymbol`,
  `PowerSeries.coeff_principalSymbol`, `PowerSeries.eval_principalSymbol`,
  `PowerSeries.quinticEulerPolyOp`, `PowerSeries.eulerDiffOp_quinticEulerPolyOp`,
  `PowerSeries.indicialPolyAtZero_quinticEulerPolyOp`,
  `PowerSeries.principalSymbol_quinticEulerPolyOp`,
  `PowerSeries.principalSymbol_quinticEulerPolyOp_eq_conifold`.
- `PowerSeries.eulerDualOp`, `PowerSeries.coeff_eulerDualOp_of_le`,
  `PowerSeries.coeff_eulerDualOp_of_lt`, `PowerSeries.natDegree_eulerDualOp_le`,
  `PowerSeries.eulerDualOp_eulerDualOp`, `PowerSeries.coeff_principalSymbol_eulerDualOp`,
  `PowerSeries.IsSelfDualEulerOp`, `PowerSeries.isSelfDualEulerOp_iff`,
  `PowerSeries.coeff_principalSymbol_eq_of_eulerDualOp_eq`.
-/

public section

open scoped Polynomial PowerSeries

namespace PowerSeries

/-! ### 1. Arbitrary-ring polynomial action and `X^k`-shift commutator -/

/-- Compatibility of `Polynomial.aeval (eulerTheta R)` with mapping an integer polynomial
`P ∈ ℤ[X]` into `R[X]` along `Int.castRingHom R`. -/
theorem aeval_eulerTheta_map_intCast (R : Type*) [CommRing R] (P : ℤ[X]) :
    Polynomial.aeval (eulerTheta R) (P.map (Int.castRingHom R)) =
      Polynomial.aeval (eulerTheta R) P := by
  ext f n
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp [zsmul_eq_mul]

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluating an `R`-coefficient polynomial `P ∈ R[X]` at `eulerTheta R` scales the `n`-th
coefficient of every formal power series `f ∈ R⟦X⟧` by `P.eval (n : R)`. -/
@[simp, grind =]
theorem coeff_aeval_eulerTheta_ring (P : R[X]) (n : ℕ) (f : R⟦X⟧) :
    coeff n ((Polynomial.aeval (eulerTheta R) P) f) = P.eval (n : R) * coeff n f := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, Polynomial.eval_add, add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      map_smul, smul_eq_mul, coeff_pow_eulerTheta, nsmul_eq_mul, Nat.cast_pow]
    ring

/-- Naturality of `Polynomial.aeval (eulerTheta R)` under coefficient ring homomorphisms. -/
@[simp, grind =]
theorem map_aeval_eulerTheta {S : Type*} [CommRing S] (φ : R →+* S) (P : R[X]) (f : R⟦X⟧) :
    map φ ((Polynomial.aeval (eulerTheta R) P) f) =
      (Polynomial.aeval (eulerTheta S) (P.map φ)) (map φ f) := by
  ext n; simp [Polynomial.eval_map]

/-- Shift commutator of `eulerTheta R` with multiplication by `X ^ k`:
`θ(X^k f) = X^k (θ(f) + k · f)`. -/
theorem eulerTheta_X_pow_mul (k : ℕ) (f : R⟦X⟧) :
    eulerTheta R (X ^ k * f) = X ^ k * (eulerTheta R f + (k : R) • f) := by
  ext n
  rw [coeff_eulerTheta, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with hkn
  · rw [map_add, coeff_eulerTheta, coeff_smul, smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hkn]
  · simp

/-- Polynomial shift commutator for `eulerTheta R`:
`P(θ)(X^k f) = X^k · P(θ + k)(f)` for every `P ∈ R[X]`, `k : ℕ`, and `f ∈ R⟦X⟧`. -/
theorem aeval_eulerTheta_X_pow_mul (P : R[X]) (k : ℕ) (f : R⟦X⟧) :
    (Polynomial.aeval (eulerTheta R) P) (X ^ k * f) =
      X ^ k *
        (Polynomial.aeval (eulerTheta R) (P.comp (Polynomial.X + Polynomial.C (k : R)))) f := by
  ext n
  rw [coeff_aeval_eulerTheta_ring, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with hkn
  · rw [coeff_aeval_eulerTheta_ring, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, ← Nat.cast_add, Nat.sub_add_cancel hkn]
  · simp

end CommRing

/-! ### 2. Bivariate Euler differential operators -/

/-- The `R`-linear realization of a bivariate Euler differential polynomial `L ∈ (R[X])[X]`
as an `R`-linear endomorphism `∑_{k} X^k · (L.coeff k)(θ)` on `R⟦X⟧`. -/
@[expose]
noncomputable def eulerDiffOp (R : Type*) [CommRing R] :
    Polynomial (R[X]) →ₗ[R] (R⟦X⟧ →ₗ[R] R⟦X⟧) where
  toFun L :=
    ∑ k ∈ L.support,
      LinearMap.mulLeft R (X ^ k : R⟦X⟧) ∘ₗ Polynomial.aeval (eulerTheta R) (L.coeff k)
  map_add' L₁ L₂ := by
    have h₁ : L₁.support ⊆ L₁.support ∪ L₂.support := Finset.subset_union_left
    have h₂ : L₂.support ⊆ L₁.support ∪ L₂.support := Finset.subset_union_right
    rw [Finset.sum_subset Polynomial.support_add, Finset.sum_subset h₁, Finset.sum_subset h₂,
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_add, map_add, LinearMap.comp_add]
    all_goals intro k _ hk; rw [Polynomial.notMem_support_iff.mp hk]; simp
  map_smul' r L := by
    rw [RingHom.id_apply, Finset.smul_sum, Finset.sum_subset (Polynomial.support_smul r L)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul_apply, map_smul, LinearMap.comp_smul]
    · intro k _ hk; rw [Polynomial.notMem_support_iff.mp hk]; simp

/-- Definitional finite-sum expansion of `eulerDiffOp R L`. -/
theorem eulerDiffOp_def (R : Type*) [CommRing R] (L : Polynomial (R[X])) :
    eulerDiffOp R L =
      ∑ k ∈ L.support,
        LinearMap.mulLeft R (X ^ k : R⟦X⟧) ∘ₗ Polynomial.aeval (eulerTheta R) (L.coeff k) :=
  rfl

/-- Pointwise evaluation of `eulerDiffOp R L` on a formal power series `f ∈ R⟦X⟧`. -/
theorem eulerDiffOp_apply {R : Type*} [CommRing R] (L : Polynomial (R[X])) (f : R⟦X⟧) :
    eulerDiffOp R L f =
      ∑ k ∈ L.support, X ^ k * (Polynomial.aeval (eulerTheta R) (L.coeff k)) f := by
  simp [eulerDiffOp_def]

section CommRing

variable {R : Type*} [CommRing R]

/-- Constant-in-`z` Euler polynomials `C P` act as `P(θ)`. -/
@[simp, grind =] theorem eulerDiffOp_C (P : R[X]) :
    eulerDiffOp R (Polynomial.C P) = Polynomial.aeval (eulerTheta R) P := by
  by_cases hP : P = 0
  · subst hP; simp
  · rw [eulerDiffOp_def, Polynomial.support_C hP, Finset.sum_singleton, Polynomial.coeff_C_zero,
      pow_zero]; ext f; simp

/-- Monomial Euler polynomials `z^k · P(θ)` act by `P(θ)` followed by multiplication by `X^k`. -/
@[simp, grind =] theorem eulerDiffOp_monomial (k : ℕ) (P : R[X]) :
    eulerDiffOp R (Polynomial.monomial k P) =
      LinearMap.mulLeft R (X ^ k : R⟦X⟧) ∘ₗ Polynomial.aeval (eulerTheta R) P := by
  by_cases hP : P = 0
  · subst hP; simp
  · rw [eulerDiffOp_def, Polynomial.support_monomial k hP, Finset.sum_singleton,
      Polynomial.coeff_monomial_same]

/-- Left-multiplication of an Euler polynomial by `X^k` composes `eulerDiffOp` with `X^k · -`. -/
@[simp, grind =] theorem eulerDiffOp_X_pow_mul (k : ℕ) (L : Polynomial (R[X])) :
    eulerDiffOp R (Polynomial.X ^ k * L) =
      LinearMap.mulLeft R (X ^ k : R⟦X⟧) ∘ₗ eulerDiffOp R L := by
  induction L using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, LinearMap.comp_add]
  | monomial m P =>
    have hmul : Polynomial.X ^ k * Polynomial.monomial m P = Polynomial.monomial (k + m) P := by
      ext j; simp only [Polynomial.coeff_X_pow_mul', Polynomial.coeff_monomial]; split_ifs <;> grind
    rw [hmul, eulerDiffOp_monomial, eulerDiffOp_monomial, pow_add, LinearMap.mulLeft_mul,
      LinearMap.comp_assoc]

/-- Left-multiplication of an Euler polynomial by `X` composes `eulerDiffOp` with `X · -`. -/
@[simp, grind =] theorem eulerDiffOp_X_mul (L : Polynomial (R[X])) :
    eulerDiffOp R (Polynomial.X * L) =
      LinearMap.mulLeft R (X : R⟦X⟧) ∘ₗ eulerDiffOp R L := by
  simpa using eulerDiffOp_X_pow_mul 1 L

/-- Right-multiplication by `Polynomial.C P` corresponds to precomposition by `P(θ)`. -/
theorem eulerDiffOp_mul_C (L : Polynomial (R[X])) (P : R[X]) :
    eulerDiffOp R (L * Polynomial.C P) =
      eulerDiffOp R L ∘ₗ Polynomial.aeval (eulerTheta R) P := by
  induction L using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, LinearMap.add_comp]
  | monomial k Q =>
    rw [Polynomial.monomial_mul_C, eulerDiffOp_monomial, eulerDiffOp_monomial, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Shift commutator for `eulerDiffOp`: applying `L` to `X^m f` shifts `θ ↦ θ + m`
coefficientwise and factors `X^m` to the left. -/
theorem eulerDiffOp_apply_X_pow_mul (L : Polynomial (R[X])) (m : ℕ) (f : R⟦X⟧) :
    eulerDiffOp R L (X ^ m * f) =
      X ^ m *
        eulerDiffOp R (L.map (Polynomial.compRingHom (Polynomial.X + Polynomial.C (m : R)))) f := by
  induction L using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | monomial k P =>
    simp only [Polynomial.map_monomial, Polynomial.coe_compRingHom_apply, eulerDiffOp_monomial,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, aeval_eulerTheta_X_pow_mul]; ring

/-- Coefficient formula for `eulerDiffOp R L f`:
`[Xⁿ](L(f)) = ∑_{k=0}^n P_k(n - k) · [X^{n - k}](f)`. -/
@[simp, grind =] theorem coeff_eulerDiffOp (L : Polynomial (R[X])) (n : ℕ) (f : R⟦X⟧) :
    coeff n (eulerDiffOp R L f) =
      ∑ k ∈ Finset.range (n + 1), (L.coeff k).eval ((n - k : ℕ) : R) * coeff (n - k) f := by
  rw [eulerDiffOp_apply, map_sum]
  have hconc :
      ∑ k ∈ L.support, coeff n (X ^ k * (Polynomial.aeval (eulerTheta R) (L.coeff k)) f) =
        ∑ k ∈ L.support,
          if k ≤ n then (L.coeff k).eval ((n - k : ℕ) : R) * coeff (n - k) f else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_X_pow_mul']; split_ifs <;> simp
  have hfilt : L.support.filter (· ≤ n) = L.support ∩ Finset.range (n + 1) := by
    ext k; simp [Finset.mem_range]
  rw [hconc, ← Finset.sum_filter, hfilt]
  refine Finset.sum_subset Finset.inter_subset_right fun k hk hkn ↦ ?_
  have hk_supp : k ∉ L.support := fun hmem ↦ hkn (Finset.mem_inter.mpr ⟨hmem, hk⟩)
  simp [Polynomial.notMem_support_iff.mp hk_supp]

/-- Naturality of `eulerDiffOp` under coefficient ring homomorphisms. -/
@[simp, grind =] theorem map_eulerDiffOp {S : Type*} [CommRing S] (φ : R →+* S)
    (L : Polynomial (R[X])) (f : R⟦X⟧) :
    map φ (eulerDiffOp R L f) =
      eulerDiffOp S (L.map (Polynomial.mapRingHom φ)) (map φ f) := by
  ext n; simp [Polynomial.eval_map]

end CommRing

/-- The outer indeterminate `Polynomial.X` acts via `eulerDiffOp` as multiplication by `X`. -/
@[simp, grind =] theorem eulerDiffOp_X (R : Type*) [CommRing R] :
    eulerDiffOp R Polynomial.X = LinearMap.mulLeft R (X : R⟦X⟧) := by
  rw [← mul_one (Polynomial.X : Polynomial (R[X])), eulerDiffOp_X_mul, ← Polynomial.C_1,
    eulerDiffOp_C, map_one]
  rfl

/-! ### 3. Indicial polynomial at zero, principal symbol, and Dwork quintic bridge -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The indicial polynomial `I_L(T) = P_0(T) ∈ R[X]` at `z = 0` of an Euler differential
operator `L = ∑_k z^k P_k(θ)`. -/
@[expose]
noncomputable def indicialPolyAtZero (L : Polynomial (R[X])) : R[X] := L.coeff 0

/-- Definitional formula `indicialPolyAtZero L = L.coeff 0`. -/
theorem indicialPolyAtZero_def (L : Polynomial (R[X])) : indicialPolyAtZero L = L.coeff 0 := rfl

/-- The indicial polynomial at zero of the zero operator is `0`. -/
@[simp, grind =] theorem indicialPolyAtZero_zero :
    indicialPolyAtZero (0 : Polynomial (R[X])) = 0 := rfl

/-- Additivity of `indicialPolyAtZero`. -/
@[simp, grind =] theorem indicialPolyAtZero_add (L₁ L₂ : Polynomial (R[X])) :
    indicialPolyAtZero (L₁ + L₂) = indicialPolyAtZero L₁ + indicialPolyAtZero L₂ :=
  Polynomial.coeff_add L₁ L₂ 0

/-- Negation compatibility of `indicialPolyAtZero`. -/
@[simp, grind =] theorem indicialPolyAtZero_neg (L : Polynomial (R[X])) :
    indicialPolyAtZero (-L) = -indicialPolyAtZero L := Polynomial.coeff_neg L 0

/-- Subtraction compatibility of `indicialPolyAtZero`. -/
@[simp, grind =] theorem indicialPolyAtZero_sub (L₁ L₂ : Polynomial (R[X])) :
    indicialPolyAtZero (L₁ - L₂) = indicialPolyAtZero L₁ - indicialPolyAtZero L₂ :=
  Polynomial.coeff_sub L₁ L₂ 0

/-- Scalar-multiplication compatibility of `indicialPolyAtZero`. -/
@[simp, grind =] theorem indicialPolyAtZero_smul (r : R) (L : Polynomial (R[X])) :
    indicialPolyAtZero (r • L) = r • indicialPolyAtZero L := AddMonoidAlgebra.coeff_smul_apply r L 0

/-- The indicial polynomial at zero of a constant-in-`z` operator `C P` is `P`. -/
@[simp, grind =] theorem indicialPolyAtZero_C (P : R[X]) :
    indicialPolyAtZero (Polynomial.C P) = P := Polynomial.coeff_C_zero

/-- Multiplying an Euler operator on the left by `X` annihilates its indicial polynomial at `0`. -/
@[simp, grind =] theorem indicialPolyAtZero_X_mul (L : Polynomial (R[X])) :
    indicialPolyAtZero (Polynomial.X * L) = 0 := Polynomial.coeff_X_mul_zero L

/-- The indicial polynomial at zero of `monomial k P` is `P` if `k = 0` and `0` otherwise. -/
@[simp, grind =] theorem indicialPolyAtZero_monomial (k : ℕ) (P : R[X]) :
    indicialPolyAtZero (Polynomial.monomial k P) = if k = 0 then P else 0 := by
  simp [indicialPolyAtZero_def, Polynomial.coeff_monomial, Finsupp.single_apply]

/-- Base-change naturality of `indicialPolyAtZero` under ring homomorphisms. -/
@[simp, grind =] theorem indicialPolyAtZero_map {S : Type*} [CommRing S] (φ : R →+* S)
    (L : Polynomial (R[X])) :
    indicialPolyAtZero (L.map (Polynomial.mapRingHom φ)) = (indicialPolyAtZero L).map φ :=
  Polynomial.coeff_map _ 0

/-- Evaluating `eulerDiffOp R L f` at constant term `0` scales `coeff 0 f` by `I_L(0)`. -/
theorem coeff_zero_eulerDiffOp (L : Polynomial (R[X])) (f : R⟦X⟧) :
    coeff 0 (eulerDiffOp R L f) = (indicialPolyAtZero L).eval 0 * coeff 0 f := by
  simp [indicialPolyAtZero_def]

/-- The constant term of `eulerDiffOp R L f` equals `(indicialPolyAtZero L).eval 0 * f(0)`. -/
@[simp, grind =] theorem constantCoeff_eulerDiffOp (L : Polynomial (R[X])) (f : R⟦X⟧) :
    constantCoeff (eulerDiffOp R L f) = (indicialPolyAtZero L).eval 0 * constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eulerDiffOp]

/-- Frobenius indicial equation at leading vanishing order: if `f` vanishes below degree `n`, then
`[z^n](L(f)) = I_L(n) · [z^n](f)`. -/
theorem coeff_eulerDiffOp_of_forall_lt_eq_zero (L : Polynomial (R[X])) {n : ℕ} {f : R⟦X⟧}
    (hf : ∀ j < n, coeff j f = 0) :
    coeff n (eulerDiffOp R L f) = (indicialPolyAtZero L).eval (n : R) * coeff n f := by
  rw [coeff_eulerDiffOp, indicialPolyAtZero_def, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    have hlt : n - k < n := by rw [Finset.mem_range, Nat.lt_succ_iff] at hk; omega
    rw [hf (n - k) hlt, mul_zero]
  · intro h0; simp at h0

/-- The order-`ord` principal symbol `σ_{L, ord}(z) = ∑_k ([θ^{ord}] P_k) z^k ∈ R[X]`
extracting the coefficient of `θ^{ord}` across all powers of `z`. -/
@[expose]
noncomputable def principalSymbol (L : Polynomial (R[X])) (ord : ℕ) : R[X] :=
  ∑ k ∈ L.support, Polynomial.monomial k ((L.coeff k).coeff ord)

/-- Definitional finite-sum expansion of `principalSymbol L ord`. -/
theorem principalSymbol_def (L : Polynomial (R[X])) (ord : ℕ) :
    principalSymbol L ord =
      ∑ k ∈ L.support, Polynomial.monomial k ((L.coeff k).coeff ord) :=
  rfl

/-- The `k`-th `z`-coefficient of `principalSymbol L ord` is `[θ^{ord}](L.coeff k)`. -/
@[simp, grind =] theorem coeff_principalSymbol (L : Polynomial (R[X])) (ord k : ℕ) :
    (principalSymbol L ord).coeff k = (L.coeff k).coeff ord := by
  rw [principalSymbol_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, Polynomial.coeff_zero]

/-- Pointwise evaluation of `principalSymbol L ord` at `z : R`. -/
@[simp, grind =] theorem eval_principalSymbol (L : Polynomial (R[X])) (ord : ℕ) (z : R) :
    (principalSymbol L ord).eval z = ∑ k ∈ L.support, (L.coeff k).coeff ord * z ^ k := by
  rw [principalSymbol_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ Polynomial.eval_monomial ..

/-- The principal symbol of the zero operator is `0`. -/
@[simp, grind =] theorem principalSymbol_zero (ord : ℕ) :
    principalSymbol (0 : Polynomial (R[X])) ord = 0 := by ext k; simp

/-- Additivity of `principalSymbol`. -/
@[simp, grind =] theorem principalSymbol_add (L₁ L₂ : Polynomial (R[X])) (ord : ℕ) :
    principalSymbol (L₁ + L₂) ord = principalSymbol L₁ ord + principalSymbol L₂ ord := by
  ext k; simp

/-- Negation compatibility of `principalSymbol`. -/
@[simp, grind =] theorem principalSymbol_neg (L : Polynomial (R[X])) (ord : ℕ) :
    principalSymbol (-L) ord = -principalSymbol L ord := by ext k; simp

/-- Subtraction compatibility of `principalSymbol`. -/
@[simp, grind =] theorem principalSymbol_sub (L₁ L₂ : Polynomial (R[X])) (ord : ℕ) :
    principalSymbol (L₁ - L₂) ord = principalSymbol L₁ ord - principalSymbol L₂ ord := by
  ext k; simp

/-- Scalar-multiplication compatibility of `principalSymbol`. -/
@[simp, grind =] theorem principalSymbol_smul (r : R) (L : Polynomial (R[X])) (ord : ℕ) :
    principalSymbol (r • L) ord = r • principalSymbol L ord := by ext k; simp

/-- The order-`ord` principal symbol of a constant-in-`z` operator `C P` is `C (P.coeff ord)`. -/
@[simp, grind =] theorem principalSymbol_C (P : R[X]) (ord : ℕ) :
    principalSymbol (Polynomial.C P) ord = Polynomial.C (P.coeff ord) := by
  ext k; simp only [coeff_principalSymbol, Polynomial.coeff_C]; split_ifs <;> simp

/-- The order-`ord` principal symbol of `monomial k P` is `monomial k (P.coeff ord)`. -/
@[simp, grind =] theorem principalSymbol_monomial (k : ℕ) (P : R[X]) (ord : ℕ) :
    principalSymbol (Polynomial.monomial k P) ord = Polynomial.monomial k (P.coeff ord) := by
  ext j; simp only [coeff_principalSymbol, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs <;> simp

/-- Multiplying an Euler operator by `X` multiplies its principal symbol by `X`. -/
@[simp, grind =] theorem principalSymbol_X_mul (L : Polynomial (R[X])) (ord : ℕ) :
    principalSymbol (Polynomial.X * L) ord = Polynomial.X * principalSymbol L ord := by
  ext (_ | k) <;> simp

/-- Base-change naturality of `principalSymbol` under ring homomorphisms. -/
@[simp, grind =] theorem principalSymbol_map {S : Type*} [CommRing S] (φ : R →+* S)
    (L : Polynomial (R[X])) (ord : ℕ) :
    principalSymbol (L.map (Polynomial.mapRingHom φ)) ord = (principalSymbol L ord).map φ := by
  ext k; simp

/-- The `z`-degree of `principalSymbol L ord` never exceeds the `z`-degree of `L`. -/
theorem natDegree_principalSymbol_le (L : Polynomial (R[X])) (ord : ℕ) :
    (principalSymbol L ord).natDegree ≤ L.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_principalSymbol, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Polynomial.coeff_zero]

end CommRing

/-- Canonical bivariate Euler polynomial `θ⁴ - z · Q_PF(θ) ∈ (R[X])[X]` representing the
Dwork quintic Picard–Fuchs operator over a commutative ring `R`. -/
@[expose]
noncomputable def quinticEulerPolyOp (R : Type*) [CommRing R] : Polynomial (R[X]) :=
  Polynomial.C (Polynomial.X ^ 4) -
    Polynomial.X * Polynomial.C (AlgebraicGeometry.quinticPicardFuchsPoly.map (Int.castRingHom R))

/-- Definitional formula for `quinticEulerPolyOp R`. -/
theorem quinticEulerPolyOp_def (R : Type*) [CommRing R] :
    quinticEulerPolyOp R =
      Polynomial.C (Polynomial.X ^ 4) -
        Polynomial.X *
          Polynomial.C (AlgebraicGeometry.quinticPicardFuchsPoly.map (Int.castRingHom R)) := rfl

/-- The `z⁰`-coefficient of `quinticEulerPolyOp R` is `θ⁴`. -/
@[simp, grind =] theorem coeff_zero_quinticEulerPolyOp (R : Type*) [CommRing R] :
    (quinticEulerPolyOp R).coeff 0 = Polynomial.X ^ 4 := by
  rw [quinticEulerPolyOp_def, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_mul_zero, sub_zero]

/-- The `z¹`-coefficient of `quinticEulerPolyOp R` is `-Q_PF(θ)` cast to `R[X]`. -/
@[simp, grind =] theorem coeff_one_quinticEulerPolyOp (R : Type*) [CommRing R] :
    (quinticEulerPolyOp R).coeff 1 =
      -(AlgebraicGeometry.quinticPicardFuchsPoly.map (Int.castRingHom R)) := by
  rw [quinticEulerPolyOp_def, Polynomial.coeff_sub, Polynomial.coeff_C_succ,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, zero_sub]

/-- All `z^k`-coefficients of `quinticEulerPolyOp R` with `k ≥ 2` vanish. -/
@[simp, grind =] theorem coeff_quinticEulerPolyOp_of_two_le (R : Type*) [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) : (quinticEulerPolyOp R).coeff k = 0 := by
  rcases k with _ | _ | k
  · omega
  · omega
  · rw [quinticEulerPolyOp_def, Polynomial.coeff_sub, Polynomial.coeff_C_succ,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_succ, sub_self]

/-- The bivariate quintic Picard–Fuchs polynomial has `z`-degree at most `1`. -/
theorem natDegree_quinticEulerPolyOp_le (R : Type*) [CommRing R] :
    (quinticEulerPolyOp R).natDegree ≤ 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
    coeff_quinticEulerPolyOp_of_two_le R (Nat.succ_le_of_lt hk)

/-- `eulerDiffOp` sends `quinticEulerPolyOp R` to `AlgebraicGeometry.quinticPicardFuchsOp R`. -/
theorem eulerDiffOp_quinticEulerPolyOp (R : Type*) [CommRing R] :
    eulerDiffOp R (quinticEulerPolyOp R) = AlgebraicGeometry.quinticPicardFuchsOp R := by
  rw [quinticEulerPolyOp_def, map_sub, eulerDiffOp_C, eulerDiffOp_X_mul, eulerDiffOp_C, map_pow,
    Polynomial.aeval_X, aeval_eulerTheta_map_intCast]
  ext f; simp [AlgebraicGeometry.quinticPicardFuchsOp_def]

/-- Indicial polynomial at `z = 0` of `quinticEulerPolyOp R` equals `T⁴`. -/
theorem indicialPolyAtZero_quinticEulerPolyOp (R : Type*) [CommRing R] :
    indicialPolyAtZero (quinticEulerPolyOp R) = Polynomial.X ^ 4 := by
  rw [indicialPolyAtZero_def, coeff_zero_quinticEulerPolyOp]

/-- Bridge between `indicialPolyAtZero (quinticEulerPolyOp R)` and `quinticIndicialPoly`. -/
theorem indicialPolyAtZero_quinticEulerPolyOp_eq_quinticIndicialPoly (R : Type*) [CommRing R] :
    indicialPolyAtZero (quinticEulerPolyOp R) =
      AlgebraicGeometry.quinticIndicialPoly.map (Int.castRingHom R) := by
  rw [indicialPolyAtZero_quinticEulerPolyOp, AlgebraicGeometry.quinticIndicialPoly_def]; simp

/-- Degree-`4` principal symbol of `quinticEulerPolyOp R` is `1 - 3125 z`. -/
theorem principalSymbol_quinticEulerPolyOp (R : Type*) [CommRing R] :
    principalSymbol (quinticEulerPolyOp R) 4 = 1 - 3125 * Polynomial.X := by
  rw [quinticEulerPolyOp_def, principalSymbol_sub, principalSymbol_C, principalSymbol_X_mul,
    principalSymbol_C, Polynomial.coeff_X_pow_self, map_one, Polynomial.coeff_map,
    AlgebraicGeometry.quinticPicardFuchsPoly_eq_expanded]
  simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X]
  norm_num; simp [map_ofNat]

/-- Bridge between `principalSymbol (quinticEulerPolyOp R) 4` and `quinticConifoldPoly`. -/
theorem principalSymbol_quinticEulerPolyOp_eq_conifold (R : Type*) [CommRing R] :
    principalSymbol (quinticEulerPolyOp R) 4 =
      AlgebraicGeometry.quinticConifoldPoly.map (Int.castRingHom R) := by
  rw [principalSymbol_quinticEulerPolyOp, AlgebraicGeometry.quinticConifoldPoly_def]; simp

/-! ### 4. Palindrome duality `(z, θ) ↔ (1/z, -θ - s)` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Degree-`d`, shift-`s` palindrome dual of a bivariate Euler operator `L = ∑_k z^k P_k(θ)`:
`eulerDualOp d s L = ∑_{k=0}^d z^k P_{d-k}(-θ - s)`, realizing `(z, θ) ↔ (1/z, -θ - s)`. -/
@[expose]
noncomputable def eulerDualOp (d : ℕ) (s : R) (L : Polynomial (R[X])) : Polynomial (R[X]) :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.monomial k ((L.coeff (d - k)).comp (-Polynomial.X - Polynomial.C s))

/-- Definitional finite-sum expansion of `eulerDualOp d s L`. -/
theorem eulerDualOp_def (d : ℕ) (s : R) (L : Polynomial (R[X])) :
    eulerDualOp d s L =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.monomial k ((L.coeff (d - k)).comp (-Polynomial.X - Polynomial.C s)) :=
  rfl

/-- For `k ≤ d`, the `z^k`-coefficient of `eulerDualOp d s L` is `P_{d-k}(-θ - s)`. -/
@[simp, grind =] theorem coeff_eulerDualOp_of_le (d : ℕ) (s : R) (L : Polynomial (R[X])) {k : ℕ}
    (hk : k ≤ d) :
    (eulerDualOp d s L).coeff k = (L.coeff (d - k)).comp (-Polynomial.X - Polynomial.C s) := by
  rw [eulerDualOp_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · exact Polynomial.coeff_monomial_same k _
  · intro j _ hjk; exact Polynomial.coeff_monomial_of_ne _ hjk.symm
  · intro hk_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_mem

/-- For `d < k`, the `z^k`-coefficient of `eulerDualOp d s L` vanishes. -/
@[simp, grind =] theorem coeff_eulerDualOp_of_lt (d : ℕ) (s : R) (L : Polynomial (R[X])) {k : ℕ}
    (hk : d < k) : (eulerDualOp d s L).coeff k = 0 := by
  rw [eulerDualOp_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : j ≠ k := by rw [Finset.mem_range] at hj; omega
  exact Polynomial.coeff_monomial_of_ne _ hjk.symm

/-- The palindrome dual `eulerDualOp d s L` has `z`-degree at most `d`. -/
theorem natDegree_eulerDualOp_le (d : ℕ) (s : R) (L : Polynomial (R[X])) :
    (eulerDualOp d s L).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_eulerDualOp_of_lt d s L hk

/-- Involutivity of palindrome duality `(z, θ) ↔ (1/z, -θ - s)` on operators of `z`-degree
`≤ d`. -/
theorem eulerDualOp_eulerDualOp {d : ℕ} (s : R) {L : Polynomial (R[X])}
    (hdeg : L.natDegree ≤ d) :
    eulerDualOp d s (eulerDualOp d s L) = L := by
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
  rcases le_or_gt k d with hk | hk
  · rw [coeff_eulerDualOp_of_le d s _ hk, coeff_eulerDualOp_of_le d s L (Nat.sub_le d k),
      Nat.sub_sub_self hk, Polynomial.comp_assoc]
    have hcomp : (-Polynomial.X - Polynomial.C s).comp (-Polynomial.X - Polynomial.C s) =
        Polynomial.X := by
      rw [Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
    rw [hcomp, Polynomial.comp_X]
  · rw [coeff_eulerDualOp_of_lt d s _ hk,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)]

/-- The palindrome dual of the zero operator is `0`. -/
@[simp, grind =] theorem eulerDualOp_zero (d : ℕ) (s : R) :
    eulerDualOp d s (0 : Polynomial (R[X])) = 0 :=
  AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun k ↦ by
    rcases le_or_gt k d with hk | hk <;> simp [hk]

/-- Additivity of `eulerDualOp d s`. -/
@[simp, grind =] theorem eulerDualOp_add (d : ℕ) (s : R) (L₁ L₂ : Polynomial (R[X])) :
    eulerDualOp d s (L₁ + L₂) = eulerDualOp d s L₁ + eulerDualOp d s L₂ :=
  AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun k ↦ by
    rcases le_or_gt k d with hk | hk <;> simp [hk, Polynomial.add_comp]

/-- Negation compatibility of `eulerDualOp d s`. -/
@[simp, grind =] theorem eulerDualOp_neg (d : ℕ) (s : R) (L : Polynomial (R[X])) :
    eulerDualOp d s (-L) = -eulerDualOp d s L :=
  AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun k ↦ by
    rcases le_or_gt k d with hk | hk <;> simp [hk, Polynomial.neg_comp]

/-- Subtraction compatibility of `eulerDualOp d s`. -/
@[simp, grind =] theorem eulerDualOp_sub (d : ℕ) (s : R) (L₁ L₂ : Polynomial (R[X])) :
    eulerDualOp d s (L₁ - L₂) = eulerDualOp d s L₁ - eulerDualOp d s L₂ :=
  AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun k ↦ by
    rcases le_or_gt k d with hk | hk <;> simp [hk, Polynomial.sub_comp]

/-- Scalar-multiplication compatibility of `eulerDualOp d s`. -/
@[simp, grind =] theorem eulerDualOp_smul (d : ℕ) (s r : R) (L : Polynomial (R[X])) :
    eulerDualOp d s (r • L) = r • eulerDualOp d s L :=
  AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun k ↦ by
    rcases le_or_gt k d with hk | hk <;> simp [hk, Polynomial.smul_comp]

/-- Base-change naturality of `eulerDualOp` under ring homomorphisms. -/
@[simp, grind =] theorem map_eulerDualOp {S : Type*} [CommRing S] (φ : R →+* S) (d : ℕ) (s : R)
    (L : Polynomial (R[X])) :
    (eulerDualOp d s L).map (Polynomial.mapRingHom φ) =
      eulerDualOp d (φ s) (L.map (Polynomial.mapRingHom φ)) :=
  AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun k ↦ by
    rcases le_or_gt k d with hk | hk <;> simp [hk, Polynomial.map_comp]

private lemma natDegree_neg_X_sub_C_pow_le (s : R) (i : ℕ) :
    ((-Polynomial.X - Polynomial.C s) ^ i).natDegree ≤ i := by
  refine Polynomial.natDegree_pow_le.trans ?_
  have h1 : (-Polynomial.X - Polynomial.C s).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C]
    exact max_le Polynomial.natDegree_X_le (Nat.zero_le 1)
  exact (Nat.mul_le_mul_left i h1).trans_eq (mul_one i)

private lemma coeff_neg_X_sub_C_pow (s : R) (ord : ℕ) :
    ((-Polynomial.X - Polynomial.C s) ^ ord).coeff ord = (-1) ^ ord := by
  induction ord with
  | zero => simp
  | succ ord ih =>
    rw [pow_succ, mul_sub, mul_neg, mul_comm _ (Polynomial.C s), Polynomial.coeff_sub,
      Polynomial.coeff_neg, Polynomial.coeff_mul_X, ih, Polynomial.coeff_C_mul]
    have hlt : ((-Polynomial.X - Polynomial.C s) ^ ord).natDegree < ord + 1 :=
      lt_of_le_of_lt (natDegree_neg_X_sub_C_pow_le s ord) (Nat.lt_succ_self ord)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero, pow_succ']; ring

private lemma coeff_comp_neg_X_sub_C_of_natDegree_le {P : R[X]} {ord : ℕ}
    (hP : P.natDegree ≤ ord) (s : R) :
    (P.comp (-Polynomial.X - Polynomial.C s)).coeff ord = (-1) ^ ord * P.coeff ord := by
  conv_lhs => rw [Polynomial.as_sum_range' P (ord + 1) (Nat.lt_succ_of_le hP)]
  rw [← Polynomial.coe_compRingHom_apply, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single ord]
  · rw [Polynomial.coe_compRingHom_apply, Polynomial.monomial_comp, mul_comm,
      Polynomial.coeff_mul_C, coeff_neg_X_sub_C_pow, mul_comm]
  · intro i hi hne
    have hi_lt : i < ord := by rw [Finset.mem_range] at hi; omega
    have hdeg : (Polynomial.C (P.coeff i) * (-Polynomial.X - Polynomial.C s) ^ i).natDegree <
        ord :=
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (lt_of_le_of_lt (natDegree_neg_X_sub_C_pow_le s i) hi_lt)
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
  · intro hord; simp at hord

/-- Action of palindrome duality on the `ord`-th principal symbol when every `θ`-coefficient
`L.coeff j` (`j ≤ d`) has degree `≤ ord`. -/
theorem coeff_principalSymbol_eulerDualOp {d ord k : ℕ} (s : R) {L : Polynomial (R[X])}
    (hdeg : ∀ j ≤ d, (L.coeff j).natDegree ≤ ord) (hk : k ≤ d) :
    (principalSymbol (eulerDualOp d s L) ord).coeff k =
      (-1) ^ ord * (principalSymbol L ord).coeff (d - k) := by
  rw [coeff_principalSymbol, coeff_eulerDualOp_of_le d s L hk,
    coeff_comp_neg_X_sub_C_of_natDegree_le (hdeg (d - k) (Nat.sub_le d k)) s,
    coeff_principalSymbol]

/-- Coefficients of `principalSymbol (eulerDualOp d s L) ord` vanish strictly above `d`. -/
theorem coeff_principalSymbol_eulerDualOp_of_lt {d ord k : ℕ} (s : R) (L : Polynomial (R[X]))
    (hk : d < k) : (principalSymbol (eulerDualOp d s L) ord).coeff k = 0 := by
  rw [coeff_principalSymbol, coeff_eulerDualOp_of_lt d s L hk, Polynomial.coeff_zero]

/-- Predicate asserting that an Euler operator `L` is self-dual (palindromic) under
`(z, θ) ↔ (1/z, -θ - s)` of `z`-degree `d`. -/
@[expose]
def IsSelfDualEulerOp (d : ℕ) (s : R) (L : Polynomial (R[X])) : Prop :=
  eulerDualOp d s L = L

/-- Definitional characterization of `IsSelfDualEulerOp d s L` as `eulerDualOp d s L = L`. -/
@[simp, grind =] theorem isSelfDualEulerOp_iff (d : ℕ) (s : R) (L : Polynomial (R[X])) :
    IsSelfDualEulerOp d s L ↔ eulerDualOp d s L = L := Iff.rfl

/-- Every self-dual Euler operator of order `d` has `z`-degree at most `d`. -/
theorem IsSelfDualEulerOp.natDegree_le {d : ℕ} {s : R} {L : Polynomial (R[X])}
    (h : IsSelfDualEulerOp d s L) : L.natDegree ≤ d := by
  rw [← (isSelfDualEulerOp_iff d s L).mp h]; exact natDegree_eulerDualOp_le d s L

/-- The zero operator is self-dual for every `(d, s)`. -/
theorem IsSelfDualEulerOp.zero (d : ℕ) (s : R) :
    IsSelfDualEulerOp d s (0 : Polynomial (R[X])) := by simp

/-- Sums of `(d, s)`-self-dual operators are self-dual. -/
theorem IsSelfDualEulerOp.add {d : ℕ} {s : R} {L₁ L₂ : Polynomial (R[X])}
    (h₁ : IsSelfDualEulerOp d s L₁) (h₂ : IsSelfDualEulerOp d s L₂) :
    IsSelfDualEulerOp d s (L₁ + L₂) := by simp_all

/-- Negations of `(d, s)`-self-dual operators are self-dual. -/
theorem IsSelfDualEulerOp.neg {d : ℕ} {s : R} {L : Polynomial (R[X])}
    (h : IsSelfDualEulerOp d s L) : IsSelfDualEulerOp d s (-L) := by simp_all

/-- Differences of `(d, s)`-self-dual operators are self-dual. -/
theorem IsSelfDualEulerOp.sub {d : ℕ} {s : R} {L₁ L₂ : Polynomial (R[X])}
    (h₁ : IsSelfDualEulerOp d s L₁) (h₂ : IsSelfDualEulerOp d s L₂) :
    IsSelfDualEulerOp d s (L₁ - L₂) := by simp_all

/-- Scalar multiples of `(d, s)`-self-dual operators are self-dual. -/
theorem IsSelfDualEulerOp.smul {d : ℕ} {s : R} (r : R) {L : Polynomial (R[X])}
    (h : IsSelfDualEulerOp d s L) : IsSelfDualEulerOp d s (r • L) := by simp_all

/-- Palindromic symmetry of the principal symbol: if `eulerDualOp d s L = L`, every `θ`-coefficient
`L.coeff j` (`j ≤ d`) has degree `≤ ord`, and `ord` is even, then `principalSymbol L ord` has
palindromic `z`-coefficients `coeff k = coeff (d - k)`. -/
theorem coeff_principalSymbol_eq_of_eulerDualOp_eq {d ord k : ℕ} {s : R} {L : Polynomial (R[X])}
    (hdual : eulerDualOp d s L = L) (hdeg : ∀ j ≤ d, (L.coeff j).natDegree ≤ ord)
    (hord : Even ord) (hk : k ≤ d) :
    (principalSymbol L ord).coeff k = (principalSymbol L ord).coeff (d - k) := by
  calc
    (principalSymbol L ord).coeff k
      = (principalSymbol (eulerDualOp d s L) ord).coeff k := by rw [hdual]
    _ = (-1) ^ ord * (principalSymbol L ord).coeff (d - k) :=
        coeff_principalSymbol_eulerDualOp s hdeg hk
    _ = (principalSymbol L ord).coeff (d - k) := by rw [hord.neg_one_pow, one_mul]

end CommRing

/-- Explicit nonzero degree-`2`, shift-`1` self-dual Euler operator
`θ² - 2 z θ (θ + 1) + z² (θ + 1)²` with principal symbol `(1 - z)²`. -/
@[expose]
noncomputable def selfDualTestEulerOp (R : Type*) [CommRing R] : Polynomial (R[X]) :=
  Polynomial.C (Polynomial.X ^ 2) -
    Polynomial.monomial 1 (2 * Polynomial.X * (Polynomial.X + 1)) +
    Polynomial.monomial 2 ((Polynomial.X + 1) ^ 2)

/-- Definitional formula for `selfDualTestEulerOp R`. -/
theorem selfDualTestEulerOp_def (R : Type*) [CommRing R] :
    selfDualTestEulerOp R =
      Polynomial.C (Polynomial.X ^ 2) -
        Polynomial.monomial 1 (2 * Polynomial.X * (Polynomial.X + 1)) +
        Polynomial.monomial 2 ((Polynomial.X + 1) ^ 2) := rfl

private lemma coeff_selfDualTestEulerOp_eq (R : Type*) [CommRing R] (k : ℕ) :
    (selfDualTestEulerOp R).coeff k =
      if k = 0 then Polynomial.X ^ 2
      else if k = 1 then -(2 * Polynomial.X * (Polynomial.X + 1))
      else if k = 2 then (Polynomial.X + 1) ^ 2
      else 0 := by
  rcases k with _ | _ | _ | k <;>
    rw [selfDualTestEulerOp_def, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C] <;>
    simp [Polynomial.coeff_monomial]

/-- `selfDualTestEulerOp R` is self-dual under `eulerDualOp 2 1`. -/
theorem isSelfDualEulerOp_selfDualTestEulerOp (R : Type*) [CommRing R] :
    IsSelfDualEulerOp 2 (1 : R) (selfDualTestEulerOp R) := by
  rw [isSelfDualEulerOp_iff]
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
  rcases k with _ | _ | _ | k
  · simp [coeff_selfDualTestEulerOp_eq, Polynomial.add_comp, Polynomial.pow_comp]
  · simp [coeff_selfDualTestEulerOp_eq, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.neg_comp, Polynomial.ofNat_comp]; ring
  · simp [coeff_selfDualTestEulerOp_eq, Polynomial.pow_comp]; ring
  · simp [coeff_selfDualTestEulerOp_eq]

/-- Over any nontrivial commutative ring `R`, `selfDualTestEulerOp R` is nonzero. -/
theorem selfDualTestEulerOp_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    selfDualTestEulerOp R ≠ 0 := by
  intro hzero
  have h0 := coeff_selfDualTestEulerOp_eq R 0
  rw [hzero, Polynomial.coeff_zero, ite_eq_left rfl] at h0
  have h2 := congrArg (fun p : R[X] ↦ p.coeff 2) h0.symm
  simp at h2

/-- The order-`2` principal symbol of `selfDualTestEulerOp R` equals `(1 - z)²`. -/
theorem principalSymbol_selfDualTestEulerOp (R : Type*) [CommRing R] :
    principalSymbol (selfDualTestEulerOp R) 2 = (1 - Polynomial.X) ^ 2 := by
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
  rw [coeff_principalSymbol, coeff_selfDualTestEulerOp_eq R k,
    show (1 - Polynomial.X : R[X]) ^ 2 = 1 - 2 * Polynomial.X + Polynomial.X ^ 2 by ring]
  rcases k with _ | _ | _ | k
  · simp [Polynomial.coeff_X]
  · simp [show -(2 * Polynomial.X * (Polynomial.X + 1) : R[X]) =
      -(2 * Polynomial.X ^ 2 + 2 * Polynomial.X) by ring,
      Polynomial.coeff_one, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
  · simp [show (Polynomial.X + 1 : R[X]) ^ 2 = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 by ring,
      Polynomial.coeff_one, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
  · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]

/-- Positive `[Nontrivial]` witness for self-duality under `eulerDualOp 2 1`. -/
theorem exists_ne_zero_isSelfDualEulerOp (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ L : Polynomial (R[X]), L ≠ 0 ∧ IsSelfDualEulerOp 2 (1 : R) L :=
  ⟨selfDualTestEulerOp R, selfDualTestEulerOp_ne_zero R,
    isSelfDualEulerOp_selfDualTestEulerOp R⟩

/-- Negative `[Nontrivial]` witness: `1 - z` fails `IsSelfDualEulerOp d s` whenever `2 ≤ d`. -/
theorem not_isSelfDualEulerOp_one_sub_X (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : 2 ≤ d) (s : R) : ¬ IsSelfDualEulerOp d s (1 - Polynomial.X) := by
  intro hdual
  have h0 := congrArg (fun L : Polynomial (R[X]) ↦ L.coeff 0)
    ((isSelfDualEulerOp_iff d s _).mp hdual)
  have hd0 : (1 - Polynomial.X : Polynomial (R[X])).coeff d = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega),
      Polynomial.coeff_X_of_ne_one (by omega), sub_zero]
  rw [coeff_eulerDualOp_of_le d s _ (Nat.zero_le d), Nat.sub_zero, hd0, Polynomial.zero_comp,
    Polynomial.coeff_sub, (AddMonoidAlgebra.coeff_one_zero (M :=
      ℕ)), Polynomial.coeff_X_zero, sub_zero] at h0
  exact zero_ne_one h0

/-- Negative `[Nontrivial]` witness: `quinticEulerPolyOp R` fails `IsSelfDualEulerOp d s` whenever
`2 ≤ d`. -/
theorem not_isSelfDualEulerOp_quinticEulerPolyOp (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : 2 ≤ d) (s : R) : ¬ IsSelfDualEulerOp d s (quinticEulerPolyOp R) := by
  intro hdual
  have h0 := congrArg (fun L : Polynomial (R[X]) ↦ L.coeff 0)
    ((isSelfDualEulerOp_iff d s _).mp hdual)
  rw [coeff_eulerDualOp_of_le d s _ (Nat.zero_le d), Nat.sub_zero,
    coeff_quinticEulerPolyOp_of_two_le R hd, Polynomial.zero_comp,
    coeff_zero_quinticEulerPolyOp] at h0
  have hdeg := congrArg (fun p : R[X] ↦ p.coeff 4) h0
  simp at hdeg

/-- Non-tautology witness for `IsSelfDualEulerOp 2 1` over any `[Nontrivial]` commutative ring. -/
theorem exists_not_isSelfDualEulerOp (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ L : Polynomial (R[X]), ¬ IsSelfDualEulerOp 2 (1 : R) L :=
  ⟨1 - Polynomial.X, not_isSelfDualEulerOp_one_sub_X R le_rfl 1⟩

end PowerSeries
