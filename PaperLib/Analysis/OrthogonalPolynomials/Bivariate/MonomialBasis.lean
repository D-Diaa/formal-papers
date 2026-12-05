module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Bivariate Monomial Vectors, Coordinate Shift Matrices, and Polynomial Systems

This module develops the algebraic foundation for orthogonal polynomials in two variables inside
`MvPolynomial (Fin 2) R`, representing bivariate polynomials in coordinates $x = X_0$ and
$y = X_1$, homogeneous monomial column vectors $\mathbb{X}_n$ of length $n + 1$, rectangular
coordinate shift matrices $L_{n, 1}, L_{n, 2} \in \mathcal{M}_{(n+1) \times (n+2)}(R)$, and
bivariate polynomial systems $\{\mathbb{P}_n\}_{n \ge 0}$ with invertible matrix leading
coefficients $G_n^n \in \mathcal{M}_{n+1}(R)$.

## Main declarations

* `MvPolynomial.bivBideg`, `MvPolynomial.bivEval`, `MvPolynomial.bivAeval`,
  `MvPolynomial.bivConstMatrix`, `MvPolynomial.bivEvalMatrix`: bidegree multi-indices on `Fin 2`,
  pointwise scalar/algebra evaluation on `R × R`, constant-coefficient matrix embedding, and
  entrywise polynomial matrix evaluation, together with continuity, measurability, and real
  zero-locus rigidity (`MvPolynomial.eq_zero_of_bivEval_eq_zero_on_prod_infinite`,
  `MvPolynomial.eq_zero_of_bivEval_eq_zero_on_isOpen`).
* `MvPolynomial.IsBivMonomialOfDeg`, `MvPolynomial.IsBivMonicOfBideg`,
  `MvPolynomial.IsBivMonicOfDeg`, `MvPolynomial.matrixTotalDegree`,
  `MvPolynomial.bivMonomialVec`, `MvPolynomial.bivCoeffVec`: monomial and monic bivariate
  polynomial predicates, matrix polynomial total degree, canonical monomial column vectors
  $\mathbb{X}_n$, homogeneous coefficient column vectors, and the canonical vector basis expansion
  and uniqueness theorems (`MvPolynomial.eq_sum_bivCoeffVec_mul_bivMonomialVec`,
  `MvPolynomial.eq_bivCoeffVec_of_eq_sum_mul_bivMonomialVec`,
  `MvPolynomial.existsUnique_eq_sum_mul_bivMonomialVec`,
  `MvPolynomial.eq_zero_of_bivConstMatrix_transpose_mul_bivMonomialVec_eq_zero`).
* `MvPolynomial.bivShift₁`, `MvPolynomial.bivShift₂`, `MvPolynomial.bivShift`,
  `MvPolynomial.bivShiftSum`: rectangular coordinate shift matrices $L_{n, 1}, L_{n, 2}$ and their
  fundamental shift, right-orthogonality, rank, commutativity, and joint full-row-rank identities.
* `MvPolynomial.bivDegreeBlock`, `MvPolynomial.bivLeadingMatrix`, `MvPolynomial.IsBivPolySystem`,
  `MvPolynomial.IsMonicBivPolySystem`, `MvPolynomial.bivMonicNormalize`: homogeneous matrix degree
  blocks $G_m^n$, leading coefficient matrices $G_n^n$, general and monic bivariate polynomial
  systems, scalar and vector basis expansions with uniqueness, degree-drop under coordinate shifts,
  monic normalization $\widehat{\mathbb{P}}_n = (G_n^n)^{-1} \mathbb{P}_n$, and concrete positive
  and negative witnesses (`MvPolynomial.isMonicBivPolySystem_bivMonomialVec`,
  `MvPolynomial.not_isBivPolySystem_zero`).
-/

@[expose] public section

open scoped Matrix

namespace MvPolynomial

/-! ### Part 1: Bidegrees, Evaluation, and Polynomial Matrices -/

/-- The bivariate exponent multi-index $(a, b) \in \mathbb{N}_0^2$ represented as an element of
`Fin 2 →₀ ℕ` with coordinate values `a` at `0` and `b` at `1`. -/
noncomputable def bivBideg (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b]

/-- Definitional expansion of `MvPolynomial.bivBideg`. -/
theorem bivBideg_def (a b : ℕ) : bivBideg a b = Finsupp.equivFunOnFinite.symm ![a, b] := rfl

@[simp, grind =] theorem bivBideg_zero (a b : ℕ) : bivBideg a b 0 = a := rfl

@[simp, grind =] theorem bivBideg_one (a b : ℕ) : bivBideg a b 1 = b := rfl

@[simp]
theorem bivBideg_zero_zero : bivBideg 0 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Two bivariate bidegrees are equal if and only if both exponent coordinates agree. -/
theorem bivBideg_inj {a₁ b₁ a₂ b₂ : ℕ} :
    bivBideg a₁ b₁ = bivBideg a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩,
    fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩

/-- Every multi-index `d : Fin 2 →₀ ℕ` equals `bivBideg (d 0) (d 1)`. -/
theorem eq_bivBideg (d : Fin 2 →₀ ℕ) : d = bivBideg (d 0) (d 1) := by
  ext i; fin_cases i <;> simp

private lemma bivBideg_eq_single_add_single (a b : ℕ) :
    bivBideg a b = Finsupp.single 0 a + Finsupp.single 1 b := by
  ext i; fin_cases i <;> simp

private lemma sum_bivBideg (a b : ℕ) : (bivBideg a b).sum (fun _ e ↦ e) = a + b := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, bivBideg_zero, bivBideg_one]

private lemma biv_coeff_eq_zero_of_totalDegree_lt {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ} (hd : p.totalDegree < d 0 + d 1) :
    p.coeff d = 0 := by
  by_contra hne
  have hle : d.sum (fun _ e ↦ e) ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
  omega

/-- The monic monomial with exponent `bivBideg a b` equals $X_0^a X_1^b$. -/
theorem monomial_bivBideg_one {R : Type*} [CommSemiring R] (a b : ℕ) :
    (monomial (bivBideg a b) (1 : R)) = X 0 ^ a * X 1 ^ b := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    ← bivBideg_eq_single_add_single]

private theorem coeff_X_zero_pow_mul_X_one_pow {R : Type*} [CommSemiring R]
    (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    ((X 0 : MvPolynomial (Fin 2) R) ^ a * X 1 ^ b).coeff d =
      if bivBideg a b = d then 1 else 0 := by
  rw [← monomial_bivBideg_one, coeff_monomial]

/-- Total degree of the bivariate monomial $X_0^a X_1^b$ over a nontrivial commutative semiring. -/
@[simp]
theorem totalDegree_X_zero_pow_mul_X_one_pow {R : Type*} [CommSemiring R] [Nontrivial R]
    (a b : ℕ) :
    ((X 0 : MvPolynomial (Fin 2) R) ^ a * X 1 ^ b).totalDegree = a + b := by
  rw [← monomial_bivBideg_one, totalDegree_monomial _ one_ne_zero, sum_bivBideg]

section EvalSemiring

variable {R : Type*} [CommSemiring R]

/-- Pointwise evaluation of a bivariate polynomial `p : MvPolynomial (Fin 2) R` at `z : R × R`. -/
noncomputable def bivEval (p : MvPolynomial (Fin 2) R) (z : R × R) : R :=
  eval ![z.1, z.2] p

/-- Definitional expansion of `MvPolynomial.bivEval`. -/
theorem bivEval_def (p : MvPolynomial (Fin 2) R) (z : R × R) :
    bivEval p z = eval ![z.1, z.2] p := rfl

@[simp, grind =] theorem bivEval_C (r : R) (z : R × R) : bivEval (C r) z = r := eval_C r

@[simp, grind =] theorem bivEval_zero (z : R × R) : bivEval (0 : MvPolynomial (Fin 2) R) z = 0 :=
  map_zero (eval ![z.1, z.2])

@[simp, grind =] theorem bivEval_one (z : R × R) : bivEval (1 : MvPolynomial (Fin 2) R) z = 1 :=
  map_one (eval ![z.1, z.2])

@[simp, grind =] theorem bivEval_add (p q : MvPolynomial (Fin 2) R) (z : R × R) :
    bivEval (p + q) z = bivEval p z + bivEval q z := map_add (eval ![z.1, z.2]) p q

@[simp, grind =] theorem bivEval_mul (p q : MvPolynomial (Fin 2) R) (z : R × R) :
    bivEval (p * q) z = bivEval p z * bivEval q z := map_mul (eval ![z.1, z.2]) p q

@[simp, grind =] theorem bivEval_smul (r : R) (p : MvPolynomial (Fin 2) R) (z : R × R) :
    bivEval (r • p) z = r * bivEval p z := by rw [bivEval_def, smul_eq_C_mul, map_mul, eval_C]; rfl

@[simp, grind =] theorem bivEval_pow (p : MvPolynomial (Fin 2) R) (n : ℕ) (z : R × R) :
    bivEval (p ^ n) z = bivEval p z ^ n := map_pow (eval ![z.1, z.2]) p n

@[simp, grind =]
theorem bivEval_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) R) (z : R × R) :
    bivEval (∑ i ∈ s, f i) z = ∑ i ∈ s, bivEval (f i) z := map_sum (eval ![z.1, z.2]) f s

@[simp, grind =] theorem bivEval_X_zero (z : R × R) :
    bivEval (X 0 : MvPolynomial (Fin 2) R) z = z.1 := by simp [bivEval_def]

@[simp, grind =] theorem bivEval_X_one (z : R × R) :
    bivEval (X 1 : MvPolynomial (Fin 2) R) z = z.2 := by simp [bivEval_def]

/-- Evaluation of coordinate variable `X i` (`i : Fin 2`) at `z : R × R`. -/
@[grind =]
theorem bivEval_X (i : Fin 2) (z : R × R) :
    bivEval (X i : MvPolynomial (Fin 2) R) z = ![z.1, z.2] i := eval_X i

@[simp, grind =]
theorem bivEval_monomial_bivBideg (a b : ℕ) (r : R) (z : R × R) :
    bivEval (monomial (bivBideg a b) r) z = r * z.1 ^ a * z.2 ^ b := by
  rw [show r = r * 1 from (mul_one r).symm, ← C_mul_monomial, bivEval_mul, bivEval_C,
    monomial_bivBideg_one, bivEval_mul, bivEval_pow, bivEval_pow, bivEval_X_zero, bivEval_X_one,
    ← mul_assoc, mul_one]

end EvalSemiring

section EvalRing

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem bivEval_sub (p q : MvPolynomial (Fin 2) R) (z : R × R) :
    bivEval (p - q) z = bivEval p z - bivEval q z := map_sub (eval ![z.1, z.2]) p q

@[simp, grind =] theorem bivEval_neg (p : MvPolynomial (Fin 2) R) (z : R × R) :
    bivEval (-p) z = -bivEval p z := map_neg (eval ![z.1, z.2]) p

end EvalRing

/-- Pointwise evaluation `z ↦ bivEval p z` is continuous on `R × R` for any topological
commutative semiring `R`. -/
@[fun_prop]
theorem continuous_bivEval {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (p : MvPolynomial (Fin 2) R) :
    Continuous (bivEval p) := by
  refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Pointwise evaluation `z ↦ bivEval p z` is measurable on `R × R` whenever addition and
multiplication on `R` are jointly measurable. -/
@[fun_prop]
theorem measurable_bivEval {R : Type*} [CommSemiring R] [MeasurableSpace R]
    [MeasurableAdd₂ R] [MeasurableMul₂ R] (p : MvPolynomial (Fin 2) R) :
    Measurable (bivEval p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show bivEval (C a) = fun _ : R × R ↦ a from funext (bivEval_C a)]
    exact measurable_const
  | add q₁ q₂ hq₁ hq₂ =>
    rw [show bivEval (q₁ + q₂) = fun z ↦ bivEval q₁ z + bivEval q₂ z from
      funext (bivEval_add q₁ q₂)]
    exact hq₁.add hq₂
  | mul_X q i hq =>
    rw [show bivEval (q * X i) = fun z ↦ bivEval q z * bivEval (X i) z from
      funext (bivEval_mul q (X i))]
    refine hq.mul ?_
    fin_cases i
    · change Measurable (bivEval (X (0 : Fin 2)))
      rw [show bivEval (X (0 : Fin 2)) = Prod.fst from funext bivEval_X_zero]
      exact measurable_fst
    · change Measurable (bivEval (X (1 : Fin 2)))
      rw [show bivEval (X (1 : Fin 2)) = Prod.snd from funext bivEval_X_one]
      exact measurable_snd

/-- Pointwise evaluation `z ↦ bivEval p z` is almost everywhere strongly measurable with respect
to any measure on `R × R` when `R` is a second-countable metrizable topological semiring with
measurable open sets. -/
@[fun_prop]
theorem aestronglyMeasurable_bivEval {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [TopologicalSpace.PseudoMetrizableSpace R]
    [SecondCountableTopology R] [MeasurableSpace R] [OpensMeasurableSpace R]
    (p : MvPolynomial (Fin 2) R) {μ : MeasureTheory.Measure (R × R)} :
    MeasureTheory.AEStronglyMeasurable (bivEval p) μ :=
  (continuous_bivEval p).aestronglyMeasurable

section AevalSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Algebra evaluation of a bivariate polynomial `p : MvPolynomial (Fin 2) R` at a pair `z : A × A`
in a commutative `R`-algebra `A`. -/
noncomputable def bivAeval (p : MvPolynomial (Fin 2) R) (z : A × A) : A :=
  aeval ![z.1, z.2] p

/-- Definitional expansion of `MvPolynomial.bivAeval`. -/
theorem bivAeval_def (p : MvPolynomial (Fin 2) R) (z : A × A) :
    bivAeval p z = aeval ![z.1, z.2] p := rfl

@[simp, grind =] theorem bivAeval_C (r : R) (z : A × A) :
    bivAeval (C r) z = algebraMap R A r := aeval_C ![z.1, z.2] r

@[simp, grind =] theorem bivAeval_zero (z : A × A) :
    bivAeval (0 : MvPolynomial (Fin 2) R) z = 0 := map_zero (aeval ![z.1, z.2])

@[simp, grind =] theorem bivAeval_one (z : A × A) :
    bivAeval (1 : MvPolynomial (Fin 2) R) z = 1 := map_one (aeval ![z.1, z.2])

@[simp, grind =] theorem bivAeval_add (p q : MvPolynomial (Fin 2) R) (z : A × A) :
    bivAeval (p + q) z = bivAeval p z + bivAeval q z := map_add (aeval ![z.1, z.2]) p q

@[simp, grind =] theorem bivAeval_mul (p q : MvPolynomial (Fin 2) R) (z : A × A) :
    bivAeval (p * q) z = bivAeval p z * bivAeval q z := map_mul (aeval ![z.1, z.2]) p q

@[simp, grind =] theorem bivAeval_smul (r : R) (p : MvPolynomial (Fin 2) R) (z : A × A) :
    bivAeval (r • p) z = r • bivAeval p z := map_smul (aeval ![z.1, z.2]) r p

@[simp, grind =] theorem bivAeval_pow (p : MvPolynomial (Fin 2) R) (n : ℕ) (z : A × A) :
    bivAeval (p ^ n) z = bivAeval p z ^ n := map_pow (aeval ![z.1, z.2]) p n

@[simp, grind =]
theorem bivAeval_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) R) (z : A × A) :
    bivAeval (∑ i ∈ s, f i) z = ∑ i ∈ s, bivAeval (f i) z := map_sum (aeval ![z.1, z.2]) f s

@[simp, grind =] theorem bivAeval_X_zero (z : A × A) :
    bivAeval (X 0 : MvPolynomial (Fin 2) R) z = z.1 := by simp [bivAeval_def]

@[simp, grind =] theorem bivAeval_X_one (z : A × A) :
    bivAeval (X 1 : MvPolynomial (Fin 2) R) z = z.2 := by simp [bivAeval_def]

/-- Algebra evaluation of `X i` (`i : Fin 2`) at `z : A × A`. -/
@[grind =]
theorem bivAeval_X (i : Fin 2) (z : A × A) :
    bivAeval (X i : MvPolynomial (Fin 2) R) z = ![z.1, z.2] i := aeval_X ![z.1, z.2] i

@[simp, grind =]
theorem bivAeval_monomial_bivBideg (a b : ℕ) (r : R) (z : A × A) :
    bivAeval (monomial (bivBideg a b) r) z = algebraMap R A r * z.1 ^ a * z.2 ^ b := by
  have hmon : monomial (bivBideg a b) r = C r * monomial (bivBideg a b) 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hmon, bivAeval_mul, bivAeval_C, monomial_bivBideg_one, bivAeval_mul, bivAeval_pow,
    bivAeval_pow, bivAeval_X_zero, bivAeval_X_one, mul_assoc]

end AevalSemiring

section AevalRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

@[simp, grind =] theorem bivAeval_sub (p q : MvPolynomial (Fin 2) R) (z : A × A) :
    bivAeval (p - q) z = bivAeval p z - bivAeval q z := map_sub (aeval ![z.1, z.2]) p q

@[simp, grind =] theorem bivAeval_neg (p : MvPolynomial (Fin 2) R) (z : A × A) :
    bivAeval (-p) z = -bivAeval p z := map_neg (aeval ![z.1, z.2]) p

end AevalRing

/-- Over `A = R`, `MvPolynomial.bivAeval` agrees with `MvPolynomial.bivEval`. -/
theorem bivAeval_eq_bivEval {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin 2) R) (z : R × R) :
    bivAeval p z = bivEval p z :=
  eval₂_id p

private lemma eq_zero_of_eval_fin_one_eq_zero_on_infinite {t : Set ℝ} (ht : t.Infinite)
    {q : MvPolynomial (Fin 1) ℝ} (hq : ∀ y ∈ t, eval ![y] q = 0) : q = 0 := by
  let Q : Polynomial (MvPolynomial (Fin 0) ℝ) := finSuccEquiv ℝ 0 q
  have hQ_map : Polynomial.map (eval ![]) Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ht.mono fun y hy ↦ ?_
    rw [Set.mem_ofPred, Polynomial.IsRoot.def, ← eval_eq_eval_mv_eval']
    have hcons : (Fin.cons y ![] : Fin 1 → ℝ) = ![y] := by ext j; fin_cases j; rfl
    rw [hcons]
    exact hq y hy
  have hQ : Q = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    have hj : eval ![] (Q.coeff j) = 0 := by
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
        congr_arg (fun r : Polynomial ℝ ↦ r.coeff j) hQ_map
    rw [eq_C_of_isEmpty (Q.coeff j)] at hj ⊢
    rw [eval_C] at hj
    simp only [hj, map_zero, Polynomial.coeff_zero]
  exact (finSuccEquiv ℝ 0).injective (by simpa only [map_zero] using hQ)

/-- A real bivariate polynomial vanishing on a Cartesian product `s ×ˢ t` of two infinite subsets
`s, t ⊆ ℝ` is identically zero. -/
theorem eq_zero_of_bivEval_eq_zero_on_prod_infinite {s t : Set ℝ}
    (hs : s.Infinite) (ht : t.Infinite) {p : MvPolynomial (Fin 2) ℝ}
    (hp : ∀ x ∈ s, ∀ y ∈ t, bivEval p (x, y) = 0) : p = 0 := by
  let P : Polynomial (MvPolynomial (Fin 1) ℝ) := finSuccEquiv ℝ 1 p
  have hP_map : ∀ y ∈ t, Polynomial.map (eval ![y]) P = 0 := by
    intro y hy
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hs.mono fun x hx ↦ ?_
    rw [Set.mem_ofPred, Polynomial.IsRoot.def, ← eval_eq_eval_mv_eval']
    have hcons : (Fin.cons x ![y] : Fin 2 → ℝ) = ![x, y] := by ext j; fin_cases j <;> rfl
    rw [hcons]
    exact hp x hx y hy
  have hP : P = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    rw [Polynomial.coeff_zero]
    refine eq_zero_of_eval_fin_one_eq_zero_on_infinite ht fun y hy ↦ ?_
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congr_arg (fun r : Polynomial ℝ ↦ r.coeff i) (hP_map y hy)
  exact (finSuccEquiv ℝ 1).injective (by simpa only [map_zero] using hP)

/-- A real bivariate polynomial vanishing on a nonempty open subset `U ⊆ ℝ × ℝ` is identically
zero. -/
theorem eq_zero_of_bivEval_eq_zero_on_isOpen {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p : MvPolynomial (Fin 2) ℝ}
    (hp : ∀ z ∈ U, bivEval p z = 0) : p = 0 := by
  obtain ⟨⟨x₀, y₀⟩, hz₀⟩ := hne
  obtain ⟨u, v, hu, hv, hx₀, hy₀, huv⟩ := isOpen_prod_iff.mp hU x₀ y₀ hz₀
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hu x₀ hx₀
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hv y₀ hy₀
  rw [Real.ball_eq_Ioo] at hball₁ hball₂
  exact eq_zero_of_bivEval_eq_zero_on_prod_infinite
    (Set.Ioo_infinite (by linarith)) (Set.Ioo_infinite (by linarith))
    fun x hx y hy ↦ hp (x, y) (huv ⟨hball₁ hx, hball₂ hy⟩)

section PolyMatrixSemiring

variable {R : Type*} [CommSemiring R] {m k n : Type*}

/-- Embedding of a scalar matrix `M : Matrix m n R` as a constant bivariate polynomial matrix via
`MvPolynomial.C`. -/
noncomputable def bivConstMatrix (M : Matrix m n R) : Matrix m n (MvPolynomial (Fin 2) R) :=
  M.map C

/-- Definitional expansion of `MvPolynomial.bivConstMatrix`. -/
theorem bivConstMatrix_def (M : Matrix m n R) : bivConstMatrix M = M.map C := rfl

@[simp, grind =] theorem bivConstMatrix_apply (M : Matrix m n R) (i : m) (j : n) :
    bivConstMatrix M i j = C (M i j) := rfl

@[simp, grind =] theorem bivConstMatrix_zero : bivConstMatrix (0 : Matrix m n R) = 0 :=
  Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivConstMatrix_one [DecidableEq m] :
    bivConstMatrix (1 : Matrix m m R) = 1 :=
  Matrix.ext fun _ _ ↦ by
    rw [bivConstMatrix_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

@[simp, grind =] theorem bivConstMatrix_add (M N : Matrix m n R) :
    bivConstMatrix (M + N) = bivConstMatrix M + bivConstMatrix N := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivConstMatrix_mul [Fintype k] (M : Matrix m k R) (N : Matrix k n R) :
    bivConstMatrix (M * N) = bivConstMatrix M * bivConstMatrix N :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]

@[simp, grind =] theorem bivConstMatrix_smul (r : R) (M : Matrix m n R) :
    bivConstMatrix (r • M) = r • bivConstMatrix M := Matrix.ext fun _ _ ↦ by simp [Algebra.smul_def]

@[simp, grind =] theorem bivConstMatrix_transpose (M : Matrix m n R) :
    bivConstMatrix Mᵀ = (bivConstMatrix M)ᵀ := rfl

/-- Entrywise evaluation of a bivariate polynomial matrix `P` at `z : R × R`. -/
noncomputable def bivEvalMatrix (P : Matrix m n (MvPolynomial (Fin 2) R)) (z : R × R) :
    Matrix m n R :=
  P.map (fun p ↦ bivEval p z)

/-- Definitional expansion of `MvPolynomial.bivEvalMatrix`. -/
theorem bivEvalMatrix_def (P : Matrix m n (MvPolynomial (Fin 2) R)) (z : R × R) :
    bivEvalMatrix P z = P.map (fun p ↦ bivEval p z) := rfl

@[simp, grind =] theorem bivEvalMatrix_apply (P : Matrix m n (MvPolynomial (Fin 2) R))
    (z : R × R) (i : m) (j : n) : bivEvalMatrix P z i j = bivEval (P i j) z := rfl

@[simp, grind =] theorem bivEvalMatrix_zero (z : R × R) :
    bivEvalMatrix (0 : Matrix m n (MvPolynomial (Fin 2) R)) z = 0 := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivEvalMatrix_one [DecidableEq m] (z : R × R) :
    bivEvalMatrix (1 : Matrix m m (MvPolynomial (Fin 2) R)) z = 1 :=
  Matrix.ext fun _ _ ↦ by
    rw [bivEvalMatrix_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

@[simp, grind =] theorem bivEvalMatrix_add (P Q : Matrix m n (MvPolynomial (Fin 2) R))
    (z : R × R) : bivEvalMatrix (P + Q) z = bivEvalMatrix P z + bivEvalMatrix Q z :=
  Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivEvalMatrix_mul [Fintype k] (P : Matrix m k (MvPolynomial (Fin 2) R))
    (Q : Matrix k n (MvPolynomial (Fin 2) R)) (z : R × R) :
    bivEvalMatrix (P * Q) z = bivEvalMatrix P z * bivEvalMatrix Q z :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]

@[simp, grind =] theorem bivEvalMatrix_smul (r : R) (P : Matrix m n (MvPolynomial (Fin 2) R))
    (z : R × R) : bivEvalMatrix (r • P) z = r • bivEvalMatrix P z := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivEvalMatrix_X_zero_smul (P : Matrix m n (MvPolynomial (Fin 2) R))
    (z : R × R) : bivEvalMatrix ((X 0 : MvPolynomial (Fin 2) R) • P) z = z.1 • bivEvalMatrix P z :=
  Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivEvalMatrix_X_one_smul (P : Matrix m n (MvPolynomial (Fin 2) R))
    (z : R × R) : bivEvalMatrix ((X 1 : MvPolynomial (Fin 2) R) • P) z = z.2 • bivEvalMatrix P z :=
  Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivEvalMatrix_transpose (P : Matrix m n (MvPolynomial (Fin 2) R))
    (z : R × R) : bivEvalMatrix Pᵀ z = (bivEvalMatrix P z)ᵀ := rfl

@[simp, grind =] theorem bivEvalMatrix_bivConstMatrix (M : Matrix m n R) (z : R × R) :
    bivEvalMatrix (bivConstMatrix M) z = M := Matrix.ext fun _ _ ↦ by simp

end PolyMatrixSemiring

section PolyMatrixRing

variable {R : Type*} [CommRing R] {m n : Type*}

@[simp, grind =] theorem bivConstMatrix_sub (M N : Matrix m n R) :
    bivConstMatrix (M - N) = bivConstMatrix M - bivConstMatrix N := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivConstMatrix_neg (M : Matrix m n R) :
    bivConstMatrix (-M) = -bivConstMatrix M := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivEvalMatrix_sub (P Q : Matrix m n (MvPolynomial (Fin 2) R))
    (z : R × R) : bivEvalMatrix (P - Q) z = bivEvalMatrix P z - bivEvalMatrix Q z :=
  Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem bivEvalMatrix_neg (P : Matrix m n (MvPolynomial (Fin 2) R))
    (z : R × R) : bivEvalMatrix (-P) z = -bivEvalMatrix P z := Matrix.ext fun _ _ ↦ by simp

end PolyMatrixRing

/-- Entrywise polynomial matrix evaluation `z ↦ bivEvalMatrix P z` is continuous on `R × R`. -/
@[fun_prop]
theorem continuous_bivEvalMatrix {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {m n : Type*}
    (P : Matrix m n (MvPolynomial (Fin 2) R)) :
    Continuous (bivEvalMatrix P) :=
  continuous_matrix fun i j ↦ continuous_bivEval (P i j)

/-! ### Part 2: Monomial Polynomials, Matrix Degree, and Canonical Monomial Vectors -/

section MonomialBasis

variable {R : Type*} [CommSemiring R]

/-- A bivariate polynomial `p` is *monomial of degree `n`* if there exists `k : Fin (n + 1)` such
that the coefficient of $X_0^{n-k} X_1^k$ is nonzero while all other coefficients of total degree
at least `n` vanish. -/
def IsBivMonomialOfDeg (p : MvPolynomial (Fin 2) R) (n : ℕ) : Prop :=
  ∃ k : Fin (n + 1), p.coeff (bivBideg (n - k.1) k.1) ≠ 0 ∧
    ∀ d : Fin 2 →₀ ℕ, d ≠ bivBideg (n - k.1) k.1 → n ≤ d 0 + d 1 → p.coeff d = 0

@[simp, grind =]
theorem isBivMonomialOfDeg_iff {p : MvPolynomial (Fin 2) R} {n : ℕ} :
    IsBivMonomialOfDeg p n ↔
      ∃ k : Fin (n + 1), p.coeff (bivBideg (n - k.1) k.1) ≠ 0 ∧
        ∀ d : Fin 2 →₀ ℕ, d ≠ bivBideg (n - k.1) k.1 → n ≤ d 0 + d 1 → p.coeff d = 0 :=
  Iff.rfl

/-- A bivariate polynomial `p` is *monic of bidegree `(a, b)`* if the coefficient of $X_0^a X_1^b$
equals `1` and every other monomial of total degree at least `a + b` has zero coefficient. -/
def IsBivMonicOfBideg (p : MvPolynomial (Fin 2) R) (a b : ℕ) : Prop :=
  p.coeff (bivBideg a b) = 1 ∧
    ∀ d : Fin 2 →₀ ℕ, d ≠ bivBideg a b → a + b ≤ d 0 + d 1 → p.coeff d = 0

@[simp, grind =]
theorem isBivMonicOfBideg_iff {p : MvPolynomial (Fin 2) R} {a b : ℕ} :
    IsBivMonicOfBideg p a b ↔
      p.coeff (bivBideg a b) = 1 ∧
        ∀ d : Fin 2 →₀ ℕ, d ≠ bivBideg a b → a + b ≤ d 0 + d 1 → p.coeff d = 0 :=
  Iff.rfl

/-- A bivariate polynomial `p` is *monic of total degree `n`* if it is monic of bidegree
`(n - k, k)` for some `k : Fin (n + 1)`. -/
def IsBivMonicOfDeg (p : MvPolynomial (Fin 2) R) (n : ℕ) : Prop :=
  ∃ k : Fin (n + 1), p.coeff (bivBideg (n - k.1) k.1) = 1 ∧
    ∀ d : Fin 2 →₀ ℕ, d ≠ bivBideg (n - k.1) k.1 → n ≤ d 0 + d 1 → p.coeff d = 0

@[simp, grind =]
theorem isBivMonicOfDeg_iff {p : MvPolynomial (Fin 2) R} {n : ℕ} :
    IsBivMonicOfDeg p n ↔
      ∃ k : Fin (n + 1), p.coeff (bivBideg (n - k.1) k.1) = 1 ∧
        ∀ d : Fin 2 →₀ ℕ, d ≠ bivBideg (n - k.1) k.1 → n ≤ d 0 + d 1 → p.coeff d = 0 :=
  Iff.rfl

/-- Equivalence between `MvPolynomial.IsBivMonicOfDeg` and existence of a bidegree `(n - k, k)`
satisfying `MvPolynomial.IsBivMonicOfBideg`. -/
theorem isBivMonicOfDeg_iff_exists_isBivMonicOfBideg {p : MvPolynomial (Fin 2) R} {n : ℕ} :
    IsBivMonicOfDeg p n ↔ ∃ k : Fin (n + 1), IsBivMonicOfBideg p (n - k.1) k.1 := by
  refine exists_congr fun k ↦ and_congr_right' <| forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]

/-- Maximum total degree of the entries of a finite bivariate polynomial matrix `A` (equal to `0`
when `m` or `n` is empty or all entries are constant). -/
noncomputable def matrixTotalDegree {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (MvPolynomial (Fin 2) R)) : ℕ :=
  Finset.univ.sup (fun ij : m × n ↦ (A ij.1 ij.2).totalDegree)

/-- Definitional expansion of `MvPolynomial.matrixTotalDegree`. -/
theorem matrixTotalDegree_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (MvPolynomial (Fin 2) R)) :
    matrixTotalDegree A = Finset.univ.sup (fun ij : m × n ↦ (A ij.1 ij.2).totalDegree) := rfl

/-- Every entry of `A` has total degree bounded by `matrixTotalDegree A`. -/
theorem totalDegree_le_matrixTotalDegree {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (MvPolynomial (Fin 2) R)) (i : m) (j : n) :
    (A i j).totalDegree ≤ matrixTotalDegree A :=
  Finset.le_sup (f := fun ij : m × n ↦ (A ij.1 ij.2).totalDegree) (Finset.mem_univ (i, j))

/-- The matrix total degree of `A` is at most `d` if and only if every entry has total degree at
most `d`. -/
theorem matrixTotalDegree_le_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n (MvPolynomial (Fin 2) R)} {d : ℕ} :
    matrixTotalDegree A ≤ d ↔ ∀ i j, (A i j).totalDegree ≤ d := by
  simp [matrixTotalDegree_def, Prod.forall]

@[simp]
theorem matrixTotalDegree_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixTotalDegree (0 : Matrix m n (MvPolynomial (Fin 2) R)) = 0 := by
  simp [matrixTotalDegree_def]

@[simp]
theorem matrixTotalDegree_bivConstMatrix {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n R) :
    matrixTotalDegree (bivConstMatrix M) = 0 := by
  rw [← Nat.le_zero, matrixTotalDegree_le_iff]
  intro i j; simp

variable (R) in
/-- The `n`-th canonical monomial column vector $\mathbb{X}_n \in \mathcal{M}_{(n+1) \times 1}(\Pi)$
with `k`-th entry $X_0^{n-k} X_1^k$. -/
noncomputable def bivMonomialVec (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R) :=
  Matrix.of (fun k _ ↦ X 0 ^ (n - k.1) * X 1 ^ k.1)

variable (R) in
/-- Definitional expansion of `MvPolynomial.bivMonomialVec`. -/
theorem bivMonomialVec_def (n : ℕ) :
    bivMonomialVec R n = Matrix.of (fun k _ ↦ X 0 ^ (n - k.1) * X 1 ^ k.1) := rfl

@[simp, grind =]
theorem bivMonomialVec_apply (n : ℕ) (k : Fin (n + 1)) (j : Fin 1) :
    bivMonomialVec R n k j = X 0 ^ (n - k.1) * X 1 ^ k.1 := rfl

/-- At degree `0`, the unique entry of `bivMonomialVec R 0` equals `1`. -/
theorem bivMonomialVec_zero_apply (k j : Fin 1) : bivMonomialVec R 0 k j = 1 := by
  rw [Fin.eq_zero k]; simp

/-- The `k`-th entry of `bivMonomialVec R n` is monic of bidegree `(n - k, k)`. -/
theorem isBivMonicOfBideg_bivMonomialVec (n : ℕ) (k : Fin (n + 1)) :
    IsBivMonicOfBideg (bivMonomialVec R n k 0) (n - k.1) k.1 := by
  rw [isBivMonicOfBideg_iff, bivMonomialVec_apply]
  refine ⟨by simp [coeff_X_zero_pow_mul_X_one_pow], fun d hd _ ↦ ?_⟩
  rw [coeff_X_zero_pow_mul_X_one_pow, ite_eq_right hd.symm]

variable (R) in
/-- Total degree of `bivMonomialVec R n` over a nontrivial commutative semiring equals `n`. -/
@[simp]
theorem matrixTotalDegree_bivMonomialVec [Nontrivial R] (n : ℕ) :
    matrixTotalDegree (bivMonomialVec R n) = n := by
  refine le_antisymm ?_ (by simpa using totalDegree_le_matrixTotalDegree (bivMonomialVec R n) 0 0)
  rw [matrixTotalDegree_le_iff]
  intro k _
  rw [bivMonomialVec_apply, totalDegree_X_zero_pow_mul_X_one_pow]
  omega

/-- The homogeneous degree-`m` coefficient column vector $c_m \in R^{(m+1) \times 1}$ of a bivariate
polynomial `p`, with `k`-th entry `[X_0^{m-k} X_1^k] p`. -/
noncomputable def bivCoeffVec (p : MvPolynomial (Fin 2) R) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin 1) R :=
  Matrix.of (fun k _ ↦ p.coeff (bivBideg (m - k.1) k.1))

/-- Definitional expansion of `MvPolynomial.bivCoeffVec`. -/
theorem bivCoeffVec_def (p : MvPolynomial (Fin 2) R) (m : ℕ) :
    bivCoeffVec p m = Matrix.of (fun k _ ↦ p.coeff (bivBideg (m - k.1) k.1)) := rfl

@[simp, grind =]
theorem bivCoeffVec_apply (p : MvPolynomial (Fin 2) R) (m : ℕ) (k : Fin (m + 1)) (j : Fin 1) :
    bivCoeffVec p m k j = p.coeff (bivBideg (m - k.1) k.1) := rfl

private lemma coeff_bivConstMatrix_transpose_mul_bivMonomialVec
    (m : ℕ) (v : Matrix (Fin (m + 1)) (Fin 1) R) (d : Fin 2 →₀ ℕ) :
    ((bivConstMatrix vᵀ * bivMonomialVec R m) 0 0).coeff d =
      if h : d 0 + d 1 = m then v ⟨d 1, by omega⟩ 0 else 0 := by
  rw [Matrix.mul_apply, coeff_sum]
  have hterm : ∀ k : Fin (m + 1),
      (bivConstMatrix vᵀ 0 k * bivMonomialVec R m k 0).coeff d =
        if bivBideg (m - k.1) k.1 = d then v k 0 else 0 := fun k ↦ by
    rw [bivConstMatrix_apply, Matrix.transpose_apply, bivMonomialVec_apply, coeff_C_mul,
      coeff_X_zero_pow_mul_X_one_pow, mul_boole]
  simp_rw [hterm]
  split_ifs with hm
  · let k₀ : Fin (m + 1) := ⟨d 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : bivBideg (m - k₀.1) k₀.1 = d := by
        rw [eq_bivBideg d, bivBideg_inj]; exact ⟨by dsimp [k₀]; omega, rfl⟩
      rw [ite_eq_left hk₀]
    · intro k _ hk
      refine ite_eq_right fun hbd ↦ hk (Fin.ext ?_)
      simpa using DFunLike.congr_fun hbd 1
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hbd ↦ hm ?_
    have h0 : m - k.1 = d 0 := by simpa using DFunLike.congr_fun hbd 0
    have h1 : k.1 = d 1 := by simpa using DFunLike.congr_fun hbd 1
    have hkle : k.1 ≤ m := Nat.le_of_lt_succ k.2
    omega

/-- Canonical vector basis expansion: every bivariate polynomial `p` of total degree at most `n`
equals $\sum_{m=0}^n c_m^{\top} \mathbb{X}_m$, where $c_m$ is `bivCoeffVec p m`. -/
theorem eq_sum_bivCoeffVec_mul_bivMonomialVec
    {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.totalDegree ≤ n) :
    p = ∑ m ∈ Finset.range (n + 1),
      (bivConstMatrix (bivCoeffVec p m)ᵀ * bivMonomialVec R m) 0 0 := by
  ext d
  rw [coeff_sum]
  simp_rw [coeff_bivConstMatrix_transpose_mul_bivMonomialVec]
  by_cases hd : d 0 + d 1 ≤ n
  · rw [Finset.sum_eq_single (d 0 + d 1)]
    · rw [dite_eq_left rfl, bivCoeffVec_apply, Nat.add_sub_cancel (d 0) (d 1), ← eq_bivBideg d]
    · intro m _ hm; exact dite_eq_right hm.symm
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [Finset.sum_eq_zero]
    · exact biv_coeff_eq_zero_of_totalDegree_lt (by omega)
    · intro m hm; rw [Finset.mem_range] at hm; exact dite_eq_right (by omega)

/-- Uniqueness of homogeneous coefficient vectors: if $p = \sum_{m=0}^n c_m^{\top} \mathbb{X}_m$,
then `c m = bivCoeffVec p m` for every `m ≤ n`. -/
theorem eq_bivCoeffVec_of_eq_sum_mul_bivMonomialVec
    {p : MvPolynomial (Fin 2) R} {n : ℕ} {c : (m : ℕ) → Matrix (Fin (m + 1)) (Fin 1) R}
    (hp : p = ∑ m ∈ Finset.range (n + 1),
      (bivConstMatrix (c m)ᵀ * bivMonomialVec R m) 0 0) :
    ∀ m ≤ n, c m = bivCoeffVec p m := by
  intro m hm
  ext k j
  rw [Fin.eq_zero j, bivCoeffVec_apply, hp, coeff_sum]
  simp_rw [coeff_bivConstMatrix_transpose_mul_bivMonomialVec]
  rw [Finset.sum_eq_single m]
  · have hsum : (bivBideg (m - k.1) k.1) 0 + (bivBideg (m - k.1) k.1) 1 = m := by
      rw [bivBideg_zero, bivBideg_one]; exact Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
    rw [dite_eq_left hsum]
    rfl
  · intro m' _ hm'
    refine dite_eq_right ?_
    rw [bivBideg_zero, bivBideg_one, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]
    exact hm'.symm
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Existence and uniqueness of the canonical monomial vector expansion
$p = \sum_{m=0}^n c_m^{\top} \mathbb{X}_m$ for any bivariate polynomial `p` of total degree at
most `n` (normalizing `c m = 0` for `m > n`). -/
theorem existsUnique_eq_sum_mul_bivMonomialVec
    {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.totalDegree ≤ n) :
    ∃! c : (m : ℕ) → Matrix (Fin (m + 1)) (Fin 1) R,
      (∀ m > n, c m = 0) ∧
        p = ∑ m ∈ Finset.range (n + 1),
          (bivConstMatrix (c m)ᵀ * bivMonomialVec R m) 0 0 := by
  have hvanish : ∀ m > n, bivCoeffVec p m = 0 := fun m hm ↦ Matrix.ext fun k j ↦ by
    rw [bivCoeffVec_apply, Matrix.zero_apply]
    refine biv_coeff_eq_zero_of_totalDegree_lt ?_
    rw [bivBideg_zero, bivBideg_one, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]
    omega
  refine ⟨bivCoeffVec p, ⟨hvanish, eq_sum_bivCoeffVec_mul_bivMonomialVec hp⟩, ?_⟩
  rintro c ⟨hc_gt, hc_sum⟩
  funext m
  by_cases hm : m ≤ n
  · exact eq_bivCoeffVec_of_eq_sum_mul_bivMonomialVec hc_sum m hm
  · rw [hc_gt m (by omega), hvanish m (by omega)]

/-- Linear independence of the entries of `bivMonomialVec R n`: if $v^{\top} \mathbb{X}_n = 0$,
then $v = 0$. -/
theorem eq_zero_of_bivConstMatrix_transpose_mul_bivMonomialVec_eq_zero
    {n : ℕ} {v : Matrix (Fin (n + 1)) (Fin 1) R}
    (hv : (bivConstMatrix vᵀ * bivMonomialVec R n) 0 0 = 0) : v = 0 := by
  ext k j
  rw [Fin.eq_zero j, Matrix.zero_apply]
  have hc := congr_arg (fun q : MvPolynomial (Fin 2) R ↦ q.coeff (bivBideg (n - k.1) k.1)) hv
  rw [coeff_bivConstMatrix_transpose_mul_bivMonomialVec] at hc
  have hsum : (bivBideg (n - k.1) k.1) 0 + (bivBideg (n - k.1) k.1) 1 = n := by
    rw [bivBideg_zero, bivBideg_one]; exact Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
  rw [dite_eq_left hsum] at hc
  simpa using hc

end MonomialBasis

/-! ### Part 3: Coordinate Shift Matrices and Fundamental Shift Identities -/

section ShiftSemiring

variable (R : Type*) [Semiring R]

/-- First coordinate shift matrix $L_{n, 1} = [I_{n+1} \mid 0]$ in
$\mathcal{M}_{(n+1) \times (n+2)}(R)$ with entries $(L_{n, 1})_{j, k} = \delta_{j, k}$. -/
def bivShift₁ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
  Matrix.of (fun j k ↦ if j.1 = k.1 then 1 else 0)

/-- Definitional expansion of `MvPolynomial.bivShift₁`. -/
theorem bivShift₁_def (n : ℕ) :
    bivShift₁ R n = Matrix.of (fun j k ↦ if j.1 = k.1 then 1 else 0) := rfl

/-- Second coordinate shift matrix $L_{n, 2} = [0 \mid I_{n+1}]$ in
$\mathcal{M}_{(n+1) \times (n+2)}(R)$ with entries $(L_{n, 2})_{j, k} = \delta_{j + 1, k}$. -/
def bivShift₂ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
  Matrix.of (fun j k ↦ if j.1 + 1 = k.1 then 1 else 0)

/-- Definitional expansion of `MvPolynomial.bivShift₂`. -/
theorem bivShift₂_def (n : ℕ) :
    bivShift₂ R n = Matrix.of (fun j k ↦ if j.1 + 1 = k.1 then 1 else 0) := rfl

/-- Coordinate shift matrix family `bivShift R n i` indexed by `i : Fin 2`, equal to `bivShift₁` at
`i = 0` and `bivShift₂` at `i = 1`. -/
def bivShift (n : ℕ) (i : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
  if i = 0 then bivShift₁ R n else bivShift₂ R n

/-- Definitional expansion of `MvPolynomial.bivShift`. -/
theorem bivShift_def (n : ℕ) (i : Fin 2) :
    bivShift R n i = if i = 0 then bivShift₁ R n else bivShift₂ R n := rfl

@[simp, grind =] theorem bivShift_zero (n : ℕ) : bivShift R n 0 = bivShift₁ R n := rfl

@[simp, grind =] theorem bivShift_one (n : ℕ) : bivShift R n 1 = bivShift₂ R n := rfl

/-- Sum of the two coordinate shift matrices $L_{n, 1} + L_{n, 2}$. -/
def bivShiftSum (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
  bivShift₁ R n + bivShift₂ R n

/-- Definitional expansion of `MvPolynomial.bivShiftSum`. -/
theorem bivShiftSum_def (n : ℕ) : bivShiftSum R n = bivShift₁ R n + bivShift₂ R n := rfl

variable {R}

@[simp, grind =]
theorem bivShift₁_apply (n : ℕ) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    bivShift₁ R n j k = if j.1 = k.1 then 1 else 0 := rfl

@[simp, grind =]
theorem bivShift₂_apply (n : ℕ) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    bivShift₂ R n j k = if j.1 + 1 = k.1 then 1 else 0 := rfl

@[simp, grind =]
theorem bivShift_apply (n : ℕ) (i : Fin 2) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    bivShift R n i j k =
      if i = 0 then (if j.1 = k.1 then 1 else 0) else (if j.1 + 1 = k.1 then 1 else 0) := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem bivShiftSum_apply (n : ℕ) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    bivShiftSum R n j k =
      (if j.1 = k.1 then 1 else 0) + (if j.1 + 1 = k.1 then 1 else 0) := rfl

variable (R)

/-- Right-orthogonality of the first coordinate shift matrix:
$L_{n, 1} L_{n, 1}^{\top} = I_{n+1}$. -/
@[simp]
theorem bivShift₁_mul_transpose (n : ℕ) : bivShift₁ R n * (bivShift₁ R n)ᵀ = 1 := by
  ext j r
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hjr : j = r
  · subst hjr
    rw [ite_eq_left rfl, Finset.sum_eq_single j.castSucc]
    · simp [Fin.val_castSucc]
    · intro k _ hk; simp [show j.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
    · intro hj; exact absurd (Finset.mem_univ j.castSucc) hj
  · rw [ite_eq_right hjr]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [bivShift₁_apply, Matrix.transpose_apply]
    by_cases hjk : j.1 = k.1
    · simp [hjk, show r.1 ≠ k.1 from fun hr ↦ hjr (Fin.ext (hjk.trans hr.symm))]
    · simp [hjk]

/-- Right-orthogonality of the second coordinate shift matrix:
$L_{n, 2} L_{n, 2}^{\top} = I_{n+1}$. -/
@[simp]
theorem bivShift₂_mul_transpose (n : ℕ) : bivShift₂ R n * (bivShift₂ R n)ᵀ = 1 := by
  ext j r
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hjr : j = r
  · subst hjr
    rw [ite_eq_left rfl, Finset.sum_eq_single j.succ]
    · simp [Fin.val_succ]
    · intro k _ hk; simp [show j.1 + 1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
    · intro hj; exact absurd (Finset.mem_univ j.succ) hj
  · rw [ite_eq_right hjr]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [bivShift₂_apply, Matrix.transpose_apply]
    by_cases hjk : j.1 + 1 = k.1
    · have hrk : r.1 + 1 ≠ k.1 := fun hr ↦ hjr (Fin.ext (Nat.add_right_cancel (hjk.trans hr.symm)))
      simp [hjk, hrk]
    · simp [hjk]

/-- Right-orthogonality $L_{n, i} L_{n, i}^{\top} = I_{n+1}$ for `i : Fin 2`. -/
@[simp]
theorem bivShift_mul_transpose (n : ℕ) (i : Fin 2) :
    bivShift R n i * (bivShift R n i)ᵀ = 1 := by
  fin_cases i <;> simp

/-- Rectangular shift commutativity:
$L_{n, 1} L_{n+1, 2} = L_{n, 2} L_{n+1, 1} \in \mathcal{M}_{(n+1) \times (n+3)}(R)$. -/
theorem bivShift₁_mul_bivShift₂ (n : ℕ) :
    bivShift₁ R n * bivShift₂ R (n + 1) = bivShift₂ R n * bivShift₁ R (n + 1) := by
  ext j s
  simp only [Matrix.mul_apply, bivShift₁_apply, bivShift₂_apply]
  have h₁ : (∑ k : Fin (n + 2),
      (if j.1 = k.1 then (1 : R) else 0) * (if k.1 + 1 = s.1 then 1 else 0)) =
      if j.1 + 1 = s.1 then 1 else 0 := by
    rw [Finset.sum_eq_single j.castSucc]
    · simp [Fin.val_castSucc]
    · intro k _ hk; simp [show j.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
    · intro hj; exact absurd (Finset.mem_univ j.castSucc) hj
  have h₂ : (∑ k : Fin (n + 2),
      (if j.1 + 1 = k.1 then (1 : R) else 0) * (if k.1 = s.1 then 1 else 0)) =
      if j.1 + 1 = s.1 then 1 else 0 := by
    rw [Finset.sum_eq_single j.succ]
    · simp [Fin.val_succ]
    · intro k _ hk; simp [show j.1 + 1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
    · intro hj; exact absurd (Finset.mem_univ j.succ) hj
  rw [h₁, h₂]

end ShiftSemiring

section ShiftCommSemiring

variable (R : Type*) [CommSemiring R]

/-- First coordinate shift identity: $L_{n, 1} \mathbb{X}_{n+1} = X_0 \mathbb{X}_n$. -/
theorem bivConstMatrix_bivShift₁_mul_bivMonomialVec (n : ℕ) :
    bivConstMatrix (bivShift₁ R n) * bivMonomialVec R (n + 1) =
      (X 0 : MvPolynomial (Fin 2) R) • bivMonomialVec R n := by
  refine Matrix.ext fun j l ↦ ?_
  rw [Fin.eq_zero l, Matrix.mul_apply, Matrix.smul_apply, bivMonomialVec_apply, smul_eq_mul,
    Finset.sum_eq_single j.castSucc]
  · simp only [bivConstMatrix_apply, bivShift₁_apply, Fin.val_castSucc, ↓reduceIte, map_one,
      one_mul, bivMonomialVec_apply, Nat.succ_sub (Nat.le_of_lt_succ j.2), pow_succ', mul_assoc]
  · intro k _ hk
    simp [bivConstMatrix_apply, bivShift₁_apply, show j.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
  · intro hj; exact absurd (Finset.mem_univ j.castSucc) hj

/-- Second coordinate shift identity: $L_{n, 2} \mathbb{X}_{n+1} = X_1 \mathbb{X}_n$. -/
theorem bivConstMatrix_bivShift₂_mul_bivMonomialVec (n : ℕ) :
    bivConstMatrix (bivShift₂ R n) * bivMonomialVec R (n + 1) =
      (X 1 : MvPolynomial (Fin 2) R) • bivMonomialVec R n := by
  refine Matrix.ext fun j l ↦ ?_
  rw [Fin.eq_zero l, Matrix.mul_apply, Matrix.smul_apply, bivMonomialVec_apply, smul_eq_mul,
    Finset.sum_eq_single j.succ]
  · simp only [bivConstMatrix_apply, bivShift₂_apply, Fin.val_succ, ↓reduceIte, map_one, one_mul,
      bivMonomialVec_apply, Nat.succ_sub_succ_eq_sub, pow_succ', ← mul_assoc]
    rw [mul_comm (X 0 ^ (n - j.1)) (X 1)]
  · intro k _ hk
    simp [bivConstMatrix_apply, bivShift₂_apply,
      show j.1 + 1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
  · intro hj; exact absurd (Finset.mem_univ j.succ) hj

/-- Indexed coordinate shift identity: $L_{n, i} \mathbb{X}_{n+1} = X_i \mathbb{X}_n$ for
`i : Fin 2`. -/
theorem bivConstMatrix_bivShift_mul_bivMonomialVec (n : ℕ) (i : Fin 2) :
    bivConstMatrix (bivShift R n i) * bivMonomialVec R (n + 1) =
      (X i : MvPolynomial (Fin 2) R) • bivMonomialVec R n := by
  fin_cases i
  · exact bivConstMatrix_bivShift₁_mul_bivMonomialVec R n
  · exact bivConstMatrix_bivShift₂_mul_bivMonomialVec R n

/-- Summed coordinate shift identity:
$(L_{n, 1} + L_{n, 2}) \mathbb{X}_{n+1} = (X_0 + X_1) \mathbb{X}_n$. -/
theorem bivConstMatrix_bivShiftSum_mul_bivMonomialVec (n : ℕ) :
    bivConstMatrix (bivShiftSum R n) * bivMonomialVec R (n + 1) =
      (X 0 + X 1 : MvPolynomial (Fin 2) R) • bivMonomialVec R n := by
  rw [bivShiftSum_def, bivConstMatrix_add, Matrix.add_mul,
    bivConstMatrix_bivShift₁_mul_bivMonomialVec,
    bivConstMatrix_bivShift₂_mul_bivMonomialVec, add_smul]

end ShiftCommSemiring

section ShiftRank

private lemma rank_eq_of_mul_eq_one {K ι : Type*} [Field K] [Fintype ι] {m : ℕ}
    {A : Matrix (Fin m) ι K} {B : Matrix ι (Fin m) K} (h : A * B = 1) :
    A.rank = m := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.rank]
    exact (LinearMap.range A.mulVecLin).finrank_le.trans_eq (Module.finrank_fin_fun K)
  · calc
      m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ = (1 : Matrix (Fin m) (Fin m) K).rank := Matrix.rank_one.symm
      _ = (A * B).rank := by rw [h]
      _ ≤ A.rank := Matrix.rank_mul_le_left A B

/-- Over any field `K`, `bivShift₁ K n` has full row rank `n + 1`. -/
theorem rank_bivShift₁ (K : Type*) [Field K] (n : ℕ) :
    (bivShift₁ K n).rank = n + 1 :=
  rank_eq_of_mul_eq_one (bivShift₁_mul_transpose K n)

/-- Over any field `K`, `bivShift₂ K n` has full row rank `n + 1`. -/
theorem rank_bivShift₂ (K : Type*) [Field K] (n : ℕ) :
    (bivShift₂ K n).rank = n + 1 :=
  rank_eq_of_mul_eq_one (bivShift₂_mul_transpose K n)

/-- Over any field `K`, `bivShift K n i` has full row rank `n + 1` for `i : Fin 2`. -/
theorem rank_bivShift (K : Type*) [Field K] (n : ℕ) (i : Fin 2) :
    (bivShift K n i).rank = n + 1 :=
  rank_eq_of_mul_eq_one (bivShift_mul_transpose K n i)

/-- Over any field `K`, the horizontal block matrix $[L_{n, 1}^{\top} \;\; L_{n, 2}^{\top}]$ has
full row rank `n + 2`. -/
theorem rank_fromCols_bivShift_transpose (K : Type*) [Field K] (n : ℕ) :
    (Matrix.fromCols (bivShift₁ K n)ᵀ (bivShift₂ K n)ᵀ).rank = n + 2 := by
  let colIdx : Fin (n + 2) → Fin (n + 1) ⊕ Fin (n + 1) := fun k ↦
    if hk : k.1 < n + 1 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨n, Nat.lt_succ_self n⟩
  let B : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 2)) K :=
    Matrix.of (fun u k ↦ if u = colIdx k then 1 else 0)
  refine rank_eq_of_mul_eq_one (B := B) (Matrix.ext fun r k ↦ ?_)
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (colIdx k)]
  · simp only [B, Matrix.of_apply, ↓reduceIte, mul_one]
    dsimp only [colIdx]
    by_cases hk : k.1 < n + 1
    · rw [dite_eq_left hk, Matrix.fromCols_apply_inl, Matrix.transpose_apply, bivShift₁_apply]
      by_cases hrk : r = k
      · subst hrk; simp
      · rw [ite_eq_right (fun h ↦ hrk (Fin.ext h.symm)), ite_eq_right hrk]
    · rw [dite_eq_right hk, Matrix.fromCols_apply_inr, Matrix.transpose_apply, bivShift₂_apply]
      have hk_eq : k.1 = n + 1 := by omega
      by_cases hrk : r = k
      · subst hrk; simp [hk_eq]
      · rw [ite_eq_right (fun h ↦ hrk (Fin.ext (h.symm.trans hk_eq.symm))), ite_eq_right hrk]
  · intro u _ hu; simp [B, hu]
  · intro hk; exact absurd (Finset.mem_univ (colIdx k)) hk

end ShiftRank

/-! ### Part 4: Bivariate Polynomial Systems and Monic Normalization -/

section DegreeBlockSemiring

variable {R : Type*} [CommSemiring R]

/-- The homogeneous degree-`m` coefficient matrix block $G_m \in \mathcal{M}_{r \times (m+1)}(R)$
of a bivariate polynomial column vector `Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)`. -/
noncomputable def bivDegreeBlock {r : Type*}
    (Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)) (m : ℕ) : Matrix r (Fin (m + 1)) R :=
  Matrix.of (fun i k ↦ (Q i 0).coeff (bivBideg (m - k.1) k.1))

/-- Definitional expansion of `MvPolynomial.bivDegreeBlock`. -/
theorem bivDegreeBlock_def {r : Type*}
    (Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)) (m : ℕ) :
    bivDegreeBlock Q m = Matrix.of (fun i k ↦ (Q i 0).coeff (bivBideg (m - k.1) k.1)) := rfl

@[simp, grind =]
theorem bivDegreeBlock_apply {r : Type*}
    (Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)) (m : ℕ) (i : r) (k : Fin (m + 1)) :
    bivDegreeBlock Q m i k = (Q i 0).coeff (bivBideg (m - k.1) k.1) := rfl

@[simp]
theorem bivDegreeBlock_zero {r : Type*} (m : ℕ) :
    bivDegreeBlock (0 : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)) m = 0 :=
  Matrix.ext fun _ _ ↦ by simp

@[simp]
theorem bivDegreeBlock_add {r : Type*}
    (Q₁ Q₂ : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)) (m : ℕ) :
    bivDegreeBlock (Q₁ + Q₂) m = bivDegreeBlock Q₁ m + bivDegreeBlock Q₂ m :=
  Matrix.ext fun _ _ ↦ by simp

@[simp]
theorem bivDegreeBlock_bivConstMatrix_mul {s r : Type*} [Fintype r] (A : Matrix s r R)
    (Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)) (m : ℕ) :
    bivDegreeBlock (bivConstMatrix A * Q) m = A * bivDegreeBlock Q m :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]

private lemma bivDegreeBlock_sum {ι r : Type*} (s : Finset ι)
    (f : ι → Matrix r (Fin 1) (MvPolynomial (Fin 2) R)) (m : ℕ) :
    bivDegreeBlock (∑ a ∈ s, f a) m = ∑ a ∈ s, bivDegreeBlock (f a) m :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.sum_apply]

private lemma bivDegreeBlock_eq_zero_of_lt {r : Type*}
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)} {n d : ℕ}
    (hQ : ∀ i, (Q i 0).totalDegree ≤ n) (hnd : n < d) :
    bivDegreeBlock Q d = 0 :=
  Matrix.ext fun i k ↦ by
    rw [bivDegreeBlock_apply, Matrix.zero_apply]
    refine biv_coeff_eq_zero_of_totalDegree_lt ?_
    rw [bivBideg_zero, bivBideg_one, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]
    exact (hQ i).trans_lt hnd

private lemma totalDegree_bivMonomialVec_entry_le (m : ℕ) (k : Fin (m + 1)) :
    (bivMonomialVec R m k 0).totalDegree ≤ m := by
  rw [bivMonomialVec_apply, ← monomial_bivBideg_one]
  refine (totalDegree_monomial_le _ _).trans ?_
  change (bivBideg (m - k.1) k.1).sum (fun _ e ↦ e) ≤ m
  rw [sum_bivBideg]
  omega

private lemma totalDegree_bivConstMatrix_mul_le {s r : Type*} [Fintype r] (A : Matrix s r R)
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)} {n : ℕ}
    (hQ : ∀ j, (Q j 0).totalDegree ≤ n) (i : s) :
    ((bivConstMatrix A * Q) i 0).totalDegree ≤ n := by
  rw [Matrix.mul_apply]
  refine totalDegree_finsetSum_le fun j _ ↦ ?_
  rw [bivConstMatrix_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact hQ j

private lemma totalDegree_sum_bivConstMatrix_mul_bivMonomialVec_le {r : Type*}
    (G : (m : ℕ) → Matrix r (Fin (m + 1)) R) (n : ℕ) (i : r) :
    ((∑ m ∈ Finset.range (n + 1), bivConstMatrix (G m) * bivMonomialVec R m) i 0).totalDegree ≤
      n := by
  rw [Matrix.sum_apply]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  exact (totalDegree_bivConstMatrix_mul_le (G m)
    (totalDegree_bivMonomialVec_entry_le m) i).trans (by omega)

/-- Canonical homogeneous block expansion $Q = \sum_{m=0}^n G_m \mathbb{X}_m$ of any polynomial
column vector `Q` whose entries have total degree at most `n`. -/
theorem eq_sum_bivDegreeBlock_mul_bivMonomialVec {r : Type*}
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)} {n : ℕ}
    (hQ : ∀ i, (Q i 0).totalDegree ≤ n) :
    Q = ∑ m ∈ Finset.range (n + 1), bivConstMatrix (bivDegreeBlock Q m) * bivMonomialVec R m := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Fin.eq_zero j, Matrix.sum_apply]
  refine (eq_sum_bivCoeffVec_mul_bivMonomialVec (hQ i)).trans
    (Finset.sum_congr rfl fun m _ ↦ ?_)
  simp [Matrix.mul_apply]

/-- Uniqueness of homogeneous matrix blocks: if $Q = \sum_{m=0}^n G_m \mathbb{X}_m$, then
`G m = bivDegreeBlock Q m` for every `m ≤ n`. -/
theorem eq_bivDegreeBlock_of_eq_sum_mul_bivMonomialVec {r : Type*}
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)} {n : ℕ}
    {G : (m : ℕ) → Matrix r (Fin (m + 1)) R}
    (hQ : Q = ∑ m ∈ Finset.range (n + 1), bivConstMatrix (G m) * bivMonomialVec R m) :
    ∀ m ≤ n, G m = bivDegreeBlock Q m := by
  intro m hm
  ext i k
  let c : (m' : ℕ) → Matrix (Fin (m' + 1)) (Fin 1) R :=
    fun m' ↦ Matrix.of (fun k' _ ↦ G m' i k')
  have hQi : Q i 0 = ∑ m' ∈ Finset.range (n + 1),
      (bivConstMatrix (c m')ᵀ * bivMonomialVec R m') 0 0 := by
    have h0 := congr_arg (fun M ↦ M i 0) hQ
    rw [Matrix.sum_apply] at h0
    exact h0.trans (Finset.sum_congr rfl fun m' _ ↦ by simp [c, Matrix.mul_apply])
  simpa [c] using congr_arg (fun v ↦ v k 0)
    (eq_bivCoeffVec_of_eq_sum_mul_bivMonomialVec hQi m hm)

/-- The matrix leading coefficient $G_n^n \in \mathcal{M}_{n+1}(R)$ of the `n`-th polynomial
column vector `P n` in a sequence `P`. -/
noncomputable def bivLeadingMatrix
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  bivDegreeBlock (P n) n

/-- Definitional expansion of `MvPolynomial.bivLeadingMatrix`. -/
theorem bivLeadingMatrix_def
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)) (n : ℕ) :
    bivLeadingMatrix P n = bivDegreeBlock (P n) n := rfl

@[simp, grind =]
theorem bivLeadingMatrix_apply
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R))
    (n : ℕ) (i k : Fin (n + 1)) :
    bivLeadingMatrix P n i k = (P n i 0).coeff (bivBideg (n - k.1) k.1) := rfl

end DegreeBlockSemiring

section BivPolySystem

variable {R : Type*} [CommRing R]

@[simp]
theorem bivDegreeBlock_sub {r : Type*}
    (Q₁ Q₂ : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)) (m : ℕ) :
    bivDegreeBlock (Q₁ - Q₂) m = bivDegreeBlock Q₁ m - bivDegreeBlock Q₂ m :=
  Matrix.ext fun _ _ ↦ by simp

/-- A sequence `P` of polynomial column vectors `P n : Matrix (Fin (n + 1)) (Fin 1) ...` is a
*bivariate polynomial system* over `R` if each `P n` has entries of total degree at most `n` and
its leading coefficient matrix `bivLeadingMatrix P n` has unit determinant in `R`. -/
def IsBivPolySystem
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)) : Prop :=
  (∀ n i, (P n i 0).totalDegree ≤ n) ∧ ∀ n, IsUnit (bivLeadingMatrix P n).det

/-- Unfolding characterization of `MvPolynomial.IsBivPolySystem`. -/
@[grind =]
theorem isBivPolySystem_iff
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)} :
    IsBivPolySystem P ↔
      (∀ n i, (P n i 0).totalDegree ≤ n) ∧ ∀ n, IsUnit (bivLeadingMatrix P n).det :=
  Iff.rfl

/-- Equivalence between `MvPolynomial.IsBivPolySystem` and existence of constant coefficient
matrices $G_m^n \in \mathcal{M}_{(n+1) \times (m+1)}(R)$ with invertible leading block $G_n^n$
expanding $\mathbb{P}_n = \sum_{m=0}^n G_m^n \mathbb{X}_m$. -/
theorem isBivPolySystem_iff_exists_matrix
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)} :
    IsBivPolySystem P ↔
      ∃ G : (n m : ℕ) → Matrix (Fin (n + 1)) (Fin (m + 1)) R,
        (∀ n, IsUnit (G n n).det) ∧
          ∀ n, P n = ∑ m ∈ Finset.range (n + 1), bivConstMatrix (G n m) * bivMonomialVec R m := by
  constructor
  · rintro ⟨hdeg, hunit⟩
    exact ⟨fun n m ↦ bivDegreeBlock (P n) m, hunit,
      fun n ↦ eq_sum_bivDegreeBlock_mul_bivMonomialVec (hdeg n)⟩
  · rintro ⟨G, hunit, hsum⟩
    refine ⟨fun n i ↦ ?_, fun n ↦ ?_⟩
    · rw [hsum n]
      exact totalDegree_sum_bivConstMatrix_mul_bivMonomialVec_le (G n) n i
    · rw [bivLeadingMatrix_def, ← eq_bivDegreeBlock_of_eq_sum_mul_bivMonomialVec (hsum n) n le_rfl]
      exact hunit n

/-- A sequence `P` of polynomial column vectors is a *monic bivariate polynomial system* if each
`P n` has entries of total degree at most `n` and `bivLeadingMatrix P n = 1` for every `n`. -/
def IsMonicBivPolySystem
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)) : Prop :=
  (∀ n i, (P n i 0).totalDegree ≤ n) ∧ ∀ n, bivLeadingMatrix P n = 1

/-- Unfolding characterization of `MvPolynomial.IsMonicBivPolySystem`. -/
@[grind =]
theorem isMonicBivPolySystem_iff
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)} :
    IsMonicBivPolySystem P ↔
      (∀ n i, (P n i 0).totalDegree ≤ n) ∧ ∀ n, bivLeadingMatrix P n = 1 :=
  Iff.rfl

/-- Every monic bivariate polynomial system is a bivariate polynomial system. -/
theorem IsMonicBivPolySystem.isBivPolySystem
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsMonicBivPolySystem P) : IsBivPolySystem P :=
  ⟨hP.1, fun n ↦ by rw [hP.2 n, Matrix.det_one]; exact isUnit_one⟩

/-- Canonical monic decomposition
$\mathbb{P}_n = \mathbb{X}_n + \sum_{m=0}^{n-1} G_m^n \mathbb{X}_m$ for a monic bivariate
polynomial system. -/
theorem IsMonicBivPolySystem.eq_bivMonomialVec_add_sum
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsMonicBivPolySystem P) (n : ℕ) :
    P n = bivMonomialVec R n +
      ∑ m ∈ Finset.range n, bivConstMatrix (bivDegreeBlock (P n) m) * bivMonomialVec R m := by
  have hsum := eq_sum_bivDegreeBlock_mul_bivMonomialVec (hP.1 n)
  have hlead : bivDegreeBlock (P n) n = 1 := hP.2 n
  rw [Finset.sum_range_succ, hlead, bivConstMatrix_one, Matrix.one_mul] at hsum
  exact hsum.trans (add_comm _ _)

/-- Linear independence of block combinations in a bivariate polynomial system: if
$\sum_{m=0}^{N-1} M_m \mathbb{P}_m = 0$, then $M_m = 0$ for all $m < N$. -/
theorem IsBivPolySystem.eq_zero_of_sum_mul_eq_zero
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsBivPolySystem P) {r : Type*} {N : ℕ}
    {M : (m : ℕ) → Matrix r (Fin (m + 1)) R}
    (hsum : ∑ m ∈ Finset.range N, bivConstMatrix (M m) * P m = 0) :
    ∀ m < N, M m = 0 := by
  induction N with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
  | succ N ih =>
    have htop : bivDegreeBlock
        (∑ m ∈ Finset.range (N + 1), bivConstMatrix (M m) * P m) N = 0 := by
      rw [hsum, bivDegreeBlock_zero]
    rw [Finset.sum_range_succ, bivDegreeBlock_add, bivDegreeBlock_sum,
      bivDegreeBlock_bivConstMatrix_mul, ← bivLeadingMatrix_def] at htop
    have hlow : ∑ x ∈ Finset.range N, bivDegreeBlock (bivConstMatrix (M x) * P x) N = 0 :=
      Finset.sum_eq_zero fun x hx ↦ bivDegreeBlock_eq_zero_of_lt
        (totalDegree_bivConstMatrix_mul_le (M x) (hP.1 x)) (Finset.mem_range.mp hx)
    rw [hlow, zero_add] at htop
    have hMN : M N = 0 := by
      calc
        M N = M N * (bivLeadingMatrix P N * (bivLeadingMatrix P N)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ (hP.2 N), Matrix.mul_one]
        _ = (M N * bivLeadingMatrix P N) * (bivLeadingMatrix P N)⁻¹ :=
          (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [htop, Matrix.zero_mul]
    rw [Finset.sum_range_succ, hMN, bivConstMatrix_zero, Matrix.zero_mul, add_zero] at hsum
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact ih hsum m hlt
    · exact hMN

/-- Uniqueness of vector expansions in a bivariate polynomial system: if
$\sum_{m=0}^{N-1} M_{1, m} \mathbb{P}_m = \sum_{m=0}^{N-1} M_{2, m} \mathbb{P}_m$, then
$M_{1, m} = M_{2, m}$ for all $m < N$. -/
theorem IsBivPolySystem.eq_of_sum_mul_eq
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsBivPolySystem P) {r : Type*} {N : ℕ}
    {M₁ M₂ : (m : ℕ) → Matrix r (Fin (m + 1)) R}
    (h : ∑ m ∈ Finset.range N, bivConstMatrix (M₁ m) * P m =
      ∑ m ∈ Finset.range N, bivConstMatrix (M₂ m) * P m) :
    ∀ m < N, M₁ m = M₂ m := by
  have hdiff : ∑ m ∈ Finset.range N, bivConstMatrix (M₁ m - M₂ m) * P m = 0 := by
    simp_rw [bivConstMatrix_sub, Matrix.sub_mul, Finset.sum_sub_distrib, h, sub_self]
  exact fun m hm ↦ sub_eq_zero.mp (hP.eq_zero_of_sum_mul_eq_zero hdiff m hm)

/-- Spanning property for polynomial column vectors: every column vector `Q` whose entries have
total degree at most `n` admits an expansion $Q = \sum_{m=0}^n M_m \mathbb{P}_m$. -/
theorem IsBivPolySystem.exists_vec_expansion
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsBivPolySystem P) {r : Type*}
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) R)} {n : ℕ}
    (hQ : ∀ j, (Q j 0).totalDegree ≤ n) :
    ∃ M : (m : ℕ) → Matrix r (Fin (m + 1)) R,
      Q = ∑ m ∈ Finset.range (n + 1), bivConstMatrix (M m) * P m := by
  induction n generalizing Q with
  | zero =>
    let M₀ : Matrix r (Fin 1) R := bivDegreeBlock Q 0 * (bivLeadingMatrix P 0)⁻¹
    refine ⟨fun m ↦ if h : m = 0 then h ▸ M₀ else 0, ?_⟩
    rw [Finset.sum_range_one]
    dsimp only
    rw [dite_eq_left rfl]
    have hdiff_deg : ∀ j, ((Q - bivConstMatrix M₀ * P 0) j 0).totalDegree ≤ 0 := fun j ↦ by
      rw [Matrix.sub_apply]
      exact (totalDegree_sub _ _).trans
        (max_le (hQ j) (totalDegree_bivConstMatrix_mul_le M₀ (hP.1 0) j))
    have hdiff_blk : bivDegreeBlock (Q - bivConstMatrix M₀ * P 0) 0 = 0 := by
      rw [bivDegreeBlock_sub, bivDegreeBlock_bivConstMatrix_mul, ← bivLeadingMatrix_def,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hP.2 0), Matrix.mul_one, sub_self]
    have hdiff_zero := eq_sum_bivDegreeBlock_mul_bivMonomialVec hdiff_deg
    rw [Finset.sum_range_one, hdiff_blk, bivConstMatrix_zero, Matrix.zero_mul] at hdiff_zero
    exact sub_eq_zero.mp hdiff_zero
  | succ n ih =>
    let Mtop : Matrix r (Fin (n + 2)) R :=
      bivDegreeBlock Q (n + 1) * (bivLeadingMatrix P (n + 1))⁻¹
    let Q' : Matrix r (Fin 1) (MvPolynomial (Fin 2) R) := Q - bivConstMatrix Mtop * P (n + 1)
    have hQ'_deg_succ : ∀ j, (Q' j 0).totalDegree ≤ n + 1 := fun j ↦ by
      dsimp only [Q']
      rw [Matrix.sub_apply]
      exact (totalDegree_sub _ _).trans
        (max_le (hQ j) (totalDegree_bivConstMatrix_mul_le Mtop (hP.1 (n + 1)) j))
    have hQ'_blk : bivDegreeBlock Q' (n + 1) = 0 := by
      dsimp only [Q', Mtop]
      rw [bivDegreeBlock_sub, bivDegreeBlock_bivConstMatrix_mul, ← bivLeadingMatrix_def,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hP.2 (n + 1)), Matrix.mul_one, sub_self]
    have hQ'_deg : ∀ j, (Q' j 0).totalDegree ≤ n := by
      have hQ'_sum := eq_sum_bivDegreeBlock_mul_bivMonomialVec hQ'_deg_succ
      rw [Finset.sum_range_succ, hQ'_blk, bivConstMatrix_zero, Matrix.zero_mul, add_zero] at hQ'_sum
      intro j
      rw [hQ'_sum]
      exact totalDegree_sum_bivConstMatrix_mul_bivMonomialVec_le (bivDegreeBlock Q') n j
    obtain ⟨M', hM'⟩ := ih hQ'_deg
    refine ⟨fun m ↦ if h : m = n + 1 then h ▸ Mtop else M' m, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [dite_eq_left rfl]
    have hlow : (∑ m ∈ Finset.range (n + 1),
        bivConstMatrix (if h : m = n + 1 then h ▸ Mtop else M' m) * P m) =
        ∑ m ∈ Finset.range (n + 1), bivConstMatrix (M' m) * P m :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_range] at hm; rw [dite_eq_right (by omega)]
    rw [hlow, ← hM']
    exact (sub_add_cancel Q (bivConstMatrix Mtop * P (n + 1))).symm

/-- Scalar basis property of a bivariate polynomial system: every bivariate polynomial `p` of total
degree at most `n` admits a unique expansion $p = \sum_{m=0}^n b_m^{\top} \mathbb{P}_m$ with
`b m = 0` for `m > n`. -/
theorem IsBivPolySystem.existsUnique_scalar_expansion
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsBivPolySystem P) {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.totalDegree ≤ n) :
    ∃! b : (m : ℕ) → Matrix (Fin (m + 1)) (Fin 1) R,
      (∀ m > n, b m = 0) ∧
        p = ∑ m ∈ Finset.range (n + 1), (bivConstMatrix (b m)ᵀ * P m) 0 0 := by
  let Q : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) R) := Matrix.of (fun _ _ ↦ p)
  obtain ⟨M, hM⟩ := hP.exists_vec_expansion (Q := Q) (fun _ ↦ hp)
  let b₀ : (m : ℕ) → Matrix (Fin (m + 1)) (Fin 1) R :=
    fun m ↦ if m ≤ n then (M m)ᵀ else 0
  have hb₀_gt : ∀ m > n, b₀ m = 0 := fun m hm ↦ ite_eq_right (by omega)
  have hb₀_sum : p = ∑ m ∈ Finset.range (n + 1), (bivConstMatrix (b₀ m)ᵀ * P m) 0 0 := by
    have h0 := congr_arg (fun A ↦ A 0 0) hM
    rw [Matrix.sum_apply] at h0
    refine h0.trans (Finset.sum_congr rfl fun m hm ↦ ?_)
    rw [Finset.mem_range] at hm
    simp [b₀, Nat.le_of_lt_succ hm]
  refine ⟨b₀, ⟨hb₀_gt, hb₀_sum⟩, ?_⟩
  rintro b ⟨hb_gt, hb_sum⟩
  have hmat : ∑ m ∈ Finset.range (n + 1), bivConstMatrix (b m)ᵀ * P m =
      ∑ m ∈ Finset.range (n + 1), bivConstMatrix (b₀ m)ᵀ * P m :=
    Matrix.ext fun i j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.sum_apply, Matrix.sum_apply, ← hb_sum, ← hb₀_sum]
  have heq := hP.eq_of_sum_mul_eq hmat
  funext m
  by_cases hm : m ≤ n
  · simpa only [Matrix.transpose_transpose] using
      congr_arg Matrix.transpose (heq m (Nat.lt_succ_of_le hm))
  · rw [hb_gt m (by omega), hb₀_gt m (by omega)]

/-- Nondegeneracy at degree `n`: for any nonzero constant column vector
`v : Matrix (Fin (n + 1)) (Fin 1) R`, the linear combination $v^{\top} \mathbb{P}_n$ is nonzero. -/
theorem IsBivPolySystem.transpose_mul_ne_zero_of_ne_zero
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsBivPolySystem P) {n : ℕ} {v : Matrix (Fin (n + 1)) (Fin 1) R}
    (hv : v ≠ 0) :
    (bivConstMatrix vᵀ * P n) 0 0 ≠ 0 := by
  intro h0
  apply hv
  have hmat : bivConstMatrix vᵀ * P n = 0 := Matrix.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]; exact h0
  have hblk := congr_arg (fun Q ↦ bivDegreeBlock Q n) hmat
  rw [bivDegreeBlock_bivConstMatrix_mul, bivDegreeBlock_zero, ← bivLeadingMatrix_def] at hblk
  have hvT : vᵀ = 0 := by
    calc
      vᵀ = vᵀ * (bivLeadingMatrix P n * (bivLeadingMatrix P n)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (hP.2 n), Matrix.mul_one]
      _ = (vᵀ * bivLeadingMatrix P n) * (bivLeadingMatrix P n)⁻¹ :=
        (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hblk, Matrix.zero_mul]
  simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
    congr_arg Matrix.transpose hvT

/-- Top-degree cancellation for a monic bivariate polynomial system: for every `n : ℕ`,
`i : Fin 2`, and row `j : Fin (n + 1)`, the entry $(X_i \mathbb{P}_n - L_{n, i} \mathbb{P}_{n+1})_j$
has total degree at most `n`. -/
theorem IsMonicBivPolySystem.totalDegree_X_smul_sub_bivShift_mul_le
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsMonicBivPolySystem P) (n : ℕ) (i : Fin 2) (j : Fin (n + 1)) :
    (((X i : MvPolynomial (Fin 2) R) • P n -
      bivConstMatrix (bivShift R n i) * P (n + 1)) j 0).totalDegree ≤ n := by
  let Q₀ : Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R) :=
    ∑ m ∈ Finset.range n, bivConstMatrix (bivDegreeBlock (P n) m) * bivMonomialVec R m
  let Q₁ : Matrix (Fin (n + 2)) (Fin 1) (MvPolynomial (Fin 2) R) :=
    ∑ m ∈ Finset.range (n + 1),
      bivConstMatrix (bivDegreeBlock (P (n + 1)) m) * bivMonomialVec R m
  have hcancel : (X i : MvPolynomial (Fin 2) R) • P n -
      bivConstMatrix (bivShift R n i) * P (n + 1) =
      (X i : MvPolynomial (Fin 2) R) • Q₀ - bivConstMatrix (bivShift R n i) * Q₁ := by
    rw [hP.eq_bivMonomialVec_add_sum n, hP.eq_bivMonomialVec_add_sum (n + 1), smul_add,
      Matrix.mul_add, bivConstMatrix_bivShift_mul_bivMonomialVec]
    exact add_sub_add_left_eq_sub _ _ _
  rw [hcancel, Matrix.sub_apply]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]
    dsimp only [Q₀]
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    refine (totalDegree_mul _ _).trans ?_
    have hX : (X i : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := by
      rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)
    have hm_deg := totalDegree_bivConstMatrix_mul_le (bivDegreeBlock (P n) m)
      (totalDegree_bivMonomialVec_entry_le m) j
    omega
  · exact totalDegree_bivConstMatrix_mul_le (bivShift R n i)
      (totalDegree_sum_bivConstMatrix_mul_bivMonomialVec_le (bivDegreeBlock (P (n + 1))) n) j

/-- Monic normalization $\widehat{\mathbb{P}}_n = (G_n^n)^{-1} \mathbb{P}_n$ of a sequence of
bivariate polynomial column vectors. -/
noncomputable def bivMonicNormalize
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R) :=
  bivConstMatrix (bivLeadingMatrix P n)⁻¹ * P n

/-- Definitional expansion of `MvPolynomial.bivMonicNormalize`. -/
theorem bivMonicNormalize_def
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)) (n : ℕ) :
    bivMonicNormalize P n = bivConstMatrix (bivLeadingMatrix P n)⁻¹ * P n := rfl

/-- Left multiplication by `(bivLeadingMatrix P n)⁻¹` normalizes any bivariate polynomial system
into a monic bivariate polynomial system. -/
theorem IsBivPolySystem.isMonicBivPolySystem_bivMonicNormalize
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsBivPolySystem P) :
    IsMonicBivPolySystem (bivMonicNormalize P) := by
  refine ⟨fun n i ↦ totalDegree_bivConstMatrix_mul_le _ (hP.1 n) i, fun n ↦ ?_⟩
  rw [bivLeadingMatrix_def, bivMonicNormalize_def, bivDegreeBlock_bivConstMatrix_mul,
    ← bivLeadingMatrix_def, Matrix.nonsing_inv_mul _ (hP.2 n)]

/-- Explicit monic expansion
$\widehat{\mathbb{P}}_n = \mathbb{X}_n + \sum_{m=0}^{n-1} (G_n^n)^{-1} G_m^n \mathbb{X}_m$ of the
monic normalization of a bivariate polynomial system. -/
theorem IsBivPolySystem.bivMonicNormalize_eq_bivMonomialVec_add_sum
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)}
    (hP : IsBivPolySystem P) (n : ℕ) :
    bivMonicNormalize P n = bivMonomialVec R n +
      ∑ m ∈ Finset.range n,
        bivConstMatrix ((bivLeadingMatrix P n)⁻¹ * bivDegreeBlock (P n) m) *
          bivMonomialVec R m := by
  simpa only [bivMonicNormalize_def, bivDegreeBlock_bivConstMatrix_mul] using
    hP.isMonicBivPolySystem_bivMonicNormalize.eq_bivMonomialVec_add_sum n

variable (R) in
/-- The canonical monomial vectors $\{\mathbb{X}_n\}_{n \ge 0}$ form a monic bivariate polynomial
system over any commutative ring `R`. -/
theorem isMonicBivPolySystem_bivMonomialVec :
    IsMonicBivPolySystem (bivMonomialVec R) := by
  refine ⟨fun n i ↦ totalDegree_bivMonomialVec_entry_le n i, fun n ↦ Matrix.ext fun i k ↦ ?_⟩
  rw [bivLeadingMatrix_apply, bivMonomialVec_apply, coeff_X_zero_pow_mul_X_one_pow,
    Matrix.one_apply]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : bivBideg (n - i.1) i.1 ≠ bivBideg (n - k.1) k.1 := by
      rw [ne_eq, bivBideg_inj]; rintro ⟨_, h1⟩; exact hik (Fin.ext h1)
    rw [ite_eq_right hne, ite_eq_right hik]

/-- Over any nontrivial commutative ring `R`, the identically zero sequence is not a bivariate
polynomial system. -/
theorem not_isBivPolySystem_zero [Nontrivial R] :
    ¬ IsBivPolySystem (0 : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)) := by
  rintro ⟨_, hunit⟩
  have h0 := hunit 0
  have hdet : (bivLeadingMatrix
      (0 : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) R)) 0).det = 0 := by
    rw [bivLeadingMatrix_def]
    change (bivDegreeBlock (0 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) R)) 0).det = 0
    rw [bivDegreeBlock_zero, Matrix.det_fin_one, Matrix.zero_apply]
  rw [hdet] at h0
  exact not_isUnit_zero h0

end BivPolySystem

end MvPolynomial
