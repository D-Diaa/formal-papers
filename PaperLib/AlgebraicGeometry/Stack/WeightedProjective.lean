module

public import PaperLib.AlgebraicGeometry.Stack.QuotientStack
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.Data.Nat.Prime.Infinite

/-!
# Weighted Projective Stacks, Stacky Tori, and Coarse Torus Decomposition

This module formalizes positive weight vectors $\mathbf{a} \in \mathbb{Z}_{>0}^n$, ring-polymorphic
weighted $\mathbb{G}_m$-actions on affine space $\mathbb{A}^n$, the unit-ideal punctured locus
$\mathbb{A}^n \setminus \{0\}$, and the split torus $\mathbb{G}_m^n$, the corresponding quotient
prestacks $[\overline{\mathscr{P}(\mathbf{a})}]$, $[\mathscr{P}(\mathbf{a})]$, and
$[\mathscr{T}(\mathbf{a})]$, the Bézout splitting
$[\mathscr{T}(\mathbf{a})(R)] \cong T(\mathbf{a})(R) \times
(R^\times / (R^\times)^{\gcd(\mathbf{a})})$ over any commutative ring $R$, and the infinitude of
$[\mathscr{P}(m)(F)] \cong F^\times / (F^\times)^m$
for $m \ge 2$ over any number field $F$.

## Main declarations

* `AlgebraicGeometry.IsPosWeightVec`, `AlgebraicGeometry.weightSum`, `AlgebraicGeometry.weightGcd`,
  `AlgebraicGeometry.weightLcm`, `AlgebraicGeometry.reducedWeights`,
  `AlgebraicGeometry.exists_bezout_reducedWeights`.
* `AlgebraicGeometry.PuncturedAffine`, `AlgebraicGeometry.mem_puncturedAffine_field_iff`,
  `AlgebraicGeometry.mem_puncturedAffine_localRing_iff`, `AlgebraicGeometry.weightedSmul`.
* `AlgebraicGeometry.WeightedProjCompletePts`, `AlgebraicGeometry.WeightedProjPts`,
  `AlgebraicGeometry.weightedDiagHom`, `AlgebraicGeometry.kerWeightedDiagMulEquivRootsOfUnity`,
  `AlgebraicGeometry.WeightedStackyTorusPts`, `AlgebraicGeometry.WeightedCoarseTorusPts`,
  `AlgebraicGeometry.KummerQuotient`.
* `AlgebraicGeometry.weightedStackyTorusMulEquivCoarseProd`,
  `AlgebraicGeometry.weightedStackyTorusMulEquivCoarseOfGcdOne`,
  `AlgebraicGeometry.infinite_kummerQuotient_of_two_le`,
  `AlgebraicGeometry.infinite_weightedProjPts_dim_one_of_two_le`.
* `AlgebraicGeometry.affineSpacePresheaf`, `AlgebraicGeometry.puncturedAffinePresheaf`,
  `AlgebraicGeometry.torusSpacePresheaf`, `AlgebraicGeometry.weightedProjCompletePrestack`,
  `AlgebraicGeometry.weightedProjPrestack`, `AlgebraicGeometry.weightedStackyTorusPrestack`.

## References

* C. Delorme, *Espaces projectifs anisotropes*, Bull. Soc. Math. France 103 (1975), 203–223.
* I. Dolgachev, *Weighted projective varieties*, Group Actions and Vector Fields, Lecture Notes in
  Mathematics 956, Springer, 1982, 34–65.
* M. Olsson, *Algebraic Spaces and Stacks*, Colloquium Publications 62, AMS, 2016.
-/

public section

open CategoryTheory Opposite
open scoped NumberField

namespace AlgebraicGeometry

/-! ### 1. Positive Weight Vectors and Bézout Splitting -/

section WeightVectors

/-- Predicate asserting that every coordinate of a weight vector
$a : \mathrm{Fin}\,n \to \mathbb{N}$ is strictly positive. -/
def IsPosWeightVec {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, 0 < a i

@[simp, grind =]
theorem isPosWeightVec_iff {n : ℕ} {a : Fin n → ℕ} :
    IsPosWeightVec a ↔ ∀ i : Fin n, 0 < a i := by
  rfl

/-- Total weight $|\mathbf{a}| = \sum_{i=1}^n a_i$. -/
def weightSum {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, a i

lemma weightSum_def {n : ℕ} (a : Fin n → ℕ) :
    weightSum a = ∑ i : Fin n, a i := by
  rfl

/-- Greatest common divisor $\gcd(\mathbf{a}) = \gcd_{i} a_i$ of a weight vector. -/
def weightGcd {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  Finset.univ.gcd a

lemma weightGcd_def {n : ℕ} (a : Fin n → ℕ) :
    weightGcd a = Finset.univ.gcd a := by
  rfl

/-- Least common multiple $\mathrm{lcm}(\mathbf{a}) = \mathrm{lcm}_{i} a_i$ of a weight vector. -/
def weightLcm {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  Finset.univ.lcm a

lemma weightLcm_def {n : ℕ} (a : Fin n → ℕ) :
    weightLcm a = Finset.univ.lcm a := by
  rfl

/-- Reduced coprime weight vector $\mathbf{a}' = (a_i / \gcd(\mathbf{a}))_i$. -/
def reducedWeights {n : ℕ} (a : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ a i / weightGcd a

@[simp, grind =]
theorem reducedWeights_apply {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    reducedWeights a i = a i / weightGcd a := by
  rfl

/-- Every coordinate of $\mathbf{a}$ is divisible by $\gcd(\mathbf{a})$. -/
theorem weightGcd_dvd {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    weightGcd a ∣ a i :=
  Finset.gcd_dvd (Finset.mem_univ i)

/-- Every coordinate of $\mathbf{a}$ divides $\mathrm{lcm}(\mathbf{a})$. -/
theorem dvd_weightLcm {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    a i ∣ weightLcm a :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- Factorization $a_i = \gcd(\mathbf{a}) \cdot a'_i$ of each weight coordinate. -/
theorem weightGcd_mul_reducedWeights {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    weightGcd a * reducedWeights a i = a i :=
  Nat.mul_div_cancel' (weightGcd_dvd a i)

/-- Positivity of $|\mathbf{a}|$ for $n \ge 1$ and positive weights. -/
theorem weightSum_pos {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : IsPosWeightVec a) :
    0 < weightSum a :=
  Finset.sum_pos (fun i _ ↦ ha i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Positivity of $\gcd(\mathbf{a})$ for $n \ge 1$ and positive weights. -/
theorem weightGcd_pos {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : IsPosWeightVec a) :
    0 < weightGcd a := by
  have hdvd : weightGcd a ∣ a ⟨0, hn⟩ := weightGcd_dvd a ⟨0, hn⟩
  exact Nat.pos_of_dvd_of_pos hdvd (ha ⟨0, hn⟩)

/-- Positivity of $\mathrm{lcm}(\mathbf{a})$ for positive weights. -/
theorem weightLcm_pos {n : ℕ} {a : Fin n → ℕ} (ha : IsPosWeightVec a) :
    0 < weightLcm a := by
  rw [weightLcm, Nat.pos_iff_ne_zero]
  intro h0
  rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨i, _, hi0⟩
  exact (ha i).ne' hi0

/-- Positivity of every coordinate of `reducedWeights a` when `a` has positive weights. -/
theorem isPosWeightVec_reducedWeights {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosWeightVec a) :
    IsPosWeightVec (reducedWeights a) := by
  intro i
  have hmul := weightGcd_mul_reducedWeights a i
  have hpos := ha i
  by_contra hnot
  have hz : reducedWeights a i = 0 := Nat.eq_zero_of_not_pos hnot
  rw [hz, mul_zero] at hmul
  exact hpos.ne' hmul.symm

/-- Dividing a positive weight vector by $\gcd(\mathbf{a})$ produces coprime weights. -/
theorem weightGcd_reducedWeights {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosWeightVec a) :
    weightGcd (reducedWeights a) = 1 := by
  set d := weightGcd a
  set g := weightGcd (reducedWeights a)
  have hd_pos : 0 < d := weightGcd_pos hn ha
  have hdvd_all : ∀ i : Fin n, d * g ∣ a i := fun i ↦ by
    rw [← weightGcd_mul_reducedWeights a i]
    exact mul_dvd_mul_left d (weightGcd_dvd (reducedWeights a) i)
  have hdvd_d : d * g ∣ d := Finset.dvd_gcd fun i _ ↦ hdvd_all i
  have h1 : d * g ≤ d * 1 := by
    simpa using Nat.le_of_dvd hd_pos hdvd_d
  have hg_pos : 0 < g := weightGcd_pos hn (isPosWeightVec_reducedWeights ha)
  have hg_le : g ≤ 1 := le_of_mul_le_mul_left h1 hd_pos
  omega

private lemma exists_int_linear_comb_finset_gcd {ι : Type*}
    (s : Finset ι) (b : ι → ℕ) :
    ∃ u : ι → ℤ, ∑ i ∈ s, u i * (b i : ℤ) = ((s.gcd b : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
      obtain ⟨u, hu⟩ := ih
      let g : ℕ := s.gcd b
      let A := Nat.gcdA (b j) g
      let B := Nat.gcdB (b j) g
      refine ⟨fun i ↦ if i = j then A else B * u i, ?_⟩
      rw [Finset.sum_insert hj]
      simp only [↓reduceIte]
      have hsum : ∑ i ∈ s, (if i = j then A else B * u i) * (b i : ℤ) =
          B * ∑ i ∈ s, u i * (b i : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp only [hij, ↓reduceIte, mul_assoc]
      rw [hsum, hu, Finset.gcd_insert]
      change A * (b j : ℤ) + B * (g : ℤ) = (Nat.gcd (b j) g : ℤ)
      have hbez := Nat.gcd_eq_gcd_ab (b j) g
      dsimp [A, B]
      linarith

/-- **Bézout linear form for reduced weights**: for $n \ge 1$ and positive weights $\mathbf{a}$,
there exist integers $u_1, \dots, u_n \in \mathbb{Z}$ such that
$\sum_{i} u_i (a_i / \gcd(\mathbf{a})) = 1$. -/
theorem exists_bezout_reducedWeights {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosWeightVec a) :
    ∃ u : Fin n → ℤ, ∑ i : Fin n, u i * (reducedWeights a i : ℤ) = 1 := by
  obtain ⟨u, hu⟩ := exists_int_linear_comb_finset_gcd Finset.univ (reducedWeights a)
  refine ⟨u, ?_⟩
  rw [hu, ← weightGcd_def, weightGcd_reducedWeights hn ha, Nat.cast_one]

end WeightVectors

/-! ### 2. Punctured Affine Space, Weighted Actions, and Point Quotients -/

section PointQuotients

/-- Weighted $\mathbb{G}_m$-action $(t \cdot_{\mathbf{a}} x)_i = t^{a_i} x_i$ on $R^n$. -/
def weightedSmul {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R] (t : Rˣ) (x : Fin n → R) :
    Fin n → R :=
  fun i ↦ (t : R) ^ a i * x i

@[simp, grind =]
theorem weightedSmul_apply {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R]
    (t : Rˣ) (x : Fin n → R) (i : Fin n) :
    weightedSmul a t x i = (t : R) ^ a i * x i := by
  rfl

@[simp, grind =]
theorem weightedSmul_one {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R] (x : Fin n → R) :
    weightedSmul a 1 x = x := by
  ext i
  simp [weightedSmul]

/-- Multiplicative associativity of `weightedSmul`. -/
theorem weightedSmul_mul {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R]
    (s t : Rˣ) (x : Fin n → R) :
    weightedSmul a (s * t) x = weightedSmul a s (weightedSmul a t x) := by
  ext i
  simp [weightedSmul, mul_pow, mul_assoc]

/-- Left `MulAction` of $R^\times$ on $R^n$ with weights $\mathbf{a}$. -/
@[instance_reducible]
def weightedAffineMulAction {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    MulAction Rˣ (Fin n → R) where
  smul := weightedSmul a
  one_smul := weightedSmul_one a
  mul_smul := weightedSmul_mul a

/-- Scheme-theoretic $R$-points $(\mathbb{A}^n \setminus \{0\})(R)$ of punctured affine space,
consisting of tuples $x \in R^n$ generating the unit ideal $\langle x_1, \dots, x_n \rangle = R$. -/
abbrev PuncturedAffine (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  {x : Fin n → R // Ideal.span (Set.range x) = ⊤}

/-- Over a field $K$, $\langle x_1, \dots, x_n \rangle = K$ holds if and only if $x \neq 0$. -/
@[simp, grind =]
theorem mem_puncturedAffine_field_iff {K : Type*} [Field K] {n : ℕ} {x : Fin n → K} :
    Ideal.span (Set.range x) = ⊤ ↔ x ≠ 0 := by
  constructor
  · intro htop hx0
    rw [hx0] at htop
    have hle : Ideal.span (Set.range (0 : Fin n → K)) ≤ ⊥ := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp
    exact top_ne_bot (le_bot_iff.mp (htop ▸ hle))
  · intro hx
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra! hall
      apply hx
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) (IsUnit.mk0 (x i) hi)

/-- Canonical identification $(\mathbb{A}^n \setminus \{0\})(K) \simeq K^n \setminus \{0\}$ over
any field $K$. -/
def puncturedAffineFieldEquiv (n : ℕ) (K : Type*) [Field K] :
    PuncturedAffine n K ≃ {x : Fin n → K // x ≠ 0} where
  toFun x := ⟨x.1, mem_puncturedAffine_field_iff.mp x.2⟩
  invFun x := ⟨x.1, mem_puncturedAffine_field_iff.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem puncturedAffineFieldEquiv_val {n : ℕ} {K : Type*} [Field K]
    (x : PuncturedAffine n K) :
    (puncturedAffineFieldEquiv n K x).1 = x.1 := by
  rfl

@[simp, grind =]
theorem puncturedAffineFieldEquiv_symm_val {n : ℕ} {K : Type*} [Field K]
    (x : {x : Fin n → K // x ≠ 0}) :
    ((puncturedAffineFieldEquiv n K).symm x).1 = x.1 := by
  rfl

/-- Over a local ring $R$, $\langle x_1, \dots, x_n \rangle = R$ holds if and only if at least one
coordinate $x_i$ is a unit in $R^\times$. -/
theorem mem_puncturedAffine_localRing_iff {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} {x : Fin n → R} :
    Ideal.span (Set.range x) = ⊤ ↔ ∃ i : Fin n, IsUnit (x i) := by
  constructor
  · intro htop
    by_contra! hall
    have hle : Ideal.span (Set.range x) ≤ IsLocalRing.maximalIdeal R := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_contra hx
      exact hall i (IsLocalRing.notMem_maximalIdeal.mp hx)
    rw [htop] at hle
    exact IsLocalRing.maximalIdeal.isMaximal R |>.ne_top (top_unique hle)
  · rintro ⟨i, hi⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hi

/-- Scaling by $t \in R^\times$ with weights $\mathbf{a}$ preserves the ideal generated by the
coordinates of $x \in R^n$. -/
theorem span_range_weightedSmul {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R]
    (t : Rˣ) (x : Fin n → R) :
    Ideal.span (Set.range (weightedSmul a t x)) = Ideal.span (Set.range x) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hinv : x i = ((t⁻¹ : Rˣ) : R) ^ a i * weightedSmul a t x i := by
      simp [weightedSmul, ← mul_assoc, ← mul_pow]
    rw [hinv]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Weighted $R^\times$-action on `PuncturedAffine n R`. -/
def weightedPuncturedSmul {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R]
    (t : Rˣ) (x : PuncturedAffine n R) : PuncturedAffine n R :=
  ⟨weightedSmul a t x.1, by rw [span_range_weightedSmul, x.2]⟩

@[simp, grind =]
theorem weightedPuncturedSmul_val {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R]
    (t : Rˣ) (x : PuncturedAffine n R) (i : Fin n) :
    (weightedPuncturedSmul a t x).1 i = (t : R) ^ a i * x.1 i := by
  rfl

/-- Left `MulAction` of $R^\times$ on `PuncturedAffine n R` with weights $\mathbf{a}$. -/
@[instance_reducible]
def weightedPuncturedMulAction {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    MulAction Rˣ (PuncturedAffine n R) where
  smul := weightedPuncturedSmul a
  one_smul x := Subtype.ext (weightedSmul_one a x.1)
  mul_smul s t x := Subtype.ext (weightedSmul_mul a s t x.1)

/-- Orbit setoid on $R^n$ for the weighted $R^\times$-action. -/
abbrev weightedCompleteSetoid {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    Setoid (Fin n → R) :=
  @MulAction.orbitRel Rˣ (Fin n → R) _ (weightedAffineMulAction a R)

/-- Isomorphism classes $[\overline{\mathscr{P}(\mathbf{a})}(R)] = R^n /_{\mathbf{a}} R^\times$ of
$R$-points over a commutative ring $R$ (agreeing with stack points whenever $R^\times$-torsors over
$\mathrm{Spec}(R)$ are trivial, e.g. for any local ring or PID). -/
abbrev WeightedProjCompletePts {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] : Type _ :=
  Quotient (weightedCompleteSetoid a R)

/-- Orbit setoid on `PuncturedAffine n R` for the weighted $R^\times$-action. -/
abbrev weightedPuncturedSetoid {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    Setoid (PuncturedAffine n R) :=
  @MulAction.orbitRel Rˣ (PuncturedAffine n R) _ (weightedPuncturedMulAction a R)

/-- Two punctured affine tuples are related by `weightedPuncturedSetoid a R` if and only if they
differ by `weightedPuncturedSmul a t` for some $t \in R^\times$. -/
theorem weightedPuncturedSetoid_rel {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R]
    {x y : PuncturedAffine n R} :
    (weightedPuncturedSetoid a R) x y ↔ ∃ t : Rˣ, weightedPuncturedSmul a t y = x := by
  rfl

/-- Isomorphism classes
$[\mathscr{P}(\mathbf{a})(R)] = (\mathbb{A}^n \setminus \{0\})(R) /_{\mathbf{a}} R^\times$
of punctured weighted projective orbits over $R$. -/
abbrev WeightedProjPts {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] : Type _ :=
  Quotient (weightedPuncturedSetoid a R)

/-- Equality in `WeightedProjPts a R` holds if and only if the representatives differ by
`weightedPuncturedSmul a t` for some $t \in R^\times$. -/
theorem weightedProjPts_mk_eq_mk_iff {n : ℕ} {a : Fin n → ℕ} {R : Type*} [CommRing R]
    {x y : PuncturedAffine n R} :
    Quotient.mk (weightedPuncturedSetoid a R) x =
      Quotient.mk (weightedPuncturedSetoid a R) y ↔
      ∃ t : Rˣ, weightedPuncturedSmul a t y = x :=
  Quotient.eq

/-- Canonical open-immersion map $[\mathscr{P}(\mathbf{a})(R)] \to
[\overline{\mathscr{P}(\mathbf{a})}(R)]$. -/
def weightedProjToComplete {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    WeightedProjPts a R → WeightedProjCompletePts a R :=
  Quotient.lift (s := weightedPuncturedSetoid a R)
    (fun x ↦ Quotient.mk (weightedCompleteSetoid a R) x.1)
    fun _ _ ⟨t, ht⟩ ↦ Quotient.sound (s := weightedCompleteSetoid a R) ⟨t, congrArg Subtype.val ht⟩

/-- Injectivity of the open-immersion map $[\mathscr{P}(\mathbf{a})(R)] \to
[\overline{\mathscr{P}(\mathbf{a})}(R)]$. -/
theorem weightedProjToComplete_injective {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    Function.Injective (weightedProjToComplete a R) := by
  refine Quotient.ind₂ fun x y hxy ↦ ?_
  obtain ⟨t, ht⟩ := Quotient.exact (s := weightedCompleteSetoid a R) hxy
  exact Quotient.sound (s := weightedPuncturedSetoid a R) ⟨t, Subtype.ext ht⟩

/-- Over any field $K$, $[\overline{\mathscr{P}(\mathbf{a})}(K)]$ decomposes as
$[\mathscr{P}(\mathbf{a})(K)] \sqcup \{[0]\}$. -/
noncomputable def weightedProjCompleteFieldEquivOption {n : ℕ} (a : Fin n → ℕ)
    (K : Type*) [Field K] :
    WeightedProjCompletePts a K ≃ Option (WeightedProjPts a K) := by
  classical
  refine
    { toFun := Quotient.lift (s := weightedCompleteSetoid a K)
        (fun x ↦ if hx : x = 0 then none
          else some (Quotient.mk (weightedPuncturedSetoid a K)
            ⟨x, mem_puncturedAffine_field_iff.mpr hx⟩))
        fun x y ⟨t, ht⟩ ↦ ?_
      invFun := fun o ↦ match o with
        | none => Quotient.mk (weightedCompleteSetoid a K) 0
        | some p => weightedProjToComplete a K p
      left_inv := Quotient.ind fun x ↦ ?_
      right_inv := fun o ↦ ?_ }
  · change weightedSmul a t y = x at ht
    by_cases hy : y = 0
    · have hx : x = 0 := by
        rw [← ht, hy]
        ext i
        simp [weightedSmul]
      simp [hx, hy]
    · have hx : x ≠ 0 := by
        intro hx0
        apply hy
        ext i
        have hti : (t : K) ^ a i * y i = 0 := by
          have := congrFun (ht.trans hx0) i
          simpa [weightedSmul] using this
        exact (mul_eq_zero.mp hti).resolve_left (pow_ne_zero _ t.ne_zero)
      simp only [hx, hy, ↓reduceDIte]
      congr 1
      refine Quotient.sound (s := weightedPuncturedSetoid a K) ⟨t, ?_⟩
      exact Subtype.ext ht
  · by_cases hx : x = 0 <;> simp [hx, weightedProjToComplete]
  · cases o with
    | none => change dite ((0 : Fin n → K) = 0) _ _ = none; simp
    | some p =>
        refine Quotient.inductionOn p fun x ↦ ?_
        have hx : x.1 ≠ 0 := mem_puncturedAffine_field_iff.mp x.2
        change dite (x.1 = 0) _ _ = some (Quotient.mk (weightedPuncturedSetoid a K) x)
        simp only [hx, ↓reduceDIte]

@[simp, grind =]
theorem weightedProjCompleteFieldEquivOption_symm_some {n : ℕ} (a : Fin n → ℕ)
    (K : Type*) [Field K] (p : WeightedProjPts a K) :
    (weightedProjCompleteFieldEquivOption a K).symm (some p) = weightedProjToComplete a K p := by
  rfl

/-- Weighted cocharacter homomorphism $\lambda_{\mathbf{a}} : R^\times \to (R^\times)^n$,
$t \mapsto (t^{a_i})_i$. -/
def weightedDiagHom {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    Rˣ →* (Fin n → Rˣ) where
  toFun t i := t ^ a i
  map_one' := by ext i; simp
  map_mul' s t := by ext i; simp [mul_pow]

@[simp, grind =]
theorem weightedDiagHom_apply {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R]
    (t : Rˣ) (i : Fin n) :
    weightedDiagHom a R t i = t ^ a i := by
  rfl

/-- Kernel characterization: for $n \ge 1$ and positive weights $\mathbf{a}$,
$\ker(\lambda_{\mathbf{a}}) = \{t \in R^\times \mid t^{\gcd(\mathbf{a})} = 1\}$. -/
theorem mem_ker_weightedDiagHom_iff {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosWeightVec a) {R : Type*} [CommRing R] {t : Rˣ} :
    t ∈ (weightedDiagHom a R).ker ↔ t ^ weightGcd a = 1 := by
  rw [MonoidHom.mem_ker, funext_iff]
  constructor
  · intro ht
    obtain ⟨u, hu⟩ := exists_bezout_reducedWeights hn ha
    have h1 : (t ^ weightGcd a) ^ (1 : ℤ) = 1 := by
      rw [← hu]
      have hprod : ∀ s : Finset (Fin n),
          (t ^ weightGcd a) ^ (∑ i ∈ s, u i * (reducedWeights a i : ℤ)) =
            ∏ i ∈ s, (t ^ a i) ^ u i := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
            rw [Finset.sum_insert hj, zpow_add, ih, Finset.prod_insert hj]
            congr 1
            rw [mul_comm (u j), zpow_mul, zpow_natCast, ← pow_mul, weightGcd_mul_reducedWeights]
      rw [hprod Finset.univ]
      exact Finset.prod_eq_one fun i _ ↦ by rw [← weightedDiagHom_apply a t i, ht i]; simp
    simpa using h1
  · intro htd i
    rw [weightedDiagHom_apply, ← weightGcd_mul_reducedWeights a i, pow_mul, htd, one_pow]
    rfl

/-- Group isomorphism $\ker(\lambda_{\mathbf{a}}) \simeq^* \mu_{\gcd(\mathbf{a})}(R)$. -/
def kerWeightedDiagMulEquivRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosWeightVec a) (R : Type*) [CommRing R] :
    (weightedDiagHom a R).ker ≃* rootsOfUnity (weightGcd a) R where
  toFun t := ⟨t.1, (mem_rootsOfUnity' (weightGcd a) t.1).mpr
    (congrArg Units.val ((mem_ker_weightedDiagHom_iff hn ha).mp t.2))⟩
  invFun ζ := ⟨ζ.1, (mem_ker_weightedDiagHom_iff hn ha).mpr
    (Units.ext ((mem_rootsOfUnity' (weightGcd a) ζ.1).mp ζ.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Abelian group of $R$-points
$[\mathscr{T}(\mathbf{a})(R)] = (R^\times)^n / \lambda_{\mathbf{a}}(R^\times)$
of the stacky torus $\mathscr{T}(\mathbf{a}) = \mathbb{G}_m^n / \mathbb{G}_m$. -/
abbrev WeightedStackyTorusPts {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] : Type _ :=
  (Fin n → Rˣ) ⧸ (weightedDiagHom a R).range

/-- Abelian group of $R$-points $T(\mathbf{a})(R) = (R^\times)^n / \lambda_{\mathbf{a}'}(R^\times)$
of the coarse torus $T(\mathbf{a}) \subset \mathbb{P}(\mathbf{a})$. -/
abbrev WeightedCoarseTorusPts {n : ℕ} (a : Fin n → ℕ) (R : Type*) [CommRing R] : Type _ :=
  (Fin n → Rˣ) ⧸ (weightedDiagHom (reducedWeights a) R).range

/-- Kummer quotient group $R^\times / (R^\times)^d$, classifying $\mu_d$-torsors over a local ring
or field $R$ (`[\mathscr{P}(d)(R)] = [\mathscr{T}(d)(R)]`). -/
abbrev KummerQuotient (d : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Rˣ ⧸ (powMonoidHom d : Rˣ →* Rˣ).range

/-- Open-immersion injection $[\mathscr{T}(\mathbf{a})(R)] \hookrightarrow
[\mathscr{P}(\mathbf{a})(R)]$ for $n \ge 1$. -/
def stackyTorusToProjPts {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    WeightedStackyTorusPts a R → WeightedProjPts a R :=
  Quotient.lift
    (fun x : Fin n → Rˣ ↦ Quotient.mk (weightedPuncturedSetoid a R)
      ⟨fun i ↦ (x i : R),
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨⟨0, hn⟩, rfl⟩) (x ⟨0, hn⟩).isUnit⟩)
    fun x y hxy ↦ by
      obtain ⟨t, ht⟩ := QuotientGroup.leftRel_apply.mp hxy
      refine Quotient.sound (s := weightedPuncturedSetoid a R) ⟨t⁻¹, Subtype.ext ?_⟩
      ext i
      have hti : (x i)⁻¹ * y i = t ^ a i := by
        have := congrFun ht.symm i
        simpa [weightedDiagHom] using this
      have hyi : y i = x i * t ^ a i := by
        calc y i = x i * ((x i)⁻¹ * y i) := by group
          _ = x i * t ^ a i := by rw [hti]
      change ((t⁻¹ : Rˣ) : R) ^ a i * (y i : R) = (x i : R)
      have hu : t⁻¹ ^ a i * y i = x i := by
        rw [hyi, mul_comm (x i), inv_pow, inv_mul_cancel_left]
      exact_mod_cast hu

/-- Injectivity of the stacky-torus inclusion $[\mathscr{T}(\mathbf{a})(R)] \hookrightarrow
[\mathscr{P}(\mathbf{a})(R)]$ for $n \ge 1$. -/
theorem stackyTorusToProjPts_injective {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ)
    (R : Type*) [CommRing R] :
    Function.Injective (stackyTorusToProjPts hn a R) := by
  refine Quotient.ind₂ fun x y hxy ↦ ?_
  obtain ⟨t, ht⟩ := Quotient.exact (s := weightedPuncturedSetoid a R) hxy
  apply QuotientGroup.eq.mpr
  refine ⟨t⁻¹, ?_⟩
  funext i
  have hval : (t : R) ^ a i * (y i : R) = (x i : R) := congrFun (congrArg Subtype.val ht) i
  apply Units.ext
  change ((t⁻¹ : Rˣ) ^ a i : Rˣ).val = ((x i)⁻¹ * y i : Rˣ).val
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  calc ((t⁻¹ : Rˣ) : R) ^ a i
      = ((t⁻¹ : Rˣ) : R) ^ a i * ((x i : R) * ((x i)⁻¹ : Rˣ)) := by simp
    _ = ((t⁻¹ : Rˣ) : R) ^ a i * (((t : R) ^ a i * (y i : R)) * ((x i)⁻¹ : Rˣ)) := by rw [hval]
    _ = (((t⁻¹ : Rˣ) : R) * (t : R)) ^ a i * (y i : R) * ((x i)⁻¹ : Rˣ) := by
        rw [mul_pow]; ring
    _ = ((x i)⁻¹ : Rˣ) * (y i : R) := by simp [mul_comm]

end PointQuotients

/-! ### 3. Fundamental Stacky Torus Decomposition and Infinitude of Kummer Quotients -/

section TorusDecomposition

private lemma comm_conj_cancel {G : Type*} [CommGroup G] (a b c : G) :
    a⁻¹ * b * (c * a) = b * c := by
  rw [mul_comm c a, ← mul_assoc (a⁻¹ * b) a c, mul_right_comm a⁻¹ b a, inv_mul_cancel, one_mul]

private lemma comm_mul_inv_cancel_right {G : Type*} [CommGroup G] (w y : G) :
    (w * y)⁻¹ * y = w⁻¹ := by
  rw [mul_inv_rev, mul_right_comm y⁻¹ w⁻¹ y, inv_mul_cancel, one_mul]

/-- **Stacky torus coarse-fiber decomposition**: for $n \ge 1$, positive weights $\mathbf{a}$ with
$d = \gcd(\mathbf{a})$, and any commutative ring $R$, choosing Bézout integers
$\sum_i u_i (a_i / d) = 1$ yields an explicit group isomorphism
$[\mathscr{T}(\mathbf{a})(R)] \simeq^* T(\mathbf{a})(R) \times (R^\times / (R^\times)^d)$. -/
noncomputable def weightedStackyTorusMulEquivCoarseProd {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosWeightVec a) (R : Type*) [CommRing R] :
    WeightedStackyTorusPts a R ≃*
      WeightedCoarseTorusPts a R × KummerQuotient (weightGcd a) R := by
  let u : Fin n → ℤ := (exists_bezout_reducedWeights hn ha).choose
  have hu : ∑ i : Fin n, u i * (reducedWeights a i : ℤ) = 1 :=
    (exists_bezout_reducedWeights hn ha).choose_spec
  set d := weightGcd a
  let nu : (Fin n → Rˣ) →* Rˣ :=
    { toFun := fun x ↦ ∏ i : Fin n, (x i) ^ u i
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_zpow, Finset.prod_mul_distrib] }
  have hnu_red : ∀ r : Rˣ, nu (weightedDiagHom (reducedWeights a) R r) = r := fun r ↦ by
    change (∏ i : Fin n, (r ^ reducedWeights a i) ^ u i) = r
    have hprod : ∀ s : Finset (Fin n),
        (∏ i ∈ s, (r ^ reducedWeights a i) ^ u i) =
          r ^ (∑ i ∈ s, u i * (reducedWeights a i : ℤ)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
          rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, zpow_add]
          congr 1
          rw [← zpow_natCast r, ← zpow_mul, mul_comm]
    rw [hprod Finset.univ, hu, zpow_one]
  have hnu_full : ∀ t : Rˣ, nu (weightedDiagHom a R t) = t ^ d := fun t ↦ by
    have hcomp : weightedDiagHom a R t = weightedDiagHom (reducedWeights a) R (t ^ d) := by
      funext i
      rw [weightedDiagHom_apply, weightedDiagHom_apply, ← pow_mul, weightGcd_mul_reducedWeights]
    rw [hcomp, hnu_red]
  let fwdHom : (Fin n → Rˣ) →*
      WeightedCoarseTorusPts a R × KummerQuotient d R :=
    MonoidHom.prod (QuotientGroup.mk' _) ((QuotientGroup.mk' _).comp nu)
  have hfwd_ker : (weightedDiagHom a R).range ≤ fwdHom.ker := by
    rintro _ ⟨t, rfl⟩
    rw [MonoidHom.mem_ker, Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · change QuotientGroup.mk (weightedDiagHom a R t) = 1
      refine (QuotientGroup.eq_one_iff _).mpr ⟨t ^ d, ?_⟩
      funext i
      rw [weightedDiagHom_apply, weightedDiagHom_apply, ← pow_mul, weightGcd_mul_reducedWeights]
    · change QuotientGroup.mk (nu (weightedDiagHom a R t)) = 1
      rw [hnu_full]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨t, rfl⟩
  let fwd : WeightedStackyTorusPts a R →*
      WeightedCoarseTorusPts a R × KummerQuotient d R :=
    QuotientGroup.lift _ fwdHom hfwd_ker
  let bwdFst : WeightedCoarseTorusPts a R → WeightedStackyTorusPts a R :=
    Quotient.lift
      (fun y : Fin n → Rˣ ↦
        QuotientGroup.mk (weightedDiagHom (reducedWeights a) R (nu y)⁻¹ * y))
      fun y₁ y₂ hy ↦ by
        obtain ⟨r, hr⟩ := QuotientGroup.leftRel_apply.mp hy
        have hy₂ : y₂ = y₁ * weightedDiagHom (reducedWeights a) R r := by
          calc y₂ = y₁ * (y₁⁻¹ * y₂) := by group
            _ = y₁ * weightedDiagHom (reducedWeights a) R r := by rw [← hr]
        rw [hy₂, map_mul, hnu_red, mul_inv_rev, map_mul, map_inv, map_inv]
        congr 1
        exact (comm_conj_cancel (G := Fin n → Rˣ) _ _ _).symm
  let bwdSnd : KummerQuotient d R → WeightedStackyTorusPts a R :=
    Quotient.lift
      (fun c : Rˣ ↦ QuotientGroup.mk (weightedDiagHom (reducedWeights a) R c))
      fun c₁ c₂ hc ↦ by
        obtain ⟨t, ht⟩ := QuotientGroup.leftRel_apply.mp hc
        have hc₂ : c₂ = c₁ * t ^ d := by
          calc c₂ = c₁ * (c₁⁻¹ * c₂) := by group
            _ = c₁ * t ^ d := by rw [← ht]; rfl
        apply QuotientGroup.eq.mpr
        refine ⟨t, ?_⟩
        rw [hc₂, map_mul, inv_mul_cancel_left]
        funext i
        rw [weightedDiagHom_apply, weightedDiagHom_apply, ← pow_mul, weightGcd_mul_reducedWeights]
  refine MulEquiv.ofBijective fwd ⟨?_, ?_⟩
  · intro z₁ z₂ hz
    have hleft : ∀ z : WeightedStackyTorusPts a R,
        bwdFst (fwd z).1 * bwdSnd (fwd z).2 = z := by
      refine Quotient.ind fun x ↦ ?_
      change QuotientGroup.mk (weightedDiagHom (reducedWeights a) R (nu x)⁻¹ * x) *
          QuotientGroup.mk (weightedDiagHom (reducedWeights a) R (nu x)) =
        QuotientGroup.mk x
      rw [← QuotientGroup.mk_mul]
      congr 1
      rw [map_inv, mul_comm, mul_inv_cancel_left]
    rw [← hleft z₁, ← hleft z₂, hz]
  · rintro ⟨q, k⟩
    refine Quotient.inductionOn₂ q k fun y c ↦ ?_
    refine ⟨bwdFst (QuotientGroup.mk y) * bwdSnd (QuotientGroup.mk c), ?_⟩
    change fwd (QuotientGroup.mk
        (weightedDiagHom (reducedWeights a) R (nu y)⁻¹ * y *
          weightedDiagHom (reducedWeights a) R c)) =
      (QuotientGroup.mk y, QuotientGroup.mk c)
    ext
    · change QuotientGroup.mk
          (weightedDiagHom (reducedWeights a) R (nu y)⁻¹ * y *
            weightedDiagHom (reducedWeights a) R c) = QuotientGroup.mk y
      apply QuotientGroup.eq.mpr
      refine ⟨((nu y)⁻¹ * c)⁻¹, ?_⟩
      rw [map_inv, mul_right_comm _ y _, ← map_mul]
      exact (comm_mul_inv_cancel_right _ _).symm
    · change QuotientGroup.mk
          (nu (weightedDiagHom (reducedWeights a) R (nu y)⁻¹ * y *
            weightedDiagHom (reducedWeights a) R c)) = QuotientGroup.mk c
      rw [map_mul, map_mul, hnu_red, hnu_red, inv_mul_cancel, one_mul]

/-- When $d = 1$, the Kummer quotient $R^\times / (R^\times)^1$ is trivial (`Unique`). -/
instance instUniqueKummerQuotientOne (R : Type*) [CommRing R] :
    Unique (KummerQuotient 1 R) where
  default := 1
  uniq := Quotient.ind fun u ↦
    (QuotientGroup.eq_one_iff _).mpr ⟨u, pow_one u⟩

/-- **Coprime-weight isomorphism**: when $\gcd(\mathbf{a}) = 1$, the coarse moduli map induces a
group isomorphism $[\mathscr{T}(\mathbf{a})(R)] \simeq^* T(\mathbf{a})(R)$. -/
noncomputable def weightedStackyTorusMulEquivCoarseOfGcdOne {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosWeightVec a) (hgcd : weightGcd a = 1)
    (R : Type*) [CommRing R] :
    WeightedStackyTorusPts a R ≃* WeightedCoarseTorusPts a R :=
  (weightedStackyTorusMulEquivCoarseProd hn ha R).trans
    { toFun := Prod.fst
      invFun := fun q ↦ (q, 1)
      left_inv := fun ⟨q, k⟩ ↦ Prod.ext rfl <| by
        have _ : Subsingleton (KummerQuotient (weightGcd a) R) :=
          hgcd ▸ (inferInstance : Subsingleton (KummerQuotient 1 R))
        exact Subsingleton.elim 1 k
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Over any field $K$, $[\mathscr{P}(m)(K)]$ identifies canonically with
$K^\times / (K^\times)^m$. -/
noncomputable def weightedProjPtsDimOneEquivKummer (m : ℕ) (K : Type*) [Field K] :
    WeightedProjPts (fun _ : Fin 1 ↦ m) K ≃ KummerQuotient m K where
  toFun := Quotient.lift (s := weightedPuncturedSetoid (fun _ : Fin 1 ↦ m) K)
    (fun x ↦
      have hx0 : x.1 0 ≠ 0 := by
        have hne := mem_puncturedAffine_field_iff.mp x.2
        intro h0
        apply hne
        ext i
        fin_cases i
        exact h0
      QuotientGroup.mk (Units.mk0 (x.1 0) hx0))
    fun x y ⟨t, ht⟩ ↦ by
      have hx0 : x.1 0 ≠ 0 := by
        have hne := mem_puncturedAffine_field_iff.mp x.2
        intro h0; apply hne; ext i; fin_cases i; exact h0
      have hy0 : y.1 0 ≠ 0 := by
        have hne := mem_puncturedAffine_field_iff.mp y.2
        intro h0; apply hne; ext i; fin_cases i; exact h0
      apply QuotientGroup.eq.mpr
      refine ⟨t⁻¹, ?_⟩
      apply Units.ext
      have h0 : (t : K) ^ m * y.1 0 = x.1 0 := congrFun (congrArg Subtype.val ht) 0
      change ((t⁻¹ : Kˣ) : K) ^ m = (Units.mk0 (x.1 0) hx0)⁻¹.val * y.1 0
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0, ← h0, mul_inv_rev, mul_assoc, inv_pow]
      rw [mul_comm ((t : K) ^ m)⁻¹ (y.1 0), inv_mul_cancel_left₀ hy0]
  invFun := Quotient.lift
    (fun u : Kˣ ↦ Quotient.mk (weightedPuncturedSetoid (fun _ : Fin 1 ↦ m) K)
      ⟨fun _ ↦ (u : K), mem_puncturedAffine_field_iff.mpr fun h ↦ u.ne_zero (congrFun h 0)⟩)
    fun u v huv ↦ by
      obtain ⟨t, ht⟩ := QuotientGroup.leftRel_apply.mp huv
      refine Quotient.sound (s := weightedPuncturedSetoid (fun _ : Fin 1 ↦ m) K) ⟨t⁻¹, ?_⟩
      ext i
      fin_cases i
      change ((t⁻¹ : Kˣ) : K) ^ m * (v : K) = (u : K)
      have hv : v = u * t ^ m := by
        calc v = u * (u⁻¹ * v) := by group
          _ = u * t ^ m := by rw [← ht]; rfl
      have hu : t⁻¹ ^ m * v = u := by
        rw [hv, mul_comm u, inv_pow, inv_mul_cancel_left]
      exact_mod_cast hu
  left_inv := Quotient.ind fun x ↦ by
    apply Quotient.sound (s := weightedPuncturedSetoid (fun _ : Fin 1 ↦ m) K)
    refine ⟨1, Subtype.ext ?_⟩
    ext i
    fin_cases i
    simp
  right_inv := Quotient.ind fun u ↦ by
    change QuotientGroup.mk (Units.mk0 (u : K) _) = QuotientGroup.mk u
    congr 1
    ext
    rfl

private lemma infinite_heightOneSpectrum_numberField (F : Type*) [Field F] [NumberField F] :
    Infinite (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := by
  refine Infinite.of_not_fintype fun hfin ↦ ?_
  have hsurj : ∀ p : ℕ, p.Prime → ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      p ∣ Ideal.absNorm v.asIdeal := by
    intro p hp
    let pz : ℤ := p
    have hp_not_unit : ¬ IsUnit (algebraMap ℤ (𝓞 F) pz) := by
      intro hu
      have hnorm_unit : IsUnit (Algebra.norm ℤ (algebraMap ℤ (𝓞 F) pz)) :=
        hu.map (Algebra.norm ℤ)
      have hnorm_p : Algebra.norm ℤ (algebraMap ℤ (𝓞 F) pz) =
          pz ^ Module.finrank ℤ (𝓞 F) := Algebra.norm_algebraMap pz
      have hrank : 0 < Module.finrank ℤ (𝓞 F) := by
        rw [NumberField.RingOfIntegers.rank]
        exact Module.finrank_pos
      have hp2 : (2 : ℤ) ≤ pz ^ Module.finrank ℤ (𝓞 F) := by
        calc (2 : ℤ) ≤ pz := by dsimp [pz]; exact_mod_cast hp.two_le
          _ = pz ^ 1 := (pow_one _).symm
          _ ≤ pz ^ Module.finrank ℤ (𝓞 F) :=
            pow_le_pow_right₀ (by dsimp [pz]; exact_mod_cast hp.one_lt.le) hrank
      rcases Int.isUnit_iff.mp hnorm_unit with h1 | h1 <;> linarith
    have hne_top : Ideal.span ({algebraMap ℤ (𝓞 F) pz} : Set (𝓞 F)) ≠ ⊤ :=
      (Ideal.span_singleton_eq_top.not).mpr hp_not_unit
    have hne_bot : Ideal.span ({algebraMap ℤ (𝓞 F) pz} : Set (𝓞 F)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      change algebraMap ℤ (𝓞 F) (p : ℤ) ≠ 0
      rw [map_natCast]
      exact Nat.cast_ne_zero.mpr hp.ne_zero
    obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne_top
    have hMbot : M ≠ ⊥ := fun h0 ↦ hne_bot (le_bot_iff.mp (h0 ▸ hle))
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨M, hMmax.isPrime, hMbot⟩
    refine ⟨v, ?_⟩
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hspan_norm : Ideal.absNorm (Ideal.span ({algebraMap ℤ (𝓞 F) pz} : Set (𝓞 F))) =
        p ^ Module.finrank ℤ (𝓞 F) := by
      rw [Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, Int.natAbs_pow,
        Int.natAbs_natCast]
    have hdvd_pow : Ideal.absNorm v.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 F) := by
      rw [← hspan_norm, hJ, map_mul]
      exact dvd_mul_right _ _
    have hgt := NumberField.HeightOneSpectrum.one_lt_absNorm v
    let q := (Ideal.absNorm v.asIdeal).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hgt.ne'
    have hq_dvd_v : q ∣ Ideal.absNorm v.asIdeal := Nat.minFac_dvd _
    have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd_v hdvd_pow)
    have hqp : p = q := (Nat.Prime.dvd_iff_eq hp hq_prime.ne_one).mp hq_dvd_p
    exact hqp ▸ hq_dvd_v
  let S : Finset ℕ := @Finset.univ (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) hfin |>.biUnion
    fun v ↦ (Ideal.absNorm v.asIdeal).primeFactors
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  obtain ⟨v, hdvd⟩ := hsurj p hp_prime
  have hmem : p ∈ S := by
    refine Finset.mem_biUnion.mpr ⟨v, @Finset.mem_univ _ hfin v, ?_⟩
    have hgt := NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

/-- **Infinitude of $F^\times / (F^\times)^m$ over a number field**: for every number field $F$ and
every integer $m \ge 2$, the Kummer quotient $F^\times / (F^\times)^m$ is infinite. -/
theorem infinite_kummerQuotient_of_two_le (F : Type*) [Field F] [NumberField F]
    {m : ℕ} (hm : 2 ≤ m) :
    Infinite (KummerQuotient m F) := by
  have _ : Infinite (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    infinite_heightOneSpectrum_numberField F
  refine Infinite.of_not_fintype fun hfin ↦ ?_
  let reps : KummerQuotient m F → Fˣ := fun q ↦ Quotient.out q
  let supp : KummerQuotient m F → Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    fun q ↦ {v | v.valuation F (reps q : F) ≠ 1}
  have hsupp_fin : ∀ q : KummerQuotient m F, (supp q).Finite := fun q ↦ by
    rcases IsFractionRing.div_surjective (𝓞 F) (reps q : F) with ⟨a, b, hb, hdiv⟩
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha_ne : a ≠ 0 := by
      rintro rfl
      simp only [map_zero, zero_div] at hdiv
      exact (reps q).ne_zero hdiv.symm
    have ha_fin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | a ∈ v.asIdeal}.Finite := by
      simp only [← Ideal.dvd_span_singleton]
      exact Ideal.finite_factors (by simp [ha_ne])
    have hb_fin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | b ∈ v.asIdeal}.Finite := by
      simp only [← Ideal.dvd_span_singleton]
      exact Ideal.finite_factors (by simp [hb_ne])
    refine (ha_fin.union hb_fin).subset fun v hv ↦ ?_
    by_contra hnot
    have ha_not : a ∉ v.asIdeal := fun ha_mem ↦ hnot (Or.inl ha_mem)
    have hb_not : b ∉ v.asIdeal := fun hb_mem ↦ hnot (Or.inr hb_mem)
    apply hv
    rw [← hdiv, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr ha_not,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hb_not, div_one]
  have _ : Finite (KummerQuotient m F) := @Finite.of_fintype _ hfin
  have hall_fin : (⋃ q : KummerQuotient m F, supp q).Finite := Set.finite_iUnion hsupp_fin
  obtain ⟨v, hv_not⟩ := Infinite.exists_notMem_finset hall_fin.toFinset
  have hv_one : ∀ q : KummerQuotient m F, v.valuation F (reps q : F) = 1 := fun q ↦ by
    by_contra hne
    exact hv_not (hall_fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨q, hne⟩))
  obtain ⟨π, hvπ⟩ := v.valuation_exists_uniformizer F
  have hπ0 : π ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvπ
    exact WithZero.coe_ne_zero hvπ.symm
  let uπ : Fˣ := Units.mk0 π hπ0
  let qπ : KummerQuotient m F := QuotientGroup.mk uπ
  have heq : QuotientGroup.mk (reps qπ) = qπ := Quotient.out_eq qπ
  obtain ⟨t, ht⟩ := QuotientGroup.eq.mp heq
  have huπ : uπ = reps qπ * t ^ m := by
    calc uπ = reps qπ * ((reps qπ)⁻¹ * uπ) := by group
      _ = reps qπ * t ^ m := by rw [← ht]; rfl
  have hval_eq : v.valuation F (uπ : F) =
      v.valuation F (reps qπ : F) * v.valuation F (t : F) ^ m := by
    have hcoe : (uπ : F) = (reps qπ : F) * (t : F) ^ m := by exact_mod_cast huπ
    rw [hcoe, map_mul, map_pow]
  rw [hv_one qπ, one_mul] at hval_eq
  have ht_ne : v.valuation F (t : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr t.ne_zero
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp ht_ne
  rw [← hk] at hval_eq
  have hπ_coe : (uπ : F) = π := rfl
  rw [hπ_coe, hvπ, ← WithZero.coe_pow] at hval_eq
  have hadd : (-1 : ℤ) = m * Multiplicative.toAdd k := by
    have hinj := WithZero.coe_inj.mp hval_eq
    have := congrArg Multiplicative.toAdd hinj
    simpa [toAdd_pow, zsmul_eq_mul, mul_comm] using this
  have hdvd : (m : ℤ) ∣ (-1 : ℤ) := ⟨Multiplicative.toAdd k, hadd⟩
  have hm1 : (m : ℤ) ≤ 1 := Int.le_of_dvd (by omega) (dvd_neg.mp hdvd)
  omega

/-- For every number field $F$ and every integer $m \ge 2$, the rational point set
$[\mathscr{P}(m)(F)]$ of the classifying stack $B\mu_m = \mathscr{P}(m)$ is infinite. -/
theorem infinite_weightedProjPts_dim_one_of_two_le (F : Type*) [Field F] [NumberField F]
    {m : ℕ} (hm : 2 ≤ m) :
    Infinite (WeightedProjPts (fun _ : Fin 1 ↦ m) F) :=
  have _ := infinite_kummerQuotient_of_two_le F hm
  Infinite.of_surjective (weightedProjPtsDimOneEquivKummer m F)
    (weightedProjPtsDimOneEquivKummer m F).surjective

end TorusDecomposition

/-! ### 4. Contravariant Scheme-Prestack Presentations over `Scheme.{u}` -/

section SchemePrestacks

universe u

/-- Contravariant presheaf $\mathbb{A}^n$ (`T ↦ (Fin n → Γ(T, ⊤))`) on `Scheme.{u}`. -/
noncomputable def affineSpacePresheaf (n : ℕ) : TauCeti.AlgebraicGeometry.SchemePresheaf.{u} where
  obj T := Fin n → Γ(T.unop, ⊤)
  map f := ↾fun x i ↦ f.unop.appTop (x i)
  map_id T := by
    ext x i
    change (Scheme.Hom.appTop (𝟙 T.unop)) (x i) = x i
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    ext x i
    change (g.unop ≫ f.unop).appTop (x i) = g.unop.appTop (f.unop.appTop (x i))
    rw [Scheme.Hom.comp_appTop]
    rfl

/-- Contravariant presheaf $\mathbb{A}^n \setminus \{0\}$ (`T ↦ PuncturedAffine n Γ(T, ⊤)`). -/
noncomputable def puncturedAffinePresheaf (n : ℕ) :
    TauCeti.AlgebraicGeometry.SchemePresheaf.{u} where
  obj T := PuncturedAffine n Γ(T.unop, ⊤)
  map {T₁ T₂} f := ↾fun x ↦ ⟨fun i ↦ f.unop.appTop (x.1 i), by
    have hmap : Set.range (fun i ↦ f.unop.appTop (x.1 i)) =
        f.unop.appTop.hom '' Set.range x.1 := by
      ext y; simp
    rw [hmap, ← Ideal.map_span, x.2, Ideal.map_top]⟩
  map_id T := by
    ext x i
    change (Scheme.Hom.appTop (𝟙 T.unop)) (x.1 i) = x.1 i
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    ext x i
    change (g.unop ≫ f.unop).appTop (x.1 i) = g.unop.appTop (f.unop.appTop (x.1 i))
    rw [Scheme.Hom.comp_appTop]
    rfl

/-- Contravariant presheaf $\mathbb{G}_m^n$ (`T ↦ (Fin n → Γ(T, ⊤)ˣ)`). -/
noncomputable def torusSpacePresheaf (n : ℕ) : TauCeti.AlgebraicGeometry.SchemePresheaf.{u} where
  obj T := Fin n → Γ(T.unop, ⊤)ˣ
  map f := ↾fun x i ↦ Units.map f.unop.appTop.hom.toMonoidHom (x i)
  map_id T := by
    ext x i
    change (Scheme.Hom.appTop (𝟙 T.unop)) (x i).val = (x i).val
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    ext x i
    change (g.unop ≫ f.unop).appTop (x i).val = g.unop.appTop (f.unop.appTop (x i).val)
    rw [Scheme.Hom.comp_appTop]
    rfl

/-- Weighted `PresheafAction` of $\mathbb{G}_m$ on $\mathbb{A}^n$. -/
@[instance_reducible]
noncomputable def weightedAffinePresheafAction {n : ℕ} (a : Fin n → ℕ) :
    PaperLib.AlgebraicGeometry.PresheafAction
      PaperLib.AlgebraicGeometry.gmPresheaf.{u} (affineSpacePresheaf.{u} n) where
  mulAction T := weightedAffineMulAction a Γ(T.unop, ⊤)
  map_smul {T₁ _} f (g : Γ(T₁.unop, ⊤)ˣ) (x : Fin n → Γ(T₁.unop, ⊤)) := by
    funext i
    change f.unop.appTop (g.val ^ a i * x i) =
      (Units.map f.unop.appTop.hom.toMonoidHom g).val ^ a i * f.unop.appTop (x i)
    simp

/-- Weighted `PresheafAction` of $\mathbb{G}_m$ on $\mathbb{A}^n \setminus \{0\}$. -/
@[instance_reducible]
noncomputable def weightedPuncturedPresheafAction {n : ℕ} (a : Fin n → ℕ) :
    PaperLib.AlgebraicGeometry.PresheafAction
      PaperLib.AlgebraicGeometry.gmPresheaf.{u} (puncturedAffinePresheaf.{u} n) where
  mulAction T := weightedPuncturedMulAction a Γ(T.unop, ⊤)
  map_smul {T₁ _} f (g : Γ(T₁.unop, ⊤)ˣ) (x : PuncturedAffine n Γ(T₁.unop, ⊤)) := by
    apply Subtype.ext
    funext i
    change f.unop.appTop (g.val ^ a i * x.1 i) =
      (Units.map f.unop.appTop.hom.toMonoidHom g).val ^ a i * f.unop.appTop (x.1 i)
    simp

/-- Weighted `PresheafAction` of $\mathbb{G}_m$ on $\mathbb{G}_m^n$. -/
@[instance_reducible]
noncomputable def weightedTorusPresheafAction {n : ℕ} (a : Fin n → ℕ) :
    PaperLib.AlgebraicGeometry.PresheafAction
      PaperLib.AlgebraicGeometry.gmPresheaf.{u} (torusSpacePresheaf.{u} n) where
  mulAction T :=
    { smul := fun (g : Γ(T.unop, ⊤)ˣ) (x : Fin n → Γ(T.unop, ⊤)ˣ) i ↦ g ^ a i * x i
      one_smul := fun (x : Fin n → Γ(T.unop, ⊤)ˣ) ↦ by
        funext i
        change (1 : Γ(T.unop, ⊤)ˣ) ^ a i * x i = x i
        rw [one_pow, one_mul]
      mul_smul := fun (g₁ g₂ : Γ(T.unop, ⊤)ˣ) (x : Fin n → Γ(T.unop, ⊤)ˣ) ↦ by
        funext i
        change (g₁ * g₂) ^ a i * x i = g₁ ^ a i * (g₂ ^ a i * x i)
        rw [mul_pow, mul_assoc] }
  map_smul {T₁ _} f (g : Γ(T₁.unop, ⊤)ˣ) (x : Fin n → Γ(T₁.unop, ⊤)ˣ) := by
    funext i
    apply Units.ext
    change f.unop.appTop (g.val ^ a i * (x i).val) =
      (Units.map f.unop.appTop.hom.toMonoidHom g).val ^ a i * f.unop.appTop (x i).val
    simp

/-- Completed weighted projective action prestack
$[\mathbb{A}^n /_{\mathbf{a}} \mathbb{G}_m]^{\mathrm{pre}}$. -/
noncomputable def weightedProjCompletePrestack {n : ℕ} (a : Fin n → ℕ) :
    TauCeti.AlgebraicGeometry.SchPseudofunctor.{u} :=
  @PaperLib.AlgebraicGeometry.actionPrestack
    PaperLib.AlgebraicGeometry.gmPresheaf.{u} (affineSpacePresheaf.{u} n)
    (weightedAffinePresheafAction.{u} a)

/-- Weighted projective action prestack
$[(\mathbb{A}^n \setminus \{0\}) /_{\mathbf{a}} \mathbb{G}_m]^{\mathrm{pre}}$. -/
noncomputable def weightedProjPrestack {n : ℕ} (a : Fin n → ℕ) :
    TauCeti.AlgebraicGeometry.SchPseudofunctor.{u} :=
  @PaperLib.AlgebraicGeometry.actionPrestack
    PaperLib.AlgebraicGeometry.gmPresheaf.{u} (puncturedAffinePresheaf.{u} n)
    (weightedPuncturedPresheafAction.{u} a)

/-- Weighted stacky torus action prestack
$[\mathbb{G}_m^n /_{\mathbf{a}} \mathbb{G}_m]^{\mathrm{pre}}$. -/
noncomputable def weightedStackyTorusPrestack {n : ℕ} (a : Fin n → ℕ) :
    TauCeti.AlgebraicGeometry.SchPseudofunctor.{u} :=
  @PaperLib.AlgebraicGeometry.actionPrestack
    PaperLib.AlgebraicGeometry.gmPresheaf.{u} (torusSpacePresheaf.{u} n)
    (weightedTorusPresheafAction.{u} a)

end SchemePrestacks

end AlgebraicGeometry
