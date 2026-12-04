module

public import PaperLib.AlgebraicGeometry.Real.ConjugationLength
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Projective Plane Curve Singularities, Real Inflections, and Non-Split Bitangents

For homogeneous plane polynomials $F \in K[X_0, X_1, X_2]$ ($K = \mathbb{R}, \mathbb{C}$), this
module develops the intrinsic differential-algebraic invariants underlying Klein's and Schuh's
reality formulas: projective line restrictions, first polars, Hessian bilinear and quadratic forms,
cubic directional derivatives, ordinary double points, complex singular loci and total node counts
$N(F)$, isolated real acnode loci and counts $n_0(F)$, real inflection loci and counts $i(F)$,
non-split bitangents $t_0(F)$, generic non-split bitangent simplicity, automatic degree-$\le 5$
simplicity, absence of complex line components on smooth curves, and the unconditional smooth conic
identity $2 t_0(F) + i(F) = 0$.

## Main declarations

* `MvPolynomial.restrictProjLine`, `MvPolynomial.firstPolar`, `MvPolynomial.hessianBilin`,
  `MvPolynomial.hessianQuad`, `MvPolynomial.cubicDirDeriv`: projective line restriction
  $F|_{u, w} \in K[X]$, first polar $P_w(F)$, Hessian bilinear/quadratic forms $H_F(v)$, $Q_F(v)$,
  and cubic directional derivative $D^3 F(v)(w)$, together with Euler identities and iterated
  derivative formulas along projective lines.
* `MvPolynomial.IsSingularPoint`, `MvPolynomial.IsOrdinaryNode`: singular points over commutative
  semirings and ordinary double points over $\mathbb{C}$ (nondegenerate Hessian on
  $T_{[v]}\mathbb{P}^2(\mathbb{C})$).
* `AlgebraicGeometry.projDualLine`, `AlgebraicGeometry.projComplexSingularSet`,
  `AlgebraicGeometry.totalNodeCount`, `AlgebraicGeometry.isolatedRealNodeSet`,
  `AlgebraicGeometry.isolatedRealNodeCount`, `AlgebraicGeometry.realFlexSet`,
  `AlgebraicGeometry.realFlexCount`: dual projective lines in $\mathbb{P}^2(\mathbb{R})$, complex
  singular locus $\mathrm{Sing}_{\mathbb{C}}(F)$ and count $N(F)$, isolated real acnode locus
  $\mathrm{Sing}_{\mathbb{R}, 0}(F)$ and count $n_0(F)$, and real inflection locus
  $\mathrm{Flex}_{\mathbb{R}}(F)$ and count $i(F)$.
* `AlgebraicGeometry.HasNonSplitBitangentOnLine`, `AlgebraicGeometry.nonSplitBitangentSet`,
  `AlgebraicGeometry.nonSplitBitangentCount`, `AlgebraicGeometry.HasGenericNonSplitBitangents`:
  non-split bitangents $\mathrm{Bit}_{\mathbb{R}, 0}(F)$, count $t_0(F)$, and generic non-split
  bitangent simplicity.
* `AlgebraicGeometry.nonSplitBitangentCount_eq_zero_of_lt_four`,
  `AlgebraicGeometry.hasGenericNonSplitBitangents_of_le_five`,
  `AlgebraicGeometry.no_complex_line_of_projComplexSingularSet_eq_empty`,
  `AlgebraicGeometry.klein_formula_of_conic`: standard Lean axioms low-degree vanishing and
  automatic
  simplicity, absence of complex lines on smooth curves of degree $d \ge 2$, and the unconditional
  Klein formula for smooth conics ($d = 2$).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Polynomial

namespace MvPolynomial

section PolarsAndLineRestrictions

/-- Evaluate a homogeneous polynomial at a scalar multiple: $F(c \cdot v) = c^d F(v)$. -/
theorem isHomogeneous_eval_smul {R σ : Type*} [CommSemiring R] {F : MvPolynomial σ R} {d : ℕ}
    (hF : F.IsHomogeneous d) (c : R) (v : σ → R) :
    eval (c • v) F = c ^ d * eval v F := by
  classical
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp only [eval_add, hp, hq, mul_add]
  | monomial m r hm =>
    have hdeg : (∑ i ∈ m.support, m i) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hm
    simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod]
    rw [Finset.prod_congr rfl (fun i _ ↦ mul_pow c (v i) (m i)), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
    ring

/-- Restrict a trivariate polynomial $F \in K[X_0, X_1, X_2]$ to the affine line
$t \mapsto u + t \cdot w$, yielding a univariate polynomial in $K[X]$. -/
noncomputable def restrictProjLine {K : Type*} [CommSemiring K] (F : MvPolynomial (Fin 3) K)
    (u w : Fin 3 → K) : K[X] :=
  eval₂ Polynomial.C (fun i ↦ Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) F

/-- Definitional unfolding of `MvPolynomial.restrictProjLine`. -/
theorem restrictProjLine_def {K : Type*} [CommSemiring K] (F : MvPolynomial (Fin 3) K)
    (u w : Fin 3 → K) :
    restrictProjLine F u w =
      eval₂ Polynomial.C (fun i ↦ Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) F := rfl

/-- Evaluating `restrictProjLine F u w` at $t \in K$ equals evaluating $F$ at $u + t \cdot w$. -/
@[simp]
theorem eval_restrictProjLine {K : Type*} [CommSemiring K] (F : MvPolynomial (Fin 3) K)
    (u w : Fin 3 → K) (t : K) :
    (restrictProjLine F u w).eval t = eval (u + t • w) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [restrictProjLine]
  | add p q hp hq =>
    simp only [restrictProjLine, eval₂_add, Polynomial.eval_add, map_add]
    rw [← restrictProjLine, ← restrictProjLine, hp, hq]
  | mul_X p i hp =>
    simp only [restrictProjLine, eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X]
    rw [← restrictProjLine, hp]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `restrictProjLine` commutes with ring homomorphisms. -/
theorem map_restrictProjLine {K L : Type*} [CommSemiring K] [CommSemiring L] (f : K →+* L)
    (F : MvPolynomial (Fin 3) K) (u w : Fin 3 → K) :
    (restrictProjLine F u w).map f =
      restrictProjLine (MvPolynomial.map f F) (f ∘ u) (f ∘ w) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [restrictProjLine]
  | add p q hp hq =>
    simp only [restrictProjLine, eval₂_add, Polynomial.map_add, _root_.map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [restrictProjLine, eval₂_mul, eval₂_X, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X, _root_.map_mul, map_X, Function.comp_apply] at hp ⊢
    rw [hp]

private theorem coeff_prod_affine_linear {K : Type*} [CommSemiring K] (u w : Fin 3 → K)
    (m : Fin 3 →₀ ℕ) :
    (∏ i : Fin 3, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i).natDegree ≤
        ∑ i : Fin 3, m i ∧
      (∏ i : Fin 3, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i).coeff
          (∑ i : Fin 3, m i) = ∏ i : Fin 3, w i ^ m i := by
  have hfac : ∀ i : Fin 3,
      ((Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i).natDegree ≤ m i ∧
      ((Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i).coeff (m i) =
        w i ^ m i := fun i ↦ by
    have hdeg1 : (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    refine ⟨?_, ?_⟩
    · simpa using Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (m i) hdeg1)
    · simpa only [mul_one, show (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X).coeff 1 =
        w i by simp] using Polynomial.coeff_pow_of_natDegree_le hdeg1 (m := m i)
  have hprod : ∀ s : Finset (Fin 3),
      (∏ i ∈ s, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i).natDegree ≤
          ∑ i ∈ s, m i ∧
        (∏ i ∈ s, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i).coeff
            (∑ i ∈ s, m i) = ∏ i ∈ s, w i ^ m i := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add (hfac a).1 ih.1),
        by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hfac a).1 ih.1, (hfac a).2, ih.2]⟩
  exact hprod Finset.univ

/-- For homogeneous $F$ of degree $d$, the degree-$d$ coefficient of `restrictProjLine F u w`
equals $F(w)$ and all higher coefficients vanish. -/
theorem coeff_restrictProjLine_eq_eval {K : Type*} [CommSemiring K] {F : MvPolynomial (Fin 3) K}
    {d : ℕ} (hF : F.IsHomogeneous d) (u w : Fin 3 → K) :
    (restrictProjLine F u w).coeff d = eval w F ∧
      ∀ k > d, (restrictProjLine F u w).coeff k = 0 := by
  classical
  have hsum_deg : ∀ m ∈ F.support, (∑ i : Fin 3, m i) = d := fun m hm ↦ by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hF (mem_support_iff.mp hm)
  rw [restrictProjLine, eval₂_eq', eval_eq']
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    change (Polynomial.C (F.coeff m) * _).coeff d = _
    rw [Polynomial.coeff_C_mul, ← hsum_deg m hm, (coeff_prod_affine_linear u w m).2]
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    change (Polynomial.C (F.coeff m) * _).coeff k = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    exact ((coeff_prod_affine_linear u w m).1.trans_eq (hsum_deg m hm)).trans_lt hk

/-- If $F$ is homogeneous of degree $d$, `(restrictProjLine F u w).natDegree ≤ d`. -/
theorem natDegree_restrictProjLine_le {K : Type*} [CommSemiring K] {F : MvPolynomial (Fin 3) K}
    {d : ℕ} (hF : F.IsHomogeneous d) (u w : Fin 3 → K) :
    (restrictProjLine F u w).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (coeff_restrictProjLine_eq_eval hF u w).2

/-- If $F$ is homogeneous of degree $d$ and $F(w) \neq 0$, then `restrictProjLine F u w` is nonzero
of degree $d$. -/
theorem natDegree_restrictProjLine_eq {K : Type*} [CommSemiring K] {F : MvPolynomial (Fin 3) K}
    {d : ℕ} (hF : F.IsHomogeneous d) {u w : Fin 3 → K} (hw : eval w F ≠ 0) :
    (restrictProjLine F u w).natDegree = d ∧ restrictProjLine F u w ≠ 0 := by
  have hcoeff := (coeff_restrictProjLine_eq_eval hF u w).1
  refine ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_restrictProjLine_le hF u w)
    (by simpa [hcoeff] using hw), fun h0 ↦ hw ?_⟩
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact hcoeff.symm

/-- The **first polar polynomial** $P_a(F) = \sum_{i \in \sigma} a_i \partial_i F$. -/
noncomputable def firstPolar {σ K : Type*} [Fintype σ] [CommSemiring K] (a : σ → K)
    (F : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ i : σ, C (a i) * pderiv i F

/-- Definitional unfolding of `MvPolynomial.firstPolar`. -/
theorem firstPolar_def {σ K : Type*} [Fintype σ] [CommSemiring K] (a : σ → K)
    (F : MvPolynomial σ K) :
    firstPolar a F = ∑ i : σ, C (a i) * pderiv i F := rfl

/-- Evaluating `firstPolar a F` at $x$ computes $\sum_i a_i (\partial_i F)(x)$. -/
@[simp]
theorem eval_firstPolar {σ K : Type*} [Fintype σ] [CommSemiring K] (a x : σ → K)
    (F : MvPolynomial σ K) :
    eval x (firstPolar a F) = ∑ i : σ, a i * eval x (pderiv i F) := by
  simp [firstPolar, map_sum]

/-- `firstPolar` commutes with ring homomorphisms. -/
theorem map_firstPolar {σ K L : Type*} [Fintype σ] [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (a : σ → K) (F : MvPolynomial σ K) :
    MvPolynomial.map f (firstPolar a F) = firstPolar (f ∘ a) (MvPolynomial.map f F) := by
  simp [firstPolar, map_sum, pderiv_map]

/-- If $F$ is homogeneous of degree $d$, `firstPolar a F` is homogeneous of degree $d - 1$. -/
theorem isHomogeneous_firstPolar {σ K : Type*} [Fintype σ] [CommSemiring K]
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) (a : σ → K) :
    (firstPolar a F).IsHomogeneous (d - 1) := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa only [zero_add] using (isHomogeneous_C σ (a i)).mul hF.pderiv

/-- **Euler's Homogeneous Identity**: $P_x(F)(x) = d \cdot F(x)$ for $F$ homogeneous of degree
$d$. -/
theorem eval_firstPolar_self {σ K : Type*} [Fintype σ] [CommSemiring K] {F : MvPolynomial σ K}
    {d : ℕ} (hF : F.IsHomogeneous d) (x : σ → K) :
    eval x (firstPolar x F) = d • eval x F := by
  have heuler := congr_arg (eval x) hF.sum_X_mul_pderiv
  simpa [map_sum, eval_firstPolar] using heuler

/-- Derivative of `restrictProjLine F u w` evaluated at $t$ equals $P_w(F)(u + t \cdot w)$. -/
theorem eval_derivative_restrictProjLine {K : Type*} [CommSemiring K] (F : MvPolynomial (Fin 3) K)
    (u w : Fin 3 → K) (t : K) :
    (Polynomial.derivative (restrictProjLine F u w)).eval t =
      eval (u + t • w) (firstPolar w F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [restrictProjLine, firstPolar]
  | add p q hp hq =>
    simp only [restrictProjLine, eval₂_add, Polynomial.eval_add, firstPolar, map_add, mul_add,
      Finset.sum_add_distrib]
    rw [← restrictProjLine, ← restrictProjLine, hp, hq]
    simp [firstPolar]
  | mul_X p j hp =>
    have hfp : firstPolar w (p * X j) = firstPolar w p * X j + C (w j) * p := by
      simp only [firstPolar, pderiv_mul, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.sum_mul, mul_assoc]
      · exact (Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (by simp)
    rw [hfp, restrictProjLine, eval₂_mul, eval₂_X, ← restrictProjLine,
      Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_C_mul_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, eval_restrictProjLine]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Polynomial identity: the derivative of `restrictProjLine F u w` is the restriction of
`firstPolar w F` when `K` has characteristic zero (`Infinite K` domain). -/
theorem derivative_restrictProjLine {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    (F : MvPolynomial (Fin 3) K) (u w : Fin 3 → K) :
    Polynomial.derivative (restrictProjLine F u w) = restrictProjLine (firstPolar w F) u w := by
  apply Polynomial.funext
  intro t
  rw [eval_derivative_restrictProjLine, eval_restrictProjLine]

/-- Hessian symmetric bilinear form $H_F(v)(w_1, w_2) = \sum_{i, j} w_{1, i} w_{2, j}
(\partial_i \partial_j F)(v)$ of $F$ at $v$. -/
noncomputable def hessianBilin {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w₁ w₂ : σ → K) : K :=
  eval v (firstPolar w₁ (firstPolar w₂ F))

/-- Definitional unfolding of `MvPolynomial.hessianBilin`. -/
theorem hessianBilin_def {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w₁ w₂ : σ → K) :
    hessianBilin F v w₁ w₂ = eval v (firstPolar w₁ (firstPolar w₂ F)) := rfl

/-- Explicit double-sum expansion of `hessianBilin`. -/
theorem hessianBilin_eq_sum {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w₁ w₂ : σ → K) :
    hessianBilin F v w₁ w₂ =
      ∑ i : σ, ∑ j : σ, w₁ i * w₂ j * eval v (pderiv i (pderiv j F)) := by
  simp only [hessianBilin, firstPolar, _root_.map_sum, pderiv_C_mul, eval_mul, eval_C,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of `hessianBilin`. -/
theorem hessianBilin_symm {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w₁ w₂ : σ → K) :
    hessianBilin F v w₁ w₂ = hessianBilin F v w₂ w₁ := by
  rw [hessianBilin_eq_sum, hessianBilin_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_comm]
  ring

/-- Hessian quadratic form $Q_F(v)(w) = H_F(v)(w, w)$ of $F$ at $v$ along $w$. -/
noncomputable def hessianQuad {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w : σ → K) : K :=
  hessianBilin F v w w

/-- Definitional unfolding of `MvPolynomial.hessianQuad`. -/
theorem hessianQuad_def {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w : σ → K) :
    hessianQuad F v w = hessianBilin F v w w := rfl

/-- Cubic directional derivative $D^3 F(v)(w) = P_w(P_w(P_w(F)))(v)$ of $F$ at $v$ along $w$. -/
noncomputable def cubicDirDeriv {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w : σ → K) : K :=
  eval v (firstPolar w (firstPolar w (firstPolar w F)))

/-- Definitional unfolding of `MvPolynomial.cubicDirDeriv`. -/
theorem cubicDirDeriv_def {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w : σ → K) :
    cubicDirDeriv F v w = eval v (firstPolar w (firstPolar w (firstPolar w F))) := rfl

/-- Explicit triple-sum expansion of `cubicDirDeriv`. -/
theorem cubicDirDeriv_eq_sum {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (v w : σ → K) :
    cubicDirDeriv F v w =
      ∑ i : σ, ∑ j : σ, ∑ k : σ,
        w i * w j * w k * eval v (pderiv i (pderiv j (pderiv k F))) := by
  simp only [cubicDirDeriv, firstPolar, _root_.map_sum, pderiv_C_mul, eval_mul, eval_C,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- Homogeneity scaling of `hessianBilin`: $H_F(c \cdot v)(w_1, w_2) = c^{d - 2} H_F(v)(w_1, w_2)$.
-/
theorem hessianBilin_smul_left {σ K : Type*} [Fintype σ] [CommSemiring K] {F : MvPolynomial σ K}
    {d : ℕ} (hF : F.IsHomogeneous d) (c : K) (v w₁ w₂ : σ → K) :
    hessianBilin F (c • v) w₁ w₂ = c ^ (d - 2) * hessianBilin F v w₁ w₂ := by
  simpa [hessianBilin, Nat.sub_sub] using
    isHomogeneous_eval_smul (isHomogeneous_firstPolar (isHomogeneous_firstPolar hF w₂) w₁) c v

/-- Homogeneity scaling of `hessianQuad`: $Q_F(c \cdot v)(w) = c^{d - 2} Q_F(v)(w)$. -/
theorem hessianQuad_smul_left {σ K : Type*} [Fintype σ] [CommSemiring K] {F : MvPolynomial σ K}
    {d : ℕ} (hF : F.IsHomogeneous d) (c : K) (v w : σ → K) :
    hessianQuad F (c • v) w = c ^ (d - 2) * hessianQuad F v w :=
  hessianBilin_smul_left hF c v w w

/-- Homogeneity scaling of `hessianQuad` in the direction argument:
$Q_F(v)(c \cdot w) = c^2 Q_F(v)(w)$. -/
theorem hessianQuad_smul_right {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (c : K) (v w : σ → K) :
    hessianQuad F v (c • w) = c ^ 2 * hessianQuad F v w := by
  simp only [hessianQuad, hessianBilin_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Homogeneity scaling of `cubicDirDeriv` at the basepoint:
$D^3 F(c \cdot v)(w) = c^{d - 3} D^3 F(v)(w)$. -/
theorem cubicDirDeriv_smul_left {σ K : Type*} [Fintype σ] [CommSemiring K] {F : MvPolynomial σ K}
    {d : ℕ} (hF : F.IsHomogeneous d) (c : K) (v w : σ → K) :
    cubicDirDeriv F (c • v) w = c ^ (d - 3) * cubicDirDeriv F v w := by
  have hhom := isHomogeneous_firstPolar
    (isHomogeneous_firstPolar (isHomogeneous_firstPolar hF w) w) w
  simpa [cubicDirDeriv, show d - 1 - 1 - 1 = d - 3 by omega] using
    isHomogeneous_eval_smul hhom c v

/-- Homogeneity scaling of `cubicDirDeriv` in the direction argument:
$D^3 F(v)(c \cdot w) = c^3 D^3 F(v)(w)$. -/
theorem cubicDirDeriv_smul_right {σ K : Type*} [Fintype σ] [CommSemiring K] (F : MvPolynomial σ K)
    (c : K) (v w : σ → K) :
    cubicDirDeriv F v (c • w) = c ^ 3 * cubicDirDeriv F v w := by
  simp only [cubicDirDeriv_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- Euler's identity for the Hessian: $H_F(v)(v, w) = (d - 1) \cdot P_w(F)(v)$. -/
theorem hessianBilin_self_left {σ K : Type*} [Fintype σ] [CommSemiring K] {F : MvPolynomial σ K}
    {d : ℕ} (hF : F.IsHomogeneous d) (v w : σ → K) :
    hessianBilin F v v w = (d - 1) • eval v (firstPolar w F) :=
  eval_firstPolar_self (isHomogeneous_firstPolar hF w) v

/-- Second derivative of `restrictProjLine F u w` at $t = 0$ equals `hessianQuad F u w`. -/
theorem eval_derivative_two_restrictProjLine_zero {K : Type*} [CommRing K] [IsDomain K]
    [Infinite K] (F : MvPolynomial (Fin 3) K) (u w : Fin 3 → K) :
    (Polynomial.derivative (Polynomial.derivative (restrictProjLine F u w))).eval 0 =
      hessianQuad F u w := by
  rw [derivative_restrictProjLine, derivative_restrictProjLine, eval_restrictProjLine]
  simp [hessianQuad, hessianBilin]

/-- Third derivative of `restrictProjLine F u w` at $t = 0$ equals `cubicDirDeriv F u w`. -/
theorem eval_derivative_three_restrictProjLine_zero {K : Type*} [CommRing K] [IsDomain K]
    [Infinite K] (F : MvPolynomial (Fin 3) K) (u w : Fin 3 → K) :
    (Polynomial.derivative
      (Polynomial.derivative (Polynomial.derivative (restrictProjLine F u w)))).eval 0 =
      cubicDirDeriv F u w := by
  rw [derivative_restrictProjLine, derivative_restrictProjLine, derivative_restrictProjLine,
    eval_restrictProjLine]
  simp [cubicDirDeriv]

/-- A point $x : \sigma \to K$ is a **singular point** of $F \in K[\sigma]$ if $F(x) = 0$ and all
partial derivatives $(\partial_i F)(x)$ vanish. -/
def IsSingularPoint {σ K : Type*} [CommSemiring K] (F : MvPolynomial σ K) (x : σ → K) : Prop :=
  eval x F = 0 ∧ ∀ i : σ, eval x (pderiv i F) = 0

/-- Definitional unfolding of `MvPolynomial.IsSingularPoint`. -/
@[simp]
theorem isSingularPoint_iff {σ K : Type*} [CommSemiring K] (F : MvPolynomial σ K) (x : σ → K) :
    IsSingularPoint F x ↔ eval x F = 0 ∧ ∀ i : σ, eval x (pderiv i F) = 0 := Iff.rfl

/-- Every first polar vanishes at any singular point. -/
theorem IsSingularPoint.eval_firstPolar_eq_zero {σ K : Type*} [Fintype σ] [CommSemiring K]
    {F : MvPolynomial σ K} {x : σ → K} (hx : IsSingularPoint F x) (a : σ → K) :
    eval x (firstPolar a F) = 0 := by
  rw [eval_firstPolar]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hx.2 i, mul_zero]

/-- Projective invariance of `IsSingularPoint` under nonzero scalar multiplication. -/
theorem isSingularPoint_smul_of_isHomogeneous {σ K : Type*} [CommRing K] [NoZeroDivisors K]
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) {c : K} (hc : c ≠ 0) {v : σ → K} :
    IsSingularPoint F (c • v) ↔ IsSingularPoint F v := by
  simp only [isSingularPoint_iff, isHomogeneous_eval_smul hF c v]
  refine ⟨fun ⟨h0, hd⟩ ↦ ⟨(mul_eq_zero.mp h0).resolve_left (pow_ne_zero d hc), fun i ↦ ?_⟩,
    fun ⟨h0, hd⟩ ↦ ⟨by rw [h0, mul_zero], fun i ↦ ?_⟩⟩
  · have hi := hd i
    rw [isHomogeneous_eval_smul hF.pderiv c v] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero (d - 1) hc)
  · rw [isHomogeneous_eval_smul hF.pderiv c v, hd i, mul_zero]

/-- A vector $v \in \mathbb{C}^3$ is an **ordinary double point** (ordinary node) of
$F \in \mathbb{C}[X_0, X_1, X_2]$ if $v$ is a singular point of $F$ whose complex Hessian kernel is
contained in $\mathbb{C} \cdot v$. -/
def IsOrdinaryNode (F : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) : Prop :=
  IsSingularPoint F v ∧
    ∀ w : Fin 3 → ℂ,
      (∀ i : Fin 3, ∑ j : Fin 3, eval v (pderiv i (pderiv j F)) * w j = 0) →
      ∃ c : ℂ, w = c • v

/-- Definitional unfolding of `MvPolynomial.IsOrdinaryNode`. -/
@[simp]
theorem isOrdinaryNode_iff (F : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    IsOrdinaryNode F v ↔
      IsSingularPoint F v ∧
        ∀ w : Fin 3 → ℂ,
          (∀ i : Fin 3, ∑ j : Fin 3, eval v (pderiv i (pderiv j F)) * w j = 0) →
          ∃ c : ℂ, w = c • v := Iff.rfl

/-- Projective invariance of `IsOrdinaryNode` under nonzero complex scalar multiplication. -/
theorem isOrdinaryNode_smul_of_isHomogeneous {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) {c : ℂ} (hc : c ≠ 0) {v : Fin 3 → ℂ} :
    IsOrdinaryNode F (c • v) ↔ IsOrdinaryNode F v := by
  have hhess : ∀ (w : Fin 3 → ℂ) (i : Fin 3),
      (∑ j : Fin 3, eval (c • v) (pderiv i (pderiv j F)) * w j) =
      c ^ (d - 1 - 1) * ∑ j : Fin 3, eval v (pderiv i (pderiv j F)) * w j := fun w i ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [isHomogeneous_eval_smul hF.pderiv.pderiv c v, mul_assoc]
  rw [isOrdinaryNode_iff, isOrdinaryNode_iff, isSingularPoint_smul_of_isHomogeneous hF hc]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h w fun i ↦ by rw [hhess, hw i, mul_zero]
    exact ⟨a * c, by rw [ha, smul_smul]⟩
  · obtain ⟨a, ha⟩ := h w fun i ↦
      (mul_eq_zero.mp ((hhess w i).symm.trans (hw i))).resolve_left (pow_ne_zero _ hc)
    exact ⟨a * c⁻¹, by rw [ha, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

end PolarsAndLineRestrictions

end MvPolynomial

namespace AlgebraicGeometry

open MvPolynomial Polynomial

section PlaneCurveInvariants

private theorem eval_map_ofReal (v : Fin 3 → ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    eval (Complex.ofRealHom ∘ v) (MvPolynomial.map (algebraMap ℝ ℂ) p) = (eval v p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Dual projective line $L(\ell) = \{[x] \in \mathbb{P}^2(\mathbb{R}) \mid
\sum_{i=0}^2 a_i x_i = 0\}$ associated to $\ell = [a] \in \mathbb{P}^2(\mathbb{R})$. -/
def projDualLine (ℓ : ℙ ℝ (Fin 3 → ℝ)) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∀ (a x : Fin 3 → ℝ) (ha : a ≠ 0) (hx : x ≠ 0),
    Projectivization.mk ℝ a ha = ℓ → Projectivization.mk ℝ x hx = p → ∑ i : Fin 3, a i * x i = 0}

/-- Definitional unfolding of `AlgebraicGeometry.projDualLine`. -/
theorem projDualLine_def (ℓ : ℙ ℝ (Fin 3 → ℝ)) :
    projDualLine ℓ =
      {p | ∀ (a x : Fin 3 → ℝ) (ha : a ≠ 0) (hx : x ≠ 0),
        Projectivization.mk ℝ a ha = ℓ → Projectivization.mk ℝ x hx = p →
          ∑ i : Fin 3, a i * x i = 0} := rfl

/-- Coordinate membership in `projDualLine`. -/
@[simp]
theorem mem_projDualLine_mk {a x : Fin 3 → ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    Projectivization.mk ℝ x hx ∈ projDualLine (Projectivization.mk ℝ a ha) ↔
      ∑ i : Fin 3, a i * x i = 0 := by
  refine ⟨fun h ↦ h a x ha hx rfl rfl, fun h0 a' x' ha' hx' hℓ hp ↦ ?_⟩
  obtain ⟨ca, hca⟩ := (Projectivization.mk_eq_mk_iff' ℝ a' a ha' ha).mp hℓ
  obtain ⟨cx, hcx⟩ := (Projectivization.mk_eq_mk_iff' ℝ x' x hx' hx).mp hp
  have hsum : (∑ i : Fin 3, a' i * x' i) = ca * cx * ∑ i : Fin 3, a i * x i := by
    rw [← hca, ← hcx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, h0, mul_zero]

/-- Complex projective singular locus $\mathrm{Sing}_{\mathbb{C}}(F) \subseteq
\mathbb{P}^2(\mathbb{C})$ of $F \in \mathbb{R}[X_0, X_1, X_2]$. -/
def projComplexSingularSet (F : MvPolynomial (Fin 3) ℝ) : Set (ℙ ℂ (Fin 3 → ℂ)) :=
  {p | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
    p = Projectivization.mk ℂ v hv → IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F) v}

/-- Definitional unfolding of `AlgebraicGeometry.projComplexSingularSet`. -/
theorem projComplexSingularSet_def (F : MvPolynomial (Fin 3) ℝ) :
    projComplexSingularSet F =
      {p | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
        p = Projectivization.mk ℂ v hv →
          IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F) v} := rfl

/-- Coordinate membership in `projComplexSingularSet F` for homogeneous $F$. -/
theorem mem_projComplexSingularSet_mk {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ projComplexSingularSet F ↔
      IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F) v := by
  refine ⟨fun h ↦ h v hv rfl, fun hsing w hw hmk ↦ ?_⟩
  have hFC : (MvPolynomial.map (algebraMap ℝ ℂ) F).IsHomogeneous d := hF.map (algebraMap ℝ ℂ)
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).mp hmk
  have hc0 : c ≠ 0 := fun h0 ↦ hv (by rw [← hc, h0, zero_smul])
  rw [← hc] at hsing
  exact (isSingularPoint_smul_of_isHomogeneous hFC hc0).mp hsing

/-- Total number $N(F) = |\mathrm{Sing}_{\mathbb{C}}(F)|$ of complex singular points of $F$. -/
noncomputable def totalNodeCount (F : MvPolynomial (Fin 3) ℝ) : ℕ :=
  (projComplexSingularSet F).ncard

/-- Definitional unfolding of `AlgebraicGeometry.totalNodeCount`. -/
theorem totalNodeCount_def (F : MvPolynomial (Fin 3) ℝ) :
    totalNodeCount F = (projComplexSingularSet F).ncard := rfl

/-- Locus $\mathrm{Sing}_{\mathbb{R}, 0}(F) \subseteq \mathbb{P}^2(\mathbb{R})$ of isolated real
singular points (acnodes) of $F$, characterized by singular points with anisotropic real Hessian.
-/
def isolatedRealNodeSet (F : MvPolynomial (Fin 3) ℝ) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0),
    p = Projectivization.mk ℝ v hv →
      IsSingularPoint F v ∧ ∀ w : Fin 3 → ℝ, hessianQuad F v w = 0 → ∃ c : ℝ, w = c • v}

/-- Definitional unfolding of `AlgebraicGeometry.isolatedRealNodeSet`. -/
theorem isolatedRealNodeSet_def (F : MvPolynomial (Fin 3) ℝ) :
    isolatedRealNodeSet F =
      {p | ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0),
        p = Projectivization.mk ℝ v hv →
          IsSingularPoint F v ∧ ∀ w : Fin 3 → ℝ, hessianQuad F v w = 0 → ∃ c : ℝ, w = c • v} :=
  rfl

/-- Coordinate membership in `isolatedRealNodeSet F` for homogeneous $F$. -/
theorem mem_isolatedRealNodeSet_mk {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ isolatedRealNodeSet F ↔
      IsSingularPoint F v ∧ ∀ w : Fin 3 → ℝ, hessianQuad F v w = 0 → ∃ c : ℝ, w = c • v := by
  refine ⟨fun h ↦ h v hv rfl, fun ⟨hsing, haniso⟩ u hu hmk ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ v u hv hu).mp hmk
  have hc0 : c ≠ 0 := fun h0 ↦ hv (by rw [← hc, h0, zero_smul])
  rw [← hc] at hsing
  refine ⟨(isSingularPoint_smul_of_isHomogeneous hF hc0).mp hsing, fun w hw ↦ ?_⟩
  have hvw : hessianQuad F v w = 0 := by
    rw [← hc, hessianQuad_smul_left hF c u w, hw, mul_zero]
  obtain ⟨a, ha⟩ := haniso w hvw
  exact ⟨a * c, by rw [ha, ← hc, smul_smul]⟩

/-- Number $n_0(F) = |\mathrm{Sing}_{\mathbb{R}, 0}(F)|$ of isolated real nodes (acnodes) of $F$.
-/
noncomputable def isolatedRealNodeCount (F : MvPolynomial (Fin 3) ℝ) : ℕ :=
  (isolatedRealNodeSet F).ncard

/-- Definitional unfolding of `AlgebraicGeometry.isolatedRealNodeCount`. -/
theorem isolatedRealNodeCount_def (F : MvPolynomial (Fin 3) ℝ) :
    isolatedRealNodeCount F = (isolatedRealNodeSet F).ncard := rfl

/-- Every real singular point embeds via `Projectivization.embedReal` into
`projComplexSingularSet F`. -/
theorem embedReal_mem_projComplexSingularSet_of_isSingularPoint {F : MvPolynomial (Fin 3) ℝ}
    {d : ℕ} (hF : F.IsHomogeneous d) {v : Fin 3 → ℝ} (hv : v ≠ 0) (hs : IsSingularPoint F v) :
    Projectivization.embedReal (Projectivization.mk ℝ v hv) ∈ projComplexSingularSet F := by
  rw [Projectivization.embedReal_mk, mem_projComplexSingularSet_mk hF, isSingularPoint_iff]
  rw [isSingularPoint_iff] at hs
  refine ⟨by rw [eval_map_ofReal, hs.1, Complex.ofReal_zero], fun i ↦ ?_⟩
  rw [pderiv_map, eval_map_ofReal, hs.2 i, Complex.ofReal_zero]

/-- Real inflection locus $\mathrm{Flex}_{\mathbb{R}}(F) \subseteq \mathbb{P}^2(\mathbb{R})$ of
smooth real points admitting a tangent direction with vanishing Hessian quadratic form. -/
def realFlexSet (F : MvPolynomial (Fin 3) ℝ) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0),
    p = Projectivization.mk ℝ v hv →
      eval v F = 0 ∧ ¬ IsSingularPoint F v ∧
        ∃ w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] ∧
          eval v (firstPolar w F) = 0 ∧ hessianQuad F v w = 0}

/-- Definitional unfolding of `AlgebraicGeometry.realFlexSet`. -/
theorem realFlexSet_def (F : MvPolynomial (Fin 3) ℝ) :
    realFlexSet F =
      {p | ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0),
        p = Projectivization.mk ℝ v hv →
          eval v F = 0 ∧ ¬ IsSingularPoint F v ∧
            ∃ w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] ∧
              eval v (firstPolar w F) = 0 ∧ hessianQuad F v w = 0} := rfl

private theorem linearIndependent_smul_left {K : Type*} [Field K] {v w : Fin 3 → K} {c : K}
    (hc : c ≠ 0) (hli : LinearIndependent K ![v, w]) :
    LinearIndependent K ![c • v, w] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hsum : ∑ k : Fin 2, (![g 0 * c, g 1] k) • (![v, w] k) = 0 := by
    simpa [Fin.sum_univ_two, mul_smul] using hg
  have h0 := Fintype.linearIndependent_iff.mp hli ![g 0 * c, g 1] hsum
  fin_cases i
  · exact (mul_eq_zero.mp (by simpa using h0 0)).resolve_right hc
  · simpa using h0 1

/-- Coordinate membership in `realFlexSet F` for homogeneous $F$. -/
theorem mem_realFlexSet_mk {F : MvPolynomial (Fin 3) ℝ} {d : ℕ} (hF : F.IsHomogeneous d)
    (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ realFlexSet F ↔
      eval v F = 0 ∧ ¬ IsSingularPoint F v ∧
        ∃ w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] ∧
          eval v (firstPolar w F) = 0 ∧ hessianQuad F v w = 0 := by
  refine ⟨fun h ↦ h v hv rfl, fun ⟨hvF, hsm, w, hli, hpol, hhess⟩ u hu hmk ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ v u hv hu).mp hmk
  have hc0 : c ≠ 0 := fun h0 ↦ hv (by rw [← hc, h0, zero_smul])
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have huv : u = c⁻¹ • v := by rw [← hc, inv_smul_smul₀ hc0]
  refine ⟨?_, ?_, w, ?_, ?_, ?_⟩
  · rw [huv, isHomogeneous_eval_smul hF, hvF, mul_zero]
  · rw [huv, isSingularPoint_smul_of_isHomogeneous hF hcinv]
    exact hsm
  · rw [huv]
    exact linearIndependent_smul_left hcinv hli
  · rw [huv, isHomogeneous_eval_smul (isHomogeneous_firstPolar hF w), hpol, mul_zero]
  · rw [huv, hessianQuad_smul_left hF, hhess, mul_zero]

/-- Number $i(F) = |\mathrm{Flex}_{\mathbb{R}}(F)|$ of real inflection points of $F$. -/
noncomputable def realFlexCount (F : MvPolynomial (Fin 3) ℝ) : ℕ :=
  (realFlexSet F).ncard

/-- Definitional unfolding of `AlgebraicGeometry.realFlexCount`. -/
theorem realFlexCount_def (F : MvPolynomial (Fin 3) ℝ) :
    realFlexCount F = (realFlexSet F).ncard := rfl

/-- A real dual point $\ell \in \mathbb{P}^2(\mathbb{R})$ defines a **non-split bitangent** of $F$
if $L(\ell)$ is spanned by linearly independent vectors $u, w \in \mathbb{R}^3 \setminus \{0\}$
with $F(w) \neq 0$ such that $(F|_{u, w})_{\mathbb{C}}$ has a non-real root $z \in \mathbb{C}
\setminus \mathbb{R}$ of multiplicity $\ge 2$ at which $F_{\mathbb{C}}$ is smooth. -/
def HasNonSplitBitangentOnLine (F : MvPolynomial (Fin 3) ℝ) (ℓ : ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  ∃ (u w : Fin 3 → ℝ) (hu : u ≠ 0) (hw : w ≠ 0),
    Projectivization.mk ℝ u hu ∈ projDualLine ℓ ∧
    Projectivization.mk ℝ w hw ∈ projDualLine ℓ ∧
    LinearIndependent ℝ ![u, w] ∧
    eval w F ≠ 0 ∧
    ∃ z : ℂ, z.im ≠ 0 ∧
      2 ≤ ((restrictProjLine F u w).map (algebraMap ℝ ℂ)).rootMultiplicity z ∧
      ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F)
        (fun i ↦ (u i : ℂ) + z * (w i : ℂ))

/-- Definitional unfolding of `AlgebraicGeometry.HasNonSplitBitangentOnLine`. -/
@[simp]
theorem hasNonSplitBitangentOnLine_iff (F : MvPolynomial (Fin 3) ℝ) (ℓ : ℙ ℝ (Fin 3 → ℝ)) :
    HasNonSplitBitangentOnLine F ℓ ↔
      ∃ (u w : Fin 3 → ℝ) (hu : u ≠ 0) (hw : w ≠ 0),
        Projectivization.mk ℝ u hu ∈ projDualLine ℓ ∧
        Projectivization.mk ℝ w hw ∈ projDualLine ℓ ∧
        LinearIndependent ℝ ![u, w] ∧
        eval w F ≠ 0 ∧
        ∃ z : ℂ, z.im ≠ 0 ∧
          2 ≤ ((restrictProjLine F u w).map (algebraMap ℝ ℂ)).rootMultiplicity z ∧
          ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F)
            (fun i ↦ (u i : ℂ) + z * (w i : ℂ)) := Iff.rfl

/-- Locus $\mathrm{Bit}_{\mathbb{R}, 0}(F) \subseteq \mathbb{P}^2(\mathbb{R})$ of non-split
bitangent lines of $F$. -/
def nonSplitBitangentSet (F : MvPolynomial (Fin 3) ℝ) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {ℓ | HasNonSplitBitangentOnLine F ℓ}

/-- Definitional unfolding of `AlgebraicGeometry.nonSplitBitangentSet`. -/
theorem nonSplitBitangentSet_def (F : MvPolynomial (Fin 3) ℝ) :
    nonSplitBitangentSet F = {ℓ | HasNonSplitBitangentOnLine F ℓ} := rfl

/-- Membership characterization for `nonSplitBitangentSet`. -/
@[simp]
theorem mem_nonSplitBitangentSet_iff {F : MvPolynomial (Fin 3) ℝ} {ℓ : ℙ ℝ (Fin 3 → ℝ)} :
    ℓ ∈ nonSplitBitangentSet F ↔ HasNonSplitBitangentOnLine F ℓ := Iff.rfl

/-- Number $t_0(F) = |\mathrm{Bit}_{\mathbb{R}, 0}(F)|$ of non-split bitangent lines of $F$. -/
noncomputable def nonSplitBitangentCount (F : MvPolynomial (Fin 3) ℝ) : ℕ :=
  (nonSplitBitangentSet F).ncard

/-- Definitional unfolding of `AlgebraicGeometry.nonSplitBitangentCount`. -/
theorem nonSplitBitangentCount_def (F : MvPolynomial (Fin 3) ℝ) :
    nonSplitBitangentCount F = (nonSplitBitangentSet F).ncard := rfl

/-- Generic simplicity of non-split bitangents: along every real projective line with basepoint
$w \notin V(F)$, every smooth non-real multiple root of $(F|_{u, w})_{\mathbb{C}}$ has multiplicity
exact $2$, and at most one smooth root in the upper half-plane $\{\mathrm{Im}(z) > 0\}$ has
multiplicity $\ge 2$. -/
def HasGenericNonSplitBitangents (F : MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ (u w : Fin 3 → ℝ), LinearIndependent ℝ ![u, w] → eval w F ≠ 0 →
    let P : ℂ[X] := (restrictProjLine F u w).map (algebraMap ℝ ℂ)
    (∀ z : ℂ, z.im ≠ 0 →
      ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F)
        (fun i ↦ (u i : ℂ) + z * (w i : ℂ)) →
      2 ≤ P.rootMultiplicity z → P.rootMultiplicity z = 2) ∧
    (∀ z₁ z₂ : ℂ, 0 < z₁.im → 0 < z₂.im →
      ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F)
        (fun i ↦ (u i : ℂ) + z₁ * (w i : ℂ)) →
      ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F)
        (fun i ↦ (u i : ℂ) + z₂ * (w i : ℂ)) →
      2 ≤ P.rootMultiplicity z₁ → 2 ≤ P.rootMultiplicity z₂ → z₁ = z₂)

/-- Definitional unfolding of `AlgebraicGeometry.HasGenericNonSplitBitangents`. -/
theorem hasGenericNonSplitBitangents_def (F : MvPolynomial (Fin 3) ℝ) :
    HasGenericNonSplitBitangents F ↔
      ∀ (u w : Fin 3 → ℝ), LinearIndependent ℝ ![u, w] → eval w F ≠ 0 →
        let P : ℂ[X] := (restrictProjLine F u w).map (algebraMap ℝ ℂ)
        (∀ z : ℂ, z.im ≠ 0 →
          ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F)
            (fun i ↦ (u i : ℂ) + z * (w i : ℂ)) →
          2 ≤ P.rootMultiplicity z → P.rootMultiplicity z = 2) ∧
        (∀ z₁ z₂ : ℂ, 0 < z₁.im → 0 < z₂.im →
          ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F)
            (fun i ↦ (u i : ℂ) + z₁ * (w i : ℂ)) →
          ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F)
            (fun i ↦ (u i : ℂ) + z₂ * (w i : ℂ)) →
          2 ≤ P.rootMultiplicity z₁ → 2 ≤ P.rootMultiplicity z₂ → z₁ = z₂) := Iff.rfl

end PlaneCurveInvariants

section StandardLeanAxiomsResults

private theorem rootMultiplicity_conj_map_real (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).rootMultiplicity (starRingEnd ℂ z) =
      (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  have hmap : Polynomial.map (starRingEnd ℂ) (P.map (algebraMap ℝ ℂ)) =
      P.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    ext r
    simp
  have h := Polynomial.eq_rootMultiplicity_map (p := P.map (algebraMap ℝ ℂ))
    (f := starRingEnd ℂ) (RingHom.injective (starRingEnd ℂ)) z
  simpa only [hmap] using h.symm

private theorem conj_ne_self_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    starRingEnd ℂ z ≠ z := fun h ↦ hz (Complex.conj_eq_iff_im.mp h)

private theorem sum_rootMultiplicity_le_natDegree {P : ℂ[X]} (hP : P ≠ 0) (S : Finset ℂ) :
    ∑ z ∈ S, P.rootMultiplicity z ≤ P.natDegree := by
  classical
  have hdvd : (∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ P.rootMultiplicity z) ∣ P := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      refine IsCoprime.mul_dvd ?_ (Polynomial.pow_rootMultiplicity_dvd P a) ih
      refine IsCoprime.prod_right fun b hb ↦
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_).pow
      exact Ne.isUnit (sub_ne_zero.mpr fun hab ↦ ha (hab ▸ hb))
  have hdeg_prod :
      (∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ P.rootMultiplicity z).natDegree =
        ∑ z ∈ S, P.rootMultiplicity z := by
    rw [Polynomial.natDegree_prod _ _ fun z _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  exact hdeg_prod ▸ Polynomial.natDegree_le_of_dvd hdvd hP

/-- No homogeneous polynomial $F \in \mathbb{R}[X_0, X_1, X_2]$ of degree $d < 4$ admits a
non-split bitangent line. -/
theorem nonSplitBitangentSet_eq_empty_of_lt_four {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : d < 4) :
    nonSplitBitangentSet F = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦ ?_
  rcases hℓ with ⟨u, w, _, _, _, _, _, hFw, z, hzim, hzmult, _⟩
  obtain ⟨hdeg, hP0⟩ := natDegree_restrictProjLine_eq hF (u := u) hFw
  have hPC0 : (restrictProjLine F u w).map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP0
  have hdegC : ((restrictProjLine F u w).map (algebraMap ℝ ℂ)).natDegree = d := by
    rw [Polynomial.natDegree_map, hdeg]
  have hle := sum_rootMultiplicity_le_natDegree hPC0 {z, starRingEnd ℂ z}
  rw [Finset.sum_pair (conj_ne_self_of_im_ne_zero hzim).symm,
    rootMultiplicity_conj_map_real, hdegC] at hle
  omega

/-- Every homogeneous polynomial $F \in \mathbb{R}[X_0, X_1, X_2]$ of degree $d < 4$ satisfies
$t_0(F) = 0$. -/
theorem nonSplitBitangentCount_eq_zero_of_lt_four {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : d < 4) :
    nonSplitBitangentCount F = 0 := by
  rw [nonSplitBitangentCount_def, nonSplitBitangentSet_eq_empty_of_lt_four hF hd, Set.ncard_empty]

/-- Every homogeneous polynomial $F \in \mathbb{R}[X_0, X_1, X_2]$ of degree $d \le 5$
automatically has generic non-split bitangents (since conjugate non-real roots double root
multiplicities: $3 + 3 = 6 > 5$ and $2 + 2 + 2 + 2 = 8 > 5$). -/
theorem hasGenericNonSplitBitangents_of_le_five {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : d ≤ 5) :
    HasGenericNonSplitBitangents F := by
  intro u w _ hFw
  dsimp only
  obtain ⟨hdeg, hP0⟩ := natDegree_restrictProjLine_eq hF (u := u) hFw
  have hPC0 : (restrictProjLine F u w).map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP0
  have hdegC : ((restrictProjLine F u w).map (algebraMap ℝ ℂ)).natDegree = d := by
    rw [Polynomial.natDegree_map, hdeg]
  refine ⟨fun z hzim _ hz2 ↦ ?_, fun z₁ z₂ hz₁ hz₂ _ _ hm₁ hm₂ ↦ ?_⟩
  · have hle := sum_rootMultiplicity_le_natDegree hPC0 {z, starRingEnd ℂ z}
    rw [Finset.sum_pair (conj_ne_self_of_im_ne_zero hzim).symm,
      rootMultiplicity_conj_map_real, hdegC] at hle
    omega
  · by_contra hne
    let S : Finset ℂ := {z₁, starRingEnd ℂ z₁, z₂, starRingEnd ℂ z₂}
    have h1c : z₁ ≠ starRingEnd ℂ z₁ := (conj_ne_self_of_im_ne_zero hz₁.ne').symm
    have h1c2 : z₁ ≠ starRingEnd ℂ z₂ := fun h ↦ by
      have him := congr_arg Complex.im h
      simp only [Complex.conj_im] at him
      linarith
    have hc12 : starRingEnd ℂ z₁ ≠ z₂ := fun h ↦ by
      have him := congr_arg Complex.im h
      simp only [Complex.conj_im] at him
      linarith
    have hc1c2 : starRingEnd ℂ z₁ ≠ starRingEnd ℂ z₂ :=
      fun h ↦ hne (RingHom.injective (starRingEnd ℂ) h)
    have h2c : z₂ ≠ starRingEnd ℂ z₂ := (conj_ne_self_of_im_ne_zero hz₂.ne').symm
    have hle := sum_rootMultiplicity_le_natDegree hPC0 S
    have hsum : ∑ z ∈ S, ((restrictProjLine F u w).map (algebraMap ℝ ℂ)).rootMultiplicity z =
        2 * ((restrictProjLine F u w).map (algebraMap ℝ ℂ)).rootMultiplicity z₁ +
          2 * ((restrictProjLine F u w).map (algebraMap ℝ ℂ)).rootMultiplicity z₂ := by
      simp only [S]
      rw [Finset.sum_insert (by simp [h1c, hne, h1c2]),
        Finset.sum_insert (by simp [hc12, hc1c2]),
        Finset.sum_pair h2c,
        rootMultiplicity_conj_map_real (restrictProjLine F u w) z₁,
        rootMultiplicity_conj_map_real (restrictProjLine F u w) z₂]
      ring
    rw [hsum, hdegC] at hle
    omega

private def complexCross (u w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

private def complexDet3 (a b c : Fin 3 → ℂ) : ℂ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

private theorem linearIndependent_pair_imp_complex {u w : Fin 3 → ℂ}
    (hli : LinearIndependent ℂ ![u, w]) {a b : ℂ} (hab : a • u + b • w = 0) :
    a = 0 ∧ b = 0 := by
  have h := Fintype.linearIndependent_iff.mp hli ![a, b] (by simpa [Fin.sum_univ_two] using hab)
  exact ⟨by simpa using h 0, by simpa using h 1⟩

private theorem complexCross_ne_zero_of_linearIndependent {u w : Fin 3 → ℂ}
    (hli : LinearIndependent ℂ ![u, w]) :
    complexCross u w ≠ 0 := by
  intro hcr
  have hu0 : u ≠ 0 := fun h0 ↦
    one_ne_zero (linearIndependent_pair_imp_complex hli (a := 1) (b := 0) (by simp [h0])).1
  have h0 := congr_fun hcr 0
  have h1 := congr_fun hcr 1
  have h2 := congr_fun hcr 2
  simp only [complexCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at h0 h1 h2
  by_cases h00 : u 0 ≠ 0
  · have hcol : w 0 • u + (-u 0) • w = 0 := by
      ext j
      fin_cases j <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · ring
      · linear_combination -h2
      · linear_combination h1
    exact h00 (neg_eq_zero.mp (linearIndependent_pair_imp_complex hli hcol).2)
  · by_cases h11 : u 1 ≠ 0
    · have hcol : w 1 • u + (-u 1) • w = 0 := by
        ext j
        fin_cases j <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · linear_combination h2
        · ring
        · linear_combination -h0
      exact h11 (neg_eq_zero.mp (linearIndependent_pair_imp_complex hli hcol).2)
    · have h22 : u 2 ≠ 0 := fun h20 ↦ hu0 (funext fun i ↦ by
        fin_cases i <;> [exact not_not.mp h00; exact not_not.mp h11; exact h20])
      have hcol : w 2 • u + (-u 2) • w = 0 := by
        ext j
        fin_cases j <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · linear_combination -h1
        · linear_combination h0
        · ring
      exact h22 (neg_eq_zero.mp (linearIndependent_pair_imp_complex hli hcol).2)

private theorem cramer3 (u w n x : Fin 3 → ℂ) :
    complexDet3 u w n • x =
      complexDet3 x w n • u + complexDet3 u x n • w + complexDet3 u w x • n := by
  ext i
  fin_cases i <;> simp [complexDet3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Smooth complex plane curves contain no lines**: if $F \in \mathbb{R}[X_0, X_1, X_2]$ is
homogeneous of degree $d \ge 2$ with $\mathrm{Sing}_{\mathbb{C}}(F) = \emptyset$, then for every
pair of $\mathbb{C}$-linearly independent vectors $u, w \in \mathbb{C}^3$ there exists $z \in
\mathbb{C}$ with $F_{\mathbb{C}}(u + z \cdot w) \neq 0$. -/
theorem no_complex_line_of_projComplexSingularSet_eq_empty {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hF : F.IsHomogeneous d) (hsing : projComplexSingularSet F = ∅)
    (u w : Fin 3 → ℂ) (hli : LinearIndependent ℂ ![u, w]) :
    ∃ z : ℂ, eval (u + z • w) (MvPolynomial.map (algebraMap ℝ ℂ) F) ≠ 0 := by
  by_contra hline
  push Not at hline
  let FC : MvPolynomial (Fin 3) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) F
  change ∀ z : ℂ, eval (u + z • w) FC = 0 at hline
  have hFC : FC.IsHomogeneous d := hF.map (algebraMap ℝ ℂ)
  have hP0 : restrictProjLine FC u w = 0 := by
    apply Polynomial.funext
    intro z
    rw [eval_restrictProjLine, Polynomial.eval_zero]
    exact hline z
  have hwF : eval w FC = 0 := by
    have h := (coeff_restrictProjLine_eq_eval hFC u w).1
    rw [hP0, Polynomial.coeff_zero] at h
    exact h.symm
  have hpol_w : restrictProjLine (firstPolar w FC) u w = 0 := by
    rw [← derivative_restrictProjLine FC u w, hP0, Polynomial.derivative_zero]
  have hw_pol_w : eval w (firstPolar w FC) = 0 := by
    have h := (coeff_restrictProjLine_eq_eval (isHomogeneous_firstPolar hFC w) u w).1
    rw [hpol_w, Polynomial.coeff_zero] at h
    exact h.symm
  have hpol_u_eval : ∀ z : ℂ, eval (u + z • w) (firstPolar u FC) = 0 := fun z ↦ by
    have heul := eval_firstPolar_self hFC (u + z • w)
    rw [hline z, smul_zero] at heul
    have hlin : eval (u + z • w) (firstPolar (u + z • w) FC) =
        eval (u + z • w) (firstPolar u FC) + z * eval (u + z • w) (firstPolar w FC) := by
      simp only [eval_firstPolar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    have hzw : eval (u + z • w) (firstPolar w FC) = 0 := by
      have h := congr_arg (Polynomial.eval z) hpol_w
      simpa using h
    rw [hlin, hzw, mul_zero, add_zero] at heul
    exact heul
  have hpol_u : restrictProjLine (firstPolar u FC) u w = 0 := by
    apply Polynomial.funext
    intro z
    rw [eval_restrictProjLine, Polynomial.eval_zero]
    exact hpol_u_eval z
  have hw_pol_u : eval w (firstPolar u FC) = 0 := by
    have h := (coeff_restrictProjLine_eq_eval (isHomogeneous_firstPolar hFC u) u w).1
    rw [hpol_u, Polynomial.coeff_zero] at h
    exact h.symm
  let cr := complexCross u w
  have hcr : cr ≠ 0 := complexCross_ne_zero_of_linearIndependent hli
  let n : Fin 3 → ℂ := fun i ↦ starRingEnd ℂ (cr i)
  have hdet_ne : complexDet3 u w n ≠ 0 := by
    have hdet_cr : complexDet3 u w n =
        cr 0 * starRingEnd ℂ (cr 0) + cr 1 * starRingEnd ℂ (cr 1) +
          cr 2 * starRingEnd ℂ (cr 2) := by
      simp only [complexDet3, n, cr, complexCross, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hdet_eq : complexDet3 u w n =
        ((Complex.normSq (cr 0) + Complex.normSq (cr 1) + Complex.normSq (cr 2) : ℝ) : ℂ) := by
      rw [hdet_cr, Complex.mul_conj, Complex.mul_conj, Complex.mul_conj]
      push_cast
      ring
    rw [hdet_eq, Complex.ofReal_ne_zero]
    intro hsum0
    have h0 := Complex.normSq_nonneg (cr 0)
    have h1 := Complex.normSq_nonneg (cr 1)
    have h2 := Complex.normSq_nonneg (cr 2)
    have hc0 : cr 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hc1 : cr 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hc2 : cr 2 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    exact hcr (funext fun i ↦ by fin_cases i <;> assumption)
  have hsing_of : ∀ x : Fin 3 → ℂ, x ≠ 0 → eval x FC = 0 →
      eval x (firstPolar u FC) = 0 → eval x (firstPolar w FC) = 0 →
      eval x (firstPolar n FC) = 0 → False := by
    intro x hx hxF hxu hxw hxn
    have hx_sing : IsSingularPoint FC x := by
      refine ⟨hxF, fun i ↦ ?_⟩
      let ei : Fin 3 → ℂ := Pi.single i 1
      have hcr_ei := cramer3 u w n ei
      have hpol_ei : eval x (firstPolar (complexDet3 u w n • ei) FC) =
          eval x (pderiv i FC) * complexDet3 u w n := by
        rw [eval_firstPolar, Finset.sum_eq_single i]
        · simp [ei, mul_comm]
        · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hrhs : eval x (firstPolar
          (complexDet3 ei w n • u + complexDet3 u ei n • w + complexDet3 u w ei • n) FC) = 0 := by
        simp only [eval_firstPolar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [← eval_firstPolar, hxu, hxw, hxn, mul_zero, add_zero]
      rw [hcr_ei] at hpol_ei
      exact (mul_eq_zero.mp (hpol_ei.symm.trans hrhs)).resolve_right hdet_ne
    have hmem : Projectivization.mk ℂ x hx ∈ projComplexSingularSet F :=
      (mem_projComplexSingularSet_mk hF x hx).mpr hx_sing
    rw [hsing] at hmem
    exact hmem
  let g : ℂ[X] := restrictProjLine (firstPolar n FC) u w
  by_cases hg : 1 ≤ g.natDegree
  · obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root g
      (Polynomial.degree_ne_of_natDegree_ne (by omega : g.natDegree ≠ 0))
    have hpz_ne : u + z₀ • w ≠ 0 := fun h0 ↦
      one_ne_zero (linearIndependent_pair_imp_complex hli (a := 1) (b := z₀) (by simpa using h0)).1
    have hzw : eval (u + z₀ • w) (firstPolar w FC) = 0 := by
      simpa using congr_arg (Polynomial.eval z₀) hpol_w
    have hzn : eval (u + z₀ • w) (firstPolar n FC) = 0 := by
      rw [← eval_restrictProjLine]
      exact hz₀
    exact hsing_of (u + z₀ • w) hpz_ne (hline z₀) (hpol_u_eval z₀) hzw hzn
  · have hw_ne : w ≠ 0 := fun h0 ↦
      one_ne_zero (linearIndependent_pair_imp_complex hli (a := 0) (b := 1) (by simp [h0])).2
    have hcoeff_n := (coeff_restrictProjLine_eq_eval (isHomogeneous_firstPolar hFC n) u w).1
    have hcoeff0 : g.coeff (d - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact hsing_of w hw_ne hwF hw_pol_u hw_pol_w (hcoeff_n.symm.trans hcoeff0)

/-- Smooth real conics ($d = 2$) have no real inflection points:
$\mathrm{Flex}_{\mathbb{R}}(F) = \emptyset$. -/
theorem realFlexSet_eq_empty_of_conic {F : MvPolynomial (Fin 3) ℝ} (hF : F.IsHomogeneous 2)
    (hsing : projComplexSingularSet F = ∅) :
    realFlexSet F = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  induction p using Projectivization.ind with | h v hv =>
  obtain ⟨hvF, _, w, hli, hpol, hhess⟩ := (mem_realFlexSet_mk hF v hv).mp hp
  have hdeg : (restrictProjLine F v w).natDegree ≤ 2 := natDegree_restrictProjLine_le hF v w
  have hc0 : (restrictProjLine F v w).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa using hvF
  have hc1 : (restrictProjLine F v w).coeff 1 = 0 := by
    have hd1 := eval_derivative_restrictProjLine F v w 0
    rw [zero_smul, add_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      hpol] at hd1
    simpa using hd1
  have hc2 : (restrictProjLine F v w).coeff 2 = 0 := by
    have hd2 := eval_derivative_two_restrictProjLine_zero F v w
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative] at hd2
    norm_num at hd2
    linarith [hd2.trans hhess]
  have hP0 : restrictProjLine F v w = 0 := by
    ext k
    match k with
    | 0 => simp [hc0]
    | 1 => simp [hc1]
    | 2 => simp [hc2]
    | k + 3 =>
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by omega : (restrictProjLine F v w).natDegree < k + 3)]
  have hliC : LinearIndependent ℂ ![Complex.ofRealHom ∘ v, Complex.ofRealHom ∘ w] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hre : ∑ m : Fin 2, ((g m).re) • (![v, w] m) = 0 := by
      ext j
      have hj := congr_arg Complex.re (congr_fun hg j)
      simpa [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj
    have him : ∑ m : Fin 2, ((g m).im) • (![v, w] m) = 0 := by
      ext j
      have hj := congr_arg Complex.im (congr_fun hg j)
      simpa [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hr0 := Fintype.linearIndependent_iff.mp hli (fun m ↦ (g m).re) hre i
    have hi0 := Fintype.linearIndependent_iff.mp hli (fun m ↦ (g m).im) him i
    exact Complex.ext hr0 hi0
  obtain ⟨z, hz⟩ := no_complex_line_of_projComplexSingularSet_eq_empty (le_refl 2) hF hsing
    (Complex.ofRealHom ∘ v) (Complex.ofRealHom ∘ w) hliC
  apply hz
  have hmap : ((restrictProjLine F v w).map (algebraMap ℝ ℂ)).eval z = 0 := by rw [hP0]; simp
  rwa [map_restrictProjLine, eval_restrictProjLine] at hmap

/-- **Unconditional Klein Formula for Smooth Real Conics ($d = 2$)**: if
$F \in \mathbb{R}[X_0, X_1, X_2]$ is homogeneous of degree $2$ with
$\mathrm{Sing}_{\mathbb{C}}(F) = \emptyset$, then $i(F) = 0$, $t_0(F) = 0$, and
$2 t_0(F) + i(F) = 0 = 2(2 - 2)$ under standard Lean axioms without any megatheorem. -/
theorem klein_formula_of_conic {F : MvPolynomial (Fin 3) ℝ} (hF : F.IsHomogeneous 2)
    (hsing : projComplexSingularSet F = ∅) :
    realFlexCount F = 0 ∧ nonSplitBitangentCount F = 0 ∧
      2 * nonSplitBitangentCount F + realFlexCount F = 2 * (2 - 2) := by
  have hflex : realFlexCount F = 0 := by
    rw [realFlexCount_def, realFlexSet_eq_empty_of_conic hF hsing, Set.ncard_empty]
  have hbit : nonSplitBitangentCount F = 0 :=
    nonSplitBitangentCount_eq_zero_of_lt_four hF (by omega)
  exact ⟨hflex, hbit, by omega⟩

end StandardLeanAxiomsResults

end AlgebraicGeometry
