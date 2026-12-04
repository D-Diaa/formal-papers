module

public import PaperLib.Optimization.NonlinearProgramming.OrthantQuadraticProgram.Basic
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Quadratic Dual Maximization, Face Projections, and Localization

Dual maximization theory for `quadDualObj S v γ = γ ⬝ᵥ v - (1 / 2) * quadForm S γ` when `S` is
symmetric positive definite (`S : Matrix ι ι ℝ`):

1. **Quadratic dual objective**: `quadDualObj`, evaluation API, zero evaluation, degree-2
   scaling (`quadDualObj_smul`), argument scaling (`quadDualObj_smul_right`), linear difference,
   and continuity.
2. **Unconstrained global dual maximization**: completion of squares around `S⁻¹ *ᵥ v`, global
   attainment (`isGreatest_quadDualObj_univ`), and `sSup (Set.range (quadDualObj S v))`.
3. **EuclideanSpace and chi-squared law bridge**: `quadForm_inv_ofLp_eq_mahalanobisForm`, scaled
   Mahalanobis identification, and exact central chi-squared and chi laws under centered Gaussian
   laws (`hasLaw_two_mul_sSup_quadDualObj_multivariateGaussian_zero`,
   `hasLaw_two_mul_sSup_quadDualObj_one_stdGaussian`).
4. **Orthant-constrained dual maximization and face monotonicity**: KKT completion of squares around
   `S⁻¹ *ᵥ orthantQPMinimizer S v`, attainment on `upperOrthant 0`, active-set reduction, subset
   monotonicity, unconstrained upper bound, and `Unique ι` / `Fin 1` closed forms.
5. **Coercivity, compact-ball localization, continuity, and measurability**: unit-sphere coercivity
   (`coercive_quadForm_of_posDef`), explicit-radius and existential compact-ball localization,
   attainment on closed sets, and global continuity and Borel measurability of
   `v ↦ sSup ((quadDualObj S v) '' K)`.
6. **Unboundedness sharpness**: counterexamples showing that `quadDualObj S v` can be unbounded
   above even on `upperOrthant 0` when `¬ S.PosDef`.

## Main declarations

* `PaperLib.OrthantQuadraticProgram.quadDualObj`,
  `PaperLib.OrthantQuadraticProgram.quadDualObj_eq_half_quadForm_inv_sub`,
  `PaperLib.OrthantQuadraticProgram.isGreatest_quadDualObj_univ`,
  `PaperLib.OrthantQuadraticProgram.sSup_range_quadDualObj`.
* `PaperLib.OrthantQuadraticProgram.quadForm_inv_ofLp_eq_mahalanobisForm`,
  `PaperLib.OrthantQuadraticProgram.sSup_range_quadDualObj_ofLp_eq_half_mahalanobisForm`,
  `PaperLib.OrthantQuadraticProgram.hasLaw_two_mul_sSup_quadDualObj_multivariateGaussian_zero`,
  `PaperLib.OrthantQuadraticProgram.hasLaw_two_mul_sSup_quadDualObj_one_stdGaussian`.
* `PaperLib.OrthantQuadraticProgram.quadDualObj_le_half_quadForm_orthantQPMinimizer`,
  `PaperLib.OrthantQuadraticProgram.isGreatest_quadDualObj_upperOrthant_zero`,
  `PaperLib.OrthantQuadraticProgram.sSup_quadDualObj_upperOrthant_zero`,
  `PaperLib.OrthantQuadraticProgram.sSup_quadDualObj_image_mono`,
  `PaperLib.OrthantQuadraticProgram.sSup_quadDualObj_image_le`,
  `PaperLib.OrthantQuadraticProgram.sSup_quadDualObj_upperOrthant_zero_unique`,
  `PaperLib.OrthantQuadraticProgram.sSup_quadDualObj_upperOrthant_zero_fin_one`.
* `PaperLib.OrthantQuadraticProgram.coercive_quadForm_of_posDef`,
  `PaperLib.OrthantQuadraticProgram.sSup_quadDualObj_inter_closedBall_eq`,
  `PaperLib.OrthantQuadraticProgram.exists_pos_sSup_quadDualObj_inter_closedBall_eq`,
  `PaperLib.OrthantQuadraticProgram.exists_isMaxOn_quadDualObj_of_isClosed`,
  `PaperLib.OrthantQuadraticProgram.continuous_sSup_quadDualObj_image`,
  `PaperLib.OrthantQuadraticProgram.measurable_sSup_quadDualObj_image`.
* `PaperLib.OrthantQuadraticProgram.exists_not_bddAbove_quadDualObj_of_posSemidef_not_posDef`,
  `PaperLib.OrthantQuadraticProgram.exists_not_bddAbove_quadDualObj_of_isStandardized_not_posDef`.
-/

public section

open Matrix Set

namespace PaperLib.OrthantQuadraticProgram

/-! ### 1. Quadratic dual objective -/

section QuadDualObj

variable {ι : Type*} [Fintype ι]

/-- The quadratic dual objective `γ ↦ γ ⬝ᵥ v - (1 / 2) * quadForm S γ` associated with
covariance/Hessian matrix `S` and linear vector `v`. -/
noncomputable def quadDualObj (S : Matrix ι ι ℝ) (v γ : ι → ℝ) : ℝ :=
  γ ⬝ᵥ v - (1 / 2) * quadForm S γ

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.quadDualObj`. -/
theorem quadDualObj_def (S : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadDualObj S v = fun γ ↦ γ ⬝ᵥ v - (1 / 2) * quadForm S γ := by
  rfl

/-- Evaluation formula for `PaperLib.OrthantQuadraticProgram.quadDualObj`. -/
@[grind =]
theorem quadDualObj_apply (S : Matrix ι ι ℝ) (v γ : ι → ℝ) :
    quadDualObj S v γ = γ ⬝ᵥ v - (1 / 2) * quadForm S γ := by
  rfl

/-- Evaluating `quadDualObj S v` at `0` gives `0`. -/
@[simp, grind =]
theorem quadDualObj_zero (S : Matrix ι ι ℝ) (v : ι → ℝ) : quadDualObj S v 0 = 0 := by
  simp [quadDualObj_apply]

/-- Evaluating `quadDualObj S 0 γ` gives `-(1 / 2) * quadForm S γ`. -/
theorem quadDualObj_zero_left (S : Matrix ι ι ℝ) (γ : ι → ℝ) :
    quadDualObj S 0 γ = -(1 / 2) * quadForm S γ := by
  simp [quadDualObj_apply]

/-- Joint degree-2 scaling of `quadDualObj` in `(v, γ)`. -/
theorem quadDualObj_smul (S : Matrix ι ι ℝ) (c : ℝ) (v γ : ι → ℝ) :
    quadDualObj S (c • v) (c • γ) = c ^ 2 * quadDualObj S v γ := by
  simp only [quadDualObj_apply, smul_dotProduct, dotProduct_smul, quadForm_smul, smul_eq_mul]; ring

/-- Scalar multiplication on the dual argument `γ`. -/
theorem quadDualObj_smul_right (S : Matrix ι ι ℝ) (c : ℝ) (v γ : ι → ℝ) :
    quadDualObj S v (c • γ) = c * (γ ⬝ᵥ v) - (1 / 2) * c ^ 2 * quadForm S γ := by
  simp only [quadDualObj_apply, smul_dotProduct, quadForm_smul, smul_eq_mul]; ring

/-- Difference of `quadDualObj` at two linear parameters `v₁, v₂` is linear in `v₁ - v₂`. -/
theorem quadDualObj_sub_left (S : Matrix ι ι ℝ) (v₁ v₂ γ : ι → ℝ) :
    quadDualObj S v₁ γ - quadDualObj S v₂ γ = γ ⬝ᵥ (v₁ - v₂) := by
  simp only [quadDualObj_apply, dotProduct_sub]; ring

/-- Continuity of `γ ↦ quadDualObj S v γ` on `ι → ℝ`. -/
theorem continuous_quadDualObj (S : Matrix ι ι ℝ) (v : ι → ℝ) :
    Continuous (quadDualObj S v) := by
  rw [quadDualObj_def]
  have hdot : Continuous (fun γ : ι → ℝ ↦ γ ⬝ᵥ v) := by
    simp only [dotProduct]
    fun_prop
  exact hdot.sub (continuous_const.mul (continuous_quadForm S))

/-- Joint continuity of `(v, γ) ↦ quadDualObj S v γ` on `(ι → ℝ) × (ι → ℝ)`. -/
theorem continuous_quadDualObj_uncurry (S : Matrix ι ι ℝ) :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ quadDualObj S p.1 p.2 := by
  have hdot : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 ⬝ᵥ p.1 := by
    simp only [dotProduct]
    fun_prop
  rw [show (fun p : (ι → ℝ) × (ι → ℝ) ↦ quadDualObj S p.1 p.2) =
      fun p ↦ p.2 ⬝ᵥ p.1 - (1 / 2) * quadForm S p.2 from rfl]
  exact hdot.sub (continuous_const.mul ((continuous_quadForm S).comp continuous_snd))

end QuadDualObj

/-! ### 2. Unconstrained global dual maximization -/

section UnconstrainedDualMax

private lemma dotProduct_mulVec_of_isSymm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

section WithDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Completion of squares for `quadDualObj S v γ` when `S` is positive definite:
`quadDualObj S v γ = (1 / 2) * quadForm S⁻¹ v - (1 / 2) * quadForm S (γ - S⁻¹ *ᵥ v)`. -/
theorem quadDualObj_eq_half_quadForm_inv_sub {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v γ : ι → ℝ) :
    quadDualObj S v γ =
      (1 / 2) * quadForm S⁻¹ v - (1 / 2) * quadForm S (γ - S⁻¹ *ᵥ v) := by
  have hsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  let _ := hS.isUnit.invertible
  set u : ι → ℝ := S⁻¹ *ᵥ v
  have hSu : S *ᵥ u = v := by simp [u]
  have hquad_u : quadForm S u = quadForm S⁻¹ v := by
    rw [quadForm_apply, hSu, dotProduct_comm u v, ← quadForm_apply]
  have hq : quadForm S (γ - u) = quadForm S γ - 2 * (γ ⬝ᵥ v) + quadForm S⁻¹ v := by
    have hsub : γ - u = γ + -u := sub_eq_add_neg γ u
    rw [hsub, quadForm_add hsymm, quadForm_neg, hquad_u, quadForm_apply,
      dotProduct_mulVec_of_isSymm hsymm (-u) γ, mulVec_neg, dotProduct_neg, hSu]
    ring
  rw [quadDualObj_apply, hq]
  ring

/-- Value of `quadDualObj S v` at the unconstrained maximizer `S⁻¹ *ᵥ v`. -/
theorem quadDualObj_inv_mulVec {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ) :
    quadDualObj S v (S⁻¹ *ᵥ v) = (1 / 2) * quadForm S⁻¹ v := by
  rw [quadDualObj_eq_half_quadForm_inv_sub hS v (S⁻¹ *ᵥ v), sub_self, quadForm_zero, mul_zero,
    sub_zero]

/-- Global upper bound `quadDualObj S v γ ≤ (1 / 2) * quadForm S⁻¹ v` when `S` is positive
definite. -/
theorem quadDualObj_le_half_quadForm_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) (v γ : ι → ℝ) :
    quadDualObj S v γ ≤ (1 / 2) * quadForm S⁻¹ v := by
  rw [quadDualObj_eq_half_quadForm_inv_sub hS v γ]
  linarith [quadForm_nonneg_of_posDef hS (γ - S⁻¹ *ᵥ v)]

/-- Equality `quadDualObj S v γ = (1 / 2) * quadForm S⁻¹ v` holds iff `γ = S⁻¹ *ᵥ v` when `S` is
positive definite. -/
theorem quadDualObj_eq_half_quadForm_inv_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {v γ : ι → ℝ} :
    quadDualObj S v γ = (1 / 2) * quadForm S⁻¹ v ↔ γ = S⁻¹ *ᵥ v := by
  rw [quadDualObj_eq_half_quadForm_inv_sub hS v γ]
  constructor
  · intro h
    have h0 : quadForm S (γ - S⁻¹ *ᵥ v) = 0 := by linarith
    exact sub_eq_zero.mp ((quadForm_eq_zero_iff_of_posDef hS).mp h0)
  · intro h0; subst h0; simp

/-- `S⁻¹ *ᵥ v` globally maximizes `quadDualObj S v` on `Set.univ` when `S` is positive
definite. -/
theorem isMaxOn_quadDualObj_univ {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ) :
    IsMaxOn (quadDualObj S v) Set.univ (S⁻¹ *ᵥ v) := by
  intro γ _
  rw [quadDualObj_inv_mulVec hS v]
  exact quadDualObj_le_half_quadForm_inv hS v γ

/-- The unconstrained range of `quadDualObj S v` attains its greatest element
`(1 / 2) * quadForm S⁻¹ v` at `S⁻¹ *ᵥ v` when `S` is positive definite. -/
theorem isGreatest_quadDualObj_univ {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ) :
    IsGreatest (Set.range (quadDualObj S v)) ((1 / 2) * quadForm S⁻¹ v) := by
  refine ⟨⟨S⁻¹ *ᵥ v, quadDualObj_inv_mulVec hS v⟩, ?_⟩
  rintro _ ⟨γ, rfl⟩
  exact quadDualObj_le_half_quadForm_inv hS v γ

/-- Unconstrained global dual maximum formula:
`sSup (Set.range (quadDualObj S v)) = (1 / 2) * quadForm S⁻¹ v`. -/
theorem sSup_range_quadDualObj {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ) :
    sSup (Set.range (quadDualObj S v)) = (1 / 2) * quadForm S⁻¹ v :=
  (isGreatest_quadDualObj_univ hS v).csSup_eq

end WithDecidable

/-- For any positive-definite `S` and set `K`, the image `(quadDualObj S v) '' K` is bounded
above. -/
theorem bddAbove_quadDualObj_image {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) (K : Set (ι → ℝ)) :
    BddAbove ((quadDualObj S v) '' K) := by
  classical
  exact ⟨(1 / 2) * quadForm S⁻¹ v, fun _ ⟨γ, _, hγ⟩ ↦
    hγ ▸ quadDualObj_le_half_quadForm_inv hS v γ⟩

end UnconstrainedDualMax

/-! ### 3. EuclideanSpace and chi-squared law bridge -/

section EuclideanAndChiSquared

open MeasureTheory ProbabilityTheory TauCeti.Probability WithLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Identification of `quadForm A x.ofLp` with `ProbabilityTheory.matrixQuadForm A x` on
`EuclideanSpace ℝ ι`. -/
theorem quadForm_ofLp_eq_matrixQuadForm (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadForm A x.ofLp = matrixQuadForm A x := by
  rw [quadForm_apply, matrixQuadForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

/-- Identification of `quadForm S⁻¹ x.ofLp` with `ProbabilityTheory.mahalanobisForm S x` on
`EuclideanSpace ℝ ι`. -/
theorem quadForm_inv_ofLp_eq_mahalanobisForm (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadForm S⁻¹ x.ofLp = mahalanobisForm S x := by
  rw [mahalanobisForm_eq_matrixQuadForm_inv]
  exact quadForm_ofLp_eq_matrixQuadForm S⁻¹ x

/-- On `EuclideanSpace ℝ ι`, the unconstrained dual maximum equals half the Mahalanobis form
`(1 / 2) * mahalanobisForm S x` when `S.PosDef`. -/
theorem sSup_range_quadDualObj_ofLp_eq_half_mahalanobisForm {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ ι) :
    sSup (Set.range (quadDualObj S x.ofLp)) = (1 / 2) * mahalanobisForm S x := by
  rw [sSup_range_quadDualObj hS x.ofLp, quadForm_inv_ofLp_eq_mahalanobisForm S x]

/-- Twice the unconstrained dual maximum equals `mahalanobisForm S x` when `S.PosDef`. -/
theorem two_mul_sSup_range_quadDualObj_ofLp {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ ι) :
    2 * sSup (Set.range (quadDualObj S x.ofLp)) = mahalanobisForm S x := by
  rw [sSup_range_quadDualObj_ofLp_eq_half_mahalanobisForm hS x]
  ring

/-- Pushforward of `multivariateGaussian 0 S` (`S.PosDef`) under twice the unconstrained dual
maximum is `chiSquaredMeasure (Fintype.card ι)`. -/
theorem map_two_mul_sSup_quadDualObj_multivariateGaussian_zero {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    (multivariateGaussian 0 S).map
        (fun x : EuclideanSpace ℝ ι ↦ 2 * sSup (Set.range (quadDualObj S x.ofLp))) =
      chiSquaredMeasure (Fintype.card ι) := by
  have hfun :
      (fun x : EuclideanSpace ℝ ι ↦ 2 * sSup (Set.range (quadDualObj S x.ofLp))) =
        mahalanobisForm S :=
    funext (two_mul_sSup_range_quadDualObj_ofLp hS)
  rw [hfun]
  exact map_mahalanobisForm_multivariateGaussian_zero hS

/-- Exact central chi-squared law of `2 * sSup (Set.range (quadDualObj S (V ω).ofLp))` when `V`
has law `multivariateGaussian 0 S` with `S.PosDef`. -/
theorem hasLaw_two_mul_sSup_quadDualObj_multivariateGaussian_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hV : HasLaw V (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ 2 * sSup (Set.range (quadDualObj S (V ω).ofLp)))
      (chiSquaredMeasure (Fintype.card ι)) P := by
  have hfun :
      (fun ω ↦ 2 * sSup (Set.range (quadDualObj S (V ω).ofLp))) =
        fun ω ↦ mahalanobisForm S (V ω) :=
    funext fun ω ↦ two_mul_sSup_range_quadDualObj_ofLp hS (V ω)
  rw [hfun]
  exact hasLaw_mahalanobisForm_multivariateGaussian_zero hS hV

/-- Exact unit-scale chi law of `Real.sqrt (2 * sSup (Set.range (quadDualObj S (V ω).ofLp)))`
when `V` has law `multivariateGaussian 0 S` with `S.PosDef`. -/
theorem hasLaw_sqrt_two_mul_sSup_quadDualObj_multivariateGaussian_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hV : HasLaw V (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ Real.sqrt (2 * sSup (Set.range (quadDualObj S (V ω).ofLp))))
      (chiMeasure (Fintype.card ι) 1) P := by
  simpa only [one_mul] using hasLaw_chiMeasure_of_hasLaw_chiSquaredMeasure zero_lt_one
    (hasLaw_two_mul_sSup_quadDualObj_multivariateGaussian_zero hS hV)

/-- Under a standard Gaussian vector `V` on `EuclideanSpace ℝ ι`, twice the identity-matrix
unconstrained dual maximum has the central chi-squared law `chiSquaredMeasure (Fintype.card ι)`. -/
theorem hasLaw_two_mul_sSup_quadDualObj_one_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Ω → EuclideanSpace ℝ ι}
    (hV : HasLaw V (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ 2 * sSup (Set.range (quadDualObj (1 : Matrix ι ι ℝ) (V ω).ofLp)))
      (chiSquaredMeasure (Fintype.card ι)) P := by
  have hfun :
      (fun ω ↦ 2 * sSup (Set.range (quadDualObj (1 : Matrix ι ι ℝ) (V ω).ofLp))) =
        fun ω ↦ ‖V ω‖ ^ 2 := by
    ext ω
    rw [two_mul_sSup_range_quadDualObj_ofLp PosDef.one (V ω), mahalanobisForm_one]
  rw [hfun]
  simpa only [finrank_euclideanSpace] using hV.norm_sq_stdGaussian

end EuclideanAndChiSquared

/-! ### 4. Orthant-constrained dual maximization and face monotonicity -/

section OrthantDualMax

section OrthantDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact KKT completion of squares around `γ* = S⁻¹ *ᵥ orthantQPMinimizer S v` for any
positive-definite matrix `S`:
`quadDualObj S v γ = (1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v)`
`  - (1 / 2) * quadForm S (γ - S⁻¹ *ᵥ orthantQPMinimizer S v) - γ ⬝ᵥ (orthantQPMinimizer S v - v)`.
-/
theorem quadDualObj_eq_half_quadForm_orthantQPMinimizer_sub {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v γ : ι → ℝ) :
    quadDualObj S v γ =
      (1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v) -
        (1 / 2) * quadForm S (γ - S⁻¹ *ᵥ orthantQPMinimizer S v) -
        γ ⬝ᵥ (orthantQPMinimizer S v - v) := by
  have hsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  let _ := hS.isUnit.invertible
  set xBar : ι → ℝ := orthantQPMinimizer S v
  set γStar : ι → ℝ := S⁻¹ *ᵥ xBar
  have hSγStar : S *ᵥ γStar = xBar := by simp [γStar]
  have hquad_star : quadForm S γStar = quadForm S⁻¹ xBar := by
    rw [quadForm_apply, hSγStar, dotProduct_comm γStar xBar, ← quadForm_apply]
  have hq : quadForm S (γ - γStar) =
      quadForm S γ - 2 * (γ ⬝ᵥ xBar) + quadForm S⁻¹ xBar := by
    have hsub : γ - γStar = γ + -γStar := sub_eq_add_neg γ γStar
    rw [hsub, quadForm_add hsymm, quadForm_neg, hquad_star, quadForm_apply,
      dotProduct_mulVec_of_isSymm hsymm (-γStar) γ, mulVec_neg, dotProduct_neg, hSγStar]
    ring
  rw [quadDualObj_apply, hq, dotProduct_sub]
  ring

/-- Value of `quadDualObj S v` at the orthant dual maximizer `S⁻¹ *ᵥ orthantQPMinimizer S v`. -/
theorem quadDualObj_inv_mulVec_orthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) :
    quadDualObj S v (S⁻¹ *ᵥ orthantQPMinimizer S v) =
      (1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v) := by
  rw [quadDualObj_eq_half_quadForm_orthantQPMinimizer_sub hS v (S⁻¹ *ᵥ orthantQPMinimizer S v),
    sub_self, quadForm_zero, mul_zero, sub_zero]
  have hcomp : (S⁻¹ *ᵥ orthantQPMinimizer S v) ⬝ᵥ (orthantQPMinimizer S v - v) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_comm]
    exact sub_mul_inv_mulVec_orthantQPMinimizer_eq_zero hS v i
  rw [hcomp, sub_zero]

/-- Upper bound `quadDualObj S v γ ≤ (1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v)` for every
`γ ∈ upperOrthant (0 : ι → ℝ)` when `S.PosDef`. -/
theorem quadDualObj_le_half_quadForm_orthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) {γ : ι → ℝ} (hγ : γ ∈ upperOrthant (0 : ι → ℝ)) :
    quadDualObj S v γ ≤ (1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v) := by
  rw [quadDualObj_eq_half_quadForm_orthantQPMinimizer_sub hS v γ]
  have hq : 0 ≤ quadForm S (γ - S⁻¹ *ᵥ orthantQPMinimizer S v) :=
    quadForm_nonneg_of_posDef hS _
  have hdot : 0 ≤ γ ⬝ᵥ (orthantQPMinimizer S v - v) := by
    rw [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
    · exact (mem_upperOrthant.mp hγ) i
    · exact sub_nonneg.mpr (le_orthantQPMinimizer hS v i)
  linarith

/-- `S⁻¹ *ᵥ orthantQPMinimizer S v` maximizes `quadDualObj S v` over `upperOrthant (0 : ι → ℝ)`
when `S.PosDef`. -/
theorem isMaxOn_quadDualObj_upperOrthant_zero {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ) :
    IsMaxOn (quadDualObj S v) (upperOrthant (0 : ι → ℝ)) (S⁻¹ *ᵥ orthantQPMinimizer S v) := by
  intro γ hγ
  rw [quadDualObj_inv_mulVec_orthantQPMinimizer hS v]
  exact quadDualObj_le_half_quadForm_orthantQPMinimizer hS v hγ

/-- The image `(quadDualObj S v) '' upperOrthant (0 : ι → ℝ)` attains its greatest value
`(1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v)` at `S⁻¹ *ᵥ orthantQPMinimizer S v` when
`S.PosDef`. -/
theorem isGreatest_quadDualObj_upperOrthant_zero {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) :
    IsGreatest ((quadDualObj S v) '' upperOrthant (0 : ι → ℝ))
      ((1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v)) := by
  refine ⟨⟨S⁻¹ *ᵥ orthantQPMinimizer S v, ?_, quadDualObj_inv_mulVec_orthantQPMinimizer hS v⟩, ?_⟩
  · exact mem_upperOrthant.mpr (inv_mulVec_orthantQPMinimizer_nonneg hS v)
  · rintro _ ⟨γ, hγ, rfl⟩
    exact quadDualObj_le_half_quadForm_orthantQPMinimizer hS v hγ

/-- Exact dual maximization value over the nonnegative orthant `upperOrthant 0`:
`sSup ((quadDualObj S v) '' upperOrthant 0) = (1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v)`. -/
theorem sSup_quadDualObj_upperOrthant_zero {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ) :
    sSup ((quadDualObj S v) '' upperOrthant (0 : ι → ℝ)) =
      (1 / 2) * quadForm S⁻¹ (orthantQPMinimizer S v) :=
  (isGreatest_quadDualObj_upperOrthant_zero hS v).csSup_eq

/-- Active-set block reduction for the orthant dual maximum over `upperOrthant 0`. -/
theorem sSup_quadDualObj_upperOrthant_zero_eq_activeSet {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) :
    sSup ((quadDualObj S v) '' upperOrthant (0 : ι → ℝ)) =
      (1 / 2) * ((v ∘ (↑· : activeSet S v → ι)) ⬝ᵥ
        ((S.submatrix (↑· : activeSet S v → ι) (↑· : activeSet S v → ι))⁻¹ *ᵥ
          (v ∘ (↑· : activeSet S v → ι)))) := by
  rw [sSup_quadDualObj_upperOrthant_zero hS v, quadForm_inv_orthantQPMinimizer_eq hS v]

/-- Every nonempty-set dual maximum is bounded above by the unconstrained maximum
`(1 / 2) * quadForm S⁻¹ v`. -/
theorem sSup_quadDualObj_image_le {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ)
    {K : Set (ι → ℝ)} (hK : K.Nonempty) :
    sSup ((quadDualObj S v) '' K) ≤ (1 / 2) * quadForm S⁻¹ v :=
  csSup_le (hK.image _) fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ quadDualObj_le_half_quadForm_inv hS v γ

end OrthantDecidable

section FaceMonotonicityAndLowDim

variable {ι : Type*} [Fintype ι]

/-- Face/subset monotonicity of the dual maximum: if `K₁ ⊆ K₂` and `K₁` is nonempty, then
`sSup ((quadDualObj S v) '' K₁) ≤ sSup ((quadDualObj S v) '' K₂)` for `S.PosDef`. -/
theorem sSup_quadDualObj_image_mono {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ)
    {K₁ K₂ : Set (ι → ℝ)} (hK₁ : K₁.Nonempty) (hsub : K₁ ⊆ K₂) :
    sSup ((quadDualObj S v) '' K₁) ≤ sSup ((quadDualObj S v) '' K₂) :=
  csSup_le_csSup (bddAbove_quadDualObj_image hS v K₂) (hK₁.image _) (Set.image_mono hsub)

/-- Every nonempty-set dual maximum is bounded above by `sSup (Set.range (quadDualObj S v))`. -/
theorem sSup_quadDualObj_image_le_range {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ)
    {K : Set (ι → ℝ)} (hK : K.Nonempty) :
    sSup ((quadDualObj S v) '' K) ≤ sSup (Set.range (quadDualObj S v)) := by
  classical
  rw [sSup_range_quadDualObj hS v]
  exact sSup_quadDualObj_image_le hS v hK

/-- When `0 ∈ K` and `S.PosDef`, the constrained dual maximum on `K` is nonnegative. -/
theorem sSup_quadDualObj_image_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ)
    {K : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ K) :
    0 ≤ sSup ((quadDualObj S v) '' K) :=
  le_csSup (bddAbove_quadDualObj_image hS v K) ⟨0, h0, quadDualObj_zero S v⟩

/-- Closed-form `1`-dimensional (`Unique ι`) orthant dual maximum over `upperOrthant 0`. -/
theorem sSup_quadDualObj_upperOrthant_zero_unique [Unique ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) :
    sSup ((quadDualObj S v) '' upperOrthant (0 : ι → ℝ)) =
      if 0 ≤ v default then (1 / 2) * (S default default)⁻¹ * (v default) ^ 2 else 0 := by
  classical
  let _ := hS.isUnit.invertible
  have hS_pos : 0 < S default default := by
    have h1 : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      simpa using congrFun h0 default
    simpa [quadForm_apply, mulVec, dotProduct] using quadForm_pos_of_posDef hS h1
  have hinv_eq : S⁻¹ default default = (S default default)⁻¹ := by
    have hmul : (S * S⁻¹) default default = 1 := by rw [mul_inv_of_invertible, one_apply_eq]
    rw [Matrix.mul_apply, Fintype.sum_unique] at hmul
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  rw [sSup_quadDualObj_upperOrthant_zero hS v]
  split_ifs with hv
  · rcases lt_or_eq_of_le hv with hv_pos | hv_zero
    · have hmin : orthantQPMinimizer S v = v := by
        refine (forall_pos_inv_mulVec_iff hS v).mp (fun i ↦ ?_) |>.2
        rw [Unique.eq_default i, mulVec, dotProduct, Fintype.sum_unique, hinv_eq]
        exact mul_pos (inv_pos.mpr hS_pos) hv_pos
      rw [hmin, quadForm_apply, dotProduct, Fintype.sum_unique, mulVec, dotProduct,
        Fintype.sum_unique, hinv_eq]
      ring
    · have hv_fun : v = 0 := funext fun i ↦ by rw [Unique.eq_default i, ← hv_zero, Pi.zero_apply]
      have hmin : orthantQPMinimizer S v = 0 := by
        refine (eq_orthantQPMinimizer_iff hS).mp ?_ |>.symm
        refine (isOrthantQPMinimizer_iff).mpr ⟨?_, fun y _ ↦ ?_⟩
        · rw [hv_fun]; exact self_mem_upperOrthant 0
        · rw [quadForm_zero]; exact quadForm_nonneg_of_posDef hS.inv y
      rw [hmin, quadForm_zero, mul_zero, ← hv_zero]
      ring
  · have hv_lt : v default < 0 := lt_of_not_ge hv
    have hmin : orthantQPMinimizer S v = 0 := by
      refine (eq_orthantQPMinimizer_iff hS).mp ?_ |>.symm
      refine (isOrthantQPMinimizer_iff).mpr ⟨mem_upperOrthant.mpr fun i ↦ ?_, fun y _ ↦ ?_⟩
      · rw [Unique.eq_default i, Pi.zero_apply]; exact hv_lt.le
      · rw [quadForm_zero]; exact quadForm_nonneg_of_posDef hS.inv y
    rw [hmin, quadForm_zero, mul_zero]

omit [Fintype ι] in
/-- Closed-form `Fin 1` orthant dual maximum over `upperOrthant 0`. -/
theorem sSup_quadDualObj_upperOrthant_zero_fin_one {S : Matrix (Fin 1) (Fin 1) ℝ}
    (hS : S.PosDef) (v : Fin 1 → ℝ) :
    sSup ((quadDualObj S v) '' upperOrthant (0 : Fin 1 → ℝ)) =
      if 0 ≤ v 0 then (1 / 2) * (S 0 0)⁻¹ * (v 0) ^ 2 else 0 := by
  simpa using sSup_quadDualObj_upperOrthant_zero_unique hS v

end FaceMonotonicityAndLowDim

end OrthantDualMax

/-! ### 5. Coercivity, compact-ball localization, continuity, and measurability -/

section CoercivityAndLocalization

variable {ι : Type*} [Fintype ι]

private lemma abs_dotProduct_le_card_mul_norm (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ (Fintype.card ι : ℝ) * ‖x‖ * ‖y‖ := by
  rw [dotProduct]
  calc |∑ i : ι, x i * y i|
      ≤ ∑ i : ι, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |x i| * |y i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ _i : ι, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖x‖ * ‖y‖ := by simp [mul_assoc]

/-- Coercivity of a positive-definite matrix quadratic form on `ι → ℝ`:
`∃ c > 0, ∀ γ, c * ‖γ‖ ^ 2 ≤ quadForm S γ`, proved via compactness of the unit sphere. -/
theorem coercive_quadForm_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ c > 0, ∀ γ : ι → ℝ, c * ‖γ‖ ^ 2 ≤ quadForm S γ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨1, zero_lt_one, fun γ ↦ ?_⟩
    have hγ : γ = 0 := funext fun i ↦ (IsEmpty.false i).elim
    subst hγ
    simp
  · have hsp_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
      refine ⟨fun _ ↦ 1, ?_⟩
      simp [pi_norm_const]
    have hsp_compact : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
    obtain ⟨γ₀, hγ₀_mem, hγ₀_min⟩ :=
      hsp_compact.exists_isMinOn hsp_ne (continuous_quadForm S).continuousOn
    have hγ₀_norm : ‖γ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hγ₀_mem
    have hγ₀_ne : γ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hγ₀_norm
    have hc_pos : 0 < quadForm S γ₀ := quadForm_pos_of_posDef hS hγ₀_ne
    refine ⟨quadForm S γ₀, hc_pos, fun γ ↦ ?_⟩
    by_cases hγ : γ = 0
    · subst hγ; simp
    · have hnorm_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
      set u : ι → ℝ := ‖γ‖⁻¹ • γ
      have hu_mem : u ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos)]
        exact inv_mul_cancel₀ hnorm_pos.ne'
      have hu_ge : quadForm S γ₀ ≤ quadForm S u := hγ₀_min hu_mem
      have hγ_eq : γ = ‖γ‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      conv_rhs => rw [hγ_eq, quadForm_smul]
      nlinarith [sq_nonneg ‖γ‖]

private lemma quadDualObj_le_of_coercive {S : Matrix ι ι ℝ} {c : ℝ}
    (hcoerc : ∀ γ : ι → ℝ, c * ‖γ‖ ^ 2 ≤ quadForm S γ) (v γ : ι → ℝ) :
    quadDualObj S v γ ≤ (Fintype.card ι : ℝ) * ‖v‖ * ‖γ‖ - (c / 2) * ‖γ‖ ^ 2 := by
  have hdot : γ ⬝ᵥ v ≤ (Fintype.card ι : ℝ) * ‖v‖ * ‖γ‖ := by
    have h1 := (abs_le.mp (abs_dotProduct_le_card_mul_norm γ v)).2
    linarith
  have hq := hcoerc γ
  rw [quadDualObj_apply]
  linarith

private lemma quadDualObj_le_neg_abs_sub_one_of_norm_gt {S : Matrix ι ι ℝ} {c A m : ℝ}
    (hc : 0 < c) (hcoerc : ∀ γ : ι → ℝ, c * ‖γ‖ ^ 2 ≤ quadForm S γ)
    {v γ : ι → ℝ} (hAv : (Fintype.card ι : ℝ) * ‖v‖ ≤ A)
    {b : ℝ} (hb1 : 1 ≤ b) (hbb : 2 * (A + |m| + 1) / c ≤ b) (hgt : b < ‖γ‖) :
    quadDualObj S v γ ≤ m := by
  have h1_lt : 1 < ‖γ‖ := lt_of_le_of_lt hb1 hgt
  have hcb : (c / 2) * (2 * (A + |m| + 1) / c) = A + |m| + 1 := by field_simp [hc.ne']
  have hcb_le : (c / 2) * b ≥ A + |m| + 1 := by
    linarith [mul_le_mul_of_nonneg_left hbb (by positivity : 0 ≤ c / 2)]
  have h2 : A + |m| + 1 < (c / 2) * ‖γ‖ := by
    linarith [mul_lt_mul_of_pos_left hgt (by positivity : 0 < c / 2)]
  have hsub : |m| + 1 < (c / 2) * ‖γ‖ - A := by linarith
  have hprod : |m| + 1 < ‖γ‖ * ((c / 2) * ‖γ‖ - A) := by
    calc |m| + 1 < (c / 2) * ‖γ‖ - A := hsub
      _ = 1 * ((c / 2) * ‖γ‖ - A) := (one_mul _).symm
      _ ≤ ‖γ‖ * ((c / 2) * ‖γ‖ - A) :=
          mul_le_mul_of_nonneg_right h1_lt.le (by linarith [abs_nonneg m])
  have hle_coerc := quadDualObj_le_of_coercive hcoerc v γ
  have hAv_γ : (Fintype.card ι : ℝ) * ‖v‖ * ‖γ‖ ≤ A * ‖γ‖ :=
    mul_le_mul_of_nonneg_right hAv (norm_nonneg γ)
  have hm_neg : -|m| ≤ m := neg_abs_le m
  nlinarith

/-- Explicit-radius compact-ball localization: if `0 ∈ K`, `0 ≤ b`, and `quadDualObj S v γ ≤
quadDualObj S v 0` for all `γ ∈ K` with `b < ‖γ‖`, then intersecting `K` with
`Metric.closedBall 0 b` preserves `sSup ((quadDualObj S v) '' ·)`. -/
theorem sSup_quadDualObj_inter_closedBall_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) {K : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ K) {b : ℝ} (hb : 0 ≤ b)
    (hloc : ∀ γ ∈ K, b < ‖γ‖ → quadDualObj S v γ ≤ quadDualObj S v 0) :
    sSup ((quadDualObj S v) '' (K ∩ Metric.closedBall 0 b)) = sSup ((quadDualObj S v) '' K) := by
  have h0_ball : (0 : ι → ℝ) ∈ K ∩ Metric.closedBall 0 b :=
    ⟨h0, Metric.mem_closedBall_self hb⟩
  have hbdd_K : BddAbove ((quadDualObj S v) '' K) := bddAbove_quadDualObj_image hS v K
  have hbdd_ball : BddAbove ((quadDualObj S v) '' (K ∩ Metric.closedBall 0 b)) :=
    bddAbove_quadDualObj_image hS v (K ∩ Metric.closedBall 0 b)
  refine le_antisymm ?_ ?_
  · exact csSup_le_csSup hbdd_K ⟨quadDualObj S v 0, ⟨0, h0_ball, rfl⟩⟩
      (Set.image_mono Set.inter_subset_left)
  · refine csSup_le ⟨quadDualObj S v 0, ⟨0, h0, rfl⟩⟩ fun _ ⟨γ, hγK, hγeq⟩ ↦ ?_
    rw [← hγeq]
    by_cases hle : ‖γ‖ ≤ b
    · have hmem : γ ∈ K ∩ Metric.closedBall 0 b :=
        ⟨hγK, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
      exact le_csSup hbdd_ball ⟨γ, hmem, rfl⟩
    · have hgt : b < ‖γ‖ := lt_of_not_ge hle
      exact (hloc γ hγK hgt).trans (le_csSup hbdd_ball ⟨0, h0_ball, rfl⟩)

/-- For positive-definite `S` and any `v : ι → ℝ`, there exists a radius `b > 0` outside which
`quadDualObj S v γ < 0` strictly. -/
theorem exists_pos_quadDualObj_lt_zero_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) :
    ∃ b > 0, ∀ γ : ι → ℝ, b < ‖γ‖ → quadDualObj S v γ < 0 := by
  obtain ⟨c, hc, hcoerc⟩ := coercive_quadForm_of_posDef hS
  set A : ℝ := (Fintype.card ι : ℝ) * ‖v‖
  set b : ℝ := 2 * (A + 1) / c
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hb_pos : 0 < b := div_pos (by linarith) hc
  refine ⟨b, hb_pos, fun γ hγ ↦ ?_⟩
  have hle := quadDualObj_le_of_coercive hcoerc v γ
  have hγ_pos : 0 < ‖γ‖ := lt_trans hb_pos hγ
  have hlin : A + 1 < (c / 2) * ‖γ‖ := by
    have := mul_lt_mul_of_pos_left hγ (by positivity : 0 < c / 2)
    have hcb : (c / 2) * b = A + 1 := by simp only [b]; field_simp [hc.ne']
    linarith
  have hprod : ‖γ‖ * (A - (c / 2) * ‖γ‖) < 0 := mul_neg_of_pos_of_neg hγ_pos (by linarith)
  linarith

/-- Simultaneous negative-tail and compact-ball localization for any set `K` containing `0` when
`S.PosDef`. -/
theorem exists_pos_sSup_quadDualObj_inter_closedBall_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) {K : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ K) :
    ∃ b > 0, (∀ γ : ι → ℝ, b < ‖γ‖ → quadDualObj S v γ < 0) ∧
      sSup ((quadDualObj S v) '' (K ∩ Metric.closedBall 0 b)) = sSup ((quadDualObj S v) '' K) := by
  obtain ⟨b, hb_pos, hneg⟩ := exists_pos_quadDualObj_lt_zero_of_posDef hS v
  refine ⟨b, hb_pos, hneg, sSup_quadDualObj_inter_closedBall_eq hS v h0 hb_pos.le fun γ _ hγ ↦ ?_⟩
  rw [quadDualObj_zero]
  exact (hneg γ hγ).le

/-- Attainment of the constrained dual maximum on any nonempty closed set `K : Set (ι → ℝ)` when
`S.PosDef`. -/
theorem exists_isMaxOn_quadDualObj_of_isClosed {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) {K : Set (ι → ℝ)} (hK : IsClosed K) (hK_ne : K.Nonempty) :
    ∃ γ ∈ K, IsMaxOn (quadDualObj S v) K γ := by
  obtain ⟨γ₀, hγ₀⟩ := hK_ne
  obtain ⟨c, hc, hcoerc⟩ := coercive_quadForm_of_posDef hS
  set m : ℝ := quadDualObj S v γ₀
  set A : ℝ := (Fintype.card ι : ℝ) * ‖v‖
  set b : ℝ := max ‖γ₀‖ (max 1 (2 * (A + |m| + 1) / c))
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb_γ₀ : ‖γ₀‖ ≤ b := le_max_left _ _
  have hbb : 2 * (A + |m| + 1) / c ≤ b := le_trans (le_max_right _ _) (le_max_right _ _)
  let C : Set (ι → ℝ) := K ∩ Metric.closedBall 0 b
  have hC_ne : C.Nonempty :=
    ⟨γ₀, hγ₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hb_γ₀⟩
  have hC_compact : IsCompact C :=
    Metric.isCompact_of_isClosed_isBounded (hK.inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  obtain ⟨γ_star, hγ_star_C, hγ_star_max⟩ :=
    hC_compact.exists_isMaxOn hC_ne (continuous_quadDualObj S v).continuousOn
  refine ⟨γ_star, hγ_star_C.1, fun γ hγK ↦ ?_⟩
  by_cases hle : ‖γ‖ ≤ b
  · exact hγ_star_max ⟨hγK, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
  · have htail := quadDualObj_le_neg_abs_sub_one_of_norm_gt hc hcoerc le_rfl hb1 hbb
      (lt_of_not_ge hle)
    have hm_le : m ≤ quadDualObj S v γ_star :=
      hγ_star_max ⟨hγ₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hb_γ₀⟩
    exact htail.trans hm_le

/-- Greatest-element attainment on any nonempty closed set `K : Set (ι → ℝ)` when `S.PosDef`. -/
theorem exists_isGreatest_quadDualObj_of_isClosed {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : ι → ℝ) {K : Set (ι → ℝ)} (hK : IsClosed K) (hK_ne : K.Nonempty) :
    ∃ γ ∈ K, IsGreatest ((quadDualObj S v) '' K) (quadDualObj S v γ) := by
  obtain ⟨γ, hγK, hmax⟩ := exists_isMaxOn_quadDualObj_of_isClosed hS v hK hK_ne
  refine ⟨γ, hγK, ⟨γ, hγK, rfl⟩, ?_⟩
  rintro _ ⟨γ', hγ'K, rfl⟩
  exact hmax hγ'K

/-- Continuity of `v ↦ sSup ((quadDualObj S v) '' K)` for any nonempty set `K : Set (ι → ℝ)`
when `S.PosDef` (and hence in particular for every nonempty closed set containing `0`). -/
theorem continuous_sSup_quadDualObj_image {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {K : Set (ι → ℝ)} (hK : K.Nonempty) :
    Continuous fun v : ι → ℝ ↦ sSup ((quadDualObj S v) '' K) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  obtain ⟨γ₀, hγ₀⟩ := hK
  obtain ⟨c, hc, hcoerc⟩ := coercive_quadForm_of_posDef hS
  set N : ℝ := (Fintype.card ι : ℝ)
  set m : ℝ := quadDualObj S v₀ γ₀ - 1
  set A : ℝ := N * (‖v₀‖ + 1)
  set r : ℝ := min 1 (1 / (2 * (N * ‖γ₀‖ + 1)))
  set b : ℝ := max ‖γ₀‖ (max 1 (2 * (A + |m| + 1) / c))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb_γ₀ : ‖γ₀‖ ≤ b := le_max_left _ _
  have hbb : 2 * (A + |m| + 1) / c ≤ b := le_trans (le_max_right _ _) (le_max_right _ _)
  let C : Set (ι → ℝ) := K ∩ Metric.closedBall 0 b
  have hγ₀_C : γ₀ ∈ C :=
    ⟨hγ₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hb_γ₀⟩
  have hC_ne : C.Nonempty := ⟨γ₀, hγ₀_C⟩
  have hcongr : (fun v ↦ sSup ((quadDualObj S v) '' C)) =ᶠ[nhds v₀]
      (fun v ↦ sSup ((quadDualObj S v) '' K)) := by
    filter_upwards [Metric.ball_mem_nhds v₀ hr_pos] with v hv
    have hv_dist : ‖v - v₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hv_norm : ‖v‖ ≤ ‖v₀‖ + 1 := by
      have htri := norm_add_le (v - v₀) v₀
      rw [sub_add_cancel] at htri
      linarith [hv_dist.le, min_le_left (1 : ℝ) (1 / (2 * (N * ‖γ₀‖ + 1)))]
    have hm_lt : m < quadDualObj S v γ₀ := by
      have hdiff := abs_dotProduct_le_card_mul_norm γ₀ (v - v₀)
      rw [← quadDualObj_sub_left S v v₀ γ₀] at hdiff
      have hr2 : r ≤ 1 / (2 * (N * ‖γ₀‖ + 1)) := min_le_right _ _
      have hstep : N * ‖γ₀‖ * ‖v - v₀‖ ≤ N * ‖γ₀‖ / (2 * (N * ‖γ₀‖ + 1)) := by
        calc N * ‖γ₀‖ * ‖v - v₀‖
            ≤ N * ‖γ₀‖ * (1 / (2 * (N * ‖γ₀‖ + 1))) :=
              mul_le_mul_of_nonneg_left (hv_dist.le.trans hr2) (mul_nonneg hN (norm_nonneg γ₀))
          _ = N * ‖γ₀‖ / (2 * (N * ‖γ₀‖ + 1)) := by ring
      have hhalf : N * ‖γ₀‖ / (2 * (N * ‖γ₀‖ + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        linarith
      linarith [(abs_le.mp hdiff).1]
    have hbdd_K := bddAbove_quadDualObj_image hS v K
    have hbdd_C := bddAbove_quadDualObj_image hS v C
    refine le_antisymm ?_ ?_
    · exact csSup_le_csSup hbdd_K (hC_ne.image _) (Set.image_mono Set.inter_subset_left)
    · refine csSup_le ⟨quadDualObj S v γ₀, ⟨γ₀, hγ₀, rfl⟩⟩ fun _ ⟨γ, hγK, hγeq⟩ ↦ ?_
      rw [← hγeq]
      by_cases hle : ‖γ‖ ≤ b
      · exact le_csSup hbdd_C
          ⟨γ, ⟨hγK, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩, rfl⟩
      · have htail := quadDualObj_le_neg_abs_sub_one_of_norm_gt hc hcoerc
          (mul_le_mul_of_nonneg_left hv_norm hN) hb1 hbb (lt_of_not_ge hle)
        exact (htail.trans hm_lt.le).trans (le_csSup hbdd_C ⟨γ₀, hγ₀_C, rfl⟩)
  have hcont_C : Continuous fun v ↦ sSup ((quadDualObj S v) '' C) := by
    rw [Metric.continuous_iff]
    intro v ε hε
    set L : ℝ := N * b + 1
    have hL_pos : 0 < L := by
      have : 0 < b := lt_of_lt_of_le zero_lt_one hb1
      positivity
    refine ⟨ε / L, div_pos hε hL_pos, fun u hu ↦ ?_⟩
    rw [Real.dist_eq]
    have hlip (w₁ w₂ : ι → ℝ) :
        sSup ((quadDualObj S w₁) '' C) - sSup ((quadDualObj S w₂) '' C) ≤
          N * b * ‖w₁ - w₂‖ := by
      refine sub_le_iff_le_add.mpr (csSup_le (hC_ne.image _) fun _ ⟨γ, hγC, hγeq⟩ ↦ ?_)
      rw [← hγeq]
      have hγ_norm : ‖γ‖ ≤ b := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hγC.2
      have hdiff := abs_dotProduct_le_card_mul_norm γ (w₁ - w₂)
      rw [← quadDualObj_sub_left S w₁ w₂ γ] at hdiff
      have hbound : N * ‖γ‖ * ‖w₁ - w₂‖ ≤ N * b * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_norm hN) (norm_nonneg _)
      have hsup2 : quadDualObj S w₂ γ ≤ sSup ((quadDualObj S w₂) '' C) :=
        le_csSup (bddAbove_quadDualObj_image hS w₂ C) ⟨γ, hγC, rfl⟩
      linarith [(abs_le.mp hdiff).2]
    have habs : |sSup ((quadDualObj S u) '' C) - sSup ((quadDualObj S v) '' C)| ≤
        N * b * ‖u - v‖ := by
      have h2 := hlip v u
      rw [norm_sub_rev] at h2
      exact abs_le.mpr ⟨by linarith, hlip u v⟩
    have huv_dist : ‖u - v‖ < ε / L := by simpa [dist_eq_norm] using hu
    by_cases hNb : N * b = 0
    · exact lt_of_le_of_lt habs (by rw [hNb, zero_mul]; exact hε)
    · have hNb_pos : 0 < N * b :=
        lt_of_le_of_ne (mul_nonneg hN (le_trans zero_le_one hb1)) (Ne.symm hNb)
      have hmul : N * b * ‖u - v‖ < N * b * (ε / L) :=
        mul_lt_mul_of_pos_left huv_dist hNb_pos
      have hle_eps : N * b * (ε / L) ≤ ε := by
        have hNL : N * b ≤ L := by simp [L]
        calc N * b * (ε / L) ≤ L * (ε / L) :=
            mul_le_mul_of_nonneg_right hNL (div_pos hε hL_pos).le
          _ = ε := mul_div_cancel₀ ε hL_pos.ne'
      exact lt_of_le_of_lt habs (lt_of_lt_of_le hmul hle_eps)
  exact hcont_C.continuousAt.congr hcongr

/-- Borel measurability of `v ↦ sSup ((quadDualObj S v) '' K)` for any nonempty set
`K : Set (ι → ℝ)` when `S.PosDef`. -/
theorem measurable_sSup_quadDualObj_image {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {K : Set (ι → ℝ)} (hK : K.Nonempty) :
    Measurable fun v : ι → ℝ ↦ sSup ((quadDualObj S v) '' K) :=
  (continuous_sSup_quadDualObj_image hS hK).measurable

/-- Continuity of `x ↦ sSup ((quadDualObj S x.ofLp) '' K)` on `EuclideanSpace ℝ ι` for any
nonempty set `K : Set (ι → ℝ)` when `S.PosDef`. -/
theorem continuous_sSup_quadDualObj_image_ofLp {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {K : Set (ι → ℝ)} (hK : K.Nonempty) :
    Continuous fun x : EuclideanSpace ℝ ι ↦ sSup ((quadDualObj S x.ofLp) '' K) :=
  (continuous_sSup_quadDualObj_image hS hK).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))

/-- Borel measurability of `x ↦ sSup ((quadDualObj S x.ofLp) '' K)` on `EuclideanSpace ℝ ι` for
any nonempty set `K : Set (ι → ℝ)` when `S.PosDef`. -/
theorem measurable_sSup_quadDualObj_image_ofLp {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {K : Set (ι → ℝ)} (hK : K.Nonempty) :
    Measurable fun x : EuclideanSpace ℝ ι ↦ sSup ((quadDualObj S x.ofLp) '' K) :=
  (continuous_sSup_quadDualObj_image_ofLp hS hK).measurable

end CoercivityAndLocalization

/-! ### 6. Unboundedness sharpness -/

section Sharpness

/-- Sharpness for singular positive-semidefinite matrices: `S.PosDef` cannot be weakened to
`S.PosSemidef`, as `quadDualObj S v` can be unbounded above even on `upperOrthant 0`. -/
theorem exists_not_bddAbove_quadDualObj_of_posSemidef_not_posDef :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      S.PosSemidef ∧ ¬ S.PosDef ∧
        ¬ BddAbove ((quadDualObj S v) '' upperOrthant (0 : Fin 2 → ℝ)) ∧
        ¬ BddAbove (Set.range (quadDualObj S v)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hS_psd : S.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    · simp only [dotProduct, mulVec, Fin.sum_univ_two, S, of_apply, star_trivial]
      norm_num; exact mul_self_nonneg (x 0)
  have hS_not_pd : ¬ S.PosDef := by
    intro hpd
    have hne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 1; norm_num at h1
    have hpos := quadForm_pos_of_posDef hpd hne
    simp [quadForm_apply, dotProduct, mulVec, Fin.sum_univ_two, S] at hpos
  let v : Fin 2 → ℝ := ![0, 1]
  have hnot_orth : ¬ BddAbove ((quadDualObj S v) '' upperOrthant (0 : Fin 2 → ℝ)) := by
    rintro ⟨M, hM⟩
    let γ : Fin 2 → ℝ := ![0, max M 0 + 1]
    have hγ_mem : γ ∈ upperOrthant (0 : Fin 2 → ℝ) := mem_upperOrthant.mpr fun i ↦ by
      fin_cases i
      · simp [γ]
      · simp [γ]; linarith [le_max_right M 0]
    have hval : quadDualObj S v γ = max M 0 + 1 := by
      simp [quadDualObj_apply, quadForm_apply, dotProduct, mulVec, Fin.sum_univ_two, S, v, γ]
    have hle := hM ⟨γ, hγ_mem, rfl⟩; rw [hval] at hle; linarith [le_max_left M 0]
  have hnot_range : ¬ BddAbove (Set.range (quadDualObj S v)) := fun hbdd ↦
    hnot_orth (hbdd.mono (Set.image_subset_range _ _))
  exact ⟨S, v, hS_psd, hS_not_pd, hnot_orth, hnot_range⟩

/-- Sharpness for indefinite standardized symmetric matrices: symmetry and unit diagonal do not
prevent unboundedness of `quadDualObj S 0` on `upperOrthant 0` when `¬ S.PosDef`. -/
theorem exists_not_bddAbove_quadDualObj_of_isStandardized_not_posDef :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.IsSymm ∧ S.IsStandardized ∧ ¬ S.PosDef ∧
        ¬ BddAbove ((quadDualObj S 0) '' upperOrthant (0 : Fin 2 → ℝ)) ∧
        ¬ BddAbove (Set.range (quadDualObj S 0)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -2
  have hS_symm : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_std : S.IsStandardized := fun i ↦ by fin_cases i <;> simp [S]
  have hS_not_pd : ¬ S.PosDef := by
    intro hpd
    have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 0; norm_num at h1
    have hpos := quadForm_pos_of_posDef hpd hne
    simp [quadForm_apply, dotProduct, mulVec, Fin.sum_univ_two, S] at hpos; norm_num at hpos
  have hnot_orth : ¬ BddAbove ((quadDualObj S 0) '' upperOrthant (0 : Fin 2 → ℝ)) := by
    rintro ⟨M, hM⟩
    let t : ℝ := max M 0 + 1
    let γ : Fin 2 → ℝ := ![t, t]
    have hγ_mem : γ ∈ upperOrthant (0 : Fin 2 → ℝ) := mem_upperOrthant.mpr fun i ↦ by
      fin_cases i <;> (simp [γ, t]; linarith [le_max_right M 0])
    have hval : quadDualObj S 0 γ = t ^ 2 := by
      simp only [quadDualObj_apply, quadForm_apply, dotProduct, mulVec, Fin.sum_univ_two, S,
        of_apply, γ]
      norm_num; ring
    have hle := hM ⟨γ, hγ_mem, rfl⟩
    rw [hval] at hle
    have ht1 : 1 ≤ t := by simp only [t]; linarith [le_max_right M 0]
    have htsq : t ≤ t ^ 2 := by nlinarith
    have hMt : M < t := by simp only [t]; linarith [le_max_left M 0]
    linarith
  have hnot_range : ¬ BddAbove (Set.range (quadDualObj S 0)) := fun hbdd ↦
    hnot_orth (hbdd.mono (Set.image_subset_range _ _))
  exact ⟨S, hS_symm, hS_std, hS_not_pd, hnot_orth, hnot_range⟩

end Sharpness

end PaperLib.OrthantQuadraticProgram
