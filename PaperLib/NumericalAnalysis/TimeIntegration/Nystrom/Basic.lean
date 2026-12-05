module

public import PaperLib.NumericalAnalysis.TimeIntegration.PerturbedRungeKutta

/-!
# Runge–Kutta–Nyström Tableaus, Stage Equations, and Order Conditions

Core definitions, norms, Lipschitz-free explicit stage evaluation, coupled position-velocity
stability on `E × E`, Banach contraction stage solvability, algebraic order conditions through
order 5, and canonical explicit 4th-order (3-stage) and 5th-order (4-stage) Runge–Kutta–Nyström
tableaus for second-order differential equations $y'' = f(x, y)$.

## Main declarations

- `NystromTableau`, `NystromTableau.IsExplicit`, `NystromTableau.IsDiagonallyImplicit`,
  `NystromTableau.IsPosConsistent`, `NystromTableau.rowSumNorm`, `NystromTableau.posWeightNorm`,
  `NystromTableau.velWeightNorm`, `NystromTableau.nodeRadius`: Runge–Kutta–Nyström tableau data,
  structural predicates, and $\ell^\infty$/$\ell^1$ tableau norms.
- `NystromTableau.stageMap`, `NystromTableau.stageOutPos`, `NystromTableau.stageOutVel`,
  `NystromTableau.stageF`, `NystromTableau.IsStageSolution`, `NystromTableau.explicitStages`,
  `NystromTableau.explicitStepPos`, `NystromTableau.explicitStepVel`,
  `NystromTableau.explicitStepF`, `NystromTableau.explicitStep`,
  `NystromTableau.explicitRollout`, `NystromTableau.isStageSolution_explicitStages`,
  `NystromTableau.eq_explicitStages_of_isStageSolution`,
  `NystromTableau.existsUnique_isStageSolution_of_isExplicit`,
  `NystromTableau.explicitStepPos_eq_add_smul_F`: stage equations, Lipschitz-free explicit
  recursion, uniqueness, and variable-step rollouts over arbitrary real modules.
- `NystromTableau.norm_explicitStages_sub_le`, `NystromTableau.norm_explicitStep_sub_le`,
  `NystromTableau.contractingWith_stageMap`, `NystromTableau.stages`,
  `NystromTableau.isStageSolution_stages`, `NystromTableau.eq_stages_of_isStageSolution`,
  `NystromTableau.existsUnique_isStageSolution`, `NystromTableau.rkNStep`,
  `NystromTableau.rkNStep_eq_explicitStep`: coupled `E × E` step stability and Banach contraction
  stage solvability for implicit and explicit Runge–Kutta–Nyström schemes.
- `NystromTableau.IsOrderOne`, `NystromTableau.IsOrderTwo`, `NystromTableau.IsOrderThree`,
  `NystromTableau.IsOrderFour`, `NystromTableau.IsOrderFive`,
  `NumericalAnalysis.nystromFourTableau`, `NumericalAnalysis.nystromFiveTableau`: algebraic
  Runge–Kutta–Nyström order conditions up to order 5 and canonical 3-stage 4th-order and 4-stage
  5th-order explicit tableaus.
-/

@[expose] public section

/-! ### Runge–Kutta–Nyström Tableaus and Norms -/

/-- An `m`-stage Runge–Kutta–Nyström tableau `(A, b, b̂, c)` for second-order systems
`y'' = f(x, y)`. -/
@[ext]
structure NystromTableau (m : ℕ) where
  /-- The `m × m` stage matrix `A = (a_{pq})`. -/
  matrix : Matrix (Fin m) (Fin m) ℝ
  /-- The `m`-component position quadrature weight vector `b = (b_p)`. -/
  posWeights : Fin m → ℝ
  /-- The `m`-component velocity quadrature weight vector `b̂ = (b̂_p)`. -/
  velWeights : Fin m → ℝ
  /-- The `m`-component stage node vector `c = (c_p)`. -/
  nodes : Fin m → ℝ

end

namespace NystromTableau

@[expose] public section

section StructureAndNorms
variable {m : ℕ}
/-- A Runge–Kutta–Nyström tableau `T` is explicit if `a_{pq} = 0` whenever `p ≤ q`. -/
def IsExplicit (T : NystromTableau m) : Prop := ∀ p q : Fin m, p ≤ q → T.matrix p q = 0

lemma isExplicit_def (T : NystromTableau m) :
    T.IsExplicit = ∀ p q : Fin m, p ≤ q → T.matrix p q = 0 := rfl

@[grind =] lemma isExplicit_iff {T : NystromTableau m} :
    T.IsExplicit ↔ ∀ p q : Fin m, p ≤ q → T.matrix p q = 0 := Iff.rfl

/-- A Runge–Kutta–Nyström tableau `T` is diagonally implicit if `a_{pq} = 0` whenever `p < q`. -/
def IsDiagonallyImplicit (T : NystromTableau m) : Prop :=
  ∀ p q : Fin m, p < q → T.matrix p q = 0

lemma isDiagonallyImplicit_def (T : NystromTableau m) :
    T.IsDiagonallyImplicit = ∀ p q : Fin m, p < q → T.matrix p q = 0 := rfl

@[grind =] lemma isDiagonallyImplicit_iff {T : NystromTableau m} :
    T.IsDiagonallyImplicit ↔ ∀ p q : Fin m, p < q → T.matrix p q = 0 := Iff.rfl

/-- Every explicit Runge–Kutta–Nyström tableau is diagonally implicit. -/
theorem IsExplicit.isDiagonallyImplicit {T : NystromTableau m} (h : T.IsExplicit) :
    T.IsDiagonallyImplicit := fun p q hpq ↦ h p q hpq.le

/-- A Runge–Kutta–Nyström tableau `T` satisfies the position consistency condition if
`∑_q a_{pq} = c_p ^ 2 / 2` for every stage `p : Fin m`. -/
def IsPosConsistent (T : NystromTableau m) : Prop :=
  ∀ p : Fin m, (∑ q : Fin m, T.matrix p q) = T.nodes p ^ 2 / 2

lemma isPosConsistent_def (T : NystromTableau m) :
    T.IsPosConsistent = ∀ p : Fin m, (∑ q : Fin m, T.matrix p q) = T.nodes p ^ 2 / 2 := rfl

@[grind =] lemma isPosConsistent_iff {T : NystromTableau m} :
    T.IsPosConsistent ↔ ∀ p : Fin m, (∑ q : Fin m, T.matrix p q) = T.nodes p ^ 2 / 2 := Iff.rfl

/-- The `ℓ^∞` row-sum matrix norm `‖A‖_∞ = max_p ∑_q |a_{pq}|` (`0` when `m = 0`). -/
noncomputable def rowSumNorm (T : NystromTableau m) : ℝ :=
  ↑(Finset.univ.sup fun p : Fin m ↦ ∑ q : Fin m, ‖T.matrix p q‖₊)

lemma rowSumNorm_def (T : NystromTableau m) :
    T.rowSumNorm = ↑(Finset.univ.sup fun p : Fin m ↦ ∑ q : Fin m, ‖T.matrix p q‖₊) := rfl

/-- The row-sum matrix norm of a Runge–Kutta–Nyström tableau is non-negative. -/
theorem rowSumNorm_nonneg (T : NystromTableau m) : 0 ≤ T.rowSumNorm := NNReal.coe_nonneg _

/-- Every row's absolute entry sum is bounded above by `T.rowSumNorm`. -/
theorem sum_abs_matrix_le_rowSumNorm (T : NystromTableau m) (p : Fin m) :
    (∑ q : Fin m, |T.matrix p q|) ≤ T.rowSumNorm := by
  have hsup : ((∑ q : Fin m, ‖T.matrix p q‖₊ : NNReal) : ℝ) ≤ T.rowSumNorm :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : Fin m ↦ ∑ q : Fin m, ‖T.matrix k q‖₊) (Finset.mem_univ p))
  simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hsup

/-- Every individual matrix entry magnitude `|a_{pq}|` is bounded above by `T.rowSumNorm`. -/
theorem abs_matrix_le_rowSumNorm (T : NystromTableau m) (p q : Fin m) :
    |T.matrix p q| ≤ T.rowSumNorm :=
  (Finset.single_le_sum (f := fun r : Fin m ↦ |T.matrix p r|)
    (fun r _ ↦ abs_nonneg (T.matrix p r)) (Finset.mem_univ q)).trans
      (T.sum_abs_matrix_le_rowSumNorm p)

/-- The `ℓ^1` position weight norm `‖b‖_1 = ∑_p |b_p|` of a Runge–Kutta–Nyström tableau. -/
noncomputable def posWeightNorm (T : NystromTableau m) : ℝ := ∑ p : Fin m, |T.posWeights p|

lemma posWeightNorm_def (T : NystromTableau m) :
    T.posWeightNorm = ∑ p : Fin m, |T.posWeights p| := rfl

/-- The `ℓ^1` position weight norm of a Runge–Kutta–Nyström tableau is non-negative. -/
theorem posWeightNorm_nonneg (T : NystromTableau m) : 0 ≤ T.posWeightNorm :=
  Finset.sum_nonneg fun p _ ↦ abs_nonneg (T.posWeights p)

/-- Every position weight magnitude `|b_p|` is bounded above by `T.posWeightNorm`. -/
theorem abs_posWeights_le_posWeightNorm (T : NystromTableau m) (p : Fin m) :
    |T.posWeights p| ≤ T.posWeightNorm :=
  Finset.single_le_sum (f := fun q : Fin m ↦ |T.posWeights q|)
    (fun q _ ↦ abs_nonneg (T.posWeights q)) (Finset.mem_univ p)

/-- The `ℓ^1` velocity weight norm `‖b̂‖_1 = ∑_p |b̂_p|` of a Runge–Kutta–Nyström tableau. -/
noncomputable def velWeightNorm (T : NystromTableau m) : ℝ := ∑ p : Fin m, |T.velWeights p|

lemma velWeightNorm_def (T : NystromTableau m) :
    T.velWeightNorm = ∑ p : Fin m, |T.velWeights p| := rfl

/-- The `ℓ^1` velocity weight norm of a Runge–Kutta–Nyström tableau is non-negative. -/
theorem velWeightNorm_nonneg (T : NystromTableau m) : 0 ≤ T.velWeightNorm :=
  Finset.sum_nonneg fun p _ ↦ abs_nonneg (T.velWeights p)

/-- Every velocity weight magnitude `|b̂_p|` is bounded above by `T.velWeightNorm`. -/
theorem abs_velWeights_le_velWeightNorm (T : NystromTableau m) (p : Fin m) :
    |T.velWeights p| ≤ T.velWeightNorm :=
  Finset.single_le_sum (f := fun q : Fin m ↦ |T.velWeights q|)
    (fun q _ ↦ abs_nonneg (T.velWeights q)) (Finset.mem_univ p)

/-- The `ℓ^∞` node radius `‖c‖_∞ = max_p |c_p|` (`0` when `m = 0`). -/
noncomputable def nodeRadius (T : NystromTableau m) : ℝ :=
  ↑(Finset.univ.sup fun p : Fin m ↦ ‖T.nodes p‖₊)

lemma nodeRadius_def (T : NystromTableau m) :
    T.nodeRadius = ↑(Finset.univ.sup fun p : Fin m ↦ ‖T.nodes p‖₊) := rfl

/-- The node radius of a Runge–Kutta–Nyström tableau is non-negative. -/
theorem nodeRadius_nonneg (T : NystromTableau m) : 0 ≤ T.nodeRadius := NNReal.coe_nonneg _

/-- Every stage node magnitude `|c_p|` is bounded above by `T.nodeRadius`. -/
theorem abs_nodes_le_nodeRadius (T : NystromTableau m) (p : Fin m) :
    |T.nodes p| ≤ T.nodeRadius := by
  have hsup : ((‖T.nodes p‖₊ : NNReal) : ℝ) ≤ T.nodeRadius :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun q : Fin m ↦ ‖T.nodes q‖₊) (Finset.mem_univ p))
  simpa [coe_nnNorm, Real.norm_eq_abs] using hsup
end StructureAndNorms

/-! ### Stage Equations and Lipschitz-Free Explicit Evaluation -/

section StageEquations
variable {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- The Runge–Kutta–Nyström stage fixed-point map `G_{T,f,x,h,w,w'} : (Fin m → E) → (Fin m → E)`
for the non-autonomous second-order system `y'' = f(x, y)`. -/
def stageMap (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E)
    (K : Fin m → E) (p : Fin m) : E :=
  f (x + T.nodes p * h)
    (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m, T.matrix p q • K q)

lemma stageMap_def (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E)
    (K : Fin m → E) :
    T.stageMap f x h w w' K = fun p ↦
      f (x + T.nodes p * h)
        (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m, T.matrix p q • K q) := rfl

@[simp, grind =] lemma stageMap_apply (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E)
    (K : Fin m → E) (p : Fin m) :
    T.stageMap f x h w w' K p =
      f (x + T.nodes p * h)
        (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m, T.matrix p q • K q) := rfl

/-- Position readout map `w + h • w' + h^2 • ∑_p b_p • K_p` from stage accelerations `K`. -/
def stageOutPos (T : NystromTableau m) (h : ℝ) (w w' : E) (K : Fin m → E) : E :=
  w + h • w' + h ^ 2 • ∑ p : Fin m, T.posWeights p • K p

lemma stageOutPos_def (T : NystromTableau m) (h : ℝ) :
    T.stageOutPos (E := E) h =
      fun w w' K ↦ w + h • w' + h ^ 2 • ∑ p : Fin m, T.posWeights p • K p := rfl

@[simp, grind =] lemma stageOutPos_apply (T : NystromTableau m) (h : ℝ) (w w' : E)
    (K : Fin m → E) :
    T.stageOutPos h w w' K = w + h • w' + h ^ 2 • ∑ p : Fin m, T.posWeights p • K p := rfl

/-- Velocity readout map `w' + h • ∑_p b̂_p • K_p` from stage accelerations `K`. -/
def stageOutVel (T : NystromTableau m) (h : ℝ) (w' : E) (K : Fin m → E) : E :=
  w' + h • ∑ p : Fin m, T.velWeights p • K p

lemma stageOutVel_def (T : NystromTableau m) (h : ℝ) :
    T.stageOutVel (E := E) h = fun w' K ↦ w' + h • ∑ p : Fin m, T.velWeights p • K p := rfl

@[simp, grind =] lemma stageOutVel_apply (T : NystromTableau m) (h : ℝ) (w' : E)
    (K : Fin m → E) :
    T.stageOutVel h w' K = w' + h • ∑ p : Fin m, T.velWeights p • K p := rfl

/-- Effective position increment `ℱ(h, w', K) = w' + h • ∑_p b_p • K_p`, satisfying
`T.stageOutPos h w w' K = w + h • T.stageF h w' K`. -/
def stageF (T : NystromTableau m) (h : ℝ) (w' : E) (K : Fin m → E) : E :=
  w' + h • ∑ p : Fin m, T.posWeights p • K p

lemma stageF_def (T : NystromTableau m) (h : ℝ) :
    T.stageF (E := E) h = fun w' K ↦ w' + h • ∑ p : Fin m, T.posWeights p • K p := rfl

@[simp, grind =] lemma stageF_apply (T : NystromTableau m) (h : ℝ) (w' : E) (K : Fin m → E) :
    T.stageF h w' K = w' + h • ∑ p : Fin m, T.posWeights p • K p := rfl

/-- Reconstruction of the position readout from `stageF`:
`T.stageOutPos h w w' K = w + h • T.stageF h w' K`. -/
theorem stageOutPos_eq_add_smul_stageF (T : NystromTableau m) (h : ℝ) (w w' : E)
    (K : Fin m → E) :
    T.stageOutPos h w w' K = w + h • T.stageF h w' K := by
  rw [stageOutPos_apply, stageF_apply, smul_add, smul_smul, ← sq, add_assoc]

/-- A tuple `K : Fin m → E` is a Runge–Kutta–Nyström stage solution at `(x, h, w, w')` if
`T.stageMap f x h w w' K = K`. -/
def IsStageSolution (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E)
    (K : Fin m → E) : Prop :=
  T.stageMap f x h w w' K = K

lemma isStageSolution_def (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E)
    (K : Fin m → E) :
    T.IsStageSolution f x h w w' K = (T.stageMap f x h w w' K = K) := rfl

@[simp, grind =] lemma isStageSolution_iff {T : NystromTableau m} {f : ℝ → E → E} {x h : ℝ}
    {w w' : E} {K : Fin m → E} :
    T.IsStageSolution f x h w w' K ↔ T.stageMap f x h w w' K = K := Iff.rfl

/-- Componentwise characterization of a Runge–Kutta–Nyström stage solution. -/
theorem isStageSolution_iff_forall {T : NystromTableau m} {f : ℝ → E → E} {x h : ℝ} {w w' : E}
    {K : Fin m → E} :
    T.IsStageSolution f x h w w' K ↔
      ∀ p : Fin m, f (x + T.nodes p * h)
        (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m, T.matrix p q • K q) = K p :=
  funext_iff

/-- Recursive stage acceleration vector of an explicit Runge–Kutta–Nyström tableau `T` over any
real module `E`, computed from strict lower-triangular entries `q.1 < p.1` with no Lipschitz or
completeness assumptions. -/
def explicitStages (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) : Fin m → E
  | p =>
    f (x + T.nodes p * h)
      (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m,
        if _ : q.1 < p.1 then T.matrix p q • T.explicitStages f x h w w' q else 0)
termination_by p => p.1

lemma explicitStages_def (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) :
    T.explicitStages f x h w w' = fun p ↦
      f (x + T.nodes p * h)
        (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m,
          if q.1 < p.1 then T.matrix p q • T.explicitStages f x h w w' q else 0) := by
  ext p
  conv_lhs => rw [explicitStages]
  rfl

@[grind =] lemma explicitStages_apply (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E)
    (p : Fin m) :
    T.explicitStages f x h w w' p =
      f (x + T.nodes p * h)
        (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m,
          if q.1 < p.1 then T.matrix p q • T.explicitStages f x h w w' q else 0) :=
  congrFun (T.explicitStages_def f x h w w') p

@[simp, grind =] lemma explicitStages_zero [NeZero m] (T : NystromTableau m) (f : ℝ → E → E)
    (x h : ℝ) (w w' : E) :
    T.explicitStages f x h w w' 0 = f (x + T.nodes 0 * h) (w + (T.nodes 0 * h) • w') := by
  rw [explicitStages_apply]; simp

@[simp, grind =] lemma explicitStages_zero_step (T : NystromTableau m) (f : ℝ → E → E) (x : ℝ)
    (w w' : E) (p : Fin m) : T.explicitStages f x 0 w w' p = f x w := by
  rw [explicitStages_apply]; simp

/-- Congruence of `NystromTableau.explicitStages` under strict lower-triangular matrix, node, and
vector-field agreement. -/
theorem explicitStages_congr {T₁ T₂ : NystromTableau m} {f₁ f₂ : ℝ → E → E} (x h : ℝ)
    (w w' : E) (hA : ∀ p q : Fin m, q.1 < p.1 → T₁.matrix p q = T₂.matrix p q)
    (hc : T₁.nodes = T₂.nodes) (hf : ∀ t : ℝ, ∀ u : E, f₁ t u = f₂ t u) :
    T₁.explicitStages f₁ x h w w' = T₂.explicitStages f₂ x h w w' := by
  ext p
  suffices hrec : ∀ k : ℕ, ∀ r : Fin m, r.1 = k →
      T₁.explicitStages f₁ x h w w' r = T₂.explicitStages f₂ x h w w' r from hrec p.1 p rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hr
    rw [explicitStages_apply, explicitStages_apply, hf, hc]; congr 3
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.1 < r.1
    · have ihq := ih q.1 (hr ▸ hq) q rfl; simp [hq, hA r q hq, ihq]
    · simp [hq]

/-- For an explicit Runge–Kutta–Nyström tableau `T`, `T.explicitStages f x h w w'` solves the
stage equation `T.IsStageSolution f x h w w'` over any real module `E`. -/
theorem isStageSolution_explicitStages {T : NystromTableau m} (hT : T.IsExplicit)
    (f : ℝ → E → E) (x h : ℝ) (w w' : E) :
    T.IsStageSolution f x h w w' (T.explicitStages f x h w w') := by
  rw [isStageSolution_iff_forall]; intro p; conv_rhs => rw [explicitStages_apply]
  congr 3; refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q.1 < p.1
  · simp [hq]
  · have hpq : p ≤ q := Fin.le_def.mpr (Nat.le_of_not_lt hq)
    simp [hq, (isExplicit_iff.mp hT) p q hpq]

/-- Uniqueness of stage solutions for any explicit Runge–Kutta–Nyström tableau over an arbitrary
real module `E`, requiring no Lipschitz or completeness assumptions. -/
theorem eq_explicitStages_of_isStageSolution {T : NystromTableau m} (hT : T.IsExplicit)
    {f : ℝ → E → E} {x h : ℝ} {w w' : E} {K : Fin m → E}
    (hK : T.IsStageSolution f x h w w' K) :
    K = T.explicitStages f x h w w' := by
  ext p
  suffices hrec : ∀ k : ℕ, ∀ r : Fin m, r.1 = k → K r = T.explicitStages f x h w w' r from
    hrec p.1 p rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hr
    have hKr := (isStageSolution_iff_forall.mp hK r).symm
    rw [hKr, explicitStages_apply]; congr 3
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.1 < r.1
    · have ihq := ih q.1 (hr ▸ hq) q rfl; simp [hq, ihq]
    · have hrq : r ≤ q := Fin.le_def.mpr (Nat.le_of_not_lt hq)
      simp [hq, (isExplicit_iff.mp hT) r q hrq]

/-- Existence and uniqueness (`∃!`) of stage solutions for any explicit Runge–Kutta–Nyström
tableau over an arbitrary real module `E`. -/
theorem existsUnique_isStageSolution_of_isExplicit {T : NystromTableau m} (hT : T.IsExplicit)
    (f : ℝ → E → E) (x h : ℝ) (w w' : E) :
    ∃! K : Fin m → E, T.IsStageSolution f x h w w' K :=
  ⟨T.explicitStages f x h w w', T.isStageSolution_explicitStages hT f x h w w',
    fun _ hK ↦ T.eq_explicitStages_of_isStageSolution hT hK⟩

/-- Explicit Runge–Kutta–Nyström position step `T.stageOutPos h w w' (T.explicitStages ...)`. -/
def explicitStepPos (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) : E :=
  T.stageOutPos h w w' (T.explicitStages f x h w w')

lemma explicitStepPos_def (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) :
    T.explicitStepPos f x h = fun w w' ↦ T.stageOutPos h w w' (T.explicitStages f x h w w') := rfl

lemma explicitStepPos_apply (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) :
    T.explicitStepPos f x h w w' = T.stageOutPos h w w' (T.explicitStages f x h w w') := rfl

/-- Expanded weighted sum formula for `NystromTableau.explicitStepPos`. -/
theorem explicitStepPos_eq_add_smul (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ)
    (w w' : E) :
    T.explicitStepPos f x h w w' =
      w + h • w' + h ^ 2 • ∑ p : Fin m, T.posWeights p • T.explicitStages f x h w w' p :=
  T.stageOutPos_apply h w w' (T.explicitStages f x h w w')

@[simp, grind =] lemma explicitStepPos_zero_step (T : NystromTableau m) (f : ℝ → E → E) (x : ℝ)
    (w w' : E) : T.explicitStepPos f x 0 w w' = w := by rw [explicitStepPos_eq_add_smul]; simp

/-- Explicit Runge–Kutta–Nyström velocity step `T.stageOutVel h w' (T.explicitStages ...)`. -/
def explicitStepVel (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) : E :=
  T.stageOutVel h w' (T.explicitStages f x h w w')

lemma explicitStepVel_def (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) :
    T.explicitStepVel f x h = fun w w' ↦ T.stageOutVel h w' (T.explicitStages f x h w w') := rfl

lemma explicitStepVel_apply (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) :
    T.explicitStepVel f x h w w' = T.stageOutVel h w' (T.explicitStages f x h w w') := rfl

/-- Expanded weighted sum formula for `NystromTableau.explicitStepVel`. -/
theorem explicitStepVel_eq_add_smul (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ)
    (w w' : E) :
    T.explicitStepVel f x h w w' =
      w' + h • ∑ p : Fin m, T.velWeights p • T.explicitStages f x h w w' p :=
  T.stageOutVel_apply h w' (T.explicitStages f x h w w')

@[simp, grind =] lemma explicitStepVel_zero_step (T : NystromTableau m) (f : ℝ → E → E) (x : ℝ)
    (w w' : E) : T.explicitStepVel f x 0 w w' = w' := by rw [explicitStepVel_eq_add_smul]; simp

/-- Explicit position increment function `T.stageF h w' (T.explicitStages f x h w w')`. -/
def explicitStepF (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) : E :=
  T.stageF h w' (T.explicitStages f x h w w')

lemma explicitStepF_def (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) :
    T.explicitStepF f x h = fun w w' ↦ T.stageF h w' (T.explicitStages f x h w w') := rfl

lemma explicitStepF_apply (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) :
    T.explicitStepF f x h w w' = T.stageF h w' (T.explicitStages f x h w w') := rfl

/-- Expanded weighted sum formula for `NystromTableau.explicitStepF`. -/
theorem explicitStepF_eq_add_smul (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (w w' : E) :
    T.explicitStepF f x h w w' =
      w' + h • ∑ p : Fin m, T.posWeights p • T.explicitStages f x h w w' p :=
  T.stageF_apply h w' (T.explicitStages f x h w w')

@[simp, grind =] lemma explicitStepF_zero_step (T : NystromTableau m) (f : ℝ → E → E) (x : ℝ)
    (w w' : E) : T.explicitStepF f x 0 w w' = w' := by rw [explicitStepF_eq_add_smul]; simp

/-- Increment factorization of the explicit RKN position update:
`T.explicitStepPos f x h w w' = w + h • T.explicitStepF f x h w w'`. -/
theorem explicitStepPos_eq_add_smul_F (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ)
    (w w' : E) :
    T.explicitStepPos f x h w w' = w + h • T.explicitStepF f x h w w' :=
  T.stageOutPos_eq_add_smul_stageF h w w' (T.explicitStages f x h w w')

/-- Coupled explicit Runge–Kutta–Nyström one-step map on `E × E` advancing `(w, w')` over step
`[x, x + h]`. -/
def explicitStep (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (s : E × E) : E × E :=
  (T.explicitStepPos f x h s.1 s.2, T.explicitStepVel f x h s.1 s.2)

lemma explicitStep_def (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) :
    T.explicitStep f x h =
      fun s ↦ (T.explicitStepPos f x h s.1 s.2, T.explicitStepVel f x h s.1 s.2) := rfl

lemma explicitStep_apply (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ) (s : E × E) :
    T.explicitStep f x h s =
      (T.explicitStepPos f x h s.1 s.2, T.explicitStepVel f x h s.1 s.2) := rfl

@[simp, grind =] lemma explicitStep_fst (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ)
    (s : E × E) : (T.explicitStep f x h s).1 = T.explicitStepPos f x h s.1 s.2 := rfl

@[simp, grind =] lemma explicitStep_snd (T : NystromTableau m) (f : ℝ → E → E) (x h : ℝ)
    (s : E × E) : (T.explicitStep f x h s).2 = T.explicitStepVel f x h s.1 s.2 := rfl

@[simp, grind =] lemma explicitStep_zero_step (T : NystromTableau m) (f : ℝ → E → E) (x : ℝ)
    (s : E × E) : T.explicitStep f x 0 s = s := by ext <;> simp

/-- Variable-step explicit Runge–Kutta–Nyström rollout trajectory along a grid `xs : ℕ → ℝ`
with local step size `xs (n + 1) - xs n` from initial state `s₀ : E × E`. -/
def explicitRollout (T : NystromTableau m) (f : ℝ → E → E) (xs : ℕ → ℝ) (s₀ : E × E) :
    ℕ → E × E
  | 0 => s₀
  | n + 1 => T.explicitStep f (xs n) (xs (n + 1) - xs n) (T.explicitRollout f xs s₀ n)

@[simp, grind =] lemma explicitRollout_zero (T : NystromTableau m) (f : ℝ → E → E)
    (xs : ℕ → ℝ) (s₀ : E × E) : T.explicitRollout f xs s₀ 0 = s₀ := rfl

@[simp, grind =] lemma explicitRollout_succ (T : NystromTableau m) (f : ℝ → E → E)
    (xs : ℕ → ℝ) (s₀ : E × E) (n : ℕ) :
    T.explicitRollout f xs s₀ (n + 1) =
      T.explicitStep f (xs n) (xs (n + 1) - xs n) (T.explicitRollout f xs s₀ n) := rfl
end StageEquations

end

/-! ### Coupled Stability and Banach Contraction Stage Solvability -/

section NormedStability
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_sum_weights_smul_le (w : Fin m → ℝ) (D : Fin m → E) {B : ℝ}
    (hD : ∀ p : Fin m, ‖D p‖ ≤ B) :
    ‖∑ p : Fin m, w p • D p‖ ≤ (∑ p : Fin m, |w p|) * B := by
  calc
    ‖∑ p : Fin m, w p • D p‖ ≤ ∑ p : Fin m, ‖w p • D p‖ := norm_sum_le _ _
    _ = ∑ p : Fin m, |w p| * ‖D p‖ := by simp [norm_smul]
    _ ≤ ∑ p : Fin m, |w p| * B :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hD p) (abs_nonneg _)
    _ = (∑ p : Fin m, |w p|) * B := (Finset.sum_mul _ _ _).symm

/-- Unconditional stage Lipschitz stability of `NystromTableau.explicitStages` when
`f t` is uniformly `L`-Lipschitz (`0 ≤ L`) in the state variable, requiring neither contraction
step bounds nor `CompleteSpace E`. -/
public theorem norm_explicitStages_sub_le (T : NystromTableau m) {f : ℝ → E → E} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (x h : ℝ) (w₁ w₁' w₂ w₂' : E) (p : Fin m) :
    ‖T.explicitStages f x h w₁ w₁' p - T.explicitStages f x h w₂ w₂' p‖ ≤
      (1 + h ^ 2 * T.rowSumNorm * L) ^ p.1 *
        (L * (‖w₁ - w₂‖ + |h| * T.nodeRadius * ‖w₁' - w₂'‖)) := by
  let α : ℝ := h ^ 2 * T.rowSumNorm * L
  let Δ : ℝ := ‖w₁ - w₂‖ + |h| * T.nodeRadius * ‖w₁' - w₂'‖
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (sq_nonneg h) T.rowSumNorm_nonneg) hL
  have hΔ : 0 ≤ Δ := add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg (abs_nonneg h) T.nodeRadius_nonneg) (norm_nonneg _))
  suffices hrec : ∀ k : ℕ, ∀ r : Fin m, r.1 = k →
      ‖T.explicitStages f x h w₁ w₁' r - T.explicitStages f x h w₂ w₂' r‖ ≤
        (1 + α) ^ r.1 * (L * Δ) from hrec p.1 p rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hr
    let S₁ := ∑ q : Fin m, if q.1 < r.1 then
      T.matrix r q • T.explicitStages f x h w₁ w₁' q else 0
    let S₂ := ∑ q : Fin m, if q.1 < r.1 then
      T.matrix r q • T.explicitStages f x h w₂ w₂' q else 0
    have harg_le : ‖(w₁ + (T.nodes r * h) • w₁' + h ^ 2 • S₁) -
        (w₂ + (T.nodes r * h) • w₂' + h ^ 2 • S₂)‖ ≤ Δ + h ^ 2 * ‖S₁ - S₂‖ := by
      have hsplit : (w₁ + (T.nodes r * h) • w₁' + h ^ 2 • S₁) -
          (w₂ + (T.nodes r * h) • w₂' + h ^ 2 • S₂) =
          ((w₁ - w₂) + (T.nodes r * h) • (w₁' - w₂')) + h ^ 2 • (S₁ - S₂) := by
        rw [smul_sub, smul_sub]; abel
      have htri := hsplit ▸ norm_add_le ((w₁ - w₂) + (T.nodes r * h) • (w₁' - w₂'))
        (h ^ 2 • (S₁ - S₂))
      have htri₁ : ‖(w₁ - w₂) + (T.nodes r * h) • (w₁' - w₂')‖ ≤ Δ := by
        refine (norm_add_le (w₁ - w₂) ((T.nodes r * h) • (w₁' - w₂'))).trans
          (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_comm |T.nodes r| |h|]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (T.abs_nodes_le_nodeRadius r) (abs_nonneg h))
          (norm_nonneg (w₁' - w₂'))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] at htri
      exact htri.trans (add_le_add htri₁ le_rfl)
    have hlip : ‖T.explicitStages f x h w₁ w₁' r - T.explicitStages f x h w₂ w₂' r‖ ≤
        L * (Δ + h ^ 2 * ‖S₁ - S₂‖) := by
      rw [explicitStages_apply, explicitStages_apply]
      exact (hf _ _ _).trans (mul_le_mul_of_nonneg_left harg_le hL)
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
    · have hS0 : S₁ - S₂ = 0 := by simp [S₁, S₂, hr0]
      rw [hr0, pow_zero, one_mul]; simpa [hS0] using hlip
    · have hS_diff : S₁ - S₂ = ∑ q : Fin m, if q.1 < r.1 then T.matrix r q •
          (T.explicitStages f x h w₁ w₁' q - T.explicitStages f x h w₂ w₂' q) else 0 := by
        dsimp only [S₁, S₂]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hq : q.1 < r.1 <;> simp [hq, smul_sub]
      have hterm : ∀ q : Fin m,
          ‖if q.1 < r.1 then T.matrix r q •
              (T.explicitStages f x h w₁ w₁' q - T.explicitStages f x h w₂ w₂' q)
            else 0‖ ≤ |T.matrix r q| * ((1 + α) ^ (r.1 - 1) * (L * Δ)) := fun q ↦ by
        by_cases hq : q.1 < r.1
        · rw [ite_eq_left hq, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hpow : (1 + α) ^ q.1 ≤ (1 + α) ^ (r.1 - 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hq)
          exact (ih q.1 (hr ▸ hq) q rfl).trans (mul_le_mul_of_nonneg_right hpow (mul_nonneg hL hΔ))
        · rw [ite_eq_right hq, norm_zero]
          exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hL hΔ))
      have hS_le : ‖S₁ - S₂‖ ≤ T.rowSumNorm * ((1 + α) ^ (r.1 - 1) * (L * Δ)) := by
        rw [hS_diff]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ hterm q).trans ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm r)
          (mul_nonneg (by positivity) (mul_nonneg hL hΔ))
      have hone_le : 1 ≤ (1 + α) ^ (r.1 - 1) := one_le_pow₀ (by linarith)
      have hr_succ : (1 + α) ^ r.1 = (1 + α) ^ (r.1 - 1) * (1 + α) := by
        rw [← pow_succ, Nat.sub_add_cancel hr_pos]
      refine hlip.trans ((mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS_le (sq_nonneg h))) hL).trans ?_)
      calc
        L * (Δ + h ^ 2 * (T.rowSumNorm * ((1 + α) ^ (r.1 - 1) * (L * Δ))))
            = L * Δ + α * ((1 + α) ^ (r.1 - 1) * (L * Δ)) := by dsimp only [α]; ring
        _ ≤ (1 + α) ^ (r.1 - 1) * (L * Δ) + α * ((1 + α) ^ (r.1 - 1) * (L * Δ)) :=
            add_le_add (le_mul_of_one_le_left (mul_nonneg hL hΔ) hone_le) le_rfl
        _ = (1 + α) ^ r.1 * (L * Δ) := by rw [hr_succ]; ring

private lemma norm_explicitStages_prod_sub_le (T : NystromTableau m) {f : ℝ → E → E}
    {L h₀ h : ℝ} (hL : 0 ≤ L) (hh : |h| ≤ h₀)
    (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (x : ℝ) (s₁ s₂ : E × E) (p : Fin m) :
    ‖T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p‖ ≤
      L * (1 + h₀ * T.nodeRadius) * (1 + h₀ ^ 2 * T.rowSumNorm * L) ^ (m - 1) * ‖s₁ - s₂‖ := by
  have hh₀ : 0 ≤ h₀ := (abs_nonneg h).trans hh
  have hsq : h ^ 2 ≤ h₀ ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hα_nn : 0 ≤ 1 + h ^ 2 * T.rowSumNorm * L :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (sq_nonneg h) T.rowSumNorm_nonneg) hL)
  have hTL : 0 ≤ T.rowSumNorm * L := mul_nonneg T.rowSumNorm_nonneg hL
  have hα_le : 1 + h ^ 2 * T.rowSumNorm * L ≤ 1 + h₀ ^ 2 * T.rowSumNorm * L := by
    rw [mul_assoc (h ^ 2), mul_assoc (h₀ ^ 2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq hTL)
  have h1_le : 1 ≤ 1 + h₀ ^ 2 * T.rowSumNorm * L :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sq_nonneg h₀) T.rowSumNorm_nonneg) hL)
  have hpow : (1 + h ^ 2 * T.rowSumNorm * L) ^ p.1 ≤
      (1 + h₀ ^ 2 * T.rowSumNorm * L) ^ (m - 1) :=
    (pow_le_pow_left₀ hα_nn hα_le p.1).trans (pow_le_pow_right₀ h1_le (Nat.le_pred_of_lt p.2))
  have hΔ : L * (‖s₁.1 - s₂.1‖ + |h| * T.nodeRadius * ‖s₁.2 - s₂.2‖) ≤
      L * (1 + h₀ * T.nodeRadius) * ‖s₁ - s₂‖ := by
    have hf1 : ‖s₁.1 - s₂.1‖ ≤ ‖s₁ - s₂‖ := norm_fst_le (s₁ - s₂)
    have hf2 : ‖s₁.2 - s₂.2‖ ≤ ‖s₁ - s₂‖ := norm_snd_le (s₁ - s₂)
    have hr : |h| * T.nodeRadius * ‖s₁.2 - s₂.2‖ ≤ h₀ * T.nodeRadius * ‖s₁ - s₂‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hh T.nodeRadius_nonneg) hf2 (norm_nonneg _)
        (mul_nonneg hh₀ T.nodeRadius_nonneg)
    have hsum : ‖s₁.1 - s₂.1‖ + |h| * T.nodeRadius * ‖s₁.2 - s₂.2‖ ≤
        (1 + h₀ * T.nodeRadius) * ‖s₁ - s₂‖ := by linarith
    exact (mul_le_mul_of_nonneg_left hsum hL).trans_eq (by ring)
  refine (T.norm_explicitStages_sub_le hL hf x h s₁.1 s₁.2 s₂.1 s₂.2 p).trans ?_
  calc
    (1 + h ^ 2 * T.rowSumNorm * L) ^ p.1 *
        (L * (‖s₁.1 - s₂.1‖ + |h| * T.nodeRadius * ‖s₁.2 - s₂.2‖))
        ≤ (1 + h₀ ^ 2 * T.rowSumNorm * L) ^ (m - 1) *
            (L * (1 + h₀ * T.nodeRadius) * ‖s₁ - s₂‖) :=
          mul_le_mul hpow hΔ (mul_nonneg hL (add_nonneg (norm_nonneg _)
            (mul_nonneg (mul_nonneg (abs_nonneg h) T.nodeRadius_nonneg) (norm_nonneg _))))
            (pow_nonneg (zero_le_one.trans h1_le) _)
    _ = L * (1 + h₀ * T.nodeRadius) * (1 + h₀ ^ 2 * T.rowSumNorm * L) ^ (m - 1) * ‖s₁ - s₂‖ :=
        by ring

/-- Coupled stability estimate for `NystromTableau.explicitStep` on `E × E` equipped with the
product max norm `Prod.norm_def`: for `|h| ≤ h₀` and uniformly `L`-Lipschitz `f t`,
`‖T.explicitStep f x h s₁ - T.explicitStep f x h s₂‖ ≤ (1 + |h| * Λ) * ‖s₁ - s₂‖` with an
explicit growth constant `Λ ≥ 0`. -/
public theorem norm_explicitStep_sub_le (T : NystromTableau m) {f : ℝ → E → E} {L h₀ h : ℝ}
    (hL : 0 ≤ L) (hh : |h| ≤ h₀)
    (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (x : ℝ) (s₁ s₂ : E × E) :
    ‖T.explicitStep f x h s₁ - T.explicitStep f x h s₂‖ ≤
      (1 + |h| * (1 + (h₀ * T.posWeightNorm + T.velWeightNorm) * L *
        (1 + h₀ * T.nodeRadius) * (1 + h₀ ^ 2 * T.rowSumNorm * L) ^ (m - 1))) *
        ‖s₁ - s₂‖ := by
  have hh₀ : 0 ≤ h₀ := (abs_nonneg h).trans hh
  have h1_le : 0 ≤ 1 + h₀ ^ 2 * T.rowSumNorm * L :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (sq_nonneg h₀) T.rowSumNorm_nonneg) hL)
  let C : ℝ := L * (1 + h₀ * T.nodeRadius) * (1 + h₀ ^ 2 * T.rowSumNorm * L) ^ (m - 1)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hL
    (add_nonneg zero_le_one (mul_nonneg hh₀ T.nodeRadius_nonneg))) (pow_nonneg h1_le _)
  let Λ : ℝ := 1 + (h₀ * T.posWeightNorm + T.velWeightNorm) * C
  have hK := T.norm_explicitStages_prod_sub_le hL hh hf x s₁ s₂
  have hfst : ‖(T.explicitStep f x h s₁).1 - (T.explicitStep f x h s₂).1‖ ≤
      (1 + |h| * Λ) * ‖s₁ - s₂‖ := by
    have hsplit : (T.explicitStep f x h s₁).1 - (T.explicitStep f x h s₂).1 =
        (s₁.1 - s₂.1) + h • (s₁.2 - s₂.2) + h ^ 2 • ∑ p : Fin m, T.posWeights p •
          (T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p) := by
      rw [explicitStep_fst, explicitStep_fst, explicitStepPos_eq_add_smul,
        explicitStepPos_eq_add_smul, add_sub_add_comm, add_sub_add_comm, ← smul_sub, ← smul_sub,
        ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
    have hsum : ‖∑ p : Fin m, T.posWeights p •
          (T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p)‖ ≤
        T.posWeightNorm * (C * ‖s₁ - s₂‖) :=
      (norm_sum_weights_smul_le T.posWeights _ hK).trans_eq (by rw [posWeightNorm_def])
    have htri := hsplit ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg h)] at htri
    have h1 : ‖s₁.1 - s₂.1‖ ≤ ‖s₁ - s₂‖ := norm_fst_le (s₁ - s₂)
    have h2 : |h| * ‖s₁.2 - s₂.2‖ ≤ |h| * ‖s₁ - s₂‖ :=
      mul_le_mul_of_nonneg_left (norm_snd_le (s₁ - s₂)) (abs_nonneg h)
    have h3 : h ^ 2 * ‖∑ p : Fin m, T.posWeights p •
          (T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p)‖ ≤
        |h| * (h₀ * T.posWeightNorm * C) * ‖s₁ - s₂‖ := by
      calc
        h ^ 2 * ‖∑ p : Fin m, T.posWeights p •
              (T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p)‖
            ≤ |h| * |h| * (T.posWeightNorm * (C * ‖s₁ - s₂‖)) := by
              rw [← sq_abs, sq]
              exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (abs_nonneg h) (abs_nonneg h))
        _ ≤ |h| * h₀ * (T.posWeightNorm * (C * ‖s₁ - s₂‖)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (abs_nonneg h))
                (mul_nonneg T.posWeightNorm_nonneg (mul_nonneg hC (norm_nonneg _)))
        _ = |h| * (h₀ * T.posWeightNorm * C) * ‖s₁ - s₂‖ := by ring
    have hΛ1 : 1 + h₀ * T.posWeightNorm * C ≤ Λ := by
      have hvel : 0 ≤ T.velWeightNorm * C := mul_nonneg T.velWeightNorm_nonneg hC
      dsimp only [Λ]; linarith
    have hbound : ‖s₁ - s₂‖ + |h| * ‖s₁ - s₂‖ + |h| * (h₀ * T.posWeightNorm * C) * ‖s₁ - s₂‖ ≤
        (1 + |h| * Λ) * ‖s₁ - s₂‖ :=
      calc
        ‖s₁ - s₂‖ + |h| * ‖s₁ - s₂‖ + |h| * (h₀ * T.posWeightNorm * C) * ‖s₁ - s₂‖
            = (1 + |h| * (1 + h₀ * T.posWeightNorm * C)) * ‖s₁ - s₂‖ := by ring
        _ ≤ (1 + |h| * Λ) * ‖s₁ - s₂‖ := mul_le_mul_of_nonneg_right
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΛ1 (abs_nonneg h))) (norm_nonneg _)
    linarith
  have hsnd : ‖(T.explicitStep f x h s₁).2 - (T.explicitStep f x h s₂).2‖ ≤
      (1 + |h| * Λ) * ‖s₁ - s₂‖ := by
    have hsplit : (T.explicitStep f x h s₁).2 - (T.explicitStep f x h s₂).2 =
        (s₁.2 - s₂.2) + h • ∑ p : Fin m, T.velWeights p •
          (T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p) := by
      rw [explicitStep_snd, explicitStep_snd, explicitStepVel_eq_add_smul,
        explicitStepVel_eq_add_smul, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
    have hsum : ‖∑ p : Fin m, T.velWeights p •
          (T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p)‖ ≤
        T.velWeightNorm * (C * ‖s₁ - s₂‖) :=
      (norm_sum_weights_smul_le T.velWeights _ hK).trans_eq (by rw [velWeightNorm_def])
    have htri := hsplit ▸ norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs] at htri
    have h2 : ‖s₁.2 - s₂.2‖ ≤ ‖s₁ - s₂‖ := norm_snd_le (s₁ - s₂)
    have hΛ2 : T.velWeightNorm * C ≤ Λ := by
      have hpos : 0 ≤ h₀ * T.posWeightNorm * C :=
        mul_nonneg (mul_nonneg hh₀ T.posWeightNorm_nonneg) hC
      dsimp only [Λ]; linarith
    have hsum2 : |h| * ‖∑ p : Fin m, T.velWeights p •
          (T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p)‖ ≤
        |h| * Λ * ‖s₁ - s₂‖ :=
      calc
        |h| * ‖∑ p : Fin m, T.velWeights p •
              (T.explicitStages f x h s₁.1 s₁.2 p - T.explicitStages f x h s₂.1 s₂.2 p)‖
            ≤ |h| * (T.velWeightNorm * C) * ‖s₁ - s₂‖ :=
              (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans_eq (by ring)
        _ ≤ |h| * Λ * ‖s₁ - s₂‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΛ2 (abs_nonneg h)) (norm_nonneg _)
    linarith
  have hprod : ‖T.explicitStep f x h s₁ - T.explicitStep f x h s₂‖ ≤ (1 + |h| * Λ) * ‖s₁ - s₂‖ :=
    (Prod.norm_def _).trans_le (max_le hfst hsnd)
  simpa [Λ, C, mul_assoc] using hprod

private lemma norm_stageMap_sub_le (T : NystromTableau m) {f : ℝ → E → E} {L θ h : ℝ}
    (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hh : h ^ 2 * T.rowSumNorm * L ≤ θ) (x : ℝ) (w w' : E) (K₁ K₂ : Fin m → E)
    (p : Fin m) :
    ‖T.stageMap f x h w w' K₁ p - T.stageMap f x h w w' K₂ p‖ ≤ θ * ‖K₁ - K₂‖ := by
  have harg : (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m, T.matrix p q • K₁ q) -
      (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m, T.matrix p q • K₂ q) =
      h ^ 2 • ∑ q : Fin m, T.matrix p q • (K₁ q - K₂ q) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [← smul_sub]
  calc
    ‖T.stageMap f x h w w' K₁ p - T.stageMap f x h w w' K₂ p‖
        ≤ L * ‖(w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m, T.matrix p q • K₁ q) -
            (w + (T.nodes p * h) • w' + h ^ 2 • ∑ q : Fin m, T.matrix p q • K₂ q)‖ := hf _ _ _
    _ = L * (h ^ 2 * ‖∑ q : Fin m, T.matrix p q • (K₁ q - K₂ q)‖) := by
          rw [harg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    _ ≤ L * (h ^ 2 * ((∑ q : Fin m, |T.matrix p q|) * ‖K₁ - K₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (norm_sum_weights_smul_le (T.matrix p) _ fun q ↦ norm_le_pi_norm (K₁ - K₂) q)
            (sq_nonneg h)) hL
    _ = h ^ 2 * (∑ q : Fin m, |T.matrix p q|) * L * ‖K₁ - K₂‖ := by ring
    _ ≤ h ^ 2 * T.rowSumNorm * L * ‖K₁ - K₂‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm p) (sq_nonneg h)) hL)
            (norm_nonneg _)
    _ ≤ θ * ‖K₁ - K₂‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Under uniform `L`-Lipschitz continuity of `f t` (`0 ≤ L`), `θ ∈ [0, 1)`, and
`h ^ 2 * T.rowSumNorm * L ≤ θ`, `T.stageMap f x h w w'` is a `θ`-contraction on `Fin m → E`
equipped with the supremum norm. -/
public theorem contractingWith_stageMap (T : NystromTableau m) {f : ℝ → E → E} {L θ h : ℝ}
    (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : h ^ 2 * T.rowSumNorm * L ≤ θ)
    (x : ℝ) (w w' : E) :
    ContractingWith ⟨θ, hθ.1⟩ (T.stageMap f x h w w') := by
  refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun K₁ K₂ ↦ ?_⟩
  change dist (T.stageMap f x h w w' K₁) (T.stageMap f x h w w' K₂) ≤ θ * dist K₁ K₂
  rw [dist_eq_norm, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hθ.1 (norm_nonneg _))).2 fun p ↦
    T.norm_stageMap_sub_le hf hL hh x w w' K₁ K₂ p

@[expose] public section

section Complete
variable [CompleteSpace E] (T : NystromTableau m) {f : ℝ → E → E} {L θ h : ℝ}
  (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
  (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : h ^ 2 * T.rowSumNorm * L ≤ θ)

/-- The unique Runge–Kutta–Nyström stage tuple solving `T.stageMap f x h w w' K = K` on a
Banach space `E` under `h ^ 2 * T.rowSumNorm * L ≤ θ < 1`. -/
noncomputable def stages (x : ℝ) (w w' : E) : Fin m → E :=
  (T.contractingWith_stageMap hf hL hθ hh x w w').fixedPoint (T.stageMap f x h w w')

lemma stages_def (x : ℝ) (w w' : E) :
    T.stages hf hL hθ hh x w w' =
      (T.contractingWith_stageMap hf hL hθ hh x w w').fixedPoint (T.stageMap f x h w w') := rfl

/-- The contraction fixed point `T.stages` solves the Runge–Kutta–Nyström stage equation. -/
theorem isStageSolution_stages (x : ℝ) (w w' : E) :
    T.IsStageSolution f x h w w' (T.stages hf hL hθ hh x w w') :=
  (T.contractingWith_stageMap hf hL hθ hh x w w').fixedPoint_isFixedPt

@[simp, grind =] lemma stageMap_stages (x : ℝ) (w w' : E) :
    T.stageMap f x h w w' (T.stages hf hL hθ hh x w w') = T.stages hf hL hθ hh x w w' :=
  T.isStageSolution_stages hf hL hθ hh x w w'

/-- Componentwise fixed-point equation satisfied by `T.stages`. -/
theorem stages_apply_eq (x : ℝ) (w w' : E) (p : Fin m) :
    T.stages hf hL hθ hh x w w' p =
      f (x + T.nodes p * h)
        (w + (T.nodes p * h) • w' +
          h ^ 2 • ∑ q : Fin m, T.matrix p q • T.stages hf hL hθ hh x w w' q) := by
  simpa [stageMap_apply] using (congrFun (T.stageMap_stages hf hL hθ hh x w w') p).symm

/-- Uniqueness of Runge–Kutta–Nyström stage solutions under the contraction bound. -/
theorem eq_stages_of_isStageSolution {x : ℝ} {w w' : E} {K : Fin m → E}
    (hK : T.IsStageSolution f x h w w' K) :
    K = T.stages hf hL hθ hh x w w' :=
  (T.contractingWith_stageMap hf hL hθ hh x w w').fixedPoint_unique hK

include hf hL hθ hh in
/-- Existence and uniqueness (`∃!`) of Runge–Kutta–Nyström stage solutions under the contraction
bound `h ^ 2 * T.rowSumNorm * L ≤ θ < 1`. -/
theorem existsUnique_isStageSolution (x : ℝ) (w w' : E) :
    ∃! K : Fin m → E, T.IsStageSolution f x h w w' K :=
  ⟨_, T.isStageSolution_stages hf hL hθ hh x w w',
    fun _ ↦ T.eq_stages_of_isStageSolution hf hL hθ hh⟩

/-- The coupled (possibly implicit) Runge–Kutta–Nyström one-step map on `E × E` defined from
the unique contraction stage solution `T.stages`. -/
noncomputable def rkNStep (x : ℝ) (s : E × E) : E × E :=
  (T.stageOutPos h s.1 s.2 (T.stages hf hL hθ hh x s.1 s.2),
    T.stageOutVel h s.2 (T.stages hf hL hθ hh x s.1 s.2))

lemma rkNStep_def (x : ℝ) :
    T.rkNStep hf hL hθ hh x = fun s ↦
      (T.stageOutPos h s.1 s.2 (T.stages hf hL hθ hh x s.1 s.2),
        T.stageOutVel h s.2 (T.stages hf hL hθ hh x s.1 s.2)) := rfl

@[simp, grind =] lemma rkNStep_apply (x : ℝ) (s : E × E) :
    T.rkNStep hf hL hθ hh x s =
      (s.1 + h • s.2 + h ^ 2 • ∑ p : Fin m, T.posWeights p • T.stages hf hL hθ hh x s.1 s.2 p,
        s.2 + h • ∑ p : Fin m, T.velWeights p • T.stages hf hL hθ hh x s.1 s.2 p) := rfl

/-- When `T` is explicit and `h ^ 2 * T.rowSumNorm * L ≤ θ < 1`, the Banach contraction fixed
point `T.stages` coincides with `T.explicitStages`. -/
theorem stages_eq_explicitStages (hT : T.IsExplicit) (x : ℝ) (w w' : E) :
    T.stages hf hL hθ hh x w w' = T.explicitStages f x h w w' :=
  T.eq_explicitStages_of_isStageSolution hT (T.isStageSolution_stages hf hL hθ hh x w w')

/-- When `T` is explicit and `h ^ 2 * T.rowSumNorm * L ≤ θ < 1`, the contraction
Runge–Kutta–Nyström step `T.rkNStep` coincides with `T.explicitStep`. -/
theorem rkNStep_eq_explicitStep (hT : T.IsExplicit) (x : ℝ) (s : E × E) :
    T.rkNStep hf hL hθ hh x s = T.explicitStep f x h s := by
  change (T.stageOutPos h s.1 s.2 (T.stages hf hL hθ hh x s.1 s.2),
      T.stageOutVel h s.2 (T.stages hf hL hθ hh x s.1 s.2)) =
    (T.stageOutPos h s.1 s.2 (T.explicitStages f x h s.1 s.2),
      T.stageOutVel h s.2 (T.explicitStages f x h s.1 s.2))
  rw [T.stages_eq_explicitStages hf hL hθ hh hT x s.1 s.2]

end Complete
end
end NormedStability

/-! ### Algebraic Runge–Kutta–Nyström Order Conditions -/

@[expose] public section

section OrderConditions
variable {m : ℕ}
/-- Algebraic RKN order-1 condition: `∑_p b̂_p = 1`. -/
def IsOrderOne (T : NystromTableau m) : Prop := (∑ p : Fin m, T.velWeights p) = 1

lemma isOrderOne_def (T : NystromTableau m) :
    T.IsOrderOne = ((∑ p : Fin m, T.velWeights p) = 1) := rfl

@[simp, grind =] lemma isOrderOne_iff {T : NystromTableau m} :
    T.IsOrderOne ↔ (∑ p : Fin m, T.velWeights p) = 1 := Iff.rfl

/-- Algebraic RKN order-2 conditions: `IsOrderOne`, `∑_p b_p = 1 / 2`, and
`∑_p b̂_p c_p = 1 / 2`. -/
def IsOrderTwo (T : NystromTableau m) : Prop :=
  T.IsOrderOne ∧ (∑ p : Fin m, T.posWeights p) = 1 / 2 ∧
    (∑ p : Fin m, T.velWeights p * T.nodes p) = 1 / 2

lemma isOrderTwo_def (T : NystromTableau m) :
    T.IsOrderTwo = (T.IsOrderOne ∧ (∑ p : Fin m, T.posWeights p) = 1 / 2 ∧
      (∑ p : Fin m, T.velWeights p * T.nodes p) = 1 / 2) := rfl

@[simp, grind =] lemma isOrderTwo_iff {T : NystromTableau m} :
    T.IsOrderTwo ↔ T.IsOrderOne ∧ (∑ p : Fin m, T.posWeights p) = 1 / 2 ∧
      (∑ p : Fin m, T.velWeights p * T.nodes p) = 1 / 2 := Iff.rfl

/-- RKN order-2 conditions imply order 1. -/
theorem IsOrderTwo.isOrderOne {T : NystromTableau m} (h : T.IsOrderTwo) : T.IsOrderOne := h.1

/-- Algebraic RKN order-3 conditions: `IsOrderTwo`, `∑_p b_p c_p = 1 / 6`,
`∑_p b̂_p c_p^2 = 1 / 3`, and `∑_p ∑_q b̂_p a_{pq} = 1 / 6`. -/
def IsOrderThree (T : NystromTableau m) : Prop :=
  T.IsOrderTwo ∧ (∑ p : Fin m, T.posWeights p * T.nodes p) = 1 / 6 ∧
    (∑ p : Fin m, T.velWeights p * T.nodes p ^ 2) = 1 / 3 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q) = 1 / 6

lemma isOrderThree_def (T : NystromTableau m) :
    T.IsOrderThree = (T.IsOrderTwo ∧ (∑ p : Fin m, T.posWeights p * T.nodes p) = 1 / 6 ∧
      (∑ p : Fin m, T.velWeights p * T.nodes p ^ 2) = 1 / 3 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q) = 1 / 6) := rfl

@[simp, grind =] lemma isOrderThree_iff {T : NystromTableau m} :
    T.IsOrderThree ↔ T.IsOrderTwo ∧ (∑ p : Fin m, T.posWeights p * T.nodes p) = 1 / 6 ∧
      (∑ p : Fin m, T.velWeights p * T.nodes p ^ 2) = 1 / 3 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q) = 1 / 6 := Iff.rfl

/-- RKN order-3 conditions imply order 2. -/
theorem IsOrderThree.isOrderTwo {T : NystromTableau m} (h : T.IsOrderThree) : T.IsOrderTwo := h.1

/-- RKN order-3 conditions imply order 1. -/
theorem IsOrderThree.isOrderOne {T : NystromTableau m} (h : T.IsOrderThree) : T.IsOrderOne := h.1.1

/-- Algebraic RKN order-4 conditions extending `IsOrderThree`. -/
def IsOrderFour (T : NystromTableau m) : Prop :=
  T.IsOrderThree ∧ (∑ p : Fin m, T.posWeights p * T.nodes p ^ 2) = 1 / 12 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.matrix p q) = 1 / 24 ∧
    (∑ p : Fin m, T.velWeights p * T.nodes p ^ 3) = 1 / 4 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p * T.matrix p q) = 1 / 8 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q * T.nodes q) = 1 / 24

lemma isOrderFour_def (T : NystromTableau m) :
    T.IsOrderFour = (T.IsOrderThree ∧ (∑ p : Fin m, T.posWeights p * T.nodes p ^ 2) = 1 / 12 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.matrix p q) = 1 / 24 ∧
      (∑ p : Fin m, T.velWeights p * T.nodes p ^ 3) = 1 / 4 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p * T.matrix p q) = 1 / 8 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q * T.nodes q) = 1 / 24) := rfl

@[simp, grind =] lemma isOrderFour_iff {T : NystromTableau m} :
    T.IsOrderFour ↔ T.IsOrderThree ∧ (∑ p : Fin m, T.posWeights p * T.nodes p ^ 2) = 1 / 12 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.matrix p q) = 1 / 24 ∧
      (∑ p : Fin m, T.velWeights p * T.nodes p ^ 3) = 1 / 4 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p * T.matrix p q) = 1 / 8 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q * T.nodes q) = 1 / 24 := Iff.rfl

/-- RKN order-4 conditions imply order 3. -/
theorem IsOrderFour.isOrderThree {T : NystromTableau m} (h : T.IsOrderFour) : T.IsOrderThree := h.1

/-- RKN order-4 conditions imply order 2. -/
theorem IsOrderFour.isOrderTwo {T : NystromTableau m} (h : T.IsOrderFour) : T.IsOrderTwo := h.1.1

/-- RKN order-4 conditions imply order 1. -/
theorem IsOrderFour.isOrderOne {T : NystromTableau m} (h : T.IsOrderFour) : T.IsOrderOne := h.1.1.1

/-- Algebraic RKN order-5 conditions extending `IsOrderFour`. -/
def IsOrderFive (T : NystromTableau m) : Prop :=
  T.IsOrderFour ∧ (∑ p : Fin m, T.posWeights p * T.nodes p ^ 3) = 1 / 20 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.nodes p * T.matrix p q) = 1 / 40 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.matrix p q * T.nodes q) = 1 / 120 ∧
    (∑ p : Fin m, T.velWeights p * T.nodes p ^ 4) = 1 / 5 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p ^ 2 * T.matrix p q) = 1 / 10 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p * T.matrix p q * T.nodes q) = 1 / 30 ∧
    (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q * T.nodes q ^ 2) = 1 / 60 ∧
    (∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m, T.velWeights p * T.matrix p q * T.matrix q r) =
      1 / 120 ∧
    (∑ p : Fin m, T.velWeights p * (∑ q : Fin m, T.matrix p q) ^ 2) = 1 / 20

lemma isOrderFive_def (T : NystromTableau m) :
    T.IsOrderFive = (T.IsOrderFour ∧ (∑ p : Fin m, T.posWeights p * T.nodes p ^ 3) = 1 / 20 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.nodes p * T.matrix p q) = 1 / 40 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.matrix p q * T.nodes q) = 1 / 120 ∧
      (∑ p : Fin m, T.velWeights p * T.nodes p ^ 4) = 1 / 5 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p ^ 2 * T.matrix p q) = 1 / 10 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p * T.matrix p q * T.nodes q) =
        1 / 30 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q * T.nodes q ^ 2) = 1 / 60 ∧
      (∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m, T.velWeights p * T.matrix p q * T.matrix q r) =
        1 / 120 ∧
      (∑ p : Fin m, T.velWeights p * (∑ q : Fin m, T.matrix p q) ^ 2) = 1 / 20) := rfl

@[simp, grind =] lemma isOrderFive_iff {T : NystromTableau m} :
    T.IsOrderFive ↔ T.IsOrderFour ∧ (∑ p : Fin m, T.posWeights p * T.nodes p ^ 3) = 1 / 20 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.nodes p * T.matrix p q) = 1 / 40 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.posWeights p * T.matrix p q * T.nodes q) = 1 / 120 ∧
      (∑ p : Fin m, T.velWeights p * T.nodes p ^ 4) = 1 / 5 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p ^ 2 * T.matrix p q) = 1 / 10 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.nodes p * T.matrix p q * T.nodes q) =
        1 / 30 ∧
      (∑ p : Fin m, ∑ q : Fin m, T.velWeights p * T.matrix p q * T.nodes q ^ 2) = 1 / 60 ∧
      (∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m, T.velWeights p * T.matrix p q * T.matrix q r) =
        1 / 120 ∧
      (∑ p : Fin m, T.velWeights p * (∑ q : Fin m, T.matrix p q) ^ 2) = 1 / 20 := Iff.rfl

/-- RKN order-5 conditions imply order 4. -/
theorem IsOrderFive.isOrderFour {T : NystromTableau m} (h : T.IsOrderFive) : T.IsOrderFour := h.1

/-- RKN order-5 conditions imply order 3. -/
theorem IsOrderFive.isOrderThree {T : NystromTableau m} (h : T.IsOrderFive) : T.IsOrderThree :=
  h.1.1

/-- RKN order-5 conditions imply order 2. -/
theorem IsOrderFive.isOrderTwo {T : NystromTableau m} (h : T.IsOrderFive) : T.IsOrderTwo := h.1.1.1

/-- RKN order-5 conditions imply order 1. -/
theorem IsOrderFive.isOrderOne {T : NystromTableau m} (h : T.IsOrderFive) : T.IsOrderOne :=
  h.1.1.1.1
end OrderConditions

end

end NystromTableau

/-! ### Canonical 4th-Order and 5th-Order Explicit Runge–Kutta–Nyström Tableaus -/

@[expose] public section

namespace NumericalAnalysis
section CanonicalNystromTableaus
/-- Classical 3-stage, 4th-order explicit Runge–Kutta–Nyström tableau with nodes `(0, 1/2, 1)`,
position weights `(1/6, 1/3, 0)`, and Simpson velocity weights `(1/6, 2/3, 1/6)`. -/
noncomputable def nystromFourTableau : NystromTableau 3 where
  matrix := Matrix.of fun p q ↦
    match p.1, q.1 with | 1, 0 => 1 / 8 | 2, 1 => 1 / 2 | _, _ => 0
  posWeights := ![1 / 6, 1 / 3, 0]
  velWeights := ![1 / 6, 2 / 3, 1 / 6]
  nodes := ![0, 1 / 2, 1]

lemma nystromFourTableau_def : nystromFourTableau =
    ⟨Matrix.of fun p q ↦ match p.1, q.1 with | 1, 0 => 1 / 8 | 2, 1 => 1 / 2 | _, _ => 0,
      ![1 / 6, 1 / 3, 0], ![1 / 6, 2 / 3, 1 / 6], ![0, 1 / 2, 1]⟩ := rfl

@[simp, grind =] lemma nystromFourTableau_matrix_apply (p q : Fin 3) :
    nystromFourTableau.matrix p q =
      match p.1, q.1 with | 1, 0 => 1 / 8 | 2, 1 => 1 / 2 | _, _ => 0 := rfl

@[simp, grind =] lemma nystromFourTableau_posWeights_apply (p : Fin 3) :
    nystromFourTableau.posWeights p = ![1 / 6, 1 / 3, 0] p := rfl

@[simp, grind =] lemma nystromFourTableau_velWeights_apply (p : Fin 3) :
    nystromFourTableau.velWeights p = ![1 / 6, 2 / 3, 1 / 6] p := rfl

@[simp, grind =] lemma nystromFourTableau_nodes_apply (p : Fin 3) :
    nystromFourTableau.nodes p = ![0, 1 / 2, 1] p := rfl

/-- The 3-stage Nyström tableau `nystromFourTableau` is explicit. -/
theorem nystromFourTableau_isExplicit : nystromFourTableau.IsExplicit := by
  intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all

/-- The 3-stage Nyström tableau `nystromFourTableau` is position-consistent. -/
theorem nystromFourTableau_isPosConsistent : nystromFourTableau.IsPosConsistent := by
  rw [NystromTableau.isPosConsistent_iff]; intro p; rw [Fin.sum_univ_three]
  fin_cases p <;> norm_num [Fin.isValue, nystromFourTableau_matrix_apply,
    nystromFourTableau_nodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- The 3-stage Nyström tableau `nystromFourTableau` satisfies all order-4 RKN conditions. -/
theorem nystromFourTableau_isOrderFour : nystromFourTableau.IsOrderFour := by
  rw [NystromTableau.isOrderFour_iff, NystromTableau.isOrderThree_iff,
    NystromTableau.isOrderTwo_iff, NystromTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, Fin.isValue, nystromFourTableau_matrix_apply,
    nystromFourTableau_posWeights_apply, nystromFourTableau_velWeights_apply,
    nystromFourTableau_nodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The 3-stage Nyström tableau `nystromFourTableau` violates the order-5 RKN conditions. -/
theorem not_nystromFourTableau_isOrderFive : ¬ nystromFourTableau.IsOrderFive := by
  rw [NystromTableau.isOrderFive_iff]; intro h5; have hpos3 := h5.2.1
  simp only [Fin.sum_univ_three, Fin.isValue, nystromFourTableau_posWeights_apply,
    nystromFourTableau_nodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hpos3
  norm_num at hpos3

/-- Explicit 4-stage, 5th-order Runge–Kutta–Nyström tableau with nodes `(0, 1/5, 2/3, 1)`. -/
noncomputable def nystromFiveTableau : NystromTableau 4 where
  matrix := Matrix.of fun p q ↦
    match p.1, q.1 with
    | 1, 0 => 1 / 50 | 2, 0 => -1 / 27 | 2, 1 => 7 / 27
    | 3, 0 => 3 / 10 | 3, 1 => -2 / 35 | 3, 2 => 9 / 35 | _, _ => 0
  posWeights := ![1 / 24, 25 / 84, 9 / 56, 0]
  velWeights := ![1 / 24, 125 / 336, 27 / 56, 5 / 48]
  nodes := ![0, 1 / 5, 2 / 3, 1]

lemma nystromFiveTableau_def : nystromFiveTableau =
    ⟨Matrix.of fun p q ↦ match p.1, q.1 with
      | 1, 0 => 1 / 50 | 2, 0 => -1 / 27 | 2, 1 => 7 / 27
      | 3, 0 => 3 / 10 | 3, 1 => -2 / 35 | 3, 2 => 9 / 35 | _, _ => 0,
      ![1 / 24, 25 / 84, 9 / 56, 0], ![1 / 24, 125 / 336, 27 / 56, 5 / 48],
      ![0, 1 / 5, 2 / 3, 1]⟩ := rfl

@[simp, grind =] lemma nystromFiveTableau_matrix_apply (p q : Fin 4) :
    nystromFiveTableau.matrix p q =
      match p.1, q.1 with
      | 1, 0 => 1 / 50 | 2, 0 => -1 / 27 | 2, 1 => 7 / 27
      | 3, 0 => 3 / 10 | 3, 1 => -2 / 35 | 3, 2 => 9 / 35 | _, _ => 0 := rfl

@[simp, grind =] lemma nystromFiveTableau_posWeights_apply (p : Fin 4) :
    nystromFiveTableau.posWeights p = ![1 / 24, 25 / 84, 9 / 56, 0] p := rfl

@[simp, grind =] lemma nystromFiveTableau_velWeights_apply (p : Fin 4) :
    nystromFiveTableau.velWeights p = ![1 / 24, 125 / 336, 27 / 56, 5 / 48] p := rfl

@[simp, grind =] lemma nystromFiveTableau_nodes_apply (p : Fin 4) :
    nystromFiveTableau.nodes p = ![0, 1 / 5, 2 / 3, 1] p := rfl

/-- The 4-stage Nyström tableau `nystromFiveTableau` is explicit. -/
theorem nystromFiveTableau_isExplicit : nystromFiveTableau.IsExplicit := by
  intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all

/-- The 4-stage Nyström tableau `nystromFiveTableau` is position-consistent. -/
theorem nystromFiveTableau_isPosConsistent : nystromFiveTableau.IsPosConsistent := by
  rw [NystromTableau.isPosConsistent_iff]; intro p; rw [Fin.sum_univ_four]
  fin_cases p <;> norm_num [Fin.isValue, nystromFiveTableau_matrix_apply,
    nystromFiveTableau_nodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- The 4-stage Nyström tableau `nystromFiveTableau` satisfies all order-5 RKN conditions. -/
theorem nystromFiveTableau_isOrderFive : nystromFiveTableau.IsOrderFive := by
  have hpc := nystromFiveTableau_isPosConsistent
  rw [NystromTableau.isOrderFive_iff, NystromTableau.isOrderFour_iff,
    NystromTableau.isOrderThree_iff, NystromTableau.isOrderTwo_iff,
    NystromTableau.isOrderOne_iff]
  have hrow : ∀ p : Fin 4,
      (∑ q : Fin 4, nystromFiveTableau.matrix p q) = nystromFiveTableau.nodes p ^ 2 / 2 :=
    fun p ↦ hpc p
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try simp_rw [← Finset.mul_sum, hrow]
    try simp_rw [hrow]
    simp only [Fin.sum_univ_four, Fin.isValue, nystromFiveTableau_matrix_apply,
      nystromFiveTableau_posWeights_apply, nystromFiveTableau_velWeights_apply,
      nystromFiveTableau_nodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
end CanonicalNystromTableaus
end NumericalAnalysis
