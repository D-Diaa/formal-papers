module
public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.BezierProj
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Univariate and Tensor-Product Weighted Quadrature for B-Splines

Develops univariate and tensor-product weighted quadrature (WQ) rules for simple open
`(p + 1)`-clamped Cox–de Boor B-spline bases (`PaperLib.BSpline.UnivariateWQRule`), the
choice-free minimum-`ℓ²`-norm solver (`PaperLib.BSpline.compute1DWeights`,
`PaperLib.BSpline.mkUnivariateWQRule`), all-degree span-uniform WQ rules
(`PaperLib.BSpline.spanUniformWQRule`), the midpoint-endpoint-boundary WQ grid
(`PaperLib.BSpline.wqNodeFinset1D`, `PaperLib.BSpline.wqNodes1D`) with sharp active-node bounds
and `p = 1, 2` unisolvence, and Fubini tensorization
(`PaperLib.BSpline.tensorWQEval_tensorBasisOn_eq_integral`).

## Main declarations
- `PaperLib.BSpline.UnivariateWQRule`, `PaperLib.BSpline.UnivariateWQRule.eval`,
  `PaperLib.BSpline.localTrialFinset`, `PaperLib.BSpline.card_localTrialFinset_le`,
  `PaperLib.BSpline.activeNodeIndices`, `PaperLib.BSpline.IsLocallyUnisolventNodes`,
  `PaperLib.BSpline.localCollocationGram_posDef`, `PaperLib.BSpline.compute1DWeights`,
  `PaperLib.BSpline.mkUnivariateWQRule`, `PaperLib.BSpline.spanUniformPts`,
  `PaperLib.BSpline.isLocallyUnisolventNodes_spanUniformPts`,
  `PaperLib.BSpline.spanUniformWQRule`
- `PaperLib.BSpline.wqNodeFinset1D`, `PaperLib.BSpline.wqNodes1D`,
  `PaperLib.BSpline.wqNodes1D_mem_Ioo`,
  `PaperLib.BSpline.card_filter_wqNodeFinset1D_Ioo_interior_le`,
  `PaperLib.BSpline.card_filter_wqNodeFinset1D_Ioo_single_boundary_le`,
  `PaperLib.BSpline.card_filter_wqNodeFinset1D_Ioo_le`,
  `PaperLib.BSpline.card_activeNodeIndices_wqNodes1D_le`,
  `PaperLib.BSpline.card_activeNodeIndices_wqNodes1D_le_of_le_numSpans`,
  `PaperLib.BSpline.isLocallyUnisolventNodes_wqNodes1D_one`,
  `PaperLib.BSpline.midpointEndpointWQRuleOne`,
  `PaperLib.BSpline.isLocallyUnisolventNodes_wqNodes1D_two`,
  `PaperLib.BSpline.midpointEndpointWQRuleTwo`
- `PaperLib.BSpline.TensorWQPtIndex`, `PaperLib.BSpline.tensorWQPt`,
  `PaperLib.BSpline.tensorWQWeight`, `PaperLib.BSpline.tensorWQEval`,
  `PaperLib.BSpline.tensorWQWeight_eq_zero_of_notMem_openBox`,
  `PaperLib.BSpline.tensorWQEval_tensorBasisOn_eq_integral`
-/
public section
open BSpline Finset MeasureTheory Polynomial
open scoped BigOperators Matrix Polynomial
namespace PaperLib.BSpline
/-! ### 1. Univariate Weighted Quadrature Rules and Local Trial Overlap Finsets -/
/-- Univariate WQ rule on `[a, b]` for degree-`p` B-splines on knot sequence `k`. -/
@[ext] structure UnivariateWQRule (k : ℕ → ℝ) (p m : ℕ) (a b : ℝ) where
  /-- Total number of univariate quadrature points. -/
  numPts : ℕ
  /-- Global univariate quadrature nodes indexed by `Fin numPts`. -/
  pts : Fin numPts → ℝ
  /-- Membership of every quadrature node in `[a, b]`. -/
  pts_mem : ∀ q : Fin numPts, pts q ∈ Set.Icc a b
  /-- Quadrature weight `w_{j, q}` associated with test B-spline `j` and node `q`. -/
  weight : Fin (numBasis p m) → Fin numPts → ℝ
  /-- Vanishing of `weight j q` whenever `pts q` lies outside `(k j, k (j + p + 1))`. -/
  weight_eq_zero_of_notMem : ∀ (j : Fin (numBasis p m)) (q : Fin numPts),
    pts q ∉ Set.Ioo (k j.val) (k (j.val + p + 1)) → weight j q = 0
  /-- Exactness of the `j`-th weighted quadrature rule against every active trial B-spline `t`. -/
  exact_basis_mul : ∀ j t : Fin (numBasis p m),
    ∑ q : Fin numPts, weight j q * basis k p t.val (pts q) =
      ∫ x in a..b, basis k p j.val x * basis k p t.val x
section UnivariateAPI
variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ} (W : UnivariateWQRule k p m a b)

/-- Evaluation functional `∑ q, W.weight j q * v (W.pts q)` of the `j`-th WQ rule. -/
@[expose] noncomputable def UnivariateWQRule.eval (j : Fin (numBasis p m)) (v : ℝ → ℝ) : ℝ :=
  ∑ q : Fin W.numPts, W.weight j q * v (W.pts q)

theorem UnivariateWQRule.eval_def (j : Fin (numBasis p m)) :
    W.eval j = fun v ↦ ∑ q : Fin W.numPts, W.weight j q * v (W.pts q) := rfl

@[simp, grind =] theorem UnivariateWQRule.eval_apply (j : Fin (numBasis p m)) (v : ℝ → ℝ) :
    W.eval j v = ∑ q : Fin W.numPts, W.weight j q * v (W.pts q) := rfl

/-- Additivity of `UnivariateWQRule.eval` in the integrand `v`. -/
theorem UnivariateWQRule.eval_add (j : Fin (numBasis p m)) (u v : ℝ → ℝ) :
    W.eval j (fun x ↦ u x + v x) = W.eval j u + W.eval j v := by
  simp only [eval_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `UnivariateWQRule.eval` in the integrand `v`. -/
theorem UnivariateWQRule.eval_smul (j : Fin (numBasis p m)) (c : ℝ) (v : ℝ → ℝ) :
    W.eval j (fun x ↦ c * v x) = c * W.eval j v := by
  rw [eval_apply, eval_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Vanishing of `W.eval j v` whenever `v` vanishes on `(k j, k (j + p + 1))`. -/
theorem UnivariateWQRule.eval_zero_of_eq_zero_on_Ioo (j : Fin (numBasis p m)) {v : ℝ → ℝ}
    (hv : ∀ x ∈ Set.Ioo (k j.val) (k (j.val + p + 1)), v x = 0) : W.eval j v = 0 := by
  rw [eval_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hmem : W.pts q ∈ Set.Ioo (k j.val) (k (j.val + p + 1)) <;>
    [rw [hv (W.pts q) hmem, mul_zero]; rw [W.weight_eq_zero_of_notMem j q hmem, zero_mul]]

/-- Finset of quadrature point indices of `W` lying strictly inside `(k' i, k' (i + p' + 1))`. -/
@[expose] noncomputable def UnivariateWQRule.activePtIndices (k' : ℕ → ℝ) (p' i : ℕ) :
    Finset (Fin W.numPts) := Finset.univ.filter fun q ↦ W.pts q ∈ Set.Ioo (k' i) (k' (i + p' + 1))

theorem UnivariateWQRule.activePtIndices_def (k' : ℕ → ℝ) (p' i : ℕ) : W.activePtIndices k' p' i =
    Finset.univ.filter fun q ↦ W.pts q ∈ Set.Ioo (k' i) (k' (i + p' + 1)) := rfl

@[simp, grind =] theorem UnivariateWQRule.mem_activePtIndices {k' : ℕ → ℝ} {p' i : ℕ}
    {q : Fin W.numPts} : q ∈ W.activePtIndices k' p' i ↔
      W.pts q ∈ Set.Ioo (k' i) (k' (i + p' + 1)) := by simp [activePtIndices]

/-- Restriction of `W.eval j v` to `W.activePtIndices k p j.val`. -/
theorem UnivariateWQRule.eval_eq_sum_activePtIndices (j : Fin (numBasis p m)) (v : ℝ → ℝ) :
    W.eval j v = ∑ q ∈ W.activePtIndices k p j.val, W.weight j q * v (W.pts q) := by
  rw [eval_apply, ← Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ by
    rw [mem_activePtIndices] at hq; rw [W.weight_eq_zero_of_notMem j q hq, zero_mul]]

/-- Finset of active trial B-splines `t` whose open support intersects `(k j, k (j + p + 1))`. -/
noncomputable def localTrialFinset (k : ℕ → ℝ) (p m : ℕ) (j : Fin (numBasis p m)) :
    Finset (Fin (numBasis p m)) := @Finset.filter _ (fun t : Fin (numBasis p m) ↦
    (Set.Ioo (k j.val) (k (j.val + p + 1)) ∩ Set.Ioo (k t.val) (k (t.val + p + 1))).Nonempty)
    (Classical.decPred _) Finset.univ

@[simp, grind =] theorem mem_localTrialFinset {j t : Fin (numBasis p m)} :
    t ∈ localTrialFinset k p m j ↔ (Set.Ioo (k j.val) (k (j.val + p + 1)) ∩
      Set.Ioo (k t.val) (k (t.val + p + 1))).Nonempty := by simp [localTrialFinset]

private lemma self_mem_localTrialFinset (hk : IsSimpleOpenKnot k p m a b)
    (j : Fin (numBasis p m)) : j ∈ localTrialFinset k p m j := by
  rw [mem_localTrialFinset, Set.inter_self]
  have hlt := hk.knot_lt_add_succ (by rw [← numBasis_def]; exact j.isLt)
  exact ⟨(k j.val + k (j.val + p + 1)) / 2, by linarith, by linarith⟩

private lemma index_bounds_of_mem_localTrialFinset (hk : Monotone k) {j t : Fin (numBasis p m)}
    (ht : t ∈ localTrialFinset k p m j) : j.val - p ≤ t.val ∧ t.val ≤ j.val + p := by
  obtain ⟨x, hx1, hx2⟩ := mem_localTrialFinset.mp ht
  have h1 := lt_of_not_ge fun hge ↦ not_lt_of_ge (hk (a := t.val + p + 1) hge) (hx1.1.trans hx2.2)
  have h2 := lt_of_not_ge fun hge ↦ not_lt_of_ge (hk (a := j.val + p + 1) hge) (hx2.1.trans hx1.2)
  omega

/-- At most `2 * p + 1` trial B-splines have open support intersecting `(k j, k (j + p + 1))`. -/
theorem card_localTrialFinset_le (hk : IsSimpleOpenKnot k p m a b) (j : Fin (numBasis p m)) :
    (localTrialFinset k p m j).card ≤ 2 * p + 1 := by
  have hsub : (localTrialFinset k p m j).image Fin.val ⊆ Finset.Icc (j.val - p) (j.val + p) := by
    intro u hu; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_Icc.mpr (index_bounds_of_mem_localTrialFinset hk.monotone ht)
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

private lemma basis_eq_zero_on_Ioo_of_notMem_localTrialFinset (hk : Monotone k)
    {j t : Fin (numBasis p m)} (ht : t ∉ localTrialFinset k p m j) {x : ℝ}
    (hx : x ∈ Set.Ioo (k j.val) (k (j.val + p + 1))) : basis k p t.val x = 0 := by
  by_contra hne; have hmem := mem_Ico_of_basis_ne_zero hk hne
  let u := min (k (j.val + p + 1)) (k (t.val + p + 1)); have hxu : x < u := lt_min hx.2 hmem.2
  exact ht (mem_localTrialFinset.mpr ⟨(x + u) / 2,
    ⟨by linarith [hx.1], by linarith [min_le_left (k (j.val + p + 1)) (k (t.val + p + 1))]⟩,
    ⟨by linarith [hmem.1], by linarith [min_le_right (k (j.val + p + 1)) (k (t.val + p + 1))]⟩⟩)
end UnivariateAPI
/-! ### 2. Canonical Minimum-Norm Local Weight Solver `compute1DWeights` -/
section WeightSolver
variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ} {R : ℕ}
/-- Active node index finset `{q : Fin R | pts q ∈ (k i, k (i + p + 1))}` for `pts : Fin R → ℝ`. -/
@[expose] noncomputable def activeNodeIndices (pts : Fin R → ℝ) (k : ℕ → ℝ) (p i : ℕ) :
    Finset (Fin R) :=
  Finset.univ.filter fun q ↦ pts q ∈ Set.Ioo (k i) (k (i + p + 1))

theorem activeNodeIndices_def (pts : Fin R → ℝ) (k : ℕ → ℝ) (p i : ℕ) :
    activeNodeIndices pts k p i =
      Finset.univ.filter fun q ↦ pts q ∈ Set.Ioo (k i) (k (i + p + 1)) := rfl

@[simp, grind =] theorem mem_activeNodeIndices {pts : Fin R → ℝ} {i : ℕ} {q : Fin R} :
    q ∈ activeNodeIndices pts k p i ↔ pts q ∈ Set.Ioo (k i) (k (i + p + 1)) := by
  simp [activeNodeIndices_def]

/-- Local unisolvence of `pts : Fin R → ℝ` on every open B-spline support `(k j, k (j + p + 1))`. -/
@[expose] def IsLocallyUnisolventNodes (k : ℕ → ℝ) (p m : ℕ) (pts : Fin R → ℝ) : Prop :=
  ∀ (j : Fin (numBasis p m)) (c : localTrialFinset k p m j → ℝ),
    (∀ q ∈ activeNodeIndices pts k p j.val,
      ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val (pts q) = 0) → c = 0

theorem isLocallyUnisolventNodes_def (k : ℕ → ℝ) (p m : ℕ) (pts : Fin R → ℝ) :
    IsLocallyUnisolventNodes k p m pts ↔ ∀ (j : Fin (numBasis p m))
      (c : localTrialFinset k p m j → ℝ), (∀ q ∈ activeNodeIndices pts k p j.val,
        ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val (pts q) = 0) → c = 0 := Iff.rfl

@[grind =] theorem isLocallyUnisolventNodes_iff {pts : Fin R → ℝ} :
    IsLocallyUnisolventNodes k p m pts ↔ ∀ (j : Fin (numBasis p m))
      (c : localTrialFinset k p m j → ℝ), (∀ q ∈ activeNodeIndices pts k p j.val,
        ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val (pts q) = 0) → c = 0 := Iff.rfl

/-- Local collocation matrix `M_{t, q} = basis k p t (pts q)` for test B-spline `j`. -/
@[expose] noncomputable def localCollocationMatrix (k : ℕ → ℝ) (p m : ℕ) (pts : Fin R → ℝ)
    (j : Fin (numBasis p m)) :
    Matrix (localTrialFinset k p m j) (activeNodeIndices pts k p j.val) ℝ :=
  Matrix.of fun t q ↦ basis k p t.1.val (pts q.1)

theorem localCollocationMatrix_def (k : ℕ → ℝ) (p m : ℕ) (pts : Fin R → ℝ)
    (j : Fin (numBasis p m)) : localCollocationMatrix k p m pts j =
      Matrix.of fun t q ↦ basis k p t.1.val (pts q.1) := rfl

@[simp, grind =] theorem localCollocationMatrix_apply (k : ℕ → ℝ) (p m : ℕ) (pts : Fin R → ℝ)
    (j : Fin (numBasis p m)) (t : localTrialFinset k p m j) (q : activeNodeIndices pts k p j.val) :
    localCollocationMatrix k p m pts j t q = basis k p t.1.val (pts q.1) := rfl

/-- Positive definiteness of the collocation Gram matrix `M * Mᵀ` under local unisolvence. -/
theorem localCollocationGram_posDef {pts : Fin R → ℝ} (huni : IsLocallyUnisolventNodes k p m pts)
    (j : Fin (numBasis p m)) : let M := localCollocationMatrix k p m pts j; (M * Mᵀ).PosDef := by
  intro M; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext r s; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm], fun c hc ↦ ?_⟩
  have htr : c ᵥ* M = Mᵀ *ᵥ c := by ext q; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hquad : star c ⬝ᵥ (M * Mᵀ) *ᵥ c =
      ∑ q : activeNodeIndices pts k p j.val, ((Mᵀ *ᵥ c) q) ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, htr, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hquad]; by_contra hnot
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (le_antisymm (not_lt.mp hnot) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine hc (huni j c fun q hq ↦ ?_); simpa only [M, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, localCollocationMatrix_apply, mul_comm] using
    sq_eq_zero_iff.mp (hall ⟨q, hq⟩ (Finset.mem_univ _))

/-- Choice-free minimum-`ℓ²`-norm univariate weights `Mᵀ *ᵥ ((M * Mᵀ)⁻¹ *ᵥ rhs)`. -/
@[expose] noncomputable def compute1DWeights (k : ℕ → ℝ) (p m : ℕ) (a b : ℝ) (pts : Fin R → ℝ)
    (j : Fin (numBasis p m)) (q : Fin R) : ℝ :=
  if hq : q ∈ activeNodeIndices pts k p j.val then let M := localCollocationMatrix k p m pts j
    (Mᵀ *ᵥ ((M * Mᵀ)⁻¹ *ᵥ fun t ↦ ∫ x in a..b, basis k p j.val x * basis k p t.1.val x)) ⟨q, hq⟩
  else 0

theorem compute1DWeights_def (k : ℕ → ℝ) (p m : ℕ) (a b : ℝ) (pts : Fin R → ℝ)
    (j : Fin (numBasis p m)) (q : Fin R) : compute1DWeights k p m a b pts j q =
      if hq : q ∈ activeNodeIndices pts k p j.val then let M := localCollocationMatrix k p m pts j
        (Mᵀ *ᵥ ((M * Mᵀ)⁻¹ *ᵥ fun t ↦ ∫ x in a..b, basis k p j.val x * basis k p t.1.val x)) ⟨q, hq⟩
      else 0 := rfl

/-- Vanishing of `compute1DWeights` outside `(k j, k (j + p + 1))`. -/
theorem compute1DWeights_eq_zero_of_notMem (pts : Fin R → ℝ) (j : Fin (numBasis p m)) (q : Fin R)
    (hq : pts q ∉ Set.Ioo (k j.val) (k (j.val + p + 1))) :
    compute1DWeights k p m a b pts j q = 0 := by
  rw [compute1DWeights_def, dite_eq_right (by rwa [mem_activeNodeIndices])]

private lemma mulVec_active_compute1DWeights {pts : Fin R → ℝ}
    (huni : IsLocallyUnisolventNodes k p m pts) (j : Fin (numBasis p m))
    (rhs : localTrialFinset k p m j → ℝ) :
    let M := localCollocationMatrix k p m pts j; M *ᵥ (Mᵀ *ᵥ ((M * Mᵀ)⁻¹ *ᵥ rhs)) = rhs := by
  intro M; have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
    (localCollocationGram_posDef huni j).isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Minimum-`ℓ²`-norm optimality of `compute1DWeights` among all local exactness solutions. -/
theorem sum_sq_compute1DWeights_le {pts : Fin R → ℝ} (huni : IsLocallyUnisolventNodes k p m pts)
    (j : Fin (numBasis p m)) (u : activeNodeIndices pts k p j.val → ℝ)
    (hu : localCollocationMatrix k p m pts j *ᵥ u =
      fun t ↦ ∫ x in a..b, basis k p j.val x * basis k p t.1.val x) :
    ∑ q ∈ activeNodeIndices pts k p j.val, (compute1DWeights k p m a b pts j q) ^ 2 ≤
      ∑ q : activeNodeIndices pts k p j.val, (u q) ^ 2 := by
  let M := localCollocationMatrix k p m pts j; let rhs : localTrialFinset k p m j → ℝ :=
    fun t ↦ ∫ x in a..b, basis k p j.val x * basis k p t.1.val x
  let y := (M * Mᵀ)⁻¹ *ᵥ rhs; let w : activeNodeIndices pts k p j.val → ℝ := Mᵀ *ᵥ y
  have htr : Mᵀ *ᵥ y = y ᵥ* M := by ext q; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have horth : w ⬝ᵥ (u - w) = 0 := by
    rw [show w = Mᵀ *ᵥ y from rfl, htr, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, hu, ← htr,
      mulVec_active_compute1DWeights huni j rhs, sub_self, dotProduct_zero]
  have hsum_w : ∑ q ∈ activeNodeIndices pts k p j.val, (compute1DWeights k p m a b pts j q) ^ 2 =
      ∑ q : activeNodeIndices pts k p j.val, (w q) ^ 2 := by
    rw [← Finset.sum_attach (activeNodeIndices pts k p j.val)]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [compute1DWeights_def, dite_eq_left q.2]
  have hexp : ∑ q : activeNodeIndices pts k p j.val, (u q) ^ 2 = (∑ q, (w q) ^ 2) +
      2 * (w ⬝ᵥ (u - w)) + ∑ q, (u q - w q) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_w, hexp, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact integration of all active B-spline products by `compute1DWeights`. -/
theorem sum_compute1DWeights_mul_basis_eq_integral (hk : IsSimpleOpenKnot k p m a b)
    {pts : Fin R → ℝ} (huni : IsLocallyUnisolventNodes k p m pts) (j t : Fin (numBasis p m)) :
    ∑ q : Fin R, compute1DWeights k p m a b pts j q * basis k p t.val (pts q) =
      ∫ x in a..b, basis k p j.val x * basis k p t.val x := by
  rw [← Finset.sum_subset (Finset.subset_univ (activeNodeIndices pts k p j.val)) fun q _ hq ↦ by
    rw [mem_activeNodeIndices] at hq; rw [compute1DWeights_eq_zero_of_notMem pts j q hq, zero_mul],
    ← Finset.sum_attach (activeNodeIndices pts k p j.val)]
  by_cases ht : t ∈ localTrialFinset k p m j
  · have hrow := congr_fun (mulVec_active_compute1DWeights huni j
      (fun s ↦ ∫ x in a..b, basis k p j.val x * basis k p s.1.val x)) ⟨t, ht⟩
    rw [← hrow, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun q _ ↦ by
      rw [compute1DWeights_def, dite_eq_left q.2, localCollocationMatrix_apply, mul_comm]
  · have hsub : {x : ℝ | ¬ (x ∈ Set.uIoc a b →
        basis k p j.val x * basis k p t.val x = 0)} ⊆ {k j.val} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, not_imp] at hx
      have hmem_j := mem_Ico_of_basis_ne_zero hk.monotone (left_ne_zero_of_mul hx.2)
      exact (eq_or_lt_of_le hmem_j.1).elim (Set.mem_singleton_iff.mpr ·.symm) fun hlt ↦
        absurd (basis_eq_zero_on_Ioo_of_notMem_localTrialFinset hk.monotone ht ⟨hlt, hmem_j.2⟩)
          (right_ne_zero_of_mul hx.2)
    rw [Finset.sum_eq_zero fun q _ ↦ by rw [basis_eq_zero_on_Ioo_of_notMem_localTrialFinset
        hk.monotone ht (mem_activeNodeIndices.mp q.2), mul_zero],
      intervalIntegral.integral_congr_ae (mem_ae_iff.mpr (measure_mono_null hsub
        (measure_singleton _))), intervalIntegral.integral_zero]
section MkRule
variable (hk : IsSimpleOpenKnot k p m a b) {pts : Fin R → ℝ}
  (hmem : ∀ q, pts q ∈ Set.Icc a b) (huni : IsLocallyUnisolventNodes k p m pts)
/-- Canonical `UnivariateWQRule` from locally unisolvent nodes via `compute1DWeights`. -/
@[expose] noncomputable def mkUnivariateWQRule : UnivariateWQRule k p m a b :=
  ⟨R, pts, hmem, compute1DWeights k p m a b pts, compute1DWeights_eq_zero_of_notMem pts,
    sum_compute1DWeights_mul_basis_eq_integral hk huni⟩

theorem mkUnivariateWQRule_def : mkUnivariateWQRule hk hmem huni = ⟨R, pts, hmem,
    compute1DWeights k p m a b pts, compute1DWeights_eq_zero_of_notMem pts,
    sum_compute1DWeights_mul_basis_eq_integral hk huni⟩ := rfl

@[simp, grind =] theorem mkUnivariateWQRule_numPts :
    (mkUnivariateWQRule hk hmem huni).numPts = R := rfl

@[simp, grind =] theorem mkUnivariateWQRule_pts : (mkUnivariateWQRule hk hmem huni).pts = pts := rfl

@[simp, grind =] theorem mkUnivariateWQRule_weight :
    (mkUnivariateWQRule hk hmem huni).weight = compute1DWeights k p m a b pts := rfl
end MkRule
end WeightSolver

/-! ### 3. Universal All-Degree Span-Uniform Construction (`spanUniformWQRule`) -/

section SpanUniform
variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}

private lemma poly_eq_zero_of_eval_eq_zero_fin {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d)
    {pts : Fin (d + 1) → ℝ} (hinj : Function.Injective pts)
    (hroots : ∀ r : Fin (d + 1), P.eval (pts r) = 0) : P = 0 := by
  by_contra hP; have hsub : Finset.univ.image pts ⊆ P.roots.toFinset := fun x hx ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hroots r))
  have := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at this; omega

private lemma span_endpoints_eq (hk : IsSimpleOpenKnot k p m a b) (j : Fin (numBasis p m)) :
    k (p + (j.val - p)) = k j.val ∧ k (p + min (numSpans p m) (j.val + 1)) = k (j.val + p + 1) := by
  have hm := hk.two_mul_le; refine ⟨?_, ?_⟩
  · rcases le_or_gt j.val p with hjp | hjp
    · rw [Nat.sub_eq_zero_of_le hjp, Nat.add_zero, hk.left_clamped le_rfl, hk.left_clamped hjp]
    · congr 1; omega
  · rcases le_or_gt (j.val + 1) (numSpans p m) with hjS | hjS
    · rw [min_eq_right hjS]; congr 1; omega
    · rw [min_eq_left hjS.le, hk.right_clamped (by rw [numSpans_def]; omega),
        hk.right_clamped (by rw [numSpans_def] at hjS; omega)]

private lemma span_subset_support (hk : IsSimpleOpenKnot k p m a b) (j : Fin (numBasis p m))
    {e : ℕ} (he1 : j.val - p ≤ e) (he2 : e < min (numSpans p m) (j.val + 1)) :
    Set.Ioo (k (p + e)) (k (p + e + 1)) ⊆ Set.Ioo (k j.val) (k (j.val + p + 1)) := by
  obtain ⟨hL, hR⟩ := span_endpoints_eq hk j; exact fun x hx ↦
    ⟨(hL ▸ hk.monotone (by omega : p + (j.val - p) ≤ p + e)).trans_lt hx.1,
      hx.2.trans_le (hR ▸ hk.monotone (by omega : p + e + 1 ≤ p + min (numSpans p m) (j.val + 1)))⟩

private noncomputable def localTrialPoly (k : ℕ → ℝ) (p m : ℕ) (j : Fin (numBasis p m))
    (c : localTrialFinset k p m j → ℝ) (e : ℕ) : ℝ[X] := ∑ t : localTrialFinset k p m j,
    Polynomial.C (c t) * basisPoly k (k (p + e)) (k (p + e + 1)) p t.1.val

private lemma localTrialPoly_eval (hk : Monotone k) (j : Fin (numBasis p m))
    (c : localTrialFinset k p m j → ℝ) (e : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (k (p + e)) (k (p + e + 1))) : (localTrialPoly k p m j c e).eval x =
      ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val x := by
  dsimp only [localTrialPoly]; rw [eval_finsetSum]; exact Finset.sum_congr rfl fun t _ ↦ by
    rw [eval_mul, eval_C, basis_eq_eval_basisPoly
      (fun u ↦ (le_or_gt u (p + e)).imp (hk ·) (hk ·)) p t.1.val hx]

private lemma natDegree_localTrialPoly_le (j : Fin (numBasis p m))
    (c : localTrialFinset k p m j → ℝ) (e : ℕ) : (localTrialPoly k p m j c e).natDegree ≤ p :=
  (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun t _ ↦
    Polynomial.natDegree_mul_le.trans <| by
      simpa only [Polynomial.natDegree_C, zero_add] using natDegree_basisPoly_le k _ _ p t.1.val

private lemma eq_zero_of_vanish_on_active_spans (hk : IsSimpleOpenKnot k p m a b)
    (j : Fin (numBasis p m)) (c : localTrialFinset k p m j → ℝ)
    (hvan : ∀ e, j.val - p ≤ e → e < min (numSpans p m) (j.val + 1) →
      ∀ x ∈ Set.Ioo (k (p + e)) (k (p + e + 1)),
        ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val x = 0) : c = 0 := by
  have hm := hk.two_mul_le; ext t₀; rw [Pi.zero_apply]
  obtain ⟨hlo_t, hhi_t⟩ := index_bounds_of_mem_localTrialFinset hk.monotone t₀.2
  have hj_lt : j.val < m - p - 1 := by rw [← numBasis_def]; exact j.isLt
  have ht_lt : t₀.1.val < m - p - 1 := by rw [← numBasis_def]; exact t₀.1.isLt
  let e := max p (max j.val t₀.1.val) - p
  have he_S : e < numSpans p m := by rw [numSpans_def]; omega
  let cFin (s : Fin (numBasis p m)) : ℝ :=
    if hs : s ∈ localTrialFinset k p m j then c ⟨s, hs⟩ else 0
  let toFin (r : Fin (p + 1)) : Fin (numBasis p m) :=
    ⟨e + r.val, by rw [numBasis_def]; rw [numSpans_def] at he_S; have := r.isLt; omega⟩
  have hlin := Fintype.linearIndependent_iff.mp
    (linearIndependent_basis_on_Ioo hk.monotone (q := p + e) (Nat.le_add_right p e)
      (hk.strictMono_span he_S)) (fun r ↦ cFin (toFin r)) (by
      ext ⟨x, hx⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        show p + e - p = e by omega]
      have h1 : ∑ r : Fin (p + 1), cFin (toFin r) * basis k p (e + r.val) x =
          ∑ s : Fin (numBasis p m), cFin s * basis k p s.val x := by
        rw [← Finset.sum_image (f := fun s : Fin (numBasis p m) ↦ cFin s * basis k p s.val x)
          (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.ext_iff.mp h)))]
        exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ by
          by_contra hne; have hact := mem_activeSpanIndices_of_basis_ne_zero hk.monotone
            ⟨hx.1.le, hx.2⟩ (right_ne_zero_of_mul hne)
          rw [mem_activeSpanIndices] at hact; exact hs (Finset.mem_image.mpr
            ⟨⟨s.val - e, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [toFin]; omega)⟩)
      have h2 : ∑ s : Fin (numBasis p m), cFin s * basis k p s.val x =
          ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val x := by
        rw [← Finset.sum_subset (Finset.subset_univ (localTrialFinset k p m j)) fun s _ hs ↦ by
          dsimp [cFin]; rw [dite_eq_right hs, zero_mul], ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun t _ ↦ by simp only [cFin, t.2, dite_true, Subtype.eta]
      rw [h1, h2]; exact hvan e (by omega) (lt_min he_S (by omega)) x hx) ⟨t₀.1.val - e, by omega⟩
  have htf : toFin ⟨t₀.1.val - e, by omega⟩ = t₀.1 := Fin.ext (by dsimp [toFin]; omega)
  rw [htf] at hlin; simpa only [cFin, t₀.2, dite_true, Subtype.eta] using hlin

private lemma uniformSpanPt_mem_Ioo {u v : ℝ} (huv : u < v) (p : ℕ) {r : ℕ} (hr : r < p + 1) :
    u + (((r : ℝ) + 1) / ((p : ℝ) + 2)) * (v - u) ∈ Set.Ioo u v := by
  have hden : (0 : ℝ) < (p : ℝ) + 2 := by positivity
  have hnum_lt : (r : ℝ) + 1 < (p : ℝ) + 2 := by exact_mod_cast (by omega : r + 1 < p + 2)
  have h0 := mul_pos (div_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1) hden) (sub_pos.mpr huv)
  have h1 := mul_lt_mul_of_pos_right ((div_lt_one hden).mpr hnum_lt) (sub_pos.mpr huv)
  exact ⟨by linarith, by linarith⟩

private lemma uniformSpanPt_injective {u v : ℝ} (huv : u < v) (p : ℕ) :
    Function.Injective (fun r : Fin (p + 1) ↦
      u + (((r.val : ℝ) + 1) / ((p : ℝ) + 2)) * (v - u)) := fun r₁ r₂ heq ↦ by
  have hp2 : (p : ℝ) + 2 ≠ 0 := by positivity
  have hmul := mul_right_cancel₀ (sub_pos.mpr huv).ne' (add_left_cancel heq)
  have hnum : (r₁.val : ℝ) + 1 = (r₂.val : ℝ) + 1 := by
    rwa [div_eq_div_iff hp2 hp2, mul_left_inj' hp2] at hmul
  have hnat : r₁.val + 1 = r₂.val + 1 := by exact_mod_cast hnum
  exact Fin.ext (by omega)

/-- Uniform interior quadrature nodes placing `p + 1` points inside each active knot span of `k`. -/
@[expose] noncomputable def spanUniformPts (k : ℕ → ℝ) (p m : ℕ)
    (q : Fin (numSpans p m * (p + 1))) : ℝ :=
  let e := q.val / (p + 1); let r := q.val % (p + 1)
  k (p + e) + (((r : ℝ) + 1) / ((p : ℝ) + 2)) * (k (p + e + 1) - k (p + e))

@[simp, grind =] theorem spanUniformPts_apply (k : ℕ → ℝ) (p m : ℕ)
    (q : Fin (numSpans p m * (p + 1))) : spanUniformPts k p m q =
      k (p + q.val / (p + 1)) + ((((q.val % (p + 1) : ℕ) : ℝ) + 1) / ((p : ℝ) + 2)) *
        (k (p + q.val / (p + 1) + 1) - k (p + q.val / (p + 1))) := rfl

/-- Strict interior membership `spanUniformPts k p m q ∈ (a, b)`. -/
theorem spanUniformPts_mem_Ioo (hk : IsSimpleOpenKnot k p m a b)
    (q : Fin (numSpans p m * (p + 1))) : spanUniformPts k p m q ∈ Set.Ioo a b := by
  have he : q.val / (p + 1) < numSpans p m := Nat.div_lt_of_lt_mul (by linarith [q.isLt])
  have hmem := uniformSpanPt_mem_Ioo (hk.strictMono_span he) p (Nat.mod_lt q.val (Nat.succ_pos p))
  rw [spanUniformPts_apply]; exact ⟨(hk.mem_Icc (p + q.val / (p + 1))).1.trans_lt hmem.1,
    hmem.2.trans_le (hk.mem_Icc (p + q.val / (p + 1) + 1)).2⟩

/-- Unconditional local unisolvence of `spanUniformPts k p m` for every degree `p : ℕ`. -/
theorem isLocallyUnisolventNodes_spanUniformPts (hk : IsSimpleOpenKnot k p m a b) :
    IsLocallyUnisolventNodes k p m (spanUniformPts k p m) := by
  intro j c hzero; refine eq_zero_of_vanish_on_active_spans hk j c fun e he_lo he_hi x hx ↦ ?_
  have he_S : e < numSpans p m := (lt_min_iff.mp he_hi).1; have hspan := hk.strictMono_span he_S
  have hP0 : localTrialPoly k p m j c e = 0 := poly_eq_zero_of_eval_eq_zero_fin
    (natDegree_localTrialPoly_le j c e) (uniformSpanPt_injective hspan p) fun r ↦ by
      let qIdx : Fin (numSpans p m * (p + 1)) := ⟨e * (p + 1) + r.val, by have := r.isLt; nlinarith⟩
      have hpt_eq : spanUniformPts k p m qIdx =
          k (p + e) + (((r.val : ℝ) + 1) / ((p : ℝ) + 2)) * (k (p + e + 1) - k (p + e)) := by
        rw [spanUniformPts_apply, show qIdx.val / (p + 1) = e by dsimp [qIdx]; rw [Nat.mul_comm,
          Nat.mul_add_div (Nat.succ_pos p), Nat.div_eq_of_lt r.isLt, Nat.add_zero],
          show qIdx.val % (p + 1) = r.val by dsimp [qIdx]; rw [Nat.mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt r.isLt]]
      have hpt_in : spanUniformPts k p m qIdx ∈ Set.Ioo (k (p + e)) (k (p + e + 1)) :=
        hpt_eq ▸ uniformSpanPt_mem_Ioo hspan p r.isLt
      rw [← hpt_eq, localTrialPoly_eval hk.monotone j c e hpt_in]
      exact hzero qIdx (mem_activeNodeIndices.mpr (span_subset_support hk j he_lo he_hi hpt_in))
  rw [← localTrialPoly_eval hk.monotone j c e hx, hP0, eval_zero]

/-- All-degree univariate weighted quadrature rule constructed from `spanUniformPts k p m`. -/
@[expose] noncomputable def spanUniformWQRule (hk : IsSimpleOpenKnot k p m a b) :
    UnivariateWQRule k p m a b :=
  mkUnivariateWQRule hk (fun q ↦ Set.Ioo_subset_Icc_self (spanUniformPts_mem_Ioo hk q))
    (isLocallyUnisolventNodes_spanUniformPts hk)

@[simp, grind =] theorem spanUniformWQRule_pts (hk : IsSimpleOpenKnot k p m a b) :
    (spanUniformWQRule hk).pts = spanUniformPts k p m := rfl
end SpanUniform
/-! ### 4. Midpoint-Endpoint-Boundary Quadrature Grid (`wqNodeFinset1D`, `wqNodes1D`) -/
section MidpointEndpointGrid
variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}
/-- Midpoint-endpoint-boundary univariate WQ node finset (`p + 1` uniform interior nodes on
  boundary spans, midpoints on interior spans, and interior breakpoints `k (p + e)`). -/
@[expose] noncomputable def wqNodeFinset1D (k : ℕ → ℝ) (p m : ℕ) : Finset ℝ :=
  ((({0, numSpans p m - 1} : Finset ℕ).filter (· < numSpans p m)).biUnion fun e ↦
    (Finset.range (p + 1)).image fun r : ℕ ↦ k (p + e) + (((r : ℝ) + 1) / ((p : ℝ) + 2)) *
      (k (p + e + 1) - k (p + e))) ∪
  ((Finset.Ioo 0 (numSpans p m - 1)).image fun e ↦ (k (p + e) + k (p + e + 1)) / 2) ∪
  ((Finset.Ioo 0 (numSpans p m)).image fun e ↦ k (p + e))

theorem wqNodeFinset1D_def (k : ℕ → ℝ) (p m : ℕ) : wqNodeFinset1D k p m =
    ((({0, numSpans p m - 1} : Finset ℕ).filter (· < numSpans p m)).biUnion fun e ↦
      (Finset.range (p + 1)).image fun r : ℕ ↦ k (p + e) + (((r : ℝ) + 1) / ((p : ℝ) + 2)) *
        (k (p + e + 1) - k (p + e))) ∪
    ((Finset.Ioo 0 (numSpans p m - 1)).image fun e ↦ (k (p + e) + k (p + e + 1)) / 2) ∪
    ((Finset.Ioo 0 (numSpans p m)).image fun e ↦ k (p + e)) := rfl

/-- Canonical strictly increasing indexing of `wqNodeFinset1D k p m`. -/
@[expose] noncomputable def wqNodes1D (k : ℕ → ℝ) (p m : ℕ)
    (q : Fin (wqNodeFinset1D k p m).card) : ℝ :=
  (wqNodeFinset1D k p m).orderEmbOfFin rfl q

@[simp, grind =] theorem wqNodes1D_apply (k : ℕ → ℝ) (p m : ℕ)
    (q : Fin (wqNodeFinset1D k p m).card) :
    wqNodes1D k p m q = (wqNodeFinset1D k p m).orderEmbOfFin rfl q := rfl

/-- Strict interior membership `wqNodes1D k p m q ∈ (a, b)` on any simple open knot sequence. -/
theorem wqNodes1D_mem_Ioo (hk : IsSimpleOpenKnot k p m a b)
    (q : Fin (wqNodeFinset1D k p m).card) : wqNodes1D k p m q ∈ Set.Ioo a b := by
  have hx : wqNodes1D k p m q ∈ wqNodeFinset1D k p m := Finset.orderEmbOfFin_mem _ rfl q
  generalize wqNodes1D k p m q = x at hx ⊢
  have hm := hk.two_mul_le; rw [wqNodeFinset1D_def, Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hmem := uniformSpanPt_mem_Ioo (hk.strictMono_span (Finset.mem_filter.mp he).2) p
      (Finset.mem_range.mp hr)
    exact ⟨(hk.mem_Icc (p + e)).1.trans_lt hmem.1, hmem.2.trans_le (hk.mem_Icc (p + e + 1)).2⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have hlt := hk.strictMono_span (by have := (Finset.mem_Ioo.mp he).2; omega : e < numSpans p m)
    exact ⟨lt_of_le_of_lt (hk.mem_Icc (p + e)).1 (by linarith),
      lt_of_lt_of_le (by linarith) (hk.mem_Icc (p + e + 1)).2⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨he0, heS⟩ := Finset.mem_Ioo.mp he; rw [numSpans_def] at heS
    rw [← hk.left_clamped le_rfl, ← hk.right_clamped le_rfl]
    exact ⟨hk.strictMonoOn ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega),
      hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)⟩

private noncomputable def wqSpanCellFinset (k : ℕ → ℝ) (p m e : ℕ) : Finset ℝ :=
  if e = 0 ∨ e = numSpans p m - 1 then (Finset.range (p + 1)).image fun r : ℕ ↦
    k (p + e) + (((r : ℝ) + 1) / ((p : ℝ) + 2)) * (k (p + e + 1) - k (p + e))
  else {(k (p + e) + k (p + e + 1)) / 2}

private lemma card_wqSpanCellFinset_le (k : ℕ → ℝ) (p m e : ℕ) : (wqSpanCellFinset k p m e).card ≤
    1 + (if e = 0 then p else 0) + (if e = numSpans p m - 1 then p else 0) := by
  dsimp [wqSpanCellFinset]; split_ifs <;>
    first | omega | (simp only [Finset.card_singleton]; omega) |
      exact Finset.card_image_le.trans (by rw [Finset.card_range]; omega)

private lemma span_mem_Ico_of_Ioo_inter {e e₀ E : ℕ} (hk : Monotone k)
    {x : ℝ} (hx_span : x ∈ Set.Ioo (k (p + e)) (k (p + e + 1)))
    (hx_win : x ∈ Set.Ioo (k (p + e₀)) (k (p + e₀ + E))) : e ∈ Finset.Ico e₀ (e₀ + E) :=
  Finset.mem_Ico.mpr ⟨le_of_not_gt fun hlt ↦ not_lt_of_ge (hk (by omega : p + e + 1 ≤ p + e₀))
      (hx_win.1.trans hx_span.2),
    lt_of_not_ge fun hge ↦ not_lt_of_ge (hk (by omega : p + e₀ + E ≤ p + e))
      (hx_span.1.trans hx_win.2)⟩

private lemma card_filter_wqNodeFinset1D_Ioo_sharp (hk : IsSimpleOpenKnot k p m a b) (e₀ : ℕ)
    {E : ℕ} (hE_pos : 1 ≤ E) : ((wqNodeFinset1D k p m).filter
      (· ∈ Set.Ioo (k (p + e₀)) (k (p + e₀ + E)))).card ≤ (2 * E - 1) +
        (if 0 ∈ Finset.Ico e₀ (e₀ + E) then p else 0) +
        (if numSpans p m - 1 ∈ Finset.Ico e₀ (e₀ + E) then p else 0) := by
  have hsub : (wqNodeFinset1D k p m).filter (· ∈ Set.Ioo (k (p + e₀)) (k (p + e₀ + E))) ⊆
      ((Finset.Ico e₀ (e₀ + E)).biUnion (wqSpanCellFinset k p m)) ∪
        ((Finset.Ioo e₀ (e₀ + E)).image fun e ↦ k (p + e)) := by
    intro x hx; obtain ⟨hx_wq, hx_win⟩ := Finset.mem_filter.mp hx
    rw [wqNodeFinset1D_def, Finset.mem_union, Finset.mem_union] at hx_wq
    rcases hx_wq with (hx_bd | hx_mid) | hx_bp
    · obtain ⟨e, he, hx_r⟩ := Finset.mem_biUnion.mp hx_bd
      obtain ⟨he_pair, he_lt⟩ := Finset.mem_filter.mp he
      have he_or : e = 0 ∨ e = numSpans p m - 1 := by simpa using he_pair
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx_r
      have hx_span := uniformSpanPt_mem_Ioo (hk.strictMono_span he_lt) p (Finset.mem_range.mp hr)
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨e, span_mem_Ico_of_Ioo_inter hk.monotone hx_span hx_win, ?_⟩)
      dsimp [wqSpanCellFinset]; rw [ite_eq_left he_or]; exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx_mid; obtain ⟨he0, heS⟩ := Finset.mem_Ioo.mp he
      have hlt := hk.strictMono_span (by omega : e < numSpans p m)
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨e, span_mem_Ico_of_Ioo_inter hk.monotone ⟨by linarith, by linarith⟩ hx_win, ?_⟩)
      dsimp [wqSpanCellFinset]; rw [ite_eq_right (by omega)]; exact Finset.mem_singleton_self _
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx_bp
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_Ioo.mpr
        ⟨lt_of_not_ge fun hle ↦ not_lt_of_ge (hk.monotone (by omega)) hx_win.1,
          lt_of_not_ge fun hge ↦ not_lt_of_ge (hk.monotone (by omega)) hx_win.2⟩, rfl⟩)
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.Ico e₀ (e₀ + E)) ↦
    card_wqSpanCellFinset_le k p m e
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
    Nat.add_sub_cancel_left, Finset.sum_ite_eq'] at hsum
  refine ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    ((Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le).trans ?_)
  rw [Nat.card_Ioo]; omega

/-- Interior active-node bound: at most `2 * E` nodes in `(k (p + e₀), k (p + e₀ + E))`. -/
theorem card_filter_wqNodeFinset1D_Ioo_interior_le (hk : IsSimpleOpenKnot k p m a b)
    {e₀ E : ℕ} (he₀ : 0 < e₀) (hhi : e₀ + E < numSpans p m) :
    ((wqNodeFinset1D k p m).filter (· ∈ Set.Ioo (k (p + e₀)) (k (p + e₀ + E)))).card ≤ 2 * E := by
  rcases eq_or_lt_of_le (Nat.zero_le E) with rfl | hE_pos <;> [simp; skip]
  have h := card_filter_wqNodeFinset1D_Ioo_sharp hk e₀ hE_pos
  rw [ite_eq_right (by rw [Finset.mem_Ico]; omega),
    ite_eq_right (by rw [Finset.mem_Ico]; omega)] at h; omega

/-- Single-boundary active-node bound: at most `2 * E + p` nodes when avoiding one boundary. -/
theorem card_filter_wqNodeFinset1D_Ioo_single_boundary_le (hk : IsSimpleOpenKnot k p m a b)
    {e₀ E : ℕ} (hbd : 0 < e₀ ∨ e₀ + E < numSpans p m) : ((wqNodeFinset1D k p m).filter
      (· ∈ Set.Ioo (k (p + e₀)) (k (p + e₀ + E)))).card ≤ 2 * E + p := by
  rcases eq_or_lt_of_le (Nat.zero_le E) with rfl | hE_pos <;> [simp; skip]
  have h := card_filter_wqNodeFinset1D_Ioo_sharp hk e₀ hE_pos; rcases hbd with he₀ | hlt
  · rw [ite_eq_right (by rw [Finset.mem_Ico]; omega), Nat.add_zero] at h; split_ifs at h <;> omega
  · have hnotS : numSpans p m - 1 ∉ Finset.Ico e₀ (e₀ + E) := by rw [Finset.mem_Ico]; omega
    rw [ite_eq_right hnotS, Nat.add_zero] at h; split_ifs at h <;> omega

/-- General active-node bound: at most `2 * E + 2 * p` nodes in `(k (p + e₀), k (p + e₀ + E))`. -/
theorem card_filter_wqNodeFinset1D_Ioo_le (hk : IsSimpleOpenKnot k p m a b) (e₀ E : ℕ) :
    ((wqNodeFinset1D k p m).filter (· ∈ Set.Ioo (k (p + e₀)) (k (p + e₀ + E)))).card ≤
      2 * E + 2 * p := by
  rcases eq_or_lt_of_le (Nat.zero_le E) with rfl | hE_pos <;> [simp; skip]
  have h := card_filter_wqNodeFinset1D_Ioo_sharp hk e₀ hE_pos; split_ifs at h <;> omega

private lemma card_activeNodeIndices_wqNodes1D_span_eq (hk : IsSimpleOpenKnot k p m a b)
    (j : Fin (numBasis p m)) : (activeNodeIndices (wqNodes1D k p m) k p j.val).card =
      ((wqNodeFinset1D k p m).filter (· ∈ Set.Ioo (k (p + (j.val - p)))
        (k (p + (j.val - p) + (min (numSpans p m) (j.val + 1) - (j.val - p)))))).card := by
  have hm := hk.two_mul_le; have hj_lt : j.val < m - p - 1 := by rw [← numBasis_def]; exact j.isLt
  obtain ⟨hL, hR⟩ := span_endpoints_eq hk j
  have h1 : j.val - p ≤ min (numSpans p m) (j.val + 1) := by rw [numSpans_def]; omega
  rw [show p + (j.val - p) + (min (numSpans p m) (j.val + 1) - (j.val - p)) =
      p + min (numSpans p m) (j.val + 1) by omega, hL, hR]
  refine Finset.card_bij (fun q _ ↦ wqNodes1D k p m q) (fun q hq ↦ Finset.mem_filter.mpr
    ⟨Finset.orderEmbOfFin_mem _ rfl q, mem_activeNodeIndices.mp hq⟩)
    (fun _ _ _ _ h ↦ ((wqNodeFinset1D k p m).orderEmbOfFin rfl).injective h) fun x hx ↦ ?_
  obtain ⟨hx_wq, hx_ioo⟩ := Finset.mem_filter.mp hx
  have hx_range : x ∈ Set.range ((wqNodeFinset1D k p m).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx_wq
  obtain ⟨q, rfl⟩ := hx_range; exact ⟨q, mem_activeNodeIndices.mpr hx_ioo, rfl⟩

/-- Unconditional per-basis active-node bound `card ≤ 4 * p + 2`. -/
theorem card_activeNodeIndices_wqNodes1D_le (hk : IsSimpleOpenKnot k p m a b)
    (j : Fin (numBasis p m)) : (activeNodeIndices (wqNodes1D k p m) k p j.val).card ≤ 4 * p + 2 :=
  card_activeNodeIndices_wqNodes1D_span_eq hk j ▸
    (card_filter_wqNodeFinset1D_Ioo_le hk _ _).trans (by omega)

/-- Sharp per-basis active-node bound `card ≤ 3 * p + 1` whenever `p + 2 ≤ numSpans p m`. -/
theorem card_activeNodeIndices_wqNodes1D_le_of_le_numSpans (hk : IsSimpleOpenKnot k p m a b)
    (hS : p + 2 ≤ numSpans p m) (j : Fin (numBasis p m)) :
    (activeNodeIndices (wqNodes1D k p m) k p j.val).card ≤ 3 * p + 1 := by
  have hm := hk.two_mul_le; have hj_lt : j.val < m - p - 1 := by rw [← numBasis_def]; exact j.isLt
  have hE_pos : 1 ≤ min (numSpans p m) (j.val + 1) - (j.val - p) := by rw [numSpans_def]; omega
  rw [card_activeNodeIndices_wqNodes1D_span_eq hk j]
  have h := card_filter_wqNodeFinset1D_Ioo_sharp hk (j.val - p) hE_pos
  by_cases h0 : 0 ∈ Finset.Ico (j.val - p)
      ((j.val - p) + (min (numSpans p m) (j.val + 1) - (j.val - p)))
  · have hnotS : numSpans p m - 1 ∉ Finset.Ico (j.val - p) ((j.val - p) +
      (min (numSpans p m) (j.val + 1) - (j.val - p))) := by rw [Finset.mem_Ico] at h0 ⊢; omega
    rw [ite_eq_left h0, ite_eq_right hnotS] at h; omega
  · rw [ite_eq_right h0] at h; split_ifs at h <;> omega

/-! #### Smoothness and Unisolvence on `wqNodes1D` for `p = 1` and `p = 2` -/

private lemma uniformPt_mem_wqNodeFinset1D {e : ℕ} (he_lt : e < numSpans p m)
    (he_bd : e = 0 ∨ e = numSpans p m - 1) {r : ℕ} (hr : r < p + 1) :
    k (p + e) + (((r : ℝ) + 1) / ((p : ℝ) + 2)) * (k (p + e + 1) - k (p + e)) ∈
      wqNodeFinset1D k p m := by
  rw [wqNodeFinset1D_def]; exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨by simpa using he_bd, he_lt⟩,
      Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩⟩))
section SmoothnessHelpers
variable (hk : IsSimpleOpenKnot k p m a b) (j : Fin (numBasis p m))
  {c : localTrialFinset k p m j → ℝ}
  (hzero : ∀ q ∈ activeNodeIndices (wqNodes1D k p m) k p j.val,
    ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val (wqNodes1D k p m q) = 0)
include hzero
private lemma eval_eq_zero_on_wqNodeFinset_of_active {x : ℝ} (hx_wq : x ∈ wqNodeFinset1D k p m)
    (hx_ioo : x ∈ Set.Ioo (k j.val) (k (j.val + p + 1))) :
    ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val x = 0 := by
  have hx_range : x ∈ Set.range ((wqNodeFinset1D k p m).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx_wq
  obtain ⟨q, rfl⟩ := hx_range; exact hzero q (mem_activeNodeIndices.mpr hx_ioo)
include hk
private lemma eval_eq_zero_at_interior_breakpoint (e : ℕ) (he_lo : j.val - p < e)
    (he_hi : e < min (numSpans p m) (j.val + 1)) :
    ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val (k (p + e)) = 0 := by
  obtain ⟨hL, hR⟩ := span_endpoints_eq hk j; have he_S : e < numSpans p m := (lt_min_iff.mp he_hi).1
  have hbp : k (p + e) ∈ wqNodeFinset1D k p m := by
    rw [wqNodeFinset1D_def]; exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨e, Finset.mem_Ioo.mpr ⟨by omega, he_S⟩, rfl⟩)
  refine eval_eq_zero_on_wqNodeFinset_of_active j hzero hbp ⟨?_, ?_⟩
  · rw [← hL]; exact (hk.monotone (by omega : p + (j.val - p) ≤ p + (e - 1))).trans_lt
      (by simpa [show p + (e - 1) + 1 = p + e by omega] using
        hk.strictMono_span (by omega : e - 1 < numSpans p m))
  · rw [← hR]; exact (hk.strictMono_span he_S).trans_le
      (hk.monotone (by omega : p + e + 1 ≤ p + min (numSpans p m) (j.val + 1)))

private lemma exists_active_root_on_span (e : ℕ) (he_lo : j.val - p ≤ e)
    (he_hi : e < min (numSpans p m) (j.val + 1)) :
    ∃ x_in ∈ Set.Ioo (k (p + e)) (k (p + e + 1)), (localTrialPoly k p m j c e).eval x_in = 0 := by
  have he_lt : e < numSpans p m := (lt_min_iff.mp he_hi).1
  obtain ⟨x_in, hx_wq, hx_ioo⟩ :
      ∃ x ∈ wqNodeFinset1D k p m, x ∈ Set.Ioo (k (p + e)) (k (p + e + 1)) := by
    by_cases he_bd : e = 0 ∨ e = numSpans p m - 1
    · exact ⟨_, uniformPt_mem_wqNodeFinset1D he_lt he_bd (Nat.succ_pos p),
        uniformSpanPt_mem_Ioo (hk.strictMono_span he_lt) p (Nat.succ_pos p)⟩
    · have hlt := hk.strictMono_span he_lt
      refine ⟨(k (p + e) + k (p + e + 1)) / 2, ?_, by linarith, by linarith⟩
      rw [wqNodeFinset1D_def]; exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, rfl⟩))
  refine ⟨x_in, hx_ioo, ?_⟩; rw [localTrialPoly_eval hk.monotone j c e hx_ioo]
  exact eval_eq_zero_on_wqNodeFinset_of_active j hzero hx_wq
    (span_subset_support hk j he_lo he_hi hx_ioo)

private lemma poly_eq_zero_of_boundary_span {e : ℕ} (he_lo : j.val - p ≤ e)
    (he_hi : e < min (numSpans p m) (j.val + 1)) (he_bd : e = 0 ∨ e = numSpans p m - 1) :
    localTrialPoly k p m j c e = 0 := by
  have he_S : e < numSpans p m := (lt_min_iff.mp he_hi).1; have hspan := hk.strictMono_span he_S
  refine poly_eq_zero_of_eval_eq_zero_fin (natDegree_localTrialPoly_le j c e)
    (uniformSpanPt_injective hspan p) fun r ↦ ?_
  have hpt_in := uniformSpanPt_mem_Ioo hspan p r.isLt
  rw [localTrialPoly_eval hk.monotone j c e hpt_in]; exact eval_eq_zero_on_wqNodeFinset_of_active
    j hzero (uniformPt_mem_wqNodeFinset1D he_S he_bd r.isLt)
    (span_subset_support hk j he_lo he_hi hpt_in)

private lemma localTrialPoly_eq_zero_of_steps
    (hfwd : ∀ u, j.val - p ≤ u + 1 → u + 1 < min (numSpans p m) (j.val + 1) →
      localTrialPoly k p m j c u = 0 → localTrialPoly k p m j c (u + 1) = 0)
    (hbwd : ∀ u, j.val - p ≤ u → u + 1 < min (numSpans p m) (j.val + 1) →
      localTrialPoly k p m j c (u + 1) = 0 → localTrialPoly k p m j c u = 0)
    (hint : 0 < j.val - p → min (numSpans p m) (j.val + 1) < numSpans p m →
      ∀ e, j.val - p ≤ e → e < min (numSpans p m) (j.val + 1) → localTrialPoly k p m j c e = 0)
    {e : ℕ} (he_lo : j.val - p ≤ e) (he_hi : e < min (numSpans p m) (j.val + 1)) :
    localTrialPoly k p m j c e = 0 := by
  have hS := hk.numSpans_pos; by_cases hmin0 : j.val - p = 0
  · have hrec : ∀ u < min (numSpans p m) (j.val + 1), localTrialPoly k p m j c u = 0 := by
      intro u; induction u with
      | zero => exact fun hu ↦ poly_eq_zero_of_boundary_span hk j hzero (by omega) hu (Or.inl rfl)
      | succ u ih => exact fun hu ↦ hfwd u (by omega) hu (ih (by omega))
    exact hrec e he_hi
  · by_cases hmaxS : min (numSpans p m) (j.val + 1) = numSpans p m
    · have hrec : ∀ d ≤ numSpans p m - 1 - (j.val - p),
          localTrialPoly k p m j c (numSpans p m - 1 - d) = 0 := by intro d; induction d with
        | zero => exact fun _ ↦
            poly_eq_zero_of_boundary_span hk j hzero (by omega) (by omega) (Or.inr rfl)
        | succ d ih =>
          intro hd; have hu1 : numSpans p m - 1 - (d + 1) + 1 = numSpans p m - 1 - d := by omega
          exact hbwd _ (by omega) (by omega) (hu1 ▸ ih (by omega))
      exact (show numSpans p m - 1 - (numSpans p m - 1 - e) = e by omega) ▸
        hrec (numSpans p m - 1 - e) (by omega)
    · exact hint (by omega) (lt_of_le_of_ne (min_le_left _ _) hmaxS) e he_lo he_hi
end SmoothnessHelpers

private lemma basisPoly_zero_on_strict_span (hk : Monotone k) {s : ℕ} (hs : k s < k (s + 1))
    (I : ℕ) : basisPoly k (k s) (k (s + 1)) 0 I = if I = s then 1 else 0 := by
  rw [basisPoly_zero]; rcases lt_trichotomy I s with hlt | rfl | hgt
  · rw [ite_eq_right (by rintro ⟨_, h2⟩; linarith [hk (by omega : I + 1 ≤ s)]), ite_eq_right hlt.ne]
  · rw [ite_eq_left ⟨le_rfl, le_rfl⟩, ite_eq_left rfl]
  · rw [ite_eq_right (by rintro ⟨h1, _⟩; linarith [hk (by omega : s + 1 ≤ I)]),
      ite_eq_right hgt.ne']

private lemma basisPoly_one_on_strict_span (hk : Monotone k) {d : ℕ} (hs : k (d + 1) < k (d + 2)) :
    ∀ I, basisPoly k (k (d + 1)) (k (d + 2)) 1 I =
      if I = d then Polynomial.C (1 / (k (d + 2) - k (d + 1))) * (Polynomial.C (k (d + 2)) - X)
      else if I = d + 1 then
        Polynomial.C (1 / (k (d + 2) - k (d + 1))) * (X - Polynomial.C (k (d + 1)))
      else 0 := fun I ↦ by
  rw [basisPoly_succ, basisPoly_zero_on_strict_span hk hs I,
    basisPoly_zero_on_strict_span hk hs (I + 1)]
  rcases eq_or_ne d I with rfl | h1
  · rw [ite_eq_left rfl, ite_eq_right (by omega : d ≠ d + 1), mul_zero, ite_self, zero_add,
      ite_eq_left rfl, mul_one, ite_eq_right hs.ne']
  · rw [ite_eq_right h1.symm]; rcases eq_or_ne I (d + 1) with rfl | h2
    · rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, Nat.add_zero, ite_eq_right hs.ne',
        ite_eq_right (by omega : d + 2 ≠ d + 1), mul_zero, ite_self, add_zero]
    · rw [ite_eq_right h2, ite_eq_right h2, mul_zero, ite_self,
        ite_eq_right (by omega : I + 1 ≠ d + 1), mul_zero, ite_self, add_zero]

private lemma basisPoly_one_eval_simple_knot (hk : Monotone k) (d : ℕ)
    (hL : k (d + 1) < k (d + 2)) (hR : k (d + 2) < k (d + 3)) : ∀ I,
    (basisPoly k (k (d + 1)) (k (d + 2)) 1 I).eval (k (d + 2)) = basis k 1 I (k (d + 2)) ∧
      (basisPoly k (k (d + 2)) (k (d + 3)) 1 I).eval (k (d + 2)) = basis k 1 I (k (d + 2)) := by
  intro I; have hb0 (J : ℕ) : basis k 0 J (k (d + 2)) = if J = d + 2 then 1 else 0 := by
    rw [basis_zero_apply]; rcases lt_trichotomy J (d + 2) with hlt | rfl | hgt
    · rw [ite_eq_right (by rintro ⟨_, h2⟩; linarith [hk (by omega : J + 1 ≤ d + 2)]),
        ite_eq_right hlt.ne]
    · rw [ite_eq_left ⟨le_rfl, hR⟩, ite_eq_left rfl]
    · rw [ite_eq_right (by rintro ⟨h1, _⟩; linarith [hk (by omega : d + 3 ≤ J)]),
        ite_eq_right hgt.ne']
  have hb1 : basis k 1 I (k (d + 2)) = if I = d + 1 then 1 else 0 := by
    rw [basis_succ_apply, hb0 I, hb0 (I + 1)]; rcases eq_or_ne I (d + 1) with rfl | h1
    · rw [ite_eq_left rfl, ite_eq_right (by omega : d + 1 ≠ d + 2), mul_zero, ite_self, zero_add,
        ite_eq_left rfl, mul_one, ite_eq_right hR.ne']; exact div_self (sub_ne_zero.mpr hR.ne')
    · rw [ite_eq_right h1, ite_eq_right (by omega : I + 1 ≠ d + 2), mul_zero, ite_self, add_zero]
      rcases eq_or_ne I (d + 2) with rfl | h2 <;> [simp; rw [ite_eq_right h2, mul_zero, ite_self]]
  rw [hb1, basisPoly_one_on_strict_span hk hL I, basisPoly_one_on_strict_span hk hR I]
  rcases eq_or_ne d I with rfl | h0
  · rw [ite_eq_left rfl, ite_eq_right (by omega : d ≠ d + 1), ite_eq_right (by omega : d ≠ d + 1),
      ite_eq_right (by omega : d ≠ d + 2)]; simp
  · rw [ite_eq_right h0.symm]; rcases eq_or_ne I (d + 1) with rfl | h1
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      exact ⟨one_div_mul_cancel (sub_ne_zero.mpr hL.ne'),
        one_div_mul_cancel (sub_ne_zero.mpr hR.ne')⟩
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]; rcases eq_or_ne I (d + 2) with
        rfl | h2 <;> [simp; (rw [ite_eq_right h2, eval_zero]; exact ⟨rfl, rfl⟩)]

private lemma basisPoly_two_eval_simple_knot (hk : Monotone k) (d : ℕ)
    (hL : k (d + 2) < k (d + 3)) (hR : k (d + 3) < k (d + 4)) (I : ℕ) :
    (basisPoly k (k (d + 2)) (k (d + 3)) 2 I).eval (k (d + 3)) = basis k 2 I (k (d + 3)) ∧
      (basisPoly k (k (d + 3)) (k (d + 4)) 2 I).eval (k (d + 3)) = basis k 2 I (k (d + 3)) := by
  obtain ⟨heL1, heR1⟩ := basisPoly_one_eval_simple_knot hk (d + 1) hL hR I
  obtain ⟨heL2, heR2⟩ := basisPoly_one_eval_simple_knot hk (d + 1) hL hR (I + 1)
  refine ⟨?_, ?_⟩ <;> rw [basisPoly_succ, basis_succ_apply, eval_add] <;> congr 1
  · split_ifs <;> [simp; (simp only [eval_mul, eval_C, eval_sub, eval_X, heL1]; ring)]
  · split_ifs <;> [simp; (simp only [eval_mul, eval_C, eval_sub, eval_X, heL2]; ring)]
  · split_ifs <;> [simp; (simp only [eval_mul, eval_C, eval_sub, eval_X, heR1]; ring)]
  · split_ifs <;> [simp; (simp only [eval_mul, eval_C, eval_sub, eval_X, heR2]; ring)]

private lemma basisPoly_two_deriv_eval_simple_knot (hk : Monotone k) (d : ℕ)
    (hL : k (d + 2) < k (d + 3)) (hR : k (d + 3) < k (d + 4)) : ∀ I,
    (basisPoly k (k (d + 2)) (k (d + 3)) 2 I).derivative.eval (k (d + 3)) =
      (basisPoly k (k (d + 3)) (k (d + 4)) 2 I).derivative.eval (k (d + 3)) := fun I ↦ by
  rw [basisPoly_succ k (k (d + 2)) (k (d + 3)) 1 I, basisPoly_succ k (k (d + 3)) (k (d + 4)) 1 I,
    basisPoly_one_on_strict_span hk hL I, basisPoly_one_on_strict_span hk hL (I + 1),
    basisPoly_one_on_strict_span hk hR I, basisPoly_one_on_strict_span hk hR (I + 1)]
  have hd_km2 := sub_ne_zero.mpr (ne_of_gt ((hk (by omega : d + 1 ≤ d + 2)).trans_lt hL))
  have hd_L := sub_ne_zero.mpr hL.ne'; have hd_R := sub_ne_zero.mpr hR.ne'
  have hd_LR := sub_ne_zero.mpr (hL.trans hR).ne'
  have hd_kp2 := sub_ne_zero.mpr (ne_of_gt (hR.trans_le (hk (by omega : d + 4 ≤ d + 5))))
  rcases eq_or_ne d I with rfl | h0
  · split_ifs <;> first | omega | simp [derivative_mul]
  · rcases eq_or_ne I (d + 1) with rfl | h1
    · rw [ite_eq_left rfl, ite_eq_right (sub_ne_zero.mp hd_km2),
        ite_eq_right (by omega : d + 2 ≠ d + 1), ite_eq_left rfl, ite_eq_right (hL.trans hR).ne',
        ite_eq_right (by omega : d + 1 ≠ d + 2), ite_eq_right (by omega : d + 1 ≠ d + 3), mul_zero,
        ite_self, zero_add, ite_eq_left rfl, ite_eq_right (hL.trans hR).ne']
      simp only [derivative_add, derivative_mul, derivative_sub, derivative_C, derivative_X,
        eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_zero]; field_simp; ring
    · rcases eq_or_ne I (d + 2) with rfl | h2
      · rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right (hL.trans hR).ne',
          ite_eq_right (by omega : d + 3 ≠ d + 1), ite_eq_right (by omega : d + 3 ≠ d + 2),
          mul_zero, ite_self, add_zero, ite_eq_left rfl, ite_eq_right (hL.trans hR).ne',
          ite_eq_right (by omega : d + 3 ≠ d + 2), ite_eq_left rfl,
          ite_eq_right (sub_ne_zero.mp hd_kp2)]
        simp only [derivative_add, derivative_mul, derivative_sub, derivative_C, derivative_X,
          eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_zero]; field_simp; ring
      · rcases eq_or_ne I (d + 3) with rfl | h3
        · split_ifs <;> first | omega | simp [derivative_mul]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega : I + 1 ≠ d + 1),
            ite_eq_right (by omega : I + 1 ≠ d + 2), ite_eq_right h2, ite_eq_right h3,
            ite_eq_right (by omega : I + 1 ≠ d + 2), ite_eq_right (by omega : I + 1 ≠ d + 3)]

private lemma localTrialPoly_eval_of_eq (j : Fin (numBasis p m))
    (c : localTrialFinset k p m j → ℝ) (e : ℕ) {z : ℝ}
    (h : ∀ I, (basisPoly k (k (p + e)) (k (p + e + 1)) p I).eval z = basis k p I z) :
    (localTrialPoly k p m j c e).eval z =
      ∑ t : localTrialFinset k p m j, c t * basis k p t.1.val z := by
  dsimp only [localTrialPoly]; rw [eval_finsetSum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [eval_mul, eval_C, h]

private lemma poly_eq_zero_of_two_roots {P : ℝ[X]} (hdeg : P.natDegree ≤ 1)
    {z w : ℝ} (hne : w ≠ z) (hz : P.eval z = 0) (hw : P.eval w = 0) : P = 0 :=
  poly_eq_zero_of_eval_eq_zero_fin (pts := ![z, w]) hdeg
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [hne.symm])
    (fun r ↦ by fin_cases r <;> simpa)

private lemma poly_eq_zero_of_three_roots {P : ℝ[X]} (hdeg : P.natDegree ≤ 2) {z₁ z₂ z₃ : ℝ}
    (h12 : z₁ < z₂) (h23 : z₂ < z₃) (hz1 : P.eval z₁ = 0) (hz2 : P.eval z₂ = 0)
    (hz3 : P.eval z₃ = 0) : P = 0 := poly_eq_zero_of_eval_eq_zero_fin (pts := ![z₁, z₂, z₃]) hdeg
  (StrictMono.injective fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
  (fun r ↦ by fin_cases r <;> simpa)

private lemma poly_eq_zero_of_double_root_and_root {P : ℝ[X]} (hdeg : P.natDegree ≤ 2) {z w : ℝ}
    (hne : w ≠ z) (hz : P.eval z = 0) (hdz : P.derivative.eval z = 0) (hw : P.eval w = 0) :
    P = 0 := by
  obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hQz : Q.eval z = 0 := by simpa [derivative_mul] using hdz
  by_cases hQ : Q = 0 <;> [simp [hQ]; skip]; have hQ_deg : Q.natDegree ≤ 1 := by
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ
    rw [Polynomial.natDegree_X_sub_C] at this; omega
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hw; rw [poly_eq_zero_of_two_roots hQ_deg hne
    hQz ((mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr hne)), mul_zero]

/-- Unconditional local unisolvence of `wqNodes1D k 1 m` for linear B-splines (`p = 1`). -/
theorem isLocallyUnisolventNodes_wqNodes1D_one (hk : IsSimpleOpenKnot k 1 m a b) :
    IsLocallyUnisolventNodes k 1 m (wqNodes1D k 1 m) := by
  intro j c hzero; refine eq_zero_of_vanish_on_active_spans hk j c fun e he_lo he_hi x hx ↦ ?_
  have hlink (u : ℕ) (huS : u + 1 < numSpans 1 m) :
      (localTrialPoly k 1 m j c u).eval (k (1 + u + 1)) =
          ∑ t : localTrialFinset k 1 m j, c t * basis k 1 t.1.val (k (1 + u + 1)) ∧
        (localTrialPoly k 1 m j c (u + 1)).eval (k (1 + u + 1)) =
          ∑ t : localTrialFinset k 1 m j, c t * basis k 1 t.1.val (k (1 + u + 1)) := by
    have hL : k (u + 1) < k (u + 2) := by
      convert hk.strictMono_span (by omega : u < numSpans 1 m) using 2 <;> omega
    have hR : k (u + 2) < k (u + 3) := by convert hk.strictMono_span huS using 2 <;> omega
    have h1 := basisPoly_one_eval_simple_knot hk.monotone u hL hR
    exact ⟨localTrialPoly_eval_of_eq j c u fun I ↦ by
        simpa [show 1 + u + 1 = u + 2 by omega, show 1 + u = u + 1 by omega] using (h1 I).1,
      localTrialPoly_eval_of_eq j c (u + 1) fun I ↦ by
        simpa [show 1 + (u + 1) + 1 = u + 3 by omega, show 1 + (u + 1) = u + 2 by omega,
          show 1 + u + 1 = u + 2 by omega] using (h1 I).2⟩
  have hP0 := localTrialPoly_eq_zero_of_steps hk j hzero (fun u hu_lo hu_hi hprev ↦ by
      obtain ⟨hL_eq, hR_eq⟩ := hlink u ((lt_min_iff.mp hu_hi).1)
      obtain ⟨x_in, hx_ioo, hx_zero⟩ := exists_active_root_on_span hk j hzero (u + 1) hu_lo hu_hi
      exact poly_eq_zero_of_two_roots (natDegree_localTrialPoly_le j c (u + 1))
        (by rw [show 1 + (u + 1) = 1 + u + 1 by omega] at hx_ioo; exact hx_ioo.1.ne')
        (by rw [hR_eq, ← hL_eq, hprev, eval_zero]) hx_zero) (fun u hu_lo hu_hi hnext ↦ by
      obtain ⟨hL_eq, hR_eq⟩ := hlink u ((lt_min_iff.mp hu_hi).1)
      obtain ⟨x_in, hx_ioo, hx_zero⟩ := exists_active_root_on_span hk j hzero u hu_lo (by omega)
      exact poly_eq_zero_of_two_roots (natDegree_localTrialPoly_le j c u) hx_ioo.2.ne
        (by rw [hL_eq, ← hR_eq, hnext, eval_zero]) hx_zero)
    (fun hmin_pos hmax_lt u hu_lo hu_hi ↦ by
      have hg_bp := eval_eq_zero_at_interior_breakpoint hk j hzero j.val (by omega) (by omega)
      obtain ⟨hL_eq, hR_eq⟩ := hlink (j.val - 1) (by omega)
      have hidx1 : 1 + (j.val - 1) + 1 = 1 + j.val := by omega
      rw [hidx1] at hL_eq hR_eq; rw [show j.val - 1 + 1 = j.val by omega] at hR_eq
      obtain ⟨x_in, hx_ioo, hx_zero⟩ := exists_active_root_on_span hk j hzero u hu_lo hu_hi
      rcases (by omega : u = j.val - 1 ∨ u = j.val) with rfl | rfl
      · exact poly_eq_zero_of_two_roots (natDegree_localTrialPoly_le j c (j.val - 1))
          (by rw [hidx1] at hx_ioo; exact hx_ioo.2.ne) (by rw [hL_eq, hg_bp]) hx_zero
      · exact poly_eq_zero_of_two_roots (natDegree_localTrialPoly_le j c j.val)
          hx_ioo.1.ne' (by rw [hR_eq, hg_bp]) hx_zero) he_lo he_hi
  rw [← localTrialPoly_eval hk.monotone j c e hx, hP0, eval_zero]

/-- Midpoint-endpoint-boundary univariate WQ rule for linear B-splines (`p = 1`). -/
@[expose] noncomputable def midpointEndpointWQRuleOne (hk : IsSimpleOpenKnot k 1 m a b) :
    UnivariateWQRule k 1 m a b :=
  mkUnivariateWQRule hk (fun q ↦ Set.Ioo_subset_Icc_self (wqNodes1D_mem_Ioo hk q))
    (isLocallyUnisolventNodes_wqNodes1D_one hk)

theorem midpointEndpointWQRuleOne_def (hk : IsSimpleOpenKnot k 1 m a b) :
    midpointEndpointWQRuleOne hk = mkUnivariateWQRule hk
      (fun q ↦ Set.Ioo_subset_Icc_self (wqNodes1D_mem_Ioo hk q))
      (isLocallyUnisolventNodes_wqNodes1D_one hk) := rfl

@[simp, grind =] theorem midpointEndpointWQRuleOne_pts (hk : IsSimpleOpenKnot k 1 m a b) :
    (midpointEndpointWQRuleOne hk).pts = wqNodes1D k 1 m := rfl

/-- Unconditional local unisolvence of `wqNodes1D k 2 m` for quadratic B-splines (`p = 2`). -/
theorem isLocallyUnisolventNodes_wqNodes1D_two (hk : IsSimpleOpenKnot k 2 m a b) :
    IsLocallyUnisolventNodes k 2 m (wqNodes1D k 2 m) := by
  intro j c hzero; refine eq_zero_of_vanish_on_active_spans hk j c fun e he_lo he_hi x hx ↦ ?_
  have hlink (u : ℕ) (huS : u + 1 < numSpans 2 m) :
      (localTrialPoly k 2 m j c u).eval (k (2 + u + 1)) =
          ∑ t : localTrialFinset k 2 m j, c t * basis k 2 t.1.val (k (2 + u + 1)) ∧
        (localTrialPoly k 2 m j c (u + 1)).eval (k (2 + u + 1)) =
          ∑ t : localTrialFinset k 2 m j, c t * basis k 2 t.1.val (k (2 + u + 1)) ∧
        (localTrialPoly k 2 m j c u).derivative.eval (k (2 + u + 1)) =
          (localTrialPoly k 2 m j c (u + 1)).derivative.eval (k (2 + u + 1)) := by
    have hL : k (u + 2) < k (u + 3) := by
      convert hk.strictMono_span (by omega : u < numSpans 2 m) using 2 <;> omega
    have hR : k (u + 3) < k (u + 4) := by convert hk.strictMono_span huS using 2 <;> omega
    have h2v := basisPoly_two_eval_simple_knot hk.monotone u hL hR
    have h2d := basisPoly_two_deriv_eval_simple_knot hk.monotone u hL hR
    refine ⟨localTrialPoly_eval_of_eq j c u fun I ↦ by
        simpa [show 2 + u + 1 = u + 3 by omega, show 2 + u = u + 2 by omega] using (h2v I).1,
      localTrialPoly_eval_of_eq j c (u + 1) fun I ↦ by
        simpa [show 2 + (u + 1) + 1 = u + 4 by omega, show 2 + (u + 1) = u + 3 by omega,
          show 2 + u + 1 = u + 3 by omega] using (h2v I).2, ?_⟩; dsimp only [localTrialPoly]
    simp only [map_sum, Polynomial.derivative_C_mul, eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [show 2 + u + 1 = u + 3 by omega, show 2 + u = u + 2 by omega,
        show 2 + (u + 1) + 1 = u + 4 by omega, show 2 + (u + 1) = u + 3 by omega, h2d t.1.val]
  have hstep_fwd {u : ℕ} (hu_lo : j.val - 2 ≤ u + 1)
      (hu_hi : u + 1 < min (numSpans 2 m) (j.val + 1))
      (hprev : localTrialPoly k 2 m j c u = 0) : localTrialPoly k 2 m j c (u + 1) = 0 := by
    obtain ⟨hL_eq, hR_eq, hD_eq⟩ := hlink u ((lt_min_iff.mp hu_hi).1)
    obtain ⟨x_in, hx_ioo, hx_zero⟩ := exists_active_root_on_span hk j hzero (u + 1) hu_lo hu_hi
    exact poly_eq_zero_of_double_root_and_root (z := k (2 + u + 1)) (w := x_in)
      (natDegree_localTrialPoly_le j c (u + 1))
      (by rw [show 2 + (u + 1) = 2 + u + 1 by omega] at hx_ioo; exact hx_ioo.1.ne')
      (by rw [hR_eq, ← hL_eq, hprev, eval_zero])
      (by rw [← hD_eq, hprev, Polynomial.derivative_zero, eval_zero]) hx_zero
  have hstep_bwd {u : ℕ} (hu_lo : j.val - 2 ≤ u) (hu_hi : u + 1 < min (numSpans 2 m) (j.val + 1))
      (hnext : localTrialPoly k 2 m j c (u + 1) = 0) : localTrialPoly k 2 m j c u = 0 := by
    obtain ⟨hL_eq, hR_eq, hD_eq⟩ := hlink u ((lt_min_iff.mp hu_hi).1)
    obtain ⟨x_in, hx_ioo, hx_zero⟩ := exists_active_root_on_span hk j hzero u hu_lo (by omega)
    exact poly_eq_zero_of_double_root_and_root (z := k (2 + u + 1)) (w := x_in)
      (natDegree_localTrialPoly_le j c u) hx_ioo.2.ne (by rw [hL_eq, ← hR_eq, hnext, eval_zero])
      (by rw [hD_eq, hnext, Polynomial.derivative_zero, eval_zero]) hx_zero
  have hP0 := localTrialPoly_eq_zero_of_steps hk j hzero (fun _ ↦ hstep_fwd) (fun _ ↦ hstep_bwd)
    (fun hmin_pos hmax_lt u hu_lo hu_hi ↦ by
      let e₀ := j.val - 2
      have hg_z1 := eval_eq_zero_at_interior_breakpoint hk j hzero (e₀ + 1) (by omega) (by omega)
      have hg_z2 := eval_eq_zero_at_interior_breakpoint hk j hzero (e₀ + 2) (by omega) (by omega)
      obtain ⟨_, hR_z1, _⟩ := hlink e₀ (by omega); obtain ⟨hL_z2, _, _⟩ := hlink (e₀ + 1) (by omega)
      obtain ⟨x_mid, hx_ioo, hx_zero⟩ :=
        exists_active_root_on_span hk j hzero (e₀ + 1) (by omega) (by omega)
      have hmid_poly : localTrialPoly k 2 m j c (e₀ + 1) = 0 :=
        poly_eq_zero_of_three_roots (z₁ := k (2 + e₀ + 1)) (z₂ := x_mid)
          (z₃ := k (2 + (e₀ + 1) + 1)) (natDegree_localTrialPoly_le j c (e₀ + 1))
          (by simpa only [Nat.add_assoc] using hx_ioo.1) hx_ioo.2
          (by rw [hR_z1, show 2 + e₀ + 1 = 2 + (e₀ + 1) by omega, hg_z1]) hx_zero
          (by rw [hL_z2, show 2 + (e₀ + 1) + 1 = 2 + (e₀ + 2) by omega, hg_z2])
      rcases (by omega : u = e₀ ∨ u = e₀ + 1 ∨ u = e₀ + 2) with rfl | rfl | rfl
      · exact hstep_bwd (by omega) (by omega) hmid_poly
      · exact hmid_poly
      · exact hstep_fwd (by omega) (by omega) hmid_poly) he_lo he_hi
  rw [← localTrialPoly_eval hk.monotone j c e hx, hP0, eval_zero]

/-- Midpoint-endpoint-boundary univariate WQ rule for quadratic B-splines (`p = 2`). -/
@[expose] noncomputable def midpointEndpointWQRuleTwo (hk : IsSimpleOpenKnot k 2 m a b) :
    UnivariateWQRule k 2 m a b :=
  mkUnivariateWQRule hk (fun q ↦ Set.Ioo_subset_Icc_self (wqNodes1D_mem_Ioo hk q))
    (isLocallyUnisolventNodes_wqNodes1D_two hk)

theorem midpointEndpointWQRuleTwo_def (hk : IsSimpleOpenKnot k 2 m a b) :
    midpointEndpointWQRuleTwo hk = mkUnivariateWQRule hk (fun q ↦ Set.Ioo_subset_Icc_self
      (wqNodes1D_mem_Ioo hk q)) (isLocallyUnisolventNodes_wqNodes1D_two hk) := rfl

@[simp, grind =] theorem midpointEndpointWQRuleTwo_pts (hk : IsSimpleOpenKnot k 2 m a b) :
    (midpointEndpointWQRuleTwo hk).pts = wqNodes1D k 2 m := rfl
end MidpointEndpointGrid
/-! ### 5. Multivariate Fubini Tensorization and Witnesses -/
section MultivariateWQ
variable {d : ℕ} {k : Fin d → ℕ → ℝ} {p : ℕ} {m : Fin d → ℕ} {a b : Fin d → ℝ}
private lemma integral_openBox_prod_coords (hab : ∀ c : Fin d, a c ≤ b c) (f : Fin d → ℝ → ℝ) :
    ∫ x in openBox a b, (∏ c : Fin d, f c (x c)) = ∏ c : Fin d, ∫ t in a c..b c, f c t := by
  have hind : (openBox a b).indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ c, f c (x c)) =
      (fun y : Fin d → ℝ ↦ ∏ c, (Set.Ioo (a c) (b c)).indicator (f c) (y c)) ∘ WithLp.ofLp := by
    ext x; by_cases hx : x ∈ openBox a b
    · rw [Set.indicator_of_mem hx, Function.comp_apply]
      exact Finset.prod_congr rfl fun c _ ↦ (Set.indicator_of_mem (hx c) _).symm
    · rw [Set.indicator_of_notMem hx, Function.comp_apply]; obtain ⟨c, hc⟩ := not_forall.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ c)
        (Set.indicator_of_notMem (s := Set.Ioo (a c) (b c)) hc (f c))).symm
  rw [← integral_indicator (measurableSet_openBox a b), hind]
  have hcomp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (g := fun y : Fin d → ℝ ↦ ∏ c, (Set.Ioo (a c) (b c)).indicator (f c) (y c))
  change ∫ x, (fun y : Fin d → ℝ ↦ ∏ c, (Set.Ioo (a c) (b c)).indicator (f c) (y c))
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) = _
  rw [hcomp, integral_fintype_prod_volume_eq_prod]; exact Finset.prod_congr rfl fun c _ ↦ by
    rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (hab c),
      setIntegral_congr_set Ioo_ae_eq_Ioc]
variable (W : ∀ c : Fin d, UnivariateWQRule (k c) p (m c) (a c) (b c))
/-- Multi-index type `∀ c : Fin d, Fin (W c).numPts` for tensor-product WQ points. -/
abbrev TensorWQPtIndex : Type := ∀ c : Fin d, Fin (W c).numPts

/-- Tensor-product quadrature point `q ↦ ((W c).pts (q c))_{c}` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def tensorWQPt (q : TensorWQPtIndex W) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun c ↦ (W c).pts (q c)

theorem tensorWQPt_def (q : TensorWQPtIndex W) :
    tensorWQPt W q = WithLp.toLp 2 (fun c ↦ (W c).pts (q c)) := rfl

@[simp, grind =] theorem tensorWQPt_apply (q : TensorWQPtIndex W) (c : Fin d) :
    tensorWQPt W q c = (W c).pts (q c) := rfl

/-- Tensor-product quadrature weight `∏ c, (W c).weight (s c) (q c)`. -/
@[expose] noncomputable def tensorWQWeight (s : TensorIndex (fun _ ↦ p) m)
    (q : TensorWQPtIndex W) : ℝ :=
  ∏ c : Fin d, (W c).weight (s c) (q c)

@[simp, grind =] theorem tensorWQWeight_apply (s : TensorIndex (fun _ ↦ p) m)
    (q : TensorWQPtIndex W) : tensorWQWeight W s q = ∏ c : Fin d, (W c).weight (s c) (q c) := rfl

/-- Multivariate WQ functional `∑ q, tensorWQWeight W s q * v (tensorWQPt W q)`. -/
@[expose] noncomputable def tensorWQEval (s : TensorIndex (fun _ ↦ p) m)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ := ∑ q : TensorWQPtIndex W, tensorWQWeight W s q * v (tensorWQPt W q)

@[simp, grind =] theorem tensorWQEval_apply (s : TensorIndex (fun _ ↦ p) m)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    tensorWQEval W s v = ∑ q : TensorWQPtIndex W, tensorWQWeight W s q * v (tensorWQPt W q) := rfl

/-- Vanishing of `tensorWQWeight W s q` outside `openBox (fun c ↦ k c (s c)) (fun c ↦ k c (s c +
  p + 1))`. -/
theorem tensorWQWeight_eq_zero_of_notMem_openBox (s : TensorIndex (fun _ ↦ p) m)
    (q : TensorWQPtIndex W) (hnot : tensorWQPt W q ∉
      openBox (fun c ↦ k c (s c).val) (fun c ↦ k c ((s c).val + p + 1))) :
    tensorWQWeight W s q = 0 := by
  rw [mem_openBox] at hnot; obtain ⟨c, hc⟩ := not_forall.mp hnot; rw [tensorWQWeight_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ c) ((W c).weight_eq_zero_of_notMem (s c) (q c) hc)

/-- Exact multivariate integration of tensor-product B-spline mass-matrix entries by `tensorWQEval`
  via Fubini factorization. -/
theorem tensorWQEval_tensorBasisOn_eq_integral (s t : TensorIndex (fun _ ↦ p) m)
    (hab : ∀ c, a c ≤ b c) : tensorWQEval W s (tensorBasisOn k (fun _ ↦ p) fun c ↦ (t c).val) =
      ∫ x in openBox a b, tensorBasisOn k (fun _ ↦ p) (fun c ↦ (s c).val) x *
        tensorBasisOn k (fun _ ↦ p) (fun c ↦ (t c).val) x := by
  calc tensorWQEval W s (tensorBasisOn k (fun _ ↦ p) (fun c ↦ (t c).val))
      = ∑ q : TensorWQPtIndex W, ∏ c : Fin d, ((W c).weight (s c) (q c) *
          basis (k c) p (t c).val ((W c).pts (q c))) := by
        rw [tensorWQEval_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [tensorWQWeight_apply, tensorBasisOn_apply, ← Finset.prod_mul_distrib]; rfl
    _ = ∏ c : Fin d, ∑ qc : Fin (W c).numPts, (W c).weight (s c) qc *
          basis (k c) p (t c).val ((W c).pts qc) := (Fintype.prod_sum fun (c : Fin d)
            (qc : Fin (W c).numPts) ↦ (W c).weight (s c) qc *
            basis (k c) p (t c).val ((W c).pts qc)).symm
    _ = ∏ c : Fin d, ∫ u in a c..b c, basis (k c) p (s c).val u * basis (k c) p (t c).val u :=
        Finset.prod_congr rfl fun c _ ↦ (W c).exact_basis_mul (s c) (t c)
    _ = ∫ x in openBox a b, ∏ c : Fin d,
          (basis (k c) p (s c).val (x c) * basis (k c) p (t c).val (x c)) :=
        (integral_openBox_prod_coords hab _).symm
    _ = _ := setIntegral_congr_fun (measurableSet_openBox a b) fun x _ ↦ by
        rw [tensorBasisOn_apply, tensorBasisOn_apply, Finset.prod_mul_distrib]
end MultivariateWQ
/-- Concrete four-span (`m = 9, p = 2`) quadratic midpoint-endpoint WQ witness on `[0, 1]` and
  its bivariate (`d = 2`) tensorization. -/
private theorem exists_quadratic_midpointEndpointWQ_witness :
    let k1 : ℕ → ℝ := bisectKnot (clampedUniformKnot 3 2 0 1) 2 7
    ∃ (hk : IsSimpleOpenKnot k1 2 9 0 1), let W := midpointEndpointWQRuleTwo hk
      (∀ j : Fin (numBasis 2 9), (W.activePtIndices k1 2 j.val).card ≤ 7) ∧
      (∀ s t : TensorIndex (fun _ : Fin 2 ↦ 2) (fun _ ↦ 9), tensorWQEval (fun _ : Fin 2 ↦ W) s
        (tensorBasisOn (fun _ ↦ k1) (fun _ ↦ 2) (fun c ↦ (t c).val)) =
          ∫ x in openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1),
            tensorBasisOn (fun _ ↦ k1) (fun _ ↦ 2) (fun c ↦ (s c).val) x *
              tensorBasisOn (fun _ ↦ k1) (fun _ ↦ 2) (fun c ↦ (t c).val) x) := by
  intro k1; obtain ⟨_, hk, _⟩ := exists_quadratic_dyadic_refinement_witness
  refine ⟨hk, fun j ↦ ?_,
    fun s t ↦ tensorWQEval_tensorBasisOn_eq_integral _ s t fun _ ↦ zero_le_one⟩
  change (activeNodeIndices (midpointEndpointWQRuleTwo hk).pts k1 2 j.val).card ≤ 7
  rw [midpointEndpointWQRuleTwo_pts]; exact card_activeNodeIndices_wqNodes1D_le_of_le_numSpans
    hk (by rw [numSpans_def]) j

/-- Negative benchmark witness: a single interior quadrature point in `(0, 1)` fails
  `IsLocallyUnisolventNodes` on a four-span quadratic B-spline space (`p = 2, m = 9`). -/
theorem exists_not_isLocallyUnisolventNodes :
    ∃ (k : ℕ → ℝ) (m : ℕ) (pts : Fin 1 → ℝ), IsSimpleOpenKnot k 2 m 0 1 ∧
      (∀ q, pts q ∈ Set.Ioo 0 1) ∧ ¬ IsLocallyUnisolventNodes k 2 m pts := by
  obtain ⟨_, hk, _, _, hk4, _, _⟩ := exists_quadratic_dyadic_refinement_witness
  refine ⟨_, 9, fun _ ↦ 1 / 8, hk, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun huni ↦ ?_⟩
  let j4 : Fin (numBasis 2 9) := ⟨4, by rw [numBasis_def]; decide⟩
  have hc := congr_fun (huni j4 (fun _ ↦ 1) fun q hq ↦ by
    have hmem := (mem_activeNodeIndices.mp hq).1; simp only [j4, hk4] at hmem; norm_num at hmem)
    ⟨j4, self_mem_localTrialFinset hk j4⟩; norm_num at hc
end PaperLib.BSpline

