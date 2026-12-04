module

public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vector Cross-Moments, $C^1$-Quadratic Expectations, and Lyapunov–Itô Equations

This module completes the linear Itô stochastic differential equation pillar in
`PaperLib.Probability.LinearQuadraticGaussian` by establishing:

1. **Cross-orthogonality on subsingleton noise index types and `vecCrossMoment`**:
   `ProbabilityTheory.isCrossOrthogonalBrownian_of_subsingleton` (showing single-channel and empty
   driving families automatically satisfy `IsCrossOrthogonalBrownian`) and the raw vector
   cross-moment matrix `ProbabilityTheory.vecCrossMoment` on `EuclideanSpace ℝ n`, together with its
   symmetry, positive semidefiniteness, trace, quadratic-form, and linear-equivariance API.
2. **Cross-moment and $C^1$-matrix quadratic expectation identities
   (`IsVectorMultiItoProcess.vecCrossMoment_sub_eq`,
   `IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_hasDerivWithinAt`)**:
   Entrywise and matrix-level second-moment integral equations, path continuity of
   `t ↦ vecCrossMoment P (X t) (Z t)`, and the general time-varying $C^1$-matrix quadratic formula
   $$\mathbb{E}\bigl[x(T)^\top Q(T) x(T)\bigr] - \mathbb{E}\bigl[\xi_0^\top Q(0) \xi_0\bigr]
     = \int_0^T \mathbb{E}\!\left[x(s)^\top \dot{Q}(s) x(s) + 2\,x(s)^\top Q(s) a(s)
       + \sum_{j \in \iota} b^{(j)}(s)^\top Q(s) b^{(j)}(s)\right] ds$$
   together with its constant symmetric matrix specialization
   `IsVectorMultiItoProcess.integral_quadForm_const_sub_eq` and product-measure form
   `IsVectorMultiItoProcess.integral_quadForm_const_sub_eq_prod`.
3. **Homogeneous Lyapunov–Itô integral equation and autonomous ODE
   (`IsLinearItoSDESolution.vecCrossMoment_homog_eq`,
   `IsLinearItoSDESolution.hasDerivWithinAt_vecCrossMoment_homog_const_apply`)**:
   For homogeneous linear multi-Brownian Itô SDEs
   $dx_t = A(t) x_t\,dt + \sum_{j \in \iota} C_j(t) x_t\,dW^{(j)}_t$, proves the raw second-moment
   integral equation
   $$P(t) = \mathbb{E}[\xi_0 \xi_0^\top]
     + \int_0^t \Bigl(A(s) P(s) + P(s) A(s)^\top
       + \sum_{j \in \iota} C_j(s) P(s) C_j(s)^\top\Bigr)\,ds,$$
   and in the autonomous case $A(s) \equiv A_0$, $C_j(s) \equiv C_{0,j}$ establishes
   $C^1([0, \infty))$ regularity and right-sided / interior derivatives
   $\dot{P}(t) = A_0 P(t) + P(t) A_0^\top + \sum_{j \in \iota} C_{0,j} P(t) C_{0,j}^\top$.
4. **Domain-authentic positive and sharpness witnesses**:
   A coupled $2 \times 2$ autonomous SDE on `MultiWienerSpace (Fin 2)` with active off-diagonal
   Itô noise transfer (`exists_linearItoSDE_lyapunov_ode_fin_two`) and a duplicate-channel
   counterexample on `MultiWienerSpace (Fin 1)` proving sharpness of `IsCrossOrthogonalBrownian`
   (`exists_not_lyapunov_ito_without_crossOrthogonal`).

## Main declarations

- `ProbabilityTheory.isCrossOrthogonalBrownian_of_subsingleton`
- `ProbabilityTheory.vecCrossMoment`, `ProbabilityTheory.vecCrossMoment_def`,
  `ProbabilityTheory.vecCrossMoment_apply`, `ProbabilityTheory.vecCrossMoment_eq_vecSecondMoment`,
  `ProbabilityTheory.isSymm_vecCrossMoment_self`,
  `ProbabilityTheory.posSemidef_vecCrossMoment_self`,
  `ProbabilityTheory.trace_vecCrossMoment_self`,
  `ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecCrossMoment`,
  `ProbabilityTheory.vecCrossMoment_mulVec`, `ProbabilityTheory.vecCrossMoment_congr_ae`
- `ProbabilityTheory.IsVectorMultiItoProcess.vecCrossMoment_sub_apply_raw`,
  `ProbabilityTheory.IsVectorMultiItoProcess.vecCrossMoment_sub_apply`,
  `ProbabilityTheory.IsVectorMultiItoProcess.vecCrossMoment_sub_eq`,
  `ProbabilityTheory.IsVectorMultiItoProcess.continuous_vecCrossMoment`
- `ProbabilityTheory.IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_hasDerivWithinAt`,
  `ProbabilityTheory.IsVectorMultiItoProcess.integral_quadForm_const_sub_eq`,
  `ProbabilityTheory.IsVectorMultiItoProcess.integral_quadForm_const_sub_eq_prod`
- `ProbabilityTheory.IsLinearItoSDESolution.vecCrossMoment_homog_apply`,
  `ProbabilityTheory.IsLinearItoSDESolution.vecCrossMoment_homog_eq`,
  `ProbabilityTheory.IsLinearItoSDESolution.hasDerivWithinAt_vecCrossMoment_homog_const_apply`,
  `ProbabilityTheory.IsLinearItoSDESolution.hasDerivAt_vecCrossMoment_homog_const_apply`,
  `ProbabilityTheory.IsLinearItoSDESolution.contDiffOn_vecCrossMoment_homog_const_apply`
- `ProbabilityTheory.exists_linearItoSDE_lyapunov_ode_fin_two`,
  `ProbabilityTheory.exists_not_lyapunov_ito_without_crossOrthogonal`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ### 1. Subsingleton Cross-Orthogonality and `vecCrossMoment` API -/

section CrossMomentAPI

variable {Ω n m n' m' ι : Type*}

/-- Any Brownian family indexed by a subsingleton type (`Unit`, `Fin 1`, `Empty`) is vacuously
pairwise cross-orthogonal. -/
theorem isCrossOrthogonalBrownian_of_subsingleton [Subsingleton ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P} :
    IsCrossOrthogonalBrownian ℱ W P hW :=
  isCrossOrthogonalBrownian_iff.mpr fun j₁ j₂ hne ↦ False.elim (hne (Subsingleton.elim j₁ j₂))

section WithMeasurableSpace

variable [MeasurableSpace Ω]

/-- Raw cross-moment matrix $\mathbb{E}_P[X Z^\top]_{i,k} = \int_\Omega X_i(\omega) Z_k(\omega)\,dP$
for `EuclideanSpace`-valued random vectors `X` and `Z`. -/
def vecCrossMoment (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m) :
    Matrix n m ℝ :=
  fun i k ↦ ∫ ω, (X ω).ofLp i * (Z ω).ofLp k ∂P

/-- Definitional unfolding of `vecCrossMoment P X Z`. -/
theorem vecCrossMoment_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) :
    vecCrossMoment P X Z = fun i k ↦ ∫ ω, (X ω).ofLp i * (Z ω).ofLp k ∂P := rfl

/-- Entry `(i, k)` of `vecCrossMoment P X Z`. -/
@[simp, grind =]
theorem vecCrossMoment_apply (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (i : n) (k : m) :
    vecCrossMoment P X Z i k = ∫ ω, (X ω).ofLp i * (Z ω).ofLp k ∂P := rfl

/-- Self cross-moment coincides with `vecSecondMoment` on the underlying coordinate map. -/
theorem vecCrossMoment_eq_vecSecondMoment (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    vecCrossMoment P X X = vecSecondMoment P (fun ω ↦ (X ω).ofLp) := rfl

/-- Left zero law for `vecCrossMoment`. -/
@[simp]
theorem vecCrossMoment_zero_left (P : Measure Ω) (Z : Ω → EuclideanSpace ℝ m) :
    vecCrossMoment P (0 : Ω → EuclideanSpace ℝ n) Z = 0 := by
  ext i k; simp [vecCrossMoment_apply]

/-- Right zero law for `vecCrossMoment`. -/
@[simp]
theorem vecCrossMoment_zero_right (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    vecCrossMoment P X (0 : Ω → EuclideanSpace ℝ m) = 0 := by
  ext i k; simp [vecCrossMoment_apply]

/-- On a probability space, `vecCrossMoment` of deterministic vectors `x, z` equals
`Matrix.vecMulVec x.ofLp z.ofLp`. -/
@[simp]
theorem vecCrossMoment_const (P : Measure Ω) [IsProbabilityMeasure P]
    (x : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ m) :
    vecCrossMoment P (fun _ ↦ x) (fun _ ↦ z) = Matrix.vecMulVec x.ofLp z.ofLp := by
  ext i k; simp [vecCrossMoment_apply, Matrix.vecMulVec_apply]

/-- Transpose swaps the two arguments of `vecCrossMoment`. -/
theorem vecCrossMoment_transpose (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) :
    (vecCrossMoment P X Z)ᵀ = vecCrossMoment P Z X := by
  ext k i; simp [vecCrossMoment_apply, mul_comm]

/-- Almost-everywhere congruence for `vecCrossMoment`. -/
theorem vecCrossMoment_congr_ae {P : Measure Ω} {X₁ X₂ : Ω → EuclideanSpace ℝ n}
    {Z₁ Z₂ : Ω → EuclideanSpace ℝ m} (hX : X₁ =ᵐ[P] X₂) (hZ : Z₁ =ᵐ[P] Z₂) :
    vecCrossMoment P X₁ Z₁ = vecCrossMoment P X₂ Z₂ := by
  ext i k
  refine integral_congr_ae ?_
  filter_upwards [hX, hZ] with ω hx hz
  rw [hx, hz]

/-- Symmetry of the raw second-moment matrix `vecCrossMoment P X X`. -/
theorem isSymm_vecCrossMoment_self (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    (vecCrossMoment P X X).IsSymm :=
  isSymm_vecSecondMoment P (fun ω ↦ (X ω).ofLp)

/-- Positive semidefiniteness of `vecCrossMoment P X X` for `X ∈ L²(P; EuclideanSpace ℝ n)`. -/
theorem posSemidef_vecCrossMoment_self [Fintype n] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} (hX : MemLp X 2 P) :
    (vecCrossMoment P X X).PosSemidef :=
  posSemidef_vecSecondMoment (memLp_two_euclidean_iff.mp hX)

/-- Trace of `vecCrossMoment P X X` equals the expected squared Euclidean norm
$\mathbb{E}[\|X\|^2]$. -/
theorem trace_vecCrossMoment_self [Fintype n] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} (hX : MemLp X 2 P) :
    (vecCrossMoment P X X).trace = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  rw [integral_norm_sq_euclidean_eq hX]
  simp only [Matrix.trace, Matrix.diag_apply, vecCrossMoment_apply, sq]

/-- Quadratic expectation identity $\mathbb{E}[X^\top Q X] = \mathrm{tr}(Q\,\mathbb{E}[X X^\top])$
for `X ∈ L²(P; EuclideanSpace ℝ n)`. -/
theorem integral_dotProduct_mulVec_eq_trace_vecCrossMoment [Fintype n] {P : Measure Ω}
    (Q : Matrix n n ℝ) {X : Ω → EuclideanSpace ℝ n} (hX : MemLp X 2 P) :
    ∫ ω, (X ω).ofLp ⬝ᵥ (Q *ᵥ (X ω).ofLp) ∂P = (Q * vecCrossMoment P X X).trace :=
  integral_dotProduct_mulVec_eq_trace_vecSecondMoment Q (memLp_two_euclidean_iff.mp hX)

/-- Bilinear equivariance
$\mathbb{E}[(M_1 X)(M_2 Z)^\top] = M_1\,\mathbb{E}[X Z^\top]\,M_2^\top$ for $L^2(P)$ vectors. -/
theorem vecCrossMoment_mulVec [Fintype n] [Fintype m] {P : Measure Ω}
    (M₁ : Matrix n' n ℝ) (M₂ : Matrix m' m ℝ)
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) :
    vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (M₁ *ᵥ (X ω).ofLp))
      (fun ω ↦ WithLp.toLp 2 (M₂ *ᵥ (Z ω).ofLp)) =
      M₁ * vecCrossMoment P X Z * M₂ᵀ := by
  have hXc := memLp_two_euclidean_iff.mp hX
  have hZc := memLp_two_euclidean_iff.mp hZ
  ext i' k'
  have hint : ∀ a : n, ∀ b : m,
      Integrable (fun ω ↦ M₁ i' a * ((X ω).ofLp a * (Z ω).ofLp b) * M₂ k' b) P :=
    fun a b ↦ (((hXc a).integrable_mul (hZc b)).const_mul (M₁ i' a)).mul_const (M₂ k' b)
  have hpt : (fun ω ↦ (M₁ *ᵥ (X ω).ofLp) i' * (M₂ *ᵥ (Z ω).ofLp) k') =
      fun ω ↦ ∑ b : m, ∑ a : n, M₁ i' a * ((X ω).ofLp a * (Z ω).ofLp b) * M₂ k' b := by
    ext ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [vecCrossMoment_apply]
  rw [hpt, integral_finsetSum Finset.univ fun b _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hint a b]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, vecCrossMoment_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

end WithMeasurableSpace

end CrossMomentAPI

/-! ### 2. Private Analytic and Fubini Integration-by-Parts Helpers -/

section PrivateHelpers

/-- Coercion bridge between set integrals over `Set.Ioc (0 : ℝ≥0) t` wrt `nnvolume` and real
interval integrals over `(0 : ℝ)..(t : ℝ)`. -/
private lemma setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

/-- Deterministic Lebesgue integration by parts on `(0, T]` wrt `nnvolume` via Fubini on
`(timeMeasure T).prod (timeMeasure T)`. -/
private lemma mul_setIntegral_Ioc_nnvolume {f g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : Integrable f (timeMeasure T)) (hg : Integrable g (timeMeasure T)) :
    (∫ s in Set.Ioc 0 T, f s ∂nnvolume) * (∫ u in Set.Ioc 0 T, g u ∂nnvolume) =
      ∫ s in Set.Ioc 0 T,
        ((∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s +
          (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) ∂nnvolume := by
  let μ := timeMeasure T
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
  let S₂ : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hunion : S₁ ∪ S₂ = Set.univ := by ext ⟨u, s⟩; simp [S₁, S₂, le_or_gt]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨u, s⟩ h1 h2 ↦ not_lt.mpr h1 h2
  have hsplit : ∫ p, f p.1 * g p.2 ∂(μ.prod μ) =
      (∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ)) + ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS₂ hprod.integrableOn hprod.integrableOn]
  have hsec1 : ∀ s ∈ Set.Ioc 0 T,
      ∫ u, S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s) ∂μ =
        (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s := fun s hs ↦ by
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ f u * g s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    change ∫ u in Set.Iic s, f u ∂(timeMeasure T) = ∫ u in Set.Ioc 0 s, f u ∂nnvolume
    have hIic : Set.Iic s ∩ Set.Ioc 0 T = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
  have hsec2 : ∀ s ∈ Set.Ioc 0 T,
      ∫ u, S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u) ∂μ =
        (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s := fun s hs ↦ by
    have hind : (fun u ↦ S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u)) =
        (Set.Iio s).indicator (fun u ↦ g u * f s) := by
      ext u; by_cases hus : u < s <;> simp [S₂, hus, mul_comm]
    rw [hind, integral_indicator measurableSet_Iio, integral_mul_const]
    congr 1
    change ∫ u in Set.Iio s, g u ∂(timeMeasure T) = ∫ u in Set.Ioc 0 s, g u ∂nnvolume
    have hIio : Set.Iio s ∩ Set.Ioc 0 T = Set.Ioo 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iio, hIio]
    have hdiff : Set.Ioc (0 : ℝ≥0) s \ Set.Ioo 0 s ⊆ {s} := fun u ⟨⟨hu0, hus⟩, hnot⟩ ↦
      le_antisymm hus (le_of_not_gt fun hlt ↦ hnot ⟨hu0, hlt⟩)
    have hsing : nnvolume {s} = 0 := by
      rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
        Set.image_singleton, Real.volume_singleton]
    have hempty : Set.Ioo (0 : ℝ≥0) s \ Set.Ioc 0 s = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨hu, hnot⟩ ↦ hnot (Set.Ioo_subset_Ioc_self hu)
    exact setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [hempty, measure_empty], measure_mono_null hdiff hsing⟩)
  have hae_mem : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 T := by
    change ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  have h1 : ∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s ∂μ := by
    rw [← integral_indicator hS₁, integral_prod_symm _ (hprod.indicator hS₁)]
    exact integral_congr_ae (hae_mem.mono hsec1)
  have h2 : ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s ∂μ := by
    rw [← integral_indicator hS₂, integral_prod _ (hprod.indicator hS₂)]
    exact integral_congr_ae (hae_mem.mono hsec2)
  have hint1 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s) μ :=
    (hprod.indicator hS₁).integral_prod_right.congr (hae_mem.mono hsec1)
  have hint2 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) μ :=
    (hprod.indicator hS₂).integral_prod_left.congr (hae_mem.mono hsec2)
  have hprod_eq : ∫ p, f p.1 * g p.2 ∂(μ.prod μ) = (∫ u, f u ∂μ) * ∫ s, g s ∂μ := by
    rw [integral_prod _ hprod]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  have hcomb : (∫ u, f u ∂μ) * ∫ s, g s ∂μ =
      ∫ s, ((∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s +
        (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) ∂μ := by
    rw [← hprod_eq, hsplit, h1, h2, ← integral_add hint1 hint2]
  simpa only [μ, timeMeasure_eq_nnvolume_restrict] using hcomb

/-- Affine Lebesgue integration by parts on `[0, T]` for two functions represented as indefinite
`nnvolume` integrals. -/
private lemma ibp_affine_setIntegral_Ioc {F G f g : ℝ≥0 → ℝ} {F₀ G₀ : ℝ} {T : ℝ≥0}
    (hf : Integrable f (timeMeasure T)) (hg : Integrable g (timeMeasure T))
    (hF : ∀ s ≤ T, F s = F₀ + ∫ u in Set.Ioc 0 s, f u ∂nnvolume)
    (hG : ∀ s ≤ T, G s = G₀ + ∫ u in Set.Ioc 0 s, g u ∂nnvolume) :
    F T * G T - F₀ * G₀ =
      ∫ s in Set.Ioc 0 T, (F s * g s + G s * f s) ∂nnvolume ∧
      Integrable (fun s ↦ F s * g s + G s * f s) (timeMeasure T) := by
  let μ := timeMeasure T
  let If (s : ℝ≥0) : ℝ := ∫ u in Set.Ioc 0 s, f u ∂nnvolume
  let Ig (s : ℝ≥0) : ℝ := ∫ u in Set.Ioc 0 s, g u ∂nnvolume
  have hae_le : ∀ᵐ s ∂μ, s ≤ T := by
    change ∀ᵐ s ∂(timeMeasure T), s ≤ T
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  have hIf_int : Integrable (fun s ↦ If s * g s) μ := by
    have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
    let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
    refine (hprod.indicator hS₁).integral_prod_right.congr ?_
    change ∀ᵐ s ∂(timeMeasure T), _
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ f u * g s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    change ∫ u in Set.Iic s, f u ∂(timeMeasure T) = If s
    have hIic : Set.Iic s ∩ Set.Ioc 0 T = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
  have hIg_int : Integrable (fun s ↦ Ig s * f s) μ := by
    have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ g p.1 * f p.2) (μ.prod μ) := hg.mul_prod hf
    let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
    refine (hprod.indicator hS₁).integral_prod_right.congr ?_
    change ∀ᵐ s ∂(timeMeasure T), _
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ g p.1 * f p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ g u * f s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    change ∫ u in Set.Iic s, g u ∂(timeMeasure T) = Ig s
    have hIic : Set.Iic s ∩ Set.Ioc 0 T = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
  have hFg_int : Integrable (fun s ↦ F s * g s) μ :=
    ((hg.const_mul F₀).add hIf_int).congr (hae_le.mono fun s hs ↦ by
      dsimp only [Pi.add_apply, If]; rw [hF s hs]; ring)
  have hGf_int : Integrable (fun s ↦ G s * f s) μ :=
    ((hf.const_mul G₀).add hIg_int).congr (hae_le.mono fun s hs ↦ by
      dsimp only [Pi.add_apply, Ig]; rw [hG s hs]; ring)
  refine ⟨?_, hFg_int.add hGf_int⟩
  have hm := mul_setIntegral_Ioc_nnvolume hf hg
  have hFT := hF T le_rfl
  have hGT := hG T le_rfl
  have hrew : ∫ s, (F s * g s + G s * f s) ∂μ =
      F₀ * Ig T + G₀ * If T + ∫ s, (If s * g s + Ig s * f s) ∂μ := by
    have hae_eq : (fun s ↦ F s * g s + G s * f s) =ᵐ[μ]
        fun s ↦ (F₀ * g s + G₀ * f s) + (If s * g s + Ig s * f s) :=
      hae_le.mono fun s hs ↦ by dsimp only; rw [hF s hs, hG s hs]; ring
    have h1 : Integrable (fun s ↦ F₀ * g s + G₀ * f s) μ :=
      (hg.const_mul F₀).add (hf.const_mul G₀)
    have h2 : Integrable (fun s ↦ If s * g s + Ig s * f s) μ := hIf_int.add hIg_int
    rw [integral_congr_ae hae_eq, integral_add h1 h2,
      integral_add (hg.const_mul F₀) (hf.const_mul G₀),
      integral_const_mul, integral_const_mul]
    simp only [μ, timeMeasure_eq_nnvolume_restrict, If, Ig]
  rw [← timeMeasure_eq_nnvolume_restrict]
  change F T * G T - F₀ * G₀ = ∫ s, (F s * g s + G s * f s) ∂μ
  rw [hrew, hFT, hGT]
  have hm' : If T * Ig T = ∫ s, (If s * g s + Ig s * f s) ∂μ := by
    simpa only [μ, timeMeasure_eq_nnvolume_restrict, If, Ig] using hm
  dsimp only [If, Ig] at hm' ⊢
  linarith

/-- Fundamental theorem of calculus on `[0, s]` for a function with continuous `Icc`-derivative on
`[0, T]`, expressed against `nnvolume`. -/
private lemma sub_eq_setIntegral_Ioc_of_hasDerivWithinAt {q q' : ℝ → ℝ} {T : ℝ≥0}
    (hq_deriv : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      HasDerivWithinAt q (q' r) (Set.Icc (0 : ℝ) (T : ℝ)) r)
    (hq'_cont : ContinuousOn q' (Set.Icc (0 : ℝ) (T : ℝ)))
    {s : ℝ≥0} (hs : s ≤ T) :
    q (s : ℝ) = q 0 + ∫ u in Set.Ioc 0 s, q' (u : ℝ) ∂nnvolume := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
    have hsT : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hs
    have hsub : Set.Icc (0 : ℝ) (s : ℝ) ⊆ Set.Icc (0 : ℝ) (T : ℝ) :=
      Set.Icc_subset_Icc_right hsT
    have hq_cont : ContinuousOn q (Set.Icc (0 : ℝ) (s : ℝ)) := fun r hr ↦
      ((hq_deriv r (hsub hr)).continuousWithinAt).mono hsub
    have hq_d_int : ∀ r ∈ Set.Ioo (0 : ℝ) (s : ℝ), HasDerivAt q (q' r) r := fun r hr ↦
      (hq_deriv r ⟨hr.1.le, hr.2.le.trans hsT⟩).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le hsT))
    have hq'_ii : IntervalIntegrable q' volume 0 (s : ℝ) :=
      (hq'_cont.mono hsub).intervalIntegrable_of_Icc s.coe_nonneg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.coe_nonneg
      hq_cont hq_d_int hq'_ii
    rw [setIntegral_Ioc_coe_nnvolume q' s, hftc]
    ring

end PrivateHelpers

private lemma sum_quadForm_integrand_eq {n ι : Type*} [Fintype n] [Fintype ι]
    {Q Q' : Matrix n n ℝ} (hQ : Q.IsSymm) (x a : n → ℝ) (b : ι → n → ℝ) :
    (∑ i : n, ∑ k : n,
      (Q' i k * (x i * x k) +
        Q i k * (x i * a k + x k * a i + ∑ j : ι, b j i * b j k))) =
      x ⬝ᵥ (Q' *ᵥ x) + 2 * (x ⬝ᵥ (Q *ᵥ a)) + ∑ j : ι, b j ⬝ᵥ (Q *ᵥ b j) := by
  have hQ'_quad : (∑ i : n, ∑ k : n, Q' i k * (x i * x k)) = x ⬝ᵥ (Q' *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hQa_quad :
      (∑ i : n, ∑ k : n, Q i k * (x i * a k + x k * a i)) = 2 * (x ⬝ᵥ (Q *ᵥ a)) := by
    have h1 : (∑ i : n, ∑ k : n, Q i k * (x i * a k)) = x ⬝ᵥ (Q *ᵥ a) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ i : n, ∑ k : n, Q i k * (x k * a i)) = x ⬝ᵥ (Q *ᵥ a) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hQ.apply i k]; ring
    have hsplit : (∑ i : n, ∑ k : n, Q i k * (x i * a k + x k * a i)) =
        (∑ i : n, ∑ k : n, Q i k * (x i * a k)) + ∑ i : n, ∑ k : n, Q i k * (x k * a i) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2]; ring
  have hQb_quad : (∑ i : n, ∑ k : n, Q i k * ∑ j : ι, b j i * b j k) =
      ∑ j : ι, b j ⬝ᵥ (Q *ᵥ b j) := by
    simp_rw [Finset.mul_sum]
    trans ∑ i : n, ∑ j : ι, ∑ k : n, Q i k * (b j i * b j k)
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hexp : (∑ i : n, ∑ k : n,
      (Q' i k * (x i * x k) + Q i k * (x i * a k + x k * a i + ∑ j : ι, b j i * b j k))) =
      (∑ i : n, ∑ k : n, Q' i k * (x i * x k)) +
        (∑ i : n, ∑ k : n, Q i k * (x i * a k + x k * a i)) +
        ∑ i : n, ∑ k : n, Q i k * ∑ j : ι, b j i * b j k := by
    simp only [mul_add, Finset.sum_add_distrib, add_assoc]
  rw [hexp, hQ'_quad, hQa_quad, hQb_quad]

/-! ### 3. Cross-Moment and $C^1$-Matrix Quadratic Expectation Identities -/

section VectorQuadraticExpectations

variable {Ω n m ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- **Vector multi-Brownian Itô cross-moment identity (single-expectation integrand form)**:
for every `t : ℝ≥0` and `(i, k) : n × m`,
$$\mathbb{E}[X_i(t) Z_k(t)] - \mathbb{E}[X_{0,i} Z_{0,k}]
  = \int_0^t \mathbb{E}\Bigl[X_i(s) c_k(s) + a_i(s) Z_k(s)
      + \sum_{j \in \iota} b^{(j)}_i(s) d^{(j)}_k(s)\Bigr]\,ds.$$ -/
theorem IsVectorMultiItoProcess.vecCrossMoment_sub_apply_raw
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ m} {Z₀ : Ω → EuclideanSpace ℝ m}
    {c : ℝ≥0 → Ω → EuclideanSpace ℝ m} {d : ι → ℝ≥0 → Ω → EuclideanSpace ℝ m}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ c d)
    (t : ℝ≥0) (i : n) (k : m) :
    vecCrossMoment P (X t) (Z t) i k - vecCrossMoment P X₀ Z₀ i k =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, ((X s ω).ofLp i * (c s ω).ofLp k + (a s ω).ofLp i * (Z s ω).ofLp k +
          ∑ j : ι, (b j s ω).ofLp i * (d j s ω).ofLp k) ∂P) ∂nnvolume := by
  have hibp := (hX i).integral_mul_sub_eq_time_omega hW_cont hW_orth (hZ k) t
  simp only [vecCrossMoment_apply]
  rw [hibp]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  ring

/-- **Vector multi-Brownian Itô cross-moment identity (entrywise `vecCrossMoment` form)**. -/
theorem IsVectorMultiItoProcess.vecCrossMoment_sub_apply
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ m} {Z₀ : Ω → EuclideanSpace ℝ m}
    {c : ℝ≥0 → Ω → EuclideanSpace ℝ m} {d : ι → ℝ≥0 → Ω → EuclideanSpace ℝ m}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ c d)
    (t : ℝ≥0) (i : n) (k : m) :
    vecCrossMoment P (X t) (Z t) i k - vecCrossMoment P X₀ Z₀ i k =
      ∫ s in Set.Ioc 0 t,
        (vecCrossMoment P (X s) (c s) i k + vecCrossMoment P (a s) (Z s) i k +
          ∑ j : ι, vecCrossMoment P (b j s) (d j s) i k) ∂nnvolume := by
  rw [hX.vecCrossMoment_sub_apply_raw hW_cont hW_orth hZ t i k]
  let μ := (timeMeasure t).prod P
  have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp i * (c p.1 p.2).ofLp k) μ :=
    ((hX i).memLp_timeMeasure hW_cont t).integrable_mul
      ((hZ k).brownianIntegrable_drift.memLp_timeMeasure t)
  have h2 : Integrable (fun p : ℝ≥0 × Ω ↦ (a p.1 p.2).ofLp i * (Z p.1 p.2).ofLp k) μ :=
    ((hX i).brownianIntegrable_drift.memLp_timeMeasure t).integrable_mul
      ((hZ k).memLp_timeMeasure hW_cont t)
  have h3 (j : ι) :
      Integrable (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2).ofLp i * (d j p.1 p.2).ofLp k) μ :=
    (((hX i).brownianIntegrable_diff j).memLp_timeMeasure t).integrable_mul
      (((hZ k).brownianIntegrable_diff j).memLp_timeMeasure t)
  have hae : ∀ᵐ s ∂(timeMeasure t),
      (∫ ω, ((X s ω).ofLp i * (c s ω).ofLp k + (a s ω).ofLp i * (Z s ω).ofLp k +
          ∑ j : ι, (b j s ω).ofLp i * (d j s ω).ofLp k) ∂P) =
        vecCrossMoment P (X s) (c s) i k + vecCrossMoment P (a s) (Z s) i k +
          ∑ j : ι, vecCrossMoment P (b j s) (d j s) i k := by
    filter_upwards [h1.prod_right_ae, h2.prod_right_ae,
      ae_all_iff.mpr fun j ↦ (h3 j).prod_right_ae] with s hs1 hs2 hs3
    have hs1' : Integrable (fun ω ↦ (X s ω).ofLp i * (c s ω).ofLp k) P := hs1
    have hs2' : Integrable (fun ω ↦ (a s ω).ofLp i * (Z s ω).ofLp k) P := hs2
    have hs3' (j : ι) : Integrable (fun ω ↦ (b j s ω).ofLp i * (d j s ω).ofLp k) P := hs3 j
    have hs12' : Integrable
        (fun ω ↦ (X s ω).ofLp i * (c s ω).ofLp k + (a s ω).ofLp i * (Z s ω).ofLp k) P :=
      hs1'.add hs2'
    rw [integral_add hs12' (integrable_finsetSum Finset.univ fun j _ ↦ hs3' j),
      integral_add hs1' hs2', integral_finsetSum Finset.univ fun j _ ↦ hs3' j]
    simp only [vecCrossMoment_apply]
  simpa only [timeMeasure_eq_nnvolume_restrict] using integral_congr_ae hae

/-- **Vector multi-Brownian Itô cross-moment matrix equation**:
$$\mathbb{E}[X(t) Z(t)^\top] - \mathbb{E}[X_0 Z_0^\top]
  = \int_0^t \Bigl(\mathbb{E}[X(s) c(s)^\top] + \mathbb{E}[a(s) Z(s)^\top]
      + \sum_{j \in \iota} \mathbb{E}[b^{(j)}(s) d^{(j)}(s)^\top]\Bigr)\,ds.$$ -/
theorem IsVectorMultiItoProcess.vecCrossMoment_sub_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ m} {Z₀ : Ω → EuclideanSpace ℝ m}
    {c : ℝ≥0 → Ω → EuclideanSpace ℝ m} {d : ι → ℝ≥0 → Ω → EuclideanSpace ℝ m}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ c d) (t : ℝ≥0) :
    vecCrossMoment P (X t) (Z t) - vecCrossMoment P X₀ Z₀ =
      Matrix.of fun i k ↦ ∫ s in Set.Ioc 0 t,
        (vecCrossMoment P (X s) (c s) i k + vecCrossMoment P (a s) (Z s) i k +
          ∑ j : ι, vecCrossMoment P (b j s) (d j s) i k) ∂nnvolume := by
  ext i k
  exact hX.vecCrossMoment_sub_apply hW_cont hW_orth hZ t i k

/-- Time continuity of the cross-moment matrix `t ↦ vecCrossMoment P (X t) (Z t)` on `ℝ≥0`. -/
theorem IsVectorMultiItoProcess.continuous_vecCrossMoment
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ m} {Z₀ : Ω → EuclideanSpace ℝ m}
    {c : ℝ≥0 → Ω → EuclideanSpace ℝ m} {d : ι → ℝ≥0 → Ω → EuclideanSpace ℝ m}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ c d) :
    Continuous (fun t : ℝ≥0 ↦ vecCrossMoment P (X t) (Z t)) := by
  refine continuous_matrix fun i k ↦ ?_
  let h_ik (s : ℝ≥0) : ℝ := ∫ ω,
    ((X s ω).ofLp i * (c s ω).ofLp k + (Z s ω).ofLp k * (a s ω).ofLp i +
      ∑ j : ι, (b j s ω).ofLp i * (d j s ω).ofLp k) ∂P
  have hrep : (fun t : ℝ≥0 ↦ vecCrossMoment P (X t) (Z t) i k) =
      fun t ↦ vecCrossMoment P X₀ Z₀ i k + ∫ s in Set.Ioc 0 t, h_ik s ∂nnvolume := by
    ext t
    have hibp := (hX i).integral_mul_sub_eq_time_omega hW_cont hW_orth (hZ k) t
    simp only [vecCrossMoment_apply] at hibp ⊢
    linarith
  rw [hrep]
  refine continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun T ↦ ?_)
  have hprod := (hX i).integrable_ibp_integrand hW_cont (hZ k) T
  simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, h_ik] using hprod.integral_prod_left

/-- **Time-varying $C^1$-matrix quadratic expectation formula**:
for any symmetric $C^1([0, T])$ matrix curve `Q : ℝ → Matrix n n ℝ` with derivative `Q'` on
`[0, T]` and any vector $L^2$ multi-Brownian Itô process `X` with data `(X₀, a, b)`,
$$\mathbb{E}\bigl[X(T)^\top Q(T) X(T)\bigr] - \mathbb{E}\bigl[X_0^\top Q(0) X_0\bigr]
  = \int_0^T \mathbb{E}\!\left[X(s)^\top Q'(s) X(s) + 2\,X(s)^\top Q(s) a(s)
      + \sum_{j \in \iota} b^{(j)}(s)^\top Q(s) b^{(j)}(s)\right] ds.$$ -/
theorem IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_hasDerivWithinAt [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {Q Q' : ℝ → Matrix n n ℝ}
    (hQ_symm : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), (Q r).IsSymm)
    (hQ_deriv : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i k : n,
      HasDerivWithinAt (fun u ↦ Q u i k) (Q' r i k) (Set.Icc (0 : ℝ) (T : ℝ)) r)
    (hQ'_cont : ∀ i k : n, ContinuousOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ))) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, ((X s ω).ofLp ⬝ᵥ (Q' (s : ℝ) *ᵥ (X s ω).ofLp) +
          2 * ((X s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (a s ω).ofLp)) +
          ∑ j : ι, (b j s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (b j s ω).ofLp)) ∂P) ∂nnvolume := by
  let g (i k : n) (s : ℝ≥0) : ℝ := vecCrossMoment P (X s) (X s) i k
  let g₀ (i k : n) : ℝ := vecCrossMoment P X₀ X₀ i k
  let h (i k : n) (s : ℝ≥0) : ℝ := ∫ ω,
    ((X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
      ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k) ∂P
  have hg_eq (i k : n) (s : ℝ≥0) (hs : s ≤ T) :
      g i k s = g₀ i k + ∫ u in Set.Ioc 0 s, h i k u ∂nnvolume := by
    have hibp := (hX i).integral_mul_sub_eq_time_omega hW_cont hW_orth (hX k) s
    simp only [g, g₀, h, vecCrossMoment_apply] at hibp ⊢
    linarith
  have hh_int (i k : n) : Integrable (h i k) (timeMeasure T) :=
    ((hX i).integrable_ibp_integrand hW_cont (hX k) T).integral_prod_left
  have hQ'_int (i k : n) : Integrable (fun s : ℝ≥0 ↦ Q' (s : ℝ) i k) (timeMeasure T) := by
    have hcomp_c : ContinuousOn (fun s : ℝ≥0 ↦ Q' (s : ℝ) i k) (Set.Icc 0 T) :=
      (hQ'_cont i k).comp NNReal.continuous_coe.continuousOn
        (fun s hs ↦ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩)
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hcomp_c.norm)).bddAbove
    have hm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Q' (s : ℝ) i k) (timeMeasure T) := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact (hcomp_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine (integrable_const (max 0 M)).mono' hm ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hM ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_right 0 M)
  have hQ_eq (i k : n) (s : ℝ≥0) (hs : s ≤ T) :
      Q (s : ℝ) i k = Q 0 i k + ∫ u in Set.Ioc 0 s, Q' (u : ℝ) i k ∂nnvolume :=
    sub_eq_setIntegral_Ioc_of_hasDerivWithinAt
      (fun r hr ↦ hQ_deriv r hr i k) (hQ'_cont i k) hs
  have hentry (i k : n) :
      g i k T * Q (T : ℝ) i k - g₀ i k * Q 0 i k =
        ∫ s in Set.Ioc 0 T, (g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s) ∂nnvolume ∧
      Integrable (fun s : ℝ≥0 ↦ g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s)
        (timeMeasure T) :=
    ibp_affine_setIntegral_Ioc (hh_int i k) (hQ'_int i k) (hg_eq i k) (hQ_eq i k)
  have hlhs_T : ∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P =
      ∑ i : n, ∑ k : n, g i k T * Q (T : ℝ) i k := by
    rw [integral_dotProduct_mulVec_eq_trace_vecCrossMoment (Q (T : ℝ)) (hX.memLp T)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    rw [(isSymm_vecCrossMoment_self P (X T)).apply k i, mul_comm]
  have hlhs_0 : ∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P =
      ∑ i : n, ∑ k : n, g₀ i k * Q 0 i k := by
    rw [integral_dotProduct_mulVec_eq_trace_vecCrossMoment (Q 0) hX.memLp_init]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g₀]
    rw [(isSymm_vecCrossMoment_self P X₀).apply k i, mul_comm]
  rw [hlhs_T, hlhs_0, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hsum_ibp : (∑ i : n, ∑ k : n, (g i k T * Q (T : ℝ) i k - g₀ i k * Q 0 i k)) =
      ∫ s in Set.Ioc 0 T,
        (∑ i : n, ∑ k : n, (g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s)) ∂nnvolume := by
    trans ∑ i : n, ∑ k : n,
        ∫ s, (g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s) ∂(timeMeasure T)
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simpa only [timeMeasure_eq_nnvolume_restrict] using (hentry i k).1
    · simp_rw [← integral_finsetSum Finset.univ fun k _ ↦ (hentry _ k).2]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hentry i k).2,
        timeMeasure_eq_nnvolume_restrict]
  rw [hsum_ibp]
  let μ := (timeMeasure T).prod P
  have hibp_ae (i k : n) :=
    ((hX i).integrable_ibp_integrand hW_cont (hX k) T).prod_right_ae
  have hX_ae (i k : n) :=
    (((hX i).memLp_timeMeasure hW_cont T).integrable_mul
      ((hX k).memLp_timeMeasure hW_cont T)).prod_right_ae
  have hae_s : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T := by
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  have hcongr : ∀ᵐ s ∂(timeMeasure T),
      (∑ i : n, ∑ k : n, (g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s)) =
        ∫ ω, ((X s ω).ofLp ⬝ᵥ (Q' (s : ℝ) *ᵥ (X s ω).ofLp) +
          2 * ((X s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (a s ω).ofLp)) +
          ∑ j : ι, (b j s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (b j s ω).ofLp)) ∂P := by
    filter_upwards [hae_s, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hibp_ae i k,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hX_ae i k] with s hs h_int_ik hX_int_ik
    have hsymm_s : (Q (s : ℝ)).IsSymm := hQ_symm (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
    have hX_int (i k : n) : Integrable (fun ω ↦ (X s ω).ofLp i * (X s ω).ofLp k) P := hX_int_ik i k
    have h_int (i k : n) : Integrable (fun ω ↦
        (X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
          ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k) P := h_int_ik i k
    have hta (i k : n) : Integrable
        (fun ω ↦ Q' (s : ℝ) i k * ((X s ω).ofLp i * (X s ω).ofLp k)) P :=
      (hX_int i k).const_mul (Q' (s : ℝ) i k)
    have htb (i k : n) : Integrable (fun ω ↦
        Q (s : ℝ) i k * ((X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
          ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k)) P :=
      (h_int i k).const_mul (Q (s : ℝ) i k)
    have hterm_int (i k : n) : Integrable (fun ω ↦
        Q' (s : ℝ) i k * ((X s ω).ofLp i * (X s ω).ofLp k) +
          Q (s : ℝ) i k * ((X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
            ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k)) P :=
      (hta i k).add (htb i k)
    have hpull (i k : n) :
        g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s =
          ∫ ω, (Q' (s : ℝ) i k * ((X s ω).ofLp i * (X s ω).ofLp k) +
            Q (s : ℝ) i k * ((X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
              ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k)) ∂P := by
      rw [integral_add (hta i k) (htb i k), integral_const_mul, integral_const_mul]
      dsimp only [g, h, vecCrossMoment_apply]
      ring
    simp_rw [hpull, ← integral_finsetSum Finset.univ fun k _ ↦ hterm_int _ k]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i k]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact sum_quadForm_integrand_eq hsymm_s (X s ω).ofLp (a s ω).ofLp fun j ↦ (b j s ω).ofLp
  simpa only [timeMeasure_eq_nnvolume_restrict] using integral_congr_ae hcongr

/-- **Constant symmetric matrix quadratic expectation formula**:
for any constant symmetric matrix `Q : Matrix n n ℝ`,
$$\mathbb{E}\bigl[X(T)^\top Q X(T)\bigr] - \mathbb{E}\bigl[X_0^\top Q X_0\bigr]
  = \int_0^T \mathbb{E}\!\left[2\,X(s)^\top Q a(s)
      + \sum_{j \in \iota} b^{(j)}(s)^\top Q b^{(j)}(s)\right] ds.$$ -/
theorem IsVectorMultiItoProcess.integral_quadForm_const_sub_eq [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (T : ℝ≥0) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, (2 * ((X s ω).ofLp ⬝ᵥ (Q *ᵥ (a s ω).ofLp)) +
          ∑ j : ι, (b j s ω).ofLp ⬝ᵥ (Q *ᵥ (b j s ω).ofLp)) ∂P) ∂nnvolume := by
  have h := hX.integral_quadForm_sub_eq_of_hasDerivWithinAt hW_cont hW_orth
    (T := T) (Q := fun _ ↦ Q) (Q' := fun _ ↦ 0)
    (fun _ _ ↦ hQ) (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _) (fun _ _ ↦ continuousOn_const)
  simpa only [Matrix.zero_mulVec, dotProduct_zero, zero_add] using h

/-- Joint `(timeMeasure T).prod P` integrability of the constant-matrix Itô quadratic integrand. -/
theorem IsVectorMultiItoProcess.integrable_quadForm_const_integrand [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    (Q : Matrix n n ℝ) (T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦
      2 * ((X p.1 p.2).ofLp ⬝ᵥ (Q *ᵥ (a p.1 p.2).ofLp)) +
        ∑ j : ι, (b j p.1 p.2).ofLp ⬝ᵥ (Q *ᵥ (b j p.1 p.2).ofLp)) ((timeMeasure T).prod P) := by
  let μ := (timeMeasure T).prod P
  have hXa (i k : n) :
      Integrable (fun p : ℝ≥0 × Ω ↦ Q i k * ((X p.1 p.2).ofLp i * (a p.1 p.2).ofLp k)) μ :=
    (((hX i).memLp_timeMeasure hW_cont T).integrable_mul
      ((hX k).brownianIntegrable_drift.memLp_timeMeasure T)).const_mul (Q i k)
  have hbb (j : ι) (i k : n) :
      Integrable (fun p : ℝ≥0 × Ω ↦ Q i k * ((b j p.1 p.2).ofLp i * (b j p.1 p.2).ofLp k)) μ :=
    ((((hX i).brownianIntegrable_diff j).memLp_timeMeasure T).integrable_mul
      (((hX k).brownianIntegrable_diff j).memLp_timeMeasure T)).const_mul (Q i k)
  have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp ⬝ᵥ (Q *ᵥ (a p.1 p.2).ofLp)) μ := by
    have hrew : (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp ⬝ᵥ (Q *ᵥ (a p.1 p.2).ofLp)) =
        fun p ↦ ∑ i : n, ∑ k : n, Q i k * ((X p.1 p.2).ofLp i * (a p.1 p.2).ofLp k) := by
      ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hXa i k
  have h2 (j : ι) :
      Integrable (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2).ofLp ⬝ᵥ (Q *ᵥ (b j p.1 p.2).ofLp)) μ := by
    have hrew : (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2).ofLp ⬝ᵥ (Q *ᵥ (b j p.1 p.2).ofLp)) =
        fun p ↦ ∑ i : n, ∑ k : n, Q i k * ((b j p.1 p.2).ofLp i * (b j p.1 p.2).ofLp k) := by
      ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hbb j i k
  exact (h1.const_mul 2).add (integrable_finsetSum Finset.univ fun j _ ↦ h2 j)

/-- **Constant symmetric matrix quadratic expectation formula (product-measure form)**. -/
theorem IsVectorMultiItoProcess.integral_quadForm_const_sub_eq_prod [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (T : ℝ≥0) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ p, (2 * ((X p.1 p.2).ofLp ⬝ᵥ (Q *ᵥ (a p.1 p.2).ofLp)) +
        ∑ j : ι, (b j p.1 p.2).ofLp ⬝ᵥ (Q *ᵥ (b j p.1 p.2).ofLp)) ∂((timeMeasure T).prod P) := by
  rw [hX.integral_quadForm_const_sub_eq hW_cont hW_orth hQ T,
    integral_prod _ (hX.integrable_quadForm_const_integrand hW_cont Q T),
    timeMeasure_eq_nnvolume_restrict]

end VectorQuadraticExpectations

/-! ### 4. Homogeneous Lyapunov–Itô Integral Equation and Autonomous Matrix ODE -/

section LyapunovItoODE

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- **Homogeneous Lyapunov–Itô second-moment integral equation (entrywise)**:
for any strong $L^2$ solution `X` of
$dX_t = A(t) X_t\,dt + \sum_{j \in \iota} C_j(t) X_t\,dW^{(j)}_t$ driven by pairwise
cross-orthogonal Brownian channels, $P(t) = \mathbb{E}[X_t X_t^\top]$ satisfies
$$P(t)_{ik} = \mathbb{E}[X_0 X_0^\top]_{ik}
  + \int_0^t \Bigl(A(s) P(s) + P(s) A(s)^\top
      + \sum_{j \in \iota} C_j(s) P(s) C_j(s)^\top\Bigr)_{ik}\,ds.$$ -/
theorem IsLinearItoSDESolution.vecCrossMoment_homog_apply
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A : ℝ≥0 → Matrix n n ℝ} {C : ι → ℝ≥0 → Matrix n n ℝ}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A 0 C 0 X₀ X)
    (t : ℝ≥0) (i k : n) :
    vecCrossMoment P (X t) (X t) i k =
      vecCrossMoment P X₀ X₀ i k +
        ∫ s in Set.Ioc 0 t,
          (A s * vecCrossMoment P (X s) (X s) + vecCrossMoment P (X s) (X s) * (A s)ᵀ +
            ∑ j : ι, C j s * vecCrossMoment P (X s) (X s) * (C j s)ᵀ) i k ∂nnvolume := by
  have hv := hX.isVectorMultiItoProcess
  have hibp := hv.vecCrossMoment_sub_apply hW_cont hW_orth hv t i k
  have hpt (s : ℝ≥0) :
      vecCrossMoment P (X s)
          (fun ω ↦ WithLp.toLp 2 (A s *ᵥ (X s ω).ofLp) +
            (0 : ℝ≥0 → Ω → EuclideanSpace ℝ n) s ω) i k
        + vecCrossMoment P
            (fun ω ↦ WithLp.toLp 2 (A s *ᵥ (X s ω).ofLp) +
              (0 : ℝ≥0 → Ω → EuclideanSpace ℝ n) s ω) (X s) i k
        + ∑ j : ι, vecCrossMoment P
            (fun ω ↦ WithLp.toLp 2 (C j s *ᵥ (X s ω).ofLp) +
              (0 : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n) j s ω)
            (fun ω ↦ WithLp.toLp 2 (C j s *ᵥ (X s ω).ofLp) +
              (0 : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n) j s ω) i k =
      (A s * vecCrossMoment P (X s) (X s) + vecCrossMoment P (X s) (X s) * (A s)ᵀ +
        ∑ j : ι, C j s * vecCrossMoment P (X s) (X s) * (C j s)ᵀ) i k := by
    classical
    simp only [Pi.zero_apply, add_zero]
    have hlp_s : MemLp (X s) 2 P := hX.memLp s
    have h1 : vecCrossMoment P (X s) (fun ω ↦ WithLp.toLp 2 (A s *ᵥ (X s ω).ofLp)) =
        vecCrossMoment P (X s) (X s) * (A s)ᵀ := by
      have hm := vecCrossMoment_mulVec (1 : Matrix n n ℝ) (A s) hlp_s hlp_s
      simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul] using hm
    have h2 : vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (A s *ᵥ (X s ω).ofLp)) (X s) =
        A s * vecCrossMoment P (X s) (X s) := by
      have hm := vecCrossMoment_mulVec (A s) (1 : Matrix n n ℝ) hlp_s hlp_s
      simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.transpose_one, Matrix.mul_one]
        using hm
    have h3 (j : ι) : vecCrossMoment P
        (fun ω ↦ WithLp.toLp 2 (C j s *ᵥ (X s ω).ofLp))
        (fun ω ↦ WithLp.toLp 2 (C j s *ᵥ (X s ω).ofLp)) =
        C j s * vecCrossMoment P (X s) (X s) * (C j s)ᵀ :=
      vecCrossMoment_mulVec (C j s) (C j s) hlp_s hlp_s
    rw [congrFun (congrFun h1 i) k, congrFun (congrFun h2 i) k]
    simp_rw [fun j ↦ congrFun (congrFun (h3 j) i) k]
    simp only [Matrix.add_apply, Matrix.sum_apply]
    ring
  simp_rw [hpt] at hibp
  linarith

/-- **Homogeneous Lyapunov–Itô second-moment matrix equation**. -/
theorem IsLinearItoSDESolution.vecCrossMoment_homog_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A : ℝ≥0 → Matrix n n ℝ} {C : ι → ℝ≥0 → Matrix n n ℝ}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A 0 C 0 X₀ X) (t : ℝ≥0) :
    vecCrossMoment P (X t) (X t) =
      vecCrossMoment P X₀ X₀ +
        Matrix.of fun i k ↦ ∫ s in Set.Ioc 0 t,
          (A s * vecCrossMoment P (X s) (X s) + vecCrossMoment P (X s) (X s) * (A s)ᵀ +
            ∑ j : ι, C j s * vecCrossMoment P (X s) (X s) * (C j s)ᵀ) i k ∂nnvolume := by
  ext i k
  simpa only [Matrix.add_apply, Matrix.of_apply] using
    hX.vecCrossMoment_homog_apply hW_cont hW_orth t i k

omit [IsProbabilityMeasure P] in
/-- Initial value `P(0) = vecCrossMoment P X₀ X₀` for any linear Itô SDE solution. -/
theorem IsLinearItoSDESolution.vecCrossMoment_zero
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) :
    vecCrossMoment P (X 0) (X 0) = vecCrossMoment P X₀ X₀ :=
  vecCrossMoment_congr_ae (hX.zero_ae_eq hW_cont) (hX.zero_ae_eq hW_cont)

/-- Helper: for autonomous `(A₀, C₀)`, `u ↦ vecCrossMoment P (X u.toNNReal) (X u.toNNReal) i k`
agrees on `Set.Ici (0 : ℝ)` with a globally $C^1(\mathbb{R})$ antiderivative whose derivative at
every `r : ℝ` is the `(i, k)` Lyapunov–Itô RHS evaluated at `r.toNNReal`. -/
private lemma autonomous_lyapunov_antideriv
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A₀ : Matrix n n ℝ} {C₀ : ι → Matrix n n ℝ}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 (fun j _ ↦ C₀ j) 0 X₀ X)
    (i k : n) :
    let P_mat : ℝ → Matrix n n ℝ := fun u ↦ vecCrossMoment P (X u.toNNReal) (X u.toNNReal)
    let G : ℝ → ℝ := fun u ↦
      (A₀ * P_mat u + P_mat u * A₀ᵀ + ∑ j : ι, C₀ j * P_mat u * (C₀ j)ᵀ) i k
    let F : ℝ → ℝ := fun u ↦ vecCrossMoment P X₀ X₀ i k + ∫ x in (0 : ℝ)..u, G x
    Continuous G ∧ (∀ u : ℝ, HasDerivAt F (G u) u) ∧ ContDiff ℝ 1 F ∧
      ∀ u ∈ Set.Ici (0 : ℝ), P_mat u i k = F u := by
  intro P_mat G F
  have hP_cont : Continuous P_mat :=
    (hX.isVectorMultiItoProcess.continuous_vecCrossMoment hW_cont hW_orth
      hX.isVectorMultiItoProcess).comp continuous_real_toNNReal
  have hG_cont : Continuous G := by
    have hM_cont : Continuous (fun u : ℝ ↦
        A₀ * P_mat u + P_mat u * A₀ᵀ + ∑ j : ι, C₀ j * P_mat u * (C₀ j)ᵀ) :=
      ((continuous_const.matrix_mul hP_cont).add (hP_cont.matrix_mul continuous_const)).add
        (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_const.matrix_mul hP_cont).matrix_mul continuous_const)
    exact (continuous_apply k).comp ((continuous_apply i).comp hM_cont)
  have hF_deriv (u : ℝ) : HasDerivAt F (G u) u := by
    simpa only [F, zero_add] using
      (intervalIntegral.integral_hasDerivAt_right
        (hG_cont.intervalIntegrable 0 u)
        (hG_cont.stronglyMeasurableAtFilter volume (𝓝 u))
        hG_cont.continuousAt).const_add (vecCrossMoment P X₀ X₀ i k)
  have hF_cd : ContDiff ℝ 1 F := by
    refine contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hF_deriv u).differentiableAt, ?_⟩
    have hder_eq : deriv F = G := funext fun u ↦ (hF_deriv u).deriv
    rwa [hder_eq]
  refine ⟨hG_cont, hF_deriv, hF_cd, fun u (hu : 0 ≤ u) ↦ ?_⟩
  have heq := hX.vecCrossMoment_homog_apply hW_cont hW_orth u.toNNReal i k
  have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu
  have hint_eq : ∫ s in Set.Ioc 0 u.toNNReal,
      (A₀ * vecCrossMoment P (X s) (X s) + vecCrossMoment P (X s) (X s) * A₀ᵀ +
        ∑ j : ι, C₀ j * vecCrossMoment P (X s) (X s) * (C₀ j)ᵀ) i k ∂nnvolume =
      ∫ x in (0 : ℝ)..u, G x := by
    have hs_rew : ∀ s : ℝ≥0,
        (A₀ * vecCrossMoment P (X s) (X s) + vecCrossMoment P (X s) (X s) * A₀ᵀ +
          ∑ j : ι, C₀ j * vecCrossMoment P (X s) (X s) * (C₀ j)ᵀ) i k = G (s : ℝ) := by
      intro s
      simp only [G, P_mat, Real.toNNReal_coe]
    simp_rw [hs_rew]
    rw [setIntegral_Ioc_coe_nnvolume G u.toNNReal, hcoe]
  dsimp only [P_mat, F]
  rw [heq, hint_eq]

/-- **Autonomous Lyapunov–Itô ODE on `[0, ∞)` (entrywise `HasDerivWithinAt`)**:
when `A(s) ≡ A₀` and `C_j(s) ≡ C₀ j` are time-invariant, the raw second-moment curve
`u ↦ vecCrossMoment P (X u.toNNReal) (X u.toNNReal)` satisfies on `Set.Ici (0 : ℝ)`
$$\frac{d}{du}\Big|_{[0, \infty)} P_{ik}(u)
  = \Bigl(A_0 P(u) + P(u) A_0^\top + \sum_{j \in \iota} C_{0,j} P(u) C_{0,j}^\top\Bigr)_{ik}.$$ -/
theorem IsLinearItoSDESolution.hasDerivWithinAt_vecCrossMoment_homog_const_apply
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A₀ : Matrix n n ℝ} {C₀ : ι → Matrix n n ℝ}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 (fun j _ ↦ C₀ j) 0 X₀ X)
    {r : ℝ} (hr : 0 ≤ r) (i k : n) :
    HasDerivWithinAt (fun u : ℝ ↦ vecCrossMoment P (X u.toNNReal) (X u.toNNReal) i k)
      ((A₀ * vecCrossMoment P (X r.toNNReal) (X r.toNNReal) +
        vecCrossMoment P (X r.toNNReal) (X r.toNNReal) * A₀ᵀ +
        ∑ j : ι, C₀ j * vecCrossMoment P (X r.toNNReal) (X r.toNNReal) * (C₀ j)ᵀ) i k)
      (Set.Ici (0 : ℝ)) r := by
  obtain ⟨_, hF_deriv, _, hF_eq⟩ := autonomous_lyapunov_antideriv hW_cont hW_orth hX i k
  exact ((hF_deriv r).hasDerivWithinAt).congr (fun u hu ↦ hF_eq u hu) (hF_eq r hr)

/-- **Autonomous Lyapunov–Itô ODE on `(0, ∞)` (entrywise `HasDerivAt`)**. -/
theorem IsLinearItoSDESolution.hasDerivAt_vecCrossMoment_homog_const_apply
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A₀ : Matrix n n ℝ} {C₀ : ι → Matrix n n ℝ}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 (fun j _ ↦ C₀ j) 0 X₀ X)
    {r : ℝ} (hr : 0 < r) (i k : n) :
    HasDerivAt (fun u : ℝ ↦ vecCrossMoment P (X u.toNNReal) (X u.toNNReal) i k)
      ((A₀ * vecCrossMoment P (X r.toNNReal) (X r.toNNReal) +
        vecCrossMoment P (X r.toNNReal) (X r.toNNReal) * A₀ᵀ +
        ∑ j : ι, C₀ j * vecCrossMoment P (X r.toNNReal) (X r.toNNReal) * (C₀ j)ᵀ) i k) r :=
  (hX.hasDerivWithinAt_vecCrossMoment_homog_const_apply hW_cont hW_orth hr.le i k).hasDerivAt
    (Ici_mem_nhds hr)

/-- **$C^1([0, \infty))$ regularity of the autonomous Lyapunov–Itô second-moment entries**. -/
theorem IsLinearItoSDESolution.contDiffOn_vecCrossMoment_homog_const_apply
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A₀ : Matrix n n ℝ} {C₀ : ι → Matrix n n ℝ}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 (fun j _ ↦ C₀ j) 0 X₀ X)
    (i k : n) :
    ContDiffOn ℝ 1 (fun u : ℝ ↦ vecCrossMoment P (X u.toNNReal) (X u.toNNReal) i k)
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨_, _, hF_cd, hF_eq⟩ := autonomous_lyapunov_antideriv hW_cont hW_orth hX i k
  exact hF_cd.contDiffOn.congr fun u hu ↦ hF_eq u hu

end LyapunovItoODE

/-! ### 5. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness**: on the two-channel product Wiener space `MultiWienerSpace (Fin 2)` with
state space `EuclideanSpace ℝ (Fin 2)`, deterministic initial state $\xi_0 = (1, 0)^\top$, Hurwitz
drift $A_0 = \mathrm{diag}(-1, -2)$, and off-diagonal multiplicative diffusion
$C_{0,0} = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$, $C_{0,1} = 0$, the Picard strong solution
`X` satisfies the autonomous Lyapunov–Itô ODE on $[0, \infty)$ and exhibits strictly positive
initial Itô energy transfer
$\frac{d}{dt}\big|_{[0, \infty)} \mathbb{E}[X_1(t)^2]\big|_{t=0} = 1 > 0$
despite $X_1(0) = 0$ and $A_{0, 11} = -2 < 0$. -/
theorem exists_linearItoSDE_lyapunov_ode_fin_two :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
      (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (C₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Ω → EuclideanSpace ℝ (Fin 2)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) ∧
      IsCrossOrthogonalBrownian ℱ W P hW ∧
      IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 (fun j _ ↦ C₀ j) 0 X₀ X ∧
      vecCrossMoment P (X 0) (X 0) 1 1 = 0 ∧
      HasDerivWithinAt
        (fun u : ℝ ↦ vecCrossMoment P (X u.toNNReal) (X u.toNNReal) 1 1)
        1 (Set.Ici (0 : ℝ)) 0 := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  let hW := fun k : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
  let C₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => !![0, 0; 1, 0]
    | 1 => 0
  let x₀_vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let X₀ : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀_vec
  have hA_bdd : ∀ T : ℝ≥0, ∀ i k : Fin 2, BddAbove ((fun _ : ℝ≥0 ↦ |A₀ i k|) '' Set.Icc 0 T) :=
    fun _ i k ↦ ⟨|A₀ i k|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hC_bdd : ∀ T : ℝ≥0, ∀ j : Fin 2, ∀ i k : Fin 2,
      BddAbove ((fun _ : ℝ≥0 ↦ |C₀ j i k|) '' Set.Icc 0 T) :=
    fun _ j i k ↦ ⟨|C₀ j i k|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hbi0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  let X := linearItoSDE ℱ W P hW (fun _ ↦ A₀) 0 (fun j _ ↦ C₀ j) 0 X₀
  have hsol : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 (fun j _ ↦ C₀ j) 0 X₀ X :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont measurable_const hA_bdd
      (fun _ ↦ hbi0) (fun _ ↦ measurable_const) hC_bdd (fun _ _ ↦ hbi0)
      stronglyMeasurable_const (memLp_const x₀_vec)
  have hP0 : vecCrossMoment P (X 0) (X 0) = Matrix.vecMulVec ![1, 0] ![1, 0] := by
    rw [hsol.vecCrossMoment_zero hW_cont]
    exact vecCrossMoment_const P x₀_vec x₀_vec
  have hP0_11 : vecCrossMoment P (X 0) (X 0) 1 1 = 0 := by
    rw [hP0]; simp [Matrix.vecMulVec_apply]
  have hd := hsol.hasDerivWithinAt_vecCrossMoment_homog_const_apply hW_cont
    isCrossOrthogonalBrownian_multiWienerCoord (le_rfl : (0 : ℝ) ≤ 0) 1 1
  have hrhs :
      (A₀ * vecCrossMoment P (X (0 : ℝ).toNNReal) (X (0 : ℝ).toNNReal) +
        vecCrossMoment P (X (0 : ℝ).toNNReal) (X (0 : ℝ).toNNReal) * A₀ᵀ +
        ∑ j : Fin 2, C₀ j * vecCrossMoment P (X (0 : ℝ).toNNReal) (X (0 : ℝ).toNNReal) *
          (C₀ j)ᵀ) 1 1 = 1 := by
    rw [Real.toNNReal_zero, hP0]
    simp only [Matrix.add_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, A₀, C₀]
    norm_num
  rw [hrhs] at hd
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, A₀, C₀, X₀, X, hnt, hW_cont,
    isCrossOrthogonalBrownian_multiWienerCoord, hsol, hP0_11, hd⟩

/-- **Negative sharpness witness**: without `IsCrossOrthogonalBrownian`, the homogeneous
Lyapunov–Itô second-moment formula fails! On `MultiWienerSpace (Fin 1)` equipped with two identical
Brownian channels $W^{(0)} = W^{(1)}$ ($|\iota| = 2$), the homogeneous linear SDE on
`EuclideanSpace ℝ (Fin 2)` with $X_0 = (1, 0)^\top$, $A \equiv 0$, and
$C_0 = C_1 = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ has exact solution
$X(t) = (1, 2 W^{(0)}_t)^\top$, so $\mathbb{E}[X_1(1)^2] = 4$, whereas the Lyapunov–Itô integral
formula assuming cross-orthogonality evaluates to $2 \ne 4$. -/
theorem exists_not_lyapunov_ito_without_crossOrthogonal :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
      (C₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Ω → EuclideanSpace ℝ (Fin 2)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) ∧
      IsLinearItoSDESolution ℱ W P hW 0 0 (fun j _ ↦ C₀ j) 0 X₀ X ∧
      vecCrossMoment P (X 1) (X 1) 1 1 ≠
        vecCrossMoment P X₀ X₀ 1 1 +
          ∫ s in Set.Ioc (0 : ℝ≥0) 1,
            (∑ j : Fin 2, C₀ j * vecCrossMoment P (X s) (X s) * (C₀ j)ᵀ) 1 1 ∂nnvolume := by
  let Ω := MultiWienerSpace (Fin 1)
  let P := multiWienerMeasure (Fin 1)
  let ℱ := multiWienerFiltration (Fin 1)
  let B : ℝ≥0 → Ω → ℝ := multiWienerCoord (κ := Fin 1) 0
  let hB : IsFilteredPreBrownianReal ℱ B P := isFilteredPreBrownianReal_multiWienerCoord 0
  let W : Fin 2 → ℝ≥0 → Ω → ℝ := fun _ ↦ B
  let hW : ∀ k : Fin 2, IsFilteredPreBrownianReal ℱ (W k) P := fun _ ↦ hB
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun _ ↦ .of_forall (continuous_multiWienerCoord 0)
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let C₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ M
  let x₀_vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let X₀ : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀_vec
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ WithLp.toLp 2 ![1, 2 * B t ω]
  have hB_pred : IsStronglyPredictable ℱ B :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable)
      (continuous_multiWienerCoord 0)
  have hB_lp (t : ℝ≥0) : MemLp (B t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hdrift0 (i : Fin 2) : (fun s ω ↦
      ((0 : ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ) s *ᵥ (X s ω).ofLp) i +
        ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) s ω).ofLp i) = fun _ _ ↦ (0 : ℝ) := by
    ext s ω; simp
  have hd_eq0 : (fun j s ω' ↦
      (C₀ j *ᵥ (X s ω').ofLp) 0 +
        ((0 : Fin 2 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) j s ω').ofLp 0) =
      fun _ _ _ ↦ (0 : ℝ) := by
    ext j s ω'; simp [C₀, X, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd_eq1 : (fun j s ω' ↦
      (C₀ j *ᵥ (X s ω').ofLp) 1 +
        ((0 : Fin 2 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) j s ω').ofLp 1) =
      fun _ _ _ ↦ (1 : ℝ) := by
    ext j s ω'; simp [C₀, X, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hI0 : hB.itoIntegral (fun _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 := hB.itoIntegral_zero_indist (hW_cont 0)
  have hI1 : hB.itoIntegral (fun _ _ ↦ (1 : ℝ)) ≡ᵐ[P] B := hB.itoIntegral_one_indist (hW_cont 0)
  have hsol : IsLinearItoSDESolution ℱ W P hW 0 0 (fun j _ ↦ C₀ j) 0 X₀ X := by
    intro i
    fin_cases i
    · dsimp only [Fin.zero_eta]
      rw [hdrift0 0, hd_eq0, isMultiItoProcess_iff]
      refine ⟨stronglyMeasurable_const, memLp_const 1, stronglyMeasurable_const,
        .of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const 1,
        hbi_const 0, fun _ ↦ hbi_const 0, fun t ↦ ?_⟩
      filter_upwards [hI0.ae_eq_eval t] with ω hω
      have hω0 : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hω
      rw [Fin.sum_univ_two, hω0, integral_zero]
      simp [X, X₀, x₀_vec]
    · dsimp only [Fin.mk_one]
      rw [hdrift0 1, hd_eq1, isMultiItoProcess_iff]
      refine ⟨stronglyMeasurable_const, memLp_const 0, hB_pred.const_mul 2,
        .of_forall fun ω ↦ continuous_const.mul (continuous_multiWienerCoord 0 ω),
        fun t ↦ (hB_lp t).const_mul 2,
        hbi_const 0, fun _ ↦ hbi_const 1, fun t ↦ ?_⟩
      filter_upwards [hI1.ae_eq_eval t] with ω hω
      have hω0 : (hW 0).itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = B t ω := hω
      rw [Fin.sum_univ_two, hω0, integral_zero]
      simp [X, X₀, x₀_vec]
      ring
  have hB1_sq : ∫ ω, (B 1 ω) ^ 2 ∂P = 1 := by
    have hiso := hB.integral_sq_itoIntegral (hW_cont 0) (hbi_const 1) 1
    have hae_sq : (fun ω ↦ (hB.itoIntegral (fun _ _ ↦ (1 : ℝ)) 1 ω) ^ 2) =ᵐ[P]
        fun ω ↦ (B 1 ω) ^ 2 :=
      (hI1.ae_eq_eval 1).mono fun ω hω ↦ by
        dsimp only
        have hω' : hB.itoIntegral (fun _ _ ↦ (1 : ℝ)) 1 ω = B 1 ω := hω
        rw [hω']
    have huniv : ((timeMeasure 1).prod P) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one,
        ENNReal.coe_one]
    rw [← integral_congr_ae hae_sq, hiso,
      show (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) by ext; norm_num,
      integral_const, smul_eq_mul, mul_one, Measure.real, huniv, ENNReal.toReal_one]
  have hlhs : vecCrossMoment P (X 1) (X 1) 1 1 = 4 := by
    rw [vecCrossMoment_apply]
    have hrew : (fun ω ↦ (X 1 ω).ofLp 1 * (X 1 ω).ofLp 1) = fun ω ↦ 4 * (B 1 ω) ^ 2 := by
      ext ω; simp [X]; ring
    rw [hrew, integral_const_mul, hB1_sq, mul_one]
  have hrhs : vecCrossMoment P X₀ X₀ 1 1 +
      ∫ s in Set.Ioc (0 : ℝ≥0) 1,
        (∑ j : Fin 2, C₀ j * vecCrossMoment P (X s) (X s) * (C₀ j)ᵀ) 1 1 ∂nnvolume = 2 := by
    have hX0_11 : vecCrossMoment P X₀ X₀ 1 1 = 0 := by
      simp [vecCrossMoment_apply, X₀, x₀_vec]
    have hP00 (s : ℝ≥0) : vecCrossMoment P (X s) (X s) 0 0 = 1 := by
      simp [vecCrossMoment_apply, X]
    have hint_s (s : ℝ≥0) :
        (∑ j : Fin 2, C₀ j * vecCrossMoment P (X s) (X s) * (C₀ j)ᵀ) 1 1 = 2 := by
      simp only [Matrix.add_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
        C₀, M]
      rw [hP00 s]
      norm_num
    simp_rw [hX0_11, zero_add, hint_s]
    rw [← timeMeasure_eq_nnvolume_restrict, integral_const, smul_eq_mul, Measure.real,
      timeMeasure_univ, ENNReal.coe_one, ENNReal.toReal_one, one_mul]
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, C₀, X₀, X, hnt, hW_cont, hsol, ?_⟩
  rw [hlhs, hrhs]; norm_num

end Witnesses

end ProbabilityTheory

end
end
