module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Topology.Instances.Matrix

/-!
# Continuous-Time CGNS Filter Riccati Equations and Filter Mean Linear ODE

Matrix-operator ODE infrastructure (Dyson-series linear ODE existence/uniqueness and Lyapunov
differential congruence) together with the continuous-time Conditional Gaussian Nonlinear System
(CGNS) forward filter Riccati differential equation and forward filter mean linear ODE:
uniqueness on `[t₀, t₁]` and `[t₀, ∞)`, symmetry propagation, positive semidefiniteness and
strict positive-definiteness invariance, and global existence on `[t₀, T]` and `[t₀, ∞)`.

## Main definitions

- `PaperLib.ProbabilityTheory.cgnsContFilterGain`: continuous-time CGNS filter gain
  $K(t) = R(t) A_1(t)^\top Q_X(t)^{-1}$.
- `PaperLib.ProbabilityTheory.cgnsFilterRiccatiRHS`,
  `PaperLib.ProbabilityTheory.IsCGNSFilterRiccatiOn`: right-hand side and solution predicate for
  the continuous-time CGNS filter covariance Riccati ODE.
- `PaperLib.ProbabilityTheory.cgnsFilterMeanRHS`,
  `PaperLib.ProbabilityTheory.IsCGNSFilterMeanOn`: right-hand side and solution predicate for the
  continuous-time CGNS filter mean linear ODE.

## Main results

- `PaperLib.ProbabilityTheory.nonneg_toEuclideanCLM_iff_posSemidef`,
  `PaperLib.ProbabilityTheory.hasDerivWithinAt_toEuclideanCLM_iff`,
  `PaperLib.ProbabilityTheory.eqOn_Icc_of_hasDerivWithinAt_linearCLM`,
  `PaperLib.ProbabilityTheory.exists_hasDerivWithinAt_linearCLM_Icc`,
  `PaperLib.ProbabilityTheory.exists_lyapunovCongruence_Icc`.
- `PaperLib.ProbabilityTheory.eqOn_Icc_of_isCGNSFilterRiccatiOn`,
  `PaperLib.ProbabilityTheory.eqOn_Ici_of_isCGNSFilterRiccatiOn`,
  `PaperLib.ProbabilityTheory.isSymm_of_isCGNSFilterRiccatiOn`,
  `PaperLib.ProbabilityTheory.posSemidef_of_isCGNSFilterRiccatiOn`,
  `PaperLib.ProbabilityTheory.posDef_of_isCGNSFilterRiccatiOn`,
  `PaperLib.ProbabilityTheory.exists_posSemidef_cgnsFilterRiccati_Icc`,
  `PaperLib.ProbabilityTheory.exists_posSemidef_cgnsFilterRiccati_Ici`.
- `PaperLib.ProbabilityTheory.eqOn_Icc_of_isCGNSFilterMeanOn`,
  `PaperLib.ProbabilityTheory.exists_isCGNSFilterMeanOn_Icc`.

## References

- R. S. Liptser and A. N. Shiryayev, *Statistics of Random Processes II*, Applications of
  Mathematics, Vol. 6, Springer, New York, 1978. DOI: 10.1007/978-1-4757-4293-0
- A. Bain and D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied
  Probability, Vol. 60, Springer, New York, 2008. DOI: 10.1007/978-0-387-76896-0
-/

public section

open Filter Matrix Set Topology
open scoped NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 0. Matrix–Operator Bridges and Time-Dependent Linear/Lyapunov ODE Helpers -/

section InternalODE

private noncomputable abbrev toCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A

private noncomputable abbrev ofCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm T

/-- Loewner cone equivalence between operator nonnegativity of `Matrix.toEuclideanCLM A` and
matrix positive semidefiniteness `A.PosSemidef`. -/
lemma nonneg_toEuclideanCLM_iff_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ≤ Matrix.toEuclideanCLM (𝕜 := ℝ) A ↔
      A.PosSemidef := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ← Matrix.isPositive_toEuclideanLin_iff]
  refine ⟨fun hA ↦ ⟨fun x y ↦ hA.isSymmetric x y, fun x ↦ ?_⟩,
    fun hA ↦ ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun x ↦ ?_⟩⟩
  · change 0 ≤ ⟪A.toEuclideanLin x, x⟫
    simpa only [RCLike.re_to_real, Matrix.toEuclideanCLM_apply] using hA.inner_nonneg_left x
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    congr 1; exact (Matrix.isPositive_toEuclideanLin_iff.mp hA).isHermitian.isSymm.eq
  · change 0 ≤ RCLike.re ⟪A.toEuclideanLin x, x⟫
    simpa only [RCLike.re_to_real] using hA.inner_nonneg_left x

private lemma isSelfAdjoint_toCLM_iff_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    IsSelfAdjoint (toCLM A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ↔ A.IsSymm := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, toCLM, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun h ↦ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective h, fun h ↦ by rw [h]⟩

/-- Equivalence between operator differentiation of `fun u ↦ Matrix.toEuclideanCLM (R u)` and
entrywise differentiation of `R`. -/
lemma hasDerivWithinAt_toEuclideanCLM_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ → Matrix ι ι ℝ} {R' : Matrix ι ι ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (R u))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) R') s t ↔
      ∀ i j, HasDerivWithinAt (fun u ↦ R u i j) (R' i j) s t := by
  constructor
  · intro h i j
    let ev : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.basisFun ι ℝ j))
    have hev (A : Matrix ι ι ℝ) : ev (toCLM A) = A i j := by
      simp [ev, toCLM, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    simpa only [Function.comp_def, hev] using ev.hasFDerivAt.comp_hasDerivWithinAt t h
  · intro h
    have hexp (A : Matrix ι ι ℝ) :
        toCLM A = ∑ i : ι, ∑ j : ι, A i j • toCLM (Matrix.single i j 1) := by
      have hA : A = ∑ i : ι, ∑ j : ι, A i j • Matrix.single i j (1 : ℝ) := by
        ext p q; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
      conv_lhs => rw [hA]
      dsimp only [toCLM]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul]
    rw [show (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (R u)) =
        fun u ↦ ∑ i : ι, ∑ j : ι, R u i j • toCLM (Matrix.single i j 1)
      from funext fun u ↦ hexp (R u), show Matrix.toEuclideanCLM (𝕜 := ℝ) R' =
        ∑ i : ι, ∑ j : ι, R' i j • toCLM (Matrix.single i j 1) from hexp R']
    exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (toCLM (Matrix.single i j 1))

private lemma continuousOn_toCLM_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ → Matrix ι ι ℝ} {s : Set ℝ} :
    ContinuousOn (fun u ↦ toCLM (R u)) s ↔ ContinuousOn R s :=
  ⟨fun h ↦ by
    simpa only [Function.comp_def, StarAlgEquiv.symm_apply_apply] using
      Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn h,
   fun h ↦ Matrix.continuous_toEuclideanCLM.comp_continuousOn h⟩

private lemma continuousOn_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℝ → Matrix ι ι ℝ} {s : Set ℝ} (hQ : ContinuousOn Q s) (hdet : ∀ t ∈ s, (Q t).det ≠ 0) :
    ContinuousOn (fun t ↦ (Q t)⁻¹) s := fun t ht ↦
  ((continuousAt_matrix_inv (Q t) (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdet t ht))).continuousWithinAt).comp
    (hQ t ht) (Set.mapsTo_univ _ _)

private lemma hasDerivWithinAt_clm_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U V : ℝ → (H →L[ℝ] H)} {U' V' : H →L[ℝ] H} {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' s t) (hV : HasDerivWithinAt V V' s t) :
    HasDerivWithinAt (fun u ↦ U u ∘L V u) (U' ∘L V t + U t ∘L V') s t :=
  ((ContinuousLinearMap.compL ℝ H H H).hasDerivWithinAt_of_bilinear hU hV).congr_deriv
    (by simp [add_comm])

private lemma hasDerivWithinAt_clm_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {U : ℝ → (H →L[ℝ] H)} {U' : H →L[ℝ] H}
    {s : Set ℝ} {t : ℝ} (hU : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun u ↦ (U u).adjoint) U'.adjoint s t :=
  ({ toFun := ContinuousLinearMap.adjoint, map_add' := map_add _,
     map_smul' := fun _ _ ↦ by simp, cont := ContinuousLinearMap.adjoint.continuous } :
    (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H)).hasFDerivAt.comp_hasDerivWithinAt t hU

private lemma hasDerivWithinAt_clm_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : ℝ → (H →L[ℝ] H)} {U' : H →L[ℝ] H} {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' s t) (x : H) :
    HasDerivWithinAt (fun u ↦ ⟪x, U u x⟫) ⟪x, U' x⟫ s t :=
  ((innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)).hasFDerivAt.comp_hasDerivWithinAt t hU

private lemma monotoneOn_of_hasDerivWithinAt_nonneg {s : Set ℝ} (hs : Convex ℝ s)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ s, HasDerivWithinAt g (g' t) s t)
    (hg' : ∀ t ∈ interior s, 0 ≤ g' t) : MonotoneOn g s :=
  monotoneOn_of_deriv_nonneg hs (fun t ht ↦ (hg t ht).continuousWithinAt)
    (fun t ht ↦ ((hg t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
    fun t ht ↦ by
      rw [(((hg t (interior_subset ht)).mono interior_subset).hasDerivAt
        (isOpen_interior.mem_nhds ht)).deriv]
      exact hg' t ht

private def clampIcc (a b s : ℝ) : ℝ := max a (min s b)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clampIcc a b s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clampIcc_eq {a b s : ℝ} (hs : s ∈ Icc a b) : clampIcc a b s = s := by
  simp only [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

/-- Uniqueness for time-varying affine linear ODEs $\dot{x}(t) = A(t)x(t) + f(t)$ on `[t₀, t₁]`.
-/
theorem eqOn_Icc_of_hasDerivWithinAt_linearCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t₀ t₁ : ℝ} {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Icc t₀ t₁)) {f x y : ℝ → X}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t) + f t) (Icc t₀ t₁) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t) + f t) (Icc t₀ t₁) t) (h0 : x t₀ = y t₀) :
    EqOn x y (Icc t₀ t₁) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hLip : ∀ t ∈ Ico t₀ t₁,
      LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ (fun z : X ↦ A t z + f t) univ :=
    fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
      exact ((A t).le_opNorm _).trans <| mul_le_mul_of_nonneg_right
        ((hC t (Ico_subset_Icc_self ht)).trans (le_max_left C 0)) (norm_nonneg _)
  have hright {z : ℝ → X}
      (hz : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z (A t (z t) + f t) (Icc t₀ t₁) t) :
      ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt z (A t (z t) + f t) (Ici t) t := fun t ht ↦
    (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)
  exact ODE_solution_unique_of_mem_Icc_right hLip (fun t ht ↦ (hx t ht).continuousWithinAt)
    (hright hx) (fun _ _ ↦ mem_univ _) (fun t ht ↦ (hy t ht).continuousWithinAt)
    (hright hy) (fun _ _ ↦ mem_univ _) h0

/-- Dyson-series existence for time-varying affine linear ODEs $\dot{x}(t) = A(t)x(t) + f(t)$ on
`[t₀, t₁]`. -/
theorem exists_hasDerivWithinAt_linearCLM_Icc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {A : ℝ → (X →L[ℝ] X)}
    (hA : ContinuousOn A (Icc t₀ t₁)) {f : ℝ → X} (hf : ContinuousOn f (Icc t₀ t₁)) (x₀ : X) :
    ∃ x : ℝ → X, x t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t) + f t) (Icc t₀ t₁) t := by
  let φ : ℝ → ℝ := fun u ↦ clampIcc t₀ t₁ (t₀ + u)
  have hφ_cont : Continuous φ :=
    (continuous_const.max (continuous_id.min continuous_const)).comp
      (continuous_const.add continuous_id)
  let M : ℝ → (X →L[ℝ] X) := fun u ↦ A (φ u)
  let g : ℝ → X := fun u ↦ f (φ u)
  have hM := hA.comp_continuous hφ_cont (fun u ↦ clampIcc_mem ht (t₀ + u))
  have hg := hf.comp_continuous hφ_cont (fun u ↦ clampIcc_mem ht (t₀ + u))
  let x : ℝ → X := fun t ↦ TauCeti.dysonSeriesLeft M (t - t₀)
    (x₀ + ∫ s in (0 : ℝ)..(t - t₀), TauCeti.dysonSeries (-M) s (g s))
  refine ⟨x, by simp [x], fun t ht' ↦ ?_⟩
  have hd : HasDerivAt x (M (t - t₀) (x t) + g (t - t₀)) t := by
    simpa only [x, Function.comp_def, one_smul] using
      (TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM hg x₀ (t - t₀)).scomp
        t ((hasDerivAt_id' t).sub_const t₀)
  exact hd.hasDerivWithinAt.congr_deriv <| by simp only [M, g, φ, add_sub_cancel, clampIcc_eq ht']

private lemma exists_inv_linearOp_Ici {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {t₀ : ℝ} {M : ℝ → (H →L[ℝ] H)} (hM : ContinuousOn M (Ici t₀)) :
    ∃ U : ℝ → (H →L[ℝ] H), U t₀ = 1 ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt U (-(M t ∘L U t)) (Ici t₀) t) ∧
      (∀ t ∈ Ici t₀, IsUnit (U t)) ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt (fun s ↦ Ring.inverse (U s))
        (Ring.inverse (U t) ∘L M t) (Ici t₀) t) := by
  let p : ℝ → (H →L[ℝ] H) := fun u ↦ -M (max t₀ (t₀ + u))
  have hp : Continuous p := (hM.comp_continuous
    (continuous_const.max (continuous_const.add continuous_id))
    (fun u ↦ le_max_left t₀ (t₀ + u))).neg
  let U := fun t ↦ TauCeti.dysonSeriesLeft p (t - t₀)
  let V := fun t ↦ TauCeti.dysonSeries (-p) (t - t₀)
  have hp_eq {t : ℝ} (ht : t ∈ Ici t₀) : p (t - t₀) = -M t := by
    simp only [p, add_sub_cancel, max_eq_right ht]
  have hU_unit (t : ℝ) : IsUnit (U t) := TauCeti.isUnit_dysonSeriesLeft hp (t - t₀)
  have hinv_eq (t : ℝ) : Ring.inverse (U t) = V t := by
    calc Ring.inverse (U t) = (Ring.inverse (U t) * U t) * V t := by
          rw [mul_assoc, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp (t - t₀), mul_one]
      _ = V t := by rw [Ring.inverse_mul_cancel _ (hU_unit t), one_mul]
  refine ⟨U, by simp [U], fun t ht ↦ ?_, fun t _ ↦ hU_unit t, fun t ht ↦ ?_⟩
  · refine ((TauCeti.hasDerivAt_dysonSeriesLeft hp (t - t₀)).scomp t
      ((hasDerivAt_id' t).sub_const t₀)).hasDerivWithinAt.congr_deriv ?_
    simp only [U, hp_eq ht, one_smul, neg_mul, ContinuousLinearMap.mul_def]
  · rw [show (fun s ↦ Ring.inverse (U s)) = V from funext hinv_eq, hinv_eq t]
    refine ((TauCeti.hasDerivAt_dysonSeries hp.neg (t - t₀)).scomp t
      ((hasDerivAt_id' t).sub_const t₀)).hasDerivWithinAt.congr_deriv ?_
    simp only [V, Pi.neg_apply, hp_eq ht, one_smul, neg_neg, ContinuousLinearMap.mul_def]

/-- Congruence factorization and Loewner cone propagation for matrix Lyapunov differential
equations $\dot{D}(t) = M(t) D(t) + D(t) M(t)^\top + Q(t)$ on `[t₀, t₁]`. -/
theorem exists_lyapunovCongruence_Icc {ιY : Type*} [Fintype ιY] [DecidableEq ιY] {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {M Q D : ℝ → Matrix ιY ιY ℝ} (hM : ContinuousOn M (Icc t₀ t₁))
    (hQ_psd : ∀ t ∈ Icc t₀ t₁, (Q t).PosSemidef)
    (hD : ∀ t ∈ Icc t₀ t₁, ∀ i j,
      HasDerivWithinAt (fun u ↦ D u i j) ((M t * D t + D t * (M t)ᵀ + Q t) i j) (Icc t₀ t₁) t)
    (hD0 : (D t₀).PosSemidef) :
    ∃ (V W Z : ℝ → (EuclideanSpace ℝ ιY →L[ℝ] EuclideanSpace ℝ ιY)),
      (∀ s ∈ Icc t₀ t₁, IsUnit (V s) ∧ W s = Ring.inverse (V s) ∧
        Matrix.toEuclideanCLM (𝕜 := ℝ) (D s) = V s ∘L Z s ∘L (V s).adjoint) ∧
      (∀ u ∈ Icc t₀ t₁, HasDerivWithinAt Z
        (W u ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (Q u) ∘L (W u).adjoint) (Icc t₀ t₁) u) ∧
      (∀ s ∈ Icc t₀ t₁, (D s).PosSemidef) ∧ ((D t₀).PosDef → ∀ s ∈ Icc t₀ t₁, (D s).PosDef) := by
  let Mop := fun u ↦ -toCLM (M (clampIcc t₀ t₁ u))
  have hMop : ContinuousOn Mop (Ici t₀) := (Matrix.continuous_toEuclideanCLM.comp
    (hM.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (clampIcc_mem ht))).neg.continuousOn
  obtain ⟨V, hV0, hV_deriv, hV_unit, hVinv_deriv⟩ := exists_inv_linearOp_Ici hMop
  let W := fun u ↦ Ring.inverse (V u)
  let Z := fun u ↦ W u ∘L toCLM (D u) ∘L (W u).adjoint
  have hW0 : W t₀ = 1 := by simp [W, hV0]
  have hZ0 : Z t₀ = toCLM (D t₀) := by ext x; simp [Z, hW0, ContinuousLinearMap.adjoint_one]
  have hVW : ∀ s ∈ Icc t₀ t₁, V s ∘L W s = 1 := fun s hs ↦
    Ring.mul_inverse_cancel (V s) (hV_unit s hs.1)
  have hVWadj : ∀ s ∈ Icc t₀ t₁, (W s).adjoint ∘L (V s).adjoint = 1 := fun s hs ↦ by
    rw [← ContinuousLinearMap.adjoint_comp, hVW s hs, ContinuousLinearMap.adjoint_one]
  have hZ_deriv : ∀ u ∈ Icc t₀ t₁,
      HasDerivWithinAt Z (W u ∘L toCLM (Q u) ∘L (W u).adjoint) (Icc t₀ t₁) u := fun u hu ↦ by
    have hWu : HasDerivWithinAt W (-(W u ∘L toCLM (M u))) (Icc t₀ t₁) u := by
      simpa only [W, Mop, clampIcc_eq hu, ContinuousLinearMap.comp_neg] using
        (hVinv_deriv u hu.1).mono Icc_subset_Ici_self
    have hWadj : HasDerivWithinAt (fun r ↦ (W r).adjoint)
        (-((toCLM (M u)).adjoint ∘L (W u).adjoint)) (Icc t₀ t₁) u := by
      simpa only [map_neg, ContinuousLinearMap.adjoint_comp] using hasDerivWithinAt_clm_adjoint hWu
    have hRHS : toCLM (M u * D u + D u * (M u)ᵀ + Q u) =
        toCLM (M u) ∘L toCLM (D u) + toCLM (D u) ∘L (toCLM (M u)).adjoint + toCLM (Q u) := by
      ext x; simp only [toCLM, Matrix.adjoint_toEuclideanCLM,
        Matrix.conjTranspose_eq_transpose_of_trivial, map_add, map_mul,
        ContinuousLinearMap.mul_def, add_apply, ContinuousLinearMap.comp_apply]
    have hDu : HasDerivWithinAt (fun r ↦ toCLM (D r))
        (toCLM (M u) ∘L toCLM (D u) + toCLM (D u) ∘L (toCLM (M u)).adjoint + toCLM (Q u))
        (Icc t₀ t₁) u := hRHS ▸ hasDerivWithinAt_toEuclideanCLM_iff.mpr (hD u hu)
    refine (hasDerivWithinAt_clm_comp hWu (hasDerivWithinAt_clm_comp hDu hWadj)).congr_deriv ?_
    simp only [← ContinuousLinearMap.mul_def]; noncomm_ring
  have hZ_mono : ∀ x : EuclideanSpace ℝ ιY, ∀ s ∈ Icc t₀ t₁, ⟪x, toCLM (D t₀) x⟫ ≤ ⟪x, Z s x⟫ :=
    fun x s hs ↦ by
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
        (fun u hu ↦ hasDerivWithinAt_clm_inner_self (hZ_deriv u hu) x) fun u hu ↦ by
          simp only [ContinuousLinearMap.comp_apply]
          rw [← ContinuousLinearMap.adjoint_inner_left]
          exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
            ((nonneg_toEuclideanCLM_iff_posSemidef (Q u)).mpr
              (hQ_psd u (interior_subset hu)))).inner_nonneg_right _
      simpa only [hZ0] using hmono ⟨le_rfl, ht⟩ hs hs.1
  have hDs_eq : ∀ s ∈ Icc t₀ t₁, toCLM (D s) = V s ∘L Z s ∘L (V s).adjoint := fun s hs ↦ by
    ext x
    have hx1 : (W s).adjoint ((V s).adjoint x) = x := DFunLike.congr_fun (hVWadj s hs) x
    have hx2 : V s (W s (toCLM (D s) ((W s).adjoint ((V s).adjoint x)))) =
        toCLM (D s) ((W s).adjoint ((V s).adjoint x)) :=
      DFunLike.congr_fun (hVW s hs) (toCLM (D s) ((W s).adjoint ((V s).adjoint x)))
    dsimp only [Z, ContinuousLinearMap.comp_apply]; rw [hx2, hx1]
  have hD_symm : ∀ s ∈ Icc t₀ t₁, (D s).IsSymm := fun s hs ↦ by
    have h0sa : (toCLM (D t₀)).adjoint = toCLM (D t₀) := by
      rw [toCLM, Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
        hD0.isHermitian.isSymm.eq]
    have hZ0_eq : (Z t₀).adjoint = Z t₀ := by rw [hZ0, h0sa]
    have hZ_eq : (Z s).adjoint = Z s := by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · obtain rfl : s = t₀ := le_antisymm hs.2 hs.1; exact hZ0_eq
      · have hZ_deriv_sym : ∀ u ∈ Icc t₀ t₁, HasDerivWithinAt (fun r ↦ (Z r).adjoint)
            (W u ∘L toCLM (Q u) ∘L (W u).adjoint) (Icc t₀ t₁) u := fun u hu ↦ by
          refine (hasDerivWithinAt_clm_adjoint (hZ_deriv u hu)).congr_deriv ?_
          have hQsa : (toCLM (Q u)).adjoint = toCLM (Q u) := by
            rw [toCLM, Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
              (hQ_psd u hu).isHermitian.isSymm.eq]
          simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
            hQsa, ContinuousLinearMap.comp_assoc]
        have hZ_const := (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
          (fun u hu ↦ ((hZ_deriv u hu).sub (hZ_deriv_sym u hu)).differentiableWithinAt)
          (fun u hu ↦ by
            have hd : HasDerivWithinAt (Z - fun r ↦ (Z r).adjoint) 0 (Icc t₀ t₁) u :=
              ((hZ_deriv u hu).sub (hZ_deriv_sym u hu)).congr_deriv (sub_self _)
            rw [hd.hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hlt) u hu)]; simp)
          hs ⟨le_rfl, ht⟩
        exact (sub_eq_zero.mp (hZ_const.trans (sub_eq_zero.mpr hZ0_eq.symm))).symm
    rw [← isSelfAdjoint_toCLM_iff_isSymm, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
      hDs_eq s hs]
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hZ_eq, ContinuousLinearMap.comp_assoc]
  have hinner_Z_eq : ∀ s ∈ Icc t₀ t₁, ∀ y : EuclideanSpace ℝ ιY,
      ⟪(V s).adjoint y, Z s ((V s).adjoint y)⟫ = ⟪y, toCLM (D s) y⟫ := fun s hs y ↦ by
    have hWx : (W s).adjoint ((V s).adjoint y) = y := DFunLike.congr_fun (hVWadj s hs) y
    have hVWd : V s (W s (toCLM (D s) y)) = toCLM (D s) y :=
      DFunLike.congr_fun (hVW s hs) (toCLM (D s) y)
    simp only [Z, ContinuousLinearMap.comp_apply, hWx]
    rw [ContinuousLinearMap.adjoint_inner_left, hVWd]
  refine ⟨V, W, Z, fun s hs ↦ ⟨hV_unit s hs.1, rfl, hDs_eq s hs⟩, hZ_deriv, fun s hs ↦
    (nonneg_toEuclideanCLM_iff_posSemidef (D s)).mp <| ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_def'.mpr
        ⟨(isSelfAdjoint_toCLM_iff_isSymm _).mpr (hD_symm s hs), fun y ↦ by
          have h0nn := (ContinuousLinearMap.nonneg_iff_isPositive.mp
            ((nonneg_toEuclideanCLM_iff_posSemidef (D t₀)).mpr hD0)).inner_nonneg_right
            ((V s).adjoint y)
          rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
            ← hinner_Z_eq s hs y]
          exact h0nn.trans (hZ_mono ((V s).adjoint y) s hs)⟩),
    fun hD0_pd s hs ↦ Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr (hD_symm s hs), fun y hy ↦ ?_⟩⟩
  let yv : EuclideanSpace ℝ ιY := WithLp.toLp 2 y
  have hyv : yv ≠ 0 := fun h ↦ hy (congrArg WithLp.ofLp h)
  have hx : (V s).adjoint yv ≠ 0 := fun hx0 ↦ by
    have h1 : (W s).adjoint ((V s).adjoint yv) = yv := DFunLike.congr_fun (hVWadj s hs) yv
    rw [← h1, hx0, map_zero] at hyv; exact hyv rfl
  have hpos0 : 0 < ⟪(V s).adjoint yv, toCLM (D t₀) ((V s).adjoint yv)⟫ := by
    simpa only [toCLM, Matrix.inner_toEuclideanCLM, star_trivial] using
      hD0_pd.dotProduct_mulVec_pos (fun h ↦ hx (WithLp.ofLp_injective 2 h))
  have hpos := lt_of_lt_of_le hpos0 (hZ_mono ((V s).adjoint yv) s hs)
  rw [hinner_Z_eq s hs yv] at hpos
  simpa only [toCLM, Matrix.inner_toEuclideanCLM, star_trivial] using hpos

end InternalODE

/-! ### 1. Continuous-Time CGNS Filter Riccati ODE -/

section FilterRiccati

variable {ιX ιY : Type*}

/-- Continuous-time CGNS filter gain $K(t) = R(t) A_1(t)^\top Q_X(t)^{-1}$. -/
noncomputable def cgnsContFilterGain [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (R : Matrix ιY ιY ℝ) : Matrix ιY ιX ℝ :=
  R * A₁ᵀ * Q_X⁻¹

lemma cgnsContFilterGain_def [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (R : Matrix ιY ιY ℝ) :
    cgnsContFilterGain A₁ Q_X R = R * A₁ᵀ * Q_X⁻¹ := by rfl

@[grind =] lemma cgnsContFilterGain_apply [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (R : Matrix ιY ιY ℝ) (i : ιY) (j : ιX) :
    cgnsContFilterGain A₁ Q_X R i j = (R * A₁ᵀ * Q_X⁻¹) i j := by rfl

/-- Right-hand side of the continuous-time CGNS filter covariance Riccati ODE. -/
noncomputable def cgnsFilterRiccatiRHS [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    (A₁ : ℝ → Matrix ιX ιY ℝ) (Q_X : ℝ → Matrix ιX ιX ℝ) (a₁ Q_Y : ℝ → Matrix ιY ιY ℝ)
    (t : ℝ) (R : Matrix ιY ιY ℝ) : Matrix ιY ιY ℝ :=
  a₁ t * R + R * (a₁ t)ᵀ + Q_Y t - R * (A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t * R

lemma cgnsFilterRiccatiRHS_def [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    (A₁ : ℝ → Matrix ιX ιY ℝ) (Q_X : ℝ → Matrix ιX ιX ℝ) (a₁ Q_Y : ℝ → Matrix ιY ιY ℝ)
    (t : ℝ) (R : Matrix ιY ιY ℝ) : cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y t R =
      a₁ t * R + R * (a₁ t)ᵀ + Q_Y t - R * (A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t * R := by rfl

@[grind =] lemma cgnsFilterRiccatiRHS_apply [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    (A₁ : ℝ → Matrix ιX ιY ℝ) (Q_X : ℝ → Matrix ιX ιX ℝ) (a₁ Q_Y : ℝ → Matrix ιY ιY ℝ)
    (t : ℝ) (R : Matrix ιY ιY ℝ) (i j : ιY) : cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y t R i j =
      (a₁ t * R + R * (a₁ t)ᵀ + Q_Y t - R * (A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t * R) i j := by rfl

/-- Predicate expressing that `R` solves the continuous-time CGNS filter Riccati ODE on `s`. -/
@[expose] def IsCGNSFilterRiccatiOn [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    (A₁ : ℝ → Matrix ιX ιY ℝ) (Q_X : ℝ → Matrix ιX ιX ℝ) (a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i j,
    HasDerivWithinAt (fun u ↦ R u i j) (cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y t (R t) i j) s t

@[grind =] lemma isCGNSFilterRiccatiOn_iff [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ}
    {s : Set ℝ} :
    IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R s ↔ ∀ t ∈ s, ∀ i j,
      HasDerivWithinAt (fun u ↦ R u i j) (cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y t (R t) i j) s t :=
  Iff.rfl

/-- Any solution of the continuous-time CGNS filter Riccati ODE on `s` is continuous on `s`. -/
theorem IsCGNSFilterRiccatiOn.continuousOn [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ}
    {s : Set ℝ} (hR : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R s) : ContinuousOn R s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j t ht ↦ (hR t ht i j).continuousWithinAt

/-- Restriction of a continuous-time CGNS filter Riccati solution to a subset `s ⊆ t`. -/
theorem IsCGNSFilterRiccatiOn.mono [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ}
    {s t : Set ℝ} (hR : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R t) (hst : s ⊆ t) :
    IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R s := fun u hu i j ↦ (hR u (hst hu) i j).mono hst

private lemma continuousOn_obsGram [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {s : Set ℝ}
    (hA₁ : ContinuousOn A₁ s) (hQX : ContinuousOn Q_X s) (hQX_pd : ∀ t ∈ s, (Q_X t).PosDef) :
    ContinuousOn (fun t ↦ toCLM ((A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t)) s := by
  rw [continuousOn_toCLM_iff]
  exact (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
    (((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      ((continuous_id.matrix_transpose.comp_continuousOn hA₁).prodMk
        (continuousOn_matrix_inv hQX fun t ht ↦ (hQX_pd t ht).det_pos.ne'))).prodMk hA₁)

private lemma posSemidef_obsGram [Fintype ιX] [DecidableEq ιX] [Finite ιY] {A₁ : Matrix ιX ιY ℝ}
    {Q_X : Matrix ιX ιX ℝ} (hQX : Q_X.PosDef) : (A₁ᵀ * Q_X⁻¹ * A₁).PosSemidef := by
  let _ := Fintype.ofFinite ιY
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hQX.inv.posSemidef.mul_mul_conjTranspose_same A₁ᵀ

private noncomputable def opRiccatiRHS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A R S : ℝ → (H →L[ℝ] H)) (t : ℝ) (Y : H →L[ℝ] H) : H →L[ℝ] H :=
  R t + A t ∘L Y + Y ∘L (A t).adjoint - Y ∘L S t ∘L Y

private lemma norm_opRiccatiRHS_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A R S : ℝ → (H →L[ℝ] H)) (t : ℝ) {M_A M_S B : ℝ}
    (hMA : ‖A t‖ ≤ M_A) (hMS : ‖S t‖ ≤ M_S) {U V : H →L[ℝ] H} (hU : ‖U‖ ≤ B) (hV : ‖V‖ ≤ B) :
    ‖opRiccatiRHS A R S t U - opRiccatiRHS A R S t V‖ ≤ (2 * M_A + 2 * B * M_S) * ‖U - V‖ := by
  have hdiff : opRiccatiRHS A R S t U - opRiccatiRHS A R S t V =
      A t ∘L (U - V) + (U - V) ∘L (A t).adjoint -
        ((U - V) ∘L S t ∘L U + V ∘L S t ∘L (U - V)) := by
    simp only [opRiccatiRHS, ← ContinuousLinearMap.mul_def]; noncomm_ring
  rw [hdiff]; have h0 : 0 ≤ ‖U - V‖ := norm_nonneg _
  have h1 := ContinuousLinearMap.opNorm_comp_le (A t) (U - V)
  have h2 := ContinuousLinearMap.opNorm_comp_le (U - V) (A t).adjoint
  rw [ContinuousLinearMap.adjoint.norm_map] at h2
  have h3 := (ContinuousLinearMap.opNorm_comp_le (U - V) (S t ∘L U)).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (S t) U) h0)
  have h4 := (ContinuousLinearMap.opNorm_comp_le V (S t ∘L (U - V))).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (S t) (U - V)) (norm_nonneg V))
  have h3' : ‖U - V‖ * (‖S t‖ * ‖U‖) ≤ ‖U - V‖ * (M_S * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hMS hU (norm_nonneg _) ((norm_nonneg _).trans hMS)) h0
  have h4' : ‖V‖ * (‖S t‖ * ‖U - V‖) ≤ B * (M_S * ‖U - V‖) :=
    mul_le_mul hV (mul_le_mul_of_nonneg_right hMS h0) (by positivity) ((norm_nonneg _).trans hU)
  linarith [norm_sub_le (A t ∘L (U - V) + (U - V) ∘L (A t).adjoint)
      ((U - V) ∘L S t ∘L U + V ∘L S t ∘L (U - V)),
    norm_add_le (A t ∘L (U - V)) ((U - V) ∘L (A t).adjoint),
    norm_add_le ((U - V) ∘L S t ∘L U) (V ∘L S t ∘L (U - V)),
    mul_le_mul_of_nonneg_right hMA h0]

private lemma isCGNSFilterRiccatiOn_iff_op [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    [DecidableEq ιY] {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ}
    {a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ} {s : Set ℝ} :
    IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R s ↔ ∀ t ∈ s, HasDerivWithinAt (fun u ↦ toCLM (R u))
      (opRiccatiRHS (fun u ↦ toCLM (a₁ u)) (fun u ↦ toCLM (Q_Y u))
        (fun u ↦ toCLM ((A₁ u)ᵀ * (Q_X u)⁻¹ * A₁ u)) t (toCLM (R t))) s t := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [← hasDerivWithinAt_toEuclideanCLM_iff]
  change HasDerivWithinAt (fun u ↦ toCLM (R u)) (toCLM _) s t ↔ _
  have hRHS : toCLM (cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y t (R t)) =
      opRiccatiRHS (fun u ↦ toCLM (a₁ u)) (fun u ↦ toCLM (Q_Y u))
        (fun u ↦ toCLM ((A₁ u)ᵀ * (Q_X u)⁻¹ * A₁ u)) t (toCLM (R t)) := by
    rw [cgnsFilterRiccatiRHS_def, opRiccatiRHS,
      show R t * (A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t * R t =
        R t * ((A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t) * R t by simp only [Matrix.mul_assoc],
      toCLM, Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [map_sub, map_add, map_mul, ContinuousLinearMap.mul_def]
    ext x; simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply]; abel_nf
  rw [hRHS]

/-- Uniqueness of CGNS filter Riccati solutions on `[t₀, t₁]`. -/
theorem eqOn_Icc_of_isCGNSFilterRiccatiOn [Fintype ιX] [DecidableEq ιX] [Fintype ιY] {t₀ t₁ : ℝ}
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R₁ R₂ : ℝ → Matrix ιY ιY ℝ}
    (hA₁ : ContinuousOn A₁ (Icc t₀ t₁)) (hQX : ContinuousOn Q_X (Icc t₀ t₁))
    (ha₁ : ContinuousOn a₁ (Icc t₀ t₁)) (hQX_pd : ∀ t ∈ Icc t₀ t₁, (Q_X t).PosDef)
    (hR₁ : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R₁ (Icc t₀ t₁))
    (hR₂ : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R₂ (Icc t₀ t₁)) (h0 : R₁ t₀ = R₂ t₀) :
    EqOn R₁ R₂ (Icc t₀ t₁) := by
  classical
  let A := fun t ↦ toCLM (a₁ t); let Qop := fun t ↦ toCLM (Q_Y t)
  let S := fun t ↦ toCLM ((A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t)
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_toCLM_iff.mpr ha₁)
  obtain ⟨CS, hCS⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_obsGram hA₁ hQX hQX_pd)
  obtain ⟨C₁, hC₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_toCLM_iff.mpr hR₁.continuousOn)
  obtain ⟨C₂, hC₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_toCLM_iff.mpr hR₂.continuousOn)
  set K : ℝ≥0 := ⟨2 * max CA 0 + 2 * max (max C₁ C₂) 0 * max CS 0, by positivity⟩
  have hLip : ∀ t ∈ Ico t₀ t₁,
      LipschitzOnWith K (opRiccatiRHS A Qop S t) (Metric.closedBall 0 (max (max C₁ C₂) 0)) :=
    fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_opRiccatiRHS_sub_le A Qop S t
        ((hCA t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
        ((hCS t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
        (mem_closedBall_zero_iff.mp hU) (mem_closedBall_zero_iff.mp hV)
  have hright {Y : ℝ → (EuclideanSpace ℝ ιY →L[ℝ] EuclideanSpace ℝ ιY)}
      (hY : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt Y (opRiccatiRHS A Qop S t (Y t)) (Icc t₀ t₁) t) :
      ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt Y (opRiccatiRHS A Qop S t (Y t)) (Ici t) t := fun t ht ↦
    (hY t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)
  have heq := ODE_solution_unique_of_mem_Icc_right hLip
    (continuousOn_toCLM_iff.mpr hR₁.continuousOn) (hright (isCGNSFilterRiccatiOn_iff_op.mp hR₁))
    (fun t ht ↦ mem_closedBall_zero_iff.mpr <|
      (hC₁ t (Ico_subset_Icc_self ht)).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (continuousOn_toCLM_iff.mpr hR₂.continuousOn) (hright (isCGNSFilterRiccatiOn_iff_op.mp hR₂))
    (fun t ht ↦ mem_closedBall_zero_iff.mpr <|
      (hC₂ t (Ico_subset_Icc_self ht)).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (congrArg (toCLM (ι := ιY)) h0)
  intro t ht; exact (Matrix.toEuclideanCLM (n := ιY) (𝕜 := ℝ)).injective (heq ht)

/-- Uniqueness of CGNS filter Riccati solutions on `[t₀, ∞)`. -/
theorem eqOn_Ici_of_isCGNSFilterRiccatiOn [Fintype ιX] [DecidableEq ιX] [Fintype ιY] {t₀ : ℝ}
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R₁ R₂ : ℝ → Matrix ιY ιY ℝ}
    (hA₁ : ContinuousOn A₁ (Ici t₀)) (hQX : ContinuousOn Q_X (Ici t₀))
    (ha₁ : ContinuousOn a₁ (Ici t₀)) (hQX_pd : ∀ t ∈ Ici t₀, (Q_X t).PosDef)
    (hR₁ : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R₁ (Ici t₀))
    (hR₂ : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R₂ (Ici t₀)) (h0 : R₁ t₀ = R₂ t₀) :
    EqOn R₁ R₂ (Ici t₀) :=
  fun _ ht ↦ eqOn_Icc_of_isCGNSFilterRiccatiOn (hA₁.mono Icc_subset_Ici_self)
    (hQX.mono Icc_subset_Ici_self) (ha₁.mono Icc_subset_Ici_self) (fun s hs ↦ hQX_pd s hs.1)
    (hR₁.mono Icc_subset_Ici_self) (hR₂.mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

/-- Symmetry propagates forward along any CGNS filter Riccati solution on `[t₀, t₁]`. -/
theorem isSymm_of_isCGNSFilterRiccatiOn [Fintype ιX] [DecidableEq ιX] [Fintype ιY] {t₀ t₁ : ℝ}
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ}
    (hA₁ : ContinuousOn A₁ (Icc t₀ t₁)) (hQX : ContinuousOn Q_X (Icc t₀ t₁))
    (ha₁ : ContinuousOn a₁ (Icc t₀ t₁)) (hQX_pd : ∀ t ∈ Icc t₀ t₁, (Q_X t).PosDef)
    (hQY_symm : ∀ t ∈ Icc t₀ t₁, (Q_Y t).IsSymm)
    (hR : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Icc t₀ t₁))
    (h0 : (R t₀).IsSymm) : ∀ t ∈ Icc t₀ t₁, (R t).IsSymm := by
  have hRT : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y (fun t ↦ (R t)ᵀ) (Icc t₀ t₁) :=
    fun t ht i j ↦ by
      refine (hR t ht j i).congr_deriv ?_
      have hAlg : (cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y t (R t))ᵀ =
          cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y t (R t)ᵀ := by
        simp only [cgnsFilterRiccatiRHS_def, Matrix.transpose_sub, Matrix.transpose_add,
          Matrix.transpose_mul, Matrix.transpose_transpose, (hQY_symm t ht).eq,
          (hQX_pd t ht).inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
        rw [add_comm ((R t)ᵀ * (a₁ t)ᵀ) (a₁ t * (R t)ᵀ)]
      exact congrArg (fun M : Matrix ιY ιY ℝ ↦ M i j) hAlg
  have heq := eqOn_Icc_of_isCGNSFilterRiccatiOn hA₁ hQX ha₁ hQX_pd hRT hR h0.eq
  exact fun t ht ↦ Matrix.IsSymm.ext_iff.mpr fun i j ↦
    congrArg (fun M : Matrix ιY ιY ℝ ↦ M i j) (heq ht)

private lemma posSemidef_and_posDef_of_isCGNSFilterRiccatiOn [Fintype ιX] [DecidableEq ιX]
    [Fintype ιY] {t₀ t₁ : ℝ} {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ}
    {a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ} (hA₁ : ContinuousOn A₁ (Icc t₀ t₁))
    (hQX : ContinuousOn Q_X (Icc t₀ t₁)) (ha₁ : ContinuousOn a₁ (Icc t₀ t₁))
    (hQX_pd : ∀ t ∈ Icc t₀ t₁, (Q_X t).PosDef) (hQY_psd : ∀ t ∈ Icc t₀ t₁, (Q_Y t).PosSemidef)
    (hR : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Icc t₀ t₁)) (h0 : (R t₀).PosSemidef) :
    (∀ t ∈ Icc t₀ t₁, (R t).PosSemidef) ∧ ((R t₀).PosDef → ∀ t ∈ Icc t₀ t₁, (R t).PosDef) := by
  classical
  by_cases ht : t₀ ≤ t₁
  · have hR_symm := isSymm_of_isCGNSFilterRiccatiOn hA₁ hQX ha₁ hQX_pd
      (fun t ht' ↦ (hQY_psd t ht').isHermitian.isSymm) hR h0.isHermitian.isSymm
    let S_obs := fun t ↦ (A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t
    let M := fun t ↦ a₁ t - (2⁻¹ : ℝ) • (R t * S_obs t)
    have hM_cont : ContinuousOn M (Icc t₀ t₁) := ha₁.sub
      (((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
        (hR.continuousOn.prodMk
          (continuousOn_toCLM_iff.mp (continuousOn_obsGram hA₁ hQX hQX_pd)))).const_smul
        (2⁻¹ : ℝ))
    have hD : ∀ t ∈ Icc t₀ t₁, ∀ i j, HasDerivWithinAt (fun u ↦ R u i j)
        ((M t * R t + R t * (M t)ᵀ + Q_Y t) i j) (Icc t₀ t₁) t := fun t ht_mem i j ↦ by
      refine (hR t ht_mem i j).congr_deriv ?_
      have hRt_sym : (R t)ᵀ = R t := (hR_symm t ht_mem).eq
      have hSt_sym : (S_obs t)ᵀ = S_obs t :=
        (posSemidef_obsGram (hQX_pd t ht_mem)).isHermitian.isSymm.eq
      have hAlg : M t * R t + R t * (M t)ᵀ + Q_Y t =
          cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y t (R t) := by
        dsimp only [M]
        rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub, Matrix.transpose_smul,
          Matrix.transpose_mul, hRt_sym, hSt_sym, Matrix.smul_mul, Matrix.mul_smul]
        ext p q; simp only [cgnsFilterRiccatiRHS_def, S_obs, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]; ring
      rw [hAlg]
    obtain ⟨_, _, _, _, _, hpsd, hpd⟩ := exists_lyapunovCongruence_Icc ht hM_cont hQY_psd hD h0
    exact ⟨hpsd, hpd⟩
  · exact ⟨fun _ ht' ↦ False.elim (ht (ht'.1.trans ht'.2)),
      fun _ _ ht' ↦ False.elim (ht (ht'.1.trans ht'.2))⟩

/-- Positive semidefiniteness propagates forward along any CGNS filter Riccati solution on
`[t₀, t₁]`. -/
theorem posSemidef_of_isCGNSFilterRiccatiOn [Fintype ιX] [DecidableEq ιX] [Fintype ιY] {t₀ t₁ : ℝ}
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ}
    (hA₁ : ContinuousOn A₁ (Icc t₀ t₁)) (hQX : ContinuousOn Q_X (Icc t₀ t₁))
    (ha₁ : ContinuousOn a₁ (Icc t₀ t₁)) (hQX_pd : ∀ t ∈ Icc t₀ t₁, (Q_X t).PosDef)
    (hQY_psd : ∀ t ∈ Icc t₀ t₁, (Q_Y t).PosSemidef)
    (hR : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Icc t₀ t₁)) (h0 : (R t₀).PosSemidef) :
    ∀ t ∈ Icc t₀ t₁, (R t).PosSemidef :=
  (posSemidef_and_posDef_of_isCGNSFilterRiccatiOn hA₁ hQX ha₁ hQX_pd hQY_psd hR h0).1

/-- Strict positive-definiteness preservation along continuous-time CGNS filter Riccati
solutions. -/
theorem posDef_of_isCGNSFilterRiccatiOn [Fintype ιX] [DecidableEq ιX] [Fintype ιY] {t₀ t₁ : ℝ}
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R : ℝ → Matrix ιY ιY ℝ}
    (hA₁ : ContinuousOn A₁ (Icc t₀ t₁)) (hQX : ContinuousOn Q_X (Icc t₀ t₁))
    (ha₁ : ContinuousOn a₁ (Icc t₀ t₁)) (hQX_pd : ∀ t ∈ Icc t₀ t₁, (Q_X t).PosDef)
    (hQY_psd : ∀ t ∈ Icc t₀ t₁, (Q_Y t).PosSemidef)
    (hR : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Icc t₀ t₁)) (h0 : (R t₀).PosDef) :
    ∀ t ∈ Icc t₀ t₁, (R t).PosDef :=
  (posSemidef_and_posDef_of_isCGNSFilterRiccatiOn hA₁ hQX ha₁ hQX_pd hQY_psd hR h0.posSemidef).2 h0

private lemma exists_apriori_bound_cgnsFilterRiccati [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    [DecidableEq ιY] {t₀ T : ℝ} (hT : t₀ ≤ T) {A₁ : ℝ → Matrix ιX ιY ℝ}
    {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y : ℝ → Matrix ιY ιY ℝ}
    (hA₁ : ContinuousOn A₁ (Icc t₀ T)) (hQX : ContinuousOn Q_X (Icc t₀ T))
    (ha₁ : ContinuousOn a₁ (Icc t₀ T)) (hQY : ContinuousOn Q_Y (Icc t₀ T))
    (hQX_pd : ∀ t ∈ Icc t₀ T, (Q_X t).PosDef) (hQY_psd : ∀ t ∈ Icc t₀ T, (Q_Y t).PosSemidef)
    {R₀ : Matrix ιY ιY ℝ} (hR₀ : R₀.PosSemidef) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {τ : ℝ} (_ : τ ∈ Icc t₀ T) {R : ℝ → Matrix ιY ιY ℝ},
      R t₀ = R₀ → IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Icc t₀ τ) →
        ∀ s ∈ Icc t₀ τ, ‖toCLM (R s)‖ ≤ M := by
  let Aop := fun s ↦ toCLM (a₁ (clampIcc t₀ T s))
  let Qop := fun s ↦ toCLM (Q_Y s)
  let S_obs := fun s ↦ (A₁ s)ᵀ * (Q_X s)⁻¹ * A₁ s
  let Sop := fun s ↦ toCLM (S_obs s)
  obtain ⟨V, hV0, hV_deriv, hV_unit, hVinv_deriv⟩ :=
    exists_inv_linearOp_Ici (M := fun s ↦ (Aop s).adjoint)
      (ContinuousLinearMap.adjoint.continuous.comp (Matrix.continuous_toEuclideanCLM.comp
        (ha₁.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
          (clampIcc_mem hT)))).continuousOn
  obtain ⟨CV0, hCV0⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    (fun s hs ↦ (hV_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
  obtain ⟨Cinv0, hCinv0⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    (fun s hs ↦ (hVinv_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
  obtain ⟨CR0, hCR0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_toCLM_iff.mpr hQY)
  set CV := max CV0 0; set Cinv := max Cinv0 0; set CR := max CR0 0
  set M := Cinv ^ 2 * (‖toCLM R₀‖ + (T - t₀) * (CV ^ 2 * CR))
  have hM0 : 0 ≤ M := by have : 0 ≤ T - t₀ := sub_nonneg.mpr hT; positivity
  refine ⟨M, hM0, fun {τ} hτ {R} hR0 hR s hs ↦ ?_⟩
  have hsub : Icc t₀ τ ⊆ Icc t₀ T := Icc_subset_Icc_right hτ.2
  have hR_psd := posSemidef_of_isCGNSFilterRiccatiOn (hA₁.mono hsub) (hQX.mono hsub)
    (ha₁.mono hsub) (fun u hu ↦ hQX_pd u (hsub hu)) (fun u hu ↦ hQY_psd u (hsub hu))
    hR (hR0 ▸ hR₀)
  let Y := fun u ↦ toCLM (R u); let W := fun u ↦ (V u).adjoint ∘L Y u ∘L V u
  have hW_deriv : ∀ u ∈ Icc t₀ τ,
      HasDerivWithinAt W ((V u).adjoint ∘L (Qop u - Y u ∘L Sop u ∘L Y u) ∘L V u) (Icc t₀ τ) u :=
    fun u hu ↦ by
      have hVu : HasDerivWithinAt V (-((toCLM (a₁ u)).adjoint ∘L V u)) (Icc t₀ τ) u := by
        simpa only [Aop, clampIcc_eq (hsub hu)] using (hV_deriv u hu.1).mono Icc_subset_Ici_self
      have hVadj : HasDerivWithinAt (fun r ↦ (V r).adjoint)
          (-((V u).adjoint ∘L toCLM (a₁ u))) (Icc t₀ τ) u :=
        (hasDerivWithinAt_clm_adjoint hVu).congr_deriv <| by
          simp only [map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      refine (hasDerivWithinAt_clm_comp hVadj
        (hasDerivWithinAt_clm_comp (isCGNSFilterRiccatiOn_iff_op.mp hR u hu) hVu)).congr_deriv ?_
      simp only [opRiccatiRHS, Qop, Sop, S_obs, ← ContinuousLinearMap.mul_def]; noncomm_ring
  have hTpos := ContinuousLinearMap.nonneg_iff_isPositive.mp
    ((nonneg_toEuclideanCLM_iff_posSemidef (R s)).mpr (hR_psd s hs))
  rw [(Y s).norm_eq_iSup_rayleighQuotient hTpos.isSymmetric]; refine ciSup_le fun y ↦ ?_
  by_cases hy : y = 0; · simp [hy, hM0]
  have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, abs_of_nonneg (div_nonneg (hTpos.inner_nonneg_left y) hy2.le),
    div_le_iff₀ hy2]
  set x := Ring.inverse (V s) y; let C_slope := CV ^ 2 * CR * ‖x‖ ^ 2
  let g' := fun u ↦ C_slope - ⟪x, ((V u).adjoint ∘L (Qop u - Y u ∘L Sop u ∘L Y u) ∘L V u) x⟫
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ τ) (g' := g')
    (fun u hu ↦ (((hasDerivAt_id' u).const_mul C_slope).hasDerivWithinAt.sub
      (hasDerivWithinAt_clm_inner_self (hW_deriv u hu) x)).congr_deriv (by simp [g']))
    (fun u hu ↦ by
      have hu' := interior_subset hu
      have hSnn : 0 ≤ ⟪Sop u (Y u (V u x)), Y u (V u x)⟫ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          ((nonneg_toEuclideanCLM_iff_posSemidef (S_obs u)).mpr
            (posSemidef_obsGram (hQX_pd u (hsub hu'))))).inner_nonneg_left _
      have hVux : ‖V u x‖ ≤ CV * ‖x‖ := ((V u).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((hCV0 u (hsub hu')).trans (le_max_left _ _)) (norm_nonneg x))
      have hQu : ‖Qop u‖ ≤ CR := (hCR0 u (hsub hu')).trans (le_max_left _ _)
      have hQle : ⟪Qop u (V u x), V u x⟫ ≤ ‖Qop u‖ * ‖V u x‖ ^ 2 := by
        have h0 := (Real.le_norm_self ⟪Qop u (V u x), V u x⟫).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((Qop u).le_opNorm (V u x)) (norm_nonneg _)))
        rwa [mul_assoc, ← sq] at h0
      have hsq : ‖V u x‖ ^ 2 ≤ (CV * ‖x‖) ^ 2 := by gcongr
      have hQbound : ⟪Qop u (V u x), V u x⟫ ≤ C_slope := by
        calc ⟪Qop u (V u x), V u x⟫ ≤ ‖Qop u‖ * ‖V u x‖ ^ 2 := hQle
          _ ≤ CR * (CV * ‖x‖) ^ 2 := by gcongr
          _ = C_slope := by simp only [C_slope]; ring
      have hEq : g' u =
          C_slope - (⟪Qop u (V u x), V u x⟫ - ⟪Sop u (Y u (V u x)), Y u (V u x)⟫) := by
        simp only [g', ContinuousLinearMap.comp_apply, sub_apply]
        rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right]
        congr 2; · rw [real_inner_comm]
        · rw [← ContinuousLinearMap.adjoint_inner_left,
            ((isSelfAdjoint_toCLM_iff_isSymm _).mpr
              (hR_psd u hu').isHermitian.isSymm).adjoint_eq,
            real_inner_comm]
      rw [hEq]; linarith)
  have hle := hmono ⟨le_rfl, hτ.1⟩ hs hs.1; simp only [Pi.sub_apply] at hle
  have hW0 : ⟪x, W t₀ x⟫ ≤ ‖toCLM R₀‖ * ‖x‖ ^ 2 := by
    have h1 := (Real.le_norm_self ⟪toCLM R₀ x, x⟫).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((toCLM R₀).le_opNorm x) (norm_nonneg x)))
    have hW0_eq : W t₀ x = toCLM R₀ x := by simp [W, Y, hV0, hR0, ContinuousLinearMap.adjoint_one]
    rw [hW0_eq, real_inner_comm]; rwa [mul_assoc, ← sq] at h1
  have hWs : ⟪x, W s x⟫ = ⟪Y s y, y⟫ := by
    simp only [W, ContinuousLinearMap.comp_apply]
    have hVinv : V s (Ring.inverse (V s) y) = y :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel (V s) (hV_unit s hs.1)) y
    rw [ContinuousLinearMap.adjoint_inner_right, hVinv, real_inner_comm]
  have hnormx : ‖x‖ ≤ Cinv * ‖y‖ := ((Ring.inverse (V s)).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right ((hCinv0 s (hsub hs)).trans (le_max_left _ _)) (norm_nonneg y))
  have hsT : s - t₀ ≤ T - t₀ := sub_le_sub_right (hsub hs).2 t₀
  calc ⟪Y s y, y⟫ ≤ ‖toCLM R₀‖ * ‖x‖ ^ 2 + (CV ^ 2 * CR * ‖x‖ ^ 2) * (s - t₀) := by
        rw [← hWs]; linarith
    _ ≤ (‖toCLM R₀‖ + (T - t₀) * (CV ^ 2 * CR)) * ‖x‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg CV) (le_max_right CR0 0)) (sq_nonneg ‖x‖)]
    _ ≤ (‖toCLM R₀‖ + (T - t₀) * (CV ^ 2 * CR)) * (Cinv * ‖y‖) ^ 2 := by gcongr
    _ = M * ‖y‖ ^ 2 := by simp only [M]; ring

private lemma glue_opRiccati_Icc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {A R S Y₁ Y₂ : ℝ → (H →L[ℝ] H)}
    (hY₁ : ∀ t ∈ Icc a b, HasDerivWithinAt Y₁ (opRiccatiRHS A R S t (Y₁ t)) (Icc a b) t)
    (hY₂ : ∀ t ∈ Icc b c, HasDerivWithinAt Y₂ (opRiccatiRHS A R S t (Y₂ t)) (Icc b c) t)
    (hb : Y₁ b = Y₂ b) :
    let Y : ℝ → (H →L[ℝ] H) := fun t ↦ if t ≤ b then Y₁ t else Y₂ t
    Y a = Y₁ a ∧ ∀ t ∈ Icc a c, HasDerivWithinAt Y (opRiccatiRHS A R S t (Y t)) (Icc a c) t := by
  classical
  intro Y; refine ⟨by simp [Y, hab], fun t ht ↦ ?_⟩
  have hEq1 : EqOn Y Y₁ (Icc a b) := fun s hs ↦ by simp [Y, hs.2]
  have hEq2 : EqOn Y Y₂ (Icc b c) := fun s hs ↦ by
    by_cases hsb : s ≤ b
    · have hs' : s = b := le_antisymm hsb hs.1; simp [Y, hs', hb]
    · simp [Y, hsb]
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · rw [hEq1 ⟨ht.1, hlt.le⟩]
    exact ((hY₁ t ⟨ht.1, hlt.le⟩).congr hEq1 (hEq1 ⟨ht.1, hlt.le⟩)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds hlt))
        fun s hs ↦ ⟨hs.1.1, hs.2.le⟩)
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact ((hEq1 ⟨ht.1, le_rfl⟩) ▸ (hY₁ t ⟨ht.1, le_rfl⟩).congr hEq1 (hEq1 ⟨ht.1, le_rfl⟩)).union
      ((hEq2 ⟨le_rfl, ht.2⟩) ▸ (hY₂ t ⟨le_rfl, ht.2⟩).congr hEq2 (hEq2 ⟨le_rfl, ht.2⟩))
  · rw [hEq2 ⟨hgt.le, ht.2⟩]
    exact ((hY₂ t ⟨hgt.le, ht.2⟩).congr hEq2 (hEq2 ⟨hgt.le, ht.2⟩)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds hgt))
        fun s hs ↦ ⟨hs.2.le, hs.1.2⟩)

/-- Existence of a positive-semidefinite CGNS filter Riccati solution on `[t₀, T]`. -/
theorem exists_posSemidef_cgnsFilterRiccati_Icc [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    {t₀ T : ℝ} (hT : t₀ ≤ T) {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ}
    {a₁ Q_Y : ℝ → Matrix ιY ιY ℝ} (hA₁ : ContinuousOn A₁ (Icc t₀ T))
    (hQX : ContinuousOn Q_X (Icc t₀ T)) (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hQX_pd : ∀ t ∈ Icc t₀ T, (Q_X t).PosDef)
    (hQY_psd : ∀ t ∈ Icc t₀ T, (Q_Y t).PosSemidef) {R₀ : Matrix ιY ιY ℝ} (hR₀ : R₀.PosSemidef) :
    ∃ R : ℝ → Matrix ιY ιY ℝ, R t₀ = R₀ ∧
      IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Icc t₀ T) ∧ ∀ t ∈ Icc t₀ T, (R t).PosSemidef := by
  classical
  obtain ⟨M, _, hM⟩ :=
    exists_apriori_bound_cgnsFilterRiccati hT hA₁ hQX ha₁ hQY hQX_pd hQY_psd hR₀
  let Aop := fun t ↦ toCLM (a₁ t); let Qop := fun t ↦ toCLM (Q_Y t)
  let Sop := fun t ↦ toCLM ((A₁ t)ᵀ * (Q_X t)⁻¹ * A₁ t)
  have hAop := continuousOn_toCLM_iff.mpr ha₁; have hQop := continuousOn_toCLM_iff.mpr hQY
  have hSop := continuousOn_obsGram hA₁ hQX hQX_pd
  obtain ⟨CA0, hCA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hAop
  obtain ⟨CQ0, hCQ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hQop
  obtain ⟨CS0, hCS0⟩ := isCompact_Icc.exists_bound_of_continuousOn hSop
  set MA := max CA0 0; set MQ := max CQ0 0; set MS := max CS0 0; set B := M + 1
  set L_val : ℝ := MQ + 2 * MA * B + B ^ 2 * MS; have hL0 : 0 ≤ L_val := by positivity
  set L : ℝ≥0 := ⟨L_val, hL0⟩; set K : ℝ≥0 := ⟨2 * MA + 2 * B * MS, by positivity⟩
  set δ : ℝ := 1 / (L_val + 1); have hδ : 0 < δ := by positivity
  have hstep : ∀ n : ℕ, ∃ Y : ℝ → (EuclideanSpace ℝ ιY →L[ℝ] EuclideanSpace ℝ ιY),
      Y t₀ = toCLM R₀ ∧ ∀ t ∈ Icc t₀ (min T (t₀ + n * δ)),
        HasDerivWithinAt Y (opRiccatiRHS Aop Qop Sop t (Y t))
          (Icc t₀ (min T (t₀ + n * δ))) t := by
    intro n; induction n with
    | zero =>
      refine ⟨fun _ ↦ toCLM R₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hT] at ht ⊢
      obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
      rw [Icc_self, hasDerivWithinAt_iff_isLittleO]; simp [nhdsWithin_singleton]
    | succ n ih =>
      obtain ⟨Y₁, hY₁0, hY₁⟩ := ih
      set τ := min T (t₀ + n * δ); set τ' := min T (t₀ + (n + 1 : ℕ) * δ)
      have hτ_mem : τ ∈ Icc t₀ T := ⟨le_min hT (by nlinarith), min_le_left _ _⟩
      have hττ' : τ ≤ τ' := min_le_min_left T (by push_cast; linarith)
      have hsub_τ : Icc τ τ' ⊆ Icc t₀ T := Icc_subset_Icc hτ_mem.1 (min_le_left _ _)
      have hR₁ : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y (fun t ↦ ofCLM (Y₁ t)) (Icc t₀ τ) :=
        isCGNSFilterRiccatiOn_iff_op.mpr fun t ht ↦ by
          simpa only [ofCLM, StarAlgEquiv.apply_symm_apply] using hY₁ t ht
      have hY₁_norm : ‖Y₁ τ‖ ≤ M := by
        simpa only [ofCLM, toCLM, StarAlgEquiv.apply_symm_apply] using
          hM hτ_mem (by simp [ofCLM, toCLM, hY₁0]) hR₁ τ ⟨hτ_mem.1, le_rfl⟩
      have hball_sub : Metric.closedBall (Y₁ τ) 1 ⊆ Metric.closedBall 0 B := fun U hU ↦ by
        rw [mem_closedBall_zero_iff]; rw [Metric.mem_closedBall, dist_eq_norm] at hU
        have htri := norm_add_le (U - Y₁ τ) (Y₁ τ); rw [sub_add_cancel] at htri; linarith
      have hPL : IsPicardLindelof (opRiccatiRHS Aop Qop Sop) (tmin := τ) (tmax := τ')
          ⟨τ, le_rfl, hττ'⟩ (Y₁ τ) 1 0 L K := by
        refine ⟨fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_,
          fun U _ ↦ (((hQop.mono hsub_τ).add ((hAop.mono hsub_τ).mul continuousOn_const)).add
            (continuousOn_const.mul
              (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
                (hAop.mono hsub_τ)))).sub
            ((continuousOn_const.mul (hSop.mono hsub_τ)).mul continuousOn_const),
          fun t ht U hU ↦ ?_, ?_⟩
        · rw [dist_eq_norm, dist_eq_norm]
          exact norm_opRiccatiRHS_sub_le Aop Qop Sop t
            ((hCA0 t (hsub_τ ht)).trans (le_max_left _ _))
            ((hCS0 t (hsub_τ ht)).trans (le_max_left _ _))
            (mem_closedBall_zero_iff.mp (hball_sub hU)) (mem_closedBall_zero_iff.mp (hball_sub hV))
        · have hU' : ‖U‖ ≤ B := mem_closedBall_zero_iff.mp (hball_sub hU)
          have hAt : ‖Aop t‖ ≤ MA := (hCA0 t (hsub_τ ht)).trans (le_max_left _ _)
          have hQt : ‖Qop t‖ ≤ MQ := (hCQ0 t (hsub_τ ht)).trans (le_max_left _ _)
          have hSt : ‖Sop t‖ ≤ MS := (hCS0 t (hsub_τ ht)).trans (le_max_left _ _)
          have h1 : ‖Aop t ∘L U‖ ≤ MA * B := (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hAt hU' (norm_nonneg _) (le_max_right _ _))
          have h2 : ‖U ∘L (Aop t).adjoint‖ ≤ MA * B :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
              rw [ContinuousLinearMap.adjoint.norm_map, mul_comm]
              exact mul_le_mul hAt hU' (norm_nonneg _) (le_max_right _ _))
          have h3 : ‖U ∘L Sop t ∘L U‖ ≤ B ^ 2 * MS := by
            have := (ContinuousLinearMap.opNorm_comp_le U (Sop t ∘L U)).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (Sop t) U)
                (norm_nonneg U))
            have hSB : ‖Sop t‖ * ‖U‖ ≤ MS * B :=
              mul_le_mul hSt hU' (norm_nonneg _) (le_max_right _ _)
            nlinarith [mul_le_mul hU' hSB (by positivity) (by positivity)]
          change ‖Qop t + Aop t ∘L U + U ∘L (Aop t).adjoint - U ∘L Sop t ∘L U‖ ≤ L_val
          linarith [norm_sub_le (Qop t + Aop t ∘L U + U ∘L (Aop t).adjoint) (U ∘L Sop t ∘L U),
            norm_add_le (Qop t + Aop t ∘L U) (U ∘L (Aop t).adjoint),
            norm_add_le (Qop t) (Aop t ∘L U)]
        · simp only [sub_self, NNReal.coe_one, NNReal.coe_zero, sub_zero,
            max_eq_left (sub_nonneg.mpr hττ')]
          have hgap : τ' - τ ≤ δ := by
            by_cases h1 : T ≤ t₀ + n * δ
            · simp only [τ, τ', min_eq_left h1, min_eq_left
                (show T ≤ t₀ + (n + 1 : ℕ) * δ by push_cast; linarith), sub_self]
              exact hδ.le
            · push Not at h1; have hτ'le : τ' ≤ t₀ + (n + 1 : ℕ) * δ := min_le_right _ _
              rw [show τ = t₀ + n * δ from min_eq_right h1.le]; push_cast at hτ'le; linarith
          calc (L : ℝ) * (τ' - τ) ≤ L_val * δ := mul_le_mul_of_nonneg_left hgap hL0
            _ = L_val / (L_val + 1) := by simp only [δ]; ring
            _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      obtain ⟨Y₂, hY₂0, hY₂⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      obtain ⟨hg0, hg⟩ := glue_opRiccati_Icc hτ_mem.1 hττ' hY₁ hY₂ hY₂0.symm
      exact ⟨_, hg0.trans hY₁0, hg⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((T - t₀) / δ); obtain ⟨Y, hY0, hY⟩ := hstep N
  rw [min_eq_left (by linarith [(div_lt_iff₀ hδ).mp hN])] at hY; let R := fun t ↦ ofCLM (Y t)
  have hRic : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Icc t₀ T) :=
    isCGNSFilterRiccatiOn_iff_op.mpr fun t ht ↦ by
      simpa only [R, ofCLM, toCLM, StarAlgEquiv.apply_symm_apply] using hY t ht
  have hR0' : R t₀ = R₀ := by simp [R, ofCLM, toCLM, hY0]
  exact ⟨R, hR0', hRic,
    posSemidef_of_isCGNSFilterRiccatiOn hA₁ hQX ha₁ hQX_pd hQY_psd hRic (hR0' ▸ hR₀)⟩

/-- Global existence of a positive-semidefinite CGNS filter Riccati solution on `[t₀, ∞)`. -/
theorem exists_posSemidef_cgnsFilterRiccati_Ici [Fintype ιX] [DecidableEq ιX] [Fintype ιY]
    {t₀ : ℝ} {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y : ℝ → Matrix ιY ιY ℝ}
    (hA₁ : ContinuousOn A₁ (Ici t₀)) (hQX : ContinuousOn Q_X (Ici t₀))
    (ha₁ : ContinuousOn a₁ (Ici t₀)) (hQY : ContinuousOn Q_Y (Ici t₀))
    (hQX_pd : ∀ t ∈ Ici t₀, (Q_X t).PosDef) (hQY_psd : ∀ t ∈ Ici t₀, (Q_Y t).PosSemidef)
    {R₀ : Matrix ιY ιY ℝ} (hR₀ : R₀.PosSemidef) :
    ∃ R : ℝ → Matrix ιY ιY ℝ, R t₀ = R₀ ∧
      IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Ici t₀) ∧ ∀ t ∈ Ici t₀, (R t).PosSemidef := by
  have hex (n : ℕ) : ∃ R : ℝ → Matrix ιY ιY ℝ, R t₀ = R₀ ∧
      IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R (Icc t₀ (t₀ + n)) ∧
      ∀ t ∈ Icc t₀ (t₀ + n), (R t).PosSemidef :=
    exists_posSemidef_cgnsFilterRiccati_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (hA₁.mono Icc_subset_Ici_self) (hQX.mono Icc_subset_Ici_self)
      (ha₁.mono Icc_subset_Ici_self) (hQY.mono Icc_subset_Ici_self)
      (fun t ht ↦ hQX_pd t ht.1) (fun t ht ↦ hQY_psd t ht.1) hR₀
  choose Rn hRn0 hRn _ using hex
  have hcompat (m n : ℕ) (hmn : m ≤ n) : EqOn (Rn m) (Rn n) (Icc t₀ (t₀ + m)) :=
    eqOn_Icc_of_isCGNSFilterRiccatiOn (hA₁.mono Icc_subset_Ici_self)
      (hQX.mono Icc_subset_Ici_self) (ha₁.mono Icc_subset_Ici_self) (fun s hs ↦ hQX_pd s hs.1)
      (hRn m) ((hRn n).mono (Icc_subset_Icc_right (add_le_add_right (Nat.cast_le.mpr hmn) t₀)))
      ((hRn0 m).trans (hRn0 n).symm)
  let N (t : ℝ) : ℕ := Nat.ceil (t - t₀) + 1; let R : ℝ → Matrix ιY ιY ℝ := fun t ↦ Rn (N t) t
  have hlt_N (t : ℝ) : t < t₀ + N t := by
    have := Nat.le_ceil (t - t₀); simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have hR_eq {n : ℕ} {s : ℝ} (hs : s ∈ Icc t₀ (t₀ + n)) : R s = Rn n s := by
    rcases le_total (N s) n with hle | hle
    · exact hcompat (N s) n hle ⟨hs.1, (hlt_N s).le⟩
    · exact (hcompat n (N s) hle hs).symm
  refine ⟨R, by simp [R, hRn0], fun t ht i j ↦ ?_, fun t ht ↦
    posSemidef_of_isCGNSFilterRiccatiOn (hA₁.mono Icc_subset_Ici_self)
      (hQX.mono Icc_subset_Ici_self) (ha₁.mono Icc_subset_Ici_self) (fun s hs ↦ hQX_pd s hs.1)
      (fun s hs ↦ hQY_psd s hs.1) (hRn (N t)) (hRn0 (N t) ▸ hR₀) t ⟨ht, (hlt_N t).le⟩⟩
  have hmem : Icc t₀ (t₀ + N t) ∈ 𝓝[Ici t₀] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (hlt_N t)))
      fun s hs ↦ ⟨hs.1, hs.2.le⟩
  have hmem_N : t ∈ Icc t₀ (t₀ + N t) := ⟨ht, (hlt_N t).le⟩
  have hEq : EqOn (fun s ↦ R s i j) (fun s ↦ Rn (N t) s i j) (Icc t₀ (t₀ + N t)) :=
    fun s hs ↦ congrArg (fun M : Matrix ιY ιY ℝ ↦ M i j) (hR_eq hs)
  rw [hR_eq hmem_N]
  exact ((hRn (N t) t hmem_N i j).congr hEq (hEq hmem_N)).mono_of_mem_nhdsWithin hmem

end FilterRiccati

/-! ### 2. Continuous-Time CGNS Filter Mean Linear ODE -/

section FilterMean

variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY]

/-- Right-hand side of the continuous-time CGNS filter mean linear ODE. -/
noncomputable def cgnsFilterMeanRHS [DecidableEq ιY] (A₀ : ℝ → EuclideanSpace ℝ ιX)
    (A₁ : ℝ → Matrix ιX ιY ℝ) (Q_X : ℝ → Matrix ιX ιX ℝ) (a₀ : ℝ → EuclideanSpace ℝ ιY)
    (a₁ R : ℝ → Matrix ιY ιY ℝ) (v : ℝ → EuclideanSpace ℝ ιX) (t : ℝ)
    (μ : EuclideanSpace ℝ ιY) : EuclideanSpace ℝ ιY :=
  a₀ t + (a₁ t).toEuclideanLin μ +
    (cgnsContFilterGain (A₁ t) (Q_X t) (R t)).toEuclideanLin
      (v t - (A₀ t + (A₁ t).toEuclideanLin μ))

@[grind =] lemma cgnsFilterMeanRHS_apply [DecidableEq ιY] (A₀ : ℝ → EuclideanSpace ℝ ιX)
    (A₁ : ℝ → Matrix ιX ιY ℝ) (Q_X : ℝ → Matrix ιX ιX ℝ) (a₀ : ℝ → EuclideanSpace ℝ ιY)
    (a₁ R : ℝ → Matrix ιY ιY ℝ) (v : ℝ → EuclideanSpace ℝ ιX) (t : ℝ)
    (μ : EuclideanSpace ℝ ιY) (i : ιY) : cgnsFilterMeanRHS A₀ A₁ Q_X a₀ a₁ R v t μ i =
      a₀ t i + (a₁ t *ᵥ μ.ofLp) i + (cgnsContFilterGain (A₁ t) (Q_X t) (R t) *ᵥ
        ((v t).ofLp - ((A₀ t).ofLp + A₁ t *ᵥ μ.ofLp))) i := by
  simp only [cgnsFilterMeanRHS, PiLp.add_apply, Matrix.toLpLin_apply]; rfl

/-- Predicate expressing that `μ` solves the continuous-time CGNS filter mean ODE on `s`. -/
@[expose] def IsCGNSFilterMeanOn [DecidableEq ιY] (A₀ : ℝ → EuclideanSpace ℝ ιX)
    (A₁ : ℝ → Matrix ιX ιY ℝ) (Q_X : ℝ → Matrix ιX ιX ℝ) (a₀ : ℝ → EuclideanSpace ℝ ιY)
    (a₁ R : ℝ → Matrix ιY ιY ℝ) (v : ℝ → EuclideanSpace ℝ ιX) (μ : ℝ → EuclideanSpace ℝ ιY)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt μ (cgnsFilterMeanRHS A₀ A₁ Q_X a₀ a₁ R v t (μ t)) s t

private noncomputable def filterMeanLinOp [DecidableEq ιY] (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (a₁ R : Matrix ιY ιY ℝ) :
    EuclideanSpace ℝ ιY →L[ℝ] EuclideanSpace ℝ ιY :=
  toCLM (a₁ - cgnsContFilterGain A₁ Q_X R * A₁)

private noncomputable def filterMeanDrift (A₀ : EuclideanSpace ℝ ιX)
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (a₀ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ)
    (v : EuclideanSpace ℝ ιX) : EuclideanSpace ℝ ιY :=
  a₀ + (cgnsContFilterGain A₁ Q_X R).toEuclideanLin (v - A₀)

private lemma cgnsFilterMeanRHS_eq_linear_add [DecidableEq ιY] (A₀ : ℝ → EuclideanSpace ℝ ιX)
    (A₁ : ℝ → Matrix ιX ιY ℝ) (Q_X : ℝ → Matrix ιX ιX ℝ) (a₀ : ℝ → EuclideanSpace ℝ ιY)
    (a₁ R : ℝ → Matrix ιY ιY ℝ) (v : ℝ → EuclideanSpace ℝ ιX) (t : ℝ) (μ : EuclideanSpace ℝ ιY) :
    cgnsFilterMeanRHS A₀ A₁ Q_X a₀ a₁ R v t μ =
      filterMeanLinOp (A₁ t) (Q_X t) (a₁ t) (R t) μ +
        filterMeanDrift (A₀ t) (A₁ t) (Q_X t) (a₀ t) (R t) (v t) := by
  have hvA : v t - (A₀ t + (A₁ t).toEuclideanLin μ) = (v t - A₀ t) - (A₁ t).toEuclideanLin μ := by
    abel_nf
  rw [cgnsFilterMeanRHS, hvA, map_sub]
  ext i; simp only [filterMeanLinOp, filterMeanDrift, toCLM, PiLp.add_apply, PiLp.sub_apply,
    Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, cgnsContFilterGain_def, Matrix.mul_assoc]
  simp only [Pi.sub_apply]; ring

private lemma continuousOn_cgnsContFilterGain {A₁ : ℝ → Matrix ιX ιY ℝ}
    {Q_X : ℝ → Matrix ιX ιX ℝ} {R : ℝ → Matrix ιY ιY ℝ} {s : Set ℝ}
    (hA₁ : ContinuousOn A₁ s) (hQX : ContinuousOn Q_X s) (hR : ContinuousOn R s)
    (hQX_pd : ∀ t ∈ s, (Q_X t).PosDef) :
    ContinuousOn (fun t ↦ cgnsContFilterGain (A₁ t) (Q_X t) (R t)) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
    (((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      (hR.prodMk (continuous_id.matrix_transpose.comp_continuousOn hA₁))).prodMk
      (continuousOn_matrix_inv hQX fun t ht ↦ (hQX_pd t ht).det_pos.ne'))

/-- Uniqueness of continuous-time CGNS filter mean solutions on `[t₀, t₁]`. -/
theorem eqOn_Icc_of_isCGNSFilterMeanOn [DecidableEq ιY] {t₀ t₁ : ℝ}
    {A₀ : ℝ → EuclideanSpace ℝ ιX} {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ}
    {a₀ : ℝ → EuclideanSpace ℝ ιY} {a₁ R : ℝ → Matrix ιY ιY ℝ}
    {v : ℝ → EuclideanSpace ℝ ιX} {μ₁ μ₂ : ℝ → EuclideanSpace ℝ ιY}
    (hA₁ : ContinuousOn A₁ (Icc t₀ t₁)) (hQX : ContinuousOn Q_X (Icc t₀ t₁))
    (ha₁ : ContinuousOn a₁ (Icc t₀ t₁)) (hR : ContinuousOn R (Icc t₀ t₁))
    (hQX_pd : ∀ t ∈ Icc t₀ t₁, (Q_X t).PosDef)
    (hμ₁ : IsCGNSFilterMeanOn A₀ A₁ Q_X a₀ a₁ R v μ₁ (Icc t₀ t₁))
    (hμ₂ : IsCGNSFilterMeanOn A₀ A₁ Q_X a₀ a₁ R v μ₂ (Icc t₀ t₁)) (h0 : μ₁ t₀ = μ₂ t₀) :
    EqOn μ₁ μ₂ (Icc t₀ t₁) := by
  have hGain := continuousOn_cgnsContFilterGain hA₁ hQX hR hQX_pd
  have hLin : ContinuousOn (fun t ↦ filterMeanLinOp (A₁ t) (Q_X t) (a₁ t) (R t)) (Icc t₀ t₁) :=
    continuousOn_toCLM_iff.mpr (ha₁.sub
      ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hGain.prodMk hA₁)))
  exact eqOn_Icc_of_hasDerivWithinAt_linearCLM hLin
    (fun t ht ↦ by simpa only [cgnsFilterMeanRHS_eq_linear_add] using hμ₁ t ht)
    (fun t ht ↦ by simpa only [cgnsFilterMeanRHS_eq_linear_add] using hμ₂ t ht) h0

/-- Existence of a continuously differentiable CGNS filter mean solution on `[t₀, t₁]`. -/
theorem exists_isCGNSFilterMeanOn_Icc [DecidableEq ιY] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {A₀ : ℝ → EuclideanSpace ℝ ιX} {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ}
    {a₀ : ℝ → EuclideanSpace ℝ ιY} {a₁ R : ℝ → Matrix ιY ιY ℝ} {v : ℝ → EuclideanSpace ℝ ιX}
    (hA₀ : ContinuousOn A₀ (Icc t₀ t₁)) (hA₁ : ContinuousOn A₁ (Icc t₀ t₁))
    (hQX : ContinuousOn Q_X (Icc t₀ t₁)) (ha₀ : ContinuousOn a₀ (Icc t₀ t₁))
    (ha₁ : ContinuousOn a₁ (Icc t₀ t₁)) (hR : ContinuousOn R (Icc t₀ t₁))
    (hv : ContinuousOn v (Icc t₀ t₁)) (hQX_pd : ∀ t ∈ Icc t₀ t₁, (Q_X t).PosDef)
    (μ₀ : EuclideanSpace ℝ ιY) : ∃ μ : ℝ → EuclideanSpace ℝ ιY, μ t₀ = μ₀ ∧
      IsCGNSFilterMeanOn A₀ A₁ Q_X a₀ a₁ R v μ (Icc t₀ t₁) := by
  have hGain := continuousOn_cgnsContFilterGain hA₁ hQX hR hQX_pd
  have hLin : ContinuousOn (fun t ↦ filterMeanLinOp (A₁ t) (Q_X t) (a₁ t) (R t)) (Icc t₀ t₁) :=
    continuousOn_toCLM_iff.mpr (ha₁.sub
      ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hGain.prodMk hA₁)))
  let L : Matrix ιY ιX ℝ →ₗ[ℝ] (EuclideanSpace ℝ ιX →L[ℝ] EuclideanSpace ℝ ιY) :=
    { toFun := fun K ↦ K.toEuclideanLin.toContinuousLinearMap
      map_add' := fun K₁ K₂ ↦ by ext x i; simp [Matrix.toLpLin_apply]
      map_smul' := fun c K ↦ by ext x i; simp [Matrix.toLpLin_apply] }
  have hcont : Continuous fun K : Matrix ιY ιX ℝ ↦ K.toEuclideanLin.toContinuousLinearMap :=
    LinearMap.continuous_of_finiteDimensional L
  obtain ⟨μ, hμ0, hμ⟩ := exists_hasDerivWithinAt_linearCLM_Icc ht hLin
    (ha₀.add ((hcont.comp_continuousOn hGain).clm_apply (hv.sub hA₀))) μ₀
  refine ⟨μ, hμ0, fun t ht' ↦ ?_⟩; rw [cgnsFilterMeanRHS_eq_linear_add]
  simpa only [filterMeanDrift, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap'] using hμ t ht'

end FilterMean

end PaperLib.ProbabilityTheory
