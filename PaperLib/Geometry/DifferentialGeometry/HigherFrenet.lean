module

public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Higher-Dimensional Frenet–Serret Frames, Spherical Parametrizations, and Bridges

Reusable differential geometry bridging `PseudoEuclidean` hypersurfaces to `TauCeti`
extrinsic geometry and developing general-$n$ Euclidean Frenet–Serret frames and $d$-sphere
parametrizations:
1. `PseudoEuclidean`: `euclSign`, `signedInner (euclSign m)` as `dotProduct` /
   `EuclideanSpace ℝ (Fin m)`, unit normals, fundamental forms, Gaussian/mean curvature,
   `liftEuclideanMap`, immersion criterion, and `TauCeti` bridges.
2. `InnerProductGeometry` Frenet apparatus: `frenetStepVec`, `IsFrenetFrameAt`,
   `IsFrenetFrameOn`, projection API, skew-symmetry, line rigidity ($k_0 = 0$), and orthogonal
   invariance.
3. `InnerProductGeometry` spherical parametrization: `sphereCoords` on
   $S^d \subset \mathbb{R}^{d+1}$, coordinate formulas, $C^\infty$/analytic regularity, unit-sphere
   image, and surjectivity ($d > 0$).
4. Witnesses: 4D helix `helixCurve4` (`det = 1`, positive curvatures) vs. non-unit-speed curve
   and off-sphere vector `![2, 0, 0]`.

## Main declarations

- `PseudoEuclidean`: `euclSign`, `isCausalSignVec_euclSign`, `signedInner_euclSign`,
  `signedInner_euclSign_toLp`, `isUnitNormalAt_euclSign_iff`, `firstFundForm_euclSign_apply`,
  `secondFundForm_euclSign_apply`, `gaussCurv_euclSign_of_isUnitNormalAt`,
  `meanCurv_euclSign_of_isUnitNormalAt`, `liftEuclideanMap`, `fderiv_liftEuclideanMap_single`,
  `injective_fderiv_liftEuclideanMap_of_isNonDegenerateAt`,
  `secondFundForm_euclSign_eq_inner_tauCeti`, `shapeOp_euclSign_eq_toMatrix_tauCeti`,
  `gaussCurv_euclSign_eq_det_tauCeti`, `meanCurv_euclSign_eq_inner_tauCeti`
- `InnerProductGeometry`: `frenetStepVec`, `IsFrenetFrameAt`, `IsFrenetFrameOn`,
  `dotProduct_frenetStepVec_add`, `sum_mul_dotProduct_frenetStepVec_eq_zero`,
  `IsFrenetFrameOn.eq_line_of_k0_eq_zero`, `IsFrenetFrameAt.mulVec_add`,
  `IsFrenetFrameOn.mulVec_add`, `sphereCoords`, `contDiff_sphereCoords`, `sum_sq_sphereCoords`,
  `exists_sphereCoords_eq`, `helixCurve4`, `helixFrame4`, `helixCurv4`, `det_helixFrame4`,
  `isFrenetFrameOn_helixCurve4`, `not_isFrenetFrameAt_nonUnitSpeed`,
  `not_exists_sphereCoords_eq_offSphere`
-/

@[expose] public section

open Matrix WithLp
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### Part 1: Euclidean Sign Vector & `TauCeti` Hypersurface Bridges -/

namespace PseudoEuclidean

section EuclideanSign

/-- All-ones causal sign vector `fun _ ↦ 1` representing standard Euclidean signature. -/
def euclSign (m : ℕ) : Fin m → ℝ := fun _ ↦ 1

theorem euclSign_def (m : ℕ) : euclSign m = fun _ ↦ 1 := rfl

@[simp, grind =] theorem euclSign_apply {m : ℕ} (i : Fin m) : euclSign m i = 1 := rfl

/-- The Euclidean sign vector `euclSign m` is a causal sign vector. -/
theorem isCausalSignVec_euclSign (m : ℕ) : IsCausalSignVec (euclSign m) := fun _ ↦ by simp

@[grind =] theorem signedInner_euclSign {m : ℕ} (u v : Fin m → ℝ) :
    signedInner (euclSign m) u v = u ⬝ᵥ v := by simp [signedInner_apply, dotProduct]

/-- Identification of `signedInner (euclSign m)` with `EuclideanSpace ℝ (Fin m)` inner prod. -/
theorem signedInner_euclSign_toLp {m : ℕ} (u v : Fin m → ℝ) :
    signedInner (euclSign m) u v = ⟪toLp 2 u, toLp 2 v⟫ := by
  rw [signedInner_euclSign, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma dotProduct_self_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ u ⬝ᵥ u := by
  simpa [dotProduct, ← sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)

/-- Euclidean unit-normal characterization `N x ⬝ᵥ N x = 1` and orthogonality to partials. -/
theorem isUnitNormalAt_euclSign_iff {n m : ℕ} {Ψ N : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ} :
    IsUnitNormalAt (euclSign m) Ψ N x ↔
      N x ⬝ᵥ N x = 1 ∧ ∀ i : Fin n, coordPartial i Ψ x ⬝ᵥ N x = 0 := by
  rw [isUnitNormalAt_iff]; simp only [signedInner_euclSign]
  refine and_congr_left fun _ ↦ ⟨fun hsq ↦ ?_, fun h1 ↦ by rw [h1, one_pow]⟩
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exact h1
  · linarith [dotProduct_self_nonneg (N x)]

/-- Entrywise Euclidean formula `g_{ij}(x) = ∂_i Ψ(x) ⬝ᵥ ∂_j Ψ(x)` for `firstFundForm`. -/
theorem firstFundForm_euclSign_apply {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ)
    (i j : Fin n) : firstFundForm (euclSign m) Ψ x i j = coordPartial i Ψ x ⬝ᵥ coordPartial j Ψ x :=
  by rw [firstFundForm_apply, signedInner_euclSign]

/-- Entrywise Euclidean formula `h_{ij}(x) = ∂_i ∂_j Ψ(x) ⬝ᵥ N(x)` for `secondFundForm`. -/
theorem secondFundForm_euclSign_apply {n m : ℕ} (Ψ N : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ)
    (i j : Fin n) : secondFundForm (euclSign m) Ψ N x i j = secondPartial i j Ψ x ⬝ᵥ N x := by
  rw [secondFundForm_apply, signedInner_euclSign]

/-- Euclidean Gaussian curvature at a unit normal equals `det h(x) / det g(x)`. -/
theorem gaussCurv_euclSign_of_isUnitNormalAt {n m : ℕ} {Ψ N : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hN : IsUnitNormalAt (euclSign m) Ψ N x) : gaussCurv (euclSign m) Ψ N x =
      (secondFundForm (euclSign m) Ψ N x).det / (firstFundForm (euclSign m) Ψ x).det := by
  have hNN : signedInner (euclSign m) (N x) (N x) = 1 := by
    rw [signedInner_euclSign]; exact (isUnitNormalAt_euclSign_iff.mp hN).1
  rw [gaussCurv_def, hNN, one_mul]

/-- Euclidean mean curvature at a unit normal equals `tr(S(x)) / n`. -/
theorem meanCurv_euclSign_of_isUnitNormalAt {n m : ℕ} {Ψ N : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hN : IsUnitNormalAt (euclSign m) Ψ N x) :
    meanCurv (euclSign m) Ψ N x = (shapeOp (euclSign m) Ψ N x).trace / (n : ℝ) := by
  have hNN : signedInner (euclSign m) (N x) (N x) = 1 := by
    rw [signedInner_euclSign]; exact (isUnitNormalAt_euclSign_iff.mp hN).1
  rw [meanCurv_def, hNN, one_mul]
end EuclideanSign

section TauCetiBridge

/-- Lift of `(Fin n → ℝ) → Fin m → ℝ` to `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`.
-/
def liftEuclideanMap {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun p ↦ toLp 2 (Ψ (ofLp p))

theorem liftEuclideanMap_def {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ) :
    liftEuclideanMap Ψ = fun p ↦ toLp 2 (Ψ (ofLp p)) := rfl

@[simp, grind =] theorem liftEuclideanMap_apply {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : liftEuclideanMap Ψ p = toLp 2 (Ψ (ofLp p)) := rfl

private lemma hasDerivAt_update_toLp {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ toLp 2 (Function.update x i t)) (EuclideanSpace.single i 1) (x i) := by
  have hfun : (fun t ↦ toLp 2 (Function.update x i t)) =
      fun t ↦ toLp 2 x + (t - x i) • EuclideanSpace.single i 1 := by
    ext t j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
  rw [hfun]; simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const
    (EuclideanSpace.single i (1 : ℝ))).const_add (toLp 2 x)

private lemma hasDerivAt_ofLp_comp {m : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin m)}
    {g' : EuclideanSpace ℝ (Fin m)} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ofLp (g s)) (ofLp g') t := hasDerivAt_pi.mpr fun a ↦ by
  simpa [Function.comp_def] using
    (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) a).hasFDerivAt.comp_hasDerivAt t hg

/-- Evaluating `fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x)` on `EuclideanSpace.single i 1` recovers
`toLp 2 (coordPartial i Ψ x)`. -/
theorem fderiv_liftEuclideanMap_single {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : DifferentiableAt ℝ (liftEuclideanMap Ψ) (toLp 2 x)) (i : Fin n) :
    fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) (EuclideanSpace.single i 1) =
      toLp 2 (coordPartial i Ψ x) := by
  have hfd : HasFDerivAt (liftEuclideanMap Ψ) (fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x))
      (toLp 2 (Function.update x i (x i))) := by
    simpa [Function.update_eq_self] using hΨ.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ liftEuclideanMap Ψ (toLp 2 (Function.update x i t)))
      (fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) (EuclideanSpace.single i 1)) (x i) := by
    simpa [Function.comp_def] using hfd.comp_hasDerivAt (x i) (hasDerivAt_update_toLp x i)
  ext a; exact congr_fun (hasDerivAt_ofLp_comp hcomp).coordPartial_eq.symm a

private lemma fderiv_liftEuclideanMap_apply {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : DifferentiableAt ℝ (liftEuclideanMap Ψ) (toLp 2 x))
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) v =
      ∑ i : Fin n, v i • toLp 2 (coordPartial i Ψ x) := by
  have hv : ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  conv_lhs => rw [← hv]; simp only [map_sum, map_smul, fderiv_liftEuclideanMap_single hΨ]

private lemma firstFundForm_euclSign_eq_gram {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : DifferentiableAt ℝ (liftEuclideanMap Ψ) (toLp 2 x)) :
    firstFundForm (euclSign m) Ψ x = Matrix.gram ℝ (fun i : Fin n ↦
      fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) (EuclideanSpace.single i 1)) := by
  ext i j; rw [firstFundForm_euclSign_apply, Matrix.gram_apply, fderiv_liftEuclideanMap_single hΨ i,
    fderiv_liftEuclideanMap_single hΨ j, ← signedInner_euclSign_toLp, signedInner_euclSign]

private lemma injective_fderiv_liftEuclideanMap_iff {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : DifferentiableAt ℝ (liftEuclideanMap Ψ) (toLp 2 x)) :
    Function.Injective (fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x)) ↔
      IsNonDegenerateAt (euclSign m) Ψ x := by
  rw [isNonDegenerateAt_iff, firstFundForm_euclSign_eq_gram hΨ,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  refine ⟨fun hinj ↦ ?_, fun hli ↦ ?_⟩
  · have hcomp : (fun i : Fin n ↦ fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x)
        (EuclideanSpace.single i 1)) = (fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ∘
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
      funext i; simp [EuclideanSpace.basisFun_apply]
    rw [hcomp]; exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr hinj)
  · rw [injective_iff_map_eq_zero]; intro v hv
    change fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) v = 0 at hv
    have hv' : ∑ i : Fin n, v i • fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x)
        (EuclideanSpace.single i 1) = 0 := by
      simpa only [fderiv_liftEuclideanMap_single hΨ] using
        (fderiv_liftEuclideanMap_apply hΨ v).symm.trans hv
    ext i; exact Fintype.linearIndependent_iff.mp hli (fun j ↦ v j) hv' i

/-- At a differentiable non-degenerate point `x`, `fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x)` is
injective. -/
theorem injective_fderiv_liftEuclideanMap_of_isNonDegenerateAt {n m : ℕ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hΨ : DifferentiableAt ℝ (liftEuclideanMap Ψ) (toLp 2 x))
    (hnd : IsNonDegenerateAt (euclSign m) Ψ x) :
    Function.Injective (fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x)) :=
  (injective_fderiv_liftEuclideanMap_iff hΨ).mpr hnd

private lemma toLp_secondPartial_eq_fderiv_fderiv {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : ContDiffAt ℝ 2 (liftEuclideanMap Ψ) (toLp 2 x)) (i j : Fin n) :
    toLp 2 (secondPartial i j Ψ x) = fderiv ℝ (fderiv ℝ (liftEuclideanMap Ψ)) (toLp 2 x)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hdiff_ev : ∀ᶠ p in nhds (toLp 2 x), DifferentiableAt ℝ (liftEuclideanMap Ψ) p :=
    ((hΨ.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  have htend : Filter.Tendsto (fun t : ℝ ↦ toLp 2 (Function.update x i t))
      (nhds (x i)) (nhds (toLp 2 x)) := by
    simpa [Function.update_eq_self] using (hasDerivAt_update_toLp x i).continuousAt.tendsto
  have hev : (fun t ↦ toLp 2 (coordPartial j Ψ (Function.update x i t))) =ᶠ[nhds (x i)]
      fun t ↦ fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 (Function.update x i t))
        (EuclideanSpace.single j 1) := by
    filter_upwards [htend.eventually hdiff_ev] with t ht
    exact (fderiv_liftEuclideanMap_single ht j).symm
  have hd_fderiv : HasDerivAt (fun t ↦ fderiv ℝ (liftEuclideanMap Ψ)
        (toLp 2 (Function.update x i t)) (EuclideanSpace.single j 1))
      (fderiv ℝ (fderiv ℝ (liftEuclideanMap Ψ)) (toLp 2 x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (x i) := by
    have hfd : HasFDerivAt (fun y ↦ fderiv ℝ (liftEuclideanMap Ψ) y (EuclideanSpace.single j 1))
        ((fderiv ℝ (fderiv ℝ (liftEuclideanMap Ψ)) (toLp 2 x)).flip (EuclideanSpace.single j 1))
        (toLp 2 (Function.update x i (x i))) := by
      simpa [Function.update_eq_self] using
        hΨ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    simpa [Function.comp_def] using hfd.comp_hasDerivAt (x i) (hasDerivAt_update_toLp x i)
  ext a
  exact congr_fun (hasDerivAt_ofLp_comp (hd_fderiv.congr_of_eventuallyEq hev)).secondPartial_eq a

private lemma toLp_normal_mem_orthogonal {n m : ℕ} {Ψ N : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : DifferentiableAt ℝ (liftEuclideanMap Ψ) (toLp 2 x))
    (hN : IsUnitNormalAt (euclSign m) Ψ N x) :
    toLp 2 (N x) ∈ (fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x)).rangeᗮ := by
  rw [Submodule.mem_orthogonal']; rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.coe_coe, fderiv_liftEuclideanMap_apply hΨ v, inner_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [real_inner_smul_right, ← signedInner_euclSign_toLp, signedInner_euclSign, dotProduct_comm,
      (isUnitNormalAt_euclSign_iff.mp hN).2 i, mul_zero]

/-- **TauCeti second fundamental form bridge.** Entrywise identification of `secondFundForm`
with `TauCeti.secondFundamentalForm`. -/
theorem secondFundForm_euclSign_eq_inner_tauCeti {n m : ℕ} {Ψ N : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : ContDiffAt ℝ 2 (liftEuclideanMap Ψ) (toLp 2 x))
    (hN : IsUnitNormalAt (euclSign m) Ψ N x) (i j : Fin n) :
    secondFundForm (euclSign m) Ψ N x i j =
      ⟪toLp 2 (N x), TauCeti.secondFundamentalForm ℝ (liftEuclideanMap Ψ) (toLp 2 x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)⟫ := by
  rw [TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal
      (toLp_normal_mem_orthogonal (hΨ.differentiableAt (by norm_num)) hN),
    ← toLp_secondPartial_eq_fderiv_fderiv hΨ i j, real_inner_comm,
    ← signedInner_euclSign_toLp, signedInner_euclSign, secondFundForm_euclSign_apply]

/-- **TauCeti shape operator bridge.** Identification of `shapeOp` with the basis matrix of
`TauCeti.shapeOperator`. -/
theorem shapeOp_euclSign_eq_toMatrix_tauCeti {n m : ℕ} {Ψ N : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : ContDiffAt ℝ 2 (liftEuclideanMap Ψ) (toLp 2 x))
    (hN : IsUnitNormalAt (euclSign m) Ψ N x) :
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    shapeOp (euclSign m) Ψ N x = LinearMap.toMatrix b b
      (TauCeti.shapeOperator (liftEuclideanMap Ψ) (toLp 2 x) (toLp 2 (N x))) := by
  intro b; have hdiff := hΨ.differentiableAt (by norm_num)
  by_cases hinj : Function.Injective (fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x))
  · have hnd := (injective_fderiv_liftEuclideanMap_iff hdiff).mp hinj
    let S := TauCeti.shapeOperator (liftEuclideanMap Ψ) (toLp 2 x) (toLp 2 (N x))
    refine shapeOp_eq_of_mul (isNonDegenerateAt_iff.mp hnd) ?_; ext i j; rw [Matrix.mul_apply]
    have hLHS : ∑ k : Fin n, firstFundForm (euclSign m) Ψ x i k * LinearMap.toMatrix b b S k j =
        ⟪fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) (S (EuclideanSpace.single j 1)),
          fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) (EuclideanSpace.single i 1)⟫ := by
      calc ∑ k : Fin n, firstFundForm (euclSign m) Ψ x i k * LinearMap.toMatrix b b S k j
        _ = ∑ k : Fin n, (S (EuclideanSpace.single j 1)) k *
              ⟪toLp 2 (coordPartial i Ψ x), toLp 2 (coordPartial k Ψ x)⟫ :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hjk : LinearMap.toMatrix b b S k j = (S (EuclideanSpace.single j 1)) k := by
                simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply]
              rw [hjk, firstFundForm_euclSign_apply, ← signedInner_euclSign_toLp,
                signedInner_euclSign, mul_comm]
        _ = ⟪toLp 2 (coordPartial i Ψ x),
              ∑ k : Fin n, (S (EuclideanSpace.single j 1)) k • toLp 2 (coordPartial k Ψ x)⟫ := by
            simp only [inner_sum, real_inner_smul_right]
        _ = ⟪fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) (S (EuclideanSpace.single j 1)),
              fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x) (EuclideanSpace.single i 1)⟫ := by
            rw [← fderiv_liftEuclideanMap_apply hdiff, ← fderiv_liftEuclideanMap_single hdiff i,
              real_inner_comm]
    rw [hLHS, TauCeti.inner_fderiv_shapeOperator_apply hinj,
      hΨ.secondFundamentalForm_apply_comm, ← secondFundForm_euclSign_eq_inner_tauCeti hΨ hN i j]
  · have hnot : ¬ IsNonDegenerateAt (euclSign m) Ψ x := fun hnd ↦
      hinj (injective_fderiv_liftEuclideanMap_of_isNonDegenerateAt hdiff hnd)
    have hdet : ¬ IsUnit (firstFundForm (euclSign m) Ψ x).det := by
      rw [isUnit_iff_ne_zero]; exact not_not.mpr (by simpa [isNonDegenerateAt_iff] using hnot)
    rw [shapeOp_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_mul,
      TauCeti.shapeOperator_of_not_injective hinj, map_zero]

/-- **TauCeti Gaussian curvature bridge.** Identification of `gaussCurv` with
`LinearMap.det (TauCeti.shapeOperator ...)`. -/
theorem gaussCurv_euclSign_eq_det_tauCeti {n m : ℕ} {Ψ N : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : ContDiffAt ℝ 2 (liftEuclideanMap Ψ) (toLp 2 x))
    (hN : IsUnitNormalAt (euclSign m) Ψ N x) :
    gaussCurv (euclSign m) Ψ N x = LinearMap.det (TauCeti.shapeOperator
      (liftEuclideanMap Ψ) (toLp 2 x) (toLp 2 (N x)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  by_cases hdet : (firstFundForm (euclSign m) Ψ x).det = 0
  · have hpos : 0 < n := by
      by_contra h0; have hn0 : n = 0 := by omega
      subst hn0; rw [Matrix.det_isEmpty] at hdet; exact one_ne_zero hdet
    have hnot : ¬ Function.Injective (fderiv ℝ (liftEuclideanMap Ψ) (toLp 2 x)) := fun hinj ↦
      (isNonDegenerateAt_iff.mp ((injective_fderiv_liftEuclideanMap_iff
        (hΨ.differentiableAt (by norm_num))).mp hinj)) hdet
    have hfr : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hpos
    rw [gaussCurv_euclSign_of_isUnitNormalAt hN, hdet, div_zero,
      TauCeti.shapeOperator_of_not_injective hnot, LinearMap.det_zero, zero_pow (Nat.ne_of_gt hfr)]
  · have hNN : signedInner (euclSign m) (N x) (N x) = 1 := by
      rw [signedInner_euclSign]; exact (isUnitNormalAt_euclSign_iff.mp hN).1
    rw [gaussCurv_eq_det_shapeOp hdet, hNN, one_mul, shapeOp_euclSign_eq_toMatrix_tauCeti hΨ hN,
      LinearMap.det_toMatrix]

/-- **TauCeti mean curvature bridge.** Identification of `meanCurv` with
`⟪toLp 2 (N x), TauCeti.meanCurvatureVector (liftEuclideanMap Ψ) (toLp 2 x)⟫ / n`. -/
theorem meanCurv_euclSign_eq_inner_tauCeti {n m : ℕ}
    {Ψ N : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hΨ : ContDiffAt ℝ 2 (liftEuclideanMap Ψ) (toLp 2 x))
    (hN : IsUnitNormalAt (euclSign m) Ψ N x) :
    meanCurv (euclSign m) Ψ N x =
      ⟪toLp 2 (N x), TauCeti.meanCurvatureVector (liftEuclideanMap Ψ) (toLp 2 x)⟫ / (n : ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [meanCurv_euclSign_of_isUnitNormalAt hN, shapeOp_euclSign_eq_toMatrix_tauCeti hΨ hN,
    ← LinearMap.trace_eq_matrix_trace ℝ b, TauCeti.inner_meanCurvatureVector]
end TauCetiBridge

end PseudoEuclidean

/-! ### Part 2: General-$n$ Euclidean Frenet–Serret Apparatus -/

namespace InnerProductGeometry

section FrenetApparatus

/-- Tridiagonal Frenet derivative step vector `(-k_{i-1}) • F_{i-1} + k_i • F_{i+1}`. -/
def frenetStepVec {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (F : Fin n → E) (k : Fin (n - 1) → ℝ) (i : Fin n) : E :=
  (if h₁ : 0 < (i : ℕ) then (-k ⟨(i : ℕ) - 1, by omega⟩) • F ⟨(i : ℕ) - 1, by omega⟩ else 0) +
    if h₂ : (i : ℕ) + 1 < n then k ⟨(i : ℕ), by omega⟩ • F ⟨(i : ℕ) + 1, h₂⟩ else 0

theorem frenetStepVec_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (F : Fin n → E) (k : Fin (n - 1) → ℝ) (i : Fin n) : frenetStepVec F k i =
      (if h₁ : 0 < (i : ℕ) then
        (-k ⟨(i : ℕ) - 1, by omega⟩) • F ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        if h₂ : (i : ℕ) + 1 < n then k ⟨(i : ℕ), by omega⟩ • F ⟨(i : ℕ) + 1, h₂⟩ else 0 := rfl

/-- Evaluation of `frenetStepVec` at index `0` when `2 ≤ n`. -/
theorem frenetStepVec_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : 2 ≤ n)
    (F : Fin n → E) (k : Fin (n - 1) → ℝ) :
    frenetStepVec F k ⟨0, by omega⟩ = k ⟨0, by omega⟩ • F ⟨1, by omega⟩ := by
  have h₂ : (⟨0, by omega⟩ : Fin n).val + 1 < n := by simp; omega
  simp [frenetStepVec_def, h₂]

/-- Evaluation of `frenetStepVec` at index `n - 1` when `2 ≤ n`. -/
theorem frenetStepVec_last {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : 2 ≤ n)
    (F : Fin n → E) (k : Fin (n - 1) → ℝ) :
    frenetStepVec F k ⟨n - 1, by omega⟩ = (-k ⟨n - 2, by omega⟩) • F ⟨n - 2, by omega⟩ := by
  have h₁ : 0 < (⟨n - 1, by omega⟩ : Fin n).val := by simp; omega
  have h₂ : ¬ (⟨n - 1, by omega⟩ : Fin n).val + 1 < n := by simp; omega
  have hk : (⟨(⟨n - 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin (n - 1)) =
      ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
  have hF : (⟨(⟨n - 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) =
      ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
  simp only [frenetStepVec_def, h₁, ↓reduceDIte, h₂, add_zero, hk, hF]

/-- Evaluation of `frenetStepVec` at an interior index `0 < i` and `i + 1 < n`. -/
theorem frenetStepVec_middle {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (F : Fin n → E) (k : Fin (n - 1) → ℝ) {i : Fin n} (h₁ : 0 < (i : ℕ))
    (h₂ : (i : ℕ) + 1 < n) : frenetStepVec F k i =
      (-k ⟨(i : ℕ) - 1, by omega⟩) • F ⟨(i : ℕ) - 1, by omega⟩ +
        k ⟨(i : ℕ), by omega⟩ • F ⟨(i : ℕ) + 1, h₂⟩ := by simp [frenetStepVec_def, h₁, h₂]

theorem frenetStepVec_fin4_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Fin 4 → E) (k : Fin 3 → ℝ) : frenetStepVec F k 0 = k 0 • F 1 :=
  frenetStepVec_zero (by omega) F k

theorem frenetStepVec_fin4_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Fin 4 → E) (k : Fin 3 → ℝ) : frenetStepVec F k 1 = (-k 0) • F 0 + k 1 • F 2 :=
  frenetStepVec_middle F k (by decide) (by decide)

theorem frenetStepVec_fin4_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Fin 4 → E) (k : Fin 3 → ℝ) : frenetStepVec F k 2 = (-k 1) • F 1 + k 2 • F 3 :=
  frenetStepVec_middle F k (by decide) (by decide)

theorem frenetStepVec_fin4_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Fin 4 → E) (k : Fin 3 → ℝ) : frenetStepVec F k 3 = (-k 2) • F 2 :=
  frenetStepVec_last (by omega) F k

/-- `IsFrenetFrameAt n α F k t` states that `0 < n`, `F t` is a Euclidean orthonormal frame,
`α'(t) = F t 0`, and `(F · i)'(t) = frenetStepVec (F t) (fun j ↦ k j t) i` for all `i`. -/
def IsFrenetFrameAt (n : ℕ) (α : ℝ → Fin n → ℝ) (F : ℝ → Fin n → Fin n → ℝ)
    (k : Fin (n - 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ hn : 0 < n, PseudoEuclidean.IsPseudoOrthonormalFrame (PseudoEuclidean.euclSign n)
    (PseudoEuclidean.euclSign n) (F t) ∧ HasDerivAt α (F t ⟨0, hn⟩) t ∧
    ∀ i : Fin n, HasDerivAt (fun s ↦ F s i) (frenetStepVec (F t) (fun j ↦ k j t) i) t

theorem isFrenetFrameAt_def (n : ℕ) (α : ℝ → Fin n → ℝ) (F : ℝ → Fin n → Fin n → ℝ)
    (k : Fin (n - 1) → ℝ → ℝ) (t : ℝ) : IsFrenetFrameAt n α F k t =
      (∃ hn : 0 < n, PseudoEuclidean.IsPseudoOrthonormalFrame (PseudoEuclidean.euclSign n)
        (PseudoEuclidean.euclSign n) (F t) ∧ HasDerivAt α (F t ⟨0, hn⟩) t ∧
        ∀ i : Fin n, HasDerivAt (fun s ↦ F s i) (frenetStepVec (F t) (fun j ↦ k j t) i) t) := rfl

@[simp, grind =] theorem isFrenetFrameAt_iff {n : ℕ} {α : ℝ → Fin n → ℝ}
    {F : ℝ → Fin n → Fin n → ℝ} {k : Fin (n - 1) → ℝ → ℝ} {t : ℝ} :
    IsFrenetFrameAt n α F k t ↔ ∃ hn : 0 < n,
      PseudoEuclidean.IsPseudoOrthonormalFrame (PseudoEuclidean.euclSign n)
        (PseudoEuclidean.euclSign n) (F t) ∧ HasDerivAt α (F t ⟨0, hn⟩) t ∧
      ∀ i : Fin n, HasDerivAt (fun s ↦ F s i) (frenetStepVec (F t) (fun j ↦ k j t) i) t :=
  Iff.rfl

/-- `(α, F, k)` is a Euclidean Frenet–Serret frame on `I : Set ℝ`. -/
def IsFrenetFrameOn (n : ℕ) (α : ℝ → Fin n → ℝ) (F : ℝ → Fin n → Fin n → ℝ)
    (k : Fin (n - 1) → ℝ → ℝ) (I : Set ℝ) : Prop := ∀ t ∈ I, IsFrenetFrameAt n α F k t

theorem isFrenetFrameOn_def (n : ℕ) (α : ℝ → Fin n → ℝ) (F : ℝ → Fin n → Fin n → ℝ)
    (k : Fin (n - 1) → ℝ → ℝ) (I : Set ℝ) :
    IsFrenetFrameOn n α F k I = (∀ t ∈ I, IsFrenetFrameAt n α F k t) := rfl

@[simp, grind =] theorem isFrenetFrameOn_iff {n : ℕ} {α : ℝ → Fin n → ℝ}
    {F : ℝ → Fin n → Fin n → ℝ} {k : Fin (n - 1) → ℝ → ℝ} {I : Set ℝ} :
    IsFrenetFrameOn n α F k I ↔ ∀ t ∈ I, IsFrenetFrameAt n α F k t := Iff.rfl

section FrenetAPI
variable {n : ℕ} {α : ℝ → Fin n → ℝ} {F : ℝ → Fin n → Fin n → ℝ}
  {k : Fin (n - 1) → ℝ → ℝ} {t : ℝ} {I J : Set ℝ}
theorem IsFrenetFrameAt.pos_dim (h : IsFrenetFrameAt n α F k t) : 0 < n := h.1

theorem IsFrenetFrameAt.orthonormal (h : IsFrenetFrameAt n α F k t) :
    PseudoEuclidean.IsPseudoOrthonormalFrame (PseudoEuclidean.euclSign n)
      (PseudoEuclidean.euclSign n) (F t) := h.2.1

theorem IsFrenetFrameAt.dotProduct_self (h : IsFrenetFrameAt n α F k t) (i : Fin n) :
    F t i ⬝ᵥ F t i = 1 := by
  rw [← PseudoEuclidean.signedInner_euclSign, h.orthonormal.signedInner_self i,
    PseudoEuclidean.euclSign_apply]

theorem IsFrenetFrameAt.dotProduct_of_ne (h : IsFrenetFrameAt n α F k t) {i j : Fin n}
    (hij : i ≠ j) : F t i ⬝ᵥ F t j = 0 := by
  rw [← PseudoEuclidean.signedInner_euclSign, h.orthonormal.signedInner_of_ne hij]

theorem IsFrenetFrameAt.hasDerivAt_curve (h : IsFrenetFrameAt n α F k t) :
    HasDerivAt α (F t ⟨0, h.pos_dim⟩) t := h.2.2.1

theorem IsFrenetFrameAt.deriv_curve (h : IsFrenetFrameAt n α F k t) :
    deriv α t = F t ⟨0, h.pos_dim⟩ := h.hasDerivAt_curve.deriv

theorem IsFrenetFrameAt.hasDerivAt_frame (h : IsFrenetFrameAt n α F k t) (i : Fin n) :
    HasDerivAt (fun s ↦ F s i) (frenetStepVec (F t) (fun j ↦ k j t) i) t := h.2.2.2 i

theorem IsFrenetFrameAt.deriv_frame (h : IsFrenetFrameAt n α F k t) (i : Fin n) :
    deriv (fun s ↦ F s i) t = frenetStepVec (F t) (fun j ↦ k j t) i := (h.hasDerivAt_frame i).deriv

theorem IsFrenetFrameOn.mono (h : IsFrenetFrameOn n α F k I) (hJI : J ⊆ I) :
    IsFrenetFrameOn n α F k J := fun _ ht ↦ h _ (hJI ht)

theorem IsFrenetFrameOn.at (h : IsFrenetFrameOn n α F k I) (ht : t ∈ I) :
    IsFrenetFrameAt n α F k t := h t ht
end FrenetAPI

private lemma dotProduct_frenetStepVec_eq {n : ℕ} {F : Fin n → Fin n → ℝ}
    (hF : PseudoEuclidean.IsPseudoOrthonormalFrame (PseudoEuclidean.euclSign n)
      (PseudoEuclidean.euclSign n) F) (κ : Fin (n - 1) → ℝ) (i j : Fin n) :
    F i ⬝ᵥ frenetStepVec F κ j =
      (if h : (i : ℕ) + 1 = (j : ℕ) then -κ ⟨(i : ℕ), by have := j.isLt; omega⟩ else 0) +
        if h : (j : ℕ) + 1 = (i : ℕ) then κ ⟨(j : ℕ), by have := i.isLt; omega⟩ else 0 := by
  have hdot : ∀ a b : Fin n, F a ⬝ᵥ F b = if a = b then 1 else 0 := fun a b ↦ by
    rw [← PseudoEuclidean.signedInner_euclSign, hF.signedInner_eq a b]; simp
  rw [frenetStepVec_def, dotProduct_add]; congr 1
  · by_cases hij : (i : ℕ) + 1 = (j : ℕ)
    · have hj : 0 < (j : ℕ) := by omega
      have hidx : i = ⟨(j : ℕ) - 1, by omega⟩ := Fin.ext (by simp; omega)
      have hdd : F i ⬝ᵥ F ⟨(j : ℕ) - 1, by omega⟩ = 1 := by rw [hdot]; simp [hidx]
      have hk : (⟨(j : ℕ) - 1, by omega⟩ : Fin (n - 1)) =
          ⟨(i : ℕ), by have := j.isLt; omega⟩ := Fin.ext (by simp; omega)
      rw [dite_eq_left_of_eq_true (eq_true hj), dotProduct_smul, smul_eq_mul, hdd, mul_one, hk,
        dite_eq_left_of_eq_true (eq_true hij)]
    · by_cases hj : 0 < (j : ℕ)
      · have hne : i ≠ ⟨(j : ℕ) - 1, by omega⟩ := fun h ↦
          hij (by have := congrArg Fin.val h; simp only at this; omega)
        have hdd : F i ⬝ᵥ F ⟨(j : ℕ) - 1, by omega⟩ = 0 := by rw [hdot]; simp [hne]
        rw [dite_eq_left_of_eq_true (eq_true hj), dotProduct_smul, smul_eq_mul, hdd, mul_zero,
          dite_eq_right_of_eq_false (eq_false hij)]
      · rw [dite_eq_right_of_eq_false (eq_false hj), dite_eq_right_of_eq_false (eq_false hij),
          dotProduct_zero]
  · by_cases hji : (j : ℕ) + 1 = (i : ℕ)
    · have hj : (j : ℕ) + 1 < n := by have := i.isLt; omega
      have hidx : i = ⟨(j : ℕ) + 1, hj⟩ := Fin.ext hji.symm
      have hdd : F i ⬝ᵥ F ⟨(j : ℕ) + 1, hj⟩ = 1 := by rw [hdot]; simp [hidx]
      rw [dite_eq_left_of_eq_true (eq_true hj), dotProduct_smul, smul_eq_mul, hdd, mul_one,
        dite_eq_left_of_eq_true (eq_true hji)]
    · by_cases hj : (j : ℕ) + 1 < n
      · have hne : i ≠ ⟨(j : ℕ) + 1, hj⟩ := fun h ↦
          hji (by have := congrArg Fin.val h; simp only at this; exact this.symm)
        have hdd : F i ⬝ᵥ F ⟨(j : ℕ) + 1, hj⟩ = 0 := by rw [hdot]; simp [hne]
        rw [dite_eq_left_of_eq_true (eq_true hj), dotProduct_smul, smul_eq_mul, hdd, mul_zero,
          dite_eq_right_of_eq_false (eq_false hji)]
      · rw [dite_eq_right_of_eq_false (eq_false hj), dite_eq_right_of_eq_false (eq_false hji),
          dotProduct_zero]

/-- Skew-symmetry of the Frenet connection matrix for any Euclidean orthonormal frame `F`. -/
theorem dotProduct_frenetStepVec_add {n : ℕ} {F : Fin n → Fin n → ℝ}
    (hF : PseudoEuclidean.IsPseudoOrthonormalFrame (PseudoEuclidean.euclSign n)
      (PseudoEuclidean.euclSign n) F) (κ : Fin (n - 1) → ℝ) (i j : Fin n) :
    F i ⬝ᵥ frenetStepVec F κ j + F j ⬝ᵥ frenetStepVec F κ i = 0 := by
  rw [dotProduct_frenetStepVec_eq hF κ i j, dotProduct_frenetStepVec_eq hF κ j i]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ) <;> by_cases hji : (j : ℕ) + 1 = (i : ℕ) <;> simp [hij, hji]

/-- Vanishing of the quadratic form `∑ i, a i * ∑ j, a j * (F i ⬝ᵥ frenetStepVec F κ j)`. -/
theorem sum_mul_dotProduct_frenetStepVec_eq_zero {n : ℕ} {F : Fin n → Fin n → ℝ}
    (hF : PseudoEuclidean.IsPseudoOrthonormalFrame (PseudoEuclidean.euclSign n)
      (PseudoEuclidean.euclSign n) F) (κ : Fin (n - 1) → ℝ) (a : Fin n → ℝ) :
    (∑ i : Fin n, a i * (∑ j : Fin n, a j * (F i ⬝ᵥ frenetStepVec F κ j))) = 0 := by
  let S := ∑ i : Fin n, a i * (∑ j : Fin n, a j * (F i ⬝ᵥ frenetStepVec F κ j))
  have h1 : S = ∑ i : Fin n, ∑ j : Fin n, a i * a j * (F i ⬝ᵥ frenetStepVec F κ j) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : S = ∑ i : Fin n, ∑ j : Fin n, a i * a j * (F j ⬝ᵥ frenetStepVec F κ i) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdouble : S + S = 0 := calc S + S
    _ = (∑ i : Fin n, ∑ j : Fin n, a i * a j * (F i ⬝ᵥ frenetStepVec F κ j)) +
        (∑ i : Fin n, ∑ j : Fin n, a i * a j * (F j ⬝ᵥ frenetStepVec F κ i)) :=
        congrArg₂ (· + ·) h1 h2
    _ = ∑ i : Fin n, ∑ j : Fin n,
          a i * a j * (F i ⬝ᵥ frenetStepVec F κ j + F j ⬝ᵥ frenetStepVec F κ i) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by simp [dotProduct_frenetStepVec_add hF]
  linarith

private lemma eq_of_hasDerivAt_zero_convex {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → G} (hf : ∀ t ∈ I, HasDerivAt f 0 t)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) : f t = f t₀ := by
  have hle : ‖f t - f t₀‖ ≤ 0 * ‖t - t₀‖ := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle

/-- **Vanishing first curvature characterizes straight lines.** If `2 ≤ n`, `I` is convex,
`t₀ ∈ I`, `IsFrenetFrameOn n α F k I`, and `k ⟨0, _⟩ = 0` on `I`, then `F · 0` is constant on `I`
and `α t = α t₀ + (t - t₀) • F t₀ 0` for all `t ∈ I`. -/
theorem IsFrenetFrameOn.eq_line_of_k0_eq_zero {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {α : ℝ → Fin n → ℝ}
    {F : ℝ → Fin n → Fin n → ℝ} {k : Fin (n - 1) → ℝ → ℝ}
    (hF : IsFrenetFrameOn n α F k I) (hk0 : ∀ t ∈ I, k ⟨0, by omega⟩ t = 0) :
    (∀ t ∈ I, F t ⟨0, by omega⟩ = F t₀ ⟨0, by omega⟩) ∧
      (∀ t ∈ I, α t = α t₀ + (t - t₀) • F t₀ ⟨0, by omega⟩) := by
  have hF0 : ∀ t ∈ I, HasDerivAt (fun s ↦ F s ⟨0, by omega⟩) 0 t := fun t ht ↦ by
    have hd := (hF.at ht).hasDerivAt_frame ⟨0, by omega⟩
    rwa [frenetStepVec_zero hn, hk0 t ht, zero_smul] at hd
  have hconst : ∀ t ∈ I, F t ⟨0, by omega⟩ = F t₀ ⟨0, by omega⟩ := fun t ht ↦
    eq_of_hasDerivAt_zero_convex hI hF0 ht ht₀
  refine ⟨hconst, fun t ht ↦ ?_⟩
  let g : ℝ → Fin n → ℝ := fun s ↦ α s - (s - t₀) • F t₀ ⟨0, by omega⟩
  have hg : ∀ s ∈ I, HasDerivAt g 0 s := fun s hs ↦ by
    have hα := (hF.at hs).hasDerivAt_curve
    have hα' : HasDerivAt α (F t₀ ⟨0, by omega⟩) s := by
      have hidx : (⟨0, (hF.at hs).pos_dim⟩ : Fin n) = ⟨0, by omega⟩ := rfl
      rw [hidx, hconst s hs] at hα; exact hα
    have hlin : HasDerivAt (fun r ↦ (r - t₀) • F t₀ ⟨0, by omega⟩) (F t₀ ⟨0, by omega⟩) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).smul_const (F t₀ ⟨0, by omega⟩)
    convert hα'.sub hlin using 1; simp
  have hgt := eq_of_hasDerivAt_zero_convex hI hg ht ht₀
  rw [show g t₀ = α t₀ from by simp [g]] at hgt; exact sub_eq_iff_eq_add.mp hgt

private lemma hasDerivAt_mulVec_add {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Q *ᵥ f s + b) (Q *ᵥ f') t := by
  have hfc := hasDerivAt_pi.mp hf; refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin n, Q i j * f s j) (∑ j : Fin n, Q i j * f' j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_const t (Q i j)).mul (hfc j) |>.congr_deriv (by ring)
  simpa [Matrix.mulVec, dotProduct] using hsum.add_const (b i)

private lemma mulVec_frenetStepVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (F : Fin n → Fin n → ℝ) (κ : Fin (n - 1) → ℝ) (i : Fin n) :
    Q *ᵥ frenetStepVec F κ i = frenetStepVec (fun j ↦ Q *ᵥ F j) κ i := by
  rw [frenetStepVec_def, frenetStepVec_def, Matrix.mulVec_add]
  congr 1 <;> split_ifs <;> simp [Matrix.mulVec_neg, Matrix.mulVec_smul]

/-- **Orthogonal invariance (pointwise).** Left-multiplying `(α, F)` by `Q` (`Qᵀ * Q = 1`) and
translating `α` by `b` preserves `IsFrenetFrameAt`. -/
theorem IsFrenetFrameAt.mulVec_add {n : ℕ} {α : ℝ → Fin n → ℝ} {F : ℝ → Fin n → Fin n → ℝ}
    {k : Fin (n - 1) → ℝ → ℝ} {t : ℝ} (h : IsFrenetFrameAt n α F k t)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (b : Fin n → ℝ) :
    IsFrenetFrameAt n (fun s ↦ Q *ᵥ α s + b) (fun s i ↦ Q *ᵥ F s i) k t := by
  refine ⟨h.pos_dim, ⟨PseudoEuclidean.isCausalSignVec_euclSign n, fun i j ↦ ?_⟩,
    hasDerivAt_mulVec_add Q b h.hasDerivAt_curve, fun i ↦ ?_⟩
  · rw [PseudoEuclidean.signedInner_euclSign, Matrix.dotProduct_mulVec]; dsimp only
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one,
      ← PseudoEuclidean.signedInner_euclSign]; exact h.orthonormal.signedInner_eq i j
  · simpa [mulVec_frenetStepVec] using hasDerivAt_mulVec_add Q 0 (h.hasDerivAt_frame i)

/-- **Orthogonal invariance (on a set).** Left-multiplying `(α, F)` by `Q` (`Qᵀ * Q = 1`) and
translating `α` by `b` preserves `IsFrenetFrameOn`. -/
theorem IsFrenetFrameOn.mulVec_add {n : ℕ} {α : ℝ → Fin n → ℝ} {F : ℝ → Fin n → Fin n → ℝ}
    {k : Fin (n - 1) → ℝ → ℝ} {I : Set ℝ} (h : IsFrenetFrameOn n α F k I)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (b : Fin n → ℝ) :
    IsFrenetFrameOn n (fun s ↦ Q *ᵥ α s + b) (fun s i ↦ Q *ᵥ F s i) k I :=
  fun _ ht ↦ (h.at ht).mulVec_add hQ b
end FrenetApparatus

/-! ### Part 3: Surjective Spherical Parametrization of $S^d \subset \mathbb{R}^{d+1}$ -/

section SphericalCoords

/-- Inductive spherical coordinate parametrization `sphereCoords : (Fin d → ℝ) → Fin (d + 1) → ℝ`
onto $S^d \subset \mathbb{R}^{d+1}$ (surjective for all $d > 0$). -/
noncomputable def sphereCoords : {d : ℕ} → (Fin d → ℝ) → Fin (d + 1) → ℝ
  | 0, _ => fun _ ↦ 1
  | d + 1, θ => Fin.snoc
      (fun j : Fin (d + 1) ↦ Real.cos (θ (Fin.last d)) * sphereCoords (Fin.init θ) j)
      (Real.sin (θ (Fin.last d)))

theorem sphereCoords_zero (θ : Fin 0 → ℝ) : sphereCoords θ = fun _ ↦ 1 := rfl

theorem sphereCoords_succ {d : ℕ} (θ : Fin (d + 1) → ℝ) : sphereCoords θ = Fin.snoc
    (fun j : Fin (d + 1) ↦ Real.cos (θ (Fin.last d)) * sphereCoords (Fin.init θ) j)
    (Real.sin (θ (Fin.last d))) := rfl

/-- Zeroth coordinate formula `sphereCoords θ 0 = ∏ k, Real.cos (θ k)`. -/
theorem sphereCoords_apply_zero : ∀ {d : ℕ} (θ : Fin d → ℝ),
    sphereCoords θ 0 = ∏ k : Fin d, Real.cos (θ k)
  | 0, _ => by simp [sphereCoords_zero]
  | d + 1, θ => by
      rw [sphereCoords_succ]; change Real.cos (θ (Fin.last d)) * sphereCoords (Fin.init θ) 0 = _
      rw [sphereCoords_apply_zero (Fin.init θ), Fin.prod_univ_castSucc, mul_comm]; rfl

/-- Last coordinate formula `sphereCoords θ (Fin.last d) = Real.sin (θ ⟨d - 1, _⟩)` for `0 < d`. -/
theorem sphereCoords_apply_last {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ) :
    sphereCoords θ (Fin.last d) = Real.sin (θ ⟨d - 1, by omega⟩) := by
  cases d with | zero => omega | succ d' => rw [sphereCoords_succ, Fin.snoc_last]; rfl

/-- Interior coordinate formula `sphereCoords θ j = sin (θ_{j-1}) * ∏_{j ≤ k} cos (θ_k)`. -/
theorem sphereCoords_apply_mid : ∀ {d : ℕ} (θ : Fin d → ℝ) {j : Fin (d + 1)}
    (hj0 : 0 < (j : ℕ)) (hjd : (j : ℕ) < d),
      sphereCoords θ j = Real.sin (θ ⟨(j : ℕ) - 1, by omega⟩) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (j : ℕ) ≤ (k : ℕ)), Real.cos (θ k)
  | 0, _, _, _, hj => by omega
  | d' + 1, θ, j, hj0, hjd => by
      let j' : Fin (d' + 1) := ⟨j, hjd⟩
      conv_lhs => rw [show j = j'.castSucc from Fin.ext rfl, sphereCoords_succ, Fin.snoc_castSucc]
      have hprod : ∏ k ∈ Finset.univ.filter (fun k : Fin (d' + 1) ↦ (j : ℕ) ≤ (k : ℕ)),
            Real.cos (θ k) = (∏ k ∈ Finset.univ.filter (fun k : Fin d' ↦ (j' : ℕ) ≤ (k : ℕ)),
              Real.cos (Fin.init θ k)) * Real.cos (θ (Fin.last d')) := by
        rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
        simp [j', Fin.init, show (j : ℕ) ≤ d' from by omega]
      rw [hprod]
      by_cases hlast : (j' : ℕ) = d'
      · have hlast_sin : sphereCoords (Fin.init θ) j' =
            Real.sin (Fin.init θ ⟨d' - 1, by omega⟩) := by
          rw [show j' = Fin.last d' from Fin.ext hlast, sphereCoords_apply_last (by omega : 0 < d')]
        have htriv : (∏ k ∈ Finset.univ.filter (fun k : Fin d' ↦ (j' : ℕ) ≤ (k : ℕ)),
            Real.cos (Fin.init θ k)) = 1 := by
          rw [Finset.prod_filter, Finset.prod_eq_one]
          intro k _; simp [show ¬ ((j' : ℕ) ≤ (k : ℕ)) by omega]
        have heq : Fin.init θ ⟨d' - 1, by omega⟩ = θ ⟨(j : ℕ) - 1, by omega⟩ := by
          change θ (Fin.castSucc _) = _; congr 1
          exact Fin.ext (by dsimp [j'] at hlast; simp; omega)
        rw [hlast_sin, htriv, one_mul, mul_comm, heq]
      · rw [sphereCoords_apply_mid (Fin.init θ) (by simpa [j'] using hj0) (by omega)]
        have hsin : Fin.init θ ⟨(j' : ℕ) - 1, by omega⟩ = θ ⟨(j : ℕ) - 1, by omega⟩ := rfl
        rw [hsin]; ring

/-- Explicit 3D specialization of `sphereCoords` at `d = 2`. -/
theorem sphereCoords_fin3 (θ : Fin 2 → ℝ) : sphereCoords θ =
    ![Real.cos (θ 0) * Real.cos (θ 1), Real.sin (θ 0) * Real.cos (θ 1), Real.sin (θ 1)] := by
  ext i; fin_cases i
  · change sphereCoords θ 0 = _; rw [sphereCoords_apply_zero, Fin.prod_univ_two]; rfl
  · change sphereCoords θ 1 = _; rw [sphereCoords_apply_mid θ (by decide) (by decide)]
    have hflt : Finset.univ.filter (fun k : Fin 2 ↦ ((1 : Fin 3) : ℕ) ≤ (k : ℕ)) = {1} := by decide
    rw [hflt, Finset.prod_singleton]; rfl
  · change sphereCoords θ (Fin.last 2) = _; rw [sphereCoords_apply_last (by omega)]; rfl

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of `sphereCoords`. -/
theorem contDiff_sphereCoords : ∀ {d : ℕ}, ContDiff ℝ ⊤ (sphereCoords (d := d))
  | 0 => by
      change ContDiff ℝ ⊤ (fun (_ : Fin 0 → ℝ) (_ : Fin 1) ↦ (1 : ℝ)); exact contDiff_const
  | d + 1 => by
      rw [contDiff_pi]; intro i; refine Fin.lastCases ?_ ?_ i
      · rw [show (fun θ : Fin (d + 1) → ℝ ↦ sphereCoords θ (Fin.last (d + 1))) = fun θ ↦
            Real.sin (θ (Fin.last d)) from funext fun θ ↦ by rw [sphereCoords_succ, Fin.snoc_last]]
        exact (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.last d)).sin
      · intro j
        rw [show (fun θ : Fin (d + 1) → ℝ ↦ sphereCoords θ j.castSucc) = fun θ ↦
            Real.cos (θ (Fin.last d)) * sphereCoords (Fin.init θ) j from
          funext fun θ ↦ by rw [sphereCoords_succ, Fin.snoc_castSucc]]
        exact (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.last d)).cos.mul
          ((contDiff_pi.mp (contDiff_sphereCoords (d := d)) j).comp
            (contDiff_pi.mpr fun k ↦ contDiff_apply ℝ (fun _ ↦ ℝ) k.castSucc))

/-- Every point `sphereCoords θ` lies on the unit sphere $S^d \subset \mathbb{R}^{d+1}$. -/
theorem sum_sq_sphereCoords : ∀ {d : ℕ} (θ : Fin d → ℝ),
    ∑ j : Fin (d + 1), sphereCoords θ j ^ 2 = 1
  | 0, _ => by simp [sphereCoords_zero]
  | d + 1, θ => by
      rw [sphereCoords_succ, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_pow, ← Finset.mul_sum]
      rw [sum_sq_sphereCoords (Fin.init θ), mul_one, Real.cos_sq_add_sin_sq]

private theorem exists_sphereCoords_eq_one (u : Fin 2 → ℝ)
    (hu : ∑ j : Fin 2, u j ^ 2 = 1) : ∃ θ : Fin 1 → ℝ, sphereCoords θ = u := by
  have hu_sum : u 0 ^ 2 + u 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hu
  have h1 : -1 ≤ u 0 ∧ u 0 ≤ 1 := ⟨by nlinarith [sq_nonneg (u 1)], by nlinarith [sq_nonneg (u 1)]⟩
  by_cases hsign : 0 ≤ u 1
  · refine ⟨fun _ ↦ Real.arccos (u 0), ?_⟩; ext j; fin_cases j
    · change sphereCoords _ 0 = _; rw [sphereCoords_apply_zero, Fin.prod_univ_one]
      exact Real.cos_arccos h1.1 h1.2
    · change sphereCoords _ (Fin.last 1) = u 1; rw [sphereCoords_apply_last (by omega),
        Real.sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by linarith]; exact Real.sqrt_sq hsign
  · push Not at hsign
    refine ⟨fun _ ↦ -Real.arccos (u 0), ?_⟩; ext j; fin_cases j
    · change sphereCoords _ 0 = _; rw [sphereCoords_apply_zero, Fin.prod_univ_one, Real.cos_neg]
      exact Real.cos_arccos h1.1 h1.2
    · change sphereCoords _ (Fin.last 1) = u 1; rw [sphereCoords_apply_last (by omega),
        Real.sin_neg, Real.sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by linarith,
        Real.sqrt_sq_eq_abs, abs_of_neg hsign, neg_neg]

private theorem exists_sphereCoords_eq_succ : ∀ (d : ℕ) (u : Fin (d + 2) → ℝ),
    ∑ j : Fin (d + 2), u j ^ 2 = 1 → ∃ θ : Fin (d + 1) → ℝ, sphereCoords θ = u
  | 0, u, hu => exists_sphereCoords_eq_one u hu
  | d + 1, u, hu => by
      have hu_split : (∑ j : Fin (d + 2), u j.castSucc ^ 2) + u (Fin.last (d + 2)) ^ 2 = 1 := by
        simpa [Fin.sum_univ_castSucc] using hu
      have hsum_nn : 0 ≤ ∑ j : Fin (d + 2), u j.castSucc ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hz_bd : -1 ≤ u (Fin.last (d + 2)) ∧ u (Fin.last (d + 2)) ≤ 1 :=
        ⟨by nlinarith, by nlinarith⟩
      let φ : ℝ := Real.arcsin (u (Fin.last (d + 2)))
      let r : ℝ := √(1 - u (Fin.last (d + 2)) ^ 2)
      have hsinφ : Real.sin φ = u (Fin.last (d + 2)) := Real.sin_arcsin hz_bd.1 hz_bd.2
      have hcosφ : Real.cos φ = r := Real.cos_arcsin (u (Fin.last (d + 2)))
      have hr_sq : r ^ 2 = ∑ j : Fin (d + 2), u j.castSucc ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      by_cases hr0 : r = 0
      · have hzero : ∀ j : Fin (d + 2), u j.castSucc = 0 := fun j ↦ by
          have h0 : ∑ k : Fin (d + 2), u k.castSucc ^ 2 = 0 := by
            rw [← hr_sq, hr0, zero_pow two_ne_zero]
          exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            sq_nonneg _).mp h0 j (Finset.mem_univ j))
        refine ⟨Fin.snoc (0 : Fin (d + 1) → ℝ) φ, ?_⟩; ext i; refine Fin.lastCases ?_ ?_ i
        · rw [sphereCoords_succ, Fin.snoc_last, Fin.snoc_last]; exact hsinφ
        · intro j
          rw [sphereCoords_succ, Fin.snoc_castSucc, Fin.snoc_last, hcosφ, hr0, zero_mul, hzero j]
      · let w : Fin (d + 2) → ℝ := fun j ↦ r⁻¹ * u j.castSucc
        have hw : ∑ j : Fin (d + 2), w j ^ 2 = 1 := by
          simp only [w, mul_pow, ← Finset.mul_sum, ← hr_sq]
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0; field_simp [hr2]
        obtain ⟨θ₀, hθ₀⟩ := exists_sphereCoords_eq_succ d w hw
        refine ⟨Fin.snoc θ₀ φ, ?_⟩; ext i; refine Fin.lastCases ?_ ?_ i
        · rw [sphereCoords_succ, Fin.snoc_last, Fin.snoc_last]; exact hsinφ
        · intro j
          rw [sphereCoords_succ, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc, hθ₀, hcosφ]
          dsimp [w]; field_simp [hr0]

/-- **Surjectivity of spherical coordinates.** For `0 < d` and any unit vector `u`
(`∑ j, u j ^ 2 = 1`), there exists `θ : Fin d → ℝ` with `sphereCoords θ = u`. -/
theorem exists_sphereCoords_eq {d : ℕ} (hd : 0 < d) {u : Fin (d + 1) → ℝ}
    (hu : ∑ j : Fin (d + 1), u j ^ 2 = 1) : ∃ θ : Fin d → ℝ, sphereCoords θ = u := by
  cases d with | zero => omega | succ d' => exact exists_sphereCoords_eq_succ d' u hu
end SphericalCoords
/-! ### Part 4: Positive and Negative Witnesses -/
section Witnesses
/-- Unit-speed 4D circular-pair helix
`t ↦ ![(3 / 5) * cos t, (3 / 5) * sin t, (2 / 5) * cos (2 * t), (2 / 5) * sin (2 * t)]`. -/
noncomputable def helixCurve4 (t : ℝ) : Fin 4 → ℝ :=
  ![(3 / 5) * Real.cos t, (3 / 5) * Real.sin t,
    (2 / 5) * Real.cos (2 * t), (2 / 5) * Real.sin (2 * t)]

theorem helixCurve4_def (t : ℝ) : helixCurve4 t = ![(3 / 5) * Real.cos t, (3 / 5) * Real.sin t,
    (2 / 5) * Real.cos (2 * t), (2 / 5) * Real.sin (2 * t)] := rfl

/-- Adapted orthonormal Frenet frame along `helixCurve4`. -/
noncomputable def helixFrame4 (t : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => ![-(3 / 5) * Real.sin t, (3 / 5) * Real.cos t,
      -(4 / 5) * Real.sin (2 * t), (4 / 5) * Real.cos (2 * t)]
  | 1 => ![-(3 / √73) * Real.cos t, -(3 / √73) * Real.sin t,
      -(8 / √73) * Real.cos (2 * t), -(8 / √73) * Real.sin (2 * t)]
  | 2 => ![-(4 / 5) * Real.sin t, (4 / 5) * Real.cos t,
      (3 / 5) * Real.sin (2 * t), -(3 / 5) * Real.cos (2 * t)]
  | 3 => ![-(8 / √73) * Real.cos t, -(8 / √73) * Real.sin t,
      (3 / √73) * Real.cos (2 * t), (3 / √73) * Real.sin (2 * t)]

theorem helixFrame4_def (t : ℝ) (i : Fin 4) : helixFrame4 t i = match i with
    | 0 => ![-(3 / 5) * Real.sin t, (3 / 5) * Real.cos t,
        -(4 / 5) * Real.sin (2 * t), (4 / 5) * Real.cos (2 * t)]
    | 1 => ![-(3 / √73) * Real.cos t, -(3 / √73) * Real.sin t,
        -(8 / √73) * Real.cos (2 * t), -(8 / √73) * Real.sin (2 * t)]
    | 2 => ![-(4 / 5) * Real.sin t, (4 / 5) * Real.cos t,
        (3 / 5) * Real.sin (2 * t), -(3 / 5) * Real.cos (2 * t)]
    | 3 => ![-(8 / √73) * Real.cos t, -(8 / √73) * Real.sin t,
        (3 / √73) * Real.cos (2 * t), (3 / √73) * Real.sin (2 * t)] := by
  fin_cases i <;> rfl

/-- Constant Frenet curvatures `(√73 / 5, 36 / (5 * √73), 10 / √73)` of `helixCurve4`. -/
noncomputable def helixCurv4 (j : Fin 3) (_ : ℝ) : ℝ := ![√73 / 5, 36 / (5 * √73), 10 / √73] j

theorem helixCurv4_def (j : Fin 3) (t : ℝ) :
    helixCurv4 j t = ![√73 / 5, 36 / (5 * √73), 10 / √73] j := rfl

/-- Positivity of all three Frenet curvatures of `helixCurve4`. -/
theorem helixCurv4_pos (j : Fin 3) (t : ℝ) : 0 < helixCurv4 j t := by
  fin_cases j <;> simp [helixCurv4_def]

private lemma hasDerivAt_mul_cos (c a t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.cos (a * s)) (-(c * a) * Real.sin (a * t)) t := by
  have hc : HasDerivAt (fun s ↦ Real.cos (a * s)) (-Real.sin (a * t) * a) t :=
    show HasDerivAt (Real.cos ∘ (a * ·)) _ t from
      (Real.hasDerivAt_cos (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hc.const_mul c

private lemma hasDerivAt_mul_sin (c a t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.sin (a * s)) (c * a * Real.cos (a * t)) t := by
  have hs : HasDerivAt (fun s ↦ Real.sin (a * s)) (Real.cos (a * t) * a) t :=
    show HasDerivAt (Real.sin ∘ (a * ·)) _ t from
      (Real.hasDerivAt_sin (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hs.const_mul c

private lemma hasDerivAt_vec4_cs (a b t : ℝ) :
    HasDerivAt (fun s ↦ ![a * Real.cos s, a * Real.sin s,
        b * Real.cos (2 * s), b * Real.sin (2 * s)])
      ![-(a * Real.sin t), a * Real.cos t,
        -(2 * b) * Real.sin (2 * t), (2 * b) * Real.cos (2 * t)] t := by
  refine hasDerivAt_pi.mpr fun j ↦ ?_; fin_cases j
  · simpa using hasDerivAt_mul_cos a 1 t
  · simpa using hasDerivAt_mul_sin a 1 t
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hasDerivAt_mul_cos b 2 t
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hasDerivAt_mul_sin b 2 t

private lemma hasDerivAt_vec4_sc (a b t : ℝ) :
    HasDerivAt (fun s ↦ ![a * Real.sin s, (-a) * Real.cos s,
        b * Real.sin (2 * s), (-b) * Real.cos (2 * s)])
      ![a * Real.cos t, a * Real.sin t,
        (2 * b) * Real.cos (2 * t), (2 * b) * Real.sin (2 * t)] t := by
  refine hasDerivAt_pi.mpr fun j ↦ ?_; fin_cases j
  · simpa using hasDerivAt_mul_sin a 1 t
  · simpa using hasDerivAt_mul_cos (-a) 1 t
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hasDerivAt_mul_sin b 2 t
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hasDerivAt_mul_cos (-b) 2 t

private noncomputable def helixRot4 (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![Real.cos t, Real.sin t, 0, 0], ![-Real.sin t, Real.cos t, 0, 0],
    ![0, 0, Real.cos (2 * t), Real.sin (2 * t)], ![0, 0, -Real.sin (2 * t), Real.cos (2 * t)]]

private lemma helixRot4_det (t : ℝ) : (helixRot4 t).det = 1 := by
  have heq : helixRot4 t = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.of ![![Real.cos t, Real.sin t], ![-Real.sin t, Real.cos t]]) 0 0
        (Matrix.of ![![Real.cos (2 * t), Real.sin (2 * t)],
          ![-Real.sin (2 * t), Real.cos (2 * t)]])) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [heq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq (2 * t)]

private lemma helixRot4_mul_transpose (t : ℝ) : helixRot4 t * (helixRot4 t)ᵀ = 1 := by
  have hs1 := Real.sin_sq_add_cos_sq t; have hs2 := Real.sin_sq_add_cos_sq (2 * t)
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [helixRot4] <;> nlinarith [hs1, hs2]

private lemma helixFrame4_eq_zero_mul (t : ℝ) :
    Matrix.of (helixFrame4 t) = Matrix.of (helixFrame4 0) * helixRot4 t := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [helixFrame4, helixRot4, Real.sin_zero, Real.cos_zero]

/-- Orientation check: `helixFrame4 t` has determinant `1` at every `t : ℝ`. -/
theorem det_helixFrame4 (t : ℝ) : (Matrix.of (helixFrame4 t)).det = 1 := by
  rw [helixFrame4_eq_zero_mul, Matrix.det_mul, helixRot4_det, mul_one, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three, helixFrame4,
    Real.sin_zero, Real.cos_zero]
  have h73 : √(73 : ℝ) ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have h73ne : √(73 : ℝ) ≠ 0 := by positivity
  field_simp [h73ne]; nlinarith [h73]

/-- Positive witness: `helixCurve4` with `helixFrame4` and `helixCurv4` is a 4D Euclidean
Frenet–Serret frame on `Set.univ`. -/
theorem isFrenetFrameOn_helixCurve4 :
    IsFrenetFrameOn 4 helixCurve4 helixFrame4 helixCurv4 Set.univ := by
  intro t _
  have h73 : √(73 : ℝ) ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have h73ne : √(73 : ℝ) ≠ 0 := by positivity
  have hM0 : Matrix.of (helixFrame4 0) * (Matrix.of (helixFrame4 0))ᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [helixFrame4, Real.sin_zero, Real.cos_zero, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        mul_zero, zero_mul, add_zero, zero_add] <;>
      (field_simp [h73ne]; nlinarith [h73])
  have hMt : Matrix.of (helixFrame4 t) * (Matrix.of (helixFrame4 t))ᵀ = 1 := by
    rw [helixFrame4_eq_zero_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (helixRot4 t), helixRot4_mul_transpose, Matrix.one_mul, hM0]
  refine ⟨by omega, ⟨PseudoEuclidean.isCausalSignVec_euclSign 4, fun i j ↦ ?_⟩, ?_, fun i ↦ ?_⟩
  · rw [PseudoEuclidean.signedInner_euclSign]
    change (Matrix.of (helixFrame4 t) * (Matrix.of (helixFrame4 t))ᵀ) i j = _
    rw [hMt, Matrix.one_apply, PseudoEuclidean.euclSign_apply]
  · refine (hasDerivAt_vec4_cs (3 / 5) (2 / 5) t).congr_deriv ?_
    ext a; fin_cases a <;>
      simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, helixFrame4] <;> ring
  · fin_cases i <;> dsimp only
    · change HasDerivAt (fun s ↦ helixFrame4 s 0) (frenetStepVec (helixFrame4 t) _ 0) t
      rw [frenetStepVec_fin4_zero, show (fun s ↦ helixFrame4 s 0) = fun s ↦
          ![-(3 / 5) * Real.sin s, (-(-(3 / 5))) * Real.cos s,
            -(4 / 5) * Real.sin (2 * s), (-(-(4 / 5))) * Real.cos (2 * s)] from
          funext fun s ↦ by ext a; fin_cases a <;> simp [helixFrame4]]
      refine (hasDerivAt_vec4_sc (-(3 / 5)) (-(4 / 5)) t).congr_deriv ?_
      ext a; fin_cases a <;>
        simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, helixFrame4, helixCurv4] <;>
        field_simp [h73ne] <;> ring
    · change HasDerivAt (fun s ↦ helixFrame4 s 1) (frenetStepVec (helixFrame4 t) _ 1) t
      rw [frenetStepVec_fin4_one]
      refine (hasDerivAt_vec4_cs (-(3 / √73)) (-(8 / √73)) t).congr_deriv ?_
      ext a; fin_cases a <;>
        simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, helixFrame4, helixCurv4] <;>
        field_simp [h73ne] <;> rw [h73] <;> ring
    · change HasDerivAt (fun s ↦ helixFrame4 s 2) (frenetStepVec (helixFrame4 t) _ 2) t
      rw [frenetStepVec_fin4_two, show (fun s ↦ helixFrame4 s 2) = fun s ↦
          ![-(4 / 5) * Real.sin s, (-(-(4 / 5))) * Real.cos s,
            (3 / 5) * Real.sin (2 * s), (-(3 / 5)) * Real.cos (2 * s)] from
          funext fun s ↦ by ext a; fin_cases a <;> simp [helixFrame4]]
      refine (hasDerivAt_vec4_sc (-(4 / 5)) (3 / 5) t).congr_deriv ?_
      ext a; fin_cases a <;>
        simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, helixFrame4, helixCurv4] <;>
        field_simp [h73ne] <;> rw [h73] <;> ring
    · change HasDerivAt (fun s ↦ helixFrame4 s 3) (frenetStepVec (helixFrame4 t) _ 3) t
      rw [frenetStepVec_fin4_three]
      refine (hasDerivAt_vec4_cs (-(8 / √73)) (3 / √73) t).congr_deriv ?_
      ext a; fin_cases a <;>
        simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, helixFrame4, helixCurv4] <;>
        field_simp [h73ne] <;> ring

/-- Negative witness: `t ↦ ![2 * t, 0, 0, 0]` cannot admit any Euclidean Frenet frame. -/
theorem not_isFrenetFrameAt_nonUnitSpeed (F : ℝ → Fin 4 → Fin 4 → ℝ)
    (k : Fin 3 → ℝ → ℝ) (t : ℝ) :
    ¬ IsFrenetFrameAt 4 (fun s ↦ ![2 * s, 0, 0, 0]) F k t := by
  intro h
  have hd : HasDerivAt (fun s : ℝ ↦ (![2 * s, 0, 0, 0] : Fin 4 → ℝ)) ![2, 0, 0, 0] t := by
    refine hasDerivAt_pi.mpr fun a ↦ ?_; fin_cases a
    · simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
  have hF0 : F t 0 = ![2, 0, 0, 0] := hd.unique h.hasDerivAt_curve |>.symm
  have h1 := h.dotProduct_self 0; rw [hF0, dotProduct, Fin.sum_univ_four] at h1; norm_num at h1

/-- Negative witness: `![2, 0, 0]` does not lie in the image of `sphereCoords (d := 2)`. -/
theorem not_exists_sphereCoords_eq_offSphere :
    ¬ ∃ θ : Fin 2 → ℝ, sphereCoords θ = ![2, 0, 0] := by
  rintro ⟨θ, hθ⟩; have h1 := sum_sq_sphereCoords θ
  rw [hθ, Fin.sum_univ_three] at h1; norm_num at h1
end Witnesses
end InnerProductGeometry
