module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Darboux Frame, Geodesic Curvature, and Second-Order Fermi Normal Coordinates

Extrinsic and intrinsic geometry of curves $u : \mathbb{R} \to \mathbb{R}^2$ on a parametrized
surface $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) →`
`EuclideanSpace ℝ (Fin 3)`):

1. **Darboux frame and geodesic curvature**: the Darboux conormal vector `darbouxNormal`
   ($V = N \times T$), orthogonality and unit-norm properties, `geodesicCurvature` ($\kappa_g$),
   its inner-product characterizations with $T'$ and $V'$, and its relation $\kappa_g = \kappa
   \langle N, B\rangle$ to the Frenet apparatus.
2. **Contravariant Darboux normal coordinates and Fermi acceleration**: `darbouxNormalCoord`
   ($v = I^{-1} (\langle V, \partial_i \sigma \rangle)_i$), metric orthogonality and unit-length
   relations, differentiability along $C^2$ regular curves, and the geodesic second-order
   correction `fermiSecondOrder` ($w^i = -\sum_{k, l} \Gamma^i_{kl} v^k v^l$).
3. **Second-order Fermi normal coordinate map and first-order metric derivatives**:
   `fermiStripCoord` ($\Phi(s, q) = u(s) + q v(s) + \frac{q^2}{2} w(s)$), tangents and metric
   at $q = 0$, first-order metric derivatives at $q = 0$ in terms of $\kappa_g$, $v'$, $w$, and
   $\partial_k I_{ij}$, and the vanishing of $\partial_q I_{01}^{\sigma \circ \Phi}$ and
   $\partial_q I_{11}^{\sigma \circ \Phi}$ at $q = 0$ for the Fermi geodesic acceleration.
4. **Non-vacuity witnesses**: the unit circle on `flatPlaneParam` has geodesic curvature $1$ and
   Fermi metric derivatives $(-2, 0, 0)$ at $q = 0$, while $r \mapsto (1, r)$ on
   `parabolicCylinderParam` exhibits nonzero Fermi second-order acceleration $w^0(0) = -1/4$.

## Main declarations

- `ParametricSurface.darbouxNormal`, `ParametricSurface.geodesicCurvature`,
  `ParametricSurface.geodesicCurvature_eq_inner_darbouxNormal_deriv`,
  `ParametricSurface.geodesicCurvature_eq_frenet`,
  `ParametricSurface.geodesicCurvature_eq_neg_inner_deriv_darbouxNormal`.
- `ParametricSurface.darbouxNormalCoord`,
  `ParametricSurface.sum_darbouxNormalCoord_smul_paramTangent`,
  `ParametricSurface.firstFundForm_dot_deriv_darbouxNormalCoord`,
  `ParametricSurface.firstFundForm_dot_darbouxNormalCoord_self`,
  `ParametricSurface.fermiSecondOrder`.
- `ParametricSurface.fermiStripCoord`, `ParametricSurface.paramTangent_comp_fermiStripCoord_zero`,
  `ParametricSurface.firstFundForm_comp_fermiStripCoord_zero`,
  `ParametricSurface.hasDerivAt_firstFundForm_fermiStripCoord_zero_00`,
  `ParametricSurface.hasDerivAt_firstFundForm_fermiStripCoord_zero_11`,
  `ParametricSurface.hasDerivAt_firstFundForm_fermiStripCoord_zero_01`,
  `ParametricSurface.hasDerivAt_firstFundForm_fermiStripCoord_zero`,
  `ParametricSurface.hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_11`,
  `ParametricSurface.hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_01`,
  `ParametricSurface.hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero`,
  `ParametricSurface.hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_of_contDiff`.
- `ParametricSurface.geodesicCurvature_flatPlaneParam_unitCircle`,
  `ParametricSurface.hasDerivAt_firstFundForm_flatPlaneParam_unitCircle`,
  `ParametricSurface.fermiSecondOrder_parabolicCylinderParam_one_zero`.
-/

public section

open Matrix PaperLib WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Helper lemmas -/

section Helpers

private lemma inner_eq_dot (x y : ℝ³) : inner ℝ x y = ofLp x ⬝ᵥ ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma scalar_triple_assoc (a b c : ℝ³) :
    inner ℝ a (toLp 2 (ofLp b ⨯₃ ofLp c)) =
      inner ℝ (toLp 2 (ofLp a ⨯₃ ofLp b)) c := by
  simp only [inner_eq_dot, dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma hasDerivAt_euclidean_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma hasDerivAt_cross {f g : ℝ → ℝ³} {f' g' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ toLp 2 (ofLp (f s) ⨯₃ ofLp (g s)))
      (toLp 2 (ofLp f' ⨯₃ ofLp (g t)) + toLp 2 (ofLp (f t) ⨯₃ ofLp g')) t := by
  have hfi := hasDerivAt_euclidean_iff.mp hf
  have hgi := hasDerivAt_euclidean_iff.mp hg
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, cross_apply, Matrix.cons_val_zero]
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_deriv (by ring)
  · dsimp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, cross_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_deriv (by ring)
  · dsimp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, cross_apply, Matrix.cons_val]
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_deriv (by ring)

private lemma differentiableAt_of_normalCross_ne_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) : DifferentiableAt ℝ σ p := by
  by_contra h
  have hf : fderiv ℝ σ p = 0 := fderiv_zero_of_not_differentiableAt h
  apply hnc
  simp [normalCross_def, paramTangent_def, hf]

private lemma deriv_fin2_euclidean {u : ℝ → ℝ²} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (i : Fin 2) :
    deriv (fun r ↦ u r i) t = deriv u t i :=
  ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    hu.hasDerivAt).deriv

private lemma deriv_fin2_pi {v : ℝ → Fin 2 → ℝ} {t : ℝ} (hv : DifferentiableAt ℝ v t)
    (i : Fin 2) :
    deriv (fun r ↦ v r i) t = deriv v t i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
    t hv.hasDerivAt).deriv

private lemma hasDerivAt_proj_pi {v : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hv : DifferentiableAt ℝ v s) (k : Fin 2) :
    HasDerivAt (fun r ↦ v r k) (deriv (fun r ↦ v r k) s) s :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).differentiableAt.comp
    s hv).hasDerivAt

private lemma hasDerivAt_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {s : ℝ} (hf : HasDerivAt (fun t ↦ f (s + t)) f' 0) :
    HasDerivAt f f' s := by
  let g : ℝ → ℝ := fun x ↦ x - s
  have hf0 : HasDerivAt (fun t ↦ f (s + t)) f' (g s) := by dsimp [g]; rw [sub_self]; exact hf
  simpa [Function.comp_def, g, add_sub_cancel] using
    hf0.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).sub_const s : HasDerivAt g 1 s)

private lemma hasDerivAt_along_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {s : ℝ} (hu : DifferentiableAt ℝ u s) :
    HasDerivAt (fun t ↦ u (s + t)) (deriv u s) 0 := by
  have hu0 : HasDerivAt u (deriv u s) (s + 0) := by rw [add_zero]; exact hu.hasDerivAt
  simpa [Function.comp_def] using
    hu0.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).const_add s)

private lemma hasDerivAt_unitNormal_along {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : DifferentiableAt ℝ u s) (hnc : normalCross σ (u s) ≠ 0) :
    DifferentiableAt ℝ (fun r ↦ unitNormal σ (u r)) s := by
  have h0 := hasDerivAt_unitNormal_comp (γ := fun t ↦ u (s + t)) (p := u s)
    (v := deriv u s) (by simp) (hasDerivAt_along_shift hu) hσ hnc
  exact (hasDerivAt_shift h0).differentiableAt

private lemma hasDerivAt_paramTangent_along {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : DifferentiableAt ℝ u s) (i : Fin 2) :
    HasDerivAt (fun r ↦ paramTangent σ (u r) i)
      (∑ l : Fin 2, deriv (fun r ↦ u r l) s • paramSecondDeriv σ (u s) l i) s := by
  have h0 : HasDerivAt (fun t ↦ paramTangent σ (u (s + t)) i)
      (∑ l : Fin 2, deriv u s l • paramSecondDeriv σ (u s) l i) 0 :=
    hasDerivAt_paramTangent_comp (γ := fun t ↦ u (s + t)) (p := u s)
      (v := deriv u s) (by simp) (hasDerivAt_along_shift hu) hσ i
  refine (hasDerivAt_shift h0).congr_deriv (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [deriv_fin2_euclidean hu l]

private lemma hasDerivAt_invFirstFundForm_along {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : DifferentiableAt ℝ u s) (hnc : normalCross σ (u s) ≠ 0) :
    DifferentiableAt ℝ (fun r ↦ invFirstFundForm σ (u r)) s := by
  have h0 := hasDerivAt_invFirstFundForm_comp (γ := fun t ↦ u (s + t)) (p := u s)
    (v := deriv u s) (by simp) (hasDerivAt_along_shift hu) hσ hnc
  exact (hasDerivAt_shift h0).differentiableAt

private lemma hasDerivAt_firstFundForm_along {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : DifferentiableAt ℝ u s) (i j : Fin 2) :
    HasDerivAt (fun r ↦ firstFundForm σ (u r) i j)
      (∑ l : Fin 2,
        Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q i j) (u s) * deriv u s l) s :=
  hasDerivAt_shift (hasDerivAt_firstFundForm_comp (γ := fun t ↦ u (s + t)) (p := u s)
    (v := deriv u s) (by simp) (hasDerivAt_along_shift hu) hσ i j)

private lemma eventually_normalCross_ne_zero {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : DifferentiableAt ℝ u s) (hnc : normalCross σ (u s) ≠ 0) :
    ∀ᶠ r in 𝓝 s, normalCross σ (u r) ≠ 0 := by
  have h0 := hasDerivAt_paramTangent_along hσ hu 0
  have h1 := hasDerivAt_paramTangent_along hσ hu 1
  have hfun : (fun r ↦ normalCross σ (u r)) =
      fun r ↦ toLp 2 (ofLp (paramTangent σ (u r) 0) ⨯₃ ofLp (paramTangent σ (u r) 1)) := by
    funext r; exact normalCross_def σ (u r)
  have hcont : ContinuousAt (fun r ↦ normalCross σ (u r)) s := by
    rw [hfun]; exact (hasDerivAt_cross h0 h1).continuousAt
  exact hcont.eventually_ne hnc

private lemma deriv_comp_eq_sum_paramTangent {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hσ : DifferentiableAt ℝ σ (u t)) (hu : DifferentiableAt ℝ u t) :
    deriv (σ ∘ u) t = ∑ i : Fin 2, deriv (fun r ↦ u r i) t • paramTangent σ (u t) i := by
  have hd : deriv (σ ∘ u) t = fderiv ℝ σ (u t) (deriv u t) :=
    (hσ.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv
  rw [hd, fderiv_eq_sum_paramTangent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_fin2_euclidean hu i]

end Helpers

/-! ### Darboux frame and geodesic curvature -/

section DarbouxFrame

/-- The Darboux conormal vector `V(t) = N(u t) × T(t)` along a curve `u : ℝ → ℝ²` on a
parametrized surface `σ : ℝ² → ℝ³`, where `N` is `unitNormal σ` and `T` is
`InnerProductGeometry.curveTangent (σ ∘ u)`. -/
def darbouxNormal (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) : ℝ³ :=
  toLp 2 (ofLp (unitNormal σ (u t)) ⨯₃ ofLp (InnerProductGeometry.curveTangent (σ ∘ u) t))

/-- Defining formula for `ParametricSurface.darbouxNormal`. -/
theorem darbouxNormal_def (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    darbouxNormal σ u t =
      toLp 2 (ofLp (unitNormal σ (u t)) ⨯₃
        ofLp (InnerProductGeometry.curveTangent (σ ∘ u) t)) := by rfl

/-- The surface unit normal `N(u t)` is orthogonal to `darbouxNormal σ u t`. -/
@[simp]
theorem inner_unitNormal_darbouxNormal (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    inner ℝ (unitNormal σ (u t)) (darbouxNormal σ u t) = 0 := by
  rw [darbouxNormal_def, inner_eq_dot, ofLp_toLp, dot_self_cross]

/-- `darbouxNormal σ u t` is orthogonal to `unitNormal σ (u t)`. -/
@[simp]
theorem inner_darbouxNormal_unitNormal (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    inner ℝ (darbouxNormal σ u t) (unitNormal σ (u t)) = 0 := by
  rw [real_inner_comm, inner_unitNormal_darbouxNormal]

/-- The curve unit tangent `T(t)` is orthogonal to `darbouxNormal σ u t`. -/
@[simp]
theorem inner_curveTangent_darbouxNormal (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    inner ℝ (InnerProductGeometry.curveTangent (σ ∘ u) t) (darbouxNormal σ u t) = 0 := by
  rw [darbouxNormal_def, inner_eq_dot, ofLp_toLp, dot_cross_self]

/-- `darbouxNormal σ u t` is orthogonal to the curve unit tangent `T(t)`. -/
@[simp]
theorem inner_darbouxNormal_curveTangent (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    inner ℝ (darbouxNormal σ u t) (InnerProductGeometry.curveTangent (σ ∘ u) t) = 0 := by
  rw [real_inner_comm, inner_curveTangent_darbouxNormal]

/-- Whenever `u` is differentiable at `t`, the velocity `(σ ∘ u)'(t)` is orthogonal to
`unitNormal σ (u t)`. -/
theorem inner_unitNormal_deriv_comp {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    inner ℝ (unitNormal σ (u t)) (deriv (σ ∘ u) t) = 0 := by
  by_cases hσ : DifferentiableAt ℝ σ (u t)
  · rw [deriv_comp_eq_sum_paramTangent hσ hu, inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_right, inner_unitNormal_paramTangent, mul_zero]
  · have hf : fderiv ℝ σ (u t) = 0 := fderiv_zero_of_not_differentiableAt hσ
    have hnc : normalCross σ (u t) = 0 := by simp [normalCross_def, paramTangent_def, hf]
    rw [unitNormal_of_normalCross_eq_zero hnc, inner_zero_left]

/-- Whenever `u` is differentiable at `t`, the surface unit normal `N(u t)` is orthogonal to
`curveTangent (σ ∘ u) t`. -/
theorem inner_unitNormal_curveTangent {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    inner ℝ (unitNormal σ (u t)) (InnerProductGeometry.curveTangent (σ ∘ u) t) = 0 := by
  rw [InnerProductGeometry.curveTangent_def, real_inner_smul_right,
    inner_unitNormal_deriv_comp hu, mul_zero]

/-- At a regular surface point along a differentiable regular curve (`normalCross σ (u t) ≠ 0`,
`DifferentiableAt ℝ u t`, `deriv (σ ∘ u) t ≠ 0`), `darbouxNormal σ u t` has Euclidean norm `1`. -/
theorem norm_darbouxNormal {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hnc : normalCross σ (u t) ≠ 0)
    (hreg : deriv (σ ∘ u) t ≠ 0) :
    ‖darbouxNormal σ u t‖ = 1 :=
  (TauCeti.cross_orthonormal (norm_unitNormal_of_ne_zero hnc)
    (InnerProductGeometry.norm_curveTangent hreg) (inner_unitNormal_curveTangent hu)).1

/-- At a regular surface point along a differentiable regular curve,
`inner ℝ (darbouxNormal σ u t) (darbouxNormal σ u t) = 1`. -/
theorem inner_self_darbouxNormal {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hnc : normalCross σ (u t) ≠ 0)
    (hreg : deriv (σ ∘ u) t ≠ 0) :
    inner ℝ (darbouxNormal σ u t) (darbouxNormal σ u t) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_darbouxNormal hu hnc hreg, one_pow]

/-- The **geodesic curvature** `κ_g(t) = ‖(σ ∘ u)'(t)‖⁻¹ ⟨N(u t), T(t) × T'(t)⟩` of a curve
`u : ℝ → ℝ²` on a parametrized surface `σ : ℝ² → ℝ³` at parameter `t`. -/
def geodesicCurvature (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) : ℝ :=
  ‖deriv (σ ∘ u) t‖⁻¹ *
    inner ℝ (unitNormal σ (u t))
      (toLp 2 (ofLp (InnerProductGeometry.curveTangent (σ ∘ u) t) ⨯₃
        ofLp (deriv (InnerProductGeometry.curveTangent (σ ∘ u)) t)))

/-- Defining formula for `ParametricSurface.geodesicCurvature`. -/
theorem geodesicCurvature_def (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    geodesicCurvature σ u t =
      ‖deriv (σ ∘ u) t‖⁻¹ *
        inner ℝ (unitNormal σ (u t))
          (toLp 2 (ofLp (InnerProductGeometry.curveTangent (σ ∘ u) t) ⨯₃
            ofLp (deriv (InnerProductGeometry.curveTangent (σ ∘ u)) t))) := by rfl

/-- **Darboux-normal derivative formula for geodesic curvature:**
`geodesicCurvature σ u t = ‖(σ ∘ u)'(t)‖⁻¹ ⟨darbouxNormal σ u t, T'(t)⟩`. -/
theorem geodesicCurvature_eq_inner_darbouxNormal_deriv (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    geodesicCurvature σ u t =
      ‖deriv (σ ∘ u) t‖⁻¹ *
        inner ℝ (darbouxNormal σ u t)
          (deriv (InnerProductGeometry.curveTangent (σ ∘ u)) t) := by
  rw [geodesicCurvature_def, darbouxNormal_def, scalar_triple_assoc]

/-- **Frenet relation for geodesic curvature:** for a `C²` regular curve `σ ∘ u` at `t`,
`κ_g(t) = frenetCurvature (σ ∘ u) t * ⟨unitNormal σ (u t), curveBinormal (σ ∘ u) t⟩`. -/
theorem geodesicCurvature_eq_frenet {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (σ ∘ u) t) (hreg : deriv (σ ∘ u) t ≠ 0) :
    geodesicCurvature σ u t =
      InnerProductGeometry.frenetCurvature (σ ∘ u) t *
        inner ℝ (unitNormal σ (u t)) (InnerProductGeometry.curveBinormal (σ ∘ u) t) := by
  have hn0 : ‖deriv (σ ∘ u) t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [geodesicCurvature_def, InnerProductGeometry.deriv_curveTangent hγ hreg, ofLp_smul,
    map_smul, toLp_smul, ← InnerProductGeometry.curveBinormal_def, real_inner_smul_right]
  field_simp [hn0]

/-- **Differentiating `⟨darbouxNormal, curveTangent⟩ = 0`:** whenever both `darbouxNormal σ u` and
`curveTangent (σ ∘ u)` are differentiable at `t`,
`geodesicCurvature σ u t = -‖(σ ∘ u)'(t)‖⁻¹ * ⟨deriv (darbouxNormal σ u) t, T(t)⟩`. -/
theorem geodesicCurvature_eq_neg_inner_deriv_darbouxNormal {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hV : DifferentiableAt ℝ (darbouxNormal σ u) t)
    (hT : DifferentiableAt ℝ (InnerProductGeometry.curveTangent (σ ∘ u)) t) :
    geodesicCurvature σ u t =
      -‖deriv (σ ∘ u) t‖⁻¹ *
        inner ℝ (deriv (darbouxNormal σ u) t) (InnerProductGeometry.curveTangent (σ ∘ u) t) := by
  have hconst :
      (fun r ↦ inner ℝ (darbouxNormal σ u r) (InnerProductGeometry.curveTangent (σ ∘ u) r)) =
        fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ inner_darbouxNormal_curveTangent σ u r
  have hd := (hV.hasDerivAt.inner ℝ hT.hasDerivAt).unique
    (hconst ▸ hasDerivAt_const t (0 : ℝ))
  have hneg :
      inner ℝ (darbouxNormal σ u t) (deriv (InnerProductGeometry.curveTangent (σ ∘ u)) t) =
        -inner ℝ (deriv (darbouxNormal σ u) t) (InnerProductGeometry.curveTangent (σ ∘ u) t) := by
    linarith
  rw [geodesicCurvature_eq_inner_darbouxNormal_deriv, hneg]
  ring

end DarbouxFrame

/-! ### Contravariant Darboux normal coordinates and Fermi second-order acceleration -/

section DarbouxNormalCoordinates

/-- Contravariant coordinates of `darbouxNormal σ u t` in the coordinate tangent basis
`{∂₀σ(u t), ∂₁σ(u t)}`: `v = I(u t)⁻¹ (⟨V(t), ∂_i σ(u t)⟩)_i`. -/
def darbouxNormalCoord (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) : Fin 2 → ℝ :=
  invFirstFundForm σ (u t) *ᵥ fun i ↦ inner ℝ (darbouxNormal σ u t) (paramTangent σ (u t) i)

/-- Defining formula for `ParametricSurface.darbouxNormalCoord`. -/
theorem darbouxNormalCoord_def (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    darbouxNormalCoord σ u t =
      invFirstFundForm σ (u t) *ᵥ
        fun i ↦ inner ℝ (darbouxNormal σ u t) (paramTangent σ (u t) i) := by rfl

/-- Entrywise evaluation of `ParametricSurface.darbouxNormalCoord`. -/
@[simp]
theorem darbouxNormalCoord_apply (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) (i : Fin 2) :
    darbouxNormalCoord σ u t i =
      ∑ j : Fin 2, invFirstFundForm σ (u t) i j *
        inner ℝ (darbouxNormal σ u t) (paramTangent σ (u t) j) := by rfl

/-- **Tangent-basis reconstruction of `darbouxNormal`:** at a regular surface point
(`normalCross σ (u t) ≠ 0`),
`∑ i, darbouxNormalCoord σ u t i • paramTangent σ (u t) i = darbouxNormal σ u t`. -/
theorem sum_darbouxNormalCoord_smul_paramTangent {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hnc : normalCross σ (u t) ≠ 0) :
    ∑ i : Fin 2, darbouxNormalCoord σ u t i • paramTangent σ (u t) i = darbouxNormal σ u t := by
  set W : ℝ³ := ∑ i : Fin 2, darbouxNormalCoord σ u t i • paramTangent σ (u t) i
  set d : ℝ³ := darbouxNormal σ u t - W
  have hd_tang : ∀ m : Fin 2, inner ℝ (paramTangent σ (u t) m) d = 0 := by
    intro m
    have hinnerW : inner ℝ (paramTangent σ (u t) m) W =
        inner ℝ (darbouxNormal σ u t) (paramTangent σ (u t) m) := by
      have hmul : ∀ j : Fin 2, (∑ i : Fin 2, firstFundForm σ (u t) m i *
          invFirstFundForm σ (u t) i j) = if m = j then 1 else 0 := fun j ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (firstFundForm_mul_invFirstFundForm hnc) m) j
      simp only [W, inner_sum, real_inner_smul_right, darbouxNormalCoord_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ j : Fin 2, ∑ i : Fin 2, (invFirstFundForm σ (u t) i j *
              inner ℝ (darbouxNormal σ u t) (paramTangent σ (u t) j)) *
            inner ℝ (paramTangent σ (u t) m) (paramTangent σ (u t) i)
          = ∑ j : Fin 2, (∑ i : Fin 2, firstFundForm σ (u t) m i * invFirstFundForm σ (u t) i j) *
              inner ℝ (darbouxNormal σ u t) (paramTangent σ (u t) j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← firstFundForm_apply]; ring
        _ = inner ℝ (darbouxNormal σ u t) (paramTangent σ (u t) m) := by
            simp_rw [hmul]; simp
    rw [inner_sub_right, hinnerW, real_inner_comm (darbouxNormal σ u t), sub_self]
  have hd_orth : d ∈ (fderiv ℝ σ (u t)).rangeᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_eq_sum_paramTangent, sum_inner]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [real_inner_smul_left, hd_tang m, mul_zero]
  have hd_eq : d = inner ℝ (unitNormal σ (u t)) d • unitNormal σ (u t) :=
    eq_smul_unitNormal_of_mem_orthogonal hnc hd_orth
  have hWN : inner ℝ (unitNormal σ (u t)) W = 0 := by
    simp only [W, inner_sum, real_inner_smul_right, inner_unitNormal_paramTangent, mul_zero,
      Finset.sum_const_zero]
  have hd_N : inner ℝ (unitNormal σ (u t)) d = 0 := by
    rw [inner_sub_right, inner_unitNormal_darbouxNormal, hWN, sub_zero]
  rw [hd_N, zero_smul] at hd_eq
  exact (sub_eq_zero.mp hd_eq).symm

/-- **Metric orthogonality between curve velocity and `darbouxNormalCoord`:** at a regular surface
point along a differentiable curve `u`, `∑ i j, I_{ij}(u t) (u_i)'(t) v_j(t) = 0`. -/
theorem firstFundForm_dot_deriv_darbouxNormalCoord {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hnc : normalCross σ (u t) ≠ 0) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      firstFundForm σ (u t) i j * deriv (fun r ↦ u r i) t * darbouxNormalCoord σ u t j = 0 := by
  have hσ : DifferentiableAt ℝ σ (u t) := differentiableAt_of_normalCross_ne_zero hnc
  have hsum : ∀ i : Fin 2,
      (∑ j : Fin 2, firstFundForm σ (u t) i j * deriv (fun r ↦ u r i) t *
        darbouxNormalCoord σ u t j) =
      deriv (fun r ↦ u r i) t * inner ℝ (paramTangent σ (u t) i) (darbouxNormal σ u t) := by
    intro i; rw [← sum_darbouxNormalCoord_smul_paramTangent hnc, inner_sum]
    simp_rw [real_inner_smul_right, firstFundForm_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvel : ∑ i : Fin 2, deriv (fun r ↦ u r i) t *
      inner ℝ (paramTangent σ (u t) i) (darbouxNormal σ u t) =
      inner ℝ (deriv (σ ∘ u) t) (darbouxNormal σ u t) := by
    rw [deriv_comp_eq_sum_paramTangent hσ hu, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
  simp_rw [hsum, hvel]
  by_cases hreg : deriv (σ ∘ u) t = 0
  · simp [hreg]
  · have htan : deriv (σ ∘ u) t =
        ‖deriv (σ ∘ u) t‖ • InnerProductGeometry.curveTangent (σ ∘ u) t := by
      rw [InnerProductGeometry.curveTangent_def, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
    rw [htan, real_inner_smul_left, inner_curveTangent_darbouxNormal, mul_zero]

/-- **Unit-length metric identity for `darbouxNormalCoord`:** at a regular surface point along a
differentiable regular curve,
`∑ i j, firstFundForm σ (u t) i j * darbouxNormalCoord σ u t i * v_j = 1`. -/
theorem firstFundForm_dot_darbouxNormalCoord_self {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hnc : normalCross σ (u t) ≠ 0)
    (hreg : deriv (σ ∘ u) t ≠ 0) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      firstFundForm σ (u t) i j *
        darbouxNormalCoord σ u t i * darbouxNormalCoord σ u t j = 1 := by
  have hid : ∑ i : Fin 2, ∑ j : Fin 2,
      firstFundForm σ (u t) i j * darbouxNormalCoord σ u t i * darbouxNormalCoord σ u t j =
      inner ℝ (∑ i : Fin 2, darbouxNormalCoord σ u t i • paramTangent σ (u t) i)
        (∑ j : Fin 2, darbouxNormalCoord σ u t j • paramTangent σ (u t) j) := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, firstFundForm_apply]; ring
  rw [hid, sum_darbouxNormalCoord_smul_paramTangent hnc, inner_self_darbouxNormal hu hnc hreg]

/-- Differentiability of `darbouxNormal σ u` along a `C²` curve on a `C²` regular surface. -/
theorem differentiableAt_darbouxNormal {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u t)) (hu : ContDiffAt ℝ 2 u t) (hnc : normalCross σ (u t) ≠ 0)
    (hreg : deriv (σ ∘ u) t ≠ 0) :
    DifferentiableAt ℝ (darbouxNormal σ u) t := by
  have hN := hasDerivAt_unitNormal_along hσ (hu.differentiableAt (by norm_num)) hnc
  have hT := (InnerProductGeometry.hasDerivAt_curveTangent (hσ.comp t hu) hreg).differentiableAt
  exact (hasDerivAt_cross hN.hasDerivAt hT.hasDerivAt).differentiableAt

/-- Differentiability of `darbouxNormalCoord σ u` along a `C²` curve on a `C²` regular surface. -/
theorem differentiableAt_darbouxNormalCoord {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u t)) (hu : ContDiffAt ℝ 2 u t) (hnc : normalCross σ (u t) ≠ 0)
    (hreg : deriv (σ ∘ u) t ≠ 0) :
    DifferentiableAt ℝ (darbouxNormalCoord σ u) t := by
  have hu1 : DifferentiableAt ℝ u t := hu.differentiableAt (by norm_num)
  have hinv := hasDerivAt_invFirstFundForm_along hσ hu1 hnc
  have hV := differentiableAt_darbouxNormal hσ hu hnc hreg
  have hvec : DifferentiableAt ℝ
      (fun r i ↦ inner ℝ (darbouxNormal σ u r) (paramTangent σ (u r) i)) t :=
    differentiableAt_pi.mpr fun i ↦
      hV.inner ℝ (hasDerivAt_paramTangent_along hσ hu1 i).differentiableAt
  have hfun : darbouxNormalCoord σ u = fun r ↦ invFirstFundForm σ (u r) *ᵥ
      fun i ↦ inner ℝ (darbouxNormal σ u r) (paramTangent σ (u r) i) :=
    funext fun r ↦ darbouxNormalCoord_def σ u r
  rw [hfun]
  exact (hasDerivAt_matrix_mulVec hinv.hasDerivAt hvec.hasDerivAt).differentiableAt

/-- Second-order Fermi geodesic acceleration in parameter coordinates:
`wⁱ(t) = -∑_{k, l} Γⁱ_{kl}(u t) vᵏ(t) vˡ(t)`, where `v = darbouxNormalCoord σ u t`. -/
def fermiSecondOrder (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ -∑ k : Fin 2, ∑ l : Fin 2,
    christoffelSecond σ (u t) i k l * darbouxNormalCoord σ u t k * darbouxNormalCoord σ u t l

/-- Defining formula for `ParametricSurface.fermiSecondOrder`. -/
theorem fermiSecondOrder_def (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) :
    fermiSecondOrder σ u t = fun i ↦
      -∑ k : Fin 2, ∑ l : Fin 2,
        christoffelSecond σ (u t) i k l *
          darbouxNormalCoord σ u t k * darbouxNormalCoord σ u t l := by rfl

/-- Entrywise evaluation of `ParametricSurface.fermiSecondOrder`. -/
@[simp]
theorem fermiSecondOrder_apply (σ : ℝ² → ℝ³) (u : ℝ → ℝ²) (t : ℝ) (i : Fin 2) :
    fermiSecondOrder σ u t i =
      -∑ k : Fin 2, ∑ l : Fin 2,
        christoffelSecond σ (u t) i k l *
          darbouxNormalCoord σ u t k * darbouxNormalCoord σ u t l := by rfl

private lemma differentiableAt_paramSecondDeriv_comp {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hσ : ContDiffAt ℝ 3 σ (u t)) (hu : DifferentiableAt ℝ u t) (k l : Fin 2) :
    DifferentiableAt ℝ (fun r ↦ paramSecondDeriv σ (u r) k l) t := by
  have htan : ContDiffAt ℝ 2 (fun p ↦ paramTangent σ p l) (u t) :=
    (hσ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  exact (((htan.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)).comp t hu

/-- Differentiability of `fermiSecondOrder σ u` at `t` when `σ` is `C³` at `u t` and `u` is
`C²` at `t` with regular surface and curve velocities. -/
theorem differentiableAt_fermiSecondOrder {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {t : ℝ}
    (hσ : ContDiffAt ℝ 3 σ (u t)) (hu : ContDiffAt ℝ 2 u t) (hnc : normalCross σ (u t) ≠ 0)
    (hreg : deriv (σ ∘ u) t ≠ 0) :
    DifferentiableAt ℝ (fermiSecondOrder σ u) t := by
  have hσ2 : ContDiffAt ℝ 2 σ (u t) := hσ.of_le (by norm_num)
  have hu1 : DifferentiableAt ℝ u t := hu.differentiableAt (by norm_num)
  have hinv := hasDerivAt_invFirstFundForm_along hσ2 hu1 hnc
  have hv := differentiableAt_darbouxNormalCoord hσ2 hu hnc hreg
  have hchrist :
      ∀ i k l : Fin 2, DifferentiableAt ℝ (fun r ↦ christoffelSecond σ (u r) i k l) t :=
    fun i k l ↦ by
      simp_rw [christoffelSecond_def, christoffelFirst_def]
      refine DifferentiableAt.fun_sum fun m _ ↦
        (hasDerivAt_matrix_iff_entrywise.mp hinv.hasDerivAt i m).differentiableAt.mul
          ((differentiableAt_paramSecondDeriv_comp hσ hu1 k l).inner ℝ
            (hasDerivAt_paramTangent_along hσ2 hu1 m).differentiableAt)
  refine differentiableAt_pi.mpr fun i ↦ ?_
  simp_rw [fermiSecondOrder_apply]
  refine (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_).neg
  exact ((hchrist i k l).mul (hasDerivAt_proj_pi hv k).differentiableAt).mul
    (hasDerivAt_proj_pi hv l).differentiableAt

end DarbouxNormalCoordinates

/-! ### Second-order Fermi normal coordinate map and first-order metric derivatives -/

section FermiNormalCoordinates

/-- Second-order Fermi normal coordinate map in parameter space along a curve `u : ℝ → ℝ²`:
`Φ(s, q) = u(s) + q v(s) + (q² / 2) w(s)`. -/
def fermiStripCoord (u : ℝ → ℝ²) (v w : ℝ → Fin 2 → ℝ) (p : ℝ²) : ℝ² :=
  u (p 0) + p 1 • toLp 2 (v (p 0)) + ((p 1) ^ 2 / 2) • toLp 2 (w (p 0))

/-- Defining formula for `ParametricSurface.fermiStripCoord`. -/
theorem fermiStripCoord_def (u : ℝ → ℝ²) (v w : ℝ → Fin 2 → ℝ) (p : ℝ²) :
    fermiStripCoord u v w p =
      u (p 0) + p 1 • toLp 2 (v (p 0)) + ((p 1) ^ 2 / 2) • toLp 2 (w (p 0)) := by rfl

/-- Coordinatewise evaluation of `ParametricSurface.fermiStripCoord`. -/
@[simp]
theorem fermiStripCoord_apply (u : ℝ → ℝ²) (v w : ℝ → Fin 2 → ℝ) (p : ℝ²) (i : Fin 2) :
    fermiStripCoord u v w p i =
      u (p 0) i + p 1 * v (p 0) i + ((p 1) ^ 2 / 2) * w (p 0) i := by
  simp [fermiStripCoord_def]

/-- Evaluation of `ParametricSurface.fermiStripCoord` at `q = 0`. -/
@[simp]
theorem fermiStripCoord_zero (u : ℝ → ℝ²) (v w : ℝ → Fin 2 → ℝ) (s : ℝ) :
    fermiStripCoord u v w (toLp 2 ![s, 0]) = u s := by
  simp [fermiStripCoord_def]

private def toLpCLM : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
  LinearMap.mkContinuous
    { toFun := toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 2 fun x ↦ by
      change ‖toLp 2 x‖ ≤ 2 * ‖x‖
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      have h0 : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
      have h1 : |x 1| ≤ ‖x‖ := norm_le_pi_norm x 1
      have hs0 : x 0 * x 0 ≤ ‖x‖ ^ 2 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
      have hs1 : x 1 * x 1 ≤ ‖x‖ ^ 2 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
      nlinarith [sq_nonneg ‖x‖]

private lemma toLpCLM_apply (x : Fin 2 → ℝ) : toLpCLM x = toLp 2 x := rfl

private lemma continuousAt_toLp_comp_P0 {v : ℝ → Fin 2 → ℝ} {s q : ℝ} (hv : ContinuousAt v s) :
    ContinuousAt (fun p : ℝ² ↦ toLp 2 (v (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p)))
      (toLp 2 ![s, q]) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hP0p : P0 (toLp 2 ![s, q]) = s := by simp [P0]
  have hv' : ContinuousAt v (P0 (toLp 2 ![s, q])) := by rw [hP0p]; exact hv
  simpa only [Function.comp_def, toLpCLM_apply] using
    toLpCLM.continuous.continuousAt.comp (hv'.comp P0.continuous.continuousAt)

private lemma hasFDerivAt_toLp_comp_P0 {v : ℝ → Fin 2 → ℝ} {s q : ℝ}
    (hv : DifferentiableAt ℝ v s) :
    HasFDerivAt (fun p : ℝ² ↦ toLp 2 (v (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p)))
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (toLp 2 (deriv v s)))
      (toLp 2 ![s, q]) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hP0p : P0 (toLp 2 ![s, q]) = s := by simp [P0]
  have hv' : HasDerivAt v (deriv v s) (P0 (toLp 2 ![s, q])) := by rw [hP0p]; exact hv.hasDerivAt
  have h1 := toLpCLM.hasFDerivAt.comp (toLp 2 ![s, q])
    (hv'.hasFDerivAt.comp (toLp 2 ![s, q]) P0.hasFDerivAt)
  exact h1.congr_fderiv (by ext ξ i; simp [P0, toLpCLM_apply])

private lemma hasFDerivAt_smul_zero_of_continuousAt {g : ℝ² → ℝ} {g' : ℝ² →L[ℝ] ℝ}
    {h : ℝ² → ℝ²} {x₀ : ℝ²} (hg0 : g x₀ = 0) (hg : HasFDerivAt g g' x₀)
    (hh : ContinuousAt h x₀) :
    HasFDerivAt (fun x ↦ g x • h x) (g'.smulRight (h x₀)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := max ‖h x₀‖ 1
  let C : ℝ := 1 + ‖g'‖
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC : 0 < C := by dsimp [C]; linarith [norm_nonneg g']
  have hgo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg))
    (lt_min one_pos (by positivity) : (0 : ℝ) < min 1 (c / (2 * M)))
  have hht : Filter.Tendsto (fun ξ : ℝ² ↦ ‖h (x₀ + ξ) - h x₀‖) (𝓝 0) (𝓝 0) := by
    have hid : Filter.Tendsto (fun ξ : ℝ² ↦ ξ) (𝓝 0) (𝓝 0) := Filter.tendsto_id
    have hadd : Filter.Tendsto (fun ξ : ℝ² ↦ x₀ + ξ) (𝓝 0) (𝓝 x₀) := by
      simpa using (tendsto_const_nhds (x := x₀)).add hid
    have ht := ((hh.tendsto.comp hadd).sub_const (h x₀)).norm
    rwa [sub_self, norm_zero] at ht
  filter_upwards [hgo, (tendsto_order.mp hht).2 (c / (2 * C)) (div_pos hc (by positivity))]
    with ξ hξg hξh
  have hg1 : ‖g (x₀ + ξ) - g x₀ - g' ξ‖ ≤ 1 * ‖ξ‖ :=
    hξg.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have hg2 : ‖g (x₀ + ξ) - g x₀ - g' ξ‖ ≤ (c / (2 * M)) * ‖ξ‖ :=
    hξg.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have hg_le : ‖g (x₀ + ξ)‖ ≤ C * ‖ξ‖ := by
    calc ‖g (x₀ + ξ)‖ = ‖(g (x₀ + ξ) - g x₀ - g' ξ) + g' ξ‖ := by
          rw [hg0, sub_zero, sub_add_cancel]
      _ ≤ ‖g (x₀ + ξ) - g x₀ - g' ξ‖ + ‖g' ξ‖ := norm_add_le _ _
      _ ≤ 1 * ‖ξ‖ + ‖g'‖ * ‖ξ‖ := add_le_add hg1 (g'.le_opNorm ξ)
      _ = C * ‖ξ‖ := by dsimp [C]; ring
  have hsplit : g (x₀ + ξ) • h (x₀ + ξ) - g x₀ • h x₀ - (g'.smulRight (h x₀)) ξ =
      g (x₀ + ξ) • (h (x₀ + ξ) - h x₀) + (g (x₀ + ξ) - g x₀ - g' ξ) • h x₀ := by
    simp only [hg0, zero_smul, sub_zero, smul_sub, sub_smul, ContinuousLinearMap.smulRight_apply]
    abel
  calc ‖g (x₀ + ξ) • h (x₀ + ξ) - g x₀ • h x₀ - (g'.smulRight (h x₀)) ξ‖
      ≤ ‖g (x₀ + ξ)‖ * ‖h (x₀ + ξ) - h x₀‖ + ‖g (x₀ + ξ) - g x₀ - g' ξ‖ * ‖h x₀‖ := by
        rw [hsplit]; exact (norm_add_le _ _).trans_eq (by simp only [norm_smul])
    _ ≤ (C * ‖ξ‖) * (c / (2 * C)) + ((c / (2 * M)) * ‖ξ‖) * M := add_le_add
        (mul_le_mul hg_le hξh.le (norm_nonneg _) (by positivity))
        (mul_le_mul hg2 (le_max_left _ _) (norm_nonneg _) (by positivity))
    _ = c * ‖ξ‖ := by field_simp [hC.ne', hM.ne']; ring

private lemma hasFDerivAt_fermiStripCoord_zero {u : ℝ → ℝ²} {v w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : ContinuousAt v s) (hw : ContinuousAt w s) :
    HasFDerivAt (fermiStripCoord u v w)
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (deriv u s) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (toLp 2 (v s)))
      (toLp 2 ![s, 0]) := by
  let p₀ : ℝ² := toLp 2 ![s, 0]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hP0p : P0 p₀ = s := by simp [p₀, P0]
  have hu_at : HasDerivAt u (deriv u s) (P0 p₀) := by rw [hP0p]; exact hu.hasDerivAt
  have hu0 : HasFDerivAt (fun p : ℝ² ↦ u (P0 p)) (P0.smulRight (deriv u s)) p₀ :=
    (hu_at.hasFDerivAt.comp p₀ P0.hasFDerivAt).congr_fderiv (by ext ξ i; simp [P0])
  have hv0 := hasFDerivAt_smul_zero_of_continuousAt
    (show P1 p₀ = 0 by simp [p₀, P1]) P1.hasFDerivAt (continuousAt_toLp_comp_P0 hv)
  have hP1sq : HasFDerivAt (fun p : ℝ² ↦ (P1 p) ^ 2 / 2) (0 : ℝ² →L[ℝ] ℝ) p₀ := by
    have h1 := ((P1.hasFDerivAt (x := p₀)).pow 2).const_mul (1 / 2 : ℝ)
    have hfun : (fun p : ℝ² ↦ (1 / 2 : ℝ) * (P1 p) ^ 2) = fun p ↦ (P1 p) ^ 2 / 2 := by
      funext p; ring
    rw [hfun] at h1
    exact h1.congr_fderiv (by ext ξ; simp [p₀, P1])
  have hw0 := hasFDerivAt_smul_zero_of_continuousAt
    (show (P1 p₀) ^ 2 / 2 = 0 by simp [p₀, P1]) hP1sq (continuousAt_toLp_comp_P0 hw)
  have hfun : (fun p : ℝ² ↦ u (P0 p) + P1 p • toLp 2 (v (P0 p)) +
      ((P1 p) ^ 2 / 2) • toLp 2 (w (P0 p))) = fermiStripCoord u v w := by
    funext p; exact (fermiStripCoord_def u v w p).symm
  rw [← hfun]
  exact ((hu0.fun_add hv0).fun_add hw0).congr_fderiv (by ext ξ i; simp [P0, P1, hP0p])

/-- Coordinate tangent vectors of `σ ∘ fermiStripCoord u v w` at `q = 0`. -/
theorem paramTangent_comp_fermiStripCoord_zero {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {v w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : DifferentiableAt ℝ σ (u s)) (hu : DifferentiableAt ℝ u s)
    (hv : ContinuousAt v s) (hw : ContinuousAt w s) (i : Fin 2) :
    paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, 0]) i =
      if i = 0 then deriv (σ ∘ u) s
      else ∑ k : Fin 2, v s k • paramTangent σ (u s) k := by
  let p₀ : ℝ² := toLp 2 ![s, 0]
  have hΦ := hasFDerivAt_fermiStripCoord_zero hu hv hw
  have hΦ0 : fermiStripCoord u v w p₀ = u s := fermiStripCoord_zero u v w s
  have hcomp := ((hΦ0.symm ▸ hσ).hasFDerivAt.comp p₀ hΦ).fderiv
  rw [paramTangent_def, hcomp, ContinuousLinearMap.comp_apply, hΦ0]
  fin_cases i
  · have harg :
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (deriv u s) +
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (toLp 2 (v s)))
          (EuclideanSpace.single (0 : Fin 2) 1) = deriv u s := by simp
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, harg]
    exact ((hσ.hasFDerivAt.comp_hasDerivAt s hu.hasDerivAt).deriv).symm
  · have harg :
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (deriv u s) +
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (toLp 2 (v s)))
          (EuclideanSpace.single (1 : Fin 2) 1) = toLp 2 (v s) := by simp
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, harg, fderiv_eq_sum_paramTangent]

/-- At `q = 0`, the second coordinate tangent of
`σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w` coincides with `darbouxNormal σ u s`. -/
theorem paramTangent_comp_fermiStripCoord_zero_one_darboux {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : ContinuousAt (darbouxNormalCoord σ u) s)
    (hw : ContinuousAt w s) (hnc : normalCross σ (u s) ≠ 0) :
    paramTangent (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w) (toLp 2 ![s, 0]) 1 =
      darbouxNormal σ u s := by
  have hσ := differentiableAt_of_normalCross_ne_zero hnc
  rw [paramTangent_comp_fermiStripCoord_zero hσ hu hv hw 1]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
  exact sum_darbouxNormalCoord_smul_paramTangent hnc

/-- At `q = 0` along a curve with unit speed at `s`, the induced metric of
`σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w` is the `2 × 2` identity matrix. -/
theorem firstFundForm_comp_fermiStripCoord_zero {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : ContinuousAt (darbouxNormalCoord σ u) s)
    (hw : ContinuousAt w s) (hnc : normalCross σ (u s) ≠ 0)
    (hspeed : ‖deriv (σ ∘ u) s‖ = 1) :
    firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w) (toLp 2 ![s, 0]) = 1 := by
  have hσ := differentiableAt_of_normalCross_ne_zero hnc
  have hreg : deriv (σ ∘ u) s ≠ 0 := fun h ↦ by simp [h] at hspeed
  have hT0 :
      paramTangent (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w) (toLp 2 ![s, 0]) 0 =
        deriv (σ ∘ u) s := by
    simpa using paramTangent_comp_fermiStripCoord_zero hσ hu hv hw 0
  have hT1 := paramTangent_comp_fermiStripCoord_zero_one_darboux hu hv hw hnc
  have hT0_eq : deriv (σ ∘ u) s = InnerProductGeometry.curveTangent (σ ∘ u) s := by
    rw [InnerProductGeometry.curveTangent_def, hspeed, inv_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstFundForm_apply, hT0, hT1, hT0_eq, InnerProductGeometry.norm_curveTangent hreg,
      norm_darbouxNormal hu hnc hreg]

private lemma hasFDerivAt_fermiStripCoord_at {u : ℝ → ℝ²} {v w : ℝ → Fin 2 → ℝ} {s q : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) (hw : DifferentiableAt ℝ w s) :
    HasFDerivAt (fermiStripCoord u v w)
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (deriv u s + q • toLp 2 (deriv v s) + (q ^ 2 / 2) • toLp 2 (deriv w s)) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (toLp 2 (v s) + q • toLp 2 (w s)))
      (toLp 2 ![s, q]) := by
  let p : ℝ² := toLp 2 ![s, q]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hP0p : P0 p = s := by simp [p, P0]
  have hP1p : P1 p = q := by simp [p, P1]
  have hu_at : HasDerivAt u (deriv u s) (P0 p) := by rw [hP0p]; exact hu.hasDerivAt
  have hu0 : HasFDerivAt (fun x : ℝ² ↦ u (P0 x)) (P0.smulRight (deriv u s)) p :=
    (hu_at.hasFDerivAt.comp p P0.hasFDerivAt).congr_fderiv (by ext ξ i; simp [P0])
  have hv0 : HasFDerivAt (fun x : ℝ² ↦ P1 x • toLp 2 (v (P0 x)))
      (P0.smulRight (q • toLp 2 (deriv v s)) + P1.smulRight (toLp 2 (v s))) p :=
    (P1.hasFDerivAt.fun_smul (hasFDerivAt_toLp_comp_P0 hv)).congr_fderiv
      (by ext ξ i; simp [P0, P1]; ring)
  have hP1sq : HasFDerivAt (fun x : ℝ² ↦ (P1 x) ^ 2 / 2) (q • P1) p := by
    have h1 := ((P1.hasFDerivAt (x := p)).pow 2).const_mul (1 / 2 : ℝ)
    have hfun : (fun x : ℝ² ↦ (1 / 2 : ℝ) * (P1 x) ^ 2) = fun x ↦ (P1 x) ^ 2 / 2 := by
      funext x; ring
    rw [hfun] at h1
    exact h1.congr_fderiv (by ext ξ; simp [p, P1]; ring)
  have hw0 : HasFDerivAt (fun x : ℝ² ↦ ((P1 x) ^ 2 / 2) • toLp 2 (w (P0 x)))
      (P0.smulRight ((q ^ 2 / 2) • toLp 2 (deriv w s)) + P1.smulRight (q • toLp 2 (w s))) p :=
    (hP1sq.fun_smul (hasFDerivAt_toLp_comp_P0 hw)).congr_fderiv
      (by ext ξ i; simp [p, P0, P1]; ring)
  have hfun : (fun x : ℝ² ↦ u (P0 x) + P1 x • toLp 2 (v (P0 x)) +
      ((P1 x) ^ 2 / 2) • toLp 2 (w (P0 x))) = fermiStripCoord u v w := by
    funext x; exact (fermiStripCoord_def u v w x).symm
  rw [← hfun]
  exact ((hu0.fun_add hv0).fun_add hw0).congr_fderiv (by ext ξ i; simp [P0, P1]; ring)

private lemma hasDerivAt_paramTangent_fermiStripCoord_zero {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {v w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : DifferentiableAt ℝ u s)
    (hv : DifferentiableAt ℝ v s) (hw : DifferentiableAt ℝ w s) :
    HasDerivAt
        (fun q ↦ paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 0)
        (∑ k : Fin 2, deriv (fun r ↦ v r k) s • paramTangent σ (u s) k +
          ∑ k : Fin 2, deriv (fun r ↦ u r k) s •
            ∑ l : Fin 2, v s l • paramSecondDeriv σ (u s) l k) 0 ∧
      HasDerivAt
        (fun q ↦ paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 1)
        (∑ k : Fin 2, w s k • paramTangent σ (u s) k +
          ∑ k : Fin 2, v s k •
            ∑ l : Fin 2, v s l • paramSecondDeriv σ (u s) l k) 0 := by
  let Φ := fermiStripCoord u v w
  let ψ : ℝ → ℝ² := fun q ↦ u s + q • toLp 2 (v s) + (q ^ 2 / 2) • toLp 2 (w s)
  have hψ0 : ψ 0 = u s := by simp [ψ]
  have hψ_deriv : HasDerivAt ψ (toLp 2 (v s)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (toLp 2 (v s))).const_add (u s)
    have hq : HasDerivAt (fun q : ℝ ↦ q ^ 2 / 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2
    exact (h1.fun_add (hq.smul_const (toLp 2 (w s)))).congr_deriv (by simp)
  have hev_diff : ∀ᶠ q in 𝓝 (0 : ℝ), DifferentiableAt ℝ σ (ψ q) :=
    hψ_deriv.continuousAt.eventually (hψ0 ▸
      ((hσ.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)))
  have hΦ_tan : ∀ q, DifferentiableAt ℝ σ (ψ q) → ∀ idx : Fin 2,
      paramTangent (σ ∘ Φ) (toLp 2 ![s, q]) idx =
        fderiv ℝ σ (ψ q)
          (if idx = 0 then deriv u s + q • toLp 2 (deriv v s) + (q ^ 2 / 2) • toLp 2 (deriv w s)
           else toLp 2 (v s) + q • toLp 2 (w s)) := by
    intro q hq idx
    have hΦq := hasFDerivAt_fermiStripCoord_at (q := q) hu hv hw
    have hψ_eq : Φ (toLp 2 ![s, q]) = ψ q := by ext k; simp [Φ, ψ, fermiStripCoord_apply]
    have hcomp := ((hψ_eq.symm ▸ hq).hasFDerivAt.comp (toLp 2 ![s, q]) hΦq).fderiv
    rw [paramTangent_def, hcomp, ContinuousLinearMap.comp_apply, hψ_eq]
    fin_cases idx <;> simp
  have hsum_deriv : ∀ a b c : Fin 2 → ℝ, HasDerivAt
      (fun q ↦ ∑ k : Fin 2, (a k + q * b k + (q ^ 2 / 2) * c k) • paramTangent σ (ψ q) k)
      (∑ k : Fin 2, b k • paramTangent σ (u s) k +
        ∑ k : Fin 2, a k • ∑ l : Fin 2, v s l • paramSecondDeriv σ (u s) l k) 0 := by
    intro a b c
    have hT_comp : ∀ k : Fin 2, HasDerivAt (fun q ↦ paramTangent σ (ψ q) k)
        (∑ l : Fin 2, v s l • paramSecondDeriv σ (u s) l k) 0 := fun k ↦ by
      simpa only [ofLp_toLp] using hasDerivAt_paramTangent_comp hψ0 hψ_deriv hσ k
    have hterm : ∀ k : Fin 2, HasDerivAt
        (fun q ↦ (a k + q * b k + (q ^ 2 / 2) * c k) • paramTangent σ (ψ q) k)
        (b k • paramTangent σ (u s) k +
          a k • ∑ l : Fin 2, v s l • paramSecondDeriv σ (u s) l k) 0 := fun k ↦ by
      have hlin := ((hasDerivAt_id (0 : ℝ)).mul_const (b k)).const_add (a k)
      have hq : HasDerivAt (fun q : ℝ ↦ (q ^ 2 / 2) * c k) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).mul_const (c k)
      have hc : HasDerivAt (fun q ↦ a k + q * b k + (q ^ 2 / 2) * c k) (b k) 0 := by
        simpa using hlin.fun_add hq
      refine (hc.fun_smul (hT_comp k)).congr_deriv ?_
      rw [hψ0, zero_mul, add_zero, zero_pow two_ne_zero, zero_div, zero_mul, add_zero, add_comm]
    exact (HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_deriv Finset.sum_add_distrib
  refine ⟨(hsum_deriv (fun k ↦ deriv (fun r ↦ u r k) s)
    (fun k ↦ deriv (fun r ↦ v r k) s)
    (fun k ↦ deriv (fun r ↦ w r k) s)).congr_of_eventuallyEq ?_,
    (hsum_deriv (v s) (w s) 0).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hev_diff] with q hq
    rw [hΦ_tan q hq 0, fderiv_eq_sum_paramTangent]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [deriv_fin2_euclidean hu k, deriv_fin2_pi hv k, deriv_fin2_pi hw k]
  · filter_upwards [hev_diff] with q hq
    rw [hΦ_tan q hq 1, fderiv_eq_sum_paramTangent]
    exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma inner_sum_smul_paramTangent {σ : ℝ² → ℝ³} {p : ℝ²} (a b : Fin 2 → ℝ) :
    inner ℝ (∑ i : Fin 2, a i • paramTangent σ p i)
        (∑ j : Fin 2, b j • paramTangent σ p j) =
      ∑ i : Fin 2, ∑ j : Fin 2, firstFundForm σ p i j * a i * b j := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, firstFundForm_apply]; ring

private lemma inner_sum_smul_paramTangent_secondDeriv {σ : ℝ² → ℝ³} {p : ℝ²}
    (a b c : Fin 2 → ℝ) :
    inner ℝ (∑ i : Fin 2, a i • paramTangent σ p i)
        (∑ k : Fin 2, b k • ∑ l : Fin 2, c l • paramSecondDeriv σ p l k) =
      ∑ i : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        christoffelFirst σ p l k i * a i * b k * c l := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm _ (paramTangent σ p i), christoffelFirst_def]; ring

/-- First-order derivative at `q = 0` of `firstFundForm (σ ∘ fermiStripCoord u v w) (s, q) 1 1`
in terms of `w` and `∂_k I_{il}` for general differentiable `u, v, w` and `C²` `σ`. -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_zero_11_general {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {v w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : DifferentiableAt ℝ u s)
    (hv : DifferentiableAt ℝ v s) (hw : DifferentiableAt ℝ w s) :
    HasDerivAt
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 1 1)
      (2 * ∑ i : Fin 2, ∑ k : Fin 2, firstFundForm σ (u s) i k * v s i * w s k +
        ∑ i : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
          Curvilinear.partialDeriv k (fun q ↦ firstFundForm σ q i l) (u s) *
            v s i * v s k * v s l) 0 := by
  have hT1 := (hasDerivAt_paramTangent_fermiStripCoord_zero hσ hu hv hw).2
  have hval : paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, 0]) 1 =
      ∑ i : Fin 2, v s i • paramTangent σ (u s) i := by
    simpa using paramTangent_comp_fermiStripCoord_zero
      (hσ.differentiableAt (by norm_num)) hu hv.continuousAt hw.continuousAt 1
  have hfun : (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 1 1) =
      fun q ↦ inner ℝ
        (paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 1)
        (paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 1) := rfl
  rw [hfun]
  refine (hT1.inner ℝ hT1).congr_deriv ?_
  rw [hval, real_inner_comm (∑ i : Fin 2, v s i • paramTangent σ (u s) i), ← two_mul,
    inner_add_right, inner_sum_smul_paramTangent, inner_sum_smul_paramTangent_secondDeriv]
  simp_rw [partialDeriv_firstFundForm_eq hσ]
  simp only [Fin.sum_univ_two, christoffelFirst_comm hσ 1 0]
  ring

/-- First-order derivative at `q = 0` of `firstFundForm (σ ∘ fermiStripCoord u v w) (s, q) 0 1`
in terms of `v'`, `w`, and `∂_k I_{li}` for general differentiable `u, v, w` and `C²` `σ`. -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_zero_01_general {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {v w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : DifferentiableAt ℝ u s)
    (hv : DifferentiableAt ℝ v s) (hw : DifferentiableAt ℝ w s) :
    HasDerivAt
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 0 1)
      (∑ i : Fin 2, ∑ j : Fin 2,
          firstFundForm σ (u s) i j * deriv (fun r ↦ v r i) s * v s j +
        ∑ i : Fin 2, ∑ k : Fin 2,
          firstFundForm σ (u s) i k * deriv (fun r ↦ u r i) s * w s k +
        ∑ i : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
          deriv (fun r ↦ u r i) s * v s k * v s l *
            Curvilinear.partialDeriv k (fun q ↦ firstFundForm σ q l i) (u s)) 0 := by
  have hT := hasDerivAt_paramTangent_fermiStripCoord_zero hσ hu hv hw
  have hσ1 := hσ.differentiableAt (by norm_num)
  have hval0 : paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, 0]) 0 =
      ∑ i : Fin 2, deriv (fun r ↦ u r i) s • paramTangent σ (u s) i := by
    have h := paramTangent_comp_fermiStripCoord_zero hσ1 hu hv.continuousAt hw.continuousAt 0
    simpa [deriv_comp_eq_sum_paramTangent hσ1 hu] using h
  have hval1 : paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, 0]) 1 =
      ∑ j : Fin 2, v s j • paramTangent σ (u s) j := by
    simpa using paramTangent_comp_fermiStripCoord_zero hσ1 hu hv.continuousAt hw.continuousAt 1
  have hfun : (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 0 1) =
      fun q ↦ inner ℝ
        (paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 0)
        (paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 1) := rfl
  rw [hfun]
  refine (hT.1.inner ℝ hT.2).congr_deriv ?_
  rw [hval0, hval1, real_inner_comm (∑ j : Fin 2, v s j • paramTangent σ (u s) j),
    inner_add_right, inner_add_right, inner_sum_smul_paramTangent, inner_sum_smul_paramTangent,
    inner_sum_smul_paramTangent_secondDeriv, inner_sum_smul_paramTangent_secondDeriv]
  simp_rw [partialDeriv_firstFundForm_eq hσ]
  simp only [Fin.sum_univ_two, christoffelFirst_comm hσ 1 0,
    (firstFundForm_isSymm σ (u s)).apply 1 0]
  ring

/-- First-order derivative at `q = 0` of `firstFundForm (σ ∘ Φ) (s, q) 0 0` when
`v = darbouxNormalCoord σ u` and `(σ ∘ u)'(s) ≠ 0`, in speed-scaled form
`-2 * ‖(σ ∘ u)'(s)‖² * κ_g(s)` (independent of `w`). -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_zero_00_of_ne_zero {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hw : DifferentiableAt ℝ w s) (hnc : normalCross σ (u s) ≠ 0)
    (hreg : deriv (σ ∘ u) s ≠ 0) :
    HasDerivAt
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w)
        (toLp 2 ![s, q]) 0 0)
      (-2 * ‖deriv (σ ∘ u) s‖ ^ 2 * geodesicCurvature σ u s) 0 := by
  let v := darbouxNormalCoord σ u
  have hv := differentiableAt_darbouxNormalCoord hσ hu hnc hreg
  have hu1 : DifferentiableAt ℝ u s := hu.differentiableAt (by norm_num)
  have hT0 := (hasDerivAt_paramTangent_fermiStripCoord_zero hσ hu1 hv hw).1
  have hval0 : paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, 0]) 0 = deriv (σ ∘ u) s := by
    simpa [v] using paramTangent_comp_fermiStripCoord_zero
      (hσ.differentiableAt (by norm_num)) hu1 hv.continuousAt hw.continuousAt 0
  have hev_V : darbouxNormal σ u =ᶠ[𝓝 s]
      fun r ↦ ∑ k : Fin 2, v r k • paramTangent σ (u r) k :=
    (eventually_normalCross_ne_zero hσ hu1 hnc).mono fun r hr ↦
      (sum_darbouxNormalCoord_smul_paramTangent hr).symm
  have hV_deriv : HasDerivAt (darbouxNormal σ u)
      (∑ k : Fin 2, deriv (fun r ↦ v r k) s • paramTangent σ (u s) k +
        ∑ k : Fin 2, deriv (fun r ↦ u r k) s •
          ∑ l : Fin 2, v s l • paramSecondDeriv σ (u s) l k) s := by
    have hterm : ∀ k : Fin 2, HasDerivAt (fun r ↦ v r k • paramTangent σ (u r) k)
        (deriv (fun r ↦ v r k) s • paramTangent σ (u s) k +
          v s k • ∑ l : Fin 2, deriv (fun r ↦ u r l) s • paramSecondDeriv σ (u s) l k) s := by
      intro k
      have hsm := (hasDerivAt_proj_pi hv k).fun_smul (hasDerivAt_paramTangent_along hσ hu1 k)
      rw [add_comm] at hsm
      exact hsm
    refine ((HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_of_eventuallyEq hev_V).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [paramSecondDeriv_comm hσ k l, mul_comm]
  have hfun :
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 0 0) =
        fun q ↦ inner ℝ
          (paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 0)
          (paramTangent (σ ∘ fermiStripCoord u v w) (toLp 2 ![s, q]) 0) := rfl
  rw [hfun]
  refine (hT0.inner ℝ hT0).congr_deriv ?_
  rw [hval0, real_inner_comm _ (deriv (σ ∘ u) s), ← two_mul, ← hV_deriv.deriv]
  have hT_eq : deriv (σ ∘ u) s =
      ‖deriv (σ ∘ u) s‖ • InnerProductGeometry.curveTangent (σ ∘ u) s := by
    rw [InnerProductGeometry.curveTangent_def, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  have hT_diff : DifferentiableAt ℝ (InnerProductGeometry.curveTangent (σ ∘ u)) s :=
    (InnerProductGeometry.hasDerivAt_curveTangent (hσ.comp s hu) hreg).differentiableAt
  have hκ := geodesicCurvature_eq_neg_inner_deriv_darbouxNormal hV_deriv.differentiableAt hT_diff
  have hn0 : ‖deriv (σ ∘ u) s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hinner :
      inner ℝ (deriv (darbouxNormal σ u) s) (InnerProductGeometry.curveTangent (σ ∘ u) s) =
        -‖deriv (σ ∘ u) s‖ * geodesicCurvature σ u s := by
    rw [hκ]; field_simp [hn0]
  rw [hT_eq, real_inner_smul_right, hinner, norm_smul, Real.norm_eq_abs, abs_norm,
    InnerProductGeometry.norm_curveTangent hreg, mul_one]
  ring

/-- First-order derivative at `q = 0` of
`firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w) (s, q) 0 0` along a unit-speed
curve (`‖(σ ∘ u)'(s)‖ = 1`), equal to `-2 * κ_g(s)` (independent of `w`). -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_zero_00 {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hw : DifferentiableAt ℝ w s) (hnc : normalCross σ (u s) ≠ 0)
    (hspeed : ‖deriv (σ ∘ u) s‖ = 1) :
    HasDerivAt
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w)
        (toLp 2 ![s, q]) 0 0)
      (-2 * geodesicCurvature σ u s) 0 := by
  have hreg : deriv (σ ∘ u) s ≠ 0 := fun h ↦ by simp [h] at hspeed
  simpa [hspeed] using hasDerivAt_firstFundForm_fermiStripCoord_zero_00_of_ne_zero
    hσ hu hw hnc hreg

/-- First-order derivative at `q = 0` of
`firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w) (s, q) 1 1`. -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_zero_11 {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hw : DifferentiableAt ℝ w s) (hnc : normalCross σ (u s) ≠ 0)
    (hreg : deriv (σ ∘ u) s ≠ 0) :
    HasDerivAt
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w)
        (toLp 2 ![s, q]) 1 1)
      (2 * ∑ i : Fin 2, ∑ k : Fin 2,
          firstFundForm σ (u s) i k * darbouxNormalCoord σ u s i * w s k +
        ∑ i : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
          Curvilinear.partialDeriv k (fun q ↦ firstFundForm σ q i l) (u s) *
            darbouxNormalCoord σ u s i * darbouxNormalCoord σ u s k *
            darbouxNormalCoord σ u s l) 0 :=
  hasDerivAt_firstFundForm_fermiStripCoord_zero_11_general hσ
    (hu.differentiableAt (by norm_num)) (differentiableAt_darbouxNormalCoord hσ hu hnc hreg) hw

/-- First-order derivative at `q = 0` of
`firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w) (s, q) 0 1`. -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_zero_01 {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hw : DifferentiableAt ℝ w s) (hnc : normalCross σ (u s) ≠ 0)
    (hreg : deriv (σ ∘ u) s ≠ 0) :
    HasDerivAt
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w)
        (toLp 2 ![s, q]) 0 1)
      (∑ i : Fin 2, ∑ j : Fin 2,
          firstFundForm σ (u s) i j * deriv (fun r ↦ darbouxNormalCoord σ u r i) s *
            darbouxNormalCoord σ u s j +
        ∑ i : Fin 2, ∑ k : Fin 2,
          firstFundForm σ (u s) i k * deriv (fun r ↦ u r i) s * w s k +
        ∑ i : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
          deriv (fun r ↦ u r i) s * darbouxNormalCoord σ u s k * darbouxNormalCoord σ u s l *
            Curvilinear.partialDeriv k (fun q ↦ firstFundForm σ q l i) (u s)) 0 :=
  hasDerivAt_firstFundForm_fermiStripCoord_zero_01_general hσ
    (hu.differentiableAt (by norm_num)) (differentiableAt_darbouxNormalCoord hσ hu hnc hreg) hw

/-- **First-order metric derivatives at `q = 0` for the second-order normal coordinate chart**
along a `C²` unit-speed regular curve `u` on a `C²` regular surface `σ`. -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_zero {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {w : ℝ → Fin 2 → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hw : DifferentiableAt ℝ w s) (hnc : normalCross σ (u s) ≠ 0)
    (hunit : ∀ᶠ r in 𝓝 s, ‖deriv (σ ∘ u) r‖ = 1) :
    HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w)
          (toLp 2 ![s, q]) 0 0)
        (-2 * geodesicCurvature σ u s) 0 ∧
      HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w)
          (toLp 2 ![s, q]) 1 1)
        (2 * ∑ i : Fin 2, ∑ k : Fin 2,
            firstFundForm σ (u s) i k * darbouxNormalCoord σ u s i * w s k +
          ∑ i : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            Curvilinear.partialDeriv k (fun q ↦ firstFundForm σ q i l) (u s) *
              darbouxNormalCoord σ u s i * darbouxNormalCoord σ u s k *
              darbouxNormalCoord σ u s l) 0 ∧
      HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u) w)
          (toLp 2 ![s, q]) 0 1)
        (∑ i : Fin 2, ∑ j : Fin 2,
            firstFundForm σ (u s) i j * deriv (fun r ↦ darbouxNormalCoord σ u r i) s *
              darbouxNormalCoord σ u s j +
          ∑ i : Fin 2, ∑ k : Fin 2,
            firstFundForm σ (u s) i k * deriv (fun r ↦ u r i) s * w s k +
          ∑ i : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            deriv (fun r ↦ u r i) s * darbouxNormalCoord σ u s k * darbouxNormalCoord σ u s l *
              Curvilinear.partialDeriv k (fun q ↦ firstFundForm σ q l i) (u s)) 0 := by
  have hspeed : ‖deriv (σ ∘ u) s‖ = 1 := hunit.self_of_nhds
  have hreg : deriv (σ ∘ u) s ≠ 0 := fun h ↦ by simp [h] at hspeed
  exact ⟨hasDerivAt_firstFundForm_fermiStripCoord_zero_00 hσ hu hw hnc hspeed,
    hasDerivAt_firstFundForm_fermiStripCoord_zero_11 hσ hu hw hnc hreg,
    hasDerivAt_firstFundForm_fermiStripCoord_zero_01 hσ hu hw hnc hreg⟩

private lemma sum_firstFundForm_mul_fermiSecondOrder {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {s : ℝ}
    (hnc : normalCross σ (u s) ≠ 0) (i : Fin 2) :
    (∑ k : Fin 2, firstFundForm σ (u s) i k * fermiSecondOrder σ u s k) =
      -∑ a : Fin 2, ∑ b : Fin 2,
        christoffelFirst σ (u s) a b i * darbouxNormalCoord σ u s a *
          darbouxNormalCoord σ u s b := by
  let v := darbouxNormalCoord σ u s
  have hkr : ∀ m : Fin 2, (∑ k : Fin 2, firstFundForm σ (u s) i k *
      invFirstFundForm σ (u s) k m) = if i = m then (1 : ℝ) else 0 := fun m ↦ by
    have hmul := congrFun (congrFun (firstFundForm_mul_invFirstFundForm hnc) i) m
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hsum : ∀ a b : Fin 2,
      (∑ k : Fin 2, firstFundForm σ (u s) i k * christoffelSecond σ (u s) k a b) =
        christoffelFirst σ (u s) a b i := by
    intro a b
    have hk0 := hkr 0; have hk1 := hkr 1
    simp only [Fin.sum_univ_two] at hk0 hk1
    simp only [christoffelSecond_def, Fin.sum_univ_two]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero] at hk0 hk1 ⊢ <;>
      linear_combination
        christoffelFirst σ (u s) a b 0 * hk0 + christoffelFirst σ (u s) a b 1 * hk1
  calc
    ∑ k : Fin 2, firstFundForm σ (u s) i k * fermiSecondOrder σ u s k
      = -∑ a : Fin 2, ∑ b : Fin 2,
          (∑ k : Fin 2, firstFundForm σ (u s) i k * christoffelSecond σ (u s) k a b) *
            v a * v b := by
          simp only [fermiSecondOrder_apply, Fin.sum_univ_two]; ring
    _ = -∑ a : Fin 2, ∑ b : Fin 2, christoffelFirst σ (u s) a b i * v a * v b := by
          simp_rw [hsum]

/-- **Vanishing of `∂_q g_{11}(s, 0)` for second-order Fermi coordinates.** -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_11 {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hw : DifferentiableAt ℝ (fermiSecondOrder σ u) s) (hnc : normalCross σ (u s) ≠ 0)
    (hreg : deriv (σ ∘ u) s ≠ 0) :
    HasDerivAt
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u)
        (fermiSecondOrder σ u)) (toLp 2 ![s, q]) 1 1)
      0 0 := by
  refine (hasDerivAt_firstFundForm_fermiStripCoord_zero_11 hσ hu hw hnc hreg).congr_deriv ?_
  have hW : ∀ i : Fin 2,
      (∑ k : Fin 2, firstFundForm σ (u s) i k * darbouxNormalCoord σ u s i *
        fermiSecondOrder σ u s k) =
      darbouxNormalCoord σ u s i *
        ∑ k : Fin 2, firstFundForm σ (u s) i k * fermiSecondOrder σ u s k := fun i ↦ by
    simp only [Fin.sum_univ_two]; ring
  simp_rw [hW, sum_firstFundForm_mul_fermiSecondOrder hnc, partialDeriv_firstFundForm_eq hσ]
  simp only [Fin.sum_univ_two, christoffelFirst_comm hσ 1 0]
  ring

/-- **Vanishing of `∂_q g_{01}(s, 0)` for second-order Fermi coordinates.** -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_01 {σ : ℝ² → ℝ³} {u : ℝ → ℝ²}
    {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hw : DifferentiableAt ℝ (fermiSecondOrder σ u) s) (hnc : normalCross σ (u s) ≠ 0)
    (hreg : deriv (σ ∘ u) s ≠ 0) :
    HasDerivAt
      (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u)
        (fermiSecondOrder σ u)) (toLp 2 ![s, q]) 0 1)
      0 0 := by
  refine (hasDerivAt_firstFundForm_fermiStripCoord_zero_01 hσ hu hw hnc hreg).congr_deriv ?_
  have hu1 : DifferentiableAt ℝ u s := hu.differentiableAt (by norm_num)
  have hv := differentiableAt_darbouxNormalCoord hσ hu hnc hreg
  have hev_one :
      (fun r ↦ ∑ k : Fin 2, ∑ l : Fin 2,
        firstFundForm σ (u r) k l * darbouxNormalCoord σ u r k *
          darbouxNormalCoord σ u r l) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
    have hu_ev : ∀ᶠ r in 𝓝 s, DifferentiableAt ℝ u r :=
      (hu.eventually (by norm_num)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
    have hreg_ev : ∀ᶠ r in 𝓝 s, deriv (σ ∘ u) r ≠ 0 :=
      (((hσ.comp s hu).derivWithin (m := 1) (by norm_num)).continuousAt).eventually_ne hreg
    filter_upwards [hu_ev, eventually_normalCross_ne_zero hσ hu1 hnc, hreg_ev]
      with r hru hrnc hrreg
    exact firstFundForm_dot_darbouxNormalCoord_self hru hrnc hrreg
  have hterm : ∀ k l : Fin 2, HasDerivAt
      (fun r ↦ firstFundForm σ (u r) k l * darbouxNormalCoord σ u r k *
        darbouxNormalCoord σ u r l)
      ((∑ i : Fin 2, Curvilinear.partialDeriv i (fun q ↦ firstFundForm σ q k l) (u s) *
          deriv (fun r ↦ u r i) s) * darbouxNormalCoord σ u s k * darbouxNormalCoord σ u s l +
        firstFundForm σ (u s) k l * deriv (fun r ↦ darbouxNormalCoord σ u r k) s *
          darbouxNormalCoord σ u s l +
        firstFundForm σ (u s) k l * darbouxNormalCoord σ u s k *
          deriv (fun r ↦ darbouxNormalCoord σ u r l) s) s := by
    intro k l
    refine (((hasDerivAt_firstFundForm_along hσ hu1 k l).fun_mul
      (hasDerivAt_proj_pi hv k)).fun_mul (hasDerivAt_proj_pi hv l)).congr_deriv ?_
    simp_rw [deriv_fin2_euclidean hu1]; ring
  have h0 := (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ hterm k l).unique
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev_one)
  simp_rw [partialDeriv_firstFundForm_eq hσ] at h0
  have hW : ∀ i : Fin 2,
      (∑ k : Fin 2, firstFundForm σ (u s) i k * deriv (fun r ↦ u r i) s *
        fermiSecondOrder σ u s k) =
      deriv (fun r ↦ u r i) s *
        ∑ k : Fin 2, firstFundForm σ (u s) i k * fermiSecondOrder σ u s k := fun i ↦ by
    simp only [Fin.sum_univ_two]; ring
  simp_rw [hW, sum_firstFundForm_mul_fermiSecondOrder hnc, partialDeriv_firstFundForm_eq hσ]
  simp only [Fin.sum_univ_two, christoffelFirst_comm hσ 1 0,
    (firstFundForm_isSymm σ (u s)).apply 1 0] at h0 ⊢
  linear_combination (1 / 2 : ℝ) * h0

/-- **Second-order Fermi normal coordinates:** specializing `w = fermiSecondOrder σ u` yields
`∂_q I_{00}(s, 0) = -2 κ_g(s)`, `∂_q I_{01}(s, 0) = 0`, and `∂_q I_{11}(s, 0) = 0`. -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero {σ : ℝ² → ℝ³} {u : ℝ → ℝ²} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hw : DifferentiableAt ℝ (fermiSecondOrder σ u) s) (hnc : normalCross σ (u s) ≠ 0)
    (hunit : ∀ᶠ r in 𝓝 s, ‖deriv (σ ∘ u) r‖ = 1) :
    HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u)
          (fermiSecondOrder σ u)) (toLp 2 ![s, q]) 0 0)
        (-2 * geodesicCurvature σ u s) 0 ∧
      HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u)
          (fermiSecondOrder σ u)) (toLp 2 ![s, q]) 0 1)
        0 0 ∧
      HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u)
          (fermiSecondOrder σ u)) (toLp 2 ![s, q]) 1 1)
        0 0 := by
  have hspeed : ‖deriv (σ ∘ u) s‖ = 1 := hunit.self_of_nhds
  have hreg : deriv (σ ∘ u) s ≠ 0 := fun h ↦ by simp [h] at hspeed
  exact ⟨hasDerivAt_firstFundForm_fermiStripCoord_zero_00 hσ hu hw hnc hspeed,
    hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_01 hσ hu hw hnc hreg,
    hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_11 hσ hu hw hnc hreg⟩

/-- **`C³` variant of `hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero`**, deriving
differentiability of `fermiSecondOrder σ u` automatically from `ContDiffAt ℝ 3 σ (u s)` and
`ContDiffAt ℝ 2 u s`. -/
theorem hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_of_contDiff {σ : ℝ² → ℝ³}
    {u : ℝ → ℝ²} {s : ℝ}
    (hσ : ContDiffAt ℝ 3 σ (u s)) (hu : ContDiffAt ℝ 2 u s)
    (hnc : normalCross σ (u s) ≠ 0) (hunit : ∀ᶠ r in 𝓝 s, ‖deriv (σ ∘ u) r‖ = 1) :
    HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u)
          (fermiSecondOrder σ u)) (toLp 2 ![s, q]) 0 0)
        (-2 * geodesicCurvature σ u s) 0 ∧
      HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u)
          (fermiSecondOrder σ u)) (toLp 2 ![s, q]) 0 1)
        0 0 ∧
      HasDerivAt
        (fun q ↦ firstFundForm (σ ∘ fermiStripCoord u (darbouxNormalCoord σ u)
          (fermiSecondOrder σ u)) (toLp 2 ![s, q]) 1 1)
        0 0 := by
  have hspeed : ‖deriv (σ ∘ u) s‖ = 1 := hunit.self_of_nhds
  have hreg : deriv (σ ∘ u) s ≠ 0 := fun h ↦ by simp [h] at hspeed
  exact hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero (hσ.of_le (by norm_num)) hu
    (differentiableAt_fermiSecondOrder hσ hu hnc hreg) hnc hunit

end FermiNormalCoordinates

/-! ### Non-vacuity witnesses -/

section Witnesses

private lemma flatPlaneParam_eq_sum :
    flatPlaneParam = fun p : ℝ² ↦
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 p •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  funext p; ext k; fin_cases k <;> simp [flatPlaneParam_def]

private lemma unitNormal_flatPlaneParam (p : ℝ²) :
    unitNormal flatPlaneParam p = EuclideanSpace.single (2 : Fin 3) 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf : fderiv ℝ flatPlaneParam p =
      P0.smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
        P1.smulRight (EuclideanSpace.single (1 : Fin 3) 1) := by
    have h0 := (P0.hasFDerivAt (x := p)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have h1 := (P1.hasFDerivAt (x := p)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    rw [flatPlaneParam_eq_sum, (h0.fun_add h1).fderiv]
  have ht : ∀ i : Fin 2, paramTangent flatPlaneParam p i =
      if i = 0 then EuclideanSpace.single (0 : Fin 3) 1
      else EuclideanSpace.single (1 : Fin 3) 1 := fun i ↦ by
    rw [paramTangent_def, hf]; fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1]
  have hnc : normalCross flatPlaneParam p = EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [normalCross_def, ht 0, ht 1]; ext k; fin_cases k <;> simp [cross_apply]
  rw [unitNormal_def, hnc]; simp [EuclideanSpace.single]

private lemma hasDerivAt_flatPlaneParam_unitCircle (r : ℝ) :
    HasDerivAt (flatPlaneParam ∘ fun x : ℝ ↦ toLp 2 ![Real.cos x, Real.sin x])
      (toLp 2 ![-Real.sin r, Real.cos r, 0]) r := by
  have hcomp_eq : (flatPlaneParam ∘ fun x : ℝ ↦ toLp 2 ![Real.cos x, Real.sin x]) =
      fun x ↦ toLp 2 ![Real.cos x, Real.sin x, 0] := by
    funext x; ext k; fin_cases k <;> simp [flatPlaneParam_def]
  rw [hcomp_eq]
  refine hasDerivAt_euclidean_iff.mpr fun k ↦ ?_
  fin_cases k
  · simpa using Real.hasDerivAt_cos r
  · simpa using Real.hasDerivAt_sin r
  · simpa using hasDerivAt_const r (0 : ℝ)

private lemma norm_unitCircle_tan (r : ℝ) :
    ‖(toLp 2 ![-Real.sin r, Real.cos r, 0] : ℝ³)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  simp [← sq, Real.sin_sq_add_cos_sq]

/-- **Planar unit-circle witness:** on `flatPlaneParam`, the unit circle
`s ↦ (cos s, sin s)` has constant geodesic curvature `1`. -/
theorem geodesicCurvature_flatPlaneParam_unitCircle (s : ℝ) :
    geodesicCurvature flatPlaneParam (fun r ↦ toLp 2 ![Real.cos r, Real.sin r]) s = 1 := by
  let u : ℝ → ℝ² := fun r ↦ toLp 2 ![Real.cos r, Real.sin r]
  have hT_eq : InnerProductGeometry.curveTangent (flatPlaneParam ∘ u) =
      fun r ↦ toLp 2 ![-Real.sin r, Real.cos r, 0] := by
    funext r
    rw [InnerProductGeometry.curveTangent_def, (hasDerivAt_flatPlaneParam_unitCircle r).deriv,
      norm_unitCircle_tan r, inv_one, one_smul]
  have hd_T : HasDerivAt (fun r ↦ toLp 2 ![-Real.sin r, Real.cos r, 0])
      (toLp 2 ![-Real.cos s, -Real.sin s, 0]) s := by
    refine hasDerivAt_euclidean_iff.mpr fun k ↦ ?_
    fin_cases k
    · simpa using (Real.hasDerivAt_sin s).fun_neg
    · simpa using Real.hasDerivAt_cos s
    · simpa using hasDerivAt_const s (0 : ℝ)
  rw [geodesicCurvature_def, (hasDerivAt_flatPlaneParam_unitCircle s).deriv,
    norm_unitCircle_tan s, inv_one, one_mul, unitNormal_flatPlaneParam, hT_eq, hd_T.deriv]
  simp [inner_eq_dot, dotProduct, cross_apply, EuclideanSpace.single]
  ring_nf
  simp [Real.sin_sq_add_cos_sq]

/-- **Fermi metric-derivative witness on the flat plane:** along the unit circle on
`flatPlaneParam`, the second-order Fermi chart metric satisfies `∂_q I_{00}(s, 0) = -2`,
`∂_q I_{01}(s, 0) = 0`, and `∂_q I_{11}(s, 0) = 0`. -/
theorem hasDerivAt_firstFundForm_flatPlaneParam_unitCircle (s : ℝ) :
    let u : ℝ → ℝ² := fun r ↦ toLp 2 ![Real.cos r, Real.sin r]
    HasDerivAt
        (fun q ↦ firstFundForm (flatPlaneParam ∘ fermiStripCoord u
          (darbouxNormalCoord flatPlaneParam u) (fermiSecondOrder flatPlaneParam u))
          (toLp 2 ![s, q]) 0 0) (-2) 0 ∧
      HasDerivAt
        (fun q ↦ firstFundForm (flatPlaneParam ∘ fermiStripCoord u
          (darbouxNormalCoord flatPlaneParam u) (fermiSecondOrder flatPlaneParam u))
          (toLp 2 ![s, q]) 0 1) 0 0 ∧
      HasDerivAt
        (fun q ↦ firstFundForm (flatPlaneParam ∘ fermiStripCoord u
          (darbouxNormalCoord flatPlaneParam u) (fermiSecondOrder flatPlaneParam u))
          (toLp 2 ![s, q]) 1 1) 0 0 := by
  intro u
  have hσ : ContDiffAt ℝ 3 flatPlaneParam (u s) := by
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    rw [flatPlaneParam_eq_sum]
    exact ((P0.contDiff.smul contDiff_const).add (P1.contDiff.smul contDiff_const)).contDiffAt
  have hu : ContDiffAt ℝ 2 u s := by
    have hfun : u = fun r ↦
        Real.cos r • EuclideanSpace.single (0 : Fin 2) 1 +
          Real.sin r • EuclideanSpace.single (1 : Fin 2) 1 := by
      funext r; ext k; fin_cases k <;> simp [u]
    rw [hfun]
    exact ((Real.contDiff_cos.contDiffAt.smul contDiffAt_const).add
      (Real.contDiff_sin.contDiffAt.smul contDiffAt_const)).of_le le_top
  have hnc : normalCross flatPlaneParam (u s) ≠ 0 := by
    rw [← areaElement_ne_zero_iff, areaElement_flatPlaneParam]; exact one_ne_zero
  have hunit : ∀ᶠ r in 𝓝 s, ‖deriv (flatPlaneParam ∘ u) r‖ = 1 :=
    Filter.Eventually.of_forall fun r ↦ by
      rw [(hasDerivAt_flatPlaneParam_unitCircle r).deriv, norm_unitCircle_tan r]
  have hmain := hasDerivAt_firstFundForm_fermiStripCoord_fermi_zero_of_contDiff hσ hu hnc hunit
  rwa [geodesicCurvature_flatPlaneParam_unitCircle s, mul_one] at hmain

private lemma paramTangent_parabolicCylinderParam_at (p : ℝ²) (i : Fin 2) :
    paramTangent parabolicCylinderParam p i =
      if i = 0 then toLp 2 ![1, 0, p 0] else toLp 2 ![0, 1, 0] := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : parabolicCylinderParam = fun q : ℝ² ↦
      P0 q • e0 + P1 q • e1 + ((1 / 2 : ℝ) * (P0 q * P0 q)) • e2 := by
    funext q; ext k; fin_cases k <;> simp [parabolicCylinderParam_def, P0, P1, e0, e1, e2, sq]
  have hq0 : HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * (P0 q * P0 q)) (p 0 • P0) p := by
    convert ((P0.hasFDerivAt (x := p)).mul (P0.hasFDerivAt (x := p))).const_mul (1 / 2 : ℝ)
      using 1
    ext ξ; simp [P0]; ring
  have hf := (((P0.hasFDerivAt (x := p)).smul_const e0).fun_add
    ((P1.hasFDerivAt (x := p)).smul_const e1)).fun_add (hq0.smul_const e2)
  rw [paramTangent_def, hfun, hf.fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1, e0, e1, e2]

/-- **Nonzero Fermi second-order acceleration witness:** along `r ↦ (1, r)` on
`parabolicCylinderParam` at `s = 0`, `fermiSecondOrder` has first coordinate `-1 / 4 ≠ 0`. -/
theorem fermiSecondOrder_parabolicCylinderParam_one_zero :
    fermiSecondOrder parabolicCylinderParam (fun r ↦ toLp 2 ![1, r]) 0 0 = -(1 / 4 : ℝ) := by
  let u : ℝ → ℝ² := fun r ↦ toLp 2 ![1, r]
  let p0 : ℝ² := toLp 2 ![1, 0]
  have hcomp_eq : (parabolicCylinderParam ∘ u) = fun r ↦ toLp 2 ![1, r, (1 / 2 : ℝ)] := by
    funext r; ext k; fin_cases k <;> simp [u, parabolicCylinderParam_def]
  have hd_comp : HasDerivAt (parabolicCylinderParam ∘ u) (toLp 2 ![0, 1, 0]) 0 := by
    rw [hcomp_eq]; refine hasDerivAt_euclidean_iff.mpr fun k ↦ ?_
    fin_cases k
    · simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · exact (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · simpa using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
  have hT0 : InnerProductGeometry.curveTangent (parabolicCylinderParam ∘ u) 0 =
      toLp 2 ![0, 1, 0] := by
    have hnorm : ‖(toLp 2 ![0, 1, 0] : ℝ³)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_three]
      norm_num
    rw [InnerProductGeometry.curveTangent_def, hd_comp.deriv, hnorm, inv_one, one_smul]
  have hN0 : unitNormal parabolicCylinderParam p0 = (√2)⁻¹ • (toLp 2 ![-1, 0, 1] : ℝ³) := by
    have hnorm : ‖normalCross parabolicCylinderParam p0‖ = √2 := by
      rw [← areaElement_eq_norm_normalCross, areaElement_parabolicCylinderParam]; norm_num [p0]
    rw [unitNormal_def, hnorm, normalCross_parabolicCylinderParam, show p0 0 = 1 from rfl]
  have hV0 : darbouxNormal parabolicCylinderParam u 0 =
      (√2)⁻¹ • (toLp 2 ![-1, 0, -1] : ℝ³) := by
    rw [darbouxNormal_def, show u 0 = p0 from rfl, hN0, hT0]
    ext k; fin_cases k <;> simp [cross_apply]
  have hI0 : firstFundForm parabolicCylinderParam p0 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (2 : ℝ) else if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [firstFundForm_parabolicCylinderParam]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [p0]
  have hinv_eq : invFirstFundForm parabolicCylinderParam p0 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [invFirstFundForm_def]; refine Matrix.inv_eq_left_inv ?_
    rw [hI0]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hv_at : ∀ i : Fin 2, darbouxNormalCoord parabolicCylinderParam u 0 i =
      if i = 0 then -(√2)⁻¹ else 0 := fun i ↦ by
    rw [darbouxNormalCoord_apply, Fin.sum_univ_two, show u 0 = p0 from rfl, hinv_eq, hV0,
      paramTangent_parabolicCylinderParam_at, paramTangent_parabolicCylinderParam_at]
    fin_cases i
    · simp [Matrix.of_apply, real_inner_smul_left, inner_eq_dot, dotProduct,
        Fin.sum_univ_three, p0]
      ring
    · simp [Matrix.of_apply, real_inner_smul_left, inner_eq_dot, dotProduct,
        Fin.sum_univ_three, p0]
  rw [fermiSecondOrder_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change -(christoffelSecond parabolicCylinderParam p0 0 0 0 *
      darbouxNormalCoord parabolicCylinderParam u 0 0 *
      darbouxNormalCoord parabolicCylinderParam u 0 0 + _ + _) = _
  rw [hv_at 0, hv_at 1]
  simp only [↓reduceIte, one_ne_zero, mul_zero, zero_mul, add_zero]
  rw [christoffelSecond_parabolicCylinderParam_one_zero]
  have hsq2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  calc -(1 / 2 * -(√2)⁻¹ * -(√2)⁻¹) = -(1 / 2 * ((√2)⁻¹ * (√2)⁻¹)) := by ring
    _ = -(1 / 4 : ℝ) := by rw [hsq2]; ring

/-- Inequality witness showing `fermiSecondOrder_parabolicCylinderParam_one_zero` is nonzero. -/
theorem fermiSecondOrder_parabolicCylinderParam_one_zero_ne_zero :
    fermiSecondOrder parabolicCylinderParam (fun r ↦ toLp 2 ![1, r]) 0 0 ≠ 0 := by
  rw [fermiSecondOrder_parabolicCylinderParam_one_zero]; norm_num

end Witnesses

end ParametricSurface

end
