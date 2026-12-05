module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Conformally Symplectic Maps, Banyaga–Lepage Rigidity, and Moving-Frame Reducibility

Linear, differential, and nonautonomous evolution theory for conformally symplectic maps and vector
fields on real normed spaces, the dimension dichotomy between planar universality ($2n = 2$) and
Banyaga–Lepage conformal constancy ($2n \ge 4$), exponential conformal factor evolution along
time-dependent flows with periodic average invariance, and unimodular symplectic moving frames with
automatic triangularization on $\mathbb{R}^2$.

## Main definitions

- `PaperLib.Dynamics.IsConformallySymplecticOn`, `PaperLib.Dynamics.IsSymplecticOn`,
  `PaperLib.Dynamics.IsConformallySymplecticFieldOn`: Fréchet-differential conformal
  symplecticity for maps and vector fields with respect to $\Omega : V \to_L V \to_L \mathbb{R}$.
- `PaperLib.Dynamics.planarSymplecticForm`, `PaperLib.Dynamics.innerProdSymplecticForm`: the
  canonical planar symplectic form $\Omega_1((q_1, p_1), (q_2, p_2)) = q_1 p_2 - p_1 q_2$ on
  $\mathbb{R} \times \mathbb{R}$ and the canonical symplectic form
  $\Omega_E((q_1, p_1), (q_2, p_2)) = \langle q_1, p_2 \rangle - \langle q_2, p_1 \rangle$ on
  $E \times E$.
- `PaperLib.Dynamics.planarSymplecticJ`, `PaperLib.Dynamics.planarSymplecticJInv`,
  `PaperLib.Dynamics.planarMatrixApply`, `PaperLib.Dynamics.movingFrameNormInv`,
  `PaperLib.Dynamics.movingFrameDual`, `PaperLib.Dynamics.movingFrameMatrix`,
  `PaperLib.Dynamics.movingFrameInvMatrix`: $2 \times 2$ symplectic matrix and unimodular moving
  frame operators on $\mathbb{R}^2$.

## Main results

- **Functorial permanence and scaling conjugacy invariance**:
  `PaperLib.Dynamics.isConformallySymplecticOn_id`, `PaperLib.Dynamics.isSymplecticOn_id`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.comp`, `PaperLib.Dynamics.IsSymplecticOn.comp`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.fderiv_rightInverse_eq`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.fderiv_leftInverse_eq`,
  `PaperLib.Dynamics.isConformallySymplecticOn_continuousLinearMap`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.conj_continuousLinearEquiv`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.conj_continuousLinearEquiv_const`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.factor_unique_at`,
  `PaperLib.Dynamics.IsConformallySymplecticFieldOn.rate_unique_at`,
  `PaperLib.Dynamics.isConformallySymplecticFieldOn_zero`,
  `PaperLib.Dynamics.IsConformallySymplecticFieldOn.add`,
  `PaperLib.Dynamics.IsConformallySymplecticFieldOn.smul`,
  `PaperLib.Dynamics.IsConformallySymplecticFieldOn.neg`,
  `PaperLib.Dynamics.IsConformallySymplecticFieldOn.sub`.
- **Planar universality versus Banyaga–Lepage rigidity**:
  `PaperLib.Dynamics.planarSymplecticForm_linearMap_apply`,
  `PaperLib.Dynamics.planarSymplecticForm_linearMap_lieDeriv`,
  `PaperLib.Dynamics.isConformallySymplecticOn_planarSymplecticForm`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.planar_factor_eq_det`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.abs_planar_factor_eq_abs_det`,
  `PaperLib.Dynamics.IsConformallySymplecticOn.planar_factor_eq_abs_det_or_neg`,
  `PaperLib.Dynamics.isConformallySymplecticFieldOn_planarSymplecticForm`,
  `PaperLib.Dynamics.contDiff_planarExpShear`, `PaperLib.Dynamics.injective_planarExpShear`,
  `PaperLib.Dynamics.isConformallySymplecticOn_planarExpShear`,
  `PaperLib.Dynamics.planarExpShear_factor_ne_const`: planar Jacobian and trace universality
  together with the smooth injective non-constant-factor witness $f(q, p) = (e^q, p)$.
- `PaperLib.Dynamics.banyaga_lepage_rigidity_of_orthonormal`,
  `PaperLib.Dynamics.banyaga_lepage_rigidity_of_finrank_ge_two`: in dimension $2n \ge 4$, any
  $C^2$ conformally symplectic map on a preconnected open subset $U \subseteq E \times E$ has a
  $C^1$ conformal factor $\lambda$ with $D\lambda_z = 0$ and constant value across $U$.
- **Time-dependent conformal evolution and periodic average invariance**:
  `PaperLib.Dynamics.isConformallySymplecticOn_flow_of_fderiv_init`,
  `PaperLib.Dynamics.isConformallySymplecticOn_flow_of_isOpen`,
  `PaperLib.Dynamics.isConformallySymplecticOn_flow_of_forall_init`,
  `PaperLib.Dynamics.periodic_intervalIntegral_eq`,
  `PaperLib.Dynamics.exp_periodic_intervalIntegral_eq_mul_avg`,
  `PaperLib.Dynamics.isConformallySymplecticOn_periodic_flow`.
- **Planar symplectic moving-frame reducibility**:
  `PaperLib.Dynamics.movingFrameMatrix_det`,
  `PaperLib.Dynamics.movingFrameInvMatrix_mul_movingFrameMatrix`,
  `PaperLib.Dynamics.movingFrameMatrix_mul_movingFrameInvMatrix`,
  `PaperLib.Dynamics.planarSymplecticForm_movingFrameMatrix`,
  `PaperLib.Dynamics.movingFrame_triangularization_defect`,
  `PaperLib.Dynamics.movingFrame_triangularization_of_defect_eq_zero`,
  `PaperLib.Dynamics.movingFrame_triangularization_of_map_eq`.

## References

- M. P. Wojtkowski and C. Liverani, *Conformally symplectic dynamics and symmetry of the
  Lyapunov spectrum*, Comm. Math. Phys. 194 (1998), no. 1, 47–60. doi:10.1007/s002200050347.
- A. Banyaga, *Some properties of locally conformal symplectic structures*, Comment. Math. Helv.
  77 (2002), no. 2, 383–398. doi:10.1007/s00014-002-8345-z.
- R. Calleja, A. Celletti, and R. de la Llave, *A KAM theory for conformally symplectic systems:
  Efficient algorithms and their validation*, J. Differential Equations 255 (2013), no. 5,
  978–1049. doi:10.1016/j.jde.2013.05.001.
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017. doi:10.1093/oso/9780198794899.001.0001.
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989. doi:10.1007/978-1-4757-2063-1.
-/

public section

namespace PaperLib.Dynamics

open Filter Function Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Conformally symplectic maps, vector fields, and canonical forms -/

section Definitions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map $f : V \to V$ is conformally symplectic on $U \subseteq V$ with conformal factor
$\lambda : V \to \mathbb{R}$ with respect to a continuous bilinear form
$\Omega : V \to_L V \to_L \mathbb{R}$ if $f$ is Fréchet differentiable at every $x \in U$ and
$\Omega(Df_x(u), Df_x(v)) = \lambda(x)\,\Omega(u, v)$ for all $x \in U$ and $u, v \in V$. -/
@[expose]
def IsConformallySymplecticOn (Ω : V →L[ℝ] V →L[ℝ] ℝ) (f : V → V) (U : Set V)
    (lam : V → ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
    ∀ x ∈ U, ∀ u v : V, Ω (fderiv ℝ f x u) (fderiv ℝ f x v) = lam x * Ω u v

/-- Equivalence unfolding `PaperLib.Dynamics.IsConformallySymplecticOn`. -/
@[grind =]
theorem isConformallySymplecticOn_iff {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f : V → V} {U : Set V}
    {lam : V → ℝ} :
    IsConformallySymplecticOn Ω f U lam ↔
      (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ U, ∀ u v : V, Ω (fderiv ℝ f x u) (fderiv ℝ f x v) = lam x * Ω u v :=
  Iff.rfl

/-- A map $f : V \to V$ is symplectic on $U \subseteq V$ with respect to $\Omega$ if it is
conformally symplectic on $U$ with unit conformal factor $\lambda = 1$. -/
@[expose]
def IsSymplecticOn (Ω : V →L[ℝ] V →L[ℝ] ℝ) (f : V → V) (U : Set V) : Prop :=
  IsConformallySymplecticOn Ω f U (fun _ ↦ 1)

/-- Equivalence characterizing `PaperLib.Dynamics.IsSymplecticOn`. -/
@[grind =]
theorem isSymplecticOn_iff {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f : V → V} {U : Set V} :
    IsSymplecticOn Ω f U ↔
      (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ U, ∀ u v : V, Ω (fderiv ℝ f x u) (fderiv ℝ f x v) = Ω u v := by
  simp [IsSymplecticOn, isConformallySymplecticOn_iff]

/-- A vector field $X : V \to V$ is conformally symplectic on $U \subseteq V$ with Lie rate
$\mu : V \to \mathbb{R}$ if $X$ is Fréchet differentiable at every $x \in U$ and
$\Omega(DX_x(u), v) + \Omega(u, DX_x(v)) = \mu(x)\,\Omega(u, v)$ for all $x \in U$ and
$u, v \in V$. -/
@[expose]
def IsConformallySymplecticFieldOn (Ω : V →L[ℝ] V →L[ℝ] ℝ) (X : V → V) (U : Set V)
    (μ : V → ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ X x) ∧
    ∀ x ∈ U, ∀ u v : V, Ω (fderiv ℝ X x u) v + Ω u (fderiv ℝ X x v) = μ x * Ω u v

/-- Equivalence unfolding `PaperLib.Dynamics.IsConformallySymplecticFieldOn`. -/
@[grind =]
theorem isConformallySymplecticFieldOn_iff {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X : V → V} {U : Set V}
    {μ : V → ℝ} :
    IsConformallySymplecticFieldOn Ω X U μ ↔
      (∀ x ∈ U, DifferentiableAt ℝ X x) ∧
        ∀ x ∈ U, ∀ u v : V, Ω (fderiv ℝ X x u) v + Ω u (fderiv ℝ X x v) = μ x * Ω u v :=
  Iff.rfl

/-- Pointwise Fréchet differentiability of a conformally symplectic map on $U$. -/
theorem IsConformallySymplecticOn.differentiableAt {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f : V → V}
    {U : Set V} {lam : V → ℝ} (hf : IsConformallySymplecticOn Ω f U lam) {x : V} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  hf.1 x hx

/-- Pointwise pullback identity $\Omega(Df_x(u), Df_x(v)) = \lambda(x)\,\Omega(u, v)$ at
$x \in U$. -/
theorem IsConformallySymplecticOn.fderiv_eq {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f : V → V}
    {U : Set V} {lam : V → ℝ} (hf : IsConformallySymplecticOn Ω f U lam) {x : V} (hx : x ∈ U)
    (u v : V) :
    Ω (fderiv ℝ f x u) (fderiv ℝ f x v) = lam x * Ω u v :=
  hf.2 x hx u v

/-- Restriction of `PaperLib.Dynamics.IsConformallySymplecticOn` to a subset. -/
theorem IsConformallySymplecticOn.mono {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f : V → V} {U₁ U₂ : Set V}
    {lam : V → ℝ} (hf : IsConformallySymplecticOn Ω f U₂ lam) (hU : U₁ ⊆ U₂) :
    IsConformallySymplecticOn Ω f U₁ lam :=
  ⟨fun x hx ↦ hf.1 x (hU hx), fun x hx ↦ hf.2 x (hU hx)⟩

/-- Congruence of the conformal factor along equality on $U$. -/
theorem IsConformallySymplecticOn.congr_factor {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f : V → V} {U : Set V}
    {lam₁ lam₂ : V → ℝ} (hf : IsConformallySymplecticOn Ω f U lam₁) (hlam : EqOn lam₁ lam₂ U) :
    IsConformallySymplecticOn Ω f U lam₂ :=
  ⟨hf.1, fun x hx u v ↦ by rw [← hlam hx, hf.2 x hx u v]⟩

/-- Pointwise Fréchet differentiability of a conformally symplectic vector field on $U$. -/
theorem IsConformallySymplecticFieldOn.differentiableAt {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X : V → V}
    {U : Set V} {μ : V → ℝ} (hX : IsConformallySymplecticFieldOn Ω X U μ) {x : V} (hx : x ∈ U) :
    DifferentiableAt ℝ X x :=
  hX.1 x hx

/-- Pointwise Lie-derivative identity for a conformally symplectic vector field at $x \in U$. -/
theorem IsConformallySymplecticFieldOn.lieDeriv_eq {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X : V → V}
    {U : Set V} {μ : V → ℝ} (hX : IsConformallySymplecticFieldOn Ω X U μ) {x : V} (hx : x ∈ U)
    (u v : V) :
    Ω (fderiv ℝ X x u) v + Ω u (fderiv ℝ X x v) = μ x * Ω u v :=
  hX.2 x hx u v

/-- Restriction of `PaperLib.Dynamics.IsConformallySymplecticFieldOn` to a subset. -/
theorem IsConformallySymplecticFieldOn.mono {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X : V → V} {U₁ U₂ : Set V}
    {μ : V → ℝ} (hX : IsConformallySymplecticFieldOn Ω X U₂ μ) (hU : U₁ ⊆ U₂) :
    IsConformallySymplecticFieldOn Ω X U₁ μ :=
  ⟨fun x hx ↦ hX.1 x (hU hx), fun x hx ↦ hX.2 x (hU hx)⟩

end Definitions

section CanonicalForms

/-- The canonical planar symplectic form
$\Omega_1((q_1, p_1), (q_2, p_2)) = q_1 p_2 - p_1 q_2$ on $\mathbb{R} \times \mathbb{R}$. -/
@[expose]
noncomputable def planarSymplecticForm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Evaluation formula for `PaperLib.Dynamics.planarSymplecticForm`. -/
@[simp, grind =]
theorem planarSymplecticForm_apply (u v : ℝ × ℝ) :
    planarSymplecticForm u v = u.1 * v.2 - u.2 * v.1 :=
  rfl

/-- Self-pairing of `PaperLib.Dynamics.planarSymplecticForm` vanishes. -/
theorem planarSymplecticForm_self (u : ℝ × ℝ) : planarSymplecticForm u u = 0 := by
  simp [mul_comm]

/-- Skew-symmetry of `PaperLib.Dynamics.planarSymplecticForm`. -/
theorem planarSymplecticForm_swap (u v : ℝ × ℝ) :
    planarSymplecticForm u v = -planarSymplecticForm v u := by
  simp only [planarSymplecticForm_apply]
  ring

/-- `PaperLib.Dynamics.planarSymplecticForm` evaluates to `1` on `(1, 0), (0, 1)`. -/
theorem planarSymplecticForm_stdBasis : planarSymplecticForm (1, 0) (0, 1) = 1 := by
  simp

/-- The canonical symplectic continuous bilinear form
$\Omega_E((q_1, p_1), (q_2, p_2)) = \langle q_1, p_2 \rangle - \langle q_2, p_1 \rangle$ on
$E \times E$ for a real inner product space $E$. -/
@[expose]
noncomputable def innerProdSymplecticForm (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ (innerₗ E) 1 fun x y ↦ by
      simpa only [one_mul, innerₗ_apply_apply] using norm_inner_le_norm x y
  B.bilinearComp (ContinuousLinearMap.fst ℝ E E) (ContinuousLinearMap.snd ℝ E E) -
    B.flip.bilinearComp (ContinuousLinearMap.snd ℝ E E) (ContinuousLinearMap.fst ℝ E E)

/-- Evaluation formula for `PaperLib.Dynamics.innerProdSymplecticForm`. -/
@[simp, grind =]
theorem innerProdSymplecticForm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E × E) :
    innerProdSymplecticForm E u v = ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ := by
  simp [innerProdSymplecticForm]

/-- Self-pairing of `PaperLib.Dynamics.innerProdSymplecticForm` vanishes. -/
theorem innerProdSymplecticForm_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E × E) :
    innerProdSymplecticForm E u u = 0 := by
  simp

/-- Skew-symmetry of `PaperLib.Dynamics.innerProdSymplecticForm`. -/
theorem innerProdSymplecticForm_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E × E) :
    innerProdSymplecticForm E u v = -innerProdSymplecticForm E v u := by
  simp only [innerProdSymplecticForm_apply]
  ring

end CanonicalForms

/-! ### 2. Functorial permanence and scaling conjugacy invariance -/

section Permanence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The identity map is conformally symplectic on every $U \subseteq V$ with constant factor $1$. -/
theorem isConformallySymplecticOn_id (Ω : V →L[ℝ] V →L[ℝ] ℝ) (U : Set V) :
    IsConformallySymplecticOn Ω id U (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ differentiableAt_id, fun x _ u v ↦ ?_⟩
  simp

/-- The identity map is symplectic on every $U \subseteq V$. -/
theorem isSymplecticOn_id (Ω : V →L[ℝ] V →L[ℝ] ℝ) (U : Set V) :
    IsSymplecticOn Ω id U :=
  isConformallySymplecticOn_id Ω U

/-- Composition of conformally symplectic maps multiplies their conformal factors:
$\lambda_{g \circ f}(x) = \lambda_g(f(x))\,\lambda_f(x)$. -/
theorem IsConformallySymplecticOn.comp {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f g : V → V} {U U' : Set V}
    {lam_f lam_g : V → ℝ} (hg : IsConformallySymplecticOn Ω g U' lam_g)
    (hf : IsConformallySymplecticOn Ω f U lam_f) (hmaps : MapsTo f U U') :
    IsConformallySymplecticOn Ω (g ∘ f) U (fun x ↦ lam_g (f x) * lam_f x) := by
  refine ⟨fun x hx ↦ (hg.1 (f x) (hmaps hx)).comp x (hf.1 x hx), fun x hx u v ↦ ?_⟩
  rw [fderiv_comp x (hg.1 (f x) (hmaps hx)) (hf.1 x hx), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hg.2 (f x) (hmaps hx), hf.2 x hx, mul_assoc]

/-- Composition of symplectic maps is symplectic. -/
theorem IsSymplecticOn.comp {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f g : V → V} {U U' : Set V}
    (hg : IsSymplecticOn Ω g U') (hf : IsSymplecticOn Ω f U) (hmaps : MapsTo f U U') :
    IsSymplecticOn Ω (g ∘ f) U := by
  rw [IsSymplecticOn] at hg hf ⊢
  exact (hg.comp hf hmaps).congr_factor fun _ _ ↦ mul_one 1

/-- Local right-inverse conformal pullback: if $f$ is conformally symplectic on $U$ with factor
$\lambda$, $Df_x \circ Dg_{f(x)} = \mathrm{id}_V$ at $x \in U$, and $\lambda(x) \neq 0$, then
$Dg_{f(x)}$ rescales $\Omega$ by $\lambda(x)^{-1}$. -/
theorem IsConformallySymplecticOn.fderiv_rightInverse_eq {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f g : V → V}
    {U : Set V} {lam : V → ℝ} (hf : IsConformallySymplecticOn Ω f U lam) {x : V} (hx : x ∈ U)
    (hinv : (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ V)
    (hlam : lam x ≠ 0) (u v : V) :
    Ω (fderiv ℝ g (f x) u) (fderiv ℝ g (f x) v) = (lam x)⁻¹ * Ω u v := by
  have hu : fderiv ℝ f x (fderiv ℝ g (f x) u) = u := by
    simpa using DFunLike.congr_fun hinv u
  have hv : fderiv ℝ f x (fderiv ℝ g (f x) v) = v := by
    simpa using DFunLike.congr_fun hinv v
  have hpull := hf.2 x hx (fderiv ℝ g (f x) u) (fderiv ℝ g (f x) v)
  rw [hu, hv] at hpull
  rw [hpull, inv_mul_cancel_left₀ hlam]

/-- Local left-inverse conformal pullback in finite dimensions: if $V$ is finite-dimensional,
$f$ is conformally symplectic on $U$ with factor $\lambda$, $Dg_{f(x)} \circ Df_x = \mathrm{id}_V$
at $x \in U$, and $\lambda(x) \neq 0$, then $Dg_{f(x)}$ rescales $\Omega$ by $\lambda(x)^{-1}$. -/
theorem IsConformallySymplecticOn.fderiv_leftInverse_eq [FiniteDimensional ℝ V]
    {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f g : V → V} {U : Set V} {lam : V → ℝ}
    (hf : IsConformallySymplecticOn Ω f U lam) {x : V} (hx : x ∈ U)
    (hinv : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ V)
    (hlam : lam x ≠ 0) (u v : V) :
    Ω (fderiv ℝ g (f x) u) (fderiv ℝ g (f x) v) = (lam x)⁻¹ * Ω u v := by
  have hlin : (fderiv ℝ g (f x) : V →ₗ[ℝ] V) * (fderiv ℝ f x : V →ₗ[ℝ] V) = 1 :=
    LinearMap.ext fun w ↦ DFunLike.congr_fun hinv w
  have hcomm : (fderiv ℝ f x : V →ₗ[ℝ] V) * (fderiv ℝ g (f x) : V →ₗ[ℝ] V) = 1 :=
    mul_eq_one_comm.mp hlin
  have hrinv : (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun hcomm w
  exact hf.fderiv_rightInverse_eq hx hrinv hlam u v

/-- Any continuous linear map rescaling $\Omega$ by a constant $c$ is conformally symplectic on
every subset $U \subseteq V$ with constant factor $c$. -/
theorem isConformallySymplecticOn_continuousLinearMap {Ω : V →L[ℝ] V →L[ℝ] ℝ} (L : V →L[ℝ] V)
    {c : ℝ} (hL : ∀ u v : V, Ω (L u) (L v) = c * Ω u v) (U : Set V) :
    IsConformallySymplecticOn Ω L U (fun _ ↦ c) := by
  refine ⟨fun x _ ↦ L.differentiableAt, fun x _ u v ↦ ?_⟩
  rw [L.fderiv]
  exact hL u v

/-- Conformal linear conjugacy invariance: if $\Psi : V \simeq_L V$ rescales $\Omega$ by a nonzero
constant $c$ and $G$ is conformally symplectic on $\Psi(U)$ with factor $\lambda$, then
$P(x) = \Psi^{-1}(G(\Psi(x)))$ is conformally symplectic on $U$ with factor
$x \mapsto \lambda(\Psi(x))$. -/
theorem IsConformallySymplecticOn.conj_continuousLinearEquiv {Ω : V →L[ℝ] V →L[ℝ] ℝ}
    (Ψ : V ≃L[ℝ] V) {c : ℝ} (hΨ : ∀ u v : V, Ω (Ψ u) (Ψ v) = c * Ω u v) (hc : c ≠ 0)
    {G : V → V} {U : Set V} {lam : V → ℝ} (hG : IsConformallySymplecticOn Ω G (Ψ '' U) lam) :
    IsConformallySymplecticOn Ω (fun x ↦ Ψ.symm (G (Ψ x))) U (fun x ↦ lam (Ψ x)) := by
  have hΨ_cs : IsConformallySymplecticOn Ω (Ψ : V →L[ℝ] V) U (fun _ ↦ c) :=
    isConformallySymplecticOn_continuousLinearMap (Ψ : V →L[ℝ] V) hΨ U
  have hΨ_symm_eq : ∀ u v : V, Ω (Ψ.symm u) (Ψ.symm v) = c⁻¹ * Ω u v := fun u v ↦ by
    have h := hΨ (Ψ.symm u) (Ψ.symm v)
    rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply] at h
    rw [h, inv_mul_cancel_left₀ hc]
  have hΨ_symm_cs : IsConformallySymplecticOn Ω (Ψ.symm : V →L[ℝ] V) univ (fun _ ↦ c⁻¹) :=
    isConformallySymplecticOn_continuousLinearMap (Ψ.symm : V →L[ℝ] V) hΨ_symm_eq univ
  have hcomp1 : IsConformallySymplecticOn Ω (G ∘ Ψ) U (fun x ↦ lam (Ψ x) * c) :=
    hG.comp hΨ_cs (mapsTo_image Ψ U)
  have hcomp2 : IsConformallySymplecticOn Ω (Ψ.symm ∘ G ∘ Ψ) U
      (fun x ↦ c⁻¹ * (lam (Ψ x) * c)) :=
    hΨ_symm_cs.comp hcomp1 (mapsTo_univ _ _)
  refine hcomp2.congr_factor fun x _ ↦ ?_
  field_simp

/-- Constant-factor specialization of conformal linear conjugacy invariance: if $\Psi$ rescales
$\Omega$ by $c \neq 0$ and $G$ has constant conformal factor $\lambda_0$ on $\Psi(U)$, then
$\Psi^{-1} \circ G \circ \Psi$ has the exact same constant conformal factor $\lambda_0$ on $U$. -/
theorem IsConformallySymplecticOn.conj_continuousLinearEquiv_const {Ω : V →L[ℝ] V →L[ℝ] ℝ}
    (Ψ : V ≃L[ℝ] V) {c : ℝ} (hΨ : ∀ u v : V, Ω (Ψ u) (Ψ v) = c * Ω u v) (hc : c ≠ 0)
    {G : V → V} {U : Set V} {lam₀ : ℝ}
    (hG : IsConformallySymplecticOn Ω G (Ψ '' U) (fun _ ↦ lam₀)) :
    IsConformallySymplecticOn Ω (fun x ↦ Ψ.symm (G (Ψ x))) U (fun _ ↦ lam₀) :=
  hG.conj_continuousLinearEquiv Ψ hΨ hc

/-- Uniqueness of the conformal factor $\lambda(x)$ at $x \in U$ when $\Omega$ is not identically
zero. -/
theorem IsConformallySymplecticOn.factor_unique_at {Ω : V →L[ℝ] V →L[ℝ] ℝ} {f : V → V}
    {U : Set V} {lam₁ lam₂ : V → ℝ} (h₁ : IsConformallySymplecticOn Ω f U lam₁)
    (h₂ : IsConformallySymplecticOn Ω f U lam₂) (hΩ : ∃ u₀ v₀ : V, Ω u₀ v₀ ≠ 0) {x : V}
    (hx : x ∈ U) :
    lam₁ x = lam₂ x := by
  obtain ⟨u₀, v₀, hne⟩ := hΩ
  have heq : lam₁ x * Ω u₀ v₀ = lam₂ x * Ω u₀ v₀ := by
    rw [← h₁.2 x hx u₀ v₀, ← h₂.2 x hx u₀ v₀]
  exact mul_right_cancel₀ hne heq

/-- Uniqueness of the Lie rate $\mu(x)$ of a conformally symplectic vector field at $x \in U$ when
$\Omega$ is not identically zero. -/
theorem IsConformallySymplecticFieldOn.rate_unique_at {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X : V → V}
    {U : Set V} {μ₁ μ₂ : V → ℝ} (h₁ : IsConformallySymplecticFieldOn Ω X U μ₁)
    (h₂ : IsConformallySymplecticFieldOn Ω X U μ₂) (hΩ : ∃ u₀ v₀ : V, Ω u₀ v₀ ≠ 0) {x : V}
    (hx : x ∈ U) :
    μ₁ x = μ₂ x := by
  obtain ⟨u₀, v₀, hne⟩ := hΩ
  have heq : μ₁ x * Ω u₀ v₀ = μ₂ x * Ω u₀ v₀ := by
    rw [← h₁.2 x hx u₀ v₀, ← h₂.2 x hx u₀ v₀]
  exact mul_right_cancel₀ hne heq

/-- The zero vector field is conformally symplectic on every $U \subseteq V$ with rate $0$. -/
theorem isConformallySymplecticFieldOn_zero (Ω : V →L[ℝ] V →L[ℝ] ℝ) (U : Set V) :
    IsConformallySymplecticFieldOn Ω 0 U 0 := by
  refine ⟨fun _ _ ↦ differentiableAt_const 0, fun x _ u v ↦ ?_⟩
  change Ω (fderiv ℝ (fun _ : V ↦ (0 : V)) x u) v +
      Ω u (fderiv ℝ (fun _ : V ↦ (0 : V)) x v) = 0 * Ω u v
  simp

/-- Sum of conformally symplectic vector fields has additive Lie rate $\mu_X + \mu_Y$. -/
theorem IsConformallySymplecticFieldOn.add {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X Y : V → V} {U : Set V}
    {μX μY : V → ℝ} (hX : IsConformallySymplecticFieldOn Ω X U μX)
    (hY : IsConformallySymplecticFieldOn Ω Y U μY) :
    IsConformallySymplecticFieldOn Ω (X + Y) U (μX + μY) := by
  refine ⟨fun x hx ↦ (hX.1 x hx).add (hY.1 x hx), fun x hx u v ↦ ?_⟩
  rw [fderiv_add (hX.1 x hx) (hY.1 x hx), FunLike.coe_add, Pi.add_apply,
    Pi.add_apply, map_add, FunLike.coe_add, Pi.add_apply, map_add, Pi.add_apply]
  linear_combination hX.2 x hx u v + hY.2 x hx u v

/-- Scalar multiple $c \cdot X$ of a conformally symplectic vector field has rate $c \cdot \mu$. -/
theorem IsConformallySymplecticFieldOn.smul {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X : V → V} {U : Set V}
    {μ : V → ℝ} (c : ℝ) (hX : IsConformallySymplecticFieldOn Ω X U μ) :
    IsConformallySymplecticFieldOn Ω (c • X) U (c • μ) := by
  refine ⟨fun x hx ↦ (hX.1 x hx).const_smul c, fun x hx u v ↦ ?_⟩
  rw [fderiv_const_smul (hX.1 x hx) c, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination c * hX.2 x hx u v

/-- Negation $-X$ of a conformally symplectic vector field has rate $-\mu$. -/
theorem IsConformallySymplecticFieldOn.neg {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X : V → V} {U : Set V}
    {μ : V → ℝ} (hX : IsConformallySymplecticFieldOn Ω X U μ) :
    IsConformallySymplecticFieldOn Ω (-X) U (-μ) := by
  simpa using hX.smul (-1 : ℝ)

/-- Difference $X - Y$ of conformally symplectic vector fields has rate $\mu_X - \mu_Y$. -/
theorem IsConformallySymplecticFieldOn.sub {Ω : V →L[ℝ] V →L[ℝ] ℝ} {X Y : V → V} {U : Set V}
    {μX μY : V → ℝ} (hX : IsConformallySymplecticFieldOn Ω X U μX)
    (hY : IsConformallySymplecticFieldOn Ω Y U μY) :
    IsConformallySymplecticFieldOn Ω (X - Y) U (μX - μY) := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

end Permanence

/-! ### 3. Planar universality versus Banyaga–Lepage rigidity -/

section PlanarUniversality

private lemma prod_eq_smul_stdBasis (u : ℝ × ℝ) : u = u.1 • (1, 0) + u.2 • (0, 1) := by
  ext <;> simp

private lemma toMatrix_finTwoProd_entries (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) L 0 0 =
        (L (1, 0)).1 ∧
      LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) L 0 1 =
        (L (0, 1)).1 ∧
      LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) L 1 0 =
        (L (1, 0)).2 ∧
      LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) L 1 1 =
        (L (0, 1)).2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
      Module.Basis.coe_finTwoProd_repr]

/-- Every $\mathbb{R}$-linear endomorphism $L$ of $\mathbb{R} \times \mathbb{R}$ rescales
`PaperLib.Dynamics.planarSymplecticForm` by $\det L$. -/
theorem planarSymplecticForm_linearMap_apply (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    planarSymplecticForm (L u) (L v) = LinearMap.det L * planarSymplecticForm u v := by
  obtain ⟨h00, h01, h10, h11⟩ := toMatrix_finTwoProd_entries L
  have hdet : LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) L, Matrix.det_fin_two,
      h00, h01, h10, h11]
  have hu : L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
    conv_lhs => rw [prod_eq_smul_stdBasis u]
    rw [map_add, map_smul, map_smul]
  have hv : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    conv_lhs => rw [prod_eq_smul_stdBasis v]
    rw [map_add, map_smul, map_smul]
  rw [hu, hv, hdet]
  simp only [planarSymplecticForm_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- Every $\mathbb{R}$-linear endomorphism $L$ of $\mathbb{R} \times \mathbb{R}$ satisfies the
infinitesimal conformal identity
$\Omega_1(Lu, v) + \Omega_1(u, Lv) = \mathrm{tr}(L)\,\Omega_1(u, v)$. -/
theorem planarSymplecticForm_linearMap_lieDeriv (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    planarSymplecticForm (L u) v + planarSymplecticForm u (L v) =
      LinearMap.trace ℝ (ℝ × ℝ) L * planarSymplecticForm u v := by
  obtain ⟨h00, _, _, h11⟩ := toMatrix_finTwoProd_entries L
  have htr : LinearMap.trace ℝ (ℝ × ℝ) L = (L (1, 0)).1 + (L (0, 1)).2 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ) L, Matrix.trace_fin_two,
      h00, h11]
  have hu : L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
    conv_lhs => rw [prod_eq_smul_stdBasis u]
    rw [map_add, map_smul, map_smul]
  have hv : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    conv_lhs => rw [prod_eq_smul_stdBasis v]
    rw [map_add, map_smul, map_smul]
  rw [hu, hv, htr]
  simp only [planarSymplecticForm_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- Planar universality for maps ($2n = 2$): every map $f : \mathbb{R}^2 \to \mathbb{R}^2$
differentiable on $U$ is conformally symplectic with respect to
`PaperLib.Dynamics.planarSymplecticForm` with conformal factor $\lambda(x) = \det(Df_x)$. -/
theorem isConformallySymplecticOn_planarSymplecticForm {f : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    IsConformallySymplecticOn planarSymplecticForm f U
      (fun x ↦ LinearMap.det (fderiv ℝ f x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) :=
  ⟨hf, fun x _ u v ↦ planarSymplecticForm_linearMap_apply (fderiv ℝ f x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    u v⟩

/-- Any conformal factor $\lambda$ of a map on $U \subseteq \mathbb{R}^2$ with respect to
`PaperLib.Dynamics.planarSymplecticForm` equals the Jacobian determinant $\det(Df_x)$ at each
$x \in U$. -/
theorem IsConformallySymplecticOn.planar_factor_eq_det {f : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {lam : ℝ × ℝ → ℝ} (hf : IsConformallySymplecticOn planarSymplecticForm f U lam) {x : ℝ × ℝ}
    (hx : x ∈ U) :
    lam x = LinearMap.det (fderiv ℝ f x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
  hf.factor_unique_at (isConformallySymplecticOn_planarSymplecticForm hf.1)
    ⟨(1, 0), (0, 1), by simp⟩ hx

/-- On $U \subseteq \mathbb{R}^2$, the absolute conformal factor $|\lambda(x)|$ equals
$|\det(Df_x)|$. -/
theorem IsConformallySymplecticOn.abs_planar_factor_eq_abs_det {f : ℝ × ℝ → ℝ × ℝ}
    {U : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    (hf : IsConformallySymplecticOn planarSymplecticForm f U lam) {x : ℝ × ℝ} (hx : x ∈ U) :
    |lam x| = |LinearMap.det (fderiv ℝ f x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| := by
  rw [hf.planar_factor_eq_det hx]

/-- Orientation dichotomy on $U \subseteq \mathbb{R}^2$: at each $x \in U$, either
$\lambda(x) = |\det(Df_x)|$ or $\lambda(x) = -|\det(Df_x)|$. -/
theorem IsConformallySymplecticOn.planar_factor_eq_abs_det_or_neg {f : ℝ × ℝ → ℝ × ℝ}
    {U : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    (hf : IsConformallySymplecticOn planarSymplecticForm f U lam) {x : ℝ × ℝ} (hx : x ∈ U) :
    lam x = |LinearMap.det (fderiv ℝ f x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| ∨
      lam x = -|LinearMap.det (fderiv ℝ f x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| := by
  rw [hf.planar_factor_eq_det hx]
  rcases le_or_gt 0 (LinearMap.det (fderiv ℝ f x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) with h | h
  · left; exact (abs_of_nonneg h).symm
  · right; rw [abs_of_neg h, neg_neg]

/-- Planar universality for vector fields ($2n = 2$): every vector field
$X : \mathbb{R}^2 \to \mathbb{R}^2$ differentiable on $U$ is conformally symplectic with respect
to `PaperLib.Dynamics.planarSymplecticForm` with Lie rate $\mu(x) = \mathrm{tr}(DX_x)$. -/
theorem isConformallySymplecticFieldOn_planarSymplecticForm {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hX : ∀ x ∈ U, DifferentiableAt ℝ X x) :
    IsConformallySymplecticFieldOn planarSymplecticForm X U
      (fun x ↦ LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ X x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) :=
  ⟨hX, fun x _ u v ↦
    planarSymplecticForm_linearMap_lieDeriv (fderiv ℝ X x : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) u v⟩

/-- The planar map $z = (q, p) \mapsto (e^q, p)$ is $C^\infty$ on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem contDiff_planarExpShear :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (Real.exp z.1, z.2)) :=
  (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd

/-- The planar map $z = (q, p) \mapsto (e^q, p)$ is injective on $\mathbb{R} \times \mathbb{R}$. -/
theorem injective_planarExpShear :
    Injective (fun z : ℝ × ℝ ↦ (Real.exp z.1, z.2)) := by
  intro z₁ z₂ h
  exact Prod.ext (Real.exp_injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2

/-- The smooth planar map $z = (q, p) \mapsto (e^q, p)$ is conformally symplectic on all of
$\mathbb{R} \times \mathbb{R}$ with strictly position-dependent conformal factor
$\lambda(q, p) = e^q$. -/
theorem isConformallySymplecticOn_planarExpShear :
    IsConformallySymplecticOn planarSymplecticForm
      (fun z : ℝ × ℝ ↦ (Real.exp z.1, z.2)) univ (fun z ↦ Real.exp z.1) := by
  have hderiv : ∀ z : ℝ × ℝ,
      HasFDerivAt (fun w : ℝ × ℝ ↦ (Real.exp w.1, w.2))
        (((Real.exp z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := fun z ↦
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).exp.prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))
  refine ⟨fun z _ ↦ (hderiv z).differentiableAt, fun z _ u v ↦ ?_⟩
  rw [(hderiv z).fderiv]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    planarSymplecticForm_apply]
  ring

/-- The smooth injective planar map $z = (q, p) \mapsto (e^q, p)$ admits no constant conformal
factor on $\mathbb{R}^2$ with respect to `PaperLib.Dynamics.planarSymplecticForm`. -/
theorem planarExpShear_factor_ne_const :
    ¬ ∃ c : ℝ, IsConformallySymplecticOn planarSymplecticForm
      (fun z : ℝ × ℝ ↦ (Real.exp z.1, z.2)) univ (fun _ ↦ c) := by
  rintro ⟨c, hc⟩
  have h0 := isConformallySymplecticOn_planarExpShear.factor_unique_at hc
    ⟨(1, 0), (0, 1), by simp⟩ (mem_univ ((0 : ℝ), (0 : ℝ)))
  have h1 := isConformallySymplecticOn_planarExpShear.factor_unique_at hc
    ⟨(1, 0), (0, 1), by simp⟩ (mem_univ ((1 : ℝ), (0 : ℝ)))
  exact (Real.exp_injective.ne zero_ne_one) (h0.trans h1.symm)

end PlanarUniversality

section BanyagaLepageRigidity

/-- Banyaga–Lepage conformal constancy in dimension $2n \ge 4$ (orthonormal-pair form): if a real
inner product space $E$ admits two orthonormal vectors $e_1, e_2$, $U \subseteq E \times E$ is open
and preconnected, and $f : E \times E \to E \times E$ is $C^2$ on $U$ satisfying
$\Omega_E(Df_z(u), Df_z(v)) = \lambda(z)\,\Omega_E(u, v)$ for all $z \in U$ and
$u, v \in E \times E$, then $\lambda$ is $C^1$ on $U$, $D\lambda_z = 0$ for all $z \in U$, and
$\lambda$ is constant on $U$. -/
theorem banyaga_lepage_rigidity_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ e₂ : E} (he₁ : ⟪e₁, e₁⟫_ℝ = 1) (he₂ : ⟪e₂, e₂⟫_ℝ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {U : Set (E × E)} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f : E × E → E × E} (hf : ContDiffOn ℝ 2 f U) {lam : E × E → ℝ}
    (hcs : ∀ z ∈ U, ∀ u v : E × E,
      innerProdSymplecticForm E (fderiv ℝ f z u) (fderiv ℝ f z v) =
        lam z * innerProdSymplecticForm E u v) :
    ContDiffOn ℝ 1 lam U ∧ (∀ z ∈ U, fderiv ℝ lam z = 0) ∧
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, lam z₁ = lam z₂ := by
  let Ω := innerProdSymplecticForm E
  let q₁ : E × E := (e₁, 0)
  let p₁ : E × E := (0, e₁)
  let q₂ : E × E := (e₂, 0)
  let p₂ : E × E := (0, e₂)
  have hΩ1 : Ω q₁ p₁ = 1 := by
    dsimp only [Ω, q₁, p₁]
    rw [innerProdSymplecticForm_apply, inner_zero_left, sub_zero, he₁]
  have hΩ2 : Ω q₂ p₂ = 1 := by
    dsimp only [Ω, q₂, p₂]
    rw [innerProdSymplecticForm_apply, inner_zero_left, sub_zero, he₂]
  have hΩ_p2_q1 : Ω p₂ q₁ = 0 := by
    dsimp only [Ω, p₂, q₁]
    rw [innerProdSymplecticForm_apply, inner_zero_left, zero_sub, he₁₂, neg_zero]
  have hΩ_q1_q2 : Ω q₁ q₂ = 0 := by
    dsimp only [Ω, q₁, q₂]
    rw [innerProdSymplecticForm_apply, inner_zero_right, inner_zero_right, sub_zero]
  have hΩ_p2_p1 : Ω p₂ p₁ = 0 := by
    dsimp only [Ω, p₂, p₁]
    rw [innerProdSymplecticForm_apply, inner_zero_left, inner_zero_left, sub_zero]
  have hΩ_p1_q2 : Ω p₁ q₂ = 0 := by
    dsimp only [Ω]
    rw [innerProdSymplecticForm_apply]
    dsimp only [p₁, q₂]
    rw [inner_zero_left, zero_sub, real_inner_comm e₁ e₂, he₁₂, neg_zero]
  have hlam_eq : EqOn (fun z ↦ Ω (fderiv ℝ f z q₁) (fderiv ℝ f z p₁)) lam U := fun z hz ↦ by
    dsimp only [Ω]
    rw [hcs z hz q₁ p₁]
    change lam z * Ω q₁ p₁ = lam z
    rw [hΩ1, mul_one]
  have hlam_c1 : ContDiffOn ℝ 1 lam U := by
    have hg_c1 : ContDiffOn ℝ 1 (fun z ↦ Ω (fderiv ℝ f z q₁) (fderiv ℝ f z p₁)) U := by
      intro z hz
      have hfAt : ContDiffAt ℝ 2 f z := (hf z hz).contDiffAt (hU.mem_nhds hz)
      have hfdAt : ContDiffAt ℝ 1 (fderiv ℝ f) z := hfAt.fderiv_right (by norm_num)
      have hqAt : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ f w q₁) z := hfdAt.clm_apply contDiffAt_const
      have hpAt : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ f w p₁) z := hfdAt.clm_apply contDiffAt_const
      exact (Ω.isBoundedBilinearMap.contDiff.comp₂_contDiffAt hqAt hpAt).contDiffWithinAt
    exact hg_c1.congr hlam_eq.symm
  have hlam_deriv_zero : ∀ z ∈ U, fderiv ℝ lam z = 0 := by
    intro z hz
    have hfAt : ContDiffAt ℝ 2 f z := (hf z hz).contDiffAt (hU.mem_nhds hz)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hfAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hsymm : ∀ a b : E × E,
        fderiv ℝ (fderiv ℝ f) z a b = fderiv ℝ (fderiv ℝ f) z b a :=
      hfAt.isSymmSndFDerivAt (by simp)
    have hlam_diff : DifferentiableAt ℝ lam z :=
      ((hlam_c1 z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    have hdiff_rel : ∀ u v w : E × E,
        Ω (fderiv ℝ (fderiv ℝ f) z w u) (fderiv ℝ f z v) +
          Ω (fderiv ℝ f z u) (fderiv ℝ (fderiv ℝ f) z w v) =
          (fderiv ℝ lam z w) * Ω u v := by
      intro u v w
      have hu_fd : HasFDerivAt (fun z' ↦ fderiv ℝ f z' u)
          ((fderiv ℝ (fderiv ℝ f) z).flip u) z := by
        simpa only [ContinuousLinearMap.comp_zero, zero_add] using
          hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
      have hv_fd : HasFDerivAt (fun z' ↦ fderiv ℝ f z' v)
          ((fderiv ℝ (fderiv ℝ f) z).flip v) z := by
        simpa only [ContinuousLinearMap.comp_zero, zero_add] using
          hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
      have hL : HasFDerivAt (fun z' ↦ Ω (fderiv ℝ f z' u) (fderiv ℝ f z' v))
          (Ω.precompR (E × E) (fderiv ℝ f z u) ((fderiv ℝ (fderiv ℝ f) z).flip v) +
            Ω.precompL (E × E) ((fderiv ℝ (fderiv ℝ f) z).flip u) (fderiv ℝ f z v)) z :=
        Ω.hasFDerivAt_of_bilinear hu_fd hv_fd
      have hR : HasFDerivAt (fun z' ↦ lam z' * Ω u v)
          ((fderiv ℝ lam z).smulRight (Ω u v)) z := by
        simpa only [smul_eq_mul] using hlam_diff.hasFDerivAt.smul_const (Ω u v)
      have hev : (fun z' ↦ Ω (fderiv ℝ f z' u) (fderiv ℝ f z' v)) =ᶠ[𝓝 z]
          (fun z' ↦ lam z' * Ω u v) :=
        eventuallyEq_of_mem (hU.mem_nhds hz) fun z' hz' ↦ hcs z' hz' u v
      have h_eq := (hL.congr_of_eventuallyEq hev.symm).unique hR
      have hw := DFunLike.congr_fun h_eq w
      simpa [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, add_comm] using hw
    have hcyclic : ∀ u v w : E × E,
        (fderiv ℝ lam z w) * Ω u v + (fderiv ℝ lam z u) * Ω v w +
          (fderiv ℝ lam z v) * Ω w u = 0 := by
      intro u v w
      have h1 := hdiff_rel u v w
      have h2 := hdiff_rel v w u
      have h3 := hdiff_rel w u v
      have hs1 : Ω (fderiv ℝ (fderiv ℝ f) z w u) (fderiv ℝ f z v) +
          Ω (fderiv ℝ f z v) (fderiv ℝ (fderiv ℝ f) z u w) = 0 := by
        rw [hsymm w u, innerProdSymplecticForm_swap (fderiv ℝ (fderiv ℝ f) z u w) (fderiv ℝ f z v)]
        ring
      have hs2 : Ω (fderiv ℝ f z u) (fderiv ℝ (fderiv ℝ f) z w v) +
          Ω (fderiv ℝ (fderiv ℝ f) z v w) (fderiv ℝ f z u) = 0 := by
        rw [hsymm w v, innerProdSymplecticForm_swap (fderiv ℝ (fderiv ℝ f) z v w) (fderiv ℝ f z u)]
        ring
      have hs3 : Ω (fderiv ℝ (fderiv ℝ f) z u v) (fderiv ℝ f z w) +
          Ω (fderiv ℝ f z w) (fderiv ℝ (fderiv ℝ f) z v u) = 0 := by
        rw [hsymm v u, innerProdSymplecticForm_swap (fderiv ℝ (fderiv ℝ f) z u v) (fderiv ℝ f z w)]
        ring
      linear_combination -h1 - h2 - h3 + hs1 + hs2 + hs3
    have hd_q1 : fderiv ℝ lam z q₁ = 0 := by
      have h := hcyclic q₂ p₂ q₁
      rw [hΩ2, hΩ_p2_q1, hΩ_q1_q2] at h
      linarith
    have hd_p1 : fderiv ℝ lam z p₁ = 0 := by
      have h := hcyclic q₂ p₂ p₁
      rw [hΩ2, hΩ_p2_p1, hΩ_p1_q2] at h
      linarith
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw := hcyclic q₁ p₁ w
    rw [hΩ1, hd_q1, hd_p1] at hw
    change fderiv ℝ lam z w = 0
    linarith
  refine ⟨hlam_c1, hlam_deriv_zero, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  exact hU.is_const_of_fderiv_eq_zero hconn (hlam_c1.differentiableOn one_ne_zero)
    hlam_deriv_zero hz₁ hz₂

/-- Finite-dimensional Banyaga–Lepage rigidity: if $\dim_{\mathbb{R}} E \ge 2$,
$U \subseteq E \times E$ is open and preconnected, and $f : E \times E \to E \times E$ is $C^2$
on $U$ with conformal factor $\lambda$, then $\lambda$ is $C^1$ on $U$, $D\lambda_z = 0$ on $U$,
and $\lambda$ is constant on $U$. -/
theorem banyaga_lepage_rigidity_of_finrank_ge_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {U : Set (E × E)} (hU : IsOpen U) (hconn : IsPreconnected U) {f : E × E → E × E}
    (hf : ContDiffOn ℝ 2 f U) {lam : E × E → ℝ}
    (hcs : ∀ z ∈ U, ∀ u v : E × E,
      innerProdSymplecticForm E (fderiv ℝ f z u) (fderiv ℝ f z v) =
        lam z * innerProdSymplecticForm E u v) :
    ContDiffOn ℝ 1 lam U ∧ (∀ z ∈ U, fderiv ℝ lam z = 0) ∧
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, lam z₁ = lam z₂ := by
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hb0 : ⟪b i₀, b i₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, b.orthonormal.1 i₀, mul_one]
  have hb1 : ⟪b i₁, b i₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, b.orthonormal.1 i₁, mul_one]
  exact banyaga_lepage_rigidity_of_orthonormal hb0 hb1 (b.orthonormal.2 hij) hU hconn hf hcs

end BanyagaLepageRigidity

/-! ### 4. Time-dependent conformal evolution and periodic average invariance -/

section TimeDependentEvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Time-dependent conformal evolution (variational initial-condition form): if a family of maps
$\Phi : \mathbb{R} \to V \to V$ satisfies $D(\Phi_a)_x = \mathrm{id}_V$ for $x \in U$, $X_t$ is
conformally symplectic at $\Phi_t(x)$ with continuous time-dependent rate $\mu(t)$, and
$t \mapsto D(\Phi_t)_x(u)$ solves the linearized variational equation, then $\Phi_b$ is conformally
symplectic on $U$ with constant factor $\exp(\int_a^b \mu(s)\,ds)$. -/
theorem isConformallySymplecticOn_flow_of_fderiv_init (Ω : V →L[ℝ] V →L[ℝ] ℝ)
    {X : ℝ → V → V} {μ : ℝ → ℝ} (hμ : Continuous μ) {Φ : ℝ → V → V} {U : Set V} {a : ℝ}
    (hinit : ∀ x ∈ U, fderiv ℝ (Φ a) x = ContinuousLinearMap.id ℝ V)
    (hΦ_diff : ∀ t : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (Φ t) x)
    (hX : ∀ t : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (X t) (Φ t x) ∧
      ∀ u v : V, Ω (fderiv ℝ (X t) (Φ t x) u) v + Ω u (fderiv ℝ (X t) (Φ t x) v) = μ t * Ω u v)
    (hvar : ∀ x ∈ U, ∀ u : V, ∀ t : ℝ,
      HasDerivAt (fun s ↦ fderiv ℝ (Φ s) x u) (fderiv ℝ (X t) (Φ t x) (fderiv ℝ (Φ t) x u)) t)
    (b : ℝ) :
    IsConformallySymplecticOn Ω (Φ b) U (fun _ ↦ Real.exp (∫ s in a..b, μ s)) := by
  refine ⟨fun x hx ↦ hΦ_diff b x hx, fun x hx u v ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ Ω (fderiv ℝ (Φ t) x u) (fderiv ℝ (Φ t) x v)
  let I : ℝ → ℝ := fun t ↦ ∫ s in a..t, μ s
  let E : ℝ → ℝ := fun t ↦ Real.exp (-I t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (μ t * g t) t := fun t ↦ by
    have hbil := Ω.hasDerivAt_of_bilinear (fun _ ↦ hvar x hx u t) (fun _ ↦ hvar x hx v t)
    have hlie := (hX t x hx).2 (fderiv ℝ (Φ t) x u) (fderiv ℝ (Φ t) x v)
    rw [add_comm] at hbil
    simpa only [g, hlie] using hbil
  have hprod_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ E s * g s) 0 t := fun t ↦ by
    have hI : HasDerivAt I (μ t) t := (hμ.integral_hasStrictDerivAt a t).hasDerivAt
    have hE : HasDerivAt E (Real.exp (-I t) * -μ t) t := hI.neg.exp
    have hm := hE.mul (hg_deriv t)
    convert hm using 1
    simp only [E]
    ring
  have hconst : E b * g b = E a * g a :=
    is_const_of_deriv_eq_zero (fun t ↦ (hprod_deriv t).differentiableAt)
      (fun t ↦ (hprod_deriv t).deriv) b a
  have hEa : E a = 1 := by simp [E, I]
  have hga : g a = Ω u v := by simp [g, hinit x hx]
  rw [hEa, one_mul, hga] at hconst
  calc
    g b = Real.exp (I b) * (E b * g b) := by
      simp only [E]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (I b) * Ω u v := by rw [hconst]

/-- Time-dependent conformal evolution on an open domain $U \subseteq V$: if $\Phi_a(x) = x$ for
all $x \in U$ with $U$ open, then $\Phi_b$ is conformally symplectic on $U$ with constant factor
$\exp(\int_a^b \mu(s)\,ds)$. -/
theorem isConformallySymplecticOn_flow_of_isOpen (Ω : V →L[ℝ] V →L[ℝ] ℝ)
    {X : ℝ → V → V} {μ : ℝ → ℝ} (hμ : Continuous μ) {Φ : ℝ → V → V} {U : Set V}
    (hU : IsOpen U) {a : ℝ} (hinit : ∀ x ∈ U, Φ a x = x)
    (hΦ_diff : ∀ t : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (Φ t) x)
    (hX : ∀ t : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (X t) (Φ t x) ∧
      ∀ u v : V, Ω (fderiv ℝ (X t) (Φ t x) u) v + Ω u (fderiv ℝ (X t) (Φ t x) v) = μ t * Ω u v)
    (hvar : ∀ x ∈ U, ∀ u : V, ∀ t : ℝ,
      HasDerivAt (fun s ↦ fderiv ℝ (Φ s) x u) (fderiv ℝ (X t) (Φ t x) (fderiv ℝ (Φ t) x u)) t)
    (b : ℝ) :
    IsConformallySymplecticOn Ω (Φ b) U (fun _ ↦ Real.exp (∫ s in a..b, μ s)) := by
  refine isConformallySymplecticOn_flow_of_fderiv_init Ω hμ (fun x hx ↦ ?_) hΦ_diff hX hvar b
  have hev : Φ a =ᶠ[𝓝 x] id := eventuallyEq_of_mem (hU.mem_nhds hx) hinit
  rw [hev.fderiv_eq, fderiv_id]

/-- Time-dependent conformal evolution for a globally anchored family ($\Phi_a(x) = x$ for all
$x \in V$) on any subset $U \subseteq V$. -/
theorem isConformallySymplecticOn_flow_of_forall_init (Ω : V →L[ℝ] V →L[ℝ] ℝ)
    {X : ℝ → V → V} {μ : ℝ → ℝ} (hμ : Continuous μ) {Φ : ℝ → V → V} {U : Set V} {a : ℝ}
    (hinit : ∀ x : V, Φ a x = x)
    (hΦ_diff : ∀ t : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (Φ t) x)
    (hX : ∀ t : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (X t) (Φ t x) ∧
      ∀ u v : V, Ω (fderiv ℝ (X t) (Φ t x) u) v + Ω u (fderiv ℝ (X t) (Φ t x) v) = μ t * Ω u v)
    (hvar : ∀ x ∈ U, ∀ u : V, ∀ t : ℝ,
      HasDerivAt (fun s ↦ fderiv ℝ (Φ s) x u) (fderiv ℝ (X t) (Φ t x) (fderiv ℝ (Φ t) x u)) t)
    (b : ℝ) :
    IsConformallySymplecticOn Ω (Φ b) U (fun _ ↦ Real.exp (∫ s in a..b, μ s)) := by
  refine isConformallySymplecticOn_flow_of_fderiv_init Ω hμ (fun x _ ↦ ?_) hΦ_diff hX hvar b
  have heq : Φ a = id := funext hinit
  rw [heq, fderiv_id]

/-- Initial-time invariance of the one-period integral $\int_a^{a + T} \mu(s)\,ds$ for a
$T$-periodic rate $\mu : \mathbb{R} \to \mathbb{R}$. -/
theorem periodic_intervalIntegral_eq {μ : ℝ → ℝ} {T : ℝ} (hper : Periodic μ T) (a : ℝ) :
    ∫ s in a..(a + T), μ s = ∫ s in (0 : ℝ)..T, μ s := by
  simpa using hper.intervalIntegral_add_eq a 0

/-- Representation of the one-period exponential factor $\exp(\int_a^{a + T} \mu(s)\,ds)$ via the
time-average rate $\bar{\mu} = \frac{1}{T}\int_0^T \mu(s)\,ds$ when $T \neq 0$. -/
theorem exp_periodic_intervalIntegral_eq_mul_avg {μ : ℝ → ℝ} {T : ℝ} (hper : Periodic μ T)
    (hT : T ≠ 0) (a : ℝ) :
    Real.exp (∫ s in a..(a + T), μ s) =
      Real.exp (T * ((1 / T) * ∫ s in (0 : ℝ)..T, μ s)) := by
  rw [periodic_intervalIntegral_eq hper a]
  congr 1
  field_simp

/-- One-period conformal symplecticity with initial-time-independent factor
$\exp(\int_0^T \mu(s)\,ds)$ for a $T$-periodic rate $\mu$. -/
theorem isConformallySymplecticOn_periodic_flow (Ω : V →L[ℝ] V →L[ℝ] ℝ)
    {X : ℝ → V → V} {μ : ℝ → ℝ} (hμ : Continuous μ) {T : ℝ} (hper : Periodic μ T)
    {Φ : ℝ → V → V} {U : Set V} {a : ℝ}
    (hinit : ∀ x ∈ U, fderiv ℝ (Φ a) x = ContinuousLinearMap.id ℝ V)
    (hΦ_diff : ∀ t : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (Φ t) x)
    (hX : ∀ t : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (X t) (Φ t x) ∧
      ∀ u v : V, Ω (fderiv ℝ (X t) (Φ t x) u) v + Ω u (fderiv ℝ (X t) (Φ t x) v) = μ t * Ω u v)
    (hvar : ∀ x ∈ U, ∀ u : V, ∀ t : ℝ,
      HasDerivAt (fun s ↦ fderiv ℝ (Φ s) x u) (fderiv ℝ (X t) (Φ t x) (fderiv ℝ (Φ t) x u)) t) :
    IsConformallySymplecticOn Ω (Φ (a + T)) U
      (fun _ ↦ Real.exp (∫ s in (0 : ℝ)..T, μ s)) := by
  rw [← periodic_intervalIntegral_eq hper a]
  exact isConformallySymplecticOn_flow_of_fderiv_init Ω hμ hinit hΦ_diff hX hvar (a + T)

end TimeDependentEvolution

/-! ### 5. Planar symplectic moving frame and automatic reducibility -/

section MovingFrame

/-- The canonical $2 \times 2$ planar symplectic matrix
$J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
@[expose]
def planarSymplecticJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

@[simp, grind =] theorem planarSymplecticJ_zero_zero : planarSymplecticJ 0 0 = 0 := rfl

@[simp, grind =] theorem planarSymplecticJ_zero_one : planarSymplecticJ 0 1 = 1 := rfl

@[simp, grind =] theorem planarSymplecticJ_one_zero : planarSymplecticJ 1 0 = -1 := rfl

@[simp, grind =] theorem planarSymplecticJ_one_one : planarSymplecticJ 1 1 = 0 := rfl

/-- The inverse $J^{-1} = -J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ of
`PaperLib.Dynamics.planarSymplecticJ`. -/
@[expose]
def planarSymplecticJInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

@[simp, grind =] theorem planarSymplecticJInv_zero_zero : planarSymplecticJInv 0 0 = 0 := rfl

@[simp, grind =] theorem planarSymplecticJInv_zero_one : planarSymplecticJInv 0 1 = -1 := rfl

@[simp, grind =] theorem planarSymplecticJInv_one_zero : planarSymplecticJInv 1 0 = 1 := rfl

@[simp, grind =] theorem planarSymplecticJInv_one_one : planarSymplecticJInv 1 1 = 0 := rfl

/-- $J^{-1} = -J$ for the planar symplectic matrix. -/
theorem planarSymplecticJInv_eq_neg : planarSymplecticJInv = -planarSymplecticJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem planarSymplecticJ_mul_planarSymplecticJInv :
    planarSymplecticJ * planarSymplecticJInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem planarSymplecticJInv_mul_planarSymplecticJ :
    planarSymplecticJInv * planarSymplecticJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Action of a $2 \times 2$ real matrix $A$ on a planar vector
$u = (u_1, u_2) \in \mathbb{R}^2$. -/
@[expose]
def planarMatrixApply (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (A 0 0 * u.1 + A 0 1 * u.2, A 1 0 * u.1 + A 1 1 * u.2)

@[simp, grind =]
theorem planarMatrixApply_fst (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    (planarMatrixApply A u).1 = A 0 0 * u.1 + A 0 1 * u.2 :=
  rfl

@[simp, grind =]
theorem planarMatrixApply_snd (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    (planarMatrixApply A u).2 = A 1 0 * u.1 + A 1 1 * u.2 :=
  rfl

@[simp]
theorem planarMatrixApply_one (u : ℝ × ℝ) : planarMatrixApply 1 u = u := by
  ext <;> simp

/-- Compatibility of `PaperLib.Dynamics.planarMatrixApply` with matrix multiplication. -/
theorem planarMatrixApply_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    planarMatrixApply (A * B) u = planarMatrixApply A (planarMatrixApply B u) := by
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Agreement of `PaperLib.Dynamics.planarMatrixApply` with `Matrix.toLin` in
`Module.Basis.finTwoProd ℝ`. -/
theorem planarMatrixApply_eq_toLin (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    planarMatrixApply A u =
      Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A u := by
  ext <;>
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
      Module.Basis.coe_finTwoProd_repr]

/-- Matrix representation of `PaperLib.Dynamics.planarSymplecticForm` via
`PaperLib.Dynamics.planarSymplecticJ`: $\Omega_1(u, v) = \langle u, J v \rangle$. -/
theorem planarSymplecticForm_eq_planarSymplecticJ_pair (u v : ℝ × ℝ) :
    u.1 * (planarMatrixApply planarSymplecticJ v).1 +
      u.2 * (planarMatrixApply planarSymplecticJ v).2 = planarSymplecticForm u v := by
  simp only [planarMatrixApply_fst, planarMatrixApply_snd,
    planarSymplecticJ_zero_zero, planarSymplecticJ_zero_one, planarSymplecticJ_one_zero,
    planarSymplecticJ_one_one, planarSymplecticForm_apply]
  ring

/-- Pullback of `PaperLib.Dynamics.planarSymplecticForm` under any $2 \times 2$ matrix $A$
multiplies by $\det A$. -/
theorem planarSymplecticForm_planarMatrixApply (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    planarSymplecticForm (planarMatrixApply A u) (planarMatrixApply A v) =
      A.det * planarSymplecticForm u v := by
  rw [Matrix.det_fin_two]
  simp only [planarSymplecticForm_apply, planarMatrixApply_fst, planarMatrixApply_snd]
  ring

/-- Reciprocal squared Euclidean norm $N(\alpha) = (\alpha_1^2 + \alpha_2^2)^{-1}$ of a planar
frame vector $\alpha \in \mathbb{R} \times \mathbb{R}$. -/
@[expose]
noncomputable def movingFrameNormInv (α : ℝ × ℝ) : ℝ :=
  (α.1 ^ 2 + α.2 ^ 2)⁻¹

/-- Coordinate formula for the reciprocal squared Euclidean norm
`PaperLib.Dynamics.movingFrameNormInv`. -/
@[grind =]
theorem movingFrameNormInv_apply (α : ℝ × ℝ) :
    movingFrameNormInv α = (α.1 ^ 2 + α.2 ^ 2)⁻¹ :=
  rfl

/-- Normalized dual vector $P(\alpha) = N(\alpha)\,\alpha$ of a planar tangent vector $\alpha$. -/
@[expose]
noncomputable def movingFrameDual (α : ℝ × ℝ) : ℝ × ℝ :=
  (movingFrameNormInv α * α.1, movingFrameNormInv α * α.2)

@[simp, grind =]
theorem movingFrameDual_fst (α : ℝ × ℝ) :
    (movingFrameDual α).1 = movingFrameNormInv α * α.1 :=
  rfl

@[simp, grind =]
theorem movingFrameDual_snd (α : ℝ × ℝ) :
    (movingFrameDual α).2 = movingFrameNormInv α * α.2 :=
  rfl

/-- The unimodular symplectic moving-frame matrix
$M(\alpha) = \begin{pmatrix} \alpha_1 & -\alpha_2 N(\alpha) \\ \alpha_2 & \alpha_1 N(\alpha)
\end{pmatrix} = [\alpha \;\; J^{-1} P(\alpha)]$. -/
@[expose]
noncomputable def movingFrameMatrix (α : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α.1, -α.2 * movingFrameNormInv α], ![α.2, α.1 * movingFrameNormInv α]]

@[simp, grind =]
theorem movingFrameMatrix_zero_zero (α : ℝ × ℝ) : movingFrameMatrix α 0 0 = α.1 := rfl

@[simp, grind =]
theorem movingFrameMatrix_zero_one (α : ℝ × ℝ) :
    movingFrameMatrix α 0 1 = -α.2 * movingFrameNormInv α := rfl

@[simp, grind =]
theorem movingFrameMatrix_one_zero (α : ℝ × ℝ) : movingFrameMatrix α 1 0 = α.2 := rfl

@[simp, grind =]
theorem movingFrameMatrix_one_one (α : ℝ × ℝ) :
    movingFrameMatrix α 1 1 = α.1 * movingFrameNormInv α := rfl

/-- Explicit inverse matrix
$M(\alpha)^{-1} = \begin{pmatrix} \alpha_1 N(\alpha) & \alpha_2 N(\alpha) \\ -\alpha_2 & \alpha_1
\end{pmatrix}$ of `PaperLib.Dynamics.movingFrameMatrix`. -/
@[expose]
noncomputable def movingFrameInvMatrix (α : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α.1 * movingFrameNormInv α, α.2 * movingFrameNormInv α], ![-α.2, α.1]]

@[simp, grind =]
theorem movingFrameInvMatrix_zero_zero (α : ℝ × ℝ) :
    movingFrameInvMatrix α 0 0 = α.1 * movingFrameNormInv α := rfl

@[simp, grind =]
theorem movingFrameInvMatrix_zero_one (α : ℝ × ℝ) :
    movingFrameInvMatrix α 0 1 = α.2 * movingFrameNormInv α := rfl

@[simp, grind =]
theorem movingFrameInvMatrix_one_zero (α : ℝ × ℝ) : movingFrameInvMatrix α 1 0 = -α.2 := rfl

@[simp, grind =]
theorem movingFrameInvMatrix_one_one (α : ℝ × ℝ) : movingFrameInvMatrix α 1 1 = α.1 := rfl

private lemma add_sq_ne_zero_of_ne_zero {α : ℝ × ℝ} (hα : α ≠ 0) :
    α.1 ^ 2 + α.2 ^ 2 ≠ 0 := by
  intro hsum
  have hzero := (add_eq_zero_iff_of_nonneg (sq_nonneg α.1) (sq_nonneg α.2)).mp hsum
  exact hα (Prod.ext (sq_eq_zero_iff.mp hzero.1) (sq_eq_zero_iff.mp hzero.2))

private lemma add_sq_mul_movingFrameNormInv {α : ℝ × ℝ} (hα : α ≠ 0) :
    (α.1 ^ 2 + α.2 ^ 2) * movingFrameNormInv α = 1 :=
  mul_inv_cancel₀ (add_sq_ne_zero_of_ne_zero hα)

/-- Unimodularity of the symplectic moving frame: $\det M(\alpha) = 1$ for $\alpha \neq 0$. -/
theorem movingFrameMatrix_det {α : ℝ × ℝ} (hα : α ≠ 0) :
    (movingFrameMatrix α).det = 1 := by
  have hN := add_sq_mul_movingFrameNormInv hα
  rw [Matrix.det_fin_two]
  simp only [movingFrameMatrix_zero_zero, movingFrameMatrix_zero_one, movingFrameMatrix_one_zero,
    movingFrameMatrix_one_one]
  linear_combination hN

/-- Left-inverse identity $M(\alpha)^{-1} M(\alpha) = I_2$ for $\alpha \neq 0$. -/
theorem movingFrameInvMatrix_mul_movingFrameMatrix {α : ℝ × ℝ} (hα : α ≠ 0) :
    movingFrameInvMatrix α * movingFrameMatrix α = 1 := by
  have hN := add_sq_mul_movingFrameNormInv hα
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      movingFrameInvMatrix_zero_zero, movingFrameInvMatrix_zero_one,
      movingFrameInvMatrix_one_zero, movingFrameInvMatrix_one_one,
      movingFrameMatrix_zero_zero, movingFrameMatrix_zero_one,
      movingFrameMatrix_one_zero, movingFrameMatrix_one_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero]
  · linear_combination hN
  · ring
  · ring
  · linear_combination hN

/-- Right-inverse identity $M(\alpha) M(\alpha)^{-1} = I_2$ for $\alpha \neq 0$. -/
theorem movingFrameMatrix_mul_movingFrameInvMatrix {α : ℝ × ℝ} (hα : α ≠ 0) :
    movingFrameMatrix α * movingFrameInvMatrix α = 1 := by
  have hN := add_sq_mul_movingFrameNormInv hα
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      movingFrameInvMatrix_zero_zero, movingFrameInvMatrix_zero_one,
      movingFrameInvMatrix_one_zero, movingFrameInvMatrix_one_one,
      movingFrameMatrix_zero_zero, movingFrameMatrix_zero_one,
      movingFrameMatrix_one_zero, movingFrameMatrix_one_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero]
  · linear_combination hN
  · ring
  · ring
  · linear_combination hN

/-- Symplectic invariance $M(\alpha)^* \Omega_1 = \Omega_1$ of
`PaperLib.Dynamics.planarSymplecticForm` under `PaperLib.Dynamics.movingFrameMatrix` for
$\alpha \neq 0$. -/
theorem planarSymplecticForm_movingFrameMatrix {α : ℝ × ℝ} (hα : α ≠ 0) (u v : ℝ × ℝ) :
    planarSymplecticForm (planarMatrixApply (movingFrameMatrix α) u)
      (planarMatrixApply (movingFrameMatrix α) v) = planarSymplecticForm u v := by
  rw [planarSymplecticForm_planarMatrixApply, movingFrameMatrix_det hα, one_mul]

/-- Automatic triangularization with exact tangent defect: for $\alpha, \alpha' \neq 0$,
$A \in M_2(\mathbb{R})$ with $\det A = \lambda$, shear entry
$S = P(\alpha')^\top A J^{-1} P(\alpha)$, and tangent defect $r = A\alpha - \alpha'$,
$M(\alpha')^{-1} A M(\alpha)$ decomposes into the upper-triangular model
$\begin{pmatrix} 1 & S \\ 0 & \lambda \end{pmatrix}$ plus the explicit linear defect matrix in
$r$. -/
theorem movingFrame_triangularization_defect {α α' : ℝ × ℝ} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {lam : ℝ} (hA : A.det = lam) :
    let w := planarMatrixApply A (planarMatrixApply planarSymplecticJInv (movingFrameDual α))
    let S := (movingFrameDual α').1 * w.1 + (movingFrameDual α').2 * w.2
    let r := planarMatrixApply A α - α'
    movingFrameInvMatrix α' * A * movingFrameMatrix α =
      Matrix.of ![![1, S], ![0, lam]] +
        Matrix.of
          ![![(movingFrameDual α').1 * r.1 + (movingFrameDual α').2 * r.2, 0],
            ![planarSymplecticForm α' r, -planarSymplecticForm r w]] := by
  have hN := add_sq_mul_movingFrameNormInv hα
  have hN' := add_sq_mul_movingFrameNormInv hα'
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = lam := by rwa [← Matrix.det_fin_two]
  intro w S r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [w, S, r, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      movingFrameInvMatrix_zero_zero, movingFrameInvMatrix_zero_one,
      movingFrameInvMatrix_one_zero, movingFrameInvMatrix_one_one,
      movingFrameMatrix_zero_zero, movingFrameMatrix_zero_one,
      movingFrameMatrix_one_zero, movingFrameMatrix_one_one,
      planarMatrixApply_fst, planarMatrixApply_snd,
      planarSymplecticJInv_zero_zero, planarSymplecticJInv_zero_one,
      planarSymplecticJInv_one_zero, planarSymplecticJInv_one_one,
      movingFrameDual_fst, movingFrameDual_snd, planarSymplecticForm_apply,
      Prod.fst_sub, Prod.snd_sub]
  · linear_combination hN'
  · ring
  · ring
  · linear_combination ((α.1 ^ 2 + α.2 ^ 2) * movingFrameNormInv α) * hdet + lam * hN

/-- Exact upper-triangular reducibility when the tangent defect $r = A\alpha - \alpha'$ vanishes. -/
theorem movingFrame_triangularization_of_defect_eq_zero {α α' : ℝ × ℝ} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {lam : ℝ} (hA : A.det = lam)
    (hr : planarMatrixApply A α - α' = 0) :
    let w := planarMatrixApply A (planarMatrixApply planarSymplecticJInv (movingFrameDual α))
    movingFrameInvMatrix α' * A * movingFrameMatrix α =
      Matrix.of
        ![![1, (movingFrameDual α').1 * w.1 + (movingFrameDual α').2 * w.2], ![0, lam]] := by
  intro w
  rw [movingFrame_triangularization_defect hα hα' A hA, hr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w, planarSymplecticForm_apply]

/-- Exact upper-triangular reducibility when $A\alpha = \alpha'$. -/
theorem movingFrame_triangularization_of_map_eq {α α' : ℝ × ℝ} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {lam : ℝ} (hA : A.det = lam)
    (hmap : planarMatrixApply A α = α') :
    let w := planarMatrixApply A (planarMatrixApply planarSymplecticJInv (movingFrameDual α))
    movingFrameInvMatrix α' * A * movingFrameMatrix α =
      Matrix.of
        ![![1, (movingFrameDual α').1 * w.1 + (movingFrameDual α').2 * w.2], ![0, lam]] :=
  movingFrame_triangularization_of_defect_eq_zero hα hα' A hA (sub_eq_zero.mpr hmap)

end MovingFrame

end PaperLib.Dynamics
